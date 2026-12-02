-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard4

public import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Machine
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertPath
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Lemmas.V5.Machine
import Lemmas.V5.Core.Tmpl
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.BarrierAddr
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.SharedAccess
import Lemmas.Hw.Tensor.LoadBox
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.ReturnV5
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs
import Lemmas.V5.Core.Values
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.Step.Combinators
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.TensorIssue
public import Lemmas.V5.ThreadKit

section

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

public section

/-! # The MMA warp's events by state: the table

The event a state of the MMA warp fires is the event of its site (`Ev`): the election (full mask),
the two `.nc` length reads, undefined behaviour at the trap, a TMA tensor copy of the Q tile on
`bar_q_tma` moving 8192 bytes (the query map's box `QBox`, `Pre.mapQBind`) to byte `8192 k`
from the origin `(64 k, 0, %ctaid.x, %ctaid.y)`,
the `expect_tx 65536` arrival
and the poll of `bar_q_tma` with parity 0, the Tensor Core fences, the `tcgen05.cp` of shape
`128x256b` to column `cpCol k` from the descriptor word `cpW k`, the commit to `bar_q_utccp`
and its poll with parity 0, per block the poll of `bar_dequant_ready` of the phase with the parity
word, an MMA with its Tensor Memory operands and shared descriptor words (`MmaEv`: QK `k` writes
D at 400 from A at `cpCol k`, accumulating from `k = 1`, B `qkBW`; PV `k` writes D at `pvCol k`
from shared A `pvAW`, B `pvBW`), the commit to `bar_qk_done` of the phase, the poll of
`bar_so_ready` of the phase, the commit to `bar_sv_done` of the phase, the barrier `12` of the whole
CTA and the exit. An address-reading event may instead fault (`ub`). The objects are the shared
words of the registers (`smLoc`): `Ref.lean` names their families. The obligations are
`Shape*.lean`, one declaration per site family, joined in `Shape.lean` (`shape`); `shape_open` opens
one site's obligation. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- The shared words of the role's mbarriers (`%r811`, `%r843`, and the loop's `%r855`, `%r877`,
`%r878`, `%r883` of the phase). -/
abbrev qTmaW (L : Launch) : BitVec 64 := addi (sbw L) 222776
abbrev qUtccpW (L : Launch) : BitVec 64 := addi (sbw L) 222784
abbrev readyW (L : Launch) (pha : BitVec 64) : BitVec 64 := addi (bb L pha) 222792
abbrev qkW (L : Launch) (pha : BitVec 64) : BitVec 64 := addi (bb L pha) 222904
abbrev soW (L : Launch) (pha : BitVec 64) : BitVec 64 := addi (bb L pha) 222920
abbrev svW (L : Launch) (pha : BitVec 64) : BitVec 64 := addi (bb L pha) 222936
/-- The block loop's parity word (`%r879`). -/
abbrev parW (par : BitVec 64) : BitVec 64 := andi (zext16 par) 255

/-- A poll of the word `x` with the parity of the word `q`, or undefined behaviour. -/
@[expose]
def PollEv (L : Launch) (g : Nat) (x q : BitVec 64) (e : Event) : Prop :=
  (∃ ok, e.kind = .wait (smLoc L g x 0) ((truncBits 32 q).toNat % 2) ok true .cta) ∨
    ∃ f, e.kind = .ub f

/-- A Tensor Core commit to the word `x`, its only target, or undefined behaviour. -/
@[expose]
def CommitEv (L : Launch) (g : Nat) (x : BitVec 64) (e : Event) : Prop :=
  (∃ s, e.kind = .tc (.commit s) ∧ s.mbar = smLoc L g x 0 ∧ s.group = .one ∧
    ∀ rank l, TcCommit.target s rank = some l → l = s.mbar) ∨ ∃ f, e.kind = .ub f

/-- The Tensor Memory column of copy `k` of the query and of QK MMA `k`'s A (`%r362`,
`%r371`–`%r384`, `%r400`, `%r403`–`%r418`): `256 + 8 k`. -/
abbrev cpCol (k : Nat) : Nat := 256 + 8 * k
/-- The D column of the score (QK) MMAs (`%r399`). -/
abbrev qkCol : Nat := 400
/-- The D column of PV MMA `k` (`%r402` = 0, `%r424` = 128, alternating). -/
abbrev pvCol (k : Nat) : Nat := 128 * (k % 2)
/-- The instruction descriptor words of the QK MMAs (`%r401`: M 64, N 128) and the PV MMAs
(`%r422`: M 64, N 256). -/
abbrev qkIdesc : Nat := 69207184
abbrev pvIdesc : Nat := 71369872

/-- The shared descriptor words: QK MMA `k`'s B (`%rd88` advanced by `qkOff k`), PV MMA `k`'s B
(`%rd105` advanced by `pvOff k`), PV MMA `k`'s A (`%rd104` advanced by `pvAOff k`) and copy `k`'s
source (`%rd87` with `cpOff k`). -/
@[expose]
def pvAOff (k : Nat) : Int := [0, 0, 128, 128, 256, 256, 384, 384].getD k 0
@[expose]
def qkBW (L : Launch) (pha : BitVec 64) (k : Nat) : BitVec 64 :=
  if k = 0 then kd L pha else join (addi (lo32 (kd L pha)) (qkOff k)) (hi32 (kd L pha))
@[expose]
def pvBW (L : Launch) (pha : BitVec 64) (k : Nat) : BitVec 64 :=
  if k = 0 then vd L pha else join (addi (lo32 (vd L pha)) (pvOff k)) (hi32 (vd L pha))
@[expose]
def pvAW (L : Launch) (k : Nat) : BitVec 64 :=
  if k / 2 = 0 then rd104 L else join (addi (lo32 (rd104 L)) (pvAOff k)) (hi32 (rd104 L))
@[expose]
def cpW (L : Launch) (k : Nat) : BitVec 64 :=
  if k = 0 then ori64 (rd87 L) (cpOff 0) else addi64 (rd87 L) (cpOff k)

/-- A `.ws` `cta_group::1` `kind::f16` MMA issue with D at column `c`, A at `aT` (none: in shared
memory), the descriptor of the word `i`, the issuing CTA's group, accumulate flag `acc`, every
output lane enabled and the shared descriptors of the words `aw`, `bw`; or undefined
behaviour. -/
@[expose]
def MmaEv (L : Launch) (g c : Nat) (aT : Option Nat) (i : Nat) (acc : Bool) (aw bw : Nat)
    (e : Event) : Prop :=
  (∃ s, e.kind = .tc (.mma c s acc [0, 0, 0, 0]) ∧ s.aTmem = aT ∧
    TcMma.decode .one true .f16 i = some s.descriptor ∧
    (∃ ctas, L.ctaGroup (g / L.block) s.descriptor.group = some ctas ∧
      ctas.head? = some s.lowCta ∧ ctas.getLast? = some s.highCta) ∧
    TcShared.decode aw = some s.a ∧ TcShared.decode bw = some s.b) ∨ ∃ f, e.kind = .ub f

/-- PV MMA `k`'s accumulate flag: the block counter is nonzero for the first two, set after. -/
@[expose]
def pvAcc (cnt : BitVec 64) (k : Nat) : Bool :=
  if k < 2 then scmpi .ne .b (sel (scmpi .ne .b cnt 0) (i32 1) (i32 0)) 0 else true

/-- The query map's box: 64 two-byte columns by 64 rows, 128-byte swizzle. -/
@[expose]
def QBox {n : Nat} (d : TensorDescriptor.Descriptor n) : Prop :=
  TensorTile.count d.box 0 = 64 ∧ TensorTile.rows d.box = 64 ∧ d.format.bytes = 2 ∧
    d.swizzle = .b128

/-- The MMA warp's site predicate and event successor. -/
@[expose, reducible]
def sites (P : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := init
  pc := (·.site.pc)
  AtD d t := t.pc = d.site.pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧
    Holds t.regs (facts P L g d)
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk d := V5.Cert.SiteGuardTrue (facts P L g d)
  guardOk_sound ha hg := V5.guardHolds_of_facts ha.2.2.2.2 hg
  inv := fun _ => True
  next := succ P L g

/-- Every firing of this site's instruction satisfies the event property. -/
@[expose]
def SiteFires (P : Params) (L : Launch) (g : Nat) (d : D) (Q : Event → Prop) : Prop :=
  ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
    (sites P L g).AtD d t → (sites P L g).inv d → kernel.code[d.site.pc]? = some ins →
    Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o → Q e

/-- The event kind of each site. -/
@[expose]
def EvK (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .elect => (∃ inst ld, e.kind = .elect (2 ^ 32 - 1) inst ld) ∨ ∃ f, e.kind = .ub f
  | .loadTopk | .loadExtra => (∃ a bs, e.kind = .nc a bs) ∨ ∃ f, e.kind = .ub f
  | .trap => ∃ f, e.kind = .ub f
  | .qLoad k =>
      (∃ a s, e.kind = .tensorIssue a s ∧ s.mbar = smLoc L g (qTmaW L) 0 ∧
        TensorTransfer.bytes s.descriptor = 8192 ∧
        s.sharedBase = ⟨.shared, g / L.block, L.sharedBase + 8192 * k.val⟩ ∧ QBox s.descriptor ∧
        (∃ b, L.paramObjects (param "1") = some (mapParam, b) ∧
          L.tensorMaps (b + 128) = some ⟨s.outer, s.descriptor⟩) ∧
        s.rows = none ∧ BoxOrigin s.origin [64 * k.val, 0, ctaidX L g, ctaidY L g]) ∨
        ∃ f, e.kind = .ub f
  | .qArrive => e.kind = .arrive (smLoc L g (qTmaW L) 0) 65536 1 true .cta
  | .qWait => PollEv L g (qTmaW L) (i32 0) e
  | .qCopyWait => PollEv L g (qUtccpW L) (i32 0) e
  | .qFence | .qCopyFence | .kvFence | .soFence => e.kind = .tc .fenceAfter
  | .qCopy k =>
      (∃ s, e.kind = .tc (.cp s) ∧ s.shape = .s128x256b ∧ s.fmt = none ∧ s.address = cpCol k ∧
        L.ctaGroup (g / L.block) .one = some s.ctas ∧
        TcShared.decode (cpW L k).toNat = some s.src) ∨ ∃ f, e.kind = .ub f
  | .qCopyCommit => CommitEv L g (qUtccpW L) e
  | .kvWait => PollEv L g (readyW L d.pha) (parW d.par) e
  | .soWait => PollEv L g (soW L d.pha) (parW d.par) e
  | .qk k => MmaEv L g qkCol (some (cpCol k)) qkIdesc (k.val != 0) (qkBW L d.pha k).toNat
      (qkBW L d.pha k).toNat e
  | .pv k => MmaEv L g (pvCol k) none pvIdesc (pvAcc d.cnt k) (pvAW L k).toNat
      (pvBW L d.pha k).toNat e
  | .qkCommit => CommitEv L g (qkW L d.pha) e
  | .pvCommit => CommitEv L g (svW L d.pha) e
  | .outBar => e.kind = .bar 12 none .sync
  | .exit => e.kind = .exit
  | .leave _ => True

/-- **The event-shape table of the MMA warp**: the site's pc and kind. -/
@[expose]
def Ev (L : Launch) (g : Nat) (d : D) (e : Event) : Prop := e.pc = d.site.pc ∧ EvK L g d e

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A role mbarrier word at a multiple of 8 above the shared base is 8-byte aligned. -/
theorem sbw_m8 (hp : Pre P L m) {c : Nat} (hc : c % 8 = 0) :
    (truncBits 32 (truncBits 32 (addi (sbw L) c) + BitVec.ofInt 64 0)).toNat % 8 = 0 := by
  have h1 := hp.sharedAlignment
  have h2 := hp.sharedBase
  have h3 := hp.sharedRange
  unfold sharedBytes at h3
  simp only [addi, r32, i32, sbw, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]
  omega

/-- A cluster-addressed mbarrier register holding a 32-bit word: the object at `smLoc` of the
thread's CTA when the address is a multiple of 8. -/
theorem mbarClusterLoc_bits {t : TState} {r : Nat} {x : BitVec 64}
    (hr : t.regs r = some (.bits 32 x))
    (h8 : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 0)).toNat % 8 = 0) :
    mbarClusterLoc L g t r 0 = .ok (smLoc L g x 0) := by
  simp [mbarClusterLoc, sharedEffAddr, readReg, readBits, hr, smLoc, bind, Except.bind,
    pure, Except.pure]
  simpa using h8

variable {P : Params} {m : Mem0}

/-- The commit resolves within the issuing CTA in a launch of one-CTA clusters. -/
private theorem resolveOneExact (hp : Pre P L m) {c : Nat} (hc : c < L.grid) (a : Nat) :
    TcCommit.resolve L .one c ⟨.shared, c, a⟩ (BitVec.ofNat 16 (2 ^ L.rankOfCta c)) =
      some ⟨.one, ⟨.shared, c, a⟩, 1, c, 1⟩ := by
  have hs : ∀ k, (L.clusterPlaces k).shape = ⟨1, 1, 1⟩ := fun k => by
    rw [hp.clusterPlaces]
    rfl
  have hn : c < L.nclusters := by rw [hp.nclusters]; exact hc
  have hv := hp.launchValid.1
  simp [TcCommit.resolve, hv, hc, Launch.clusterOfCta_unit hs hn,
    Launch.clusterStart_unit hs, Launch.clusterSizeOf_unit hs, Launch.rankOfCta_unit hs hn]

/-- The address register determines the sole target of a one-CTA commit. -/
private theorem commitEvent (hp : Pre P L m) {A : List Assumption} {g base pc : Nat}
    {t : TState} {e : Event} {o : Option TState} {x : BitVec 64} {w : Nat}
    (hb : t.regs base = some (.bits w x))
    (hf : Fires pc (eventTmpl A L g t (.tcCommit .one base 0 none)) e o) :
    CommitEv L g x e := by
  simp only [eventTmpl, tcCommitTmpl, mbarClusterLoc, sharedEffAddr, readReg, hb, readBits,
    bind, Except.bind, pure, Except.pure] at hf
  by_cases hg : g < L.threads
  · simp only [hg, ↓reduceIte] at hf
    split_ifs at hf
    · have hr := resolveOneExact hp (cta_lt hp hg) (smLoc L g x 0).addr
      simp only [smLoc] at hr
      simp only [hr, ofExec, Fires] at hf
      refine .inl ⟨_, congrArg Event.kind hf.1, rfl, rfl, ?_⟩
      intro rank l ht
      simp only [TcCommit.target] at ht
      split_ifs at ht with hrank
      cases ht
      have hz : rank.val = 0 := Nat.lt_one_iff.mp hrank.1
      simp [hz]
    · exact .inr ⟨_, congrArg Event.kind hf.1⟩
  · simp only [hg, ↓reduceIte, ofExec, Fires] at hf
    exact .inr ⟨_, congrArg Event.kind hf.1⟩

/-- A 64-bit register read of a 64-bit word the facts give. -/
theorem readBits64_of {t : TState} {r : Nat} {x : BitVec 64} (h : t.regs r = some (.bits 64 x)) :
    readBits L g t 64 (.reg r) = .ok x := by
  have hx : x.toNat % 18446744073709551616 = x.toNat := Nat.mod_eq_of_lt x.isLt
  simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure, truncBits, hx]

/-- A register read of a word the facts give. -/
theorem readBits_of {t : TState} {r w : Nat} {x : BitVec 64} (h : t.regs r = some (.bits w x)) :
    readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure]

/-- The four output-lane mask words `0`. -/
theorem mask0_read {t : TState} :
    [Opnd.imm 0, .imm 0, .imm 0, .imm 0].mapM (readBits L g t 32) = .ok [0, 0, 0, 0] := rfl

/-- The form of the role's MMAs: `.ws`, `cta_group::1`, `kind::f16`, a register descriptor and
enable predicate, the masks `0`. -/
structure MmaForm (m : TcMmaInstr) (rI re : Nat) : Prop where
  rule : m.rule = some .threadTc
  group : m.group = .one
  ws : m.ws = true
  kind : m.kind = .f16
  idesc : m.idesc = .reg rI
  enable : m.enableD = .reg re
  mask : m.mask = [.imm 0, .imm 0, .imm 0, .imm 0]

/-- Operand resolution records the decoded descriptors and CTA endpoints. -/
private theorem specWords {issuer : Nat} {da db : TcShared.Descriptor}
    {desc : TcMma.Descriptor} {spec : TcMma.OperandSpec}
    (h : TcMma.makeOperands L issuer desc da db = some spec) :
    ∃ ctas lo hi, L.ctaGroup issuer desc.group = some ctas ∧
      ctas.head? = some lo ∧ ctas.getLast? = some hi ∧
      spec = ⟨desc, da, db, lo, hi, none, {}⟩ := by
  unfold TcMma.makeOperands at h
  cases hc : L.ctaGroup issuer desc.group with
  | none => simp [hc] at h
  | some ctas =>
    cases hlo : ctas.head? <;> cases hhi : ctas.getLast? <;> simp [hc, hlo, hhi] at h
    exact ⟨ctas, _, _, rfl, hlo, hhi, h.symm⟩

private theorem offsetZero (a : Nat) : tmemOffset a 0 = .ok a := by
  have h : a % 2 ^ 16 + 0 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  simpa using PTX.V5.Core.tmemOffset_of (off := 0) h

set_option maxRecDepth 100000 in
/-- **An MMA with A in Tensor Memory at `[ta]`**: its fields from the register facts. -/
theorem mmaTmem_ev {A : List Assumption} {t : TState} {m : TcMmaInstr} {ta rI re rb : Nat}
    {xd xa xi xb : BitVec 64} {acc : Bool} {pc : Nat} {e : Event} {o : Option TState}
    {c a i : Nat} {wb : BitVec 64}
    (hf : Fires pc (eventTmpl A L g t (.tcMma m)) e o) (hF : MmaForm m rI re)
    (hmA : m.a = .tmem ta 0) (hmB : m.bdesc = .reg rb)
    (hd : t.regs m.d = some (.bits 32 xd)) (hA : t.regs ta = some (.bits 32 xa))
    (hI : t.regs rI = some (.bits 32 xi)) (he : t.regs re = some (.pred acc))
    (hB : t.regs rb = some (.bits 64 xb)) (hw : xb = wb)
    (hc : (truncBits 32 xd).toNat = c) (ha : (truncBits 32 xa).toNat = a)
    (hi : (truncBits 32 xi).toNat = i) : MmaEv L g c (some a) i acc wb.toNat wb.toNat e := by
  subst xb
  have hen : mmaEnable t m.enableD = .ok acc := by
    rw [hF.enable]
    exact V5.Core.mmaEnable_reg he
  have hmask : m.mask.mapM (readBits L g t 32) = .ok [0, 0, 0, 0] := by
    rw [hF.mask]
    exact mask0_read
  have hlen : m.mask.length = 4 * m.group.size := by rw [hF.mask, hF.group]; rfl
  simp only [eventTmpl, tcTmpl, mmaTmpl, hF.rule, hmA, hmB, hF.idesc, mmaTmemTmpl,
    readBits_of hd, readBits_of hA, readBits_of hI, readBits64_of hB, offsetZero,
    hlen, hmask, hen, hc, ha, hi, hF.group, hF.ws, hF.kind, ↓reduceIte, bind, Except.bind,
    pure, Except.pure] at hf
  repeat' split at hf
  all_goals simp only [ofExec] at hf
  all_goals first
    | exact .inr ⟨_, congrArg Event.kind hf.1⟩
    | rename_i spec hs
      obtain ⟨ctas, lo, hi, hctas, hlo, hhi, rfl⟩ := specWords hs
      exact .inl ⟨_, congrArg Event.kind hf.1, rfl, by assumption, ⟨ctas, hctas, hlo, hhi⟩,
        by assumption, by assumption⟩

set_option maxRecDepth 100000 in
/-- **An MMA with A in shared memory**: its fields from the register facts. -/
theorem mmaSmem_ev {A : List Assumption} {t : TState} {m : TcMmaInstr} {ra rI re rb : Nat}
    {xd xi xa xb : BitVec 64} {acc : Bool} {pc : Nat} {e : Event} {o : Option TState}
    {c i : Nat} {wa wb : BitVec 64}
    (hf : Fires pc (eventTmpl A L g t (.tcMma m)) e o) (hF : MmaForm m rI re)
    (hmA : m.a = .smem (.reg ra)) (hmB : m.bdesc = .reg rb)
    (hd : t.regs m.d = some (.bits 32 xd)) (hI : t.regs rI = some (.bits 32 xi))
    (he : t.regs re = some (.pred acc))
    (hA : t.regs ra = some (.bits 64 xa)) (hB : t.regs rb = some (.bits 64 xb))
    (hwa : xa = wa) (hwb : xb = wb)
    (hc : (truncBits 32 xd).toNat = c) (hi : (truncBits 32 xi).toNat = i) :
    MmaEv L g c none i acc wa.toNat wb.toNat e := by
  subst xa xb
  have hen : mmaEnable t m.enableD = .ok acc := by
    rw [hF.enable]
    exact V5.Core.mmaEnable_reg he
  have hmask : m.mask.mapM (readBits L g t 32) = .ok [0, 0, 0, 0] := by
    rw [hF.mask]
    exact mask0_read
  have hlen : m.mask.length = 4 * m.group.size := by rw [hF.mask, hF.group]; rfl
  simp only [eventTmpl, tcTmpl, mmaTmpl, hF.rule, hmA, hmB, hF.idesc, mmaSmemTmpl,
    readBits_of hd, readBits_of hI, readBits64_of hA, readBits64_of hB, hlen,
    hmask, hen, hc, hi, hF.group, hF.ws, hF.kind, ↓reduceIte, bind, Except.bind,
    pure, Except.pure] at hf
  repeat' split at hf
  all_goals simp only [ofExec] at hf
  all_goals first
    | exact .inr ⟨_, congrArg Event.kind hf.1⟩
    | rename_i spec hs
      obtain ⟨ctas, lo, hi, hctas, hlo, hhi, rfl⟩ := specWords hs
      exact .inl ⟨_, congrArg Event.kind hf.1, rfl, by assumption, ⟨ctas, hctas, hlo, hhi⟩,
        by assumption, by assumption⟩

/-- **A `128x256b` copy to `[ta]`**: its fields from the register fact. -/
theorem cp_ev {A : List Assumption} {t : TState} {ta rs : Nat} {x xs w : BitVec 64}
    {pc : Nat} {e : Event} {o : Option TState} {c : Nat}
    (hf : Fires pc (eventTmpl A L g t (.tcCp .one .s128x256b ta (.reg rs) none)) e o)
    (hA : t.regs ta = some (.bits 32 x)) (hS : t.regs rs = some (.bits 64 xs)) (hw : xs = w)
    (hc : (truncBits 32 x).toNat = c) :
    (∃ s, e.kind = .tc (.cp s) ∧ s.shape = .s128x256b ∧ s.fmt = none ∧ s.address = c ∧
        L.ctaGroup (g / L.block) .one = some s.ctas ∧ TcShared.decode w.toNat = some s.src) ∨
      ∃ f, e.kind = .ub f := by
  subst xs c
  simp only [eventTmpl, tcTmpl, readBits_of hA, readBits64_of hS, bind, Except.bind,
    pure, Except.pure] at hf
  repeat' split at hf
  all_goals simp only [ofExec] at hf
  all_goals first
    | exact .inr ⟨_, congrArg Event.kind hf.1⟩
    | exact .inl ⟨_, congrArg Event.kind hf.1, rfl, rfl, rfl, by assumption, by assumption⟩

private theorem nextFromTc {t u : TState} {x : Exec Tmpl} {pc : Nat} {e : Event}
    (h : EventFrame.AllOk (fun tm => ∃ k, tm = .tc k (PTX.next t)) x)
    (hf : Fires pc (ofExec x) e (some u)) : u = PTX.next t := by
  obtain ⟨_, ⟨_, rfl⟩, hfire⟩ := V5.Core.allOk_fires_some h hf
  exact Option.some.inj hfire.2

/-- A continuing MMA issue advances one instruction. -/
private theorem mmaNext {A : List Assumption} {L : Launch} {g pc : Nat}
    {t u : TState} {mi : TcMmaInstr} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.tcMma mi)) e (some u)) : u = PTX.next t := by
  simp only [eventTmpl, tcTmpl, mmaTmpl] at hf
  split at hf
  · simp only [mmaSmemTmpl] at hf
    refine nextFromTc ?_ hf
    repeat' first | (apply EventFrame.allOk_bind; intro _) | split | exact ⟨_, rfl⟩ | exact trivial
  · simp only [mmaTmemTmpl] at hf
    refine nextFromTc ?_ hf
    repeat' first | (apply EventFrame.allOk_bind; intro _) | split | exact ⟨_, rfl⟩ | exact trivial
  · simp only [Fires] at hf
    cases hf.2

/-- A continuing Tensor Core copy advances one instruction. -/
private theorem copyNext {A : List Assumption} {L : Launch} {g pc ta : Nat}
    {t u : TState} {group : CtaGroup} {shape : TcCpShape} {sd : Opnd}
    {fmt : Option TcCpFmt} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.tcCp group shape ta sd fmt)) e (some u)) :
    u = PTX.next t := by
  obtain ⟨_, _, hu⟩ := V5.Core.fires_tcCp hf
  exact hu

set_option hygiene false in
/-- Open the shape obligation of a concrete site: the facts `hF`, the pc `hpc`, the instruction
by its lookup, and the table's row. -/
macro "shape_open" : tactic => `(tactic| (
  intro t ins e o hat _ hc hf
  obtain ⟨hpc, -, -, -, hF⟩ := hat
  try dsimp only [sites, facts, Site.pc, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two] at hpc hc hF ⊢
  try simp only [Nat.reduceMul, Nat.reduceAdd, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff,
    Fin.isValue, Fin.val_ofNat, Nat.reduceMod] at hpc hc hF ⊢
  obtain rfl := Option.some.inj (hc.symm.trans (by cert_code))
  try simp only [EvK, PollEv, CommitEv]))

set_option hygiene false in
/-- A register's fact at an opened site. -/
macro "rg " r:num : term => `(holds_mem hF (mem_factsFrom (r := $r) (by decide)))

set_option hygiene false in
/-- A register's fact at an opened site, the register found by unification. -/
macro "rg_" : term => `(holds_mem hF (mem_factsFrom (by decide)))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's ledger classes

The definitions of `Mma/Ledger.lean`, apart from its step facts (the glued machine's classes
`Cls` import only these). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

noncomputable section

/-- The event classes of the ledger. -/
inductive Cnt where
  /-- TMA tensor copies issued. -/
  | tma
  /-- mbarrier arrivals on an object. -/
  | arrive (l : Loc)
  /-- Successful polls of an object. -/
  | acq (l : Loc)
  /-- `tcgen05.cp` copies. -/
  | cp
  /-- Tensor Core commits to an object. -/
  | commit (l : Loc)
  /-- MMA issues. -/
  | mma
  /-- Named-barrier arrivals on an id. -/
  | bar (id : Nat)
  /-- Elections. -/
  | elect
  /-- Undefined behaviour (the reference invariant is guarded by none so far). -/
  | ub
  deriving DecidableEq, Repr

/-- An event at a pc of the role's code. -/
@[expose]
def inRole (e : Event) : Bool := decide (1853 ≤ e.pc ∧ e.pc ≤ 2160)

/-- The class of an event's kind, if any (a failed poll and a fence are in none). -/
@[expose]
def kindOf (e : Event) : Option Cnt :=
  match e.kind with
  | .tensorIssue .. => some .tma
  | .arrive m .. => some (.arrive m)
  | .wait m _ true .. => some (.acq m)
  | .tc (.cp _) => some .cp
  | .tc (.commit s) => some (.commit s.mbar)
  | .tc (.mma ..) => some .mma
  | .bar i .. => some (.bar i)
  | .elect .. => some .elect
  | .ub _ => some .ub
  | _ => none

/-- **The classes of an event**: its kind class, at a pc of the role. -/
@[expose]
def cls (c : Cnt) (e : Event) : Bool := inRole e && decide (kindOf e = some c)

/-- An event outside the role's pcs is in no class. -/
theorem cls_of_not_inRole {e : Event} (h : inRole e = false) (c : Cnt) : cls c e = false := by
  simp [cls, h]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's events by state: the election, the length reads and the query

One declaration per site family (`shape_open`, then the inversion lemma of its instruction). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem shapeAt_elect (d : D) (hs : d.site = .elect) : SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  shape_open
  have hm := readBits_of (L := L) (g := g) (rg 794)
  simp only [eventTmpl, warpTmpl_elect, electTmpl, hm] at hf
  split_ifs at hf
  · obtain ⟨inst, ld, rfl, -⟩ := hf
    exact .inl ⟨inst, ld, rfl⟩
  · exact .inr ⟨_, congrArg Event.kind hf.1⟩

theorem shapeAt_loadTopk (d : D) (hs : d.site = .loadTopk) : SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  shape_open
  exact ncLoad_event hf

theorem shapeAt_loadExtra (d : D) (hs : d.site = .loadExtra) :
    SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  shape_open
  exact ncLoad_event hf

theorem shapeAt_trap (d : D) (hs : d.site = .trap) : SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  shape_open
  simp only [eventTmpl, Fires] at hf
  exact ⟨_, congrArg Event.kind hf.1⟩

/-- A 32-bit destination register as a cluster shared address of the thread's CTA. -/
private theorem dst_loc {t : TState} {r : Nat} {x : BitVec 64} (hr : t.regs r = some (.bits 32 x)) :
    sharedEffAddr L g t true r 0 = .ok ⟨.shared, g / L.block, (truncBits 32 x).toNat⟩ := by
  simp [sharedEffAddr, readReg, hr, readBits, bind, Except.bind, pure, Except.pure, truncBits]

/-- The query tile's byte `n` as a 32-bit word. -/
private theorem qDst (hp : Pre P L m) {n : Int} (h0 : 0 ≤ n) (hn : n < 65536) :
    (truncBits 32 (Word.addi (sbw L) n)).toNat = L.sharedBase + n.toNat := by
  have h1 := hp.sharedBase
  have h3 := hp.sharedRange
  unfold sharedBytes at h3
  simp only [Word.addi, Word.r32, Word.i32, sbw, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

private theorem qDst0 (hp : Pre P L m) : (truncBits 32 (sbw L)).toNat = L.sharedBase + 0 := by
  have h1 := hp.sharedBase
  have h3 := hp.sharedRange
  unfold sharedBytes at h3
  simp only [sbw, truncBits, BitVec.toNat_ofNat]
  omega

/-- The query tile's four origin coordinates are the signed low words of its operands. -/
private theorem queryOrigin {t : TState} {dst mb a : Nat}
    {map : Opnd} {r0 r1 r2 r3 x0 x1 x2 x3 : Nat} {s : TensorCopy.Spec}
    (hcopy : tensorLoadCopy L g t true false dst 0 map [.reg r0, .reg r1, .reg r2, .reg r3]
      mb 0 .tile = .ok (a, s))
    (h0 : t.regs r0 = some (b32 x0)) (h1 : t.regs r1 = some (b32 x1))
    (h2 : t.regs r2 = some (b32 x2)) (h3 : t.regs r3 = some (b32 x3))
    (hx0 : x0 < 2 ^ 31) (hx1 : x1 < 2 ^ 31) (hx2 : x2 < 2 ^ 31) (hx3 : x3 < 2 ^ 31) :
    BoxOrigin s.origin [x0, x1, x2, x3] := by
  unfold tensorLoadCopy at hcopy
  simp only [List.mapM_cons, List.mapM_nil, V5.Core.readBits_b32 h0 (by omega),
    V5.Core.readBits_b32 h1 (by omega), V5.Core.readBits_b32 h2 (by omega),
    V5.Core.readBits_b32 h3 (by omega), bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw, Bool.false_eq_true, ↓reduceIte] at hcopy
  rcases hm : tensorMap L g t map [.reg r0, .reg r1, .reg r2, .reg r3] .tile with
    f | ⟨mapAddr, outer, descriptor⟩ <;> rw [hm] at hcopy
  · cases hcopy
  rcases hd : sharedEffAddr L g t true dst 0 with f | loc <;> simp only [hd] at hcopy
  · cases hcopy
  repeat' (split at hcopy <;> try (cases hcopy; done))
  cases hcopy
  have coord {x : Nat} (hx : x < 2 ^ 31) :
      (BitVec.ofNat 32 (BitVec.ofNat 64 x).toNat).toInt = x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact V5.Core.toInt_ofNat_lt32 hx
  intro i
  rcases i with ⟨_ | _ | _ | _ | i, hi⟩
  · exact coord hx0
  · exact coord hx1
  · exact coord hx2
  · exact coord hx3
  · rfl

/-- A query load: its issue on `bar_q_tma` of the query map's 8192-byte box to byte `c` of the
workspace, or undefined behaviour. -/
theorem qLoad_ev (hp : Pre P L m) {t : TState} {dst r0 : Nat} {pol : Option Opnd}
    {pc : Nat} {e : Event} {o : Option TState} {x : BitVec 64} {c k : Nat} (hk : k < 8)
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensor true false dst 0 (.reg 3058) [.reg r0, .reg 812, .reg 459, .reg 460] 811 0 none
        .tile pol)) e o)
    (hr0 : t.regs r0 = some (b32 (64 * k))) (hr1 : t.regs 812 = some (b32 0))
    (hr2 : t.regs 459 = some (b32 (ctaidX L g))) (hr3 : t.regs 460 = some (b32 (ctaidY L g)))
    (hm : t.regs 3058 = some (.bits 64 (BitVec.ofNat 64 (P.param1Base + 128))))
    (hb : t.regs 811 = some (.bits 32 (Word.addi (sbw L) 222776)))
    (hdr : t.regs dst = some (.bits 32 x)) (hx : (truncBits 32 x).toNat = L.sharedBase + c) :
    (∃ a s, e.kind = .tensorIssue a s ∧ s.mbar = smLoc L g (qTmaW L) 0 ∧
      TensorTransfer.bytes s.descriptor = 8192 ∧
      s.sharedBase = ⟨.shared, g / L.block, L.sharedBase + c⟩ ∧ QBox s.descriptor ∧
      (∃ b, L.paramObjects (param "1") = some (mapParam, b) ∧
        L.tensorMaps (b + 128) = some ⟨s.outer, s.descriptor⟩) ∧
      s.rows = none ∧ BoxOrigin s.origin [64 * k, 0, ctaidX L g, ctaidY L g]) ∨
      ∃ f, e.kind = .ub f := by
  by_cases hk : ∃ a s, e.kind = .tensorIssue a s
  · obtain ⟨a, s, hk⟩ := hk
    have hcp := tensorIssueCopy hf hk
    obtain ⟨hma, hmb, d, hd, -, hdesc, hrows⟩ := tensorLoadCopy_ok hcp
    have hlt := (ctaid_lt hp g)
    have hsq := hp.sqLt
    have hb4 := hp.bLt
    have hsb := TensorCopy.tensorLoadCopy_dst hcp
    rw [dst_loc hdr, hx] at hsb
    rw [tensorMapAddress_regBits hm] at hma
    obtain rfl := (Except.ok.inj hma).symm
    have h64 : (BitVec.ofNat 64 (P.param1Base + 128)).toNat = P.param1Base + 128 := by
      have := hp.param1Range
      simp only [BitVec.toNat_ofNat]
      omega
    rw [h64] at hd
    simp only [TensorMode.transfer] at hdesc
    have hmap : L.tensorMaps (P.param1Base + 128) = some ⟨s.outer, s.descriptor⟩ := by
      rw [hd, ← hdesc]
    rw [hp.mapQBind] at hd
    have hq := Option.some.inj hd
    have hb' := congrArg (fun y : (n : Nat) × TensorDescriptor.Descriptor n =>
      (TensorTransfer.bytes y.2, TensorTile.count y.2.box 0, TensorTile.rows y.2.box,
        y.2.format.bytes, y.2.swizzle)) hq
    simp only [Prod.mk.injEq] at hb'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hb'
    rw [← hdesc] at h1 h2 h3 h4 h5
    refine .inl ⟨_, s, hk, ?_, ?_, (Except.ok.inj hsb).symm, ⟨?_, ?_, ?_, ?_⟩,
      ⟨⟨_, hp.param1Object, hmap⟩, hrows.mpr rfl, ?_⟩⟩
    · simp only [↓reduceIte] at hmb
      rw [mbarClusterLoc_bits hb (sbw_m8 hp (c := 222776) (by decide))] at hmb
      exact (Except.ok.inj hmb).symm
    · refine h1.symm.trans ?_
      simp [mapQ, encodeTiled, TensorTransfer.bytes, TensorTile.rows, TensorTile.rowsOf,
        TensorTile.count, TensorTile.step, TensorDescriptor.Format.bytes]
    · refine h2.symm.trans ?_
      simp [mapQ, encodeTiled, TensorTile.count, TensorTile.step]
    · refine h3.symm.trans ?_
      simp [mapQ, encodeTiled, TensorTile.rows, TensorTile.rowsOf, TensorTile.count,
        TensorTile.step]
    · refine h4.symm.trans ?_
      simp [mapQ, encodeTiled, TensorDescriptor.Format.bytes]
    · exact h5.symm
    · exact queryOrigin hcp hr0 hr1 hr2 hr3 (by omega) (by omega) (by omega) (by omega)
  · refine .inr ?_
    rcases tensorIssueAt (ca := true) (mbarClusterLoc_bits hb
      (sbw_m8 hp (c := 222776) (by decide))) hf with ⟨a, s, h, -⟩ | h
    · exact absurd ⟨a, s, h⟩ hk
    · exact h

theorem shapeAt_qLoad (hp : Pre P L m) (d : D) (hs : ∃ k, d.site = .qLoad k) :
    SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨k, hs⟩ := hs
  cases hs
  fin_cases k <;> shape_open
  · refine qLoad_ev hp ?_ hf ?_ (rg 812) (rg 459) (rg 460) (rg 3058) (rg 811) rg_ (qDst0 hp) <;>
      first | decide | exact rg_
  all_goals
    refine qLoad_ev hp ?_ hf ?_ (rg 812) (rg 459) (rg 460) (rg 3058) (rg 811) rg_
      (qDst hp (by decide) (by decide)) <;> first | decide | exact rg_

theorem shapeAt_qArrive (hp : Pre P L m) (d : D) (hs : d.site = .qArrive) :
    SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  shape_open
  exact arriveAt (by rw [hpc]; decide) (readBits_of (rg 827)) rfl
    (mbarLoc_word (rg 811) (sbw_m8 hp (c := 222776) (by decide))) hf

theorem shapeAt_qWait (d : D) (hs : d.site = .qWait) : SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  shape_open
  exact (pollAtWord (by rw [hpc]; decide) (rg 811) (rg 812) hf).imp id
    fun ⟨f, he, _⟩ => ⟨f, he⟩

theorem shapeAt_qCopyWait (d : D) (hs : d.site = .qCopyWait) :
    SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  shape_open
  exact (pollAtWord (by rw [hpc]; decide) (rg 843) (rg 812) hf).imp id
    fun ⟨f, he, _⟩ => ⟨f, he⟩

theorem shapeAt_fence (d : D)
    (hs : d.site = .qFence ∨ d.site = .qCopyFence ∨ d.site = .kvFence ∨ d.site = .soFence) :
    SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  rcases hs with hs | hs | hs | hs <;> cases hs <;> shape_open <;>
    (simp only [eventTmpl, Fires] at hf; exact congrArg Event.kind hf.1)

theorem shapeAt_qCopy (d : D) (hs : ∃ k, d.site = .qCopy k) : SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨k, hs⟩ := hs
  cases hs
  fin_cases k <;> shape_open <;> exact cp_ev hf rg_ rg_ rfl (by decide)

theorem shapeAt_qCopyCommit (hp : Pre P L m) (d : D) (hs : d.site = .qCopyCommit) :
    SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  shape_open
  exact commitEvent hp (rg 843) hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's events by state: the block loop, the CTA barrier and the exit

One declaration per site family (`shape_open`, then the inversion lemma of its instruction). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem shapeAt_kvWait (d : D) (hs : d.site = .kvWait) : SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  shape_open
  exact (pollAtWord (by rw [hpc]; decide) (rg 855) (rg 879) hf).imp id
    fun ⟨f, he, _⟩ => ⟨f, he⟩

theorem shapeAt_soWait (d : D) (hs : d.site = .soWait) : SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  shape_open
  exact (pollAtWord (by rw [hpc]; decide) (rg 878) (rg 879) hf).imp id
    fun ⟨f, he, _⟩ => ⟨f, he⟩

theorem shapeAt_qkCommit (hp : Pre P L m) (d : D) (hs : d.site = .qkCommit) :
    SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  shape_open
  exact commitEvent hp (rg 877) hf

theorem shapeAt_pvCommit (hp : Pre P L m) (d : D) (hs : d.site = .pvCommit) :
    SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  shape_open
  exact commitEvent hp (rg 883) hf

theorem shapeAt_qk (d : D) (hs : ∃ k, d.site = .qk k) : SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨k, hs⟩ := hs
  cases hs
  fin_cases k <;> shape_open <;>
    exact mmaTmem_ev hf ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rg_ rg_ rg_ rg_ rg_ rfl
      (by decide) (by decide) (by decide)

theorem shapeAt_pv (d : D) (hs : ∃ k, d.site = .pv k) : SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨k, hs⟩ := hs
  cases hs
  fin_cases k <;> shape_open <;>
    exact mmaSmem_ev hf ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rg_ rg_ rg_ rg_ rg_ rfl rfl
      (by decide) (by decide)

theorem shapeAt_outBar (hp : Pre P L m) (d : D) (hs : d.site = .outBar) :
    SiteFires P L g d (EvK L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  intro t ins e o hat _ hc hf
  have hid : t.regs 918 = some (.bits 32 12) :=
    holds_mem hat.2.2.2.2 (mem_factsFrom (show 918 ∈ Regs.liveBefore 2160 by decide +kernel))
  have hn : t.regs 919 = some (.bits 32 384) :=
    holds_mem hat.2.2.2.2 (mem_factsFrom (show 919 ∈ Regs.liveBefore 2160 by decide +kernel))
  change e.kind = .bar 12 none .sync
  simpa [hp.block] using congrArg Event.kind (ReturnV5.mmaBar hc hid hn hf).1

theorem shapeAt_exit (d : D) (hs : d.site = .exit) : SiteFires P L g d (EvK L g d) := by
  intro t ins e o _ _ hc hf
  have hp : (sites P L g).pc d = 3611 := by
    change d.site.pc = 3611
    rw [hs]
    rfl
  simpa only [EvK, hs] using congrArg Event.kind (ReturnV5.fired hp hc hf).1

theorem shapeAt_leave (d : D) {s : IdleSite} (hs : d.site = .leave s) :
    SiteFires P L g d (EvK L g d) := by
  intro t ins e o _ _ _ _
  simp only [EvK, hs]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's events by state

Every event a state of the MMA warp fires has the shape of its site (`Ev.lean`): the site files'
obligations, one per site family (`shape`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The event kind a state of the MMA warp fires is its site's. -/
theorem shapeK (hp : Pre P L m) (d : D) : SiteFires P L g d (EvK L g d) := by
  cases hs : d.site with
  | elect => exact shapeAt_elect d hs
  | loadTopk => exact shapeAt_loadTopk d hs
  | loadExtra => exact shapeAt_loadExtra d hs
  | trap => exact shapeAt_trap d hs
  | qLoad k => exact shapeAt_qLoad hp d ⟨k, hs⟩
  | qArrive => exact shapeAt_qArrive hp d hs
  | qWait => exact shapeAt_qWait d hs
  | qFence => exact shapeAt_fence d (.inl hs)
  | qCopy k => exact shapeAt_qCopy d ⟨k, hs⟩
  | qCopyCommit => exact shapeAt_qCopyCommit hp d hs
  | qCopyWait => exact shapeAt_qCopyWait d hs
  | qCopyFence => exact shapeAt_fence d (.inr (.inl hs))
  | kvWait => exact shapeAt_kvWait d hs
  | kvFence => exact shapeAt_fence d (.inr (.inr (.inl hs)))
  | qk k => exact shapeAt_qk d ⟨k, hs⟩
  | qkCommit => exact shapeAt_qkCommit hp d hs
  | soWait => exact shapeAt_soWait d hs
  | soFence => exact shapeAt_fence d (.inr (.inr (.inr hs)))
  | pv k => exact shapeAt_pv d ⟨k, hs⟩
  | pvCommit => exact shapeAt_pvCommit hp d hs
  | outBar => exact shapeAt_outBar hp d hs
  | exit => exact shapeAt_exit d hs
  | leave s => exact shapeAt_leave d hs

/-- **The event a state of the MMA warp fires is the event of its site, at its pc.** -/
theorem shape (hp : Pre P L m) {d : D} : SiteFires P L g d (Ev L g d) :=
  fun hat hi hc hf => ⟨PTX.Proof.fires_event_pc hf, shapeK hp d hat hi hc hf⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's obligation at the election

The lanes that lose the election walk to the idle code's first event (`lose_walk`); the elected
lane's walk is cut at pc 1866 (`lead_head`, `LeadParams.lean`), after which the branches on the
length pointers and the padded total reach the first length load, the second, the trap or the first
Q load, each one declaration (`lead_topk`, `lead_extra`, `lead_trap`, `lead_q0`). -/

/-! # The elected lane's parameter reads

After the election the elected lane reads the batch, the two length pointers and the two length
budgets from `param_0` (pcs 1858–1864) and forms the generic pointer to `param_1` (pc 1865). Each
read is a step of `seg_ldParam0` (`lead_b`, `lead_params`): the walk under the explicit launch
exceeds a declaration's heartbeats there. `lead_head` is the elected lane's walk from the election
to pc 1866 inside the batch, `lead_exit` its return beyond it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A register outside a list of facts stays outside after another register is set. -/
theorem fresh_cons {r d : Nat} {v : Value} {F : List (Nat × Value)} (hne : r ≠ d)
    (hF : ∀ q ∈ F, q.1 ≠ d) : ∀ q ∈ (r, v) :: F, q.1 ≠ d := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hne
  · exact hF q hq
set_option hygiene false in
theorem lead_params (hp : Pre P L m) (neg cnt pha par : BitVec 64) :
    ∃ n, Seg kernel Assumptions.all L g n 1861
      (factsFrom (Regs.liveBefore 1861)
        (valueOf P L g ⟨.elect, pw P.topk, pw P.extra_topk, neg, cnt, pha, par⟩)) 1866
      (factsFrom (Regs.liveBefore 1866)
        (valueOf P L g ⟨.elect, pw P.topk, pw P.extra_topk, neg, cnt, pha, par⟩)) := by
  have h0 : (2991, Value.ptr 64 false (.param (param "0")) 0) ∈ factsFrom (Regs.liveBefore 1861)
      (valueOf P L g ⟨.elect, pw P.topk, pw P.extra_topk, neg, cnt, pha, par⟩) :=
    mem_factsFrom (r := 2991) (by decide)
  have h1 : (2990, Value.ptr 64 false (.param (param "1")) 0) ∈ factsFrom (Regs.liveBefore 1861)
      (valueOf P L g ⟨.elect, pw P.topk, pw P.extra_topk, neg, cnt, pha, par⟩) :=
    mem_factsFrom (r := 2990) (by decide)
  refine ⟨_, (seg_ldParam0 (g := g) (pc := 1861) (w := 64) (off := 80) (d := 3004)
    (x := P.topkLenBase.getD 0) (ty := .int .b 64) hp
      (by rw [show kernel.code[1861]? = _ from (mla_code% 1861)]; rfl)
    (by simp [p0fields]) h0 (by fresh_fact) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl).comp ((seg_ldParam0 (g := g) (pc := 1862) (w := 32) (off := 40)
    (d := 2957) (x := P.topk) (ty := .int .b 32) hp
      (by rw [show kernel.code[1862]? = _ from (mla_code% 1862)]; rfl)
    (by simp [p0fields]) (List.mem_cons_of_mem _ h0) (fresh_cons (by decide) (by fresh_fact))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl).comp
    ((seg_ldParam0 (g := g) (pc := 1863) (w := 64) (off := 144) (d := 3005)
    (x := P.extraTopkLenBase.getD 0) (ty := .int .b 64) hp
      (by rw [show kernel.code[1863]? = _ from (mla_code% 1863)]; rfl)
    (by simp [p0fields]) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h0))
    (fresh_cons (by decide) (fresh_cons (by decide) (by fresh_fact)))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl).comp
    ((seg_ldParam0 (g := g) (pc := 1864) (w := 32) (off := 120) (d := 2958)
    (x := P.extra_topk) (ty := .int .b 32) hp
      (by rw [show kernel.code[1864]? = _ from (mla_code% 1864)]; rfl)
    (by simp [p0fields])
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h0)))
    (fresh_cons (by decide) (fresh_cons (by decide) (fresh_cons (by decide) (by fresh_fact))))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl).comp (n := 1) ?_)))⟩
  intro t ht
  have htR := atHolds ht
  refine ⟨_, run_cvtaParam (pc := 1865) (mla_code% 1865) ht (holds_mem htR
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ h1))))), ?_⟩
  have ha := At.set (r := 3006) (v := .ptr 64 true (.param (param "1")) 0) ht
    (fresh_cons (by decide) (fresh_cons (by decide) (fresh_cons (by decide)
      (fresh_cons (by decide) (by fresh_fact)))))
  refine At.mono ha (holds_of_pointwise fun r hr => ?_)
  have hR := atHolds ha
  simp only [show Regs.liveBefore 1866 = [459, 460, 2957, 2958, 3004, 3005, 3006] from rfl,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact holds_mem hR (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_factsFrom (by decide)))))))
  · exact holds_mem hR (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_factsFrom (by decide)))))))
  · exact holds_mem hR (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))))
  · exact holds_mem hR (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact holds_mem hR (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  · exact holds_mem hR (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · exact holds_mem hR (List.mem_cons_self ..)
/-- The facts after the batch read (pc 1859). -/
noncomputable abbrev F1859 (P : Params) (L : Launch) (g : Nat) (l0 l1 neg cnt pha par : BitVec 64) :
    List (Nat × Value) :=
  (795, .bits 32 (BitVec.ofNat 64 (leNat P.b 0 (32 / 8)))) ::
    factsFrom (Regs.liveBefore 1858) (valueOf P L g ⟨.elect, l0, l1, neg, cnt, pha, par⟩)

abbrev electRegs (leader : Nat) (facts : List (Nat × Value)) :=
  (Regs.reg_elect_6_dst0, Value.bits 32 (BitVec.ofNat 64 leader)) :: facts

/-- The elected lane from the election to the batch read. -/
theorem lead_b (hp : Pre P L m) (l0 l1 neg cnt pha par : BitVec 64) (ld : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n 1854 ((Regs.reg_elect_6_dst1, Value.pred true) ::
      electRegs ld (facts P L g ⟨.elect, l0, l1, neg, cnt, pha, par⟩)) 1859
      (F1859 P L g l0 l1 neg cnt pha par) := by
  refine certThen (q := 1858) (H := factsFrom (Regs.liveBefore 1858)
    (valueOf P L g ⟨.elect, l0, l1, neg, cnt, pha, par⟩)) ?_ ⟨1, ?_⟩
  · cert_span using (intro t h; cert_path h)
  · exact seg_ldParam0 (g := g) (pc := 1858) (w := 32) (off := 0) (d := 795) (x := P.b)
      (ty := .int .b 32) hp
      (by rw [show kernel.code[1858]? = _ from (mla_code% 1858)]; rfl) (by simp [p0fields])
      (mem_factsFrom (r := 2991) (by decide)) (by fresh_fact) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl rfl

private abbrev batchGuardReg : Nat := 58

private abbrev batchGuardFacts (P : Params) (L : Launch) (g : Nat)
    (l0 l1 neg cnt pha par : BitVec 64) :=
  (batchGuardReg, Value.pred (Word.scmp .ge .s (r2W L g) (pw P.b))) ::
    F1859 P L g l0 l1 neg cnt pha par

private theorem batchGuardStep (l0 l1 neg cnt pha par : BitVec 64) :
    Seg kernel Assumptions.all L g 1 1859 (F1859 P L g l0 l1 neg cnt pha par) 1860
      (batchGuardFacts P L g l0 l1 neg cnt pha par) := by
  intro t ht
  cert_path ht

private theorem batchInside (l0 l1 neg cnt pha par : BitVec 64)
    (h : ¬ Word.scmp Cmp.ge IType.s (r2W L g) (pw P.b) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1859 (F1859 P L g l0 l1 neg cnt pha par) 1861
      (factsFrom (Regs.liveBefore 1861)
        (valueOf P L g ⟨.elect, pw P.topk, pw P.extra_topk, neg, cnt, pha, par⟩)) := by
  let F := batchGuardFacts P L g l0 l1 neg cnt pha par
  have hmem : (batchGuardReg, Value.pred false) ∈ F := by
    rw [← Bool.eq_false_iff.mpr h]
    exact List.mem_cons_self
  have hbranch : Seg kernel Assumptions.all L g 1 1860 F 1861 F :=
    exactBranch (pred := batchGuardReg) false (mla_code% 1860) bra_rule noSegments.segFreePc hmem
  refine ⟨2, ((batchGuardStep l0 l1 neg cnt pha par).comp hbranch).weaken_end ?_⟩
  intro R hR
  have hkeys : Regs.liveBefore 1861 = [459, 460, 2990, 2991] := by kernel_rfl
  rw [hkeys]
  apply holds_of_pointwise
  intro r hr
  have hvalue : valueOf P L g ⟨.elect, pw P.topk, pw P.extra_topk, neg, cnt, pha, par⟩ r =
      valueOf P L g ⟨.elect, l0, l1, neg, cnt, pha, par⟩ r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> kernel_rfl
  rw [hvalue]
  have h1858 : Regs.liveBefore 1858 = [459, 460, 2990, 2991] := by kernel_rfl
  have htail : Holds R (factsFrom (Regs.liveBefore 1858)
      (valueOf P L g ⟨.elect, l0, l1, neg, cnt, pha, par⟩)) := hR.2.2
  exact holds_mem htail (mem_factsFrom (h1858.symm ▸ hr))

private theorem batchOutside (l0 l1 neg cnt pha par : BitVec 64)
    (h : Word.scmp Cmp.ge IType.s (r2W L g) (pw P.b) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1859 (F1859 P L g l0 l1 neg cnt pha par) 3611
      (factsFrom (Regs.liveBefore 3611)
        (valueOf P L g ⟨.exit, pw P.topk, pw P.extra_topk, neg, cnt, pha, par⟩)) := by
  let F := batchGuardFacts P L g l0 l1 neg cnt pha par
  have hmem : (batchGuardReg, Value.pred true) ∈ F := by
    rw [← h]
    exact List.mem_cons_self
  have hbranch : Seg kernel Assumptions.all L g 1 1860 F 3611 F :=
    exactBranch (pred := batchGuardReg) true (mla_code% 1860) bra_rule noSegments.segFreePc hmem
  exact ⟨2, ((batchGuardStep l0 l1 neg cnt pha par).comp hbranch).weaken_end
    (fun _ _ => trivial)⟩

/-- **The elected lane inside the batch**, from the election to pc 1866. -/
theorem lead_head (hp : Pre P L m) (l0 l1 neg cnt pha par : BitVec 64) (ld : Nat)
    (h : ¬ Word.scmp Cmp.ge IType.s (r2W L g) (pw P.b) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1854 ((Regs.reg_elect_6_dst1, Value.pred true) ::
      electRegs ld (facts P L g ⟨.elect, l0, l1, neg, cnt, pha, par⟩)) 1866
      (factsFrom (Regs.liveBefore 1866)
        (valueOf P L g ⟨.elect, pw P.topk, pw P.extra_topk, neg, cnt, pha, par⟩)) := by
  exact certThen (lead_b hp l0 l1 neg cnt pha par ld)
    (certThen (batchInside l0 l1 neg cnt pha par h) (lead_params hp neg cnt pha par))

/-- **The elected lane beyond the batch** returns. -/
theorem lead_exit (hp : Pre P L m) (l0 l1 neg cnt pha par : BitVec 64) (ld : Nat)
    (h : Word.scmp Cmp.ge IType.s (r2W L g) (pw P.b) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1854 ((Regs.reg_elect_6_dst1, Value.pred true) ::
      electRegs ld (facts P L g ⟨.elect, l0, l1, neg, cnt, pha, par⟩)) 3611
      (factsFrom (Regs.liveBefore 3611)
        (valueOf P L g ⟨.exit, pw P.topk, pw P.extra_topk, neg, cnt, pha, par⟩)) := by
  exact certThen (lead_b hp l0 l1 neg cnt pha par ld)
    (batchOutside l0 l1 neg cnt pha par h)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The facts at pc 1866 of the elected lane: the length words at their budgets. -/
noncomputable abbrev F1866 (P : Params) (L : Launch) (g : Nat) (neg cnt pha par : BitVec 64) :
    List (Nat × Value) :=
  factsFrom (Regs.liveBefore 1866)
    (valueOf P L g ⟨.elect, pw P.topk, pw P.extra_topk, neg, cnt, pha, par⟩)

private abbrev lengthFacts (P : Params) (L : Launch) (g : Nat) (pc p : Nat)
    (test : Bool) (l0 l1 neg cnt pha par : BitVec 64) :=
  (p, Value.pred test) :: factsFrom ((Regs.liveBefore pc).erase p)
    (valueOf P L g ⟨.elect, l0, l1, neg, cnt, pha, par⟩)

private abbrev topkUnset (P : Params) := eqz64 (pw8 (P.topkLenBase.getD 0))
private abbrev extraUnset (P : Params) := eqz64 (pw8 (P.extraTopkLenBase.getD 0))

private abbrev mainTestFacts (P : Params) (L : Launch) (g : Nat)
    (neg cnt pha par : BitVec 64) :=
  lengthFacts P L g 1873 59 (topkUnset P) (pw P.topk) (pw P.extra_topk) neg cnt pha par

private abbrev extraTestFacts (P : Params) (L : Launch) (g : Nat)
    (l0 l1 neg cnt pha par : BitVec 64) :=
  lengthFacts P L g 1883 60 (extraUnset P) l0 l1 neg cnt pha par

private abbrev enoughTestFacts (P : Params) (L : Launch) (g : Nat)
    (l0 l1 neg cnt pha par : BitVec 64) :=
  lengthFacts P L g 1895 61 (Word.scmpi .gt .s (r27 l0 l1) 63) l0 l1 neg cnt pha par

/-- Check the descriptor setup and the test of the first optional pointer. -/
private theorem leadMainTest (neg cnt pha par : BitVec 64) :
    Seg kernel Assumptions.all L g 7 1866 (F1866 P L g neg cnt pha par) 1873
      (mainTestFacts P L g neg cnt pha par) := by
  intro t ht
  cert_path ht

/-- Skip the first load and check the second optional pointer. -/
private theorem leadExtraTest (neg cnt pha par : BitVec 64) (h : topkUnset P = true) :
    Seg kernel Assumptions.all L g 14 1866 (F1866 P L g neg cnt pha par) 1883
      (extraTestFacts P L g (pw P.topk) (pw P.extra_topk) neg cnt pha par) := by
  have hmem : (59, Value.pred true) ∈ mainTestFacts P L g neg cnt pha par := by
    rw [← h]
    exact List.mem_cons_self
  have htail : Seg kernel Assumptions.all L g 6 1877
      (mainTestFacts P L g neg cnt pha par) 1883
      (extraTestFacts P L g (pw P.topk) (pw P.extra_topk) neg cnt pha par) := by
    intro t ht
    cert_path ht
  exact ((leadMainTest neg cnt pha par).comp (exactBranch true (mla_code% 1873)
    bra_rule noSegments.segFreePc hmem)).comp htail

private theorem lengthEnoughTest (l0 l1 neg cnt pha par : BitVec 64)
    (h : extraUnset P = true) :
    Seg kernel Assumptions.all L g 9 1883 (extraTestFacts P L g l0 l1 neg cnt pha par) 1895
      (enoughTestFacts P L g l0 l1 neg cnt pha par) := by
  have hmem : (60, Value.pred true) ∈ extraTestFacts P L g l0 l1 neg cnt pha par := by
    rw [← h]
    exact List.mem_cons_self
  have htail : Seg kernel Assumptions.all L g 8 1887
      (extraTestFacts P L g l0 l1 neg cnt pha par) 1895
      (enoughTestFacts P L g l0 l1 neg cnt pha par) := by
    intro t ht
    cert_path ht
  exact (exactBranch true (mla_code% 1883) bra_rule noSegments.segFreePc hmem).comp htail

/-- With both pointers unset, check the padded total. -/
private theorem leadEnoughTest (neg cnt pha par : BitVec 64)
    (h1 : topkUnset P = true) (h2 : extraUnset P = true) :
    Seg kernel Assumptions.all L g 23 1866 (F1866 P L g neg cnt pha par) 1895
      (enoughTestFacts P L g (pw P.topk) (pw P.extra_topk) neg cnt pha par) := by
  exact (leadExtraTest neg cnt pha par h1).comp (lengthEnoughTest _ _ neg cnt pha par h2)

private theorem enoughQFacts {a b neg cnt pha par : BitVec 64} {R : Nat → Option Value}
    (hR : Holds R (enoughTestFacts P L g a b neg cnt pha par)) :
    Holds R (factsFrom (Regs.liveBefore 1897)
      (valueOf P L g ⟨.qLoad 0, a, b, neg, cnt, pha, par⟩)) := by
  apply holds_of_pointwise
  intro r hr
  have hk : Regs.liveBefore 1897 = [459, 460, 485, 3006, 3093] := by kernel_rfl
  have he : (Regs.liveBefore 1895).erase 61 = Regs.liveBefore 1897 := by kernel_rfl
  have hx := holds_mem hR.2 (mem_factsFrom (he.symm ▸ hr))
  rw [hk] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain rfl | rfl | rfl | rfl | rfl := hr <;> exact hx

set_option hygiene false in
theorem lead_q0 (hp : Pre P L m) (neg cnt pha par : BitVec 64)
    (h1 : eqz64 (pw8 (P.topkLenBase.getD 0)) = true)
    (h2 : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = true)
    (h3 : Word.scmpi Cmp.gt IType.s (r27 (pw P.topk) (pw P.extra_topk)) 63 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1866 (F1866 P L g neg cnt pha par) 1906
      (factsFrom (Regs.liveBefore 1906)
        (valueOf P L g ⟨.qLoad 0, pw P.topk, pw P.extra_topk, neg, cnt, pha, par⟩)) := by
  refine land_q0 hp ?_
  let F := enoughTestFacts P L g (pw P.topk) (pw P.extra_topk) neg cnt pha par
  have hmem : (61, Value.pred true) ∈ F := by
    rw [← show _ = true from h3]
    exact List.mem_cons_self
  refine ⟨24, ((leadEnoughTest neg cnt pha par h1 h2).comp (exactBranch true (mla_code% 1895)
    bra_rule noSegments.segFreePc hmem)).weaken_end ?_⟩
  exact fun _ => enoughQFacts

theorem lead_trap (neg cnt pha par : BitVec 64)
    (h1 : eqz64 (pw8 (P.topkLenBase.getD 0)) = true)
    (h2 : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = true)
    (h3 : ¬ Word.scmpi Cmp.gt IType.s (r27 (pw P.topk) (pw P.extra_topk)) 63 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1866 (F1866 P L g neg cnt pha par) 1896
      (factsFrom (Regs.liveBefore 1896)
        (valueOf P L g ⟨.trap, pw P.topk, pw P.extra_topk, neg, cnt, pha, par⟩)) := by
  let F := enoughTestFacts P L g (pw P.topk) (pw P.extra_topk) neg cnt pha par
  have hmem : (61, Value.pred false) ∈ F := by
    rw [← show _ = false from Bool.eq_false_iff.mpr h3]
    exact List.mem_cons_self
  refine ⟨24, ((leadEnoughTest neg cnt pha par h1 h2).comp (exactBranch false (mla_code% 1895)
    bra_rule noSegments.segFreePc hmem)).weaken_end ?_⟩
  intro R hR
  exact holds_factsFrom_mono hR.2 (by decide +kernel)

theorem lead_extra (neg cnt pha par : BitVec 64)
    (h1 : eqz64 (pw8 (P.topkLenBase.getD 0)) = true)
    (h2 : ¬ eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1866 (F1866 P L g neg cnt pha par) 1886
      (factsFrom (Regs.liveBefore 1886)
        (valueOf P L g ⟨.loadExtra, pw P.topk, pw P.extra_topk, neg, cnt, pha, par⟩)) := by
  have hmem : (60, Value.pred false) ∈
      extraTestFacts P L g (pw P.topk) (pw P.extra_topk) neg cnt pha par := by
    rw [← Bool.eq_false_iff.mpr h2]
    exact List.mem_cons_self
  refine certThen ⟨15, (leadExtraTest neg cnt pha par h1).comp
    (exactBranch false (mla_code% 1883) bra_rule noSegments.segFreePc hmem)⟩ ⟨2, ?_⟩
  intro t ht
  cert_path ht

theorem lead_topk (neg cnt pha par : BitVec 64)
    (h1 : ¬ eqz64 (pw8 (P.topkLenBase.getD 0)) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1866 (F1866 P L g neg cnt pha par) 1876
      (factsFrom (Regs.liveBefore 1876)
        (valueOf P L g ⟨.loadTopk, pw P.topk, pw P.extra_topk, neg, cnt, pha, par⟩)) := by
  have hmem : (59, Value.pred false) ∈ mainTestFacts P L g neg cnt pha par := by
    rw [← Bool.eq_false_iff.mpr h1]
    exact List.mem_cons_self
  refine certThen ⟨8, (leadMainTest neg cnt pha par).comp (exactBranch false (mla_code% 1873)
    bra_rule noSegments.segFreePc hmem)⟩ ⟨2, ?_⟩
  intro t ht
  cert_path ht

/-- **A lane that loses the election** walks the idle code's local prefix to its first event. -/
theorem lose_walk (hp : Pre P L m) (l0 l1 neg cnt pha par : BitVec 64) (ld : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n 1854 ((Regs.reg_elect_6_dst1, Value.pred false) ::
      electRegs ld (facts P L g ⟨.elect, l0, l1, neg, cnt, pha, par⟩))
      (idleFirst P L g).pc (idleEnd P L g (idleFirst P L g)) := by
  refine certThen (q := 2587) (H := idleWk0 L g) ?_ (IdleWalk.walk hp)
  cert_span using (intro t h; cert_path h)

private theorem leadWalk (hp : Pre P L m) (l0 l1 neg cnt pha par : BitVec 64) (ld : Nat) :
    let d : D := ⟨.elect, l0, l1, neg, cnt, pha, par⟩
    let dn := leadNext P L g d
    ∃ n, Seg kernel Assumptions.all L g n 1854
      ((Regs.reg_elect_6_dst1, .pred true) :: electRegs ld (facts P L g d))
      dn.site.pc (facts P L g dn) := by
  dsimp only
  by_cases hb : Word.scmp Cmp.ge IType.s (r2W L g) (pw P.b) = true
  · simp only [leadNext, hb, ite_true]
    exact lead_exit hp l0 l1 neg cnt pha par ld hb
  · refine certThen (lead_head hp l0 l1 neg cnt pha par ld hb) ?_
    simp only [leadNext, hb, Bool.false_eq_true, ↓reduceIte, afterTopk, lensD]
    split_ifs with h1 h2 h3
    · exact lead_q0 hp neg cnt pha par h1 h2 h3
    · exact lead_trap neg cnt pha par h1 h2 h3
    · exact lead_extra neg cnt pha par h1 h2
    · exact lead_topk neg cnt pha par h1

private theorem mmaElectFires {l0 l1 neg cnt pha par : BitVec 64} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState}
    (hat : (sites P L g).AtD ⟨.elect, l0, l1, neg, cnt, pha, par⟩ t)
    (hc : kernel.code[1853]? = some ins)
    (hf : Fires 1853 (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ inst ld, e = ⟨1853, .elect 4294967295 inst ld⟩ ∧
      o = some (PTX.next (setReg (setReg t Regs.reg_elect_6_dst0 (.bits 32 (BitVec.ofNat 64 ld)))
        Regs.reg_elect_6_dst1 (.pred (PTX.laneOf L g == ld)))) := by
  have hm : t.regs Regs.reg_elect_6_val = some (w32 (Word.i32 (-1))) :=
    holds_mem hat.2.2.2.2 (mem_factsFrom
      (show Regs.reg_elect_6_val ∈ Regs.liveBefore Shard3.pc_elect_6 by decide +kernel))
  exact V5.site_elect (bits := Word.i32 (-1)) hc Shard3.code_elect_6
    (by simp only [readBits, readReg, hm]; rfl)
    (by
      rw [show (Word.i32 (-1)).toNat = 4294967295 by decide]
      exact V5.Core.electMember_full (Nat.mod_lt (g % L.block) (by decide))) hf

/-- The election assigns the leader and certifies the lane's local continuation. -/
theorem stepAt_elect (hp : Pre P L m) (d : D) (hs : d.site = .elect) :
    (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  let d : D := ⟨.elect, l0, l1, neg, cnt, pha, par⟩
  refine ⟨(fun _ => ⟨_, Shard3.code_elect_6, rfl, trivial⟩), ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨inst, ld, rfl, hu⟩ := mmaElectFires hat hc hf
  obtain rfl := Option.some.inj hu
  have ht : At t 1853 (facts P L g d) := hat
  have hr : ∀ q ∈ facts P L g d, q.1 ≠ Regs.reg_elect_6_dst0 := by fresh_fact
  have hlead : At (setReg t Regs.reg_elect_6_dst0 (.bits 32 (BitVec.ofNat 64 ld))) 1853
      (electRegs ld (facts P L g d)) :=
    ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, by simp [setReg],
      holds_update ht.2.2.2.2 hr⟩
  have hpred : ∀ q ∈ electRegs ld (facts P L g d), q.1 ≠ Regs.reg_elect_6_dst1 := by
    refine fresh_cons (by decide) ?_
    fresh_fact
  have hnext := hlead.set (v := .pred (PTX.laneOf L g == ld)) hpred
  by_cases hw : PTX.laneOf L g = ld
  · rw [beq_iff_eq.mpr hw] at hnext ⊢
    obtain ⟨n, hseg⟩ := leadWalk hp l0 l1 neg cnt pha par ld
    obtain ⟨v, hrun, hv⟩ := hseg _ hnext
    exact .inl (.inr ⟨leadNext P L g d, v, by simp [d, succ, hw],
      V5.Core.run_rtg hrun, hv, trivial⟩)
  · have htest : (PTX.laneOf L g == ld) = false := beq_eq_false_iff_ne.mpr hw
    rw [htest] at hnext ⊢
    obtain ⟨n, hseg⟩ := lose_walk hp l0 l1 neg cnt pha par ld
    obtain ⟨v, hrun, hv⟩ := hseg _ hnext
    rw [← facts_leave P L g (idleFirst P L g) l0 l1 neg cnt pha par] at hv
    let dn : D := { d with site := .leave (idleFirst P L g) }
    exact .inl (.inr ⟨dn, v, by simp [dn, d, succ, hw], V5.Core.run_rtg hrun, hv, trivial⟩)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's obligations at the query's load and copy

The eight TMA loads, the arrival and wait on `bar_q_tma`, the sixteen `tcgen05.cp` (which continue
at the next instruction by `copyNext`), their commit and wait, and the block loop's entry. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The trap fires no continuing event. -/
theorem stepAt_trap (d : D) (hs : d.site = .trap) : (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  exact V5.Step.stepAt_trap Shard3.code_trap_1 rfl trivial

private theorem mmaNcWord (pc : Nat) (x : Acc) (bs : List (Option Byte)) (dst : BitVec 64 → D) :
    ncWord ⟨pc, .nc x bs⟩ dst = ncWordNext dst bs := by
  unfold ncWord ncWordNext
  dsimp only
  rcases h : rebuild 3 bs with _ | v
  · rfl
  · dsimp only
    rcases v with ⟨n, x⟩ | _ <;> try rfl
    all_goals
      by_cases hn : n = 32
      · subst hn; rfl
      · simp [hn]

private theorem topkExtraTest (x l0 l1 neg cnt pha par : BitVec 64) :
    Seg kernel Assumptions.all L g 6 1877
      ((2957, .bits 32 x) :: facts P L g ⟨.loadTopk, l0, l1, neg, cnt, pha, par⟩)
      1883 (extraTestFacts P L g x l1 neg cnt pha par) := by
  intro t ht
  cert_path_frame ht

private theorem topkPath_qLoad (hp : Pre P L m) {x l0 l1 neg cnt pha par : BitVec 64}
    (h1 : extraUnset P = true) (h2 : Word.scmpi .gt .s (r27 x l1) 63 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1877
      ((2957, .bits 32 x) :: facts P L g ⟨.loadTopk, l0, l1, neg, cnt, pha, par⟩)
      1906 (facts P L g ⟨.qLoad 0, x, l1, neg, cnt, pha, par⟩) := by
  refine land_q0 hp ?_
  let F := enoughTestFacts P L g x l1 neg cnt pha par
  have hmem : (61, Value.pred true) ∈ F := by
    rw [← h2]
    exact List.mem_cons_self
  have hpath := (topkExtraTest (L := L) (g := g) x l0 l1 neg cnt pha par).comp
    (lengthEnoughTest x l1 neg cnt pha par h1)
  refine ⟨16, (hpath.comp (exactBranch true (mla_code% 1895)
    bra_rule noSegments.segFreePc hmem)).weaken_end ?_⟩
  exact fun _ => enoughQFacts

private theorem topkPath_trap {x l0 l1 neg cnt pha par : BitVec 64}
    (h1 : extraUnset P = true) (h2 : ¬Word.scmpi .gt .s (r27 x l1) 63 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1877
      ((2957, .bits 32 x) :: facts P L g ⟨.loadTopk, l0, l1, neg, cnt, pha, par⟩)
      1896 (facts P L g ⟨.trap, x, l1, neg, cnt, pha, par⟩) := by
  let F := enoughTestFacts P L g x l1 neg cnt pha par
  have hmem : (61, Value.pred false) ∈ F := by
    rw [← Bool.eq_false_iff.mpr h2]
    exact List.mem_cons_self
  have hpath := (topkExtraTest (L := L) (g := g) x l0 l1 neg cnt pha par).comp
    (lengthEnoughTest x l1 neg cnt pha par h1)
  refine ⟨16, (hpath.comp (exactBranch false (mla_code% 1895)
    bra_rule noSegments.segFreePc hmem)).weaken_end ?_⟩
  intro R hR
  refine holds_factsFrom_mono hR.2 ?_
  change ∀ r ∈ Regs.liveBefore 1896, r ∈ (Regs.liveBefore 1895).erase 61
  decide +kernel

private theorem topkPath_extra {x l0 l1 neg cnt pha par : BitVec 64}
    (h1 : ¬extraUnset P = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1877
      ((2957, .bits 32 x) :: facts P L g ⟨.loadTopk, l0, l1, neg, cnt, pha, par⟩)
      1886 (facts P L g ⟨.loadExtra, x, l1, neg, cnt, pha, par⟩) := by
  have hmem : (60, Value.pred false) ∈ extraTestFacts P L g x l1 neg cnt pha par := by
    rw [← Bool.eq_false_iff.mpr h1]
    exact List.mem_cons_self
  refine certThen ⟨7, (topkExtraTest x l0 l1 neg cnt pha par).comp
    (exactBranch false (mla_code% 1883) bra_rule noSegments.segFreePc hmem)⟩ ⟨2, ?_⟩
  intro t ht
  cert_path ht

private theorem topkPath (hp : Pre P L m) (d : D) (hd : d.site = .loadTopk)
    (x : BitVec 64) :
    let dst := afterTopk P d x
    ∃ n, Seg kernel Assumptions.all L g n (d.site.pc + 1)
      ((Regs.reg_load_15_dst, .bits 32 x) :: facts P L g d) dst.site.pc (facts P L g dst) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hd
  simp only [afterTopk, lensD]
  split <;> rename_i h1
  · split <;> rename_i h2
    · exact topkPath_qLoad (L := L) (g := g) hp h1 h2
    · exact topkPath_trap (L := L) (g := g) h1 h2
  · exact topkPath_extra (L := L) (g := g) h1

private theorem mmaWordStep {d : D} {dst : BitVec 64 → D}
    {a : MemAccess} {r base width : Nat} (hc : kernel.code[d.site.pc]? = some ⟨none, .mem a⟩)
    (hl : (Op.mem a).isLocal = false)
    (hru : a.rule = some .threadAccess) (hsp : a.locSpace? = some .global)
    (hb : a.addr.base = .reg base width) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = true) (hr : a.regs = [r])
    (hn : ∀ x bs, succ P L g d ⟨d.site.pc, .nc x bs⟩ = ncWordNext dst bs)
    (hfree : ∀ q ∈ facts P L g d, q.1 ≠ r)
    (hpath : ∀ x, ∃ n, Seg kernel Assumptions.all L g n (d.site.pc + 1)
      ((r, .bits 32 x) :: facts P L g d) (dst x).site.pc (facts P L g (dst x))) :
    (sites P L g).toInline.StepAt d :=
  strictWordSite (C := (sites P L g).toInline) hc hl trivial hru hsp hb hk hsem hnc hr
    hn hfree (fun _ h => h) (fun _ _ h => h) (fun _ => trivial) hpath

theorem stepAt_loadTopk (hp : Pre P L m) (d : D) (hs : d.site = .loadTopk) :
    (sites P L g).toInline.StepAt d := by
  have hpath := topkPath (L := L) (g := g) hp d hs
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  let src : D := ⟨.loadTopk, l0, l1, neg, cnt, pha, par⟩
  refine mmaWordStep (d := src) (dst := afterTopk P src) Shard3.code_load_15
    rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
  · exact fun x bs => mmaNcWord 1876 x bs (afterTopk P src)
  · fresh_fact
  · exact hpath

private theorem extraEnoughTest (x l0 l1 neg cnt pha par : BitVec 64) :
    Seg kernel Assumptions.all L g 8 1887
      ((2958, .bits 32 x) :: facts P L g ⟨.loadExtra, l0, l1, neg, cnt, pha, par⟩)
      1895 (enoughTestFacts P L g l0 x neg cnt pha par) := by
  intro t ht
  cert_path_frame ht

theorem stepAt_loadExtra (hp : Pre P L m) (d : D) (hs : d.site = .loadExtra) :
    (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  let d : D := ⟨.loadExtra, l0, l1, neg, cnt, pha, par⟩
  refine mmaWordStep (d := d) (dst := lensD d l0) Shard3.code_load_16
    rfl rfl rfl rfl rfl rfl rfl rfl (fun x bs => mmaNcWord 1886 x bs _) (by fresh_fact) ?_
  intro x
  unfold lensD
  split <;> rename_i h
  · refine land_q0 hp ?_
    have hmem : (61, Value.pred true) ∈ enoughTestFacts P L g l0 x neg cnt pha par := by
      rw [← h]
      exact List.mem_cons_self
    refine ⟨9, ((extraEnoughTest x l0 l1 neg cnt pha par).comp
      (exactBranch true (mla_code% 1895) bra_rule noSegments.segFreePc hmem)).weaken_end ?_⟩
    exact fun _ => enoughQFacts
  · have hmem : (61, Value.pred false) ∈ enoughTestFacts P L g l0 x neg cnt pha par := by
      rw [← Bool.eq_false_iff.mpr h]
      exact List.mem_cons_self
    refine ⟨9, ((extraEnoughTest x l0 l1 neg cnt pha par).comp
      (exactBranch false (mla_code% 1895) bra_rule noSegments.segFreePc hmem)).weaken_end ?_⟩
    intro R hR
    refine holds_factsFrom_mono hR.2 ?_
    change ∀ r ∈ Regs.liveBefore 1896, r ∈ (Regs.liveBefore 1895).erase 61
    decide +kernel

/-- An MMA poll branches on the predicate written by the native event rule. -/
private theorem mmaPoll {d : D} {dst : Site} {p base : Nat} {off : Int}
    {par : Opnd} {acq : Bool} {sc : MbarScope}
    (hc : kernel.code[d.site.pc]? = some ⟨none, .mbarWait p base off par acq sc⟩)
    (hfree : ∀ q ∈ facts P L g d, q.1 ≠ p)
    (hn : ∀ m q ok scope, succ P L g d ⟨d.site.pc, .wait m q ok acq scope⟩ =
      some (some (if ok then {d with site := dst} else d)))
    (hpath : ∀ ok, let dn := if ok then {d with site := dst} else d
      ∃ n, Seg kernel Assumptions.all L g n (d.site.pc + 1)
        ((p, .pred ok) :: facts P L g d) dn.site.pc (facts P L g dn)) :
    (sites P L g).toInline.StepAt d where
  site _ := ⟨_, hc, rfl, trivial⟩
  step := by
    intro t e u ins ht _ hcode hf
    obtain rfl := Option.some.inj (hcode.symm.trans hc)
    obtain ⟨m, q, ok, scope, rfl, rfl⟩ := pollFiring hf
    obtain ⟨n, hseg⟩ := hpath ok
    obtain ⟨v, hr, hv⟩ := hseg _ ((show At t d.site.pc (facts P L g d) from ht).set hfree)
    exact .inl (.inr ⟨_, v, hn m q ok scope, V5.Core.run_rtg hr, hv, trivial⟩)

set_option hygiene false in
scoped macro "mma_poll" checked:term:max " to " dst:term : tactic => `(tactic| (
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  refine mmaPoll (dst := $dst) $checked (by fresh_fact) (fun _ _ _ _ => rfl) ?_
  intro ok
  cases ok
  · exact ⟨2, by mma_seg⟩
  · exact ⟨1, by mma_seg⟩))

private theorem fenceStep {d dn : D} {n : Nat}
    (hc : kernel.code[d.site.pc]? = some ⟨none, .tcFenceAfter⟩)
    (hn : ∀ e, succ P L g d e = some (some dn))
    (hseg : Seg kernel Assumptions.all L g n (d.site.pc + 1) (facts P L g d)
      dn.site.pc (facts P L g dn)) : (sites P L g).toInline.StepAt d := by
  refine ⟨fun _ => ⟨_, hc, rfl, trivial⟩, ?_⟩
  intro t e u ins ht _ hcode hf
  obtain ⟨-, he⟩ := V5.site_tc_fence_after hcode hc hf
  obtain rfl := Option.some.inj he
  have hat : At t d.site.pc (facts P L g d) := ht
  obtain ⟨z, hr, hz⟩ := hseg (PTX.next t) hat.next
  exact .inl (.inr ⟨dn, z, hn e, V5.Core.run_rtg hr,
    hz, trivial⟩)

/-- A Tensor Core commit continues after resolving its barrier operands. -/
private theorem commitNext {A : List Assumption} {L : Launch} {g pc base : Nat}
    {group : CtaGroup} {off : Int} {mask : Option Opnd} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.tcCommit group base off mask)) e (some u)) :
    u = PTX.next t := by
  apply nextFromTc _ (show Fires pc (tcCommitTmpl L g t (.tcCommit group base off mask))
    e (some u) from hf)
  repeat' first
    | (apply EventFrame.allOk_bind; intro _)
    | split
  all_goals
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · trivial

private theorem mmaAdvance {d dn : D} {op : Op}
    (hc : kernel.code[d.site.pc]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hfire : ∀ {t e u}, Fires d.site.pc (eventTmpl Assumptions.all L g t op) e (some u) →
      u = PTX.next t)
    (hn : ∀ e, succ P L g d e = some (some dn))
    (hpath : ∃ n, Seg kernel Assumptions.all L g n (d.site.pc + 1)
      (facts P L g d) dn.site.pc (facts P L g dn)) :
    (sites P L g).toInline.StepAt d where
  site _ := ⟨_, hc, hl, trivial⟩
  step := by
    intro t e u ins hat _ hcode hf
    obtain rfl := Option.some.inj (hcode.symm.trans hc)
    obtain rfl := hfire hf
    obtain ⟨n, hseg⟩ := hpath
    obtain ⟨v, hr, hv⟩ := hseg _ (show At t d.site.pc (facts P L g d) from hat).next
    exact .inl (.inr ⟨dn, v, hn e, V5.Core.run_rtg hr, hv, trivial⟩)

set_option hygiene false in
scoped macro "mma_advance" advance:term : tactic => `(tactic| (
  refine mmaAdvance (by cert_code) rfl $advance (fun _ => rfl) ?_
  cert_span using mma_seg))

theorem stepAt_qLoad (d : D) (hs : ∃ k, d.site = .qLoad k) :
    (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨k, rfl⟩ := hs
  fin_cases k <;> mma_advance tensorIssueNext

theorem stepAt_qCopy (d : D) (hs : ∃ k, d.site = .qCopy k) :
    (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨k, rfl⟩ := hs
  fin_cases k <;> mma_advance copyNext

theorem stepAt_qArrive (d : D) (hs : d.site = .qArrive) :
    (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  mma_advance mbarArriveContinues

theorem stepAt_qWait (d : D) (hs : d.site = .qWait) :
    (sites P L g).toInline.StepAt d := by
  mma_poll Shard3.code_mbarWait_3 to .qFence

theorem stepAt_qFence (d : D) (hs : d.site = .qFence) : (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  simp only at hs
  subst hs
  refine fenceStep (n := 1) (dn := ⟨.qCopy 0, l0, l1, neg, cnt, pha, par⟩)
    Shard3.code_tc_37 (fun _ => rfl) ?_
  mma_seg

theorem stepAt_qCopyCommit (d : D) (hs : d.site = .qCopyCommit) :
    (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  mma_advance commitNext

theorem stepAt_qCopyWait (d : D) (hs : d.site = .qCopyWait) :
    (sites P L g).toInline.StepAt d := by
  mma_poll Shard3.code_mbarWait_4 to .qCopyFence

private theorem qCopyTest {d : D} {b : Bool} (hs : d.site = .qCopyFence)
    (h : Word.scmpi .lt .s (r27 d.l0 d.l1) 64 = b) :
    Seg kernel Assumptions.all L g 1 1987 (facts P L g d)
      (if b then 2158 else 1988) (facts P L g d) := by
  have hreg : (62, valueOf P L g d 62) ∈ facts P L g d :=
    mem_factsFrom (by rw [hs]; decide +kernel)
  have hr : valueOf P L g d 62 = Value.pred b := by
    have hv : valueOf P L g d 62 = Value.pred (Word.scmpi .lt .s (r27 d.l0 d.l1) 64) := by
      unfold valueOf values
      rw [hs]
      rfl
    rw [hv, h]
  rw [hr] at hreg
  exact exactBranch b (mla_code% 1987) bra_rule noSegments.segFreePc hreg

theorem stepAt_qCopyFence (d : D) (hs : d.site = .qCopyFence) :
    (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  refine mmaAdvance Shard3.code_tc_55 rfl (tcPlainContinues (.inl rfl)) (fun _ => rfl) ?_
  unfold loopEntry
  split <;> rename_i h
  · refine certThen ⟨1, qCopyTest rfl h⟩ ⟨2, ?_⟩
    intro t ht
    cert_path_frame ht
  · refine certThen ⟨1, qCopyTest rfl (Bool.eq_false_iff.mpr h)⟩ ⟨24, ?_⟩
    intro t ht
    cert_path_frame ht

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's obligations in the block loop

Per block: the wait on `bar_dequant_ready`, the sixteen QK and eight PV `.ws` MMAs (which continue
at the next instruction by `mmaNext`), the two commits, the wait on `bar_so_ready`, the
fences and the loop's end; then the CTA barrier and the `ret`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem stepAt_qk (d : D) (hs : ∃ k, d.site = .qk k) :
    (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨k, rfl⟩ := hs
  fin_cases k <;> mma_advance mmaNext

theorem stepAt_pv (d : D) (hs : ∃ k, d.site = .pv k) :
    (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨k, rfl⟩ := hs
  fin_cases k <;> mma_advance mmaNext

theorem stepAt_kvWait (d : D) (hs : d.site = .kvWait) :
    (sites P L g).toInline.StepAt d := by
  mma_poll Shard3.code_mbarWait_5 to .kvFence

theorem stepAt_kvFence (d : D) (hs : d.site = .kvFence) : (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  simp only at hs
  subst hs
  refine fenceStep (n := 11) (dn := ⟨.qk 0, l0, l1, neg, cnt, pha, par⟩)
    Shard3.code_tc_56 (fun _ => rfl) ?_
  mma_seg

theorem stepAt_qkCommit (d : D) (hs : d.site = .qkCommit) :
    (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  mma_advance commitNext

theorem stepAt_soWait (d : D) (hs : d.site = .soWait) :
    (sites P L g).toInline.StepAt d := by
  mma_poll Shard4.code_mbarWait_6 to .soFence

private abbrev soFenceFacts (P : Params) (L : Launch) (g : Nat) (d : D) (keep : Bool) :=
  factsFrom (Regs.liveBefore 2113) fun r =>
    if r = 63 then .pred keep
    else if r = 3094 then b64v (vd L d.pha)
    else valueOf P L g { d with site := .soFence } r

private theorem soFencePrefix (d : D) :
    Seg kernel Assumptions.all L g 2 2111 (facts P L g { d with site := .soFence })
      2113 (soFenceFacts P L g d (Word.scmpi .ne .b d.cnt 0)) := by
  intro t h
  cert_path h

private abbrev soFenceResult (P : Params) (L : Launch) (g : Nat) (d : D) (keep : Bool) :=
  factsFrom (Regs.liveBefore 2117) fun r =>
    let word := Word.sel keep (Word.i32 1) (Word.i32 0)
    if r = 881 then w32 word
    else if r = 4108 then .pred (Word.scmpi .ne .b word 0)
    else valueOf P L g { d with site := .pv 0 } r

private theorem soFenceResult_eq (d : D) :
    soFenceResult P L g d (Word.scmpi .ne .b d.cnt 0) =
      facts P L g { d with site := .pv 0 } := by
  unfold soFenceResult
  change List.map _ (Regs.liveBefore 2117) = List.map _ (Regs.liveBefore 2117)
  apply List.map_congr_left
  intro r _
  by_cases h₁ : r = 881
  · subst r
    rfl
  by_cases h₂ : r = 4108
  · subst r
    rfl
  simp only [h₁, h₂, ↓reduceIte]

private theorem soFenceSuffix (d : D) (keep : Bool) :
    Seg kernel Assumptions.all L g 4 2113 (soFenceFacts P L g d keep)
      2117 (soFenceResult P L g d keep) := by
  cases keep <;> (intro t h; cert_path h)

theorem stepAt_soFence (d : D) (hs : d.site = .soFence) : (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  let d : D := ⟨.soFence, l0, l1, neg, cnt, pha, par⟩
  refine ⟨(fun _ => ⟨_, Shard4.code_tc_58, rfl, trivial⟩), ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨rfl, hu⟩ := V5.site_tc_fence_after hc Shard4.code_tc_58 hf
  obtain rfl := Option.some.inj hu
  have ht : At t 2110 (facts P L g d) := hat
  obtain ⟨z, hz, hAt⟩ := ((soFencePrefix d).comp (soFenceSuffix d _)) (PTX.next t) ht.next
  rw [soFenceResult_eq] at hAt
  exact .inl (.inr ⟨{ d with site := .pv 0 }, z, rfl, V5.Core.run_rtg hz, hAt, trivial⟩)

private abbrev loopCounters (d : D) : D :=
  { d with
    par := parNext d
    pha := Word.andi (Word.not32 d.pha) 1
    cnt := Word.addi d.cnt 1
    neg := Word.addi d.neg 1 }

private abbrev pvExitTest (d : D) : Bool := Word.scmpi .ne .b (Word.addi d.neg 1) 0

private abbrev pvTestFacts (P : Params) (L : Launch) (g : Nat) (d : D) :=
  (65, Value.pred (pvExitTest d)) :: (453, .bits 16 (parNext d)) ::
    factsFrom ((Regs.liveBefore 2157).erase 65 |>.erase 453)
      (valueOf P L g (loopCounters d))

private abbrev pvParityFacts (P : Params) (L : Launch) (g : Nat) (d : D) :=
  (453, .bits 16 (parNext d)) :: factsFrom ((Regs.liveBefore 2153).erase 453) (valueOf P L g d)

private theorem pvParityStep {d : D} (hs : d.site = .pvCommit) :
    Seg kernel Assumptions.all L g 4 2149 (facts P L g d) 2153 (pvParityFacts P L g d) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  intro t ht
  refine certPathAt (certPathCons (mla_code% 2149) (certPathCons (mla_code% 2150)
    (certPathCons (mla_code% 2151) (certPathCons (mla_code% 2152) (path := []) rfl)))) ht ?_
  refine ⟨_, V5.Cert.execPath_step rfl rfl (V5.Cert.execPath_step rfl rfl
    (V5.Cert.execPath_step rfl rfl
      (V5.Cert.execPath_step rfl (certSelectBits rfl rfl rfl rfl rfl rfl) rfl))), ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  cert_holds
  all_goals rfl

private theorem pvTestStep {d : D} (hs : d.site = .pvCommit) :
    Seg kernel Assumptions.all L g 8 2149 (facts P L g d) 2157 (pvTestFacts P L g d) := by
  have htail : Seg kernel Assumptions.all L g 4 2153 (pvParityFacts P L g d)
      2157 (pvTestFacts P L g d) := by
    obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
    cases hs
    intro t ht
    cert_path_frame ht
  exact (pvParityStep hs).comp htail

private theorem pvTestBranch {d : D} {b : Bool} (h : pvExitTest d = b) :
    Seg kernel Assumptions.all L g 1 2157 (pvTestFacts P L g d)
      (if b then 2003 else 2158) (pvTestFacts P L g d) := by
  have hmem : (65, Value.pred b) ∈ pvTestFacts P L g d := by
    rw [← h]
    exact List.mem_cons_self
  exact exactBranch b (mla_code% 2157) bra_rule noSegments.segFreePc hmem

theorem stepAt_pvCommit (d : D) (hs : d.site = .pvCommit) :
    (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  refine mmaAdvance (by cert_code) rfl commitNext (fun _ => rfl) ?_
  unfold loopEnd
  split <;> rename_i h
  · refine certThen ⟨9, (pvTestStep rfl).comp (pvTestBranch h)⟩ ⟨9, ?_⟩
    intro t ht
    cert_path_frame ht
  · refine certThen ⟨9, (pvTestStep rfl).comp (pvTestBranch (Bool.eq_false_iff.mpr h))⟩ ⟨2, ?_⟩
    intro t ht
    cert_path_frame ht

theorem stepAt_outBar (d : D) (hs : d.site = .outBar) : (sites P L g).toInline.StepAt d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  simp only at hs
  subst hs
  refine ⟨?_, ?_⟩
  · intro _
    obtain ⟨ins, hc, hl, hg⟩ := ReturnV5.mmaBarSite
    exact ⟨ins, hc, hl, hg ▸ trivial⟩
  · intro t e u ins hat _ hc hf
    have hid : t.regs 918 = some (.bits 32 12) :=
      holds_mem (hat.2.2.2.2) (mem_factsFrom (show 918 ∈ Regs.liveBefore 2160 by decide +kernel))
    have hn : t.regs 919 = some (.bits 32 384) :=
      holds_mem (hat.2.2.2.2) (mem_factsFrom (show 919 ∈ Regs.liveBefore 2160 by decide +kernel))
    obtain ⟨_, hu⟩ := ReturnV5.mmaBar hc hid hn hf
    cases hu
    have hpc : (PTX.next t).pc = 2161 := congrArg (· + 1) hat.1
    refine .inl (.inr ⟨⟨.exit, l0, l1, neg, cnt, pha, par⟩, { PTX.next t with pc := 3611 }, rfl,
      ReturnV5.fromMmaBar hpc hat.2.2.2.1, ?_, trivial⟩)
    exact ⟨rfl, hat.2.1, hat.2.2.1, hat.2.2.2.1, trivial⟩

theorem stepAt_exit (d : D) (hs : d.site = .exit) : (sites P L g).toInline.StepAt d := by
  have hp : (sites P L g).pc d = 3611 := by
    change d.site.pc = 3611
    rw [hs]
    rfl
  refine ⟨fun _ => ⟨⟨none, .ret⟩, ReturnV5.code hp, rfl, trivial⟩, ?_⟩
  intro t e u ins _ _ hc hf
  exact (ReturnV5.noContinuation hp hc hf).elim

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's obligations

Every state of the machine satisfies its step obligation (`stepAt`): the site files prove them by
V5 site proofs, one declaration per site or `Fin` family. A hand-back state (`leave s`) sits at an
event of the idle code and stops following the lane (`stepAt_leave`): warpgroup 1's idle code
follows it from there. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A hand-back state sits at an unguarded event of the idle code and stops. -/
theorem stepAt_leave (d : D) {s : IdleSite} (hs : d.site = .leave s) :
    (sites P L g).toInline.StepAt d where
  site _ := by
    show ∃ ins, kernel.code[d.site.pc]? = some ins ∧ _
    rw [hs]
    obtain ⟨ins, hc, hl, hg⟩ := idle_event s
    exact ⟨ins, hc, hl, hg _⟩
  step _ _ _ _ _ := Or.inl (Or.inl (by simp only [succ, hs]))

/-- **Every state satisfies its step obligation.** -/
theorem stepAt (hp : Pre P L m) (d : D) : (sites P L g).toInline.StepAt d := by
  cases hs : d.site with
  | elect => exact stepAt_elect hp d hs
  | loadTopk => exact stepAt_loadTopk hp d hs
  | loadExtra => exact stepAt_loadExtra hp d hs
  | trap => exact stepAt_trap d hs
  | qLoad k => exact stepAt_qLoad d ⟨k, hs⟩
  | qArrive => exact stepAt_qArrive d hs
  | qWait => exact stepAt_qWait d hs
  | qFence => exact stepAt_qFence d hs
  | qCopy k => exact stepAt_qCopy d ⟨k, hs⟩
  | qCopyCommit => exact stepAt_qCopyCommit d hs
  | qCopyWait => exact stepAt_qCopyWait d hs
  | qCopyFence => exact stepAt_qCopyFence d hs
  | kvWait => exact stepAt_kvWait d hs
  | kvFence => exact stepAt_kvFence d hs
  | qk k => exact stepAt_qk d ⟨k, hs⟩
  | qkCommit => exact stepAt_qkCommit d hs
  | soWait => exact stepAt_soWait d hs
  | soFence => exact stepAt_soFence d hs
  | pv k => exact stepAt_pv d ⟨k, hs⟩
  | pvCommit => exact stepAt_pvCommit d hs
  | outBar => exact stepAt_outBar d hs
  | exit => exact stepAt_exit d hs
  | leave s => exact stepAt_leave d hs

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's mbarrier words as the named objects

The shared words of the role's mbarrier registers (`Ev.lean`) are the mbarriers of the families of
`Iface/Sync.lean` in the thread's CTA (`MbarRow.loc`): the query's two, and per stage `b` of the
block loop (the phase word `W b`) the stage's `dequantReady`, `qkDone`, `soReady` and `svDone`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A word `c` bytes above the shared base names the object at that offset. -/
theorem smLoc_sbw (hp : Pre P L m) {c : Nat} (hc : c ≤ 222944) :
    smLoc L g (addi (sbw L) c) 0 = ⟨.shared, g / L.block, L.sharedBase + c⟩ := by
  have h3 := sharedBase_lt hp
  simp only [smLoc, addi, r32, i32, sbw, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt, Loc.mk.injEq, true_and]
  omega

/-- A stage's word `c` bytes above the stage's base names the object at offset `c + 8 b`. -/
theorem smLoc_bb (hp : Pre P L m) (b : Fin 2) {c : Nat} (hc : c ≤ 222936) :
    smLoc L g (addi (bb L (W b.val)) c) 0 =
      ⟨.shared, g / L.block, L.sharedBase + (c + 8 * b.val)⟩ := by
  have h3 := sharedBase_lt hp
  fin_cases b <;>
  simp only [smLoc, addi, add32, shl, r32, i32, sbw, bb, W, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_shiftLeft, Loc.mk.injEq, true_and] <;>
  simp <;> omega

theorem qTma_loc (hp : Pre P L m) : smLoc L g (qTmaW L) 0 = MbarRow.loc L g .qTma :=
  smLoc_sbw hp (by decide)

theorem qUt_loc (hp : Pre P L m) : smLoc L g (qUtccpW L) 0 = MbarRow.loc L g .qUtccp :=
  smLoc_sbw hp (by decide)

theorem ready_loc (hp : Pre P L m) (b : Fin 2) :
    smLoc L g (readyW L (W b.val)) 0 = MbarRow.loc L g (.dequantReady b) :=
  smLoc_bb hp b (by decide)

theorem qk_loc (hp : Pre P L m) (b : Fin 2) :
    smLoc L g (qkW L (W b.val)) 0 = MbarRow.loc L g (.qkDone b) :=
  smLoc_bb hp b (by decide)

theorem so_loc (hp : Pre P L m) (b : Fin 2) :
    smLoc L g (soW L (W b.val)) 0 = MbarRow.loc L g (.soReady b) :=
  smLoc_bb hp b (by decide)

theorem sv_loc (hp : Pre P L m) (b : Fin 2) :
    smLoc L g (svW L (W b.val)) 0 = MbarRow.loc L g (.svDone b) :=
  smLoc_bb hp b (by decide)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's reference invariant

The role's events follow one fixed order: the election, the eight Q loads, the arrival on
`bar_q_tma` and its successful poll, the sixteen copies, the commit to `bar_q_utccp` and its
successful poll (the prologue, positions `Site.pro`), then per block `r` the poll of
`bar_dequant_ready[r % 2]`, sixteen MMAs, the commit to `bar_qk_done[r % 2]`, the poll of
`bar_so_ready[r % 2]`, eight MMAs and the commit to `bar_sv_done[r % 2]` (positions `Site.idx`),
and the CTA barrier `12`. The ledger's counts at a state are the counts of that order up to the
state's place (`cntAt`): the prologue's (`proCnt`) and the blocks' (`loopCnt`, with the ring's
uses `V5.ringUses 2 b r` of stage `b` among the first `r` blocks).

The block loop's registers are the block's words (`LoopOk`): the block counter `cnt` is the
block `r`, the phase `pha` is `r % 2`, the parity word `par` is `r / 2 % 2` and the negative
counter `neg` is `r - R` modulo `2 ^ 32`, for the number of blocks `R` the two lengths give
(`rounds`). Before undefined behaviour (the class `ub`) the counts are `cntAt` at the state's
place (`Ref`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-! ### The objects -/

section
variable (L : Launch) (g : Nat)

@[expose, irreducible] def qTmaL : Loc := smLoc L g (qTmaW L) 0
@[expose, irreducible] def qUtL : Loc := smLoc L g (qUtccpW L) 0
@[expose, irreducible] def readyL (b : Nat) : Loc := smLoc L g (readyW L (W b)) 0
@[expose, irreducible] def qkL (b : Nat) : Loc := smLoc L g (qkW L (W b)) 0
@[expose, irreducible] def soL (b : Nat) : Loc := smLoc L g (soW L (W b)) 0
@[expose, irreducible] def svL (b : Nat) : Loc := smLoc L g (svW L (W b)) 0
end

/-- The role's objects as parameters of the counts: the count lemmas see them as variables. -/
structure Objs where
  qTma : Loc
  qUt : Loc
  ready : Nat → Loc
  qk : Nat → Loc
  so : Nat → Loc
  sv : Nat → Loc

/-- The launch's objects. -/
@[expose]
def objs (L : Launch) (g : Nat) : Objs :=
  ⟨qTmaL L g, qUtL L g, readyL L g, qkL L g, soL L g, svL L g⟩

/-! ### Places -/

/-- `1` when `p` holds. -/
abbrev ind (p : Prop) [Decidable p] : Nat := if p then 1 else 0

/-- The place of a site in the prologue: the events before it. -/
@[expose]
def Site.pro : Site → Nat
  | .elect => 0
  | .loadTopk | .loadExtra | .trap | .leave _ => 1
  | .qLoad k => 1 + k.val
  | .qArrive => 9
  | .qWait => 10
  | .qFence => 11
  | .qCopy k => 12 + k.val
  | .qCopyCommit => 28
  | .qCopyWait => 29
  | .qCopyFence => 30
  | _ => 31

/-- The place of a site in a block: the block's events before it. -/
@[expose]
def Site.idx : Site → Nat
  | .kvFence => 1
  | .qk k => 2 + k.val
  | .qkCommit => 18
  | .soWait => 19
  | .soFence => 20
  | .pv k => 21 + k.val
  | .pvCommit => 29
  | _ => 0

/-- The MMAs of a block before place `i`. -/
@[expose]
def mmaIn (i : Nat) : Nat :=
  if i < 2 then 0 else if i ≤ 18 then i - 2 else if i ≤ 20 then 16 else i - 5

section
variable (O : Objs)

/-- The prologue's counts before place `j`. -/
@[expose]
def proCnt (j : Nat) : Cnt → Nat
  | .tma => min (j - 1) 8
  | .arrive l => ind (l = O.qTma ∧ 10 ≤ j)
  | .acq l => ind (l = O.qTma ∧ 11 ≤ j) + ind (l = O.qUt ∧ 30 ≤ j)
  | .cp => min (j - 12) 16
  | .commit l => ind (l = O.qUt ∧ 29 ≤ j)
  | .elect => ind (1 ≤ j)
  | _ => 0

/-- The uses of stage `b` among blocks before block `r`, place `i`, from place `k` of a block. -/
@[expose]
def useAt (b r i k : Nat) : Nat := V5.ringUses 2 b r + ind (r % 2 = b ∧ k ≤ i)

/-- The blocks' counts before place `i` of block `r`. -/
@[expose]
def loopCnt (r i : Nat) : Cnt → Nat
  | .acq l =>
    ind (l = O.ready 0) * useAt 0 r i 1 + ind (l = O.ready 1) * useAt 1 r i 1 +
      ind (l = O.so 0) * useAt 0 r i 20 + ind (l = O.so 1) * useAt 1 r i 20
  | .commit l =>
    ind (l = O.qk 0) * useAt 0 r i 19 + ind (l = O.qk 1) * useAt 1 r i 19 +
      ind (l = O.sv 0) * V5.ringUses 2 0 r + ind (l = O.sv 1) * V5.ringUses 2 1 r
  | .mma => 24 * r + mmaIn i
  | _ => 0

/-- **The counts at a place**: prologue place `j`, block `r` at place `i`, and the CTA barrier
when `fin`. -/
@[expose]
def cntAt (j r i : Nat) (fin : Bool) (c : Cnt) : Nat :=
  proCnt O j c + loopCnt O r i c + if fin then ind (c = .bar 12) else 0
end

/-! ### The block loop -/

/-- The blocks the two lengths give (none for a total below 64). -/
@[expose]
def rounds (l0 l1 : BitVec 64) : Nat :=
  if scmpi .lt .s (r27 l0 l1) 64 then 0 else (nblk l0 l1).toNat

/-- The loop registers are block `r`'s words. -/
@[expose]
def LoopOk (d : D) : Prop :=
  let R := rounds d.l0 d.l1
  let r := d.cnt.toNat
  scmpi .lt .s (r27 d.l0 d.l1) 64 = false ∧ 1 ≤ R ∧ R < 2 ^ 26 ∧ r < R ∧ d.cnt = W r ∧
    d.pha = W (r % 2) ∧ d.par = W (r / 2 % 2) ∧ d.neg = W ((2 ^ 32 - R + r) % 2 ^ 32)

/-- A loop site. -/
@[expose]
def Site.inLoop : Site → Bool
  | .kvWait | .kvFence | .qk _ | .qkCommit | .soWait | .soFence | .pv _ | .pvCommit => true
  | _ => false

/-- The role's place facts and counts at a state, before undefined behaviour. -/
@[expose]
def RefCore (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) : Prop :=
  match d.site with
  | .exit =>
    (∀ c, c ≠ .ub → n c = cntAt (objs L g) 1 0 0 false c) ∨
      ∀ c, c ≠ .ub → n c = cntAt (objs L g) 31 (rounds d.l0 d.l1) 0 true c
  | .outBar => ∀ c, c ≠ .ub → n c = cntAt (objs L g) 31 (rounds d.l0 d.l1) 0 false c
  | s => if s.inLoop then
      LoopOk d ∧ ∀ c, c ≠ .ub → n c = cntAt (objs L g) 31 d.cnt.toNat s.idx false c
    else ∀ c, c ≠ .ub → n c = cntAt (objs L g) s.pro 0 0 false c

/-- **The MMA warp's reference invariant**: before undefined behaviour, the place facts and
counts. -/
@[expose]
def Ref (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) : Prop := n .ub = 0 → RefCore L g d n

/-- **The sites' launch facts**: a length load's pointer is set, and the hand-back state is the
idle code's first event. -/
@[expose]
def SiteOk (P : Params) (L : Launch) (g : Nat) (d : D) : Prop :=
  (d.site = .loadTopk → eqz64 (pw8 (P.topkLenBase.getD 0)) = false) ∧
    (d.site = .loadExtra → eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false) ∧
    ∀ s, d.site = .leave s → s = idleFirst P L g

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's shared descriptor words, decoded

The words of the shape table (`qkBW`, `pvBW`, `pvAW`, `cpW`, `Ev.lean`) decode to the descriptors
of `Lib/MmaFoot.lean` at the tiles of the workspace (`Pre.sharedBase`, `Pre.sharedAlignment`,
`Pre.sharedRange`): QK MMA `k`'s B is `keyDesc` of the phase's dequantized tile, PV MMA `k`'s B
`valueDesc` of it, PV MMA `k`'s A `probDesc` of the P tile (byte 204800), copy `k`'s source
`keyDesc` of the query tile (byte 0). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof MmaFoot
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

private theorem shl_W {a : Nat} (h : a * 8 < 2 ^ 32) : shl (W a) 3 = W (a * 8) := by
  apply BitVec.eq_of_toNat_eq
  have h3 : (i32 3).toNat = 3 := by decide
  simp only [shl, h3]
  simp [r32, truncBits, W, Nat.shiftLeft_eq]
  omega

private theorem mad_W {a b c : Nat} (h : a * b + c < 2 ^ 32) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 31) (hc : c < 2 ^ 32) :
    mad32 (W a) (i32 (b : Int)) (W c) = W (a * b + c) := by
  rw [i32_W hb]
  apply BitVec.eq_of_toNat_eq
  have ha' : a % 4294967296 = a := Nat.mod_eq_of_lt ha
  have hb' : b % 4294967296 = b := Nat.mod_eq_of_lt (by omega)
  have hc' : c % 4294967296 = c := Nat.mod_eq_of_lt hc
  simp [mad32, r32, truncBits, W, ha', hb', hc']
  omega

private theorem shru_W {a : Nat} (h : a < 2 ^ 32) : shru (W a) 4 = W (a / 16) := by
  apply BitVec.eq_of_toNat_eq
  have h4 : (i32 4).toNat = 4 := by decide
  simp only [shru, h4]
  simp [r32, truncBits, W, Nat.shiftRight_eq_div_pow]
  omega

private theorem andi_W {a : Nat} (h : a < 2 ^ 32) : andi (W a) 16383 = W (a % 16384) := by
  apply BitVec.eq_of_toNat_eq
  have hi : i32 16383 = W 16383 := by decide
  simp only [andi, hi]
  simp [r32, truncBits, W]
  have hmask : a &&& 16383 = a % 16384 := Nat.and_two_pow_sub_one_eq_mod a 14
  have ha : a % 18446744073709551616 = a := Nat.mod_eq_of_lt (by omega)
  have ha32 : a % 4294967296 = a := Nat.mod_eq_of_lt h
  rw [ha32, ha, hmask]
  omega

private theorem zext_W {a : Nat} (h : a < 2 ^ 32) : zext (W a) = W a := by
  apply BitVec.eq_of_toNat_eq
  simp only [zext, r32, truncBits, W, BitVec.toNat_ofNat]
  omega

private theorem ori_W {a C : Nat} (h : a < 2 ^ 16) (hC : C % 2 ^ 16 = 0) (hC' : C < 2 ^ 63) :
    ori64 (W a) (C : Int) = W (a + C) := by
  apply BitVec.eq_of_toNat_eq
  simp only [ori64, r64, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.toNat_or]
  rw [Int.toNat_emod (by omega) (by omega)]
  simp only [Int.toNat_natCast]
  have ha : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  have hc : C % 2 ^ 64 = C := Nat.mod_eq_of_lt (by omega)
  have hCdiv : 2 ^ 16 * (C / 2 ^ 16) = C :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hC)
  have hor : C + a = C ||| a := by
    rw [← hCdiv]
    exact Nat.two_pow_add_eq_or_of_lt h (C / 2 ^ 16)
  simp only [ha, hc, Nat.or_comm a C, ← hor]
  omega

private theorem lo32_W {a : Nat} (h : a < 2 ^ 64) : lo32 (W a) = W (a % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo32, truncBits, W, BitVec.toNat_ofNat]
  omega

private theorem hi32_W {a : Nat} (h : a < 2 ^ 64) : hi32 (W a) = W (a / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [hi32, truncBits, W, BitVec.toNat_ofNat]
  omega

private theorem join_W {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    join (W a) (W b) = W (a + b * 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [join, W, BitVec.toNat_ofNat, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt (a := b) (by omega),
    Nat.mod_eq_of_lt (a := b * 2 ^ 32) (by omega), Nat.or_comm,
    Nat.mul_comm b (2 ^ 32), ← Nat.two_pow_add_eq_or_of_lt ha]
  omega

variable {P : Params} {L : Launch} {m : Mem0}

theorem base_facts (hp : Pre P L m) :
    L.sharedBase % 1024 = 0 ∧ L.sharedBase + 223232 ≤ 2 ^ 18 := by
  have h1 := hp.sharedAlignment
  have h2 := hp.sharedBase
  have h3 := hp.sharedRange
  unfold sharedBytes at h3
  rw [h2]
  omega

private theorem sbw_W (hB : L.sharedBase < 2 ^ 32) : sbw L = W L.sharedBase := by
  apply BitVec.eq_of_toNat_eq
  simp [sbw, truncBits, W]
  omega

private theorem rd116_W (hB : L.sharedBase + 223232 ≤ 2 ^ 18) {h : Nat} (hh : h < 2) :
    rd116 L (W h) = W ((L.sharedBase + 65536 * h) / 16) := by
  have hm := mad_W (a := h) (b := 65528) (c := L.sharedBase + h * 8) (by omega) (by omega)
    (by omega) (by omega)
  simp only [Nat.cast_ofNat] at hm
  simp only [rd116, bb]
  rw [sbw_W (by omega), shl_W (by omega), add32_W (by omega), hm, shru_W (by omega),
    andi_W (by omega), zext_W (by omega)]
  congr 1
  omega

private theorem addi64_W {a n : Nat} (hn : n < 2 ^ 63) :
    addi64 (W a) (n : Int) = W (a + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addi64, r64, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  rw [Int.toNat_emod (by omega) (by omega)]
  simp only [Int.toNat_natCast]
  omega

private theorem qkOff_eq (k : Nat) : qkOff k = ((qkDelta k : Nat) : Int) := by
  simp [qkOff, qkDelta]

private theorem pvOff_eq {k : Nat} (hk : k < 8) : pvOff k = ((pvDelta k : Nat) : Int) := by
  unfold pvOff pvDelta
  interval_cases k <;> rfl

private theorem pvAOff_eq {k : Nat} (hk : k < 8) : pvAOff k = ((128 * (k / 2) : Nat) : Int) := by
  unfold pvAOff
  interval_cases k <;> rfl

/-- The word `x` with the high constant `C`: `x | C`. -/
private theorem ori_hi {a C : Nat} (ha : a < 2 ^ 16) (hC : C % 2 ^ 16 = 0) (hC' : C < 2 ^ 63)
    {c : Int} (hc : c = (C : Int)) : ori64 (W a) c = W (a + C) := by
  rw [hc]; exact ori_W ha hC hC'

/-- A word `n + C` advanced in its low half by `d`. -/
private theorem advance {n C d : Nat} (hn : n + C % 2 ^ 32 + d < 2 ^ 32) (hd : d < 2 ^ 31)
    (hC : C < 2 ^ 64) :
    join (addi (lo32 (W (n + C))) (d : Int)) (hi32 (W (n + C))) = W (n + d + C) := by
  have hc : (n + C) % 2 ^ 32 = n + C % 2 ^ 32 := by omega
  rw [lo32_W (by omega), hi32_W (by omega), hc, addi_W hd hn, join_W hn (by omega)]
  congr 1
  omega

private theorem kd_W (hB : L.sharedBase + 223232 ≤ 2 ^ 18) {h : Nat} (hh : h < 2) :
    kd L (W h) = W ((L.sharedBase + 65536 * h) / 16 + keyHi) := by
  simp only [kd]
  rw [rd116_W hB hh]
  exact ori_hi (by omega) (by decide) (by decide) (by simp [keyHi])

private theorem vd_W (hB : L.sharedBase + 223232 ≤ 2 ^ 18) {h : Nat} (hh : h < 2) :
    vd L (W h) = W ((L.sharedBase + 65536 * h) / 16 + valueHi) := by
  simp only [vd]
  rw [rd116_W hB hh]
  exact ori_hi (by omega) (by decide) (by decide) (by simp [valueHi])

/-- **QK MMA `k`'s B word**: the key descriptor of the phase's tile. -/
theorem qkBW_eq (hp : Pre P L m) {h k : Nat} (hh : h < 2) (hk : k < 16) :
    qkBW L (W h) k = W ((L.sharedBase + 65536 * h) / 16 + qkDelta k + keyHi) := by
  obtain ⟨-, hB⟩ := base_facts hp
  unfold qkBW
  split
  · subst k; rw [kd_W hB hh]; simp [qkDelta]
  · rw [kd_W hB hh, qkOff_eq]
    exact advance (by unfold qkDelta keyHi; omega) (by unfold qkDelta; omega) (by decide)

/-- **PV MMA `k`'s B word**: the value descriptor of the phase's tile. -/
theorem pvBW_eq (hp : Pre P L m) {h k : Nat} (hh : h < 2) (hk : k < 8) :
    pvBW L (W h) k = W ((L.sharedBase + 65536 * h) / 16 + pvDelta k + valueHi) := by
  obtain ⟨-, hB⟩ := base_facts hp
  unfold pvBW
  split
  · subst k; rw [vd_W hB hh]; simp [pvDelta]
  · rw [vd_W hB hh, pvOff_eq hk]
    exact advance (by unfold pvDelta valueHi; omega) (by unfold pvDelta; omega) (by decide)

/-- **PV MMA `k`'s A word**: the P tile's descriptor. -/
theorem pvAW_eq (hp : Pre P L m) {k : Nat} (hk : k < 8) :
    pvAW L k = W ((L.sharedBase + 204800) / 16 + 128 * (k / 2) + probHi) := by
  obtain ⟨-, hB⟩ := base_facts hp
  have h104 : rd104 L = W ((L.sharedBase + 204800) / 16 + probHi) := by
    have ha := addi_W (a := L.sharedBase) (n := 204800) (by omega) (by omega)
    simp only [Nat.cast_ofNat] at ha
    simp only [rd104]
    rw [sbw_W (by omega), ha, shru_W (by omega), andi_W (by omega), zext_W (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ori_hi (by omega) (by decide) (by decide) (by simp [probHi])
  unfold pvAW
  split
  · rename_i h0; rw [h104, h0]; simp
  · rw [h104, pvAOff_eq hk]
    exact advance (by unfold probHi; omega) (by omega) (by decide)

/-- **Copy `k`'s source word**: the key-layout descriptor of the query tile. -/
theorem cpW_eq (hp : Pre P L m) {k : Nat} (hk : k < 16) :
    cpW L k = W (L.sharedBase / 16 + qkDelta k + keyHi) := by
  obtain ⟨-, hB⟩ := base_facts hp
  have h87 : rd87 L = W (L.sharedBase / 16) := by
    simp only [rd87]
    rw [sbw_W (by omega), shru_W (by omega), andi_W (by omega), zext_W (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hoff : cpOff k = ((qkDelta k + keyHi : Nat) : Int) := by
    simp only [cpOff, qkOff_eq, keyHi]; push_cast; ring
  unfold cpW
  split
  · subst k; rw [h87]
    exact ori_hi (by omega) (by decide) (by decide) (by rw [hoff]; simp [qkDelta])
  · rw [h87, hoff, addi64_W (by unfold qkDelta keyHi; omega),
      ← Nat.add_assoc]

/-! ### The decoded descriptors -/

private theorem desc_eq {n s lead st : Nat} {sw : TcShared.Swizzle} (h : 16 * n = s) :
    some (⟨16 * n, lead, st, 0, false, false, sw⟩ : TcShared.Descriptor) =
      some ⟨s, lead, st, 0, false, false, sw⟩ := by
  rw [h]

/-- **QK MMA `k`'s B descriptor** is the key layout of the phase's dequantized tile. -/
theorem qkBW_decode (hp : Pre P L m) {h k : Nat} (hh : h < 2) (hk : k < 16) :
    TcShared.decode (qkBW L (W h) k).toNat = some (keyDesc (L.sharedBase + 65536 * h) k) := by
  obtain ⟨hA, hB⟩ := base_facts hp
  rw [qkBW_eq hp hh hk, toNat_W (by unfold qkDelta keyHi; omega),
    decode_key (by unfold qkDelta; omega)]
  exact desc_eq (by omega)

/-- **PV MMA `k`'s B descriptor** is the value layout of the phase's dequantized tile. -/
theorem pvBW_decode (hp : Pre P L m) {h k : Nat} (hh : h < 2) (hk : k < 8) :
    TcShared.decode (pvBW L (W h) k).toNat = some (valueDesc (L.sharedBase + 65536 * h) k) := by
  obtain ⟨hA, hB⟩ := base_facts hp
  rw [pvBW_eq hp hh hk, toNat_W (by unfold pvDelta valueHi; omega),
    decode_value (by unfold pvDelta; omega)]
  exact desc_eq (by omega)

/-- **PV MMA `k`'s A descriptor** is the P tile's. -/
theorem pvAW_decode (hp : Pre P L m) {k : Nat} (hk : k < 8) :
    TcShared.decode (pvAW L k).toNat = some (probDesc (L.sharedBase + 204800) k) := by
  obtain ⟨hA, hB⟩ := base_facts hp
  rw [pvAW_eq hp hk, toNat_W (by unfold probHi; omega), decode_prob (by omega)]
  exact desc_eq (by omega)

/-- **Copy `k`'s source descriptor** is the key layout of the query tile (byte 0). -/
theorem cpW_decode (hp : Pre P L m) {k : Nat} (hk : k < 16) :
    TcShared.decode (cpW L k).toNat = some (keyDesc L.sharedBase k) := by
  obtain ⟨hA, hB⟩ := base_facts hp
  rw [cpW_eq hp hk, toNat_W (by unfold qkDelta keyHi; omega),
    decode_key (by unfold qkDelta; omega)]
  exact desc_eq (by omega)

/-- The tiles' first bytes are multiples of 128. -/
theorem base_128 (hp : Pre P L m) (c : Nat) (hc : c % 128 = 0) : (L.sharedBase + c) % 128 = 0 := by
  obtain ⟨hA, -⟩ := base_facts hp
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

end

section

section

public section

/-! # The MMA warp's counts along its order

The classes of each event kind of the role (`cls_kind`), and the counts at each place of the
role's order plus the class of the event there are the counts at the next place (`pro_*` in the
prologue, `loop_*` in a block, `bar_step`). The objects are a parameter `O : Objs` (`Ref.lean`),
so the counts' unfolding never compares two object locations. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

noncomputable section
set_option linter.unusedSimpArgs false

variable {L : Launch} {g : Nat} {O : Objs}

/-- The counts after an event of class `X` (or of no class, `X = none`). -/
@[expose]
def plus (A : Cnt → Nat) (X : Option Cnt) (c : Cnt) : Nat :=
  A c + match X with | some x => ind (c = x) | none => 0

theorem cls_kind {e : Event} (hpc : inRole e = true) (c : Cnt) :
    (if cls c e then 1 else 0) = match kindOf e with | some x => ind (c = x) | none => 0 := by
  simp only [cls, hpc, Bool.true_and]
  cases kindOf e <;> simp [eq_comm]

/-- **The counts after a step**: from counts `A` at the state, those after the event. -/
theorem core_bump {n A B : Cnt → Nat} {e : Event} (hpc : inRole e = true)
    (hn : ∀ c, c ≠ .ub → n c = A c)
    (h : ∀ c, c ≠ .ub → plus A (kindOf e) c = B c) :
    ∀ c, c ≠ .ub → V5.SiteMachine.bump cls n e c = B c := fun c hc => by
  simp only [V5.SiteMachine.bump]
  have h' := h c hc
  unfold plus at h'
  rw [hn c hc, cls_kind hpc c]
  exact h'

/-- `.ub` is in no class but its own. -/
theorem bump_ub {n : Cnt → Nat} {e : Event} (hub : ∀ f, e.kind ≠ .ub f) (h : n .ub = 0) :
    V5.SiteMachine.bump cls n e .ub = 0 := by
  have hk : kindOf e ≠ some .ub := by
    unfold kindOf
    split <;> simp_all
  simp [V5.SiteMachine.bump, h, cls, hk]

/-- The counts' unfolding: the objects' indicators stay atoms. -/
macro "cnt_simp" : tactic => `(tactic| simp only [plus, cntAt, proCnt, loopCnt, ind, useAt,
    reduceCtorEq, Cnt.acq.injEq, Cnt.arrive.injEq, Cnt.commit.injEq, Cnt.bar.injEq, ↓reduceIte,
    Bool.false_eq_true, and_true, and_false, true_and, false_and, Nat.reduceLeDiff,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.le_refl, Nat.mul_add, Nat.mul_one,
    Nat.add_zero, Nat.zero_add])

/-- `cnt_step`: per class, the counts unfolded, the place facts in the context applied. -/
macro "cnt_step" : tactic => `(tactic| (intro c; cases c <;> cnt_simp <;>
    (try simp only [*, and_false, false_and, and_true, true_and, ↓reduceIte, Nat.reduceEqDiff])
    <;> omega))

/-- `cnt_stepN`: `cnt_step` at literal places (the MMA counts evaluated). -/
macro "cnt_stepN" : tactic => `(tactic| (intro c; cases c <;> cnt_simp <;>
    (try simp only [*, mmaIn, and_false, false_and, and_true, true_and, ↓reduceIte,
      Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceSub, Nat.lt_irrefl, Nat.mul_add,
      Nat.mul_one, Nat.mul_zero, Nat.add_zero]) <;> omega))

/-- An event of no class keeps the counts. -/
theorem plus_none (A : Cnt → Nat) : plus A none = A := by
  funext c
  simp [plus]

/-! ### The prologue -/

theorem pro_elect :
    ∀ c, plus (cntAt O 0 0 0 false) (some .elect) c = cntAt O 1 0 0 false c := by cnt_stepN

theorem pro_tma (j : Nat) (h1 : 1 ≤ j) (h8 : j ≤ 8) :
    ∀ c, plus (cntAt O j 0 0 false) (some .tma) c = cntAt O (j + 1) 0 0 false c := by
  have : ¬ 9 ≤ j := by omega
  have : ¬ 10 ≤ j := by omega
  have : ¬ 11 ≤ j := by omega
  have : ¬ 28 ≤ j := by omega
  have : ¬ 29 ≤ j := by omega
  have : ¬ 30 ≤ j := by omega
  cnt_step

theorem pro_arrive :
    ∀ c, plus (cntAt O 9 0 0 false) (some (.arrive O.qTma)) c = cntAt O 10 0 0 false c := by
  cnt_stepN

theorem pro_acqQ :
    ∀ c, plus (cntAt O 10 0 0 false) (some (.acq O.qTma)) c = cntAt O 11 0 0 false c := by
  cnt_stepN

/-- The two fences. -/
theorem pro_none (j : Nat) (h : j = 11 ∨ j = 30) :
    ∀ c, plus (cntAt O j 0 0 false) none c = cntAt O (j + 1) 0 0 false c := by
  rcases h with rfl | rfl <;> cnt_stepN

theorem pro_cp (j : Nat) (h1 : 12 ≤ j) (h8 : j ≤ 27) :
    ∀ c, plus (cntAt O j 0 0 false) (some .cp) c = cntAt O (j + 1) 0 0 false c := by
  have : 9 ≤ j := by omega
  have : 10 ≤ j := by omega
  have : 11 ≤ j := by omega
  have : ¬ 28 ≤ j := by omega
  have : ¬ 29 ≤ j := by omega
  have : ¬ 30 ≤ j := by omega
  have : 1 ≤ j := by omega
  cnt_step

theorem pro_commit :
    ∀ c, plus (cntAt O 28 0 0 false) (some (.commit O.qUt)) c = cntAt O 29 0 0 false c := by
  cnt_stepN

theorem pro_acqU :
    ∀ c, plus (cntAt O 29 0 0 false) (some (.acq O.qUt)) c = cntAt O 30 0 0 false c := by
  cnt_stepN

/-! ### A block -/

theorem loop_acqR (r : Nat) :
    ∀ c, plus (cntAt O 31 r 0 false) (some (.acq (O.ready (r % 2)))) c =
      cntAt O 31 r 1 false c := by
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;> rw [hr] <;> cnt_stepN

/-- The two fences. -/
theorem loop_none (r i : Nat) (h : i = 1 ∨ i = 20) :
    ∀ c, plus (cntAt O 31 r i false) none c = cntAt O 31 r (i + 1) false c := by
  rcases h with rfl | rfl <;> cnt_stepN

theorem loop_mma1 (r i : Nat) (h2 : 2 ≤ i) (h17 : i ≤ 17) :
    ∀ c, plus (cntAt O 31 r i false) (some .mma) c = cntAt O 31 r (i + 1) false c := by
  have : 1 ≤ i := by omega
  have : ¬ 18 ≤ i := by omega
  have : ¬ 19 ≤ i := by omega
  have : ¬ 20 ≤ i := by omega
  have : mmaIn (i + 1) = mmaIn i + 1 := by unfold mmaIn; split_ifs <;> omega
  cnt_step

theorem loop_mma2 (r i : Nat) (h2 : 21 ≤ i) (h17 : i ≤ 28) :
    ∀ c, plus (cntAt O 31 r i false) (some .mma) c = cntAt O 31 r (i + 1) false c := by
  have : 1 ≤ i := by omega
  have : 18 ≤ i := by omega
  have : 19 ≤ i := by omega
  have : 20 ≤ i := by omega
  have : mmaIn (i + 1) = mmaIn i + 1 := by unfold mmaIn; split_ifs <;> omega
  cnt_step

theorem loop_commitK (r : Nat) :
    ∀ c, plus (cntAt O 31 r 18 false) (some (.commit (O.qk (r % 2)))) c =
      cntAt O 31 r 19 false c := by
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;> rw [hr] <;> cnt_stepN

theorem loop_acqS (r : Nat) :
    ∀ c, plus (cntAt O 31 r 19 false) (some (.acq (O.so (r % 2)))) c =
      cntAt O 31 r 20 false c := by
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;> rw [hr] <;> cnt_stepN

/-- **The block's end**: the commit to `bar_sv_done[r % 2]` starts block `r + 1`. -/
theorem loop_end (r : Nat) :
    ∀ c, plus (cntAt O 31 r 29 false) (some (.commit (O.sv (r % 2)))) c =
      cntAt O 31 (r + 1) 0 false c := by
  have h0 := V5.ringUses_succ (S := 2) (s := 0) (by decide) r
  have h1 := V5.ringUses_succ (S := 2) (s := 1) (by decide) r
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;> rw [hr] <;> cnt_stepN

/-- **The CTA barrier.** -/
theorem bar_step {R : Nat} (c : Cnt) :
    plus (cntAt O 31 R 0 false) (some (.bar 12)) c = cntAt O 31 R 0 true c := by
  simp [plus, cntAt]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's reference invariant across one step: the tools

`RefCore` at a prologue site and at a loop site (`core_pro`, `core_loop`); the objects of the
event table as the launch's objects (`qTma_eq`, `ready_eq`, …); the counts after a step from a
prologue or loop place (`pro_bump`, `loop_bump`), and an event of a state with a successor is at a
pc of the role (`inRole_of_next`). -/

/-! # The MMA warp's block words

The block count of a total of at least 64 (`rounds_pos`) and the words of the block loop's
entry (`entry_words`) and end (`end_words`): the block counter, phase, parity word and negative
counter of block `r + 1` are the end's terms on block `r`'s, and the loop goes on exactly when
`r + 1` is below the block count. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- A 32-bit word whose signed value is at least 64 is a word below `2 ^ 31`. -/
theorem r27_range {x : BitVec 64} (hx : x.toNat < 2 ^ 32) (h : scmpi .lt .s x 64 = false) :
    64 ≤ x.toNat ∧ x.toNat < 2 ^ 31 := by
  simp only [scmpi, PTX.compare, r32, truncBits, i32, toSigned, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, decide_eq_false_iff_not] at h
  split_ifs at h <;> omega

theorem W_toNat {x : BitVec 64} : W x.toNat = x := by simp [W]

/-- **The block count**: a total of at least 64 gives between 1 and `2 ^ 25` blocks, and the
negative counter's first word. -/
theorem rounds_pos {l0 l1 : BitVec 64} (h : scmpi .lt .s (r27 l0 l1) 64 = false) :
    1 ≤ rounds l0 l1 ∧ rounds l0 l1 < 2 ^ 26 ∧
      neg32 (nblk l0 l1) = W ((2 ^ 32 - rounds l0 l1) % 2 ^ 32) := by
  have hx : (r27 l0 l1).toNat < 2 ^ 32 := by
    simp only [r27, add32, truncBits, BitVec.toNat_ofNat]; omega
  obtain ⟨h1, h2⟩ := r27_range hx h
  have hw : r27 l0 l1 = W (r27 l0 l1).toNat := W_toNat.symm
  have hn : nblk l0 l1 = W ((r27 l0 l1).toNat / 64) := by
    unfold nblk
    rw [hw]
    w32_norm
  simp only [rounds, h, Bool.false_eq_true, ↓reduceIte, hn]
  rw [toNat_W (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [neg32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_neg]
  omega

/-- The phase and parity words after a block, on the words of `0` and `1`. -/
theorem phase_next (h q : Nat) (hh : h < 2) (hq : q < 2) :
    andi (not32 (W h)) 1 = W (1 - h) ∧
      sel (PTX.compare .ne .b 16 (truncBits 16 (andi16 (W q) 255))
        (truncBits 16 (andi16 (truncBits 16 (r32 (W h))) 255))) (i16 1) (i16 0) =
        W (if q = h then 0 else 1) := by
  interval_cases h <;> interval_cases q <;> decide

/-- **The words after block `r`**: those of block `r + 1`, and the loop goes on exactly when
`r + 1` is below the block count `R`. -/
theorem end_words {r R : Nat} (hr : r < R) (hR : R < 2 ^ 26) :
    addi (W r) 1 = W (r + 1) ∧ andi (not32 (W (r % 2))) 1 = W ((r + 1) % 2) ∧
      sel (PTX.compare .ne .b 16 (truncBits 16 (andi16 (W (r / 2 % 2)) 255))
        (truncBits 16 (andi16 (truncBits 16 (r32 (W (r % 2)))) 255))) (i16 1) (i16 0) =
        W ((r + 1) / 2 % 2) ∧
      addi (W ((2 ^ 32 - R + r) % 2 ^ 32)) 1 = W ((2 ^ 32 - R + (r + 1)) % 2 ^ 32) ∧
      scmpi .ne .b (addi (W ((2 ^ 32 - R + r) % 2 ^ 32)) 1) 0 = decide (r + 1 ≠ R) := by
  obtain ⟨hp1, hp2⟩ := phase_next (r % 2) (r / 2 % 2) (by omega) (by omega)
  have ha : addi (W ((2 ^ 32 - R + r) % 2 ^ 32)) 1 = W ((2 ^ 32 - R + (r + 1)) % 2 ^ 32) := by
    rw [addi_Wm (by omega) (by omega)]
    congr 1
    simp only [Int.toNat_one]
    omega
  refine ⟨?_, ?_, ?_, ha, ?_⟩
  · rw [show ((1 : Int)) = ((1 : Nat) : Int) from rfl, addi_W (by omega) (by omega)]
  · rw [hp1]; congr 1; omega
  · rw [hp2]; congr 1
    have h4 := Nat.mod_lt r (show 4 > 0 by omega)
    have h5 := Nat.div_add_mod r 4
    split_ifs <;> interval_cases hr4 : r % 4 <;> omega
  · rw [ha, scmpi_ne_b_W (by omega) (by omega) (by omega)]
    simp only [Int.toNat_zero, decide_eq_decide]
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- A prologue site: neither in the loop nor the barrier or the exit. -/
@[expose]
def ProSite (s : Site) : Prop := s.inLoop = false ∧ s ≠ .exit ∧ s ≠ .outBar

theorem core_pro {d : D} {n : Cnt → Nat} (h : ProSite d.site) :
    RefCore L g d n ↔ ∀ c, c ≠ .ub → n c = cntAt (objs L g) d.site.pro 0 0 false c := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold RefCore
  split
  · contradiction
  · contradiction
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]

theorem core_loop {d : D} {n : Cnt → Nat} (h : d.site.inLoop = true) :
    RefCore L g d n ↔
      LoopOk d ∧ ∀ c, c ≠ .ub → n c = cntAt (objs L g) 31 d.cnt.toNat d.site.idx false c := by
  unfold RefCore
  split
  · rename_i hs; rw [hs] at h; cases h
  · rename_i hs; rw [hs] at h; cases h
  · simp only [h, ↓reduceIte]

/-! ### The objects -/

theorem qTma_eq : (objs L g).qTma = smLoc L g (qTmaW L) 0 := by unfold objs qTmaL; rfl
theorem qUt_eq : (objs L g).qUt = smLoc L g (qUtccpW L) 0 := by unfold objs qUtL; rfl
theorem ready_eq (b : Nat) : (objs L g).ready b = smLoc L g (readyW L (W b)) 0 := by
  unfold objs readyL; rfl
theorem qk_eq (b : Nat) : (objs L g).qk b = smLoc L g (qkW L (W b)) 0 := by unfold objs qkL; rfl
theorem so_eq (b : Nat) : (objs L g).so b = smLoc L g (soW L (W b)) 0 := by unfold objs soL; rfl
theorem sv_eq (b : Nat) : (objs L g).sv b = smLoc L g (svW L (W b)) 0 := by unfold objs svL; rfl

/-! ### The counts after a step -/

theorem pro_bump {d : D} {n B : Cnt → Nat} {e : Event} {X : Option Cnt} (hpc : inRole e = true)
    (hk : kindOf e = X) (hd : ProSite d.site) (hJ : RefCore L g d n)
    (hc : ∀ c, plus (cntAt (objs L g) d.site.pro 0 0 false) X c = B c) :
    ∀ c, c ≠ .ub → V5.SiteMachine.bump cls n e c = B c :=
  core_bump hpc ((core_pro hd).1 hJ) fun c _ => hk ▸ hc c

theorem loop_bump {d : D} {n B : Cnt → Nat} {e : Event} {X : Option Cnt} (hpc : inRole e = true)
    (hk : kindOf e = X) (hd : d.site.inLoop = true) (hJ : RefCore L g d n)
    (hc : ∀ c, plus (cntAt (objs L g) 31 d.cnt.toNat d.site.idx false) X c = B c) :
    LoopOk d ∧ ∀ c, c ≠ .ub → V5.SiteMachine.bump cls n e c = B c :=
  ⟨((core_loop hd).1 hJ).1, core_bump hpc ((core_loop hd).1 hJ).2 fun c _ => hk ▸ hc c⟩

/-- A prologue step to a prologue site. -/
theorem pro_next {d d' : D} {n : Cnt → Nat} {e : Event} {X : Option Cnt}
    (hpc : inRole e = true) (hk : kindOf e = X) (hd : ProSite d.site) (hd' : ProSite d'.site)
    (hJ : RefCore L g d n)
    (hc : ∀ c, plus (cntAt (objs L g) d.site.pro 0 0 false) X c =
      cntAt (objs L g) d'.site.pro 0 0 false c) :
    RefCore L g d' (V5.SiteMachine.bump cls n e) :=
  (core_pro hd').2 (pro_bump hpc hk hd hJ hc)

/-- A step inside a block, keeping the loop registers. -/
theorem loop_next {d d' : D} {n : Cnt → Nat} {e : Event} {X : Option Cnt}
    (hpc : inRole e = true) (hk : kindOf e = X) (hd : d.site.inLoop = true)
    (hd' : d'.site.inLoop = true) (hw : LoopOk d → LoopOk d') (hcnt : d'.cnt = d.cnt)
    (hJ : RefCore L g d n)
    (hc : ∀ c, plus (cntAt (objs L g) 31 d.cnt.toNat d.site.idx false) X c =
      cntAt (objs L g) 31 d.cnt.toNat d'.site.idx false c) :
    RefCore L g d' (V5.SiteMachine.bump cls n e) := by
  obtain ⟨hL, hb⟩ := loop_bump hpc hk hd hJ hc
  refine (core_loop hd').2 ⟨hw hL, ?_⟩
  rw [hcnt]
  exact hb

/-- The class of a successful poll, and a failed poll in none. -/
theorem kindOf_wait {e : Event} {l : Loc} {q : Nat} {ok : Bool} {sc : MbarScope}
    (h : e.kind = .wait l q ok true sc) : kindOf e = if ok then some (.acq l) else none := by
  cases ok <;> simp [kindOf, h]

/-- The successor of a site with one. -/
theorem inRole_of_next {d d' : D} {e : Event} (hpc : e.pc = d.site.pc)
    (hn : succ P L g d e = some (some d')) : inRole e = true := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  simp only [inRole, hpc, decide_eq_true_eq]
  cases s with
  | trap => simp [succ] at hn
  | exit => simp [succ] at hn
  | leave => simp [succ] at hn
  | qLoad k => have := k.isLt; simp only [Site.pc]; omega
  | qCopy k => have := k.isLt; simp only [Site.pc]; split_ifs <;> omega
  | qk k => have := k.isLt; simp only [Site.pc]; split_ifs <;> omega
  | pv k => have := k.isLt; simp only [Site.pc]; split_ifs <;> omega
  | _ => simp only [Site.pc]; omega

/-- A state after the election's place: the exit, or a prologue site of place `1`. -/
theorem core_one {d : D} {m : Cnt → Nat}
    (hs : d.site = .exit ∨ ProSite d.site ∧ d.site.pro = 1)
    (hB : ∀ c, c ≠ .ub → m c = cntAt (objs L g) 1 0 0 false c) : RefCore L g d m := by
  rcases hs with hs | ⟨hs, h1⟩
  · unfold RefCore
    rw [hs]
    exact Or.inl hB
  · exact (core_pro hs).2 (h1 ▸ hB)

/-- A length load's successor is the transition at the word it read. -/
theorem ncWord_some {e : Event} {f : BitVec 64 → D} {d' : D} (h : ncWord e f = some (some d')) :
    ∃ x, d' = f x := by
  unfold ncWord at h
  split at h
  · split at h
    · split at h
      · exact ⟨_, (Option.some.inj (Option.some.inj h)).symm⟩
      · cases h
    · cases h
  · cases h

/-- A poll's successor. -/
theorem poll_some {d d' : D} {e : Event} {s : Site} {l : Loc} {q : Nat} {ok : Bool}
    {sc : MbarScope} (hk : e.kind = .wait l q ok true sc) (h : poll d e s = some (some d')) :
    d' = if ok then { d with site := s } else d := by
  simp only [poll, hk, Option.some.injEq] at h
  exact h.symm

/-- A poll at a prologue site. -/
theorem pro_poll {d d' : D} {n : Cnt → Nat} {e : Event} {s : Site} {l : Loc} {q : Nat}
    {ok : Bool} {sc : MbarScope} (hpc : inRole e = true) (hk : e.kind = .wait l q ok true sc)
    (hd : ProSite d.site) (hs : ProSite s) (hJ : RefCore L g d n)
    (hn : poll d e s = some (some d'))
    (hc : ∀ c, plus (cntAt (objs L g) d.site.pro 0 0 false) (some (.acq l)) c =
      cntAt (objs L g) s.pro 0 0 false c) :
    RefCore L g d' (V5.SiteMachine.bump cls n e) := by
  rw [poll_some hk hn]
  have hK := kindOf_wait hk
  cases ok
  · exact pro_next hpc hK hd hd hJ fun c => by simp [plus_none]
  · exact pro_next (d' := { d with site := s }) hpc hK hd hs hJ hc

/-- A poll at a loop site, to a loop site. -/
theorem loop_poll {d d' : D} {n : Cnt → Nat} {e : Event} {s : Site} {l : Loc} {q : Nat}
    {ok : Bool} {sc : MbarScope} (hpc : inRole e = true) (hk : e.kind = .wait l q ok true sc)
    (hd : d.site.inLoop = true) (hs : s.inLoop = true) (hJ : RefCore L g d n)
    (hn : poll d e s = some (some d'))
    (hc : ∀ c, plus (cntAt (objs L g) 31 d.cnt.toNat d.site.idx false) (some (.acq l)) c =
      cntAt (objs L g) 31 d.cnt.toNat s.idx false c) :
    RefCore L g d' (V5.SiteMachine.bump cls n e) := by
  rw [poll_some hk hn]
  have hK := kindOf_wait hk
  cases ok
  · exact loop_next hpc hK hd hd id rfl hJ fun c => by simp [plus_none]
  · exact loop_next (d' := { d with site := s }) hpc hK hd hs id rfl hJ hc

/-- The value of `k + 1` in `Fin (n + 2)` below the last. -/
theorem fin_succ {n : Nat} (k : Fin (n + 2)) (h : k.val ≠ n + 1) : (k + 1).val = k.val + 1 := by
  have := k.isLt
  rw [Fin.val_add, Fin.val_one]
  exact Nat.mod_eq_of_lt (by omega)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

end

section

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

public section

/-! # The MMA lane's counts on its named objects

The role's objects are the CTA's mbarriers (`obj_*`), and the counts `cntAt` of a block's place
on a stage's objects are the ring's uses (`cnt_ready`, `cnt_so`, `cnt_qk`, `cnt_sv`) and the
prologue's on the query's objects (`cnt_pro0`, `cnt_pro1`). For the role's trace-level exports
(`Mma/Export/Mbar.lean`, `Mma/Export/Time.lean`, `Mma/Export/Count.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0}

theorem mloc_eq_iff {g : Nat} {f f' : MbarFam} : loc L g f = loc L g f' ↔ f = f' := by
  constructor
  · intro h
    simp only [loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at h
    exact MbarFam.off_inj h
  · rintro rfl
    rfl

/-- A CTA's object named by the lane's own name is the lane's CTA's, of the same family. -/
theorem mloc_fam {g c : Nat} {f f' : MbarFam} (h : mbarLoc L c f = loc L g f') :
    c = g / L.block ∧ f = f' := by
  simp only [loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at h
  exact ⟨h.1, MbarFam.off_inj h.2⟩

section
variable {g : Nat} (hp : Pre P L m)
include hp

theorem obj_qTma : (objs L g).qTma = loc L g .qTma := qTma_eq.trans (qTma_loc hp)
theorem obj_qUt : (objs L g).qUt = loc L g .qUtccp := qUt_eq.trans (qUt_loc hp)
theorem obj_ready {b : Nat} (hb : b < 2) :
    (objs L g).ready b = loc L g (.dequantReady ⟨b, hb⟩) :=
  (ready_eq b).trans (ready_loc hp ⟨b, hb⟩)
theorem obj_qk {b : Nat} (hb : b < 2) : (objs L g).qk b = loc L g (.qkDone ⟨b, hb⟩) :=
  (qk_eq b).trans (qk_loc hp ⟨b, hb⟩)
theorem obj_so {b : Nat} (hb : b < 2) : (objs L g).so b = loc L g (.soReady ⟨b, hb⟩) :=
  (so_eq b).trans (so_loc hp ⟨b, hb⟩)
theorem obj_sv {b : Nat} (hb : b < 2) : (objs L g).sv b = loc L g (.svDone ⟨b, hb⟩) :=
  (sv_eq b).trans (sv_loc hp ⟨b, hb⟩)

/-! The counts of a block's place on a stage's objects. -/

theorem cnt_ready (r i : Nat) (b : Fin 2) :
    cntAt (objs L g) 31 r i false (.acq (loc L g (.dequantReady b))) =
      useAt b r i 1 := by
  fin_cases b <;>
    simp [cntAt, proCnt, loopCnt, obj_qTma hp, obj_qUt hp, obj_ready hp, obj_so hp,
      mloc_eq_iff, ind]

theorem cnt_so (r i : Nat) (b : Fin 2) :
    cntAt (objs L g) 31 r i false (.acq (loc L g (.soReady b))) = useAt b r i 20 := by
  fin_cases b <;>
    simp [cntAt, proCnt, loopCnt, obj_qTma hp, obj_qUt hp, obj_ready hp, obj_so hp,
      mloc_eq_iff, ind]

theorem cnt_qk (r i : Nat) (b : Fin 2) :
    cntAt (objs L g) 31 r i false (.commit (loc L g (.qkDone b))) = useAt b r i 19 := by
  fin_cases b <;>
    simp [cntAt, proCnt, loopCnt, obj_qUt hp, obj_qk hp, obj_sv hp, mloc_eq_iff, ind]

theorem cnt_sv (r i : Nat) (b : Fin 2) :
    cntAt (objs L g) 31 r i false (.commit (loc L g (.svDone b))) = V5.ringUses 2 b r := by
  fin_cases b <;>
    simp [cntAt, proCnt, loopCnt, obj_qUt hp, obj_qk hp, obj_sv hp, mloc_eq_iff, ind]

/-- The prologue's counts on the query's objects at places 10 and 29. -/
theorem cnt_pro0 : cntAt (objs L g) 10 0 0 false (.acq (loc L g .qTma)) = 0 := by
  simp [cntAt, proCnt, loopCnt, useAt, V5.ringUses, obj_qTma hp, obj_qUt hp,
    obj_ready hp, obj_so hp, mloc_eq_iff, ind]

theorem cnt_pro1 :
    cntAt (objs L g) 29 0 0 false (.acq (loc L g .qUtccp)) = 0 := by
  simp [cntAt, proCnt, loopCnt, useAt, V5.ringUses, obj_qTma hp, obj_qUt hp,
    obj_ready hp, obj_so hp, mloc_eq_iff, ind]
end


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's election in its ledger

After the election every count of the reference invariant holds one election (`elect_one`), and
the only site whose event is an election is the election site, at pc 1853 with the full mask
(`ev_elect`; a hand-back fires no event of its own). A step from a site after the election
stays after it and is no hand-back (`succ_post`). For the proof that the role's lane won its
election (`Common/MmaWon.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

noncomputable section

variable {L : Launch} {g : Nat}

/-- **After the election the ledger holds one election.** -/
theorem elect_one {d : D} {n : Cnt → Nat} (hc : RefCore L g d n) (hs : d.site ≠ .elect) :
    n .elect = 1 := by
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  unfold RefCore at hc
  cases site <;> simp only [Site.inLoop, Bool.false_eq_true, ↓reduceIte] at hc
  case elect => exact absurd rfl hs
  case exit =>
    rcases hc with hc | hc <;> rw [hc .elect (by simp)] <;> simp [cntAt, proCnt, loopCnt]
  case qCopy k =>
    rw [hc .elect (by simp)]
    simp only [cntAt, proCnt, loopCnt, Site.pro, ind]
    have h1 : 1 ≤ 12 + k.val := by omega
    simp [h1]
  case outBar => rw [hc .elect (by simp)]; simp [cntAt, proCnt, loopCnt]
  all_goals first
    | (rw [hc.2 .elect (by simp)]; simp [cntAt, proCnt, loopCnt])
    | (rw [hc .elect (by simp)]; simp [cntAt, proCnt, loopCnt, Site.pro, ind])


/-- **An election event is the election site's**, at pc 1853 with the full mask. -/
theorem ev_elect {d : D} {pc mk inst ld : Nat} (hl : ∀ s, d.site ≠ .leave s)
    (hev : Ev L g d ⟨pc, .elect mk inst ld⟩) :
    d.site = .elect ∧ pc = 1853 ∧ mk = 2 ^ 32 - 1 := by
  obtain ⟨hpc, hk⟩ := hev
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  simp only at hpc hk
  cases site <;> simp [EvK, PollEv, CommitEv, MmaEv] at hk
  case elect => exact ⟨rfl, hpc, by omega⟩
  case leave s => exact absurd rfl (hl s)

/-- A site after the election that is no hand-back. -/
@[expose]
def Post (s : Site) : Prop := s ≠ .elect ∧ ∀ i, s ≠ .leave i

/-- **A step from a site after the election stays after it.** -/
theorem succ_post {P : Params} {d d' : D} {f : Event} (hs : Post d.site)
    (h : succ P L g d f = some (some d')) : Post d'.site := by
  obtain ⟨hs, hl⟩ := hs
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp only [succ, ncWord, poll] at h
  case elect => exact absurd rfl hs
  case leave i => exact absurd rfl (hl i)
  all_goals ((repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h)
  all_goals simp [Post, afterTopk, lensD, loopEntry, loopEnd]
  all_goals (split_ifs <;> simp)

/-- **The elected lane's first site is after the election.** -/
theorem lead_post {P : Params} (d : D) : Post (leadNext P L g d).site := by
  unfold leadNext afterTopk lensD
  split_ifs <;> simp [Post]

/-- **A step keeps the two length words** except at the election and the two length loads. -/
theorem words_step {P : Params} {d a : D} {f : Event} (he : d.site ≠ .elect)
    (ht : d.site ≠ .loadTopk) (hx : d.site ≠ .loadExtra)
    (h : succ P L g d f = some (some a)) :
    a.l0 = d.l0 ∧ a.l1 = d.l1 ∧ a.site ≠ .loadTopk ∧ a.site ≠ .loadExtra := by
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp only [succ, poll] at h
  case elect => exact absurd rfl he
  case loadTopk => exact absurd rfl ht
  case loadExtra => exact absurd rfl hx
  all_goals ((repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h)
  all_goals (try unfold loopEntry)
  all_goals (try unfold loopEnd)
  all_goals (repeat' split) <;> simp

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's reference invariant is kept by every step

`ref_step`: from a state with `Ref`, an event of the state's shape that the machine follows leads
to a state with `Ref` for the bumped counts (an undefined-behaviour event bumps the class `ub`,
after which `Ref` asks nothing). `siteOk_next`: every state the machine reaches has its launch
facts (`SiteOk`): a length load's pointer is set, and the only hand-back state is the idle code's
first event (`leave (idleFirst P L g)`). -/

/-! # The MMA warp's reference invariant across a step of the block loop

One declaration per loop site: the objects of the events are the phase's (`LoopOk`: the phase
word is `r % 2`), the counts advance by `loop_*`; the block's end (`next_pvCommit`) moves to
block `r + 1` with its words (`end_words`) or to the CTA barrier, whose step reaches the exit
(`next_outBar`). -/

/-! # The MMA warp's reference invariant across a prologue step

`StepRef P L g s`: from a state at site `s` with `RefCore`, an event of the site's kind that is not
undefined behaviour, at a pc of the role, leads to a state with `RefCore` for the bumped counts.
One declaration per prologue site; the step from the last fence enters the block loop
(`next_qCopyFence`, by `rounds_pos`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- The step obligation of the reference invariant at site `s`. -/
@[expose]
def StepRef (P : Params) (L : Launch) (g : Nat) (s : Site) : Prop :=
  ∀ (l0 l1 neg cnt pha par : BitVec 64) (n : Cnt → Nat) (e : Event) (d' : D),
    inRole e = true → (∀ f, e.kind ≠ .ub f) → RefCore L g ⟨s, l0, l1, neg, cnt, pha, par⟩ n →
    EvK L g ⟨s, l0, l1, neg, cnt, pha, par⟩ e →
    succ P L g ⟨s, l0, l1, neg, cnt, pha, par⟩ e = some (some d') →
    RefCore L g d' (V5.SiteMachine.bump cls n e)

/-- A prologue site. -/
macro "pro_site" : term => `((by refine ⟨rfl, ?_, ?_⟩ <;> simp))

theorem next_elect : StepRef P L g .elect := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  obtain ⟨inst, ld, hk⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  have hK : kindOf e = some .elect := by simp [kindOf, hk]
  have hB := pro_bump (B := cntAt (objs L g) 1 0 0 false) hpc hK pro_site hJ pro_elect
  simp only [succ, hk, Option.some.injEq] at hn
  subst hn
  refine core_one ?_ hB
  split_ifs
  · unfold leadNext afterTopk lensD
    split_ifs <;> first | exact .inl rfl | exact .inr ⟨pro_site, rfl⟩
  · exact .inr ⟨pro_site, rfl⟩

theorem next_loadTopk : StepRef P L g .loadTopk := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  obtain ⟨a, bs, hk⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  have hK : kindOf e = none := by simp [kindOf, hk]
  have hB := pro_bump (B := cntAt (objs L g) 1 0 0 false) hpc hK pro_site hJ
    (by simp [plus_none, Site.pro])
  obtain ⟨x, rfl⟩ := ncWord_some hn
  refine core_one ?_ hB
  unfold afterTopk lensD
  split_ifs <;> exact .inr ⟨pro_site, rfl⟩

theorem next_loadExtra : StepRef P L g .loadExtra := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  obtain ⟨a, bs, hk⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  have hK : kindOf e = none := by simp [kindOf, hk]
  have hB := pro_bump (B := cntAt (objs L g) 1 0 0 false) hpc hK pro_site hJ
    (by simp [plus_none, Site.pro])
  obtain ⟨x, rfl⟩ := ncWord_some hn
  refine core_one ?_ hB
  unfold lensD
  split_ifs <;> exact .inr ⟨pro_site, rfl⟩

theorem next_qLoad (k : Fin 8) : StepRef P L g (.qLoad k) := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  obtain ⟨a, s, hk, -⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  have hK : kindOf e = some .tma := by simp [kindOf, hk]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  have := k.isLt
  by_cases h7 : k.val = 7
  · simp only [h7, ↓reduceIte]
    refine pro_next hpc hK pro_site pro_site hJ ?_
    simp only [Site.pro, h7]
    exact pro_tma 8 (by omega) (by omega)
  · simp only [h7, ↓reduceIte]
    refine pro_next hpc hK pro_site pro_site hJ ?_
    simp only [Site.pro, fin_succ k h7]
    exact pro_tma (1 + k.val) (by omega) (by omega)

theorem next_qArrive : StepRef P L g .qArrive := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  have hk : e.kind = .arrive (smLoc L g (qTmaW L) 0) 65536 1 true .cta := hev
  have hK : kindOf e = some (.arrive (objs L g).qTma) := by simp [kindOf, hk, qTma_eq]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  exact pro_next hpc hK pro_site pro_site hJ pro_arrive

theorem next_qWait : StepRef P L g .qWait := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  obtain ⟨ok, hk⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  rw [← qTma_eq] at hk
  exact pro_poll hpc hk pro_site pro_site hJ hn pro_acqQ

theorem next_qFence : StepRef P L g .qFence := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  have hk : e.kind = .tc .fenceAfter := hev
  have hK : kindOf e = none := by simp [kindOf, hk]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  exact pro_next hpc hK pro_site pro_site hJ (pro_none 11 (.inl rfl))

theorem next_qCopy (k : Fin 16) : StepRef P L g (.qCopy k) := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  obtain ⟨s, hk, -⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  have hK : kindOf e = some .cp := by simp [kindOf, hk]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  have := k.isLt
  by_cases h15 : k.val = 15
  · simp only [h15, ↓reduceIte]
    refine pro_next hpc hK pro_site pro_site hJ ?_
    simp only [Site.pro, h15]
    exact pro_cp 27 (by omega) (by omega)
  · simp only [h15, ↓reduceIte]
    refine pro_next hpc hK pro_site pro_site hJ ?_
    simp only [Site.pro, fin_succ k h15]
    exact pro_cp (12 + k.val) (by omega) (by omega)

theorem next_qCopyCommit : StepRef P L g .qCopyCommit := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  obtain ⟨s, hk, hm, -⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  have hK : kindOf e = some (.commit (objs L g).qUt) := by simp [kindOf, hk, hm, qUt_eq]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  exact pro_next hpc hK pro_site pro_site hJ pro_commit

theorem next_qCopyWait : StepRef P L g .qCopyWait := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  obtain ⟨ok, hk⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  rw [← qUt_eq] at hk
  exact pro_poll hpc hk pro_site pro_site hJ hn pro_acqU

/-- **The loop's entry**: block `0` with its words, or the barrier for a total below 64. -/
theorem next_qCopyFence : StepRef P L g .qCopyFence := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  have hk : e.kind = .tc .fenceAfter := hev
  have hK : kindOf e = none := by simp [kindOf, hk]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  have hB := pro_bump (B := cntAt (objs L g) 31 0 0 false) hpc hK pro_site hJ
    (pro_none 30 (.inr rfl))
  unfold loopEntry
  split_ifs with h
  · unfold RefCore
    simp only [rounds, h, ↓reduceIte]
    exact hB
  · have h' : scmpi .lt .s (r27 l0 l1) 64 = false := by simpa using h
    obtain ⟨h1, h2, hneg⟩ := rounds_pos h'
    have h0 : (i32 0).toNat = 0 := by decide
    refine (core_loop rfl).2 ⟨⟨h', h1, h2, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [h0]; omega
    · simp only [h0]; decide
    · simp only [h0]; decide
    · simp only [h0]; decide
    · simpa only [h0, Nat.add_zero] using hneg
    · rw [h0]; exact hB

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- The loop words of a loop state. -/
theorem loopOk_of {s : Site} {l0 l1 neg cnt pha par : BitVec 64} {n : Cnt → Nat}
    (hs : s.inLoop = true) (hJ : RefCore L g ⟨s, l0, l1, neg, cnt, pha, par⟩ n) :
    LoopOk ⟨s, l0, l1, neg, cnt, pha, par⟩ :=
  ((core_loop hs).1 hJ).1

/-- A step inside a block that changes only the site. -/
theorem loop_site {d : D} {s : Site} {n : Cnt → Nat} {e : Event} {X : Option Cnt}
    (hpc : inRole e = true) (hk : kindOf e = X) (hd : d.site.inLoop = true)
    (hs : s.inLoop = true) (hJ : RefCore L g d n)
    (hc : ∀ c, plus (cntAt (objs L g) 31 d.cnt.toNat d.site.idx false) X c =
      cntAt (objs L g) 31 d.cnt.toNat s.idx false c) :
    RefCore L g { d with site := s } (V5.SiteMachine.bump cls n e) :=
  loop_next (d' := { d with site := s }) hpc hk hd hs id rfl hJ hc

theorem next_kvWait : StepRef P L g .kvWait := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  obtain ⟨-, -, -, -, -, hpha, -, -⟩ := loopOk_of rfl hJ
  obtain ⟨ok, hk⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  simp only at hpha
  rw [hpha, ← ready_eq] at hk
  exact loop_poll hpc hk rfl rfl hJ hn (loop_acqR _)

theorem next_soWait : StepRef P L g .soWait := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  obtain ⟨-, -, -, -, -, hpha, -, -⟩ := loopOk_of rfl hJ
  obtain ⟨ok, hk⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  simp only at hpha
  rw [hpha, ← so_eq] at hk
  exact loop_poll hpc hk rfl rfl hJ hn (loop_acqS _)

theorem next_kvFence : StepRef P L g .kvFence := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  have hk : e.kind = .tc .fenceAfter := hev
  have hK : kindOf e = none := by simp [kindOf, hk]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  exact loop_site hpc hK rfl rfl hJ (loop_none _ 1 (.inl rfl))

theorem next_soFence : StepRef P L g .soFence := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  have hk : e.kind = .tc .fenceAfter := hev
  have hK : kindOf e = none := by simp [kindOf, hk]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  exact loop_site hpc hK rfl rfl hJ (loop_none _ 20 (.inr rfl))

theorem next_qk (k : Fin 16) : StepRef P L g (.qk k) := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  obtain ⟨s, hk, -⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  have hK : kindOf e = some .mma := by simp [kindOf, hk]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  have := k.isLt
  by_cases h15 : k.val = 15
  · simp only [h15, ↓reduceIte]
    refine loop_site hpc hK rfl rfl hJ ?_
    rw [show (Site.qk k).idx = 17 by simp only [Site.idx]; omega]
    exact loop_mma1 _ 17 (by omega) (by omega)
  · simp only [h15, ↓reduceIte]
    refine loop_site hpc hK rfl rfl hJ ?_
    rw [show (Site.qk k).idx = 2 + k.val from rfl,
      show (Site.qk (k + 1)).idx = 2 + k.val + 1 by simp only [Site.idx, fin_succ k h15]; omega]
    exact loop_mma1 _ (2 + k.val) (by omega) (by omega)

theorem next_pv (k : Fin 8) : StepRef P L g (.pv k) := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  obtain ⟨s, hk, -⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  have hK : kindOf e = some .mma := by simp [kindOf, hk]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  have := k.isLt
  by_cases h7 : k.val = 7
  · simp only [h7, ↓reduceIte]
    refine loop_site hpc hK rfl rfl hJ ?_
    rw [show (Site.pv k).idx = 28 by simp only [Site.idx]; omega]
    exact loop_mma2 _ 28 (by omega) (by omega)
  · simp only [h7, ↓reduceIte]
    refine loop_site hpc hK rfl rfl hJ ?_
    rw [show (Site.pv k).idx = 21 + k.val from rfl,
      show (Site.pv (k + 1)).idx = 21 + k.val + 1 by simp only [Site.idx, fin_succ k h7]; omega]
    exact loop_mma2 _ (21 + k.val) (by omega) (by omega)

theorem next_qkCommit : StepRef P L g .qkCommit := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  obtain ⟨-, -, -, -, -, hpha, -, -⟩ := loopOk_of rfl hJ
  obtain ⟨s, hk, hm, -⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  simp only at hpha
  rw [hpha, ← qk_eq] at hm
  have hK : kindOf e = some (.commit ((objs L g).qk (cnt.toNat % 2))) := by
    simp [kindOf, hk, hm]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  exact loop_site hpc hK rfl rfl hJ (loop_commitK _)

/-- **The block's end**: block `r + 1` with its words, or the CTA barrier after the last block. -/
theorem next_pvCommit : StepRef P L g .pvCommit := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  obtain ⟨hlt, h1R, hR, hr, hcnt, hpha, hpar, hneg⟩ := loopOk_of rfl hJ
  simp only at hlt h1R hR hr hcnt hpha hpar hneg
  obtain ⟨s, hk, hm, -⟩ | ⟨f, hf⟩ := hev
  swap; exact absurd hf (hu f)
  have hm' := hm
  rw [hpha, ← sv_eq] at hm'
  have hK : kindOf e = some (.commit ((objs L g).sv (cnt.toNat % 2))) := by
    simp [kindOf, hk, hm']
  obtain ⟨-, hB⟩ := loop_bump (B := cntAt (objs L g) 31 (cnt.toNat + 1) 0 false) hpc hK rfl hJ
    (loop_end _)
  simp only [succ, Option.some.injEq] at hn
  subst hn
  generalize cnt.toNat = r at hlt hr hcnt hpha hpar hneg hB
  subst hcnt hpha hpar hneg
  obtain ⟨e1, e2, e3, e4, e5⟩ := end_words hr hR
  unfold loopEnd parNext
  rw [e4] at e5
  simp only [e1, e2, e3, e4, e5]
  split_ifs with hc
  · have hr1 : r + 1 < rounds l0 l1 := by simp at hc; omega
    have hw : (W (r + 1)).toNat = r + 1 := toNat_W (by omega)
    refine (core_loop rfl).2 ⟨⟨hlt, h1R, hR, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [hw]
    · exact hr1
    · exact hB
  · have hr1 : r + 1 = rounds l0 l1 := by simp at hc; omega
    unfold RefCore
    rw [← hr1]
    exact hB

theorem next_outBar : StepRef P L g .outBar := by
  intro l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn
  have hk : e.kind = .bar 12 none .sync := hev
  have hK : kindOf e = some (.bar 12) := by simp [kindOf, hk]
  have hJ' : ∀ c, c ≠ .ub → n c = cntAt (objs L g) 31 (rounds l0 l1) 0 false c := hJ
  simp only [succ, Option.some.injEq] at hn
  subst hn
  unfold RefCore
  exact .inr (core_bump hpc hJ' fun c _ => hK ▸ bar_step c)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- **`RefCore` is kept by every step** on an event of the state's kind that is not undefined
behaviour. -/
theorem core_step {d d' : D} {n : Cnt → Nat} {e : Event} (hpc : inRole e = true)
    (hu : ∀ f, e.kind ≠ .ub f) (hJ : RefCore L g d n) (hev : EvK L g d e)
    (hn : succ P L g d e = some (some d')) : RefCore L g d' (V5.SiteMachine.bump cls n e) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  have h : StepRef P L g s := by
    cases s with
    | elect => exact next_elect
    | loadTopk => exact next_loadTopk
    | loadExtra => exact next_loadExtra
    | qLoad k => exact next_qLoad k
    | qArrive => exact next_qArrive
    | qWait => exact next_qWait
    | qFence => exact next_qFence
    | qCopy k => exact next_qCopy k
    | qCopyCommit => exact next_qCopyCommit
    | qCopyWait => exact next_qCopyWait
    | qCopyFence => exact next_qCopyFence
    | kvWait => exact next_kvWait
    | kvFence => exact next_kvFence
    | qk k => exact next_qk k
    | qkCommit => exact next_qkCommit
    | soWait => exact next_soWait
    | soFence => exact next_soFence
    | pv k => exact next_pv k
    | pvCommit => exact next_pvCommit
    | outBar => exact next_outBar
    | trap | exit | leave _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hn; simp [succ] at hn
  exact h l0 l1 neg cnt pha par n e d' hpc hu hJ hev hn

/-- **The reference invariant is kept by every step** the machine follows. -/
theorem ref_step {d d' : D} {n : Cnt → Nat} {e : Event} (hJ : Ref L g d n) (hev : Ev L g d e)
    (hn : succ P L g d e = some (some d')) : Ref L g d' (V5.SiteMachine.bump cls n e) := by
  intro h0
  have hpc := inRole_of_next hev.1 hn
  have hn0 : n .ub = 0 := by
    simp only [V5.SiteMachine.bump] at h0
    omega
  by_cases hu : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hu
    simp [V5.SiteMachine.bump, cls, hpc, kindOf, hf] at h0
  · exact core_step hpc (fun f h => hu ⟨f, h⟩) (hJ hn0) hev.2 hn

/-- The sites that `SiteOk` asks nothing of. -/
@[expose]
def Site.plain : Site → Bool
  | .loadTopk | .loadExtra | .leave _ => false
  | _ => true

theorem siteOk_plain {d : D} (h : d.site.plain = true) : SiteOk P L g d := by
  refine ⟨fun hs => ?_, fun hs => ?_, fun s hs => ?_⟩ <;> rw [hs] at h <;> cases h

/-- The election's successors. -/
theorem siteOk_elect {l0 l1 neg cnt pha par : BitVec 64} {d' : D} {e : Event}
    (hn : succ P L g ⟨.elect, l0, l1, neg, cnt, pha, par⟩ e = some (some d')) :
    SiteOk P L g d' := by
  simp only [succ] at hn
  split at hn
  · simp only [Option.some.injEq] at hn
    subst hn
    split_ifs
    · simp only [leadNext, afterTopk, lensD]
      split_ifs with h1 h2 h3 h4
      · exact siteOk_plain rfl
      · exact siteOk_plain rfl
      · exact siteOk_plain rfl
      · exact ⟨nofun, fun _ => Bool.eq_false_iff.mpr h3, nofun⟩
      · exact ⟨fun _ => Bool.eq_false_iff.mpr h2, nofun, nofun⟩
    · exact ⟨nofun, nofun, fun s h => by cases h; rfl⟩
  · cases hn

/-- The length loads' successors. -/
theorem siteOk_nc {s : Site} (hs : s = .loadTopk ∨ s = .loadExtra)
    {l0 l1 neg cnt pha par : BitVec 64} {d' : D} {e : Event}
    (hn : succ P L g ⟨s, l0, l1, neg, cnt, pha, par⟩ e = some (some d')) : SiteOk P L g d' := by
  rcases hs with rfl | rfl <;> simp only [succ] at hn <;> obtain ⟨x, rfl⟩ := ncWord_some hn
  · simp only [afterTopk, lensD]
    split_ifs with h1 h2
    · exact siteOk_plain rfl
    · exact siteOk_plain rfl
    · exact ⟨nofun, fun _ => Bool.eq_false_iff.mpr h1, nofun⟩
  · simp only [lensD]
    split_ifs <;> exact siteOk_plain rfl

/-- A poll's successor is its site or the poll. -/
theorem plain_poll {d d' : D} {e : Event} {s : Site} (hd : d.site.plain = true)
    (hs : s.plain = true) (hn : poll d e s = some (some d')) : d'.site.plain = true := by
  unfold poll at hn
  split at hn
  · simp only [Option.some.injEq] at hn
    subst hn
    split_ifs
    · exact hs
    · exact hd
  · cases hn

/-- The other sites' successors. -/
theorem siteOk_rest {s : Site} (hs : s.plain = true) (he : s ≠ .elect)
    {l0 l1 neg cnt pha par : BitVec 64} {d' : D} {e : Event}
    (hn : succ P L g ⟨s, l0, l1, neg, cnt, pha, par⟩ e = some (some d')) : SiteOk P L g d' := by
  refine siteOk_plain ?_
  cases s with
  | elect => exact absurd rfl he
  | loadTopk | loadExtra | leave _ => cases hs
  | trap | exit => simp [succ] at hn
  | qWait | qCopyWait | kvWait | soWait => exact plain_poll rfl rfl hn
  | qCopyFence =>
    simp only [succ, Option.some.injEq] at hn
    subst hn
    unfold loopEntry
    split_ifs <;> rfl
  | pvCommit =>
    simp only [succ, Option.some.injEq] at hn
    subst hn
    unfold loopEnd
    split_ifs <;> rfl
  | _ =>
    simp only [succ, Option.some.injEq] at hn
    subst hn
    first | rfl | (split_ifs <;> rfl)

/-- **Every state the machine reaches by a step has `SiteOk`.** -/
theorem siteOk_next {d d' : D} {e : Event} (hn : succ P L g d e = some (some d')) :
    SiteOk P L g d' := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases s with
  | elect => exact siteOk_elect hn
  | loadTopk => exact siteOk_nc (.inl rfl) hn
  | loadExtra => exact siteOk_nc (.inr rfl) hn
  | leave _ => simp [succ] at hn
  | _ => refine siteOk_rest ?_ ?_ hn <;> first | rfl | simp

/-- The first state has `SiteOk`. -/
theorem siteOk_init : SiteOk P L g init := ⟨nofun, nofun, fun _ h => by cases h⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's local time

The role's states in the order of its events (`place`): the prologue's sites in program order
(`Site.ord`, the two length loads and the trap apart), then block `r`'s sites at
`mmaBlk0 + stride * r + off` (`Site.off`: the block's events before the site up to the commit to
`qk_done`, then the wait on `so_ready` at the pad `mmaSo` and its successors; `Lib/Slots.lean`),
the CTA barrier at `endSlot` (glued) and the exit after it. Every step the
machine follows either stays (a failed poll) or moves to a later place (`place_next`), and under
the loop words every place is at most `top` (`place_le`). The glued table (`Common/Time.lean`)
places it after warpgroup 1's head; the termination measure is the place capped at `top`
(`Mma/Measure.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- The prologue's order (a loop site at its block place). -/
@[expose]
def Site.ord : Site → Nat
  | .elect => 0
  | .loadTopk | .leave _ => 1
  | .loadExtra => 2
  | .trap => 3
  | .qLoad k => 4 + k.val
  | .qArrive => 12
  | .qWait => 13
  | .qFence => 14
  | .qCopy k => 15 + k.val
  | .qCopyCommit => 31
  | .qCopyWait => 32
  | .qCopyFence => 33
  | s => 34 + s.idx

/-- A loop site's place in its block: its events before it up to the commit to `qk_done`, the
wait on `so_ready` and its successors from the pad `mmaSo` on. -/
@[expose]
def Site.off : Site → Nat
  | .soWait => mmaSo
  | .soFence => mmaSo + 1
  | .pv k => mmaSo + 2 + k.val
  | .pvCommit => mmaPvc
  | s => s.idx

/-- The local place of the CTA barrier: glued `endSlot`. -/
@[expose]
def endPlace : Nat := endSlot - mmaOrg

/-- **The place of a state** in the role's order. -/
@[expose]
def place (d : D) : Nat :=
  match d.site with
  | .outBar => endPlace
  | .exit => endPlace + 1
  | s => if s.inLoop then mmaBlk0 + stride * d.cnt.toNat + s.off else s.ord

/-- The largest place: the exit. -/
@[expose]
def top : Nat := endPlace + 1

/-- **The local time of a state**: its place. -/
@[expose]
def time (d : D) : Nat := place d

theorem idx_le (s : Site) : s.idx ≤ 29 := by
  cases s <;> simp only [Site.idx] <;> omega

theorem off_le (s : Site) : s.off ≤ mmaPvc := by
  cases s <;> simp only [Site.off, Site.idx, mmaSo, mmaPvc] <;> (try have := ‹Fin _›.isLt) <;> omega

/-- **Every place is at most `top`** at a state with the reference invariant. -/
theorem place_le {d : D} {n : Cnt → Nat} (hJ : RefCore L g d n) :
    place d ≤ top := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  have hi := off_le s
  have hi' := idx_le s
  unfold place top
  split
  · omega
  · omega
  · split_ifs with h
    · obtain ⟨⟨-, -, hR', hr, -⟩, -⟩ := (core_loop h).1 hJ
      simp only at hR' hr ⊢
      simp only [endPlace, endSlot, mmaOrg, mmaBlk0, loopBase, mmaOff, stride, blockCap,
        mmaPvc] at hi ⊢
      omega
    · cases s <;> simp only [Site.ord, endPlace, endSlot, mmaOrg, loopBase, stride, blockCap] <;>
        omega

/-- The place of a prologue state, and of a loop state. -/
theorem place_pro {d : D} (h : ProSite d.site) : place d = d.site.ord := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold place
  split
  · contradiction
  · contradiction
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]

theorem place_loop {d : D} (h : d.site.inLoop = true) :
    place d = mmaBlk0 + stride * d.cnt.toNat + d.site.off := by
  unfold place
  split
  · rename_i hs; rw [hs] at h; cases h
  · rename_i hs; rw [hs] at h; cases h
  · simp only [h, ↓reduceIte]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's sites by their event's kind

A tensor copy is fired at a Q load, on `bar_q_tma` (`ev_tensor`); an arrival at the arrival on
`bar_q_tma` (`ev_arrive`); a commit at one of the three commit sites, on its object
(`ev_commit`); a poll at one of the four wait sites, on its object (`ev_wait`). With the
reference invariant at a prologue site, the counts are those of its place (`pro_cnt`). For the
role's trace-level counts (`Mma/Export/Count.lean`, `Mma/Export/Time.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

noncomputable section

variable {L : Launch} {g : Nat} {d : D} {pc : Nat}

theorem ev_tensor (hl : ∀ s, d.site ≠ .leave s) {a : Nat} {s : TensorCopy.Spec}
    (hev : Ev L g d ⟨pc, .tensorIssue a s⟩) :
    ∃ i, d.site = .qLoad i ∧ s.mbar = smLoc L g (qTmaW L) 0 := by
  obtain ⟨-, hk⟩ := hev
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [EvK, PollEv, CommitEv, MmaEv] at hk
  case qLoad i => exact ⟨i, rfl, hk.1⟩
  case leave i => exact absurd rfl (hl i)

theorem ev_arrive (hl : ∀ s, d.site ≠ .leave s) {l : Loc} {tx c : Nat} {r : Bool}
    {sc : MbarScope} (hev : Ev L g d ⟨pc, .arrive l tx c r sc⟩) :
    d.site = .qArrive ∧ l = smLoc L g (qTmaW L) 0 := by
  obtain ⟨-, hk⟩ := hev
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [EvK, PollEv, CommitEv, MmaEv] at hk
  case qArrive => exact ⟨rfl, hk.1⟩
  case leave i => exact absurd rfl (hl i)

theorem ev_commit (hl : ∀ s, d.site ≠ .leave s) {s : TcCommit.Spec}
    (hev : Ev L g d ⟨pc, .tc (.commit s)⟩) :
    (d.site = .qCopyCommit ∧ s.mbar = smLoc L g (qUtccpW L) 0) ∨
      (d.site = .qkCommit ∧ s.mbar = smLoc L g (qkW L d.pha) 0) ∨
      (d.site = .pvCommit ∧ s.mbar = smLoc L g (svW L d.pha) 0) := by
  obtain ⟨-, hk⟩ := hev
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [EvK, PollEv, CommitEv, MmaEv] at hk
  case qCopyCommit => exact .inl ⟨rfl, hk.1⟩
  case qkCommit => exact .inr (.inl ⟨rfl, hk.1⟩)
  case pvCommit => exact .inr (.inr ⟨rfl, hk.1⟩)
  case leave i => exact absurd rfl (hl i)

theorem ev_wait (hl : ∀ s, d.site ≠ .leave s) {l : Loc} {q : Nat} {ok a : Bool}
    {sc : MbarScope} (hev : Ev L g d ⟨pc, .wait l q ok a sc⟩) :
    (d.site = .qWait ∧ l = smLoc L g (qTmaW L) 0) ∨
      (d.site = .qCopyWait ∧ l = smLoc L g (qUtccpW L) 0) ∨
      (d.site = .kvWait ∧ l = smLoc L g (readyW L d.pha) 0) ∨
      (d.site = .soWait ∧ l = smLoc L g (soW L d.pha) 0) := by
  obtain ⟨-, hk⟩ := hev
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [EvK, PollEv, CommitEv, MmaEv] at hk
  case qWait => exact .inl ⟨rfl, hk.1⟩
  case qCopyWait => exact .inr (.inl ⟨rfl, hk.1⟩)
  case kvWait => exact .inr (.inr (.inl ⟨rfl, hk.1⟩))
  case soWait => exact .inr (.inr (.inr ⟨rfl, hk.1⟩))
  case leave i => exact absurd rfl (hl i)

/-- **The counts at a prologue site** are those of its place. -/
theorem pro_cnt {n : Cnt → Nat} (hc : RefCore L g d n) (hs : ProSite d.site) {c : Cnt}
    (hu : c ≠ .ub) : n c = cntAt (objs L g) d.site.pro 0 0 false c :=
  (core_pro hs).mp hc c hu

/-- **From the arrival on `bar_q_tma` on, the eight Q loads are made.** -/
theorem tma_eight {n : Cnt → Nat} (hc : RefCore L g d n) (hl : ∀ s, d.site ≠ .leave s)
    (hpc : 1929 ≤ d.site.pc) (hx : d.site.pc < 3611) : n .tma = 8 := by
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  unfold RefCore at hc
  cases site <;> simp only [Site.pc] at hpc hx <;> simp only [Site.inLoop, Bool.false_eq_true,
    ↓reduceIte] at hc
  case leave i => exact absurd rfl (hl i)
  all_goals first
    | omega
    | (rw [hc.2 .tma (by simp)]; simp [cntAt, proCnt, loopCnt])
    | (rw [hc .tma (by simp)]; simp [cntAt, proCnt, loopCnt, Site.pro]; done)
    | (rw [hc .tma (by simp)]; simp [cntAt, proCnt, loopCnt, Site.pro]; omega)

/-- **The exit's counts**: before the length loads, or after the CTA barrier. -/
theorem exit_cnt {n : Cnt → Nat} (hc : RefCore L g d n) (hs : d.site = .exit) :
    (∀ c, c ≠ .ub → n c = cntAt (objs L g) 1 0 0 false c) ∨
      ∀ c, c ≠ .ub → n c = cntAt (objs L g) 31 (rounds d.l0 d.l1) 0 true c := by
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  simp only at hs
  subst hs
  exact hc

/-- **Before the commit to `bar_q_utccp`**, after a Q load, the place is at most the commit's. -/
theorem place_pre_commit {n : Cnt → Nat} (hc : RefCore L g d n) (hl : ∀ s, d.site ≠ .leave s)
    (h8 : 1 ≤ n .tma) (h0 : n (.commit (objs L g).qUt) = 0) : place d ≤ 31 := by
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  unfold RefCore at hc
  cases site <;> simp only [Site.inLoop, Bool.false_eq_true, ↓reduceIte] at hc
  case leave i => exact absurd rfl (hl i)
  case exit =>
    rcases hc with hc | hc
    · rw [hc .tma (by simp)] at h8; simp [cntAt, proCnt, loopCnt] at h8
    · rw [hc _ (by simp)] at h0; simp [cntAt, proCnt, loopCnt] at h0
  all_goals first
    | (rw [hc.2 _ (by simp)] at h0; simp [cntAt, proCnt, loopCnt, Site.idx] at h0)
    | (rw [hc _ (by simp)] at h0; simp [cntAt, proCnt, loopCnt, Site.pro] at h0; done)
    | (simp [place, Site.ord, Site.inLoop]; done)
    | (rename_i k; have := k.isLt; simp [place, Site.ord, Site.inLoop]; omega)

/-- Place 31 is the commit to `bar_q_utccp`. -/
theorem place_31 (h : place d = 31) : d.site = .qCopyCommit := by
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [place, Site.ord, Site.inLoop, Site.off, endPlace, endSlot, mmaBlk0, loopBase,
    mmaOff, mmaOrg, stride, blockCap] at h ⊢ <;> omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The two length loads read the row's lengths

-- domain: consistent

At a length load whose pointer is set (`SiteOk`), the event the state fires is the `.nc` read of
the row's four bytes (`read_topk`, `read_extra`); in a consistent execution the read returns the
row's length word (`ncReadOnly`, `Lib/LaunchReads.lean`), so the machine continues with that
word (`next_topk`, `next_extra`): it never stops at a length load. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A set length pointer is the parameter's pointer. -/
theorem ptr_of_ne {b : Option Nat} (h : eqz64 (pw8 (b.getD 0)) = false) : ∃ x, b = some x := by
  cases b with
  | none => exact absurd h (by decide)
  | some x => exact ⟨x, rfl⟩

/-- The row's address word of a length array at `x`. -/
theorem row_word (hp : Pre P L m) {x : Nat} (hx : x + 4 * P.b ≤ 2 ^ 64) :
    add64 (pw8 x) (mulWide .u (r2W L g) 4) = W (x + 4 * ctaidY L g) := by
  have hr := (ctaid_lt hp g).2
  have hb := hp.bLt
  rw [show pw8 x = W x from pw8_eq x (by omega)]
  exact lenAddr_eq (by omega) (by omega)

/-- The read of a length load at register `base` holding the row's address in the array at `x`. -/
theorem read_at {t : TState} {e : Event} {o : Option TState} {pc base dst x row : Nat}
    (hpc : t.pc = pc) (hs : t.sub = 0) (hreg : t.regs base = some (V5.Core.b64 (x + 4 * row)))
    (hx : x + 4 * row < 2 ^ 64) (hal : x % 4 = 0) (hnc : ncLoads.contains pc = true)
    (hf : Fires pc (loadTmpl Assumptions.all L g t .global true 32 [dst] base 0) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * row) bs := by
  have hA : Assumptions.all.any (·.ncLoads t.pc) = true := by
    have hm : pc ∈ ncLoads := by simpa using hnc
    rw [hpc]
    simp [Assumptions.all, Assumptions.ncReadOnly, Assumption.ncReadOnly, hm]
  rw [V5.Core.loadTmpl_global_nc hs hreg hx (by decide) (by omega) hA] at hf
  obtain ⟨bs, -, rfl, -⟩ := hf
  exact ⟨bs, rfl, hnc⟩

/-- **The top-k length load reads the row's word.** -/
theorem read_topk (hp : Pre P L m) {x : Nat} (hx : P.topkLenBase = some x)
    {l0 l1 neg cnt pha par : BitVec 64} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : (sites P L g).AtD ⟨.loadTopk, l0, l1, neg, cnt, pha, par⟩ t)
    (hc : kernel.code[(sites P L g).pc ⟨.loadTopk, l0, l1, neg, cnt, pha, par⟩]? = some ins)
    (hf : Fires ((sites P L g).pc ⟨.loadTopk, l0, l1, neg, cnt, pha, par⟩)
      (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * ctaidY L g) bs := by
  obtain ⟨hpc, hs, -, -, hF⟩ := hat
  obtain ⟨-, hal, hrange⟩ := hp.topkLenAddressable x hx
  have hr := (ctaid_lt hp g).2
  have hreg := holds_mem hF (mem_factsFrom
    (show 3054 ∈ Regs.liveBefore 1876 by decide))
  simp only [valueOf, values, valuesLens, List.lookup, hx, Option.getD_some] at hreg
  rw [row_word hp hrange] at hreg
  obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_load_15)
  exact read_at hpc hs hreg (by omega) hal (by show ncLoads.contains 1876 = true; decide) hf

/-- **The extra length load reads the row's word.** -/
theorem read_extra (hp : Pre P L m) {x : Nat} (hx : P.extraTopkLenBase = some x)
    {l0 l1 neg cnt pha par : BitVec 64} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : (sites P L g).AtD ⟨.loadExtra, l0, l1, neg, cnt, pha, par⟩ t)
    (hc : kernel.code[(sites P L g).pc ⟨.loadExtra, l0, l1, neg, cnt, pha, par⟩]? = some ins)
    (hf : Fires ((sites P L g).pc ⟨.loadExtra, l0, l1, neg, cnt, pha, par⟩)
      (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * ctaidY L g) bs := by
  obtain ⟨hpc, hs, -, -, hF⟩ := hat
  obtain ⟨-, hal, hrange⟩ := hp.extraTopkLenAddressable x hx
  have hr := (ctaid_lt hp g).2
  have hreg := holds_mem hF (mem_factsFrom
    (show 3056 ∈ Regs.liveBefore 1886 by decide))
  simp only [valueOf, values, valuesLens, List.lookup, hx, Option.getD_some] at hreg
  rw [row_word hp hrange] at hreg
  obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_load_16)
  exact read_at hpc hs hreg (by omega) hal (by show ncLoads.contains 1886 = true; decide) hf

/-- A length load's word continues the machine. -/
theorem ncWord_word {e : Event} {f : BitVec 64 → D} {a : Acc} {bs : List (Option Byte)} {n : Nat}
    (hk : e.kind = .nc a bs) (hr : rebuild 3 bs = .ok (b32 n)) :
    ncWord e f = some (some (f (W n))) := by
  simp [ncWord, hk, hr, b32, W]

section
variable {X : Execution} {i : EvId} {l0 l1 neg cnt pha par : BitVec 64} {t : TState} {ins : Instr}
  {e : Event} {o : Option TState}
  (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hget : X.get i = some e)
include hp hX hget

/-- **The top-k length load continues with the row's length.** -/
theorem next_topk (hok : SiteOk P L g ⟨.loadTopk, l0, l1, neg, cnt, pha, par⟩)
    (hat : (sites P L g).AtD ⟨.loadTopk, l0, l1, neg, cnt, pha, par⟩ t)
    (hc : kernel.code[(sites P L g).pc ⟨.loadTopk, l0, l1, neg, cnt, pha, par⟩]? = some ins)
    (hf : Fires ((sites P L g).pc ⟨.loadTopk, l0, l1, neg, cnt, pha, par⟩)
      (eventTmpl Assumptions.all L g t ins.op) e o) :
    succ P L g ⟨.loadTopk, l0, l1, neg, cnt, pha, par⟩ e =
      some (some (afterTopk P ⟨.loadTopk, l0, l1, neg, cnt, pha, par⟩
        (W (P.topkLen (ctaidY L g))))) := by
  obtain ⟨h1, -, -⟩ := hok
  obtain ⟨x, hx⟩ := ptr_of_ne (h1 rfl)
  obtain ⟨bs, hk, hpc⟩ := read_topk hp hx hat hc hf
  exact ncWord_word hk (rebuild_topk hp hX (ctaid_lt hp g).2 hx hget ⟨hk, hpc⟩)

/-- **The extra length load continues with the row's length.** -/
theorem next_extra (hok : SiteOk P L g ⟨.loadExtra, l0, l1, neg, cnt, pha, par⟩)
    (hat : (sites P L g).AtD ⟨.loadExtra, l0, l1, neg, cnt, pha, par⟩ t)
    (hc : kernel.code[(sites P L g).pc ⟨.loadExtra, l0, l1, neg, cnt, pha, par⟩]? = some ins)
    (hf : Fires ((sites P L g).pc ⟨.loadExtra, l0, l1, neg, cnt, pha, par⟩)
      (eventTmpl Assumptions.all L g t ins.op) e o) :
    succ P L g ⟨.loadExtra, l0, l1, neg, cnt, pha, par⟩ e =
      some (some (lensD ⟨.loadExtra, l0, l1, neg, cnt, pha, par⟩ l0
        (W (P.extraTopkLen (ctaidY L g))))) := by
  obtain ⟨-, h2, -⟩ := hok
  obtain ⟨x, hx⟩ := ptr_of_ne (h2 rfl)
  obtain ⟨bs, hk, hpc⟩ := read_extra hp hx hat hc hf
  exact ncWord_word hk (rebuild_extra hp hX (ctaid_lt hp g).2 hx hget ⟨hk, hpc⟩)

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's events by pc class

An event of a state of the role (no hand-back, no undefined behaviour, at a pc of the role's code)
before undefined behaviour is a poll at one of the four wait sites, on its named object
(`Objs.lean`): `bar_q_tma` and `bar_q_utccp` with parity 0 at pcs 1931 and 1983, the block's stage
of `dequantReady` and `soReady` at pcs 2012 and 2107; or neither a poll nor an exit (`ev_class`).
The code at a wait site is an acquiring poll (`wait_op`). -/

/-! # The MMA warp's polls by state

A state's event (but a hand-back's) is a poll only at the four wait sites (`evK_wait_site`),
and two polls of one state name the same object with the same parity (`evK_wait_det`): the
progress row of the role (`Common/Export.lean`) reads the blocker of a waiting lane from its next
event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

noncomputable section

variable {L : Launch} {g : Nat}

/-- **A poll is fired only at a wait site.** -/
theorem evK_wait_site {d : D} {e : Event} {l : Loc} {q : Nat} {ok a : Bool} {sc : MbarScope}
    (hl : ∀ s, d.site ≠ .leave s) (h : EvK L g d e) (hk : e.kind = .wait l q ok a sc) :
    d.site = .qWait ∨ d.site = .qCopyWait ∨ d.site = .kvWait ∨ d.site = .soWait := by
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  cases site <;> simp [EvK, PollEv, CommitEv, MmaEv] at h hl ⊢

/-- **Two polls of one state name one object with one parity.** -/
theorem evK_wait_det {d : D} {e e' : Event} {l l' : Loc} {q q' : Nat} {ok ok' a a' : Bool}
    {sc sc' : MbarScope} (hl : ∀ s, d.site ≠ .leave s) (h : EvK L g d e) (h' : EvK L g d e')
    (hk : e.kind = .wait l q ok a sc) (hk' : e'.kind = .wait l' q' ok' a' sc') :
    l' = l ∧ q' = q := by
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨pc, kd⟩ := e
  obtain ⟨pc', kd'⟩ := e'
  simp only at hk hk'
  subst hk hk'
  cases site <;> simp [EvK, PollEv, CommitEv, MmaEv] at h h' hl ⊢ <;>
    exact ⟨h'.1.trans h.1.symm, h'.2.1.trans h.2.1.symm⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {e : Event}

/-- The stage of a block. -/
@[expose]
def stage (r : Nat) : Fin 2 := ⟨r % 2, Nat.mod_lt _ (by decide)⟩

/-- The pc classes of the role's events. -/
@[expose]
def PcClass (L : Launch) (g : Nat) (e : Event) : Prop :=
  (e.pc = 1931 ∧ ∃ ok, e.kind = .wait (MbarRow.loc L g .qTma) 0 ok true .cta) ∨
    (e.pc = 1983 ∧ ∃ ok, e.kind = .wait (MbarRow.loc L g .qUtccp) 0 ok true .cta) ∨
    (e.pc = 2012 ∧ ∃ b q ok,
      e.kind = .wait (MbarRow.loc L g (.dequantReady b)) q ok true .cta) ∨
    (e.pc = 2107 ∧ ∃ b q ok, e.kind = .wait (MbarRow.loc L g (.soReady b)) q ok true .cta) ∨
    ((∀ l q ok a sc, e.kind ≠ .wait l q ok a sc) ∧ e.kind ≠ .exit)

/-- An event that neither polls nor exits is in the last class. -/
theorem pcClass_other {pc : Nat} {kd k' : Kind} (h : kd = k')
    (h1 : ∀ l q ok a sc, k' ≠ .wait l q ok a sc := by simp) (h2 : k' ≠ .exit := by simp) :
    PcClass L g ⟨pc, kd⟩ :=
  .inr (.inr (.inr (.inr ⟨h ▸ h1, h ▸ h2⟩)))

/-- **The event of an MMA state by its pc class.** -/
theorem ev_class (hp : Pre P L m) {d : D} {n : Cnt → Nat} (hR : Ref L g d n) (hu : n .ub = 0)
    (hl : ∀ s, d.site ≠ .leave s) (hev : Ev L g d e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc0 : e.pc ≤ 2160) : PcClass L g e := by
  obtain ⟨hpc, hk⟩ := hev
  have hc := hR hu
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk hub ⊢
  unfold PcClass
  subst hpc
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site with
  | qWait =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · exact .inl ⟨rfl, ok, hk.trans (by rw [qTma_loc hp]; rfl)⟩
    · exact absurd hk (hub f)
  | qCopyWait =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · exact .inr (.inl ⟨rfl, ok, hk.trans (by rw [qUt_loc hp]; rfl)⟩)
    · exact absurd hk (hub f)
  | kvWait =>
    obtain ⟨⟨-, -, -, -, -, hpha, -⟩, -⟩ := (core_loop rfl).mp hc
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · refine .inr (.inr (.inl
        ⟨rfl, stage cnt.toNat, (truncBits 32 (parW par)).toNat % 2, ok, ?_⟩))
      refine hk.trans ?_
      simp only at hpha
      rw [hpha, ← ready_loc hp]
      rfl
    · exact absurd hk (hub f)
  | soWait =>
    obtain ⟨⟨-, -, -, -, -, hpha, -⟩, -⟩ := (core_loop rfl).mp hc
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · refine .inr (.inr (.inr (.inl
        ⟨rfl, stage cnt.toNat, (truncBits 32 (parW par)).toNat % 2, ok, ?_⟩)))
      refine hk.trans ?_
      simp only at hpha
      rw [hpha, ← so_loc hp]
      rfl
    · exact absurd hk (hub f)
  | exit => simp [Site.pc] at hpc0
  | leave s => exact absurd rfl (hl s)
  | trap => obtain ⟨f, hk⟩ := hk; exact absurd hk (hub f)
  | elect =>
    rcases hk with ⟨_, _, hk⟩ | ⟨f, hk⟩
    · exact pcClass_other hk
    · exact absurd hk (hub f)
  | loadTopk | loadExtra =>
    rcases hk with ⟨_, _, hk⟩ | ⟨f, hk⟩
    · exact pcClass_other hk
    · exact absurd hk (hub f)
  | qLoad =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · exact pcClass_other hk
    · exact absurd hk (hub f)
  | qCopy =>
    rcases hk with ⟨_, hk, -⟩ | ⟨f, hk⟩
    · exact pcClass_other hk
    · exact absurd hk (hub f)
  | qk | pv =>
    rcases hk with ⟨_, hk, -⟩ | ⟨f, hk⟩
    · exact pcClass_other hk
    · exact absurd hk (hub f)
  | qCopyCommit | qkCommit | pvCommit =>
    rcases hk with ⟨_, hk, -⟩ | ⟨f, hk⟩
    · exact pcClass_other hk
    · exact absurd hk (hub f)
  | _ => exact pcClass_other hk

/-- **The code at a wait site is an acquiring poll.** -/
theorem wait_op {d : D}
    (hw : d.site = .qWait ∨ d.site = .qCopyWait ∨ d.site = .kvWait ∨ d.site = .soWait) :
    ∀ ins, kernel.code[d.site.pc]? = some ins → VProgress.waitOp ins.op = true := by
  intro ins hc
  rcases hw with h | h | h | h <;> rw [h] at hc
  · obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_mbarWait_3)
    rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_mbarWait_4)
    rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_mbarWait_5)
    rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarWait_6)
    rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's termination measure

The measure of a state is its place capped at `top` (`measure`, at most `top`). A step the machine
follows from a state with the reference invariant stays (a failed poll) or moves to a later place
(`place_next`); one declaration per site family. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

attribute [local simp] mmaSo mmaPvc mmaBlk0 endPlace endSlot mmaOrg loopBase mmaOff stride blockCap

/-- **The MMA warp's measure.** -/
@[expose]
def measure (d : D) : Nat := min (place d) top

theorem measure_le (d : D) : measure d ≤ top := Nat.min_le_right _ _

/-- The place obligation of a step from site `s`. -/
@[expose]
def PlaceStep (P : Params) (L : Launch) (g : Nat) (s : Site) : Prop :=
  ∀ (l0 l1 neg cnt pha par : BitVec 64) (n : Cnt → Nat) (e : Event) (d' : D),
    RefCore L g ⟨s, l0, l1, neg, cnt, pha, par⟩ n →
    succ P L g ⟨s, l0, l1, neg, cnt, pha, par⟩ e = some (some d') →
    (d' = ⟨s, l0, l1, neg, cnt, pha, par⟩ ∧ e.counts = false) ∨
      place ⟨s, l0, l1, neg, cnt, pha, par⟩ < place d'

/-- A state off the election is after it. -/
theorem place_pos {d : D} (h : d.site ≠ .elect) : 0 < place d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  unfold place
  split
  · simp
  · omega
  · split_ifs
    · simp only [mmaBlk0, loopBase, mmaOff, mmaOrg]
      omega
    · cases s <;> simp only [Site.ord] <;> first | omega | exact absurd rfl h

theorem step_elect : PlaceStep P L g .elect := by
  intro l0 l1 neg cnt pha par n e d' _ hn
  simp only [succ] at hn
  split at hn
  · simp only [Option.some.injEq] at hn
    subst hn
    refine .inr ?_
    rw [show place ⟨.elect, l0, l1, neg, cnt, pha, par⟩ = 0 from rfl]
    apply place_pos
    split_ifs
    · simp only [leadNext, afterTopk, lensD]
      split_ifs <;> simp
    · simp
  · cases hn

theorem step_nc {s : Site} (hs : s = .loadTopk ∨ s = .loadExtra) : PlaceStep P L g s := by
  intro l0 l1 neg cnt pha par n e d' _ hn
  refine .inr ?_
  rcases hs with rfl | rfl <;> simp only [succ] at hn <;> obtain ⟨x, rfl⟩ := ncWord_some hn
  · simp only [afterTopk, lensD]
    split_ifs <;> simp [place, Site.ord, Site.inLoop]
  · simp only [lensD]
    split_ifs <;> simp [place, Site.ord, Site.inLoop]

/-- A poll: the same state at a failed poll (which does not count), or its next site at a later
place. -/
theorem step_poll {d d' : D} {e : Event} {s : Site} (hlt : place d < place { d with site := s })
    (hn : poll d e s = some (some d')) : (d' = d ∧ e.counts = false) ∨ place d < place d' := by
  obtain ⟨pc, kd⟩ := e
  unfold poll at hn
  split at hn
  next l q ok a sc hk =>
    simp only at hk
    subst hk
    cases ok <;> simp only [Option.some.injEq, Bool.false_eq_true, ↓reduceIte] at hn <;> subst hn
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr hlt
  · cases hn

theorem step_wait {s s' : Site}
    (hs : s = .qWait ∧ s' = .qFence ∨ s = .qCopyWait ∧ s' = .qCopyFence ∨
      s = .kvWait ∧ s' = .kvFence ∨ s = .soWait ∧ s' = .soFence) : PlaceStep P L g s := by
  intro l0 l1 neg cnt pha par n e d' _ hn
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [succ] at hn <;>
    exact step_poll (by simp [place, Site.ord, Site.inLoop, Site.idx, Site.off]) hn

theorem step_plain {s : Site} (hs : s = .qArrive ∨ s = .qFence ∨ s = .qCopyCommit ∨
    s = .kvFence ∨ s = .qkCommit ∨ s = .soFence ∨ s = .outBar) : PlaceStep P L g s := by
  intro l0 l1 neg cnt pha par n e d' _ hn
  refine .inr ?_
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [succ, Option.some.injEq] at hn <;> subst hn <;>
    simp [place, Site.ord, Site.inLoop, Site.idx, Site.off]

set_option hygiene false in
/-- `place_fin`: a site of a `Fin` family to its successor or the family's end. -/
macro "place_fin " last:num : tactic => `(tactic| (
  intro l0 l1 neg cnt pha par n e d' _ hn
  refine .inr ?_
  simp only [succ, Option.some.injEq] at hn
  subst hn
  by_cases h : k.val = $last
  · simp only [h, ↓reduceIte]
    simp [place, Site.ord, Site.inLoop, Site.idx, Site.off, h]
  · simp only [h, ↓reduceIte]
    simp [place, Site.ord, Site.inLoop, Site.idx, Site.off, fin_succ k h]))

theorem step_qLoad (k : Fin 8) : PlaceStep P L g (.qLoad k) := by place_fin 7
theorem step_qCopy (k : Fin 16) : PlaceStep P L g (.qCopy k) := by place_fin 15
theorem step_qk (k : Fin 16) : PlaceStep P L g (.qk k) := by place_fin 15
theorem step_pv (k : Fin 8) : PlaceStep P L g (.pv k) := by place_fin 7

theorem step_qCopyFence : PlaceStep P L g .qCopyFence := by
  intro l0 l1 neg cnt pha par n e d' _ hn
  refine .inr ?_
  simp only [succ, Option.some.injEq] at hn
  subst hn
  unfold loopEntry
  split_ifs <;> simp [place, Site.ord, Site.inLoop, Site.idx, Site.off]
  omega

/-- **The block's end** moves to the next block's first place or the barrier after the last. -/
theorem step_pvCommit : PlaceStep P L g .pvCommit := by
  intro l0 l1 neg cnt pha par n e d' hJ hn
  refine .inr ?_
  obtain ⟨⟨hlt, h1R, hR, hr, hcnt, -, -, -⟩, -⟩ := (core_loop rfl).1 hJ
  simp only at hlt h1R hR hr hcnt
  simp only [succ, Option.some.injEq] at hn
  subst hn
  rw [place_loop rfl]
  simp only [Site.off]
  have hw : (addi cnt 1).toNat = cnt.toNat + 1 := by
    obtain ⟨e1, -⟩ := end_words hr hR
    conv_lhs => rw [hcnt]
    rw [e1, toNat_W (by omega)]
  unfold loopEnd
  split_ifs
  · rw [place_loop rfl]
    simp only [Site.off, Site.idx, hw, mmaPvc, stride]
    omega
  · simp only [place, endPlace, endSlot, mmaOrg, loopBase, stride, blockCap, mmaBlk0, mmaOff,
      mmaPvc]
    omega

/-- **Every step the machine follows** stays at a failed poll or moves to a later place. -/
theorem place_next {d d' : D} {n : Cnt → Nat} {e : Event} (hJ : RefCore L g d n)
    (hn : succ P L g d e = some (some d')) : (d' = d ∧ e.counts = false) ∨ place d < place d' := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  have h : PlaceStep P L g s := by
    cases s with
    | elect => exact step_elect
    | loadTopk => exact step_nc (.inl rfl)
    | loadExtra => exact step_nc (.inr rfl)
    | qLoad k => exact step_qLoad k
    | qCopy k => exact step_qCopy k
    | qk k => exact step_qk k
    | pv k => exact step_pv k
    | qWait => exact step_wait (.inl ⟨rfl, rfl⟩)
    | qCopyWait => exact step_wait (.inr (.inl ⟨rfl, rfl⟩))
    | kvWait => exact step_wait (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    | soWait => exact step_wait (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    | qArrive => exact step_plain (.inl rfl)
    | qFence => exact step_plain (.inr (.inl rfl))
    | qCopyCommit => exact step_plain (.inr (.inr (.inl rfl)))
    | kvFence => exact step_plain (.inr (.inr (.inr (.inl rfl))))
    | qkCommit => exact step_plain (.inr (.inr (.inr (.inr (.inl rfl)))))
    | soFence => exact step_plain (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
    | outBar => exact step_plain (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
    | qCopyFence => exact step_qCopyFence
    | pvCommit => exact step_pvCommit
    | trap | exit | leave _ => intro _ _ _ _ _ _ _ _ _ _ hn; simp [succ] at hn
  exact h l0 l1 neg cnt pha par n e d' hJ hn

/-- **The measure along a step** between states with the reference invariant: it never falls and
a counted event raises it. -/
theorem measure_step {d d' : D} {n n' : Cnt → Nat} {e : Event} (hJ : RefCore L g d n)
    (hJ' : RefCore L g d' n') (hn : succ P L g d e = some (some d')) :
    measure d ≤ measure d' ∧ (e.counts = true → measure d < measure d') := by
  have hle := place_le hJ'
  rcases place_next hJ hn with ⟨rfl, hc⟩ | hlt
  · exact ⟨Nat.le_refl _, fun h => by rw [hc] at h; cases h⟩
  · unfold measure
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

section

public section

/-! # The MMA warp's query loads fire no undefined behaviour

-- domain: consistent

The eight tensor loads of the query tile: the map operand is the query map's descriptor slot of
`param_1` (`Pre.mapQBind`, valid), the destination and the barrier are the thread's CTA's shared
words, the box start is a multiple of 16 bytes, and the CTA routes to itself. -/

/-! # The MMA warp's states fire no undefined behaviour

-- domain: consistent

One declaration per site family, in the form of `Shape.lean`'s (`shape_open`, then the operand
checks of `NoUbOps.lean`): the event fired from the state is no fault. The loop's sites ask the
stage word to be `0` or `1` (`LoopOk`). -/

/-! # The MMA warp's instructions fire no undefined behaviour: the operand checks

-- domain: consistent

Per instruction, from the register facts of its site: a poll names an 8-byte aligned word
(`poll_nonub`, `Lib/PollNoUb.lean`), a commit is one CTA's (`commit_nonub`, `resolve_one`), a
`tcgen05.cp` and the two forms of `tcgen05.mma` have their operands and decode (`cp_nonub`,
`mmaTmem_nonub`, `mmaSmem_nonub`). Each concludes that the event is no fault. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A one-CTA commit of a launch of one-CTA clusters resolves. -/
theorem resolve_one (hp : Pre P L m) {c a : Nat} (hc : c < L.grid) :
    ∃ s, TcCommit.resolve L .one c ⟨.shared, c, a⟩
      (BitVec.ofNat 16 (2 ^ L.rankOfCta c)) = some s :=
  ⟨_, resolveOneExact hp hc a⟩

/-- **An unmasked one-CTA commit at an aligned word is no fault.** -/
theorem commit_nonub (hp : Pre P L m) {A : List Assumption} {t : TState} {base : Nat} {off : Int}
    {pc : Nat} {e : Event} {o : Option TState} {x : BitVec 64} {wx : Nat}
    (hg : g < L.threads) (hb : t.regs base = some (.bits wx x))
    (hal : (smLoc L g x off).addr % 8 = 0)
    (hf : Fires pc (eventTmpl A L g t (.tcCommit .one base off none)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  simp only [eventTmpl, tcCommitTmpl, mbarClusterLoc, sharedEffAddr, readReg, hb, readBits,
    bind, Except.bind, pure, Except.pure, hg] at hf
  simp only [smLoc] at hal
  simp only [hal, ↓reduceIte] at hf
  obtain ⟨s, hs⟩ := resolve_one
    (a := (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat) hp (cta_lt hp hg)
  rw [hs] at hf
  simp only [ofExec, Fires] at hf
  rw [hf.1]
  intro f h
  cases h

/-- A word `c` bytes above the shared base, a multiple of 8, is 8-byte aligned. -/
theorem align_sbw (hp : Pre P L m) {c : Nat} (hc : c ≤ 222944) (h8 : c % 8 = 0) :
    (smLoc L g (addi (sbw L) c) 0).addr % 8 = 0 := by
  rw [smLoc_sbw hp hc]
  obtain ⟨hA, -⟩ := base_facts hp
  simp only
  omega

/-- A word `c` bytes above a stage's base, a multiple of 8, is 8-byte aligned. -/
theorem align_bb (hp : Pre P L m) (b : Fin 2) {c : Nat} (hc : c ≤ 222936) (h8 : c % 8 = 0) :
    (smLoc L g (addi (bb L (W b.val)) c) 0).addr % 8 = 0 := by
  rw [smLoc_bb hp b hc]
  obtain ⟨hA, -⟩ := base_facts hp
  simp only
  omega

set_option maxRecDepth 100000 in
/-- **A `tcgen05.cp` of one CTA from a decoded source is no fault.** -/
theorem cp_nonub (hp : Pre P L m) {A : List Assumption} {t : TState} {ta rs : Nat}
    {xa xs w : BitVec 64} {src : TcShared.Descriptor} {pc : Nat} {e : Event} {o : Option TState}
    (hg : g < L.threads) (hA : t.regs ta = some (.bits 32 xa)) (ha : xa.toNat < 2 ^ 32)
    (hok : TcCopy.AddressOk .s128x256b xa.toNat) (hS : t.regs rs = some (.bits 64 xs))
    (hw : xs = w) (hd : TcShared.decode w.toNat = some src)
    (hf : Fires pc (eventTmpl A L g t (.tcCp .one .s128x256b ta (.reg rs) none)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  subst xs
  have hcg := ctaGroup_self hp (cta_lt hp hg)
  simp only [eventTmpl, tcTmpl, hg, ↓reduceIte, readBits_of hA, readBits64_of hS,
    V5.Arith.truncBits_toNat, Nat.mod_eq_of_lt ha, hok, hd, hcg,
    bind, Except.bind, pure, Except.pure, ofExec, Fires] at hf
  rw [hf.1]
  intro f h
  cases h

/-- The form of the role's MMAs, with the zero-column mask descriptor `0`. -/
structure MmaFormZ (m : TcMmaInstr) (rI re : Nat) : Prop extends MmaForm m rI re where
  zcm : m.zeroColumnMask = some (.imm 0)

/-- A decoded descriptor of group `one`. -/
theorem decode_group {i : Nat} {desc : TcMma.Descriptor}
    (h : TcMma.decode .one true .f16 i = some desc) : desc.group = .one := by
  unfold TcMma.decode at h
  split at h
  · cases h
  · simp only at h
    split at h
    · cases h
      rfl
    · cases h

theorem zcm_ok {t : TState} {z : Option Opnd} (h : z = some (.imm 0)) :
    zeroColumnMaskOk L g t z = .ok () := by
  rw [h]
  simp [zeroColumnMaskOk, readBits, zeroColumnMaskNone, truncBits, bind, Except.bind, pure,
    Except.pure]

set_option maxRecDepth 100000 in
/-- **An MMA with A in Tensor Memory is no fault** when its operands read and decode. -/
theorem mmaTmem_nonub (hp : Pre P L m) {A : List Assumption} {t : TState} {mi : TcMmaInstr}
    {ta rI re rb : Nat} {xd xa xi xb wb : BitVec 64} {acc : Bool} {pc : Nat} {e : Event}
    {o : Option TState} {db : TcShared.Descriptor} {desc : TcMma.Descriptor}
    (hg : g < L.threads) (hF : MmaFormZ mi rI re) (hmA : mi.a = .tmem ta 0)
    (hmB : mi.bdesc = .reg rb) (hd : t.regs mi.d = some (.bits 32 xd)) (hc : xd.toNat < 2 ^ 32)
    (hA : t.regs ta = some (.bits 32 xa)) (ha : xa.toNat < 2 ^ 32)
    (hI : t.regs rI = some (.bits 32 xi)) (hi : xi.toNat < 2 ^ 32)
    (he : t.regs re = some (.pred acc)) (hB : t.regs rb = some (.bits 64 xb))
    (hw : xb = wb) (hdb : TcShared.decode wb.toNat = some db)
    (hdi : TcMma.decode .one true .f16 xi.toNat = some desc) (ht : desc.transposeA = false)
    (hf : Fires pc (eventTmpl A L g t (.tcMma mi)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  subst xb
  have hcg := ctaGroup_self hp (cta_lt hp hg)
  have hs : TcMma.makeOperands L (g / L.block) desc db db =
      some ⟨desc, db, db, g / L.block, g / L.block, none, {}⟩ := by
    simp [TcMma.makeOperands, decode_group hdi, hcg]
  have hen : mmaEnable t mi.enableD = .ok acc := by
    rw [hF.enable]
    exact V5.Core.mmaEnable_reg he
  have hmask : mi.mask.mapM (readBits L g t 32) = .ok [0, 0, 0, 0] := by
    rw [hF.mask]
    exact mask0_read
  have hlen : mi.mask.length = 4 * mi.group.size := by rw [hF.mask, hF.group]; rfl
  simp only [eventTmpl, tcTmpl, mmaTmpl, hF.rule, hmA, hmB, hF.idesc, mmaTmemTmpl,
    readBits_of hd, readBits_of hA, readBits_of hI, readBits64_of hB, hmask, hlen, hen,
    V5.Arith.truncBits_toNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hi,
    offsetZero, hF.group, hF.ws, hF.kind, zcm_ok hF.zcm, hg, hdb, hdi, ht, hs,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, ofExec, Fires] at hf
  rw [hf.1]
  intro f h
  cases h

set_option maxRecDepth 100000 in
/-- **An MMA with A in shared memory is no fault** when its operands read and decode. -/
theorem mmaSmem_nonub (hp : Pre P L m) {A : List Assumption} {t : TState} {mi : TcMmaInstr}
    {ra rI re rb : Nat} {xd xi xa xb wa wb : BitVec 64} {acc : Bool} {pc : Nat} {e : Event}
    {o : Option TState} {da db : TcShared.Descriptor} {desc : TcMma.Descriptor}
    (hg : g < L.threads) (hF : MmaFormZ mi rI re) (hmA : mi.a = .smem (.reg ra))
    (hmB : mi.bdesc = .reg rb) (hd : t.regs mi.d = some (.bits 32 xd)) (hc : xd.toNat < 2 ^ 32)
    (hI : t.regs rI = some (.bits 32 xi)) (hi : xi.toNat < 2 ^ 32)
    (he : t.regs re = some (.pred acc))
    (hA : t.regs ra = some (.bits 64 xa)) (hB : t.regs rb = some (.bits 64 xb))
    (hwa : xa = wa) (hwb : xb = wb) (hda : TcShared.decode wa.toNat = some da)
    (hdb : TcShared.decode wb.toNat = some db)
    (hdi : TcMma.decode .one true .f16 xi.toNat = some desc)
    (hf : Fires pc (eventTmpl A L g t (.tcMma mi)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  subst xa xb
  have hcg := ctaGroup_self hp (cta_lt hp hg)
  have hs : TcMma.makeOperands L (g / L.block) desc da db =
      some ⟨desc, da, db, g / L.block, g / L.block, none, {}⟩ := by
    simp [TcMma.makeOperands, decode_group hdi, hcg]
  have hen : mmaEnable t mi.enableD = .ok acc := by
    rw [hF.enable]
    exact V5.Core.mmaEnable_reg he
  have hmask : mi.mask.mapM (readBits L g t 32) = .ok [0, 0, 0, 0] := by
    rw [hF.mask]
    exact mask0_read
  have hlen : mi.mask.length = 4 * mi.group.size := by rw [hF.mask, hF.group]; rfl
  simp only [eventTmpl, tcTmpl, mmaTmpl, hF.rule, hmA, hmB, hF.idesc, mmaSmemTmpl,
    readBits_of hd, readBits_of hI, readBits64_of hA, readBits64_of hB, hmask, hlen, hen,
    V5.Arith.truncBits_toNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hi,
    hF.group, hF.ws, hF.kind, zcm_ok hF.zcm, hg, hda, hdb, hdi, hs,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, ofExec, Fires] at hf
  rw [hf.1]
  intro f h
  cases h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The obligation of one site: the event is no fault. -/
abbrev NoUbAt (P : Params) (L : Launch) (g : Nat) (d : D) : Prop :=
  SiteFires P L g d (fun e => ∀ f, e.kind ≠ .ub f)

theorem noUb_elect (d : D) (hs : d.site = .elect) : NoUbAt P L g d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  intro t ins e o hat _ hc hf
  obtain ⟨_, _, rfl, _⟩ := mmaElectFires hat hc hf
  intro f h
  cases h

theorem noUb_loadTopk (hp : Pre P L m) (d : D) (hs : d.site = .loadTopk)
    (hok : eqz64 (pw8 (P.topkLenBase.getD 0)) = false) : NoUbAt P L g d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  intro t ins e o hat _ hc hf
  obtain ⟨x, hx⟩ := ptr_of_ne hok
  obtain ⟨bs, hk, -⟩ := read_topk hp hx hat hc hf
  rw [hk]
  intro f h
  cases h

theorem noUb_loadExtra (hp : Pre P L m) (d : D) (hs : d.site = .loadExtra)
    (hok : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false) : NoUbAt P L g d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  intro t ins e o hat _ hc hf
  obtain ⟨x, hx⟩ := ptr_of_ne hok
  obtain ⟨bs, hk, -⟩ := read_extra hp hx hat hc hf
  rw [hk]
  intro f h
  cases h

theorem noUb_qWait (hp : Pre P L m) (d : D) (hs : d.site = .qWait) : NoUbAt P L g d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  shape_open
  exact poll_nonub (by rw [hpc]; decide) (rg 811) (rg 812)
    (align_sbw hp (by decide) (by decide)) hf

theorem noUb_qCopyWait (hp : Pre P L m) (d : D) (hs : d.site = .qCopyWait) :
    NoUbAt P L g d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  shape_open
  exact poll_nonub (by rw [hpc]; decide) (rg 843) (rg 812)
    (align_sbw hp (by decide) (by decide)) hf

theorem noUb_qCopyCommit (hp : Pre P L m) (hg : g < L.threads) (d : D)
    (hs : d.site = .qCopyCommit) : NoUbAt P L g d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  shape_open
  exact commit_nonub hp hg (rg 843) (align_sbw hp (by decide) (by decide)) hf

theorem noUb_kvWait (hp : Pre P L m) (d : D) (hs : d.site = .kvWait)
    (hb : ∃ b : Fin 2, d.pha = W b.val) : NoUbAt P L g d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  obtain ⟨b, rfl⟩ := hb
  shape_open
  exact poll_nonub (by rw [hpc]; decide) (rg 855) (rg 879)
    (align_bb hp b (by decide) (by decide)) hf

theorem noUb_soWait (hp : Pre P L m) (d : D) (hs : d.site = .soWait)
    (hb : ∃ b : Fin 2, d.pha = W b.val) : NoUbAt P L g d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  obtain ⟨b, rfl⟩ := hb
  shape_open
  exact poll_nonub (by rw [hpc]; decide) (rg 878) (rg 879)
    (align_bb hp b (by decide) (by decide)) hf

theorem noUb_qkCommit (hp : Pre P L m) (hg : g < L.threads) (d : D) (hs : d.site = .qkCommit)
    (hb : ∃ b : Fin 2, d.pha = W b.val) : NoUbAt P L g d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  obtain ⟨b, rfl⟩ := hb
  shape_open
  exact commit_nonub hp hg (rg 877) (align_bb hp b (by decide) (by decide)) hf

theorem noUb_pvCommit (hp : Pre P L m) (hg : g < L.threads) (d : D) (hs : d.site = .pvCommit)
    (hb : ∃ b : Fin 2, d.pha = W b.val) : NoUbAt P L g d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  obtain ⟨b, rfl⟩ := hb
  shape_open
  exact commit_nonub hp hg (rg 883) (align_bb hp b (by decide) (by decide)) hf

theorem noUb_qCopy (hp : Pre P L m) (hg : g < L.threads) (d : D) (hs : ∃ k, d.site = .qCopy k) :
    NoUbAt P L g d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨k, hs⟩ := hs
  cases hs
  have hd := cpW_decode hp (k := k.val) k.isLt
  fin_cases k <;> shape_open <;>
    exact cp_nonub hp hg rg_ (by decide) (by decide) rg_ rfl hd hf

theorem noUb_qk (hp : Pre P L m) (hg : g < L.threads) (d : D) (hs : ∃ k, d.site = .qk k)
    (hb : ∃ b : Fin 2, d.pha = W b.val) : NoUbAt P L g d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨k, hs⟩ := hs
  cases hs
  obtain ⟨b, rfl⟩ := hb
  have hdb := qkBW_decode hp b.isLt k.isLt
  fin_cases k <;> shape_open <;>
    exact mmaTmem_nonub hp hg ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ rfl rfl rg_
      (by decide) rg_ (by decide) rg_ (by decide) rg_ rg_ rfl hdb (desc := MmaFoot.qkD)
      (by decide) (by decide) hf

theorem noUb_pv (hp : Pre P L m) (hg : g < L.threads) (d : D) (hs : ∃ k, d.site = .pv k)
    (hb : ∃ b : Fin 2, d.pha = W b.val) : NoUbAt P L g d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨k, hs⟩ := hs
  cases hs
  obtain ⟨b, rfl⟩ := hb
  have hda := pvAW_decode hp k.isLt
  have hdb := pvBW_decode hp b.isLt k.isLt
  fin_cases k <;> shape_open <;>
    exact mmaSmem_nonub hp hg ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ rfl rfl rg_
      (by decide) rg_ (by decide) rg_ rg_ rg_ rfl rfl hda hdb (desc := MmaFoot.pvD) (by decide) hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **The query map operand checks.** -/
theorem qMap_ok (hp : Pre P L m) {t : TState} {cs : List Opnd}
    (hm : t.regs 3058 = some (.bits 64 (BitVec.ofNat 64 (P.param1Base + 128))))
    (hcs : cs.length = 4) :
    tensorMap L g t (.reg 3058) cs .tile =
      .ok (P.param1Base + 128,
        ⟨3, mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass⟩) := by
  have h64 : (BitVec.ofNat 64 (P.param1Base + 128)).toNat = P.param1Base + 128 := by
    have := hp.param1Range
    simp only [BitVec.toNat_ofNat]
    omega
  have hal := hp.param1Align
  unfold tensorMap
  have h1 : (P.param1Base + 128) % 64 = 0 := by omega
  have hcrd : TensorMode.tile.coordinates 3 = 4 := rfl
  simp only [bind, Except.bind, pure, Except.pure, tensorMapAddress_regBits hm, h64, h1,
    ↓reduceIte, hp.mapQBind, hcs, hcrd, Geometry.mapQ_valid_of_pre hp, true_or]

/-- A 32-bit destination register as the thread's CTA's shared word. -/
theorem dst_loc' {t : TState} {r : Nat} {x : BitVec 64} (hr : t.regs r = some (.bits 32 x)) :
    sharedEffAddr L g t true r 0 = .ok ⟨.shared, g / L.block, (truncBits 32 x).toNat⟩ := by
  simp [sharedEffAddr, readReg, hr, readBits, bind, Except.bind, pure, Except.pure, truncBits]

/-- A word that is a multiple of 8 is a multiple of 16 bytes as a two-byte element origin. -/
theorem origin_align {w : Nat} (h : w % 8 = 0) :
    (BitVec.ofNat 32 w).toInt * 2 % 16 = 0 := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  split_ifs <;> omega

/-- **A query load is no fault.** -/
theorem qLoad_nonub (hp : Pre P L m) {t : TState} {dst r0 : Nat} {pol : Option Opnd}
    {pc : Nat} {e : Event} {o : Option TState} {x x0 x1 x2 x3 : BitVec 64} {c : Nat}
    (hg : g < L.threads) (hpol : cachePolicyRead L g t pol = .ok ())
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensor true false dst 0 (.reg 3058) [.reg r0, .reg 812, .reg 459, .reg 460] 811 0 none
        .tile pol)) e o)
    (hr0 : t.regs r0 = some (.bits 32 x0)) (hr1 : t.regs 812 = some (.bits 32 x1))
    (hr2 : t.regs 459 = some (.bits 32 x2)) (hr3 : t.regs 460 = some (.bits 32 x3))
    (hm : t.regs 3058 = some (.bits 64 (BitVec.ofNat 64 (P.param1Base + 128))))
    (hb : t.regs 811 = some (.bits 32 (Word.addi (sbw L) 222776)))
    (hdr : t.regs dst = some (.bits 32 x)) (hx : (truncBits 32 x).toNat = L.sharedBase + c)
    (hc : c % 128 = 0) (h0 : x0.toNat % 8 = 0) : ∀ f, e.kind ≠ .ub f := by
  have hmap := qMap_ok hp (g := g) hm (cs := [.reg r0, .reg 812, .reg 459, .reg 460]) rfl
  have hvs : [Opnd.reg r0, .reg 812, .reg 459, .reg 460].mapM (readBits L g t 32) =
      .ok [truncBits 32 x0, truncBits 32 x1, truncBits 32 x2, truncBits 32 x3] := by
    simp only [List.mapM_cons, List.mapM_nil, readBits_of hr0, readBits_of hr1, readBits_of hr2,
      readBits_of hr3, bind, Except.bind, pure, Except.pure]
  have hba : TensorDescriptor.BoxAligned (TensorMode.tile.transfer
      (mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass))
      (fun axis : Fin 4 => (BitVec.ofNat 32 ([truncBits 32 x0, truncBits 32 x1,
        truncBits 32 x2, truncBits 32 x3].getD axis.val 0).toNat).toInt) := by
    simp only [TensorDescriptor.BoxAligned, TensorMode.transfer]
    simp [mapQ, encodeTiled, TensorDescriptor.Format.bytes, truncBits]
    exact origin_align (by omega)
  have hcp := tensorLoadCopy_of (ca := true) (gt := false) (dst := dst) (off := 0) (mb := 811)
    (moff := 0) hmap (dst_loc' hdr) (by simp only; rw [hx]; exact base_128 hp c hc)
    (by simp only [↓reduceIte]; exact mbarClusterLoc_bits hb (sbw_m8 hp (c := 222776) (by decide)))
    hvs hba
  exact tensor_nonub hpol hcp (route_self hp (cta_lt hp hg)) hf

/-- The workspace word `n` bytes above the shared base is the base plus `n`. -/
theorem dst_addi (hp : Pre P L m) {n : Nat} (hn : n ≤ 222944) :
    (truncBits 32 (Word.addi (sbw L) n)).toNat = L.sharedBase + n := by
  have h := congrArg Loc.addr (smLoc_sbw (g := 0) hp hn)
  simpa [smLoc, truncBits] using h

/-- The shared base word is the base. -/
theorem dst_sbw (hp : Pre P L m) : (truncBits 32 (sbw L)).toNat = L.sharedBase + 0 := by
  have h := hp.sharedBase
  have h3 := hp.sharedRange
  unfold sharedBytes at h3
  simp only [sbw, truncBits, BitVec.toNat_ofNat]
  omega

theorem noUb_qLoad (hp : Pre P L m) (hg : g < L.threads) (d : D) (hs : ∃ k, d.site = .qLoad k) :
    NoUbAt P L g d := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨k, hs⟩ := hs
  cases hs
  have hd := fun {n : Nat} (hn : n ≤ 222944) => dst_addi hp hn
  fin_cases k <;> shape_open
  · exact qLoad_nonub hp hg (pol_ok (rg 3059)) hf (rg 812) (rg 812) (rg 459) (rg 460)
      (rg 3058) (rg 811) rg_ (dst_sbw hp) (by decide) (by decide)
  all_goals
    refine qLoad_nonub hp hg (pol_ok (rg 3059)) hf rg_ (rg 812) (rg 459) (rg 460)
      (rg 3058) (rg 811) rg_ (hd ?_) ?_ ?_ <;> decide

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma

end

end
