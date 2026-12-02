-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
import Lemmas.V5.Cert.ShardLookup
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.SharedAccess
import Lemmas.V5.Arith
import Lemmas.V5.Core.Tmpl
import Lemmas.V5.SiteStep.Sync
import Lemmas.Hw.Isa.Tmpl
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
public import Lemmas.V5.Domain.Ops
public import Lemmas.Hw.TensorStore.TensorStoreThread
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Lemmas.Hw.Tmem.PairProtocol
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Seg
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.TensorIssue

section

public section

/-! # Warpgroup 0's events by state: the table

The event a state of warpgroup 0's control machine fires is the event of its site (`Ev`):

* the mbarrier events with their objects, the shared words of the state's registers (`smLoc`):
  the arrival on the last-store barrier (pc 200, `arrW`), per block the polls of the valid-mask
  slot `vs` with the parity word `pv` (264) and of the QK slot `sl` with the parity word `ps`
  (272), the arrival freeing the valid-mask slot (571) and the arrival on the softmax-ready slot
  `sl` (1122); after the loop the poll of the SV slot `sl` with the parity word `ps` (1184). An
  arrival is one release arrival of count 1 expecting no bytes; a poll is a CTA-scoped acquire.
  Either may instead fault (a misaligned address: `ub`);
* the named barriers with their ids and thread counts: barrier 9 of the four warps (128 threads)
  at the loop's head, the row exchange, the epilogue's exchange and every output chunk; barrier
  `10 + w % 2` of the warp pair (64 threads, `barW`) in the peer exchange; barrier 12 of the CTA
  at the end;
* the Tensor Memory loads and stores with their first columns, all of shape `32x32b`: the score
  loads at columns 400 and 432, the rescale arm's loads and stores and the output loads at
  column `64 c` of chunk `c`; their waits and the `tcgen05` fences;
* the TMA tensor stores of the output chunks, the bulk commit and the bulk wait, the election,
  the vote, the deallocation, the `setmaxnreg` and the exit;
* the shared reads and writes through control address registers with their exact footprints
  (`RdAt`, `WrAt`: the register's word plus the instruction's offset, the element's width and
  index): the valid-mask word (`vm`), the peer stores and reads (`pst k` at `pstW`, `pld k`),
  the row-maximum and row-sum exchange (`mst`, `est` at `%r13`; `mld`, `eld` at `%r14`), the P
  stores (`ost k` at `%r16`); payloads existential;
* the other data accesses (`ld.global.nc`, the LSE's global write, the staging stores) with
  existential addresses and payloads.

The obligations are `ShapeLoop.lean`, `ShapeEpi.lean` (one declaration per site family), joined
in `Shape.lean` (`shape`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- A weak store writes the source's bytes when its value has the element width. -/
theorem weakStore_payload {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState}
    {a : MemAccess} {sp : Space} {base w src : Nat} {v : Value} {e : Event}
    {o : Option TState} {acc : Acc} {bs : List Byte}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hsrc : a.srcs[t.sub]? = some (.reg src)) (hw : v.bytes = a.elem.width / 8)
    (hv : t.regs src = some v) (hf : Fires pc (eventTmpl A L g t (.mem a)) e o)
    (hwrite : e.kind = .wr acc bs) : bs = v.toBytes := by
  rw [eventTmpl, memTmpl_store hr hs hb hk hsem] at hf
  simp only [storeTmpl, hsrc] at hf
  split at hf
  · simp only [Fires] at hf
    rw [hf.1] at hwrite
    cases hwrite
  · simp only [readValue, readReg, hv, bind, Except.bind, pure, Except.pure,
      storeValue_of_bytes hw, Fires] at hf
    rw [hf.1] at hwrite
    cases hwrite
    rfl

/-! ### The objects -/

/-- The shared words of the role's mbarriers: the last-store barrier (`%r480`), the valid-mask
ring's ready and free slots of the slot word `vs` (`%r516`, `%r542`), the QK, softmax-ready and
SV slots of the slot word `sl` (`%r519`, `%r1259`, `%r1278`). -/
abbrev arrW (L : Launch) : BitVec 64 := addi (sbw L) 222768
abbrev vReadyW (L : Launch) (d : D) : BitVec 64 := addi (r19W L d) 222840
abbrev vFreeW (L : Launch) (d : D) : BitVec 64 := addi (r19W L d) 222872
abbrev qkW (L : Launch) (d : D) : BitVec 64 := addi (r20W L d) 222904
abbrev soW (L : Launch) (d : D) : BitVec 64 := addi (r20W L d) 222920
abbrev svW (L : Launch) (d : D) : BitVec 64 := addi (r20W L d) 222936

/-- The peer exchange's named barrier word (`%r538`, pc 475): `10` or `11` by the warp pair. -/
abbrev barW (w : BitVec 64) : BitVec 64 := truncBits 32 (or32 (andi w 1) (i32 10))

/-- The peer store `k`'s word (`%r530 + k`, pcs 226–233): the other warp pair's quadrant. -/
abbrev pstW (L : Launch) (g : Nat) (w : BitVec 64) (k : Fin 8) : BitVec 64 :=
  addi (r507W L g w) (204800 + 512 * (k.val : Int))

/-- The offset of output chunk `c`'s TMA source from the warp's staging tile (`%r1455`,
`%r1624`, `%r1793`, `%r1963`). -/
@[expose]
def otmaOff (c : Fin 4) : Int := [65536, 73728, 98304, 106496].getD c.val 0

/-- The first output column of chunk `c` of the warp `w` (`w ≤ 1`): `128 w + otmaCol c`, the
coordinate registers `%r1914`, `%r2083`, `%r2252`, `%r2422`. -/
@[expose]
def otmaCol (c : Fin 4) : Nat := [0, 64, 256, 320].getD c.val 0

/-- The offset of output chunk `c`'s staging stores from the staging pointers. -/
@[expose]
def ost2Off (c : Fin 4) : Nat := [0, 8192, 32768, 40960].getD c.val 0

/-- Output chunk `c`'s TMA source word. -/
abbrev otmaW (L : Launch) (w : BitVec 64) (c : Fin 4) : BitVec 64 := addi (r25W L w) (otmaOff c)

/-! ### The event classes -/

/-- A poll of the word `x` with the parity of the word `q`, or undefined behaviour. -/
@[expose]
def PollEv (L : Launch) (g : Nat) (x q : BitVec 64) (e : Event) : Prop :=
  (∃ ok, e.kind = .wait (smLoc L g x 0) ((truncBits 32 q).toNat % 2) ok true .cta) ∨
    ∃ f, e.kind = .ub f

/-- One release arrival on the word `x`, expecting no bytes, or undefined behaviour. -/
@[expose]
def ArrEv (L : Launch) (g : Nat) (x : BitVec 64) (e : Event) : Prop :=
  e.kind = .arrive (smLoc L g x 0) 0 1 true .cta ∨ ∃ f, e.kind = .ub f

/-- A `32x32b` Tensor Memory load at column `a`, or undefined behaviour. -/
@[expose]
def TcLdEv (a : Nat) (e : Event) : Prop :=
  (∃ vals, e.kind = .tc (.ld a vals .s32x32b)) ∨ ∃ f, e.kind = .ub f

/-- A `32x32b` Tensor Memory store at column `a`, or undefined behaviour. -/
@[expose]
def TcStEv (a : Nat) (e : Event) : Prop :=
  (∃ vals, e.kind = .tc (.st a vals .s32x32b)) ∨ ∃ f, e.kind = .ub f

/-- A non-coherent read, or undefined behaviour. -/
@[expose]
def NcEv (e : Event) : Prop := (∃ a bs, e.kind = .nc a bs) ∨ ∃ f, e.kind = .ub f

/-- The proxy fence of the output (`fence.proxy.async.shared::cta`). -/
abbrev proxyK : ProxyFence := .async (some (.shared .cta))

/-- **The event kind of each site** (for the warp word `w`). -/
@[expose]
def EvK (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (d : D) (e : Event) : Prop :=
  match d.site with
  | .smr => ∃ inst, e.kind = .setMaxReg true 224 inst
  | .sink | .lenA | .lenB => NcEv e
  | .bwait => e.kind = .bulkWait .read 0
  | .arrL => ArrEv L g (arrW L) e
  | .bar0 | .bar2 | .ebar0 | .ebar1 | .obar _ => e.kind = .bar 9 (some 128) .sync
  | .bar1 => e.kind = .bar (barW w).toNat (some 64) .sync
  | .ebar => e.kind = .bar 12 none .sync
  | .wv => PollEv L g (vReadyW L d) (parW d.pv) e
  | .wq => PollEv L g (qkW L d) (parW d.ps) e
  | .wsv => PollEv L g (svW L d) (parW d.ps) e
  | .arrV => ArrEv L g (vFreeW L d) e
  | .arrS => ArrEv L g (soW L d) e
  | .tcfa | .rsf | .efa => e.kind = .tc .fenceAfter
  | .tcfb | .rsfb => e.kind = .tc .fenceBefore
  | .sld _ k => TcLdEv (400 + 32 * k.val) e
  | .rld c | .old c => TcLdEv (64 * c.val) e
  | .rst c => TcStEv (64 * c.val) e
  | .sldw | .rldw _ | .oldw _ => e.kind = .tc .waitLd
  | .rstw _ => e.kind = .tc .waitSt ∨ ∃ f, e.kind = .ub f
  | .vm => RdAt L g (add32 (r19W L d) (r18W w)) 221696 4 0 e
  | .pld k => d.el < 2 ∧ RdAt L g (r17W L g w) (204800 + 512 * (k.val : Int)) 8 d.el e
  | .mld | .eld => RdAt L g (r14W L g) 221184 4 0 e
  | .pst k => WrAt L g (pstW L g w k) 0 16 0 e
  | .mst | .est => WrAt L g (r13W L g) 221184 4 0 e
  | .ost k => d.el < 4 ∧ WrAt L g (r16W L g w) (204800 + 1024 * (k.val : Int)) 4 d.el e
  | .lse => GWrAt (lseAddr P L g) 4 e
  | .ost2 c k => d.el < 4 ∧ GenWrAt L g (stW L g k.val) (ost2Off c) 4 d.el e
  | .vote => (∃ p r, e.kind = .voteMode .any (2 ^ 32 - 1) p r) ∨ ∃ f, e.kind = .ub f
  | .fpx | .ofpx _ => e.kind = .fenceProxy proxyK none
  | .oel _ => (∃ inst ld, e.kind = .elect (2 ^ 32 - 1) inst ld) ∨ ∃ f, e.kind = .ub f
  | .otma c => (∃ a s, e.kind = .tensorStore a s ∧ s.sharedBase = smLoc L g (otmaW L w c) 0 ∧
      a = (W (P.param1Base + 512)).toNat ∧ ∃ d, L.tensorMaps a = some ⟨s.outer, d⟩ ∧
        s.descriptor = d ∧ (w.toNat < 2 → s.rows = none ∧
          BoxOrigin s.origin [128 * w.toNat + otmaCol c, 0, ctaidX L g, ctaidY L g])) ∨
      ∃ f, e.kind = .ub f
  | .commit => e.kind = .bulkCommit
  | .dealloc => e.kind = .tc (.resource .one none (.dealloc 0 512)) ∨ ∃ f, e.kind = .ub f
  | .exit => e.kind = .exit

/-- **The event-shape table of warpgroup 0**: the site's pc and kind. -/
@[expose]
def Ev (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (d : D) (e : Event) : Prop :=
  e.pc = d.site.pc ∧ EvK P L g w d e

/-! ### Inversion helpers -/

variable {A : List Assumption} {L : Launch} {g : Nat}

/-- The peer barrier's id is a barrier id. -/
theorem barW_lt (w : BitVec 64) : (barW w).toNat < 16 := by
  simp only [barW, or32, andi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_or,
    BitVec.toNat_and, BitVec.toNat_ofInt]
  refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_)
  refine Nat.or_lt_two_pow (n := 4) ?_ (by decide)
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt (Nat.mod_le _ _)
    (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)))

/-- **An arrival names the object at its address register, or faults.** -/
theorem fires_arrive_reg {t : TState} {base pc : Nat} {e : Event} {o : Option TState}
    {x : BitVec 64} {wx : Nat} (hA : A.any (·.clusterScopeMbar t.pc) = false)
    (hb : t.regs base = some (.bits wx x))
    (hf : Fires pc (eventTmpl A L g t
      (.mbarArrive base 0 (.imm 0) (.imm 1) false true .cta none)) e o) :
    e.kind = .arrive (smLoc L g x 0) 0 1 true .cta ∨ ∃ f, e.kind = .ub f := by
  simp only [eventTmpl, widenMbarScope, hA, Bool.false_eq_true, ↓reduceIte, tmaTmpl, PTX.mbarLoc,
    effAddr, sharedEffAddr, readReg, hb, readBits, bind, Except.bind, pure, Except.pure,
    ofExec] at hf
  split_ifs at hf with h
  · simp only [Fires] at hf
    exact .inl (by rw [hf.1]; rfl)
  all_goals
    simp only [throw, throwThe, MonadExceptOf.throw, Fires] at hf
    exact .inr ⟨_, congrArg Event.kind hf.1⟩

/-- A `32x32b` Tensor Memory load whose address register holds the column `a`. -/
theorem fires_tcLd_col {t : TState} {ds : List Nat} {ta a pc : Nat} {e : Event}
    {o : Option TState} (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32)
    (hw : A.any (·.tcLdWait t.pc) = false)
    (hf : Fires pc (eventTmpl A L g t (.tcLd ds ta .s32x32b none)) e o) : TcLdEv a e := by
  rw [eventTmpl_tcLd_noWait hw, tcTmpl_tcLd_none (by intro s h; cases h)] at hf
  simp only [ofExec, V5.Core.readBits_b32 hr ha, bind, Except.bind, pure, Except.pure,
    V5.Core.toNat_ofNat_lt (show a < 2 ^ 64 by omega), throw, throwThe,
    MonadExceptOf.throw] at hf
  split_ifs at hf <;> simp only [Fires] at hf
  all_goals first
    | (obtain ⟨vals, _, he, _⟩ := hf; exact .inl ⟨vals, congrArg Event.kind he⟩)
    | exact .inr ⟨_, congrArg Event.kind hf.1⟩

/-- A `32x32b` Tensor Memory store whose address register holds the column `a`. -/
theorem fires_tcSt_col {t : TState} {ss : List Opnd} {ta a pc : Nat} {e : Event}
    {o : Option TState} (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32)
    (hw : A.any (·.tcStWaitLd t.pc) = false)
    (hf : Fires pc (eventTmpl A L g t (.tcSt ta ss .s32x32b)) e o) : TcStEv a e := by
  rw [eventTmpl_tcSt_noWait hw, tcTmpl_tcSt_plain (by intro s h; cases h)] at hf
  simp only [ofExec, V5.Core.readBits_b32 hr ha, bind, Except.bind, pure, Except.pure,
    V5.Core.toNat_ofNat_lt (show a < 2 ^ 64 by omega), throw, throwThe,
    MonadExceptOf.throw] at hf
  cases hm : ss.mapM (readValue L g t 32) with
  | error f =>
    rw [hm] at hf
    split_ifs at hf <;> exact .inr ⟨_, congrArg Event.kind hf.1⟩
  | ok vals =>
    by_cases hvals : vals.all (·.bytes = 4) = true <;>
      simp only [hm, hvals, ↓reduceIte] at hf <;> split_ifs at hf
    all_goals first
      | exact .inl ⟨_, congrArg Event.kind hf.1⟩
      | exact .inr ⟨_, congrArg Event.kind hf.1⟩

/-- A tensor store whose source register holds `x`: its event reads from `smLoc L g x off`, or
undefined behaviour. -/
theorem fires_tensorStore_at {t : TState} {map : Opnd} {cs : List Opnd} {src : Nat} {off : Int}
    {policy : Option Opnd} {mode : TensorMode} {reduce : Option AtomOp} {pc : Nat} {e : Event}
    {o : Option TState} {x : BitVec 64} (hr : t.regs src = some (.bits 32 x))
    (hf : Fires pc (eventTmpl A L g t (.cpTensorStore map cs src off policy mode reduce)) e o) :
    (∃ a s, e.kind = .tensorStore a s ∧ s.sharedBase = smLoc L g x off) ∨ ∃ f, e.kind = .ub f := by
  rcases PTX.V5.Domain.fires_cpTensorStore_kind hf with ⟨a, s, hk⟩ | h
  · have hAddr := (PTX.V5.Domain.fires_cpTensorStore_spec hf a s hk).2.2
    have hSrc : sharedEffAddr L g t false src off = .ok (smLoc L g x off) := by
      simp [sharedEffAddr, smLoc, readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
    exact .inl ⟨a, s, hk, Except.ok.inj (hAddr.symm.trans hSrc)⟩
  · exact .inr h

/-- A tile tensor store whose source register holds `x` and whose map register holds `y`: its
event reads from `smLoc L g x off` with the descriptor of the map at `y`, or undefined
behaviour. -/
theorem fires_tensorStore_map {t : TState} {r : Nat} {cs : List Opnd} {src : Nat} {off : Int}
    {policy : Option Opnd} {reduce : Option AtomOp} {pc : Nat} {e : Event}
    {o : Option TState} {x y : BitVec 64} (hr : t.regs src = some (.bits 32 x))
    (hm : t.regs r = some (.bits 64 y))
    (hf : Fires pc (eventTmpl A L g t (.cpTensorStore (.reg r) cs src off policy .tile reduce)) e
      o) :
    (∃ a s, e.kind = .tensorStore a s ∧ s.sharedBase = smLoc L g x off ∧ a = y.toNat ∧
      ∃ d, L.tensorMaps a = some ⟨s.outer, d⟩ ∧ s.descriptor = d) ∨ ∃ f, e.kind = .ub f := by
  rcases fires_tensorStore_at hr hf with ⟨a, s, hk, hs⟩ | h
  · obtain ⟨ha, ⟨d, hd, hdd⟩, -⟩ := PTX.V5.Domain.fires_cpTensorStore_spec hf a s hk
    rw [tensorMapAddress_regBits hm] at ha
    cases ha
    exact .inl ⟨_, s, hk, hs, rfl, d, hd, hdd⟩
  · exact .inr h

/-- **The origin of a tile tensor store** whose four coordinate registers hold the values `x0` to
`x3` below `2 ^ 31`: no gather rows and that origin. -/
theorem tensorStore_origin {t : TState} {r0 r1 r2 r3 x0 x1 x2 x3 : Nat} {map : Opnd} {src : Nat}
    {off : Int} {policy : Option Opnd} {reduce : Option AtomOp} {pc : Nat} {e : Event}
    {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.cpTensorStore map [.reg r0, .reg r1, .reg r2, .reg r3] src
      off policy .tile reduce)) e o)
    (h0 : t.regs r0 = some (b32 x0)) (h1 : t.regs r1 = some (b32 x1))
    (h2 : t.regs r2 = some (b32 x2)) (h3 : t.regs r3 = some (b32 x3)) (b0 : x0 < 2 ^ 31)
    (b1 : x1 < 2 ^ 31) (b2 : x2 < 2 ^ 31) (b3 : x3 < 2 ^ 31) {a : Nat} {s : TensorStore.Spec}
    (hk : e.kind = .tensorStore a s) : s.rows = none ∧ BoxOrigin s.origin [x0, x1, x2, x3] := by
  refine ⟨(V5.Domain.fires_cpTensorStore_form hf a s hk).2.1, ?_⟩
  let cs : List Opnd := [.reg r0, .reg r1, .reg r2, .reg r3]
  have hc : cs.mapM (readBits L g t 32) = .ok
      ([x0, x1, x2, x3].map (BitVec.ofNat 64)) := by
    simp only [cs, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
      V5.Core.readBits_b32 h0 (by omega), V5.Core.readBits_b32 h1 (by omega),
      V5.Core.readBits_b32 h2 (by omega), V5.Core.readBits_b32 h3 (by omega),
      bind, Except.bind, pure, Except.pure]
  have hSpec : tensorStoreSpec L g t map cs src off policy .tile reduce = .ok (a, s) := by
    change Fires pc (tensorStoreTmpl L g t (.cpTensorStore map cs src off policy .tile reduce))
      e o at hf
    simp only [tensorStoreTmpl] at hf
    rcases ht : tensorStoreSpec L g t map cs src off policy .tile reduce with f | ⟨a', s'⟩
    · simp only [ht, bind, Except.bind, ofExec, Fires] at hf
      cases (congrArg Event.kind hf.1).symm.trans hk
    · simp only [ht, bind, Except.bind, pure, Except.pure, ofExec, Fires] at hf
      cases (congrArg Event.kind hf.1).symm.trans hk
      rfl
  have hOrigin (i : Fin (s.outer + 1)) : s.origin i =
      (BitVec.ofNat 32 (([x0, x1, x2, x3].map (BitVec.ofNat 64)).getD i.val 0).toNat).toInt := by
    unfold tensorStoreSpec at hSpec
    simp only [hc, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hSpec
    rcases hm : tensorMap L g t map cs .tile with f | ⟨a', outer, d⟩ <;> rw [hm] at hSpec
    · cases hSpec
    dsimp only at hSpec
    cases haddr : sharedEffAddr L g t false src off <;> simp only [haddr] at hSpec
    all_goals repeat' (split at hSpec <;> (try (cases hSpec; done)))
    all_goals cases hSpec; rfl
  have toInt32 (x : Nat) (hx : x < 2 ^ 31) :
      (BitVec.ofNat 32 (BitVec.ofNat 64 x).toNat).toInt = x := by
    rw [V5.Core.toNat_ofNat_lt (show x < 2 ^ 64 by omega)]
    exact V5.Core.toInt_ofNat_lt32 hx
  intro i
  rw [hOrigin i]
  rcases i with ⟨_ | _ | _ | _ | i, _⟩
  · exact toInt32 x0 b0
  · exact toInt32 x1 b1
  · exact toInt32 x2 b2
  · exact toInt32 x3 b3
  · simp [List.getD]

set_option hygiene false in
/-- The common part of opening a concrete site: unfold the facts `hF`, the pc `hpc`, look the
instruction up, and unfold the table's row. -/
macro "w0_body" : tactic => `(tactic| (
  try dsimp only [sites, facts, Site.pc, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, ost2Base, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] at hpc hc hF ⊢
  try simp only [Nat.reduceMul, Nat.reduceAdd, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff,
    Fin.isValue, Fin.val_ofNat, Nat.reduceMod] at hpc hc hF ⊢
  obtain rfl := Option.some.inj (hc.symm.trans (by
    first
    | exact PTX.V5.Cert.shard_code Shard0.shardCode_ok (by rfl)
    | cert_code))
  try simp only [EvK]))

set_option hygiene false in
/-- Open the shape obligation of a concrete site: the facts `hF`, the pc `hpc`, the instruction
by its lookup, and the table's row. -/
macro "w0_shape" : tactic => `(tactic| (
  intro t ins e o hat _ hc hf
  obtain ⟨hpc, -, -, -, hF⟩ := hat
  w0_body))

set_option hygiene false in
/-- `w0_shape` keeping the element sub-step `hsub : t.sub = _` and the invariant `hi`. -/
macro "w0_shapeS" : tactic => `(tactic| (
  intro t ins e o hat hi hc hf
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  w0_body))

set_option hygiene false in
/-- A register's fact at an opened site. -/
macro "rg " r:num : term => `(holds_mem hF (mem_factsFrom (r := $r) (by decide +kernel)))

set_option hygiene false in
/-- A register's fact at an opened site, the register found by unification. -/
macro "rg_" : term => `(holds_mem hF (mem_factsFrom (by decide +kernel)))

set_option hygiene false in
/-- A site's `32x32b` Tensor Memory load at column `a` from address register `r`. -/
macro "w0_tcld " a:num r:num : tactic => `(tactic| (
  w0_shape
  exact fires_tcLd_col (a := $a) (rg $r) (by decide) (by rw [hpc]; decide) hf))

set_option hygiene false in
/-- A site's `32x32b` Tensor Memory store at column `a` from address register `r`. -/
macro "w0_tcst " a:num r:num : tactic => `(tactic| (
  w0_shape
  exact fires_tcSt_col (a := $a) (rg $r) (by decide) (by rw [hpc]; decide) hf))

set_option hygiene false in
/-- A site's barrier 9 of 128 threads, id and count from registers `a` and `b` (`hp` gives the
block's size). -/
macro "w0_bar9 " pc:num a:num b:num : tactic => `(tactic| (
  w0_shape
  have h := V5.site_bar_sync_n (mla_code% $pc) (mla_code% $pc)
    (readWord32 (rg $a)) (by decide) (readWord32 (rg $b)) (by decide) hf
  have hid : (truncBits 32 (Word.i32 9)).toNat = 9 := by decide
  have hcount : (truncBits 32 (Word.i32 128)).toNat = 128 := by decide
  simpa only [hid, hcount, hp.block, Nat.reduceEqDiff, false_or, ↓reduceIte]
    using congrArg Event.kind h.1))

set_option hygiene false in
/-- A site's election with the full mask in register `r`. -/
macro "w0_elect " pc:num r:num : tactic => `(tactic| (
  w0_shape
  have hm := V5.Core.electMember_full (Nat.mod_lt (g % L.block) (by decide))
  obtain ⟨inst, ld, he, -⟩ := V5.site_elect (mla_code% $pc) (mla_code% $pc)
    (readWord32 (rg $r)) hm hf
  exact .inl ⟨inst, ld, congrArg Event.kind he⟩))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's named-barrier events by site

A barrier event of a warpgroup-0 state (`evK_bar`) is barrier 9 of 128 threads at one of the
eight `wg0_sync` pcs, the warp pair's barrier `barW w` of 64 threads at pc 475, or barrier 12 at
pc 1835, whose count register holds the CTA's size and so carries no count. For the warp word the
pair's barrier is `10 + warp % 2` (`barW_warp`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **The barrier events of the sites.** -/
theorem evK_bar {w : BitVec 64} {d : D} {e : Event} (hu : ∀ f, e.kind ≠ .ub f)
    (hev : EvK P L g w d e) (hb : Execution.isBar e = true) :
    (d.site.pc ∈ [256, 569, 1154, 1156, 1342, 1502, 1659, 1817] ∧
        e.kind = .bar 9 (some 128) .sync) ∨
      (d.site.pc = 475 ∧ e.kind = .bar (barW w).toNat (some 64) .sync) ∨
      (d.site.pc = 1835 ∧ e.kind = .bar 12 none .sync) := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, k⟩ := e
  simp only at hu ⊢
  cases s
  case obar c =>
    simp only [EvK] at hev
    subst hev
    fin_cases c <;> simp [Site.pc]
  all_goals
    simp only [EvK, GWrAt, RdAt, WrAt, GenWrAt, NcEv, TcLdEv, TcStEv, PollEv, ArrEv] at hev
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;> simp_all [Execution.isBar, Site.pc]

/-- The warp pair's barrier of the launch's warp word is `10 + warp % 2`. -/
theorem barW_warp (hp : Pre P L m) : (barW (warpW L g)).toNat = 10 + MbarRow.warp L g % 2 := by
  have hw : MbarRow.warp L g = warpOf L g := by
    simp only [MbarRow.warp, warpOf, tidOf_x_eq hp, tidOf_eq hp]
  have hl := warpOf_lt hp (g := g)
  rw [hw, show warpW L g = BitVec.ofNat 64 (warpOf L g) from rfl]
  generalize warpOf L g = n at hl ⊢
  interval_cases n <;> decide

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's ledger classes

The definitions of `Wg0/Ledger.lean`, apart from its step facts (a glued machine's classes import
only these). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof

noncomputable section

/-- The event classes of the ledger. -/
inductive Cnt where
  /-- mbarrier arrivals on an object. -/
  | arrive (l : Loc)
  /-- Polls of an object (successful or not). -/
  | wait (l : Loc)
  /-- Successful polls of an object. -/
  | acq (l : Loc)
  /-- Named-barrier events on an id. -/
  | bar (id : Nat)
  /-- Tensor Memory loads. -/
  | tcLd
  /-- Tensor Memory stores. -/
  | tcSt
  /-- TMA tensor stores. -/
  | tensorStore
  /-- Bulk-group commits. -/
  | commit
  /-- Undefined behaviour. -/
  | ub
  deriving DecidableEq, Repr

/-- An event at a pc of the role's code (pcs 103–1841; the shared `ret` is no class's). -/
@[expose]
def inRole (e : Event) : Bool := decide (103 ≤ e.pc ∧ e.pc ≤ 1841)

/-- The class of an event's kind, if any (a wait is also in `wait`: see `cls`). -/
@[expose]
def kindOf (e : Event) : Option Cnt :=
  match e.kind with
  | .arrive m .. => some (.arrive m)
  | .wait m _ true .. => some (.acq m)
  | .bar i .. => some (.bar i)
  | .tc (.ld ..) => some .tcLd
  | .tc (.st ..) => some .tcSt
  | .tensorStore .. => some .tensorStore
  | .bulkCommit => some .commit
  | .ub _ => some .ub
  | _ => none

/-- The object an event polls, if it is a poll. -/
@[expose]
def waitOf (e : Event) : Option Loc :=
  match e.kind with
  | .wait m .. => some m
  | _ => none

/-- **The classes of an event**: its kind class or its poll's object, at a pc of the role. -/
@[expose]
def cls : Cnt → Event → Bool
  | .wait l, e => inRole e && decide (waitOf e = some l)
  | c, e => inRole e && decide (kindOf e = some c)

/-- An event outside the role's pcs is in no class. -/
theorem cls_of_not_inRole {e : Event} (h : inRole e = false) (c : Cnt) : cls c e = false := by
  cases c <;> simp [cls, h]


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's paired Tensor Memory operations

`TmemAt w d t`: at state `d` of the machine of warp word `w`, with `t` paired Tensor Memory
operations (`Tmem.Pair.isTmemOp`) among the thread's events before it. Warp 0 (`w = 0`) comes
with the startup's two (allocation, relinquishment), makes its third at the deallocation (pc
1840) and returns after it; the other warps make none. Only the end of the warpgroup (`finish`)
leads to the deallocation or the return (`succ_end`), and only the deallocation's event is a
paired operation (`tmemOp_site`). `tmemAt_step`: a step without undefined behaviour keeps it at
the count bumped by its event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- **Warpgroup 0's count of paired Tensor Memory operations.** -/
@[expose]
def TmemAt (w : BitVec 64) (d : D) (t : Nat) : Prop :=
  if d.site = .dealloc then scmpi .ne .b w 0 = false ∧ t = 2
  else if d.site = .exit then t = if scmpi .ne .b w 0 then 0 else 3
  else t = if scmpi .ne .b w 0 then 0 else 2

/-- A site before the end: neither the deallocation nor the return. -/
abbrev Mid (s : Site) : Prop := s ≠ .dealloc ∧ s ≠ .exit

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

private theorem afterA_mid (d : D) : Mid (afterA P d).site := by
  unfold afterA; split_ifs <;> constructor <;> simp

private theorem afterSink_mid (d : D) :
    Mid (afterSink P L g w d).site ∨ afterSink P L g w d = finish w d := by
  unfold afterSink
  split_ifs
  · exact .inr rfl
  · exact .inl (afterA_mid _)
  · exact .inl ⟨by simp, by simp⟩

private theorem afterSmr_mid (d : D) :
    Mid (afterSmr P L g w d).site ∨ afterSmr P L g w d = finish w d := by
  unfold afterSmr
  split_ifs
  · exact afterSink_mid _
  · exact .inl ⟨by simp, by simp⟩

private theorem nextChunk_mid (k : Fin 4) (d : D) : Mid (nextChunk k d).site := by
  unfold nextChunk; fin_cases k <;> constructor <;> simp

private theorem afterObar_mid (k : Fin 4) (d : D) : Mid (afterObar w k d).site := by
  unfold afterObar; split_ifs
  · exact nextChunk_mid k d
  · constructor <;> simp

private theorem afterEld_mid (d : D) : Mid (afterEld L g d).site := by
  unfold afterEld; split_ifs <;> constructor <;> simp

private theorem loopEntry_mid (d : D) : Mid (loopEntry d).site := by
  unfold loopEntry; split_ifs <;> constructor <;> simp

private theorem afterOst_mid (d : D) : Mid (afterOst d) := by
  unfold afterOst; split_ifs <;> constructor <;> simp

private theorem getD_mid {l : List Site} {i : Nat} {s : Site} (hl : ∀ x ∈ l, Mid x) (hs : Mid s) :
    Mid (l.getD i s) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact hs
  | some x => exact hl x (List.mem_of_getElem? h)

private theorem elemNext_mid {d : D} {n : Nat} {s : Site} (hd : Mid d.site) (hs : Mid s) :
    Mid (elemNext d n s).site := by
  unfold elemNext; split_ifs
  · exact hd
  · exact hs

private theorem dataRd_eq {e : Event} {x d' : D} (h : dataRd e x = some (some d')) : d' = x := by
  unfold dataRd at h
  split at h <;> first | exact (Option.some.inj (Option.some.inj h)).symm | cases h

private theorem ncWord_eq {e : Event} {f : BitVec 64 → D} {d' : D}
    (h : ncWord e f = some (some d')) : ∃ x, d' = f x := by
  unfold ncWord at h; split at h
  · split at h
    · exact ⟨_, (Option.some.inj (Option.some.inj h)).symm⟩
    · cases h
    · cases h
  · cases h

private theorem poll_eq {e : Event} {d d' : D} {s : Site} (h : poll e d s = some (some d')) :
    d' = d ∨ d' = { d with site := s } := by
  unfold poll at h; split at h
  · obtain rfl := Option.some.inj (Option.some.inj h)
    split
    · exact .inr rfl
    · exact .inl rfl
  · cases h

private theorem tcLoad_eq {e : Event} {d d' : D} {s : Site} (h : tcLoad e d s = some (some d')) :
    d' = { d with site := s } := by
  unfold tcLoad at h; split at h
  · exact (Option.some.inj (Option.some.inj h)).symm
  · cases h

/-- **Only the end of the warpgroup leads to the deallocation or the return.** -/
theorem succ_end {d d' : D} {e : Event} (hn : succ P L g w d e = some (some d'))
    (hd : d.site ≠ .dealloc) : Mid d'.site ∨ d' = finish w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s
  case dealloc => exact absurd rfl hd
  case exit => simp [succ] at hn
  case sink => obtain rfl := dataRd_eq hn; exact afterSink_mid _
  case vm | mld => obtain rfl := dataRd_eq hn; exact .inl ⟨by simp, by simp⟩
  case eld => obtain rfl := dataRd_eq hn; exact .inl (afterEld_mid _)
  case lenA => obtain ⟨x, rfl⟩ := ncWord_eq hn; exact .inl (afterA_mid _)
  case lenB => obtain ⟨x, rfl⟩ := ncWord_eq hn; exact .inl ⟨by simp, by simp⟩
  case wv | wq | wsv => rcases poll_eq hn with rfl | rfl <;> exact .inl ⟨by simp, by simp⟩
  case sld a k =>
    fin_cases k <;> simp only [succ] at hn <;> obtain rfl := tcLoad_eq hn <;>
      exact .inl ⟨by simp, by simp⟩
  case rld c | old c => obtain rfl := tcLoad_eq hn; exact .inl ⟨by simp, by simp⟩
  case pld k =>
    simp only [succ] at hn
    split at hn
    · split at hn <;> obtain rfl := Option.some.inj (Option.some.inj hn)
      · exact .inl ⟨by simp, by simp⟩
      · exact .inl (getD_mid (by decide) (by decide))
    · cases hn
  case vote =>
    simp only [succ] at hn
    split at hn
    · obtain rfl := Option.some.inj (Option.some.inj hn); exact .inl ⟨by simp, by simp⟩
    · cases hn
  case oel k =>
    simp only [succ] at hn
    split at hn
    · obtain rfl := Option.some.inj (Option.some.inj hn)
      split
      · exact .inl ⟨by simp, by simp⟩
      · exact .inl (nextChunk_mid _ _)
    · cases hn
  case arrS =>
    simp only [succ] at hn
    split at hn <;> obtain rfl := Option.some.inj (Option.some.inj hn) <;>
      exact .inl ⟨by simp, by simp⟩
  all_goals simp only [succ, Option.some.injEq] at hn
  all_goals subst hn
  case smr => exact afterSmr_mid _
  case arrL => exact .inl (loopEntry_mid _)
  case pst k => exact .inl (getD_mid (by decide) (by decide))
  case ost k => exact .inl (elemNext_mid ⟨by simp, by simp⟩ (getD_mid (by decide) (afterOst_mid _)))
  case rstw k => exact .inl (getD_mid (by decide) (by decide))
  case ost2 c k =>
    exact .inl (elemNext_mid ⟨by simp, by simp⟩ (getD_mid (by simp [Mid]) ⟨by simp, by simp⟩))
  case obar k => exact .inl (afterObar_mid _ _)
  case otma k => exact .inl (nextChunk_mid _ _)
  case ebar => exact .inr rfl
  all_goals exact .inl ⟨by simp, by simp⟩

/-- **Only the deallocation's event is a paired operation.** -/
theorem tmemOp_site {d : D} {e : Event} (hev : Ev P L g w d e) (h : Tmem.Pair.isTmemOp e = true) :
    d.site = .dealloc := by
  obtain ⟨pc, kd⟩ := e
  obtain ⟨grp, dst, act, rfl⟩ : ∃ grp dst act, kd = .tc (.resource grp dst act) := by
    cases kd <;> simp [Tmem.Pair.isTmemOp] at h
    rename_i c
    cases c <;> simp at h
    exact ⟨_, _, _, rfl⟩
  obtain ⟨-, hE⟩ := hev
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s <;> simp [EvK, TcLdEv, TcStEv, GWrAt, RdAt, WrAt, GenWrAt, NcEv, PollEv, ArrEv] at hE ⊢

/-- **The count is kept by every step without undefined behaviour.** -/
theorem tmemAt_step {d d' : D} {e : Event} {t : Nat} (hT : TmemAt w d t) (hev : Ev P L g w d e)
    (hn : succ P L g w d e = some (some d')) (hub : ∀ f, e.kind ≠ .ub f) :
    TmemAt w d' (t + if Tmem.Pair.isTmemOp e then 1 else 0) := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  by_cases hd : s = .dealloc
  · subst hd
    have hk : Tmem.Pair.isTmemOp e = true := by
      obtain ⟨-, hE⟩ := hev
      rcases hE with hk | ⟨f, hk⟩
      · simp [Tmem.Pair.isTmemOp, hk]
      · exact absurd hk (hub f)
    simp only [succ, Option.some.injEq] at hn
    subst hn
    obtain ⟨hc, rfl⟩ := hT
    simp [TmemAt, hk, hc]
  · have hk : Tmem.Pair.isTmemOp e = false := by
      cases h : Tmem.Pair.isTmemOp e
      · rfl
      · exact absurd (tmemOp_site hev h) hd
    have hx : s ≠ .exit := by
      rintro rfl
      simp [succ] at hn
    simp only [TmemAt, hd, hx, ↓reduceIte, hk, Bool.false_eq_true, Nat.add_zero] at hT ⊢
    rcases succ_end hn hd with ⟨h1, h2⟩ | rfl
    · simp [h1, h2, hT]
    · unfold finish
      cases hc : scmpi .ne .b w 0 <;> simp [hT, hc]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's shared address words as workspace offsets

The address words of the shape table's shared accesses (`Ev.lean`) name, for a thread of the
warpgroup (`tidOf L g < 128`; `t` its index, `w = t / 32` its warp, `t % 32` its lane), the
workspace bytes (`wsLoc`) at these offsets:

* `r13_loc`: the row-maximum and row-sum store, `221184 + 4 t`;
* `r14_loc`: the other warp pair's row, `221184 + (4 t ^^^ 256)`;
* `r17_loc`: the peer read `k`, `204800 + 4096 w + 16 (t % 32) + 512 k`;
* `pst_loc`: the peer store `k`, `204800 + 4096 (w ^^^ 2) + 16 (t % 32) + 512 k`;
* `r16_loc`: the P store `k`, `204800 + 4096 (w / 2) + 512 (w % 2) + 16 (t % 32) + 1024 k`;
* `vm_loc`: the valid-mask word of slot `v`, `221696 + 8 v + 4 (w / 2)`;
* `otma_loc`: output chunk `c`'s TMA source, `65536 + 16384 w + wg0OutOff c`.

The shared base is below `2 ^ 32 - 222952` (`sharedBase_lt`), so no sum wraps. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem lor512 {x : Nat} (hx : x < 512) : x ||| 512 = x + 512 := by
  rw [Nat.or_comm, Nat.add_comm]
  simpa using (Nat.two_pow_add_eq_or_of_lt (i := 9) hx 1).symm

theorem lor4096 {x : Nat} (hx : x < 4096) : 4096 ||| x = 4096 + x := by
  simpa using (Nat.two_pow_add_eq_or_of_lt (i := 12) hx 1).symm

/-- The warp of a thread of the warpgroup, by cases. -/
theorem warp_cases {t : Nat} (ht : t < 128) :
    t / 32 = 0 ∨ t / 32 = 1 ∨ t / 32 = 2 ∨ t / 32 = 3 := by
  omega

theorem r13_loc (hp : Pre P L m) (ht : tidOf L g < 128) :
    smLoc L g (r13W L g) 221184 = wsLoc L (g / L.block) (221184 + 4 * tidOf L g) := by
  have hS := sharedBase_lt hp
  simp only [smLoc, wsLoc, Loc.mk.injEq, true_and]
  simp only [r13W, r5W, tw, sbw, add32, shl, andi, r32, i32, truncBits]
  address_arith [land127]
  omega

private theorem xor_mod_word (x y : Nat) :
    (x ^^^ y) % 18446744073709551616 = x % 18446744073709551616 ^^^ y % 18446744073709551616 :=
  Nat.xor_mod_two_pow (a := x) (b := y) (n := 64)

theorem r14_loc (hp : Pre P L m) (ht : tidOf L g < 128) :
    smLoc L g (r14W L g) 221184 = wsLoc L (g / L.block) (221184 + (4 * tidOf L g ^^^ 256)) := by
  have hS := sharedBase_lt hp
  have hx : 4 * tidOf L g ^^^ 256 < 512 := Nat.xor_lt_two_pow (n := 9) (by omega) (by omega)
  simp only [smLoc, wsLoc, Loc.mk.injEq, true_and]
  simp only [r14W, r5W, tw, sbw, add32, xor32, shl, andi, r32, i32, truncBits]
  address_arith [land127, V5.Arith.ofNat_xor, xor_mod_word]
  have e : tidOf L g % 4294967296 % 128 % 4294967296 * 4 % 4294967296 = 4 * tidOf L g := by
    omega
  rw [e]
  omega

theorem r17_loc (hp : Pre P L m) (ht : tidOf L g < 128) {k : Nat} (hk : k < 8) :
    smLoc L g (r17W L g (warpW L g)) (204800 + 512 * (k : Int)) = wsLoc L (g / L.block)
      (204800 + 4096 * (tidOf L g / 32) + 16 * (tidOf L g % 32) + 512 * k) := by
  have hS := sharedBase_lt hp
  simp only [smLoc, wsLoc, Loc.mk.injEq, true_and]
  simp only [r17W, r8W, warpW, warpOf, tw, sbw, add32, shl, andi, r32, i32, truncBits]
  address_arith
  omega

theorem pst_loc (hp : Pre P L m) (ht : tidOf L g < 128) (k : Fin 8) :
    smLoc L g (pstW L g (warpW L g) k) 0 = wsLoc L (g / L.block)
      (204800 + 4096 * (tidOf L g / 32 ^^^ 2) + 16 * (tidOf L g % 32) + 512 * k.val) := by
  have hS := sharedBase_lt hp
  have hk := k.isLt
  simp only [smLoc, wsLoc, Loc.mk.injEq, true_and]
  simp only [pstW, r507W, r8W, warpW, warpOf, tw, sbw, addi, add32, xor32, shl, andi, r32,
    i32, truncBits]
  address_arith [V5.Arith.ofNat_xor, xor_mod_word]
  rcases warp_cases ht with h | h | h | h <;>
  simp only [h, Nat.reduceMod, Nat.reduceMul, Nat.reduceXor] <;> omega

theorem r16_loc (hp : Pre P L m) (ht : tidOf L g < 128) {k : Nat} (hk : k < 4) :
    smLoc L g (r16W L g (warpW L g)) (204800 + 1024 * (k : Int)) = wsLoc L (g / L.block)
      (204800 + 4096 * (tidOf L g / 32 / 2) + 512 * (tidOf L g / 32 % 2) +
        16 * (tidOf L g % 32) + 1024 * k) := by
  have hS := sharedBase_lt hp
  simp only [smLoc, wsLoc, Loc.mk.injEq, true_and]
  simp only [r16W, r8W, warpW, warpOf, tw, sbw, add32, or32, shl, shru, andi, r32, i32,
    truncBits]
  address_arith
  have hl : tidOf L g % 4294967296 % 32 % 4294967296 * 16 % 4294967296 =
      16 * (tidOf L g % 32) := by omega
  rw [hl]
  have hl2 : 16 * (tidOf L g % 32) % 4294967296 = 16 * (tidOf L g % 32) := by omega
  have h5 : 16 * (tidOf L g % 32) < 512 := by omega
  rcases warp_cases ht with h | h | h | h <;>
  simp only [h, Nat.reduceMod, Nat.reduceMul, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceAnd,
    Nat.or_zero, Nat.zero_or, hl2, lor512 h5] <;>
  (try simp (disch := omega) only [lor4096]) <;> omega

/-- The pair test of `%r18` for each warp. -/
theorem pair_test : scmpi .gt .s (BitVec.ofNat 64 0) 1 = false ∧
    scmpi .gt .s (BitVec.ofNat 64 1) 1 = false ∧ scmpi .gt .s (BitVec.ofNat 64 2) 1 = true ∧
    scmpi .gt .s (BitVec.ofNat 64 3) 1 = true := by
  decide +kernel

theorem vm_loc (hp : Pre P L m) (ht : tidOf L g < 128) {d : D} {v : Nat} (hv : d.vs = W v)
    (hv4 : v < 4) :
    smLoc L g (add32 (r19W L d) (r18W (warpW L g))) 221696 =
      wsLoc L (g / L.block) (221696 + 8 * v + 4 * (tidOf L g / 32 / 2)) := by
  have hS := sharedBase_lt hp
  obtain ⟨c0, c1, c2, c3⟩ := pair_test
  simp only [smLoc, wsLoc, Loc.mk.injEq, true_and]
  simp only [r19W, r18W, hv, W, warpW, warpOf, sbw]
  rcases warp_cases ht with h | h | h | h <;>
  simp only [h, c0, c1, c2, c3, sel, Bool.false_eq_true, ↓reduceIte, add32, shl, r32, i32,
    truncBits] <;> address_arith <;> omega

/-- Output chunk `c`'s TMA source: `65536 + 16384 w` plus the chunk's offset. -/
theorem otma_loc (hp : Pre P L m) (ht : tidOf L g < 128) (c : Fin 4) :
    smLoc L g (otmaW L (warpW L g) c) 0 =
      wsLoc L (g / L.block) (65536 + 16384 * (tidOf L g / 32) + MemRow.wg0OutOff c.val) := by
  have hS := sharedBase_lt hp
  simp only [smLoc, wsLoc, Loc.mk.injEq, true_and]
  fin_cases c <;>
  simp only [otmaW, otmaOff, MemRow.wg0OutOff, r25W, warpW, warpOf, sbw, addi, add32, shl, r32,
    i32, truncBits, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] <;>
  address_arith <;> omega

/-- The staging row's byte offset of a thread of the warpgroup: its quadrant and its row. -/
theorem stQuad_eq (ht : tidOf L g < 128) :
    (stQuad L g).toNat = 16384 * (tidOf L g / 64) + 128 * (tidOf L g % 64) := by
  have key : ∀ t < 128, (mulWide .u (or32 (andi (shl (BitVec.ofNat 64 t) 6) 4032)
      (andi (shl (BitVec.ofNat 64 t) 7) 8192)) 2).toNat = 16384 * (t / 64) + 128 * (t % 64) := by
    decide +kernel
  exact key _ ht

theorem land112 (x : Nat) : x &&& 112 = 16 * (x % 128 / 16 % 8) := by
  have h1 : x &&& 112 = x % 128 &&& 112 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow _ 7]
    by_cases hi : i < 7
    · simp [hi]
    · have : (112 : Nat).testBit i = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (by decide : 112 < 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  have key : ∀ y < 128, y &&& 112 = 16 * (y / 16 % 8) := by decide
  rw [h1, key _ (Nat.mod_lt _ (by decide))]

private theorem xor_add_of_aligned {x y : Nat} (bits : Nat)
    (hx : x % 2 ^ bits = 0) (hy : y < 2 ^ bits) : x ^^^ y = x + y := by
  have hhigh : x = 2 ^ bits * (x / 2 ^ bits) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)).symm
  have hor : x + y = x ||| y := by
    conv => lhs; rw [hhigh]
    conv => rhs; lhs; rw [hhigh]
    exact Nat.two_pow_add_eq_or_of_lt hy _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [hor, Nat.testBit_xor, Nat.testBit_or]
  by_cases hi : i < bits
  · have h := Nat.testBit_mod_two_pow x bits i
    rw [hx, Nat.zero_testBit] at h
    simp only [hi, decide_true, Bool.true_and] at h
    simp [← h]
  · have h : y.testBit i = false :=
      Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h]

/-- **The staging pointer's byte**: chunk `k` of the thread's staging row at its swizzled place,
the row's three low bits xored into the chunk index (SW128). -/
theorem stW_eq (hp : Pre P L m) (ht : tidOf L g < 128) {k : Nat} (hk : k < 8) :
    stW L g k = L.sharedBase + (65536 + 16384 * (tidOf L g / 64) + 128 * (tidOf L g % 64) +
      16 * (k ^^^ tidOf L g % 8)) := by
  have hS : L.sharedBase % 1024 = 0 := by rw [hp.sharedBase]; exact hp.sharedAlignment
  have hk16 : 16 * k < 2 ^ 7 := by omega
  unfold stW Control.stM stP
  rw [stQuad_eq ht, land112]
  generalize tidOf L g = t at ht ⊢
  have hm : (L.sharedBase + (16384 * (t / 64) + 128 * (t % 64)) + (65536 + 16 * k)) / 8 % 128 /
      16 % 8 = t % 8 := by omega
  rw [hm]
  have hB : (L.sharedBase + 65536 + 16384 * (t / 64) + 128 * (t % 64)) % 2 ^ 7 = 0 := by omega
  have hx : 16 * (t % 8) ^^^ 16 * k = 16 * (k ^^^ t % 8) := by
    have key : ∀ a < 8, ∀ b < 8, 16 * a ^^^ 16 * b = 16 * (b ^^^ a) := by decide
    exact key _ (Nat.mod_lt _ (by decide)) _ hk
  have hlt : 16 * (t % 8) ^^^ 16 * k < 2 ^ 7 :=
    Nat.xor_lt_two_pow (by omega) hk16
  rw [show L.sharedBase + (16384 * (t / 64) + 128 * (t % 64)) + (65536 + 16 * k) =
    (L.sharedBase + 65536 + 16384 * (t / 64) + 128 * (t % 64)) ^^^ 16 * k by
      rw [xor_add_of_aligned 7 hB hk16]; omega]
  rw [← Nat.xor_assoc, Nat.xor_comm (16 * (t % 8)), Nat.xor_assoc,
    xor_add_of_aligned 7 hB hlt, hx]
  omega

/-- **The LSE address** (`%rd585`): row `64 (s_q ctaid.y + ctaid.x) + t` of the LSE output, as a
64-bit word. -/
theorem lseAddr_eq (hp : Pre P L m) :
    lseAddr P L g = W (P.lseBase + 4 * ((ctaidY L g * P.s_q + ctaidX L g) * 64 +
      tidOf L g % 128)) := by
  have hs := hp.strideRange
  have hr := hp.tensorRange.2.2
  have h1 := hp.sqPos
  have h2 := hp.bPos
  obtain ⟨hx, hy⟩ := ctaid_lt hp g
  have hb := hp.bLt
  have ht := tidOf_lt hp g
  have hl : P.lseBase < 2 ^ 64 := by
    have : 0 < lseBytes P := by unfold lseBytes; positivity
    omega
  have e1 : pw (P.s_q * 64) = W (P.s_q * 64) := by
    simp only [pw, leNat_eq, pow_zero, Nat.div_one]; congr 1; omega
  have e2 : pw 64 = W 64 := by simp only [pw, leNat_eq, pow_zero, Nat.div_one]; rfl
  have e3 : pw8 P.lseBase = W P.lseBase := by
    simp only [pw8, leNat_eq, pow_zero, Nat.div_one]; congr 1; omega
  have e4 : r5W L g = W (tidOf L g % 128) := andi_W_low (k := 7) ht (by decide)
  have e5 : r64 (W P.lseBase) = W P.lseBase := by
    apply BitVec.eq_of_toNat_eq; simp only [r64, truncBits, W, BitVec.toNat_ofNat]; omega
  have e6 : zext (W (tidOf L g % 128)) = W (tidOf L g % 128) := by
    apply BitVec.eq_of_toNat_eq; simp only [zext, r32, truncBits, W, BitVec.toNat_ofNat]; omega
  unfold lseAddr lseIdx lseRow lseBlk
  rw [e1, e2, e3, e4, e5, e6, show r2W L g = W (ctaidY L g) from rfl,
    show BitVec.ofNat 64 (ctaidX L g) = W (ctaidX L g) from rfl,
    mulWideR_s_W (by omega) (by omega), mulWideR_s_W (by omega) (by omega), add64_W, add64_W,
    shl64_2_W, add64_W]
  congr 1
  ring

/-- A memory event is no undefined behaviour. -/
theorem memEvent_noUb {e : Event} (hm : MemRow.MemEvent e) (f : Fault) : e.kind ≠ .ub f := by
  intro hf
  rcases hm with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [hf] at h <;> cases h

theorem wsLoc_at (c o j : Nat) : (wsLoc L c o).at j = wsLoc L c (o + j) := by
  simp only [wsLoc, Loc.at, Nat.add_assoc]

/-- **A read of the table at a word naming a workspace offset** is the read of its element. -/
theorem rdAt_ws {x : BitVec 64} {off : Int} {n j c o : Nat} {e : Event}
    (hm : MemRow.MemEvent e) (h : RdAt L g x off n j e) (hx : smLoc L g x off = wsLoc L c o) :
    ∃ a bs, e.kind = .rd a bs ∧ MemRow.WsAcc L c (o + n * j) n a := by
  rcases h with ⟨a, bs, hk, hl, hs⟩ | ⟨f, hf⟩
  · change a.loc = (smLoc L g x off).at (n * j) at hl
    exact ⟨a, bs, hk, by rw [hl, hx, wsLoc_at], hs⟩
  · exact absurd hf (memEvent_noUb hm f)

/-- **A write of the table at a word naming a workspace offset** is the write of its element. -/
theorem wrAt_ws {x : BitVec 64} {off : Int} {n j c o : Nat} {e : Event}
    (hm : MemRow.MemEvent e) (h : WrAt L g x off n j e) (hx : smLoc L g x off = wsLoc L c o) :
    ∃ a bs, e.kind = .wr a bs ∧ MemRow.WsAcc L c (o + n * j) n a := by
  rcases h with ⟨a, bs, hk, hl, hs⟩ | ⟨f, hf⟩
  · change a.loc = (smLoc L g x off).at (n * j) at hl
    exact ⟨a, bs, hk, by rw [hl, hx, wsLoc_at], hs⟩
  · exact absurd hf (memEvent_noUb hm f)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's reference invariant

The role's mbarrier events follow one fixed order: the arrival on the last-store barrier (pc 200),
then per block `r` the successful poll of the valid-mask slot `r % 4` (264), the successful poll
of the QK slot `r % 2` (272), the arrival freeing the valid-mask slot `r % 4` (571) and the
arrival on the softmax-ready slot `r % 2` (1122); after the `R` blocks the successful poll of the
SV slot `(R - 1) % 2` (1184). Every CTA is inside the batch (`batch_in`, `Lib/Rounds.lean`): no
lane ends at the sink.

The ledger's counts of the mbarrier classes (`Cnt.acq l`, `Cnt.arrive l`) at a state are the
counts of that order up to the state's place (`Counts`): its region (`Site.reg`: set-up, block
loop, epilogue, end) and its place in a block or in the epilogue (`Site.idx`). Every object is a
parameter (`Objs`): the counts are sums of indicators `ind (l = O.x j)` times uses of a ring slot
(`ringUses`), so a step on one object never compares two concrete locations.

In the block loop the state's words are block `r`'s (`LoopOk`): the block number `bi = r + 1`, the
negative counter `cnt = r + 1 - R` modulo `2 ^ 32` (`R`: the blocks the two lengths give,
`rounds`), the valid-mask ring's slot `r % 4` and parity `r / 4 % 2`, the score ring's slot
`r % 2` and parity `r / 2 % 2`. In the epilogue the score ring's words are those of the last block
(`EpiOk`). The launch facts (`LaunchOk`): a length load's pointer is set, and the length words
loaded are the launch's (`lenWA`, `lenWB`), so the block count is the CTA's `blocksOf`. The
vote's result (`vt`) only selects the rescale arm, whose events are in no class `Ref` states.
Before undefined behaviour (the class `ub`) the counts are those of the state's
place (`Ref`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-! ### The objects -/

/-- A ring slot's word: the shared base plus eight bytes per slot `v`, plus `c`. -/
abbrev slotW (L : Launch) (v : BitVec 64) (c : Int) : BitVec 64 := addi (add32 (sbw L) (shl v 3)) c

section
variable (L : Launch) (g : Nat)

@[expose, irreducible] def lastL : Loc := smLoc L g (arrW L) 0
@[expose, irreducible] def vReadyL (j : Nat) : Loc := smLoc L g (slotW L (W j) 222840) 0
@[expose, irreducible] def vFreeL (j : Nat) : Loc := smLoc L g (slotW L (W j) 222872) 0
@[expose, irreducible] def qkL (j : Nat) : Loc := smLoc L g (slotW L (W j) 222904) 0
@[expose, irreducible] def soL (j : Nat) : Loc := smLoc L g (slotW L (W j) 222920) 0
@[expose, irreducible] def svL (j : Nat) : Loc := smLoc L g (slotW L (W j) 222936) 0
end

/-- The role's objects as parameters of the counts. -/
structure Objs where
  last : Loc
  vReady : Nat → Loc
  vFree : Nat → Loc
  qk : Nat → Loc
  so : Nat → Loc
  sv : Nat → Loc

/-- The launch's objects. -/
@[expose]
def objs (L : Launch) (g : Nat) : Objs :=
  ⟨lastL L g, vReadyL L g, vFreeL L g, qkL L g, soL L g, svL L g⟩

/-! ### The counts -/

/-- `1` when `p` holds. -/
abbrev ind (p : Prop) [Decidable p] : Nat := if p then 1 else 0

/-- The uses of slot `j` of an `S`-slot ring before block `r` at place `i`, the block's use being
at place `k`. -/
@[expose]
def use (S j r i k : Nat) : Nat := ringUses S j r + ind (r % S = j ∧ k ≤ i)

section
variable (O : Objs)

/-- The successful polls of `l` before place `i` of block `r` (`sv`: the SV slot polled). -/
@[expose]
def acqCnt (r i : Nat) (sv : Option Nat) (l : Loc) : Nat :=
  ind (l = O.vReady 0) * use 4 0 r i 1 + ind (l = O.vReady 1) * use 4 1 r i 1 +
    ind (l = O.vReady 2) * use 4 2 r i 1 + ind (l = O.vReady 3) * use 4 3 r i 1 +
    ind (l = O.qk 0) * use 2 0 r i 2 + ind (l = O.qk 1) * use 2 1 r i 2 +
    match sv with | some j => ind (l = O.sv j) | none => 0

/-- The arrivals on `l` before place `i` of block `r` (`a`: after the last-store arrival). -/
@[expose]
def arrCnt (a : Bool) (r i : Nat) (l : Loc) : Nat :=
  (if a then ind (l = O.last) else 0) +
    ind (l = O.vFree 0) * use 4 0 r i 3 + ind (l = O.vFree 1) * use 4 1 r i 3 +
    ind (l = O.vFree 2) * use 4 2 r i 3 + ind (l = O.vFree 3) * use 4 3 r i 3 +
    ind (l = O.so 0) * ringUses 2 0 r + ind (l = O.so 1) * ringUses 2 1 r

/-- **The counts at a place.** -/
@[expose]
def Counts (n : Cnt → Nat) (a : Bool) (r i : Nat) (sv : Option Nat) : Prop :=
  (∀ l, n (.acq l) = acqCnt O r i sv l) ∧ ∀ l, n (.arrive l) = arrCnt O a r i l
end

/-! ### Places -/

/-- The regions of the role. -/
inductive Reg where
  | setup | loop | epi | fin
  deriving DecidableEq

/-- The region of a site. -/
@[expose]
def Site.reg : Site → Reg
  | .smr | .sink | .lenA | .lenB | .bwait | .arrL => .setup
  | .ebar0 | .est | .ebar1 | .eld | .lse | .wsv | .efa | .old _ | .oldw _ | .ost2 _ _ | .ofpx _
  | .obar _ | .oel _ | .otma _ | .commit | .ebar => .epi
  | .dealloc | .exit => .fin
  | _ => .loop

/-- The place of a site in a block (the block's mbarrier events before it), or in the epilogue
(after the SV poll). -/
@[expose]
def Site.idx : Site → Nat
  | .wq => 1
  | .tcfa | .sld _ _ | .sldw | .tcfb | .vm | .pst _ | .bar1 | .pld _ | .mst | .bar2 | .arrV => 2
  | .mld | .vote | .ost _ | .rsf | .rld _ | .rldw _ | .rst _ | .rstw _ | .rsfb | .fpx
  | .arrS => 3
  | .efa | .old _ | .oldw _ | .ost2 _ _ | .ofpx _ | .obar _ | .oel _ | .otma _ | .commit
  | .ebar => 1
  | _ => 0

/-- The words of a state that the invariant reads. -/
structure Words where
  l0 : BitVec 64
  l1 : BitVec 64
  cnt : BitVec 64
  bi : BitVec 64
  vs : BitVec 64
  pv : BitVec 64
  sl : BitVec 64
  ps : BitVec 64

@[expose]
def Control.D.words (d : D) : Words := ⟨d.l0, d.l1, d.cnt, d.bi, d.vs, d.pv, d.sl, d.ps⟩

/-- The blocks the two lengths give (none for a padded total below 64). -/
@[expose]
def rounds (l0 l1 : BitVec 64) : Nat :=
  if scmpi .lt .s (r15 l0 l1) 64 then 0 else (nblk l0 l1).toNat

/-- The words are block `r`'s. -/
@[expose]
def LoopOk (w : Words) (r : Nat) : Prop :=
  scmpi .lt .s (r15 w.l0 w.l1) 64 = false ∧ rounds w.l0 w.l1 < 2 ^ 26 ∧
    r < rounds w.l0 w.l1 ∧ w.bi = W (r + 1) ∧
    w.cnt = W ((2 ^ 32 + 1 + r - rounds w.l0 w.l1) % 2 ^ 32) ∧
    w.vs = W (r % 4) ∧ w.pv = W (r / 4 % 2) ∧ w.sl = W (r % 2) ∧ w.ps = W (r / 2 % 2)

/-- The score ring's words are the last block's. -/
@[expose]
def EpiOk (w : Words) : Prop :=
  w.sl = W ((rounds w.l0 w.l1 - 1) % 2) ∧ w.ps = W ((rounds w.l0 w.l1 - 1) / 2 % 2)

/-- The SV slot the epilogue polls. -/
@[expose]
def svSlot (w : Words) : Nat := (rounds w.l0 w.l1 - 1) % 2

/-- The place facts and counts of region `k`, place `i`, words `w`. -/
@[expose]
def RefAt (O : Objs) (k : Reg) (i : Nat) (w : Words) (n : Cnt → Nat) : Prop :=
  match k with
  | .setup => Counts O n false 0 0 none
  | .loop => ∃ r, LoopOk w r ∧ Counts O n true r i none
  | .epi => EpiOk w ∧
      Counts O n true (rounds w.l0 w.l1) 0 (if i = 1 then some (svSlot w) else none)
  | .fin => EpiOk w ∧ Counts O n true (rounds w.l0 w.l1) 0 (some (svSlot w))

/-- The role's place facts and counts at a state, before undefined behaviour. -/
@[expose]
def RefCore (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) : Prop :=
  RefAt (objs L g) d.site.reg d.site.idx d.words n

/-- How many of the two length words a site has loaded: none up to the first length load, the
first at the second length load, both after. -/
@[expose]
def Site.lens : Site → Nat
  | .smr | .sink | .lenA => 0
  | .lenB => 1
  | _ => 2

/-- **The launch facts of a state**: at a length load the length's pointer is set, and the length
words loaded are the launch's (`lenWA`, `lenWB` of the lane's CTA, `Lib/Rounds.lean`). -/
@[expose]
def LaunchOk (P : Params) (L : Launch) (g : Nat) (d : D) : Prop :=
  (d.site = .lenA → eqz64 (pw8 (P.topkLenBase.getD 0)) = false) ∧
    (d.site = .lenB → eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false) ∧
    (1 ≤ d.site.lens → d.l0 = lenWA P L (g / L.block)) ∧
    (2 ≤ d.site.lens → d.l1 = lenWB P L (g / L.block))

/-! ### Barrier ordinals -/

/-- The sites of the barrier events: barrier 9 (`bar0`, `bar2`, `ebar0`, `ebar1`, `obar c`), the
warp pair's barrier (`bar1`), barrier 12 (`ebar`). -/
@[expose]
def Site.isBar : Site → Bool
  | .bar0 | .bar1 | .bar2 | .ebar0 | .ebar1 | .obar _ | .ebar => true
  | _ => false

/-- The barrier events of a site's block (or of the epilogue) before it. -/
@[expose]
def Site.bidx : Site → Nat
  | .wv | .wq | .tcfa | .sld _ _ | .sldw | .tcfb | .vm | .pst _ | .bar1 => 1
  | .pld _ | .mst | .bar2 => 2
  | .arrV | .mld | .vote | .ost _ | .rsf | .rld _ | .rldw _ | .rst _ | .rstw _ | .rsfb | .fpx
  | .arrS => 3
  | .est | .ebar1 => 1
  | .eld | .lse | .wsv | .efa => 2
  | .old c | .oldw c | .ost2 c _ | .ofpx c | .obar c => 2 + c.val
  | .oel c | .otma c => 3 + c.val
  | .commit | .ebar => 6
  | .dealloc | .exit => 7
  | _ => 0

/-- **The barrier ordinal of a state**: the role's barrier events before it, three per block
(block `bi - 1`), then seven in the epilogue and the end after the `R` blocks. -/
@[expose]
def barOrd (d : D) : Nat :=
  (match d.site.reg with
    | .setup => 0
    | .loop => 3 * (d.bi.toNat - 1)
    | _ => 3 * rounds d.l0 d.l1) + d.site.bidx

/-- The role's barrier events counted by the ledger. -/
@[expose]
def barTot (n : Cnt → Nat) : Nat := n (.bar 9) + n (.bar 10) + n (.bar 11) + n (.bar 12)

/-- **The barrier facts of a state**: the role's barrier events are on barriers 9 to 12, as many
as the state's ordinal. -/
@[expose]
def BarOk (d : D) (n : Cnt → Nat) : Prop :=
  (∀ id, id ≠ 9 → id ≠ 10 → id ≠ 11 → id ≠ 12 → n (.bar id) = 0) ∧ barTot n = barOrd d

/-- **Warpgroup 0's reference invariant**: before undefined behaviour, the place facts and
counts, the launch facts and the barrier facts. -/
@[expose]
def Ref (P : Params) (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) : Prop :=
  n .ub = 0 → RefCore L g d n ∧ LaunchOk P L g d ∧ BarOk d n

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end
