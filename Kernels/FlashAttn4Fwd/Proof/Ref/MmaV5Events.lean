-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaDef
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Lemmas.Hw.Isa.Tmpl
import Lemmas.V5.Core.Tmpl
import Mathlib.Tactic.FinCases
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.Domain.Trace
public import Lemmas.Exec.Execution.EventFrameSource
public import Tactics.PccClose
public meta import Lean
public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5Common

public section

/-! # Event shapes of the MMA warp -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step Mma.V5

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ### The events of the sites -/

section Events
open PTX.V5.Domain
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- The shared-memory bounds the event lemmas use. -/
theorem sb_bounds (hpre : Pre P L mem0) :
    L.sharedBase + 328 < 2 ^ 32 ∧ L.sharedBase % 8 = 0 := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  omega

theorem kvPar_mod (L : Launch) (i u : Nat) : kvPar L i u % 2 = kvPar L i u := by
  simp [kvPar]

theorem pPar_mod (L : Launch) (i t : Nat) : pPar L i t % 2 = pPar L i t := by
  simp [pPar]

/-- An event that uses no mbarrier object is no poll, arrival, commit, copy or cancellation
request on any object. -/
theorem quiet_of_kind {e : Event} (h : ¬ PTX.PCC.ObjectKind e.kind) (m : Loc) :
    okPoll m e = false ∧ arrivesOn m e = false ∧ commitsTo m e = false ∧
      issuesTo m e = false ∧ clcIssuesTo m e = false := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [PTX.PCC.ObjectKind, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive,
    commitsTo, issuesTo, clcIssuesTo]
  rename_i tk
  cases tk <;> simp_all

/-- An election's mask is the value its mask operand reads; an election that does not
continue is undefined behaviour. -/
theorem fires_elect_mask {A : List Assumption} {t : TState} {e : Event} {o : Option TState}
    {dst : Option Nat} {p : Nat} {mask : Opnd}
    {pc : Nat} {bits : BitVec 64} {ty : Option DType} (hm : readBits L g t 32 mask = .ok bits)
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.elect, ty, [dst, some p], [], some mask⟩)) e o) :
    (∃ inst leader, e = ⟨pc, .elect bits.toNat inst leader⟩) ∨ ∃ f, e = ⟨pc, .ub f⟩ := by
  simp only [eventTmpl, warpTmpl_elect, electTmpl, hm] at hf
  split_ifs at hf
  · obtain ⟨inst, leader, rfl, -⟩ := hf
    exact .inl ⟨inst, leader, rfl⟩
  · exact .inr ⟨_, hf.1⟩

private theorem code_eq {pc : Nat} {ins : Instr} (hs : (mlook pc).isSome = true)
    (hc : kernel.code[pc]? = some ins) : ins = lkCode mlook pc :=
  Option.some.inj (hc.symm.trans (code_at hs))

/-- A site whose instruction names no mbarrier object and is no MMA fires a quiet event. -/
private theorem quiet_at {pc : Nat} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hq : ((mlook pc).isSome && !objectOp (lkCode mlook pc).op &&
      !tcMmaOp (lkCode mlook pc).op) = true)
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e o) :
    ¬ PTX.PCC.ObjectKind e.kind ∧ isMma e = false := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
  obtain ⟨⟨hs, ho⟩, hm⟩ := hq
  obtain rfl := code_eq hs hc
  refine ⟨PTX.PCC.notObject_of_op ho hf, ?_⟩
  cases hk : isMma e
  · rfl
  · exfalso
    unfold isMma at hk
    split at hk
    · rename_i heq
      have := PTX.PCC.fires_tcMma_op hf heq
      rw [hm] at this
      cases this
    · cases hk

/-- A poll at a barrier address and a parity held in registers. -/
private theorem wait_ev {A : List Assumption} {t : TState} {p base par pc : Nat} {acq : Bool}
    {sc : MbarScope} {e : Event} {o : Option TState} (a x : Nat)
    (hb : t.regs base = some (b32 a)) (hp : t.regs par = some (b32 x)) (ha : a < 2 ^ 32)
    (h8 : a % 8 = 0) (hx : x < 2 ^ 32)
    (hf : Fires pc (eventTmpl A L g t (.mbarWait p base 0 (.reg par) acq sc)) e o) :
    ∃ ok acq' sc', e.kind = .wait ⟨.shared, g / L.block, a⟩ (x % 2) ok acq' sc' := by
  obtain ⟨ok, acq', sc', he, -⟩ :=
    fires_wait_at (mbarLoc_b32 hb ha h8) (readBits_b32 hp hx) hf
  refine ⟨ok, acq', sc', by rw [he]; simp [BitVec.toNat_ofNat]; try omega⟩

/-- A cluster mbarrier of the thread's own CTA at a register's address plus an offset. -/
private theorem clusterLoc_off {t : TState} {base a off : Nat}
    (hr : t.regs base = some (b32 a)) (ha : a + off < 2 ^ 32) (h8 : (a + off) % 8 = 0) :
    mbarClusterLoc L g t base (off : Int) = .ok ⟨.shared, g / L.block, a + off⟩ := by
  have h64 : a < 18446744073709551616 := by omega
  have h32 : a < 4294967296 := by omega
  have ho : off < 18446744073709551616 := by omega
  simp [mbarClusterLoc, sharedEffAddr, readReg, hr, b32, readBits, truncBits,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h32, bind, Except.bind,
    pure, Except.pure, BitVec.toNat_add, h8]
  omega

/-- A commit at a barrier address held in a register plus an offset, with mask 3. -/
private theorem commit_ev {A : List Assumption} {t : TState} {base mk pc : Nat} {e : Event}
    {o : Option TState} (hpre : Pre P L mem0) (hg : g < L.threads) (a off : Nat)
    (hb : t.regs base = some (b32 a)) (hk : t.regs mk = some (.bits 16 (BitVec.ofNat 64 3)))
    (ha : a + off < 2 ^ 32) (h8 : (a + off) % 8 = 0)
    (hf : Fires pc (eventTmpl A L g t (.tcCommit .two base (off : Int) (some (.reg mk)))) e
      o) :
    e.kind = .tc (.commit (cSpec L g ⟨.shared, g / L.block, a + off⟩)) := by
  have hcta : g / L.block < L.grid := by
    unfold Launch.threads at hg
    rw [hpre.block] at hg ⊢
    omega
  have he := (fires_tcCommit_at (s := cSpec L g ⟨.shared, g / L.block, a + off⟩) hg
    (clusterLoc_off hb ha h8)
    (show readBits L g t 16 (.reg mk) = .ok (truncBits 16 (BitVec.ofNat 64 3)) by
      simp [readBits, readReg, hk, bind, Except.bind, pure, Except.pure]) ?_ hf).1
  · rw [he]
  · have hv := hpre.oneDimLaunch
    simp [TcCommit.resolve, cSpec, Launch.oneDim_clusterOfCta hv.1,
      Launch.oneDim_clusterStart hv.1, Launch.oneDim_clusterSizeOf hv.1,
      Launch.oneDimLaunch_clusterGridValid hv, hpre.cluster, hcta, truncBits]

/-- A register of a state's table. -/
local macro "reg_tbl" h:ident : term => `(RegsHold.mem (atD_regs $h) (by
  simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl,
    lastTbl, qkTbl, pvTbl, blk, rQDesc, shflDst, rCMask, qLow]))

/-- Closes the location equation of a barrier of the thread's CTA. -/
local macro "loc_close" : tactic =>
  `(tactic| (simp [FBar.loc, FBar.off, slotOf, stOf, kvU, cSpec, cBar, Prologue.sb] <;>
    try omega))

/-- Open a site's instruction. -/
local macro "site_code" hc:ident hf:ident : tactic => `(tactic| (
  have hx := code_eq (by decide) $hc
  subst hx
  simp only [reduceMCode] at $hf:ident))


private theorem ev_qWait (hpre : Pre P L mem0) {k : Fin 2} {i tt : Nat} {base : Value}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.qWait k, i, tt, base⟩ t) (hc : kernel.code[(Site.qWait k).pc]? = some ins)
    (hf : Fires (Site.qWait k).pc (eventTmpl asms L g t ins.op) e o) :
    ∃ ok acq sc, e.kind = .wait (bar L g (.qFull k)) (i % 2) ok acq sc := by
  have hb := sb_bounds hpre
  have hB := atD_base h
  fin_cases k <;> site_code hc hf
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase) (i % 2) (base := 337) (par := 3922)
      (by rw [hB.smem, Prologue.sb, Nat.add_zero]) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, Nat.mod_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 8) (i % 2) (base := 883)
      (par := 3922) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, Nat.mod_mod]; rfl⟩


private theorem ev_kvWait (hpre : Pre P L mem0) {k : Fin 4} {i tt : Nat} {base : Value}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.kvWait k, i, tt, base⟩ t) (hc : kernel.code[(Site.kvWait k).pc]? = some ins)
    (hf : Fires (Site.kvWait k).pc (eventTmpl asms L g t ins.op) e o) :
    ∃ ok acq sc, e.kind = .wait (bar L g (.kvFull (slotOf L i (kvU k tt))))
      (kvPar L i (kvU k tt)) ok acq sc := by
  have hb := sb_bounds hpre
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  have hp0 := kvPar_lt L i 0
  have hp1 := kvPar_lt L i (1 + 2 * tt)
  have hp2 := kvPar_lt L i (2 + 2 * tt)
  fin_cases k <;> site_code hc hf
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 8 * kvSlot L i 0 + 32)
      (kvPar L i 0) (base := 873) (par := 3924) (reg_tbl h) (reg_tbl h) (by omega) (by omega)
      (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, kvPar_mod]; congr 1; loc_close⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 8 * kvSlot L i (1 + 2 * tt) + 32)
      (kvPar L i (1 + 2 * tt)) (base := 891) (par := 3921) (reg_tbl h) (reg_tbl h) (by omega) (by
          omega)
      (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, kvPar_mod]; congr 1; loc_close⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 8 * kvSlot L i (2 + 2 * tt) + 32)
      (kvPar L i (2 + 2 * tt)) (base := 894) (par := 895) (reg_tbl h) (reg_tbl h) (by omega) (by
          omega)
      (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, kvPar_mod]; congr 1; loc_close⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 8 * kvSlot L i (1 + 2 * tt) + 32)
      (kvPar L i (1 + 2 * tt)) (base := 931) (par := 3921) (reg_tbl h) (reg_tbl h) (by omega) (by
          omega)
      (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, kvPar_mod]; congr 1; loc_close⟩

private theorem ev_pWait (hpre : Pre P L mem0) {k : Fin 4} {i tt : Nat} {base : Value}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.pWait k, i, tt, base⟩ t)
    (hc : kernel.code[(Site.pWait k).pc]? = some ins)
    (hf : Fires (Site.pWait k).pc (eventTmpl asms L g t ins.op) e o) :
    ∃ ok acq sc, e.kind = .wait (bar L g (.pReady (stOf k))) (pPar L i tt) ok acq sc := by
  have hb := sb_bounds hpre
  have hB := atD_base h
  have hp := pPar_lt L i tt
  fin_cases k <;> site_code hc hf
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 144) (pPar L i tt) (base := 932)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 152) (pPar L i tt) (base := 945)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 144) (pPar L i tt) (base := 932)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 152) (pPar L i tt) (base := 945)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩

private theorem ev_p2Wait (hpre : Pre P L mem0) {k : Fin 4} {lead : Bool} {i tt : Nat} {base :
    Value}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.p2Wait k lead, i, tt, base⟩ t)
    (hc : kernel.code[(Site.p2Wait k lead).pc]? = some ins)
    (hf : Fires (Site.p2Wait k lead).pc (eventTmpl asms L g t ins.op) e o) :
    ∃ ok acq sc, e.kind = .wait (bar L g (.pReady2 (stOf k))) (pPar L i tt) ok acq sc := by
  have hb := sb_bounds hpre
  have hB := atD_base h
  have hp := pPar_lt L i tt
  fin_cases k <;> cases lead <;> site_code hc hf
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 160) (pPar L i tt) (base := 935)
      (par := 3918) (by rw [hB.bar160, Prologue.sb]) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 160) (pPar L i tt) (base := 935)
      (par := 3918) (by rw [hB.bar160, Prologue.sb]) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 168) (pPar L i tt) (base := 949)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 168) (pPar L i tt) (base := 949)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 160) (pPar L i tt) (base := 935)
      (par := 3918) (by rw [hB.bar160, Prologue.sb]) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 160) (pPar L i tt) (base := 935)
      (par := 3918) (by rw [hB.bar160, Prologue.sb]) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 168) (pPar L i tt) (base := 949)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩
  · obtain ⟨ok, acq, sc, he⟩ := wait_ev (L.sharedBase + 168) (pPar L i tt) (base := 949)
      (par := 3918) (reg_tbl h) (reg_tbl h) (by omega) (by omega) (by omega) hf
    exact ⟨ok, acq, sc, by rw [he, pPar_mod]; rfl⟩

private theorem ev_waitDealloc (hpre : Pre P L mem0) {i tt : Nat} {base : Value}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.waitDealloc, i, tt, base⟩ t)
    (hc : kernel.code[Site.waitDealloc.pc]? = some ins)
    (hf : Fires Site.waitDealloc.pc (eventTmpl asms L g t ins.op) e o) :
    ∃ ok acq sc, e.kind = .wait (bar L g .dealloc) 0 ok acq sc := by
  have hb := sb_bounds hpre
  have hr : t.regs 956 = some (b32 (L.sharedBase + 320)) := by
    rw [(atD_base h).bar320, Prologue.sb]
  site_code hc hf
  obtain ⟨ok, acq, sc, he, -⟩ := fires_wait_at (mbarLoc_b32 hr (by omega) (by omega))
    (q := truncBits 32 0) (by simp [readBits]; rfl) hf
  exact ⟨ok, acq, sc, by rw [he]; rfl⟩

private theorem ev_arrivePeer (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.arrivePeer, i, tt, base⟩ t)
    (hc : kernel.code[Site.arrivePeer.pc]? = some ins)
    (hf : Fires Site.arrivePeer.pc (eventTmpl asms L g t ins.op) e o) :
    ∃ rel sc, e.kind = .arrive (FBar.loc L (peer L g) .dealloc) 0 1 rel sc := by
  have hb := sb_bounds hpre
  site_code hc hf
  have hr : t.regs 958 = some (peerPtr L g) := reg_tbl h
  have hn : t.regs 959 = some (b32 1) := reg_tbl h
  have hcta : g / L.block < L.grid := by
    unfold Launch.threads at hg
    rw [hpre.block] at hg ⊢
    omega
  have hgr := hpre.grid
  have hpe : peer L g = g / L.block / 2 * 2 + (1 - g / L.block % 2) := by
    simp only [peer, clusterOf, ctaOf, rank, Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1,
      hpre.cluster]
  have hm := mbarClusterLoc_ptr (g := g) (base := 958) (a := L.sharedBase + 320) hr hg
    (by omega) (by simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster]; omega)
    (by omega) (by omega)
  obtain ⟨rel, sc, he, -⟩ := fires_arrive_at (cluster := true) (bytes := truncBits 32 0) (n := 1)
    (by simpa using hm) (by simp [readBits]; rfl) (by simp [readBits, readReg, hn, b32, truncBits,
      bind, Except.bind, pure, Except.pure]) hf
  exact ⟨rel, sc, by rw [he]; rfl⟩


private theorem ev_commit (hpre : Pre P L mem0) (hg : g < L.threads) {c : Fin 12} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.commit c, i, tt, base⟩ t) (hc : kernel.code[(Site.commit c).pc]? = some ins)
    (hf : Fires (Site.commit c).pc (eventTmpl asms L g t ins.op) e o) :
    e.kind = .tc (.commit (cSpec L g (bar L g (cBar L ⟨.commit c, i, tt, base⟩ c)))) := by
  have hb := sb_bounds hpre
  have hB := atD_base h
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  fin_cases c <;> site_code hc hf
  · rw [commit_ev hpre hg (L.sharedBase + 128) 0 (base := 340) (mk := 323) (by rw [hB.bar128,
      Prologue.sb])
      (reg_tbl h) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 136) 0 (base := 380) (mk := 324) (reg_tbl h)
      (reg_tbl h) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 8 * kvSlot L i 0) 80 (base := 385) (mk := 308) (reg_tbl h)
      (by rw [hB.mask]) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 128) 0 (base := 340) (mk := 325) (by rw [hB.bar128,
      Prologue.sb])
      (reg_tbl h) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 8 * kvSlot L i (1 + 2 * tt)) 80 (base := 386) (mk :=
      308) (reg_tbl h)
      (by rw [hB.mask]) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 136) 0 (base := 380) (mk := 326) (reg_tbl h)
      (reg_tbl h) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 8 * kvSlot L i (2 + 2 * tt)) 80 (base := 388) (mk :=
      308) (reg_tbl h)
      (by rw [hB.mask]) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 16) 0 (base := 756) (mk := 308) (by rw [hB.bar16,
      Prologue.sb])
      (by rw [hB.mask]) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 24) 0 (base := 383) (mk := 308) (reg_tbl h)
      (by rw [hB.mask]) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 192) 0 (base := 3250) (mk := 327) (by rw [hB.bar192,
      Prologue.sb])
      (reg_tbl h) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 200) 0 (base := 382) (mk := 328) (reg_tbl h)
      (reg_tbl h) (by omega) (by omega) hf]
    loc_close
  · rw [commit_ev hpre hg (L.sharedBase + 8 * kvSlot L i (1 + 2 * tt)) 80 (base := 389) (mk :=
      308) (reg_tbl h)
      (by rw [hB.mask]) (by omega) (by omega) hf]
    loc_close

/-- A descriptor with high word `0x40004040` and a low word below `2^31` with bit 15 clear
decodes. -/
private theorem sharedDecode_of {x : Nat} {sw : TcShared.Swizzle}
    (hs : TcShared.decodeSwizzle (x / 2 ^ 61 % 8) = some sw)
    (hc : x < 2 ^ 64 ∧ x / 2 ^ 15 % 2 = 0 ∧ x / 2 ^ 31 % 2 = 0 ∧ x / 2 ^ 46 % 8 = 1 ∧
      x / 2 ^ 54 % 128 = 0) :
    ∃ d, TcShared.decode x = some d := by
  unfold TcShared.decode
  rw [hs]
  simp only [hc, and_self, ↓reduceIte, Option.some.injEq, exists_eq']

private theorem sharedDecode_some {lo hi : Nat} {sw : TcShared.Swizzle} (hlo : lo < 2 ^ 31)
    (h15 : lo / 2 ^ 15 % 2 = 0) (hhi : hi < 2 ^ 32) (hv : hi / 2 ^ 14 % 8 = 1)
    (hr : hi / 2 ^ 22 % 128 = 0) (hs : TcShared.decodeSwizzle (hi / 2 ^ 29 % 8) = some sw) :
    ∃ d, TcShared.decode (lo + hi * 2 ^ 32) = some d :=
  sharedDecode_of
    (by rw [show (lo + hi * 2 ^ 32) / 2 ^ 61 % 8 = hi / 2 ^ 29 % 8 by omega]; exact hs)
    (by omega)

/-- A descriptor with high word `0x40004040` and a low word below `2^31` with bit 15 clear
decodes. -/
private theorem desc_decode {lo : Nat} (hlo : lo < 2 ^ 31) (h15 : lo / 2 ^ 15 % 2 = 0) :
    ∃ d, TcShared.decode (lo + descHi * 2 ^ 32) = some d :=
  sharedDecode_some (sw := .b128) hlo h15 (by decide) (by decide) (by decide) rfl

/-- The CTAs of an MMA over the pair: the cluster of the issuing thread. -/
private theorem operands_two (hpre : Pre P L mem0) (hg : g < L.threads) (dsc : TcMma.Descriptor)
    (da db : TcShared.Descriptor) (hd : dsc.group = .two) :
    ∃ spec, TcMma.makeOperands L (g / L.block) dsc da db = some spec := by
  have hcta := cta_lt hg
  have hcl := hpre.cluster
  have hgr := hpre.grid
  have hone := hpre.oneDimLaunch.1
  unfold ctaOf at hcta
  have hrank : L.rankOfCta (g / L.block) = (g / L.block) % 2 := by
    rw [Launch.oneDim_rankOfCta hone, hcl]
  have hsz : L.clusterSizeOf (g / L.block) = 2 := by
    rw [Launch.oneDim_clusterSizeOf hone, hcl]
  have hbase : L.clusterStart (L.clusterOfCta (g / L.block)) = (g / L.block) / 2 * 2 := by
    rw [Launch.oneDim_clusterStart hone, Launch.oneDim_clusterOfCta hone, hcl]
  have hr0 : L.rankOfCta (g / L.block) / 2 * 2 = 0 := by rw [hrank]; omega
  have hlo : L.peerCta (g / L.block) (L.rankOfCta (g / L.block) / 2 * 2) =
      some (L.clusterStart (L.clusterOfCta (g / L.block))) := by
    have hc : g / L.block < L.grid ∧ 0 < L.clusterSizeOf (g / L.block) ∧
        L.clusterStart (L.clusterOfCta (g / L.block)) < L.grid :=
      ⟨hcta, by rw [hsz]; omega, by rw [hbase]; omega⟩
    rw [hr0]
    simp only [Launch.peerCta, ite_eq_left hc, Nat.add_zero]
  have hhi : L.peerCta (g / L.block) (L.rankOfCta (g / L.block) / 2 * 2 + 1) =
      some (L.clusterStart (L.clusterOfCta (g / L.block)) + 1) := by
    have hc : g / L.block < L.grid ∧ 1 < L.clusterSizeOf (g / L.block) ∧
        L.clusterStart (L.clusterOfCta (g / L.block)) + 1 < L.grid :=
      ⟨hcta, by rw [hsz]; omega, by rw [hbase]; omega⟩
    rw [hr0]
    simp only [Launch.peerCta, ite_eq_left hc]
  refine ⟨⟨dsc, da, db, L.clusterStart (L.clusterOfCta (g / L.block)),
    L.clusterStart (L.clusterOfCta (g / L.block)) + 1, none, {}⟩, ?_⟩
  rw [TcMma.makeOperands, hd, Launch.ctaGroup_two, hlo, hhi]
  rfl

private theorem isMma_of_fires {pc : Nat} {e : Event} {o : Option TState} {dd : Nat}
    {sp : TcMma.OperandSpec} {acc : Bool} {mk : List Nat} {u : TState}
    (hf : Fires pc (.tc (.mma dd sp acc mk) u) e o) : isMma e = true := by
  obtain ⟨rfl, -⟩ := hf
  rfl

/-- **A QK MMA is an MMA**: its accumulator column, Q and K descriptors and the QK instruction
descriptor in its registers. -/
private theorem qk_isMma (hpre : Pre P L mem0) (hg : g < L.threads) {t : TState}
    {pc dst ra rb c la lb : Nat} {en : Opnd} {e : Event} {o : Option TState} {op : Op}
    (hop : op = .tcMma (.dense .two false .f16 dst (.smem (.reg ra)) (.reg rb) (.reg 5351)
      (List.replicate 8 (.imm 0)) en))
    (hd : t.regs dst = some (b32 c)) (hc : c < 2 ^ 32)
    (hA : t.regs ra = some (desc la)) (hla : la < 2 ^ 31) (hla' : la / 2 ^ 15 % 2 = 0)
    (hB : t.regs rb = some (desc lb)) (hlb : lb < 2 ^ 31) (hlb' : lb / 2 ^ 15 % 2 = 0)
    (hI : t.regs 5351 = some (b32 qkIdesc)) (he : ∃ acc, mmaEnable t en = .ok acc)
    (hf : Fires pc (eventTmpl asms L g t op) e o) : isMma e = true := by
  subst hop
  obtain ⟨da, hda⟩ := desc_decode hla hla'
  obtain ⟨db, hdb⟩ := desc_decode hlb hlb'
  obtain ⟨dsc, hdi, hgr⟩ : ∃ dsc, TcMma.decode .two false .f16 qkIdesc = some dsc ∧
      dsc.group = .two := ⟨_, rfl, rfl⟩
  obtain ⟨spec, hs⟩ := operands_two hpre hg dsc da db hgr
  obtain ⟨acc, he⟩ := he
  have ht := tc_mma_en (L := L) (mask := List.replicate 8 (.imm 0)) (ms := List.replicate 8 0) hg
      hd hc
    hA (by unfold descHi; omega) hB (by unfold descHi; omega) hI (by decide) rfl rfl he hda hdb
    hdi hs
  simp only [eventTmpl] at hf
  rw [ht] at hf
  exact isMma_of_fires hf

/-- **A PV MMA is an MMA**: its accumulator and P columns, V descriptor, the PV instruction
descriptor, an A offset that stays in the column field. -/
private theorem pv_isMma (hpre : Pre P L mem0) (hg : g < L.threads) {t : TState}
    {pc dst ta rb ri c a lb : Nat} {aoff : Int} {en : Opnd} {e : Event} {o : Option TState}
    {op : Op}
    (hop : op = .tcMma (.dense .two false .f16 dst (.tmem ta aoff) (.reg rb) (.reg ri)
      (List.replicate 8 (.imm 0)) en))
    (hd : t.regs dst = some (b32 c)) (hc : c < 2 ^ 32)
    (hA : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32) (ho : ∃ a', tmemOffset a aoff = .ok a')
    (hB : t.regs rb = some (desc lb)) (hlb : lb < 2 ^ 31) (hlb' : lb / 2 ^ 15 % 2 = 0)
    (hI : t.regs ri = some (b32 pvIdesc)) (he : ∃ acc, mmaEnable t en = .ok acc)
    (hf : Fires pc (eventTmpl asms L g t op) e o) : isMma e = true := by
  subst hop
  obtain ⟨db, hdb⟩ := desc_decode hlb hlb'
  obtain ⟨dsc, hdi, hgr, htr⟩ : ∃ dsc, TcMma.decode .two false .f16 pvIdesc = some dsc ∧
      dsc.group = .two ∧ dsc.transposeA = false := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨spec, hs⟩ := operands_two hpre hg dsc db db hgr
  obtain ⟨acc, he⟩ := he
  obtain ⟨a', ho⟩ := ho
  have ht := tc_mma_tmem (L := L) (mask := List.replicate 8 (.imm 0)) (ms := List.replicate 8 0)
      hg hd hc hA ha ho hB
    (by unfold descHi; omega) hI (by decide) rfl rfl he hdb hdi htr hs
  simp only [eventTmpl] at hf
  rw [ht] at hf
  exact isMma_of_fires hf

/-- The low-word bounds of the descriptors (`Pre`'s shared-memory range). -/
local macro "lo_ok" : tactic => `(tactic| first
  | omega
  | (simp only [qLo, kLo, vLo, ↓reduceIte, Bool.false_eq_true]; omega))


private theorem ev_mma0_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 0).pc]? = some ins)
    (hf : Fires (Site.mma 0 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5343) (rb := 5363) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 1).pc]? = some ins)
    (hf : Fires (Site.mma 0 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5344) (rb := 5364) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 2).pc]? = some ins)
    (hf : Fires (Site.mma 0 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5345) (rb := 5365) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 3).pc]? = some ins)
    (hf : Fires (Site.mma 0 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5346) (rb := 5366) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 4).pc]? = some ins)
    (hf : Fires (Site.mma 0 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5347) (rb := 5367) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1024) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 512) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 5).pc]? = some ins)
    (hf : Fires (Site.mma 0 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5348) (rb := 5368) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1026) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 514) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 6).pc]? = some ins)
    (hf : Fires (Site.mma 0 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5349) (rb := 5369) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1028) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 516) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 7).pc]? = some ins)
    (hf : Fires (Site.mma 0 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5357) (ra := 5350) (rb := 5370) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1030) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 518) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma0 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 0 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 0 j).pc]? = some ins)
    (hf : Fires (Site.mma 0 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma0_0 hpre hg h hc hf
  · exact ev_mma0_1 hpre hg h hc hf
  · exact ev_mma0_2 hpre hg h hc hf
  · exact ev_mma0_3 hpre hg h hc hf
  · exact ev_mma0_4 hpre hg h hc hf
  · exact ev_mma0_5 hpre hg h hc hf
  · exact ev_mma0_6 hpre hg h hc hf
  · exact ev_mma0_7 hpre hg h hc hf

private theorem ev_mma1_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 0).pc]? = some ins)
    (hf : Fires (Site.mma 1 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5343) (rb := 5380) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 1).pc]? = some ins)
    (hf : Fires (Site.mma 1 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5344) (rb := 5381) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 2).pc]? = some ins)
    (hf : Fires (Site.mma 1 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5345) (rb := 5382) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 3).pc]? = some ins)
    (hf : Fires (Site.mma 1 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5346) (rb := 5383) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 4).pc]? = some ins)
    (hf : Fires (Site.mma 1 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5347) (rb := 5384) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1024) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 512) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 5).pc]? = some ins)
    (hf : Fires (Site.mma 1 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5348) (rb := 5385) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1026) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 514) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 6).pc]? = some ins)
    (hf : Fires (Site.mma 1 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5349) (rb := 5386) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1028) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 516) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 7).pc]? = some ins)
    (hf : Fires (Site.mma 1 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5374) (ra := 5350) (rb := 5387) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1030) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i 0) + 518) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma1 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 1 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 1 j).pc]? = some ins)
    (hf : Fires (Site.mma 1 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma1_0 hpre hg h hc hf
  · exact ev_mma1_1 hpre hg h hc hf
  · exact ev_mma1_2 hpre hg h hc hf
  · exact ev_mma1_3 hpre hg h hc hf
  · exact ev_mma1_4 hpre hg h hc hf
  · exact ev_mma1_5 hpre hg h hc hf
  · exact ev_mma1_6 hpre hg h hc hf
  · exact ev_mma1_7 hpre hg h hc hf

private theorem ev_mma2_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 0).pc]? = some ins)
    (hf : Fires (Site.mma 2 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 0) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 0) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, mmaEnable_reg (p := 5391)
      (accumulate := decide (tt ≠ 0)) (reg_tbl h)⟩ hf

private theorem ev_mma2_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 1).pc]? = some ins)
    (hf : Fires (Site.mma 2 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 8) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 128) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma2_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 2).pc]? = some ins)
    (hf : Fires (Site.mma 2 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 16) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 256) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma2_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 3).pc]? = some ins)
    (hf : Fires (Site.mma 2 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 24) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 384) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma2_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 4).pc]? = some ins)
    (hf : Fires (Site.mma 2 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 32) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 512) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma2_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 5).pc]? = some ins)
    (hf : Fires (Site.mma 2 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 40) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 640) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma2_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 6).pc]? = some ins)
    (hf : Fires (Site.mma 2 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 48) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 768) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma2_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 7).pc]? = some ins)
    (hf : Fires (Site.mma 2 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5393) (ta := 5394) (rb := 5398) (ri := 5392) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 56) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 896) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma2 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 2 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 2 j).pc]? = some ins)
    (hf : Fires (Site.mma 2 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma2_0 hpre hg h hc hf
  · exact ev_mma2_1 hpre hg h hc hf
  · exact ev_mma2_2 hpre hg h hc hf
  · exact ev_mma2_3 hpre hg h hc hf
  · exact ev_mma2_4 hpre hg h hc hf
  · exact ev_mma2_5 hpre hg h hc hf
  · exact ev_mma2_6 hpre hg h hc hf
  · exact ev_mma2_7 hpre hg h hc hf

private theorem ev_mma3_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 0).pc]? = some ins)
    (hf : Fires (Site.mma 3 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5343) (rb := 5409) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 1).pc]? = some ins)
    (hf : Fires (Site.mma 3 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5344) (rb := 5410) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 2).pc]? = some ins)
    (hf : Fires (Site.mma 3 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5345) (rb := 5411) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 3).pc]? = some ins)
    (hf : Fires (Site.mma 3 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5346) (rb := 5412) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 4).pc]? = some ins)
    (hf : Fires (Site.mma 3 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5347) (rb := 5413) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1024) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 512) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 5).pc]? = some ins)
    (hf : Fires (Site.mma 3 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5348) (rb := 5414) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1026) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 514) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 6).pc]? = some ins)
    (hf : Fires (Site.mma 3 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5349) (rb := 5415) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1028) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 516) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 7).pc]? = some ins)
    (hf : Fires (Site.mma 3 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5403) (ra := 5350) (rb := 5416) rfl
    (c := 0) (reg_tbl h) (by decide) (la := qLo L true + 1030) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 518) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma3 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 3 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 3 j).pc]? = some ins)
    (hf : Fires (Site.mma 3 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma3_0 hpre hg h hc hf
  · exact ev_mma3_1 hpre hg h hc hf
  · exact ev_mma3_2 hpre hg h hc hf
  · exact ev_mma3_3 hpre hg h hc hf
  · exact ev_mma3_4 hpre hg h hc hf
  · exact ev_mma3_5 hpre hg h hc hf
  · exact ev_mma3_6 hpre hg h hc hf
  · exact ev_mma3_7 hpre hg h hc hf

private theorem ev_mma4_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 0).pc]? = some ins)
    (hf : Fires (Site.mma 4 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 0) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 0) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, mmaEnable_reg (p := 5419)
      (accumulate := decide (tt ≠ 0)) (reg_tbl h)⟩ hf

private theorem ev_mma4_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 1).pc]? = some ins)
    (hf : Fires (Site.mma 4 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 8) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 128) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma4_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 2).pc]? = some ins)
    (hf : Fires (Site.mma 4 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 16) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 256) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma4_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 3).pc]? = some ins)
    (hf : Fires (Site.mma 4 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 24) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 384) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma4_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 4).pc]? = some ins)
    (hf : Fires (Site.mma 4 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 32) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 512) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma4_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 5).pc]? = some ins)
    (hf : Fires (Site.mma 4 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 40) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 640) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma4_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 6).pc]? = some ins)
    (hf : Fires (Site.mma 4 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 48) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 768) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma4_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 7).pc]? = some ins)
    (hf : Fires (Site.mma 4 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5421) (ta := 5422) (rb := 5426) (ri := 5420) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 56) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 896) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma4 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 4 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 4 j).pc]? = some ins)
    (hf : Fires (Site.mma 4 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma4_0 hpre hg h hc hf
  · exact ev_mma4_1 hpre hg h hc hf
  · exact ev_mma4_2 hpre hg h hc hf
  · exact ev_mma4_3 hpre hg h hc hf
  · exact ev_mma4_4 hpre hg h hc hf
  · exact ev_mma4_5 hpre hg h hc hf
  · exact ev_mma4_6 hpre hg h hc hf
  · exact ev_mma4_7 hpre hg h hc hf

private theorem ev_mma5_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 0).pc]? = some ins)
    (hf : Fires (Site.mma 5 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5343) (rb := 5436) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 0) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 1).pc]? = some ins)
    (hf : Fires (Site.mma 5 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5344) (rb := 5437) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 2) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 2).pc]? = some ins)
    (hf : Fires (Site.mma 5 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5345) (rb := 5438) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 4) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 3).pc]? = some ins)
    (hf : Fires (Site.mma 5 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5346) (rb := 5439) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 6) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 4).pc]? = some ins)
    (hf : Fires (Site.mma 5 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5347) (rb := 5440) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1024) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 512) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 5).pc]? = some ins)
    (hf : Fires (Site.mma 5 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5348) (rb := 5441) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1026) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 514) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 6).pc]? = some ins)
    (hf : Fires (Site.mma 5 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5349) (rb := 5442) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1028) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 516) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 7).pc]? = some ins)
    (hf : Fires (Site.mma 5 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact qk_isMma hpre hg (dst := 5430) (ra := 5350) (rb := 5443) rfl
    (c := 128) (reg_tbl h) (by decide) (la := qLo L false + 1030) (reg_tbl h)
    (by lo_ok) (by lo_ok) (lb := kLo L (kvSlot L i (2 + 2 * tt)) + 518) (reg_tbl h)
    (by lo_ok) (by lo_ok) (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma5 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 5 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 5 j).pc]? = some ins)
    (hf : Fires (Site.mma 5 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma5_0 hpre hg h hc hf
  · exact ev_mma5_1 hpre hg h hc hf
  · exact ev_mma5_2 hpre hg h hc hf
  · exact ev_mma5_3 hpre hg h hc hf
  · exact ev_mma5_4 hpre hg h hc hf
  · exact ev_mma5_5 hpre hg h hc hf
  · exact ev_mma5_6 hpre hg h hc hf
  · exact ev_mma5_7 hpre hg h hc hf

private theorem ev_mma6_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 0).pc]? = some ins)
    (hf : Fires (Site.mma 6 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 0) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 0) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, mmaEnable_reg (p := 5447)
      (accumulate := decide (tt ≠ 0)) (reg_tbl h)⟩ hf

private theorem ev_mma6_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 1).pc]? = some ins)
    (hf : Fires (Site.mma 6 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 8) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 128) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma6_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 2).pc]? = some ins)
    (hf : Fires (Site.mma 6 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 16) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 256) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma6_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 3).pc]? = some ins)
    (hf : Fires (Site.mma 6 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 24) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 384) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma6_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 4).pc]? = some ins)
    (hf : Fires (Site.mma 6 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 32) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 512) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma6_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 5).pc]? = some ins)
    (hf : Fires (Site.mma 6 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 40) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 640) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma6_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 6).pc]? = some ins)
    (hf : Fires (Site.mma 6 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 48) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 768) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma6_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 7).pc]? = some ins)
    (hf : Fires (Site.mma 6 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5449) (ta := 5450) (rb := 5454) (ri := 5448) rfl
    (c := 256) (reg_tbl h) (by decide) (a := 64) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 64) (off := 56) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 896) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma6 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 6 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 6 j).pc]? = some ins)
    (hf : Fires (Site.mma 6 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma6_0 hpre hg h hc hf
  · exact ev_mma6_1 hpre hg h hc hf
  · exact ev_mma6_2 hpre hg h hc hf
  · exact ev_mma6_3 hpre hg h hc hf
  · exact ev_mma6_4 hpre hg h hc hf
  · exact ev_mma6_5 hpre hg h hc hf
  · exact ev_mma6_6 hpre hg h hc hf
  · exact ev_mma6_7 hpre hg h hc hf

private theorem ev_mma7_0 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 0, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 0).pc]? = some ins)
    (hf : Fires (Site.mma 7 0).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 0) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 0) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, mmaEnable_reg (p := 5458)
      (accumulate := decide (tt ≠ 0)) (reg_tbl h)⟩ hf

private theorem ev_mma7_1 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 1, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 1).pc]? = some ins)
    (hf : Fires (Site.mma 7 1).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 8) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 128) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma7_2 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 2, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 2).pc]? = some ins)
    (hf : Fires (Site.mma 7 2).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 16) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 256) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma7_3 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 3, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 3).pc]? = some ins)
    (hf : Fires (Site.mma 7 3).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 24) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 384) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma7_4 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 4, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 4).pc]? = some ins)
    (hf : Fires (Site.mma 7 4).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 32) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 512) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma7_5 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 5, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 5).pc]? = some ins)
    (hf : Fires (Site.mma 7 5).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 40) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 640) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma7_6 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 6, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 6).pc]? = some ins)
    (hf : Fires (Site.mma 7 6).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 48) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 768) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma7_7 (hpre : Pre P L mem0) (hg : g < L.threads) {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 7, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 7).pc]? = some ins)
    (hf : Fires (Site.mma 7 7).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := kvSlot_lt L i 0
  have h1 := kvSlot_lt L i (1 + 2 * tt)
  have h2 := kvSlot_lt L i (2 + 2 * tt)
  site_code hc hf
  exact pv_isMma hpre hg (dst := 5460) (ta := 5461) (rb := 5465) (ri := 5459) rfl
    (c := 384) (reg_tbl h) (by decide) (a := 192) (reg_tbl h) (by decide)
    ⟨_, tmemOffset_of (a := 192) (off := 56) (by decide)⟩
    (lb := vLo L (kvSlot L i (1 + 2 * tt)) + 896) (reg_tbl h) (by lo_ok) (by lo_ok)
    (reg_tbl h) ⟨_, rfl⟩ hf

private theorem ev_mma7 (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g ⟨.mma 7 j, i, tt, base⟩ t) (hc : kernel.code[(Site.mma 7 j).pc]? = some ins)
    (hf : Fires (Site.mma 7 j).pc (eventTmpl asms L g t ins.op) e o) : isMma e = true := by
  fin_cases j
  · exact ev_mma7_0 hpre hg h hc hf
  · exact ev_mma7_1 hpre hg h hc hf
  · exact ev_mma7_2 hpre hg h hc hf
  · exact ev_mma7_3 hpre hg h hc hf
  · exact ev_mma7_4 hpre hg h hc hf
  · exact ev_mma7_5 hpre hg h hc hf
  · exact ev_mma7_6 hpre hg h hc hf
  · exact ev_mma7_7 hpre hg h hc hf

/-- **The event a state fires is the event of its site** (`Ev`). -/
theorem site_event (hpre : Pre P L mem0) (hg : g < L.threads) :
    Shape (machine L g) (Ev L g) := by
  intro d t ins e o hat _ hc hf
  obtain ⟨site, i, tt, base⟩ := d
  change AtD L g ⟨site, i, tt, base⟩ t at hat
  change kernel.code[site.pc]? = some ins at hc
  change Fires site.pc (eventTmpl asms L g t ins.op) e o at hf
  cases site with
  | qWait k => exact ev_qWait hpre hat hc hf
  | kvWait k => exact ev_kvWait hpre hat hc hf
  | pWait k => exact ev_pWait hpre hat hc hf
  | p2Wait k lead => exact ev_p2Wait hpre hat hc hf
  | waitDealloc => exact ev_waitDealloc hpre hat hc hf
  | arrivePeer => exact ev_arrivePeer hpre hg hat hc hf
  | commit c => exact ev_commit hpre hg hat hc hf
  | mma b j =>
    fin_cases b
    · exact ev_mma0 hpre hg hat hc hf
    · exact ev_mma1 hpre hg hat hc hf
    · exact ev_mma2 hpre hg hat hc hf
    · exact ev_mma3 hpre hg hat hc hf
    · exact ev_mma4 hpre hg hat hc hf
    · exact ev_mma5 hpre hg hat hc hf
    · exact ev_mma6 hpre hg hat hc hf
    · exact ev_mma7 hpre hg hat hc hf
  | shfl k => fin_cases k <;> exact quiet_at (by decide) hc hf
  | elM b => fin_cases b <;> exact quiet_at (by decide) hc hf
  | elC c => fin_cases c <;> exact quiet_at (by decide) hc hf
  | _ => exact quiet_at (by decide) hc hf

/-- `site_event` in the argument order of the Flow-based tree, over the V5 `AtD`. -/
theorem site_event' (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState}
    (h : AtD L g d t) (hi : Inv L g d ∧ BaseOk d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e :=
  site_event hpre hg (d := d) h hi hc hf

end Events


end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma
