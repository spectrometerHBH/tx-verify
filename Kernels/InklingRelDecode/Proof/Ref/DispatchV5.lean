-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Regs
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.V5.Machine
public import Lemmas.V5.Step.Combinators
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Kernels.InklingRelDecode.Proof.Cert.Paths4
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.Core.Tmpl
import Lemmas.V5.Cert.SymExec
import Lemmas.Isa.Rule

public section

/-! # The dispatch loop as a pure-V5 site machine (`Ref/DispatchV5.lean`)

`machine Keep L g x round` is the dispatch loop of `Ref/Dispatch.lean` as a `.deferred`
`SiteMachine` over the decoded kernel and `Assumptions.all`; `stepAt` proves its per-site
obligation at every abstract state. The site proofs hold in either safety mode (`stepAtM`), so
every dispatch step is also strict (`stepFor`). The loader and MMA entries are exits of the
fragment (`next` returns `some none` there). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Dispatch
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert

noncomputable section

/-! ### Register anchors -/

section Anchors
open Cert.Shard4 Cert.Shard5 Cert.Paths4

private theorem code_2339 : Decoded.kernel.code[2339]? = some (path_entry_282[0]'(by decide)).2 :=
  codeTable_at path_entry_282_ok (i := 0) rfl

private theorem code_2341 : Decoded.kernel.code[2341]? = some (path_entry_283[0]'(by decide)).2 :=
  codeTable_at path_entry_283_ok (i := 0) rfl

private theorem regLow_eq : guardRegAt 2854 = 3 := by
  have h : Decoded.kernel.code[2854]? = some instr_tc_17 := code_tc_17
  simp only [guardRegAt, h]; rfl

private theorem regWarpWord_eq : intSrcAt 2339 1 = 465 := by
  simp only [intSrcAt, code_2339]; rfl

private theorem regSmemBase_eq : intSrcAt 2339 0 = 534 := by
  simp only [intSrcAt, code_2339]; rfl

private theorem regRoleAddr_eq : intDstAt 2339 = 536 := by
  simp only [intDstAt, code_2339]; rfl

private theorem regRole_eq : memDstAt 2340 = 535 := by
  have h : Decoded.kernel.code[2340]? = some instr_load_203 := code_load_203
  simp only [memDstAt, h]; rfl

private theorem regBad_eq : intDstAt 2341 = 5 := by
  simp only [intDstAt, code_2341]; rfl

private theorem low_eq : regLow = 3 := regLow_eq
private theorem word_eq : regWarpWord = 465 := regWarpWord_eq
private theorem base_eq : regSmemBase = 534 := regSmemBase_eq
private theorem addr_eq : regRoleAddr = 536 := regRoleAddr_eq

end Anchors

/-! ### Local steps -/

/-- No assumption of the kernel claims an integer or branch step after the software `exp2`
instances (the last starts at 2078). -/
private theorem local_core {L : Launch} {g : Nat} {t : TState} {op : Op} (hpc : 2078 < t.pc)
    (h1 : Assumption.FloatForm.ofOp op = none) (h2 : Assumption.ApproxForm.ofOp op = none)
    (h3 : ∀ f, op ≠ .float f) (h4 : ∀ c, op ≠ .cvt c) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  have hc : Assumptions.emuSites.contains t.pc = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [Assumptions.emuSites, List.contains_iff_mem, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, he⟩ := h
    omega
  apply Cert.execLocalA_of_noSeg_noRule
  · intro a ha
    simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (simp only [Assumptions.swExp2, hc]; simp)
  · intro a ha
    simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact idealReal_localRule_of_none h1
    · exact approxExact_localRule_of_none h2
    · rfl
    · simp only [Assumptions.lg2Exact]
      split
      · cases op <;> rfl
      · rfl
    · simp only [Assumptions.divFullExact]
      split
      · cases op <;> rfl
      · rfl
    · simp only [Assumptions.negExact]
      split
      · cases op <;> rfl
      · rfl
    all_goals first
      | rfl
      | simp only [Assumptions.bf16Exact]

/-! ### Concrete-state helpers -/

section Helpers
open Cert.Shard4 Cert.Shard5 Cert.Paths4

variable {Keep : (Nat → Option Value) → Prop} {L : Launch} {g x : Nat}

private theorem keep_upd (hK : KeepStable Keep) {regs : Nat → Option Value} {r : Nat} {v : Value}
    (hr : r = 536 ∨ r = 535 ∨ r = 5) (h : Keep regs) : Keep (Function.update regs r (some v)) :=
  hK regs r v (by
    simp only [dispatchWrites, regRoleAddr_eq, regRole_eq, regBad_eq, List.mem_cons,
      List.not_mem_nil, or_false]
    exact hr) h

/-- The register file after the role byte lands in `regRole` and the compare writes `regBad`. -/
private theorem atD_after_read (hK : KeepStable Keep) {n k : Nat} {c : Bool} {s : Site}
    {t t' : TState} (h : AtD Keep L g x ⟨.read, n⟩ t) (hpc : t'.pc = s.pc) (hsub : t'.sub = 0)
    (hacc : t'.acc = []) (hf : t'.fault = none)
    (hregs : t'.regs = Function.update (Function.update t.regs 535 (some (b32 k))) 5
      (some (.pred c)))
    (hs : s = .loaderEntry ∨ s = .mmaEntry ∨ s = .idleDec ∨ s = .exitSync ∨ s = .badSync) :
    AtD Keep L g x ⟨s, n⟩ t' := by
  obtain ⟨-, -, -, -, hk, h3, h465, h534, -⟩ := h
  have fr : ∀ r, r ≠ 535 → r ≠ 5 → t'.regs r = t.regs r := by
    intro r h1 h2
    rw [hregs, Function.update_of_ne h2, Function.update_of_ne h1]
  have e3 : t'.regs regLow = t.regs regLow := fr _ (by rw [low_eq]; decide) (by rw [low_eq]; decide)
  have e465 : t'.regs regWarpWord = t.regs regWarpWord :=
    fr _ (by rw [word_eq]; decide) (by rw [word_eq]; decide)
  have e534 : t'.regs regSmemBase = t.regs regSmemBase :=
    fr _ (by rw [base_eq]; decide) (by rw [base_eq]; decide)
  refine ⟨hpc, hsub, hacc, hf, ?_, ?_⟩
  · rw [hregs]
    exact keep_upd hK (.inr (.inr rfl)) (keep_upd hK (.inr (.inl rfl)) hk)
  · rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ⟨e3.trans h3, e465.trans h465, e534.trans h534⟩
    · exact ⟨e3.trans h3, e465.trans h465, e534.trans h534⟩
    · exact ⟨e3.trans h3, e465.trans h465, e534.trans h534⟩
    · exact e3.trans h3
    · exact ⟨e3.trans h3, e465.trans h465, e534.trans h534⟩

/-- A site that falls through to the next site with the same register equalities. -/
private theorem at_next {d d' : D} {t : TState} (h : AtD Keep L g x d t)
    (hpc : d'.site.pc = d.site.pc + 1)
    (hr : RegsAt L g x d.site t → RegsAt L g x d'.site (PTX.next t)) :
    AtD Keep L g x d' (PTX.next t) :=
  ⟨by simp only [PTX.next, h.1, hpc], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hr h.2.2.2.2.2⟩

/-- The template of the role byte's load at 2340. -/
private theorem read_tmpl {t : TState} {ins : Instr} {a : Nat}
    (hc : kernel.code[2340]? = some ins) (hs : t.sub = 0) (hr : t.regs 536 = some (b32 a))
    (ha : a < 2 ^ 32) :
    eventTmpl Assumptions.all L g t ins.op =
      .read { loc := ⟨.shared, g / L.block, (a + 213332) % 2 ^ 32⟩, size := 1 }
        (afterAccessLoad t (.zero 32) 8 [535]) := by
  refine tmpl_load_shared_u8 hc code_load_203 (hsub := hs) (hloc := ?_)
  have bits := readBits_b32 (L := L) (g := g) hr (by omega)
  have wrap : wrapAddr 32 (BitVec.ofNat 64 a) 213332 = (a + 213332) % 2 ^ 32 := by
    simp only [wrapAddr, BitVec.ofInt_ofNat, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  have bound : a % 2 ^ 64 < 2 ^ 32 := by omega
  simp only [accessLoc, readReg, hr, b32, bits, bind, Except.bind, pure, Except.pure,
    BitVec.toNat_ofNat, bound, wrap, ↓reduceIte]

/-- The role byte: a fault, or a byte `k` whose target `readTarget` names. -/
private theorem read_cases {t : TState} (hs : t.sub = 0) (ha : t.acc = [])
    (bs : List (Option Byte)) :
    (∃ f, (afterAccessLoad t (.zero 32) 8 [535] bs).fault = some f ∧ readTarget bs = none) ∨
    ∃ k, k < 256 ∧ readTarget bs = some (target k) ∧
      afterAccessLoad t (.zero 32) 8 [535] bs = PTX.next (setReg t 535 (b32 k)) := by
  cases hv : rebuild 3 bs with
  | error f =>
    exact .inl ⟨f, by simp [afterAccessLoad, hv, bind, Except.bind],
      by simp [readTarget, hv, Except.toOption, bind, Option.bind]⟩
  | ok v =>
    cases hb : v.bitPattern with
    | none =>
      have he : extendLoaded (.zero 32) 8 v = .error .typeMismatch := by
        simp [extendLoaded, hb]; rfl
      exact .inl ⟨.typeMismatch, by simp [afterAccessLoad, hv, he, bind, Except.bind],
        by simp [readTarget, hv, he, Except.toOption, bind, Option.bind]⟩
    | some m =>
      have he : extendLoaded (.zero 32) 8 v = .ok (b32 (m % 256)) := by
        simp [extendLoaded, hb, MemExt.extendBits, truncBits, b32, pure, Except.pure]
      have hk : m % 256 < 256 := Nat.mod_lt _ (by decide)
      refine .inr ⟨m % 256, hk, ?_, ?_⟩
      · have ht : (truncBits 32 (BitVec.ofNat 64 (m % 256))).toNat = m % 256 := by
          simp only [truncBits, BitVec.toNat_ofNat]
          omega
        simp only [readTarget, hv, he, Except.toOption, b32, bind, Option.bind, pure, ht]
      · obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
        simp only at hs ha
        subst hs ha
        simp [afterAccessLoad, hv, he, bind, Except.bind, PTX.next, setReg, setRegs]

private theorem cmp_gt3 {k : Nat} (hk : k < 2 ^ 64) :
    PTX.compare .gt .u 32 (BitVec.ofNat 64 k) (BitVec.ofNat 64 3) = decide (3 < k) := by
  simp [PTX.compare]
  omega

/-- The compare at 2341 of the role byte `k`. -/
private theorem exec_cmp {u : TState} {k : Nat} (hpc : u.pc = 2341)
    (hr : u.regs 535 = some (b32 k)) (hk : k < 256) :
    execLocalA Assumptions.all L g u (path_entry_283[0]'(by decide)).2.op =
      .ok (PTX.next (setReg u 5 (.pred (decide (3 < k))))) := by
  rw [local_core (by omega) rfl rfl (by intro _ h; cases h) (by intro _ h; cases h)]
  simp only [path_entry_283, List.getElem_cons_zero]
  rw [execLocal_int rfl]
  have r1 := readBits_b32 (L := L) (g := g) hr (by omega)
  have r2 : readBits L g u 32 (.imm 3) = .ok (BitVec.ofNat 64 3) :=
    readBits_imm (L := L) (g := g) (t := u) (n := 3) (by decide)
  simp [execInt, DType.width, DType.kind?, r1, r2, cmp_gt3 (show k < 2 ^ 64 by omega), bind,
    Except.bind, pure, Except.pure]

/-- A byte above 3 takes the guarded branch to the bad-byte rendezvous at 2557. -/
private theorem exec_bad {u : TState} {k : Nat} (hpc : u.pc = 2341) (hf : u.fault = none)
    (hr : u.regs 535 = some (b32 k)) (hk : k < 256) (hbad : 3 < k) :
    execPath Assumptions.all L g path_entry_283 u =
      some { PTX.next (setReg u 5 (.pred true)) with pc := 2557 } := by
  have h1 := exec_cmp (L := L) (g := g) hpc hr hk
  rw [decide_eq_true hbad] at h1
  refine execPath_step (t1 := PTX.next (setReg u 5 (.pred true))) hpc
    (execInstr_unguarded hf rfl h1) ?_
  refine execPath_step (by simp [PTX.next, setReg, hpc])
    (execInstr_guarded_take (p := 5) (neg := false) (by simp [PTX.next, setReg, hf])
      (by simp [PTX.next, setReg]) rfl ?_)
    rfl
  rw [local_core (by simp [PTX.next, setReg, hpc]) rfl rfl (by intro _ h; cases h)
    (by intro _ h; cases h)]
  rfl

/-- A byte `k ≤ 3` falls through to the branch table at 2343 and lands at its entry `p`. -/
private theorem exec_good {u : TState} {k p : Nat} (hpc : u.pc = 2341) (hf : u.fault = none)
    (hr : u.regs 535 = some (b32 k)) (hk : k ≤ 3)
    (hp : [2344, 2422, 2333, 2853][k]? = some p) :
    execPath Assumptions.all L g (path_entry_283 ++ path_entry_284) u =
      some { PTX.skip (PTX.next (setReg u 5 (.pred false))) with pc := p } := by
  have h1 := exec_cmp (L := L) (g := g) hpc hr (by omega)
  rw [show decide (3 < k) = false from decide_eq_false (by omega)] at h1
  refine execPath_step (t1 := PTX.next (setReg u 5 (.pred false))) hpc
    (execInstr_unguarded hf rfl h1) ?_
  refine execPath_step (by simp [PTX.next, setReg, hpc])
    (execInstr_guarded_false (p := 5) (neg := false) (b := false)
      (by simp [PTX.next, setReg, hf]) (by simp [PTX.next, setReg]) rfl) ?_
  refine execPath_step (by simp [PTX.skip, PTX.next, setReg, hpc])
    (execInstr_unguarded (by simp [PTX.skip, PTX.next, setReg, hf]) rfl ?_) rfl
  rw [local_core (by simp [PTX.skip, PTX.next, setReg, hpc]) rfl rfl (by intro _ h; cases h)
    (by intro _ h; cases h), execLocal_brx]
  have hr' : (PTX.skip (PTX.next (setReg u 5 (.pred false)))).regs 535 = some (b32 k) := by
    simp [PTX.skip, PTX.next, setReg, hr]
  have r1 := readBits_b32 (L := L) (g := g) hr' (by omega)
  simp [execBranch, r1, Nat.mod_eq_of_lt (show k < 18446744073709551616 by omega), hp, bind,
    Except.bind, pure, Except.pure]

/-- The address add at 2339. -/
private theorem exec_add {u : TState} {a b : Nat} (hpc : u.pc = 2339) (hf : u.fault = none)
    (ha : u.regs 534 = some (b32 a)) (hb : u.regs 465 = some (b32 b)) :
    execPath Assumptions.all L g path_entry_282 u =
      some (PTX.next (setReg u 536 (b32 ((a + b) % 2 ^ 32)))) := by
  refine execPath_step hpc (execInstr_unguarded hf rfl ?_) rfl
  rw [local_core (by omega) rfl rfl (by intro _ h; cases h) (by intro _ h; cases h),
    execLocal_int rfl]
  have hsum : truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) +
      truncBits 32 (BitVec.ofNat 64 b)) = BitVec.ofNat 64 ((a + b) % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  simp [execInt, DType.width, readValue, readBits, readReg, ha, hb, hsum, b32, bind,
    Except.bind, pure, Except.pure]

end Helpers

/-! ### Per-site steps -/

section Steps
open Cert.Shard4 Cert.Shard5 Cert.Paths4

variable {Keep : (Nat → Option Value) → Prop} {L : Launch} {g x round n : Nat}
variable {mode : SafetyMode}

local notation "Mach" => SiteMachine.toMode (machine Keep L g x round) mode

/-- A site whose firing continues at `PTX.next t` and whose trailing `path` reaches `d'`. -/
private theorem adv_step {d d' : D} {ins : Instr} {path : List (Nat × Instr)}
    (hcode : kernel.code[d.site.pc]? = some ins) (hloc : ins.op.isLocal = false)
    (hg : ins.guard = guardOf d.site) (htbl : checkCodeTable kernel path)
    (hfire : ∀ {t e u}, Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      u = PTX.next t)
    (hn : ∀ e, next L g d e = some (some d'))
    (hl : ∀ {t}, AtD Keep L g x d t → Inv L g d →
      ∃ t', execPath Assumptions.all L g path (PTX.next t) = some t' ∧
        AtD Keep L g x d' t' ∧ Inv L g d') :
    (Mach).StepAt d :=
  Step.stepAt_next (C := Mach) hcode hloc hg htbl
    (fun _ _ hf => hfire hf) (fun ha hi _ => ⟨hn _, hl ha hi⟩)

private theorem smr_next {pc : Nat} {inc : Bool} {n : Nat} {ins : Instr} {t u : TState} {e : Event}
    (hop : ins.op = .setMaxReg inc n) (hv : SetMaxNReg.validCount n = true)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e (some u)) : u = PTX.next t := by
  rw [hop, setMaxReg_tmpl hv] at hf
  obtain ⟨_, _, hu⟩ := hf
  exact Option.some.inj hu

private theorem not_dealloc {s : Site} (h : s ≠ .exitDealloc) :
    Inv L g ⟨s, n⟩ := fun h' => absurd h' h

theorem head_step : (Mach).StepAt ⟨.head, n⟩ :=
  adv_step (d' := ⟨.sync, n⟩) (path := []) code_setMaxReg_4 rfl rfl Step.checkCodeTable_nil
    (smr_next rfl (by decide)) (fun _ => rfl)
    (fun h _ => ⟨_, rfl, at_next h rfl id, not_dealloc (by decide)⟩)

theorem idleDec_step : (Mach).StepAt ⟨.idleDec, n⟩ :=
  adv_step (d' := ⟨.idleSync, n⟩) (path := []) code_setMaxReg_2 rfl rfl Step.checkCodeTable_nil
    (smr_next rfl (by decide)) (fun _ => rfl)
    (fun h _ => ⟨_, rfl, at_next h rfl id, not_dealloc (by decide)⟩)

theorem idleSync_step : (Mach).StepAt ⟨.idleSync, n⟩ :=
  adv_step (d' := ⟨.idleSyncAgain, n⟩) (path := []) code_bar_25 rfl rfl Step.checkCodeTable_nil
    (fires_async_next (op := instr_bar_25.op) trivial) (fun _ => rfl)
    (fun h _ => ⟨_, rfl, at_next h rfl id, not_dealloc (by decide)⟩)

theorem idleSyncAgain_step : (Mach).StepAt ⟨.idleSyncAgain, n⟩ :=
  adv_step (d' := ⟨.idleInc, n⟩) (path := []) code_bar_26 rfl rfl Step.checkCodeTable_nil
    (fires_async_next (op := instr_bar_26.op) trivial) (fun _ => rfl)
    (fun h _ => ⟨_, rfl, at_next h rfl id, not_dealloc (by decide)⟩)

theorem idleInc_step : (Mach).StepAt ⟨.idleInc, n⟩ :=
  adv_step (d' := ⟨.head, n + 1⟩) (path := []) code_setMaxReg_3 rfl rfl Step.checkCodeTable_nil
    (smr_next rfl (by decide)) (fun _ => rfl)
    (fun h _ => ⟨_, rfl, at_next h rfl id, not_dealloc (by decide)⟩)

theorem badSync_step : (Mach).StepAt ⟨.badSync, n⟩ :=
  adv_step (d' := ⟨.badSyncAgain, n⟩) (path := []) code_bar_42 rfl rfl Step.checkCodeTable_nil
    (fires_async_next (op := instr_bar_42.op) trivial) (fun _ => rfl)
    (fun h _ => ⟨_, rfl, at_next h rfl id, not_dealloc (by decide)⟩)

theorem badSyncAgain_step : (Mach).StepAt ⟨.badSyncAgain, n⟩ := by
  refine adv_step (d' := ⟨.head, n + 1⟩) code_bar_43 rfl rfl path_entry_337_ok
    (fires_async_next (op := instr_bar_43.op) trivial) (fun _ => rfl) ?_
  intro t h _
  obtain ⟨hpc, hs, ha, hf, hk, hr⟩ := h
  refine ⟨{ PTX.next t with pc := 2337 }, ?_, ⟨rfl, hs, ha, hf, hk, hr⟩, not_dealloc (by decide)⟩
  refine execPath_step (by simp [PTX.next, hpc, Site.pc])
    (execInstr_unguarded hf rfl ?_) rfl
  rw [local_core (by simp [PTX.next, hpc, Site.pc]) rfl rfl (by intro _ h; cases h)
    (by intro _ h; cases h)]
  rfl

theorem sync_step (hK : KeepStable Keep) :
    (Mach).StepAt ⟨.sync, n⟩ := by
  refine adv_step (d' := ⟨.read, n⟩) code_bar_27 rfl rfl path_entry_282_ok
    (fires_async_next (op := instr_bar_27.op) trivial) (fun _ => rfl) ?_
  intro t h _
  obtain ⟨hpc, hs, ha, hf, hk, h3, h465, h534⟩ := h
  rw [low_eq] at h3
  rw [word_eq] at h465
  rw [base_eq] at h534
  refine ⟨_, exec_add (by simp [PTX.next, hpc, Site.pc]) hf h534 h465, ?_,
    not_dealloc (by decide)⟩
  refine ⟨by simp [PTX.next, setReg, hpc, Site.pc], hs, ha, hf,
    keep_upd hK (.inl rfl) hk, ?_, ?_, ?_, ?_⟩ <;>
    simp only [low_eq, word_eq, base_eq, addr_eq, PTX.next, setReg, Function.update_apply] <;>
    simp [h3, h465, h534]

theorem read_step (hK : KeepStable Keep) :
    (Mach).StepAt ⟨.read, n⟩ := by
  refine Step.stepAt_of_event_path (C := Mach) (d := ⟨.read, n⟩)
    (M := fun t => .read { loc := ⟨.shared, g / L.block,
      ((L.sharedBase + x) % 2 ^ 32 + 213332) % 2 ^ 32⟩, size := 1 }
      (afterAccessLoad t (.zero 32) 8 [535])) code_load_203 rfl rfl ?_ ?_
  · intro t ha _
    have h536 : t.regs 536 = some (b32 ((L.sharedBase + x) % 2 ^ 32)) := by
      have := ha.2.2.2.2.2.2.2.2
      rwa [addr_eq] at this
    exact read_tmpl code_load_203 ha.2.1 h536 (Nat.mod_lt _ (by decide))
  · intro t e u ha _ hf
    obtain ⟨bs, -, rfl, hu⟩ := hf
    obtain rfl := Option.some.inj hu
    have hn : ∀ p a, (Mach).next ⟨.read, n⟩ ⟨p, .rd a bs⟩ =
        (readTarget bs).map fun s => some ⟨s, n⟩ := fun _ _ => rfl
    rcases read_cases ha.2.1 ha.2.2.1 bs with ⟨f, hfault, hrt⟩ | ⟨k, hk, hrt, heq⟩
    · exact Step.Post.fault (C := Mach) (by rw [hn, hrt]; rfl) hfault
    · rw [heq]
      have upc : (PTX.next (setReg t 535 (b32 k))).pc = 2341 := by
        simp [PTX.next, setReg, ha.1, Site.pc]
      have uf : (PTX.next (setReg t 535 (b32 k))).fault = none := ha.2.2.2.1
      have ur : (PTX.next (setReg t 535 (b32 k))).regs 535 = some (b32 k) := by
        simp [PTX.next, setReg]
      by_cases hbad : 3 < k
      · have ht : target k = .badSync := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
          rfl
        refine Step.Post.lands (C := Mach) (d' := ⟨.badSync, n⟩)
          (path := path_entry_283) ?_ path_entry_283_ok
          ⟨_, exec_bad upc uf ur hk hbad, ?_, not_dealloc (by decide)⟩
        · rw [hn, hrt, ht]
          rfl
        · exact atD_after_read hK ha (k := k) (c := true) rfl ha.2.1 ha.2.2.1 ha.2.2.2.1 rfl
            (.inr (.inr (.inr (.inr rfl))))
      · have hk3 : k ≤ 3 := by omega
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        have htgt : [2344, 2422, 2333, 2853][k]? = some (target k).pc := by
          rcases hcases with rfl | rfl | rfl | rfl <;> rfl
        have hs : target k = .loaderEntry ∨ target k = .mmaEntry ∨ target k = .idleDec ∨
            target k = .exitSync ∨ target k = .badSync := by
          rcases hcases with rfl | rfl | rfl | rfl <;> simp [target]
        have hne : target k ≠ .exitDealloc := by
          rcases hcases with rfl | rfl | rfl | rfl <;> simp [target]
        refine Step.Post.lands (C := Mach) (d' := ⟨target k, n⟩)
          (path := path_entry_283 ++ path_entry_284) ?_
          (Step.checkCodeTable_append path_entry_283_ok path_entry_284_ok)
          ⟨_, exec_good upc uf ur hk3 htgt, ?_, not_dealloc hne⟩
        · rw [hn, hrt]
          rfl
        · exact atD_after_read hK ha (k := k) (c := false) rfl rfl rfl ha.2.2.2.1 rfl hs

theorem exitSync_step : (Mach).StepAt ⟨.exitSync, n⟩ := by
  by_cases hlow : g % L.block < 32
  · refine adv_step (d' := ⟨.exitDealloc, n⟩) (path := []) code_bar_47 rfl rfl
      Step.checkCodeTable_nil (fires_async_next (op := instr_bar_47.op) trivial)
      (fun _ => by simp [next, hlow]) ?_
    intro t h _
    obtain ⟨hpc, hs, ha, hf, hk, h3⟩ := h
    refine ⟨_, rfl, ⟨by simp [PTX.next, hpc, Site.pc], hs, ha, hf, hk, ?_⟩, fun _ => hlow⟩
    have h3' : t.regs regLow = some (.pred (decide (g % L.block < 32))) := h3
    show (PTX.next t).regs regLow = some (.pred true)
    simpa [PTX.next, hlow] using h3'
  · refine adv_step (d' := ⟨.ret, n⟩) (path := [(pc_tc_17, instr_tc_17)]) code_bar_47 rfl rfl
      (Step.checkCodeTable_cons code_tc_17 Step.checkCodeTable_nil)
      (fires_async_next (op := instr_bar_47.op) trivial) (fun _ => by simp [next, hlow]) ?_
    intro t h _
    obtain ⟨hpc, hs, ha, hf, hk, h3⟩ := h
    have h3' : t.regs regLow = some (.pred (decide (g % L.block < 32))) := h3
    rw [low_eq] at h3'
    refine ⟨PTX.skip (PTX.next t), ?_,
      ⟨by simp [PTX.skip, PTX.next, hpc, Site.pc], rfl, rfl, hf, hk, trivial⟩,
      not_dealloc (by decide)⟩
    exact execPath_cons_some (by simp [PTX.next, hpc, Site.pc])
      (execInstr_guarded_false (p := 3) (neg := false) (b := false) hf
        (by simpa [PTX.next, hlow] using h3') rfl)

theorem exitDealloc_step : (Mach).StepAt ⟨.exitDealloc, n⟩ :=
  adv_step (d' := ⟨.ret, n⟩) (path := []) code_tc_17 rfl
    (by show some (3, false) = some (regLow, false); rw [low_eq]) Step.checkCodeTable_nil
    (fires_async_next (op := instr_tc_17.op) trivial) (fun _ => rfl)
    (fun h _ => ⟨_, rfl, ⟨by simp [PTX.next, h.1, Site.pc], h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, trivial⟩, not_dealloc (by decide)⟩)

theorem ret_step : (Mach).StepAt ⟨.ret, n⟩ :=
  Step.stepAt_exit (C := Mach) (d := ⟨.ret, n⟩) code_exit_0 (.inl rfl) rfl

/-- The loader entry is an exit of the fragment: the machine stops following it. -/
theorem loaderEntry_step : (Mach).StepAt ⟨.loaderEntry, n⟩ :=
  Step.stepAt_of_post (C := Mach) (d := ⟨.loaderEntry, n⟩) code_setMaxReg_5
    rfl rfl (fun _ _ _ => Step.Post.stop rfl)

/-- The MMA entry is an exit of the fragment: the machine stops following it. -/
theorem mmaEntry_step : (Mach).StepAt ⟨.mmaEntry, n⟩ :=
  Step.stepAt_of_post (C := Mach) (d := ⟨.mmaEntry, n⟩) code_setMaxReg_7
    rfl rfl (fun _ _ _ => Step.Post.stop rfl)

end Steps

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Dispatch

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Dispatch
open PTX PTX.V5

/-- **Every dispatch state satisfies its site obligation** in either safety mode, for any
received warp word and a `Keep` predicate the loop's writes preserve. -/
theorem stepAtM {mode : SafetyMode} {Keep : (Nat → Option Value) → Prop} {L : Launch}
    {g x round : Nat} (hK : KeepStable Keep) (d : D) :
    ((machine Keep L g x round).toMode mode).StepAt d := by
  obtain ⟨s, n⟩ := d
  cases s
  case head => exact head_step
  case sync => exact sync_step hK
  case read => exact read_step hK
  case idleDec => exact idleDec_step
  case idleSync => exact idleSync_step
  case idleSyncAgain => exact idleSyncAgain_step
  case idleInc => exact idleInc_step
  case badSync => exact badSync_step
  case badSyncAgain => exact badSyncAgain_step
  case loaderEntry => exact loaderEntry_step
  case mmaEntry => exact mmaEntry_step
  case exitSync => exact exitSync_step
  case exitDealloc => exact exitDealloc_step
  case ret => exact ret_step

/-- **Every dispatch state satisfies its site obligation**, for any received warp word and a
`Keep` predicate the loop's writes preserve. -/
theorem stepAt {Keep : (Nat → Option Value) → Prop} {L : Launch} {g x round : Nat}
    (hK : KeepStable Keep) (d : D) :
    (machine Keep L g x round).StepAt d :=
  stepAtM (mode := .deferred) hK d

/-- **Every dispatch step is strict**: the dispatch never defers undefined behaviour. -/
theorem stepFor {Keep : (Nat → Option Value) → Prop} {L : Launch} {g x round : Nat}
    (hK : KeepStable Keep) (d : D) (e : Event) :
    (machine Keep L g x round).StepFor d e :=
  fun ins ha hi hc hf => (stepAtM (mode := .inline) (round := round) hK d).step ins ha hi hc hf

end PTX.Kernels.InklingRelDecode.Proof.Ref.Dispatch
end
