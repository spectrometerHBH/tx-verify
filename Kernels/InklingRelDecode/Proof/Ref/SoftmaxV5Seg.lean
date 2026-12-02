-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.V5.Cert.ShardLookup
public import Kernels.InklingRelDecode.Proof.Ref.Softmax
public import Kernels.InklingRelDecode.Proof.Lib.RuleFrame
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip

/-! ## Ref.SoftmaxV5Seg -/

section

public section

/-! # Local crossings of the softmax code (`Ref/SoftmaxV5Seg.lean`)

The native softmax machine is `.deferred`: a crossing between two sites may end in undefined
behaviour, which the execution level discharges. `Seg a b P Q` states that from every state at
`a` whose registers satisfy `P`, local steps reach a state at `b` whose registers satisfy `Q`, or
a state whose next event is undefined behaviour.

`havoc` crosses a stretch of local code whose values the machine does not track (the score,
maximum, exponential, sum and conversion code, the bias addresses): it checks in one pass that
the stretch only branches forward inside itself, writes none of the `keep` registers, skips
guarded events whose guard is known to be false, and lands every software `exp2` segment inside
the stretch. A predicate of the registers that only depends on `keep` and on the registers outside
the softmax write set then survives the stretch. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert

noncomputable section

variable {L : Launch} {g : Nat}

/-! ## Crossings -/

/-- From `t`, local steps reach a state at `b` whose registers satisfy `Q`, or undefined
behaviour. -/
@[expose] def Reaches (L : Launch) (g : Nat) (t : TState) (b : Nat)
    (Q : (Nat → Option Value) → Prop) : Prop :=
  ∃ u, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u ∧
    ((u.pc = b ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = none ∧ Q u.regs) ∨
      ∃ f, out kernel Assumptions.all L g u = .ev (.ub f))

/-- A crossing from `a` to `b`. -/
@[expose] def Seg (L : Launch) (g : Nat) (a b : Nat) (P Q : (Nat → Option Value) → Prop) :
    Prop :=
  ∀ t : TState, t.pc = a → t.sub = 0 → t.acc = [] → t.fault = none → P t.regs → Reaches L g t b Q

theorem Seg.refl {a : Nat} {P Q : (Nat → Option Value) → Prop} (h : ∀ r, P r → Q r) :
    Seg L g a a P Q :=
  fun t hpc hs ha hf hp => ⟨t, .refl, .inl ⟨hpc, hs, ha, hf, h _ hp⟩⟩

theorem Reaches.comp {t : TState} {b c : Nat} {Q R : (Nat → Option Value) → Prop}
    (h : Reaches L g t b Q) (h' : Seg L g b c Q R) : Reaches L g t c R := by
  obtain ⟨u, hu, hq | hub⟩ := h
  · obtain ⟨hpc, hs, ha, hf, hq⟩ := hq
    obtain ⟨v, hv, hr⟩ := h' u hpc hs ha hf hq
    exact ⟨v, hu.trans hv, hr⟩
  · exact ⟨u, hu, .inr hub⟩

theorem Seg.comp {a b c : Nat} {P Q R : (Nat → Option Value) → Prop}
    (h : Seg L g a b P Q) (h' : Seg L g b c Q R) : Seg L g a c P R :=
  fun t hpc hs ha hf hp => (h t hpc hs ha hf hp).comp h'

theorem Seg.mono {a b : Nat} {P P' Q Q' : (Nat → Option Value) → Prop}
    (h : Seg L g a b P Q) (hp : ∀ r, P' r → P r) (hq : ∀ r, Q r → Q' r) : Seg L g a b P' Q' := by
  intro t hpc hs ha hf hp'
  obtain ⟨u, hu, ⟨h1, h2, h3, h4, h5⟩ | hub⟩ := h t hpc hs ha hf (hp _ hp')
  · exact ⟨u, hu, .inl ⟨h1, h2, h3, h4, hq _ h5⟩⟩
  · exact ⟨u, hu, .inr hub⟩

/-- A crossing that ends in a case split on its inputs. -/
theorem Seg.cases {a b : Nat} {P Q : (Nat → Option Value) → Prop} (c : Prop)
    (h1 : c → Seg L g a b P Q) (h2 : ¬ c → Seg L g a b P Q) : Seg L g a b P Q := by
  by_cases hc : c
  · exact h1 hc
  · exact h2 hc

/-- Undefined behaviour at the current state. -/
theorem reaches_ub {t : TState} {b : Nat} {Q : (Nat → Option Value) → Prop} {f : Fault}
    (h : out kernel Assumptions.all L g t = .ev (.ub f)) : Reaches L g t b Q :=
  ⟨t, .refl, .inr ⟨f, h⟩⟩

/-- One local step, then a crossing. -/
theorem reaches_tau {t u : TState} {b : Nat} {Q : (Nat → Option Value) → Prop}
    (h : out kernel Assumptions.all L g t = .tau u) (hu : Reaches L g u b Q) :
    Reaches L g t b Q := by
  obtain ⟨v, hv, hr⟩ := hu
  exact ⟨v, .head h hv, hr⟩

/-! ## Software `exp2` segments -/

/-- The landing pc and clobbered registers of a successful assumption segment. -/
structure Hook where
  stop : Nat
  writes : List Nat

/-- A table that accounts for every segment an assumption selects at a scalar boundary. -/
@[expose] def Hooks (L : Launch) (g : Nat) (tab : Nat → Option Hook) : Prop :=
  ∀ t a u, t.sub = 0 → t.acc = [] → a ∈ Assumptions.all → a.segmentRule L g t = some (.ok u) →
    ∃ h, tab t.pc = some h ∧ u.pc = h.stop ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = t.fault ∧
      ∀ r, r ∉ h.writes → u.regs r = t.regs r

/-- The software `exp2` instances: the template assignment fixes the clobber set even when the
input faults. -/
@[expose] def hooks (pc : Nat) : Option Hook := do
  guard (Assumptions.emuSites.contains pc)
  let asg ← Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop pc) []
  return ⟨pc + 11, Assumptions.emuWrites.map (Assumptions.emuReg asg)⟩

private theorem foldl_update_other {β : Type} {f : β → Nat} {v : β → Option Value}
    {rs : Nat → Option Value} {r : Nat} :
    ∀ l : List β, (∀ x ∈ l, f x ≠ r) →
      (l.foldl (fun rs x => Function.update rs (f x) (v x)) rs) r = rs r
  | [], _ => rfl
  | x :: l, h => by
    rw [List.foldl_cons, foldl_update_other l (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      Function.update_of_ne (h x (by simp)).symm]

private theorem execEmu_spec {t u : TState} {asg : List (Assumptions.EmuSlot × Nat)}
    (h : Assumptions.execEmu asg t = some (.ok u)) :
    u.pc = t.pc + 11 ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = t.fault ∧
      ∀ r, r ∉ Assumptions.emuWrites.map (Assumptions.emuReg asg) →
      u.regs r = t.regs r := by
  unfold Assumptions.execEmu Assumption.bindRead at h
  split at h
  · cases h
  · cases h
  · simp only [Option.some.injEq] at h
    split_ifs at h
    all_goals cases h
    all_goals
      refine ⟨rfl, rfl, rfl, rfl, fun r hr => ?_⟩
      have hy : r ≠ Assumptions.emuReg asg .y := fun he => hr (List.mem_map.mpr
        ⟨.y, by simp [Assumptions.emuWrites], he.symm⟩)
      simp only
      rw [Function.update_of_ne hy]
      exact foldl_update_other (f := Assumptions.emuReg asg) (v := fun _ => none) _
        (fun s hs he => hr (List.mem_map.mpr ⟨s, hs, he⟩))

theorem hooks_ok : Hooks L g hooks := by
  intro t a u hs ha hm h
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases h
  change (if Assumptions.emuSites.contains t.pc ∧ t.sub = 0 ∧ t.acc.isEmpty then
    (Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop t.pc) []).bind
      (Assumptions.execEmu · t) else none) = some (.ok u) at h
  split at h
  · rename_i active
    obtain ⟨asg, hm, he⟩ := Option.bind_eq_some_iff.mp h
    have hin : t.pc ∈ Assumptions.emuSites := by simpa using active.1
    exact ⟨⟨t.pc + 11, Assumptions.emuWrites.map (Assumptions.emuReg asg)⟩,
      by simp [hooks, guard, hin, hm], execEmu_spec he⟩
  · cases h

theorem rulesFrame : Proof.RulesFrame Assumptions.all := Lib.rulesFrame

theorem localFrameOfRule {t u : TState} {op : Op}
    (h : execLocalRule Assumptions.all L g t op = .ok u) : Proof.LocalFrame op t u := by
  unfold execLocalRule at h
  split at h
  · rename_i v hv
    obtain ⟨a, ha, hr⟩ := List.exists_of_findSome?_eq_some hv
    exact rulesFrame a ha L g t op u (h ▸ hr)
  · exact Proof.execLocal_frame h

/-! ## The havoc crossing -/

/-- A forward branch inside the stretch, or a straight instruction. -/
@[expose] def forward (op : Op) (pc b : Nat) : Bool :=
  match op with
  | .bra target _ => decide (pc < target) && decide (target ≤ b)
  | .brx .. => false
  | _ => true

/-- One instruction of a checked stretch. -/
@[expose] def checkIns (tab : Nat → Option Hook) (keep : List Nat) (offs : List (Nat × Bool))
    (b pc : Nat) (ins : Instr) : Bool :=
  if ins.op.isLocal then
    forward ins.op pc b && (Proof.writesRegs ins.op).all (fun r => !keep.contains r) &&
      match tab pc with
      | none => true
      | some h => decide (pc < h.stop) && decide (h.stop ≤ b) &&
          h.writes.all (fun r => !keep.contains r)
  else match ins.guard with
    | some x => offs.contains x
    | none => false

/-- Check a decoded stretch in one pass. -/
@[expose] def check (tab : Nat → Option Hook) (keep : List Nat) (offs : List (Nat × Bool))
    (a b : Nat) (ops : List Instr) : Bool :=
  (ops.zipIdx a).all fun (ins, pc) => checkIns tab keep offs b pc ins

private theorem lands {op : Op} {t u : TState} {b : Nat} (hs : forward op t.pc b = true)
    (h : Proof.LocalFrame op t u) : t.pc < u.pc ∧ u.pc ≤ b ∨ u.pc = t.pc + 1 := by
  rcases h.pc with h | h
  · unfold Proof.nextPc at h
    split at h
    · simp only [forward, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact .inl ⟨h ▸ hs.1, h ▸ hs.2⟩
    · exact .inr h
  · unfold Proof.BrxTarget at h
    split at h
    · simp [forward] at hs
    · exact h.elim

/-- The stability of a register predicate across a stretch that writes no `keep` register and
nothing outside `W`. -/
@[expose] def Stable (keep W : List Nat) (P : (Nat → Option Value) → Prop) : Prop :=
  ∀ R R', (∀ r ∈ keep, R' r = R r) → (∀ r, r ∉ W → R' r = R r) → P R → P R'

private theorem not_mem_of_all {keep : List Nat} {l : List Nat}
    (h : l.all (fun r => !keep.contains r) = true) {r : Nat} (hr : r ∈ keep) : r ∉ l := by
  intro hm
  have := List.all_eq_true.mp h r hm
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hr] at this
  cases this

/-- **The havoc crossing.** -/
theorem havoc_from {tab : Nat → Option Hook} {keep W : List Nat} {offs : List (Nat × Bool)}
    {a b : Nat} {P : (Nat → Option Value) → Prop}
    (hh : Hooks L g tab) (hlen : b ≤ kernel.code.length)
    (hc : check tab keep offs a b ((kernel.code.drop a).take (b - a)) = true)
    (hW : ∀ pc, a ≤ pc → pc < b → ∀ r ∈ Proof.writesRegs (instrAt pc).op, r ∈ W)
    (hWh : ∀ pc h, a ≤ pc → pc < b → tab pc = some h → ∀ r ∈ h.writes, r ∈ W)
    (hP : Stable keep W P) (hoff : ∀ R, P R → ∀ x ∈ offs, R x.1 = some (.pred x.2))
    {t : TState} (ha : a ≤ t.pc) (hb : t.pc ≤ b) (hs : t.sub = 0) (hacc : t.acc = [])
    (hf : t.fault = none) (hp : P t.regs) : Reaches L g t b P := by
  by_cases he : t.pc = b
  · exact ⟨t, .refl, .inl ⟨he, hs, hacc, hf, hp⟩⟩
  have hlt : t.pc < b := by omega
  let ins := kernel.code[t.pc]'(by omega)
  have hcode : kernel.code[t.pc]? = some ins := List.getElem?_eq_getElem (by omega)
  have hinstr : instrAt t.pc = ins := by simp [instrAt, hcode]
  have hm : (ins, t.pc) ∈ (((kernel.code.drop a).take (b - a)).zipIdx a) := by
    apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
    refine ⟨ha, ?_⟩
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le ha]
    exact hcode
  have hck := List.all_eq_true.mp hc _ hm
  simp only [checkIns] at hck
  have hWt : ∀ r ∈ Proof.writesRegs ins.op, r ∈ W := hinstr ▸ hW t.pc ha hlt
  -- the continuation from a state after one step
  have cont : ∀ u : TState, out kernel Assumptions.all L g t = .tau u → t.pc < u.pc →
      u.pc ≤ b → u.sub = 0 → u.acc = [] → u.fault = none → P u.regs → Reaches L g t b P := by
    intro u hout h1 h2 h3 h4 h5 h6
    exact reaches_tau hout
      (havoc_from hh hlen hc hW hWh hP hoff (by omega) h2 h3 h4 h5 h6)
  split at hck
  · rename_i hloc
    obtain ⟨⟨hfw, hwk⟩, hhook⟩ := by simpa only [Bool.and_eq_true] using hck
    cases hg : guardHolds t ins.guard with
    | error f =>
      exact reaches_ub (f := f) (by simp [out, hf, hcode, hg])
    | ok gb =>
      cases gb with
      | false =>
        refine cont (skip t) (by simp [out, hf, hcode, hg]) (by simp [skip]) (by simp [skip]; omega)
          rfl rfl (by simp [skip, hf]) (by simpa [skip] using hp)
      | true =>
        cases hex : execLocalA Assumptions.all L g t ins.op with
        | error f =>
          exact reaches_ub (f := f) (by simp [out, hf, hcode, hg, hloc, hex])
        | ok u =>
          have hout : out kernel Assumptions.all L g t = .tau u := by
            simp [out, hf, hcode, hg, hloc, hex]
          unfold execLocalA at hex
          split at hex
          · rename_i v hv
            obtain ⟨asmp, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
            obtain ⟨h, htab, hpc, hsub, hacc', hfu, hreg⟩ :=
              hh t asmp u hs hacc ham (hex ▸ hr)
            simp only [htab, Bool.and_eq_true, decide_eq_true_eq] at hhook
            refine cont u hout (hpc ▸ hhook.1.1) (hpc ▸ hhook.1.2) hsub hacc' (hfu.trans hf) ?_
            refine hP _ _ (fun r hr => hreg r (not_mem_of_all hhook.2 hr)) (fun r hr => ?_) hp
            exact hreg r (fun hm => hr (hWh t.pc h ha hlt htab r hm))
          · have frame := localFrameOfRule hex
            have hregs : P u.regs := by
              refine hP _ _ (fun r hr => frame.regs r (not_mem_of_all hwk hr)) (fun r hr => ?_) hp
              exact frame.regs r (fun hm => hr (hWt r hm))
            rcases lands hfw frame with ⟨h1, h2⟩ | h1
            · exact cont u hout h1 h2 (frame.sub.trans hs) (frame.acc.trans hacc)
                (frame.fault.trans hf) hregs
            · exact cont u hout (by omega) (by omega) (frame.sub.trans hs) (frame.acc.trans hacc)
                (frame.fault.trans hf) hregs
  · rename_i hloc
    split at hck
    · rename_i x hx
      have hr := hoff _ hp x (List.contains_iff_mem.mp hck)
      obtain ⟨p, neg⟩ := x
      have hg : guardHolds t ins.guard = .ok false := by
        simp [hx, guardHolds, readReg, hr, bind, Except.bind, pure, Except.pure]
      refine cont (skip t) (by simp [out, hf, hcode, hg]) (by simp [skip]) (by simp [skip]; omega)
        rfl rfl (by simp [skip, hf]) (by simpa [skip] using hp)
    · cases hck
termination_by b - t.pc
decreasing_by omega

/-- **The havoc crossing** of a checked stretch from its first pc. -/
theorem havoc {tab : Nat → Option Hook} {keep W : List Nat} {offs : List (Nat × Bool)}
    {a b : Nat} {P : (Nat → Option Value) → Prop}
    (hh : Hooks L g tab) (hab : a ≤ b) (hlen : b ≤ kernel.code.length)
    (hc : check tab keep offs a b ((kernel.code.drop a).take (b - a)) = true)
    (hW : ∀ pc, a ≤ pc → pc < b → ∀ r ∈ Proof.writesRegs (instrAt pc).op, r ∈ W)
    (hWh : ∀ pc h, a ≤ pc → pc < b → tab pc = some h → ∀ r ∈ h.writes, r ∈ W)
    (hP : Stable keep W P) (hoff : ∀ R, P R → ∀ x ∈ offs, R x.1 = some (.pred x.2)) :
    Seg L g a b P P :=
  fun _ hpc hs ha hf hp =>
    havoc_from hh hlen hc hW hWh hP hoff (by omega) (by omega) hs ha hf hp

/-! ## Single steps and branches -/

theorem segFree_all {t : TState} (hpc : Assumptions.emuSites.contains t.pc = false) :
    ∀ a ∈ Assumptions.all, a.segmentRule L g t = none := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (have hn : t.pc ∉ Assumptions.emuSites := by simpa using hpc
       simp [Assumptions.swExp2, hn])

/-- The operations no assumption of the kernel reads: everything but floating operations and
conversions. -/
@[expose] def intTy : DType → Bool
  | .int _ _ => true
  | _ => false

/-- The operations no assumption of the kernel reads: everything but floating operations and
conversions with a floating type. -/
@[expose] def plainOp : Op → Bool
  | .float _ => false
  | .cvt c => intTy c.dst && intTy c.src
  | _ => true

private theorem cvt_int {op : Op} (hop : plainOp op = true) :
    ∀ c : CvtInstr, op = .cvt c → ∃ k w, c.dst = .int k w := by
  intro c hc
  subst hc
  simp only [plainOp, Bool.and_eq_true] at hop
  obtain ⟨h, -⟩ := hop
  cases hd : c.dst <;> simp_all [intTy]

private theorem localRule_all {t : TState} {op : Op} (hop : plainOp op = true) :
    ∀ a ∈ Assumptions.all, a.localRule L g t op = none := by
  have hc := cvt_int hop
  have h1 : Assumption.FloatForm.ofOp op = none := by
    cases op with
    | cvt c =>
      obtain ⟨k, w, hd⟩ := hc c rfl
      simp [Assumption.FloatForm.ofOp, CvtInstr.widenF16?, CvtInstr.packF16?, hd]
    | _ => simp_all [plainOp, Assumption.FloatForm.ofOp]
  have h2 : Assumption.ApproxForm.ofOp op = none := by
    cases op <;> simp_all [plainOp, Assumption.ApproxForm.ofOp]
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Assumptions.idealArith, Assumption.idealReal, h1]
  · simp [Assumptions.approx, Assumption.approxExact, h2]
  · rfl
  · simp only [Assumptions.lg2Exact]; split_ifs
    · cases op <;> simp_all [plainOp]
    · rfl
  · simp only [Assumptions.divFullExact]; split_ifs
    · cases op <;> simp_all [plainOp]
    · rfl
  · simp only [Assumptions.negExact]; split_ifs
    · cases op <;> simp_all [plainOp]
    · rfl
  · simp only [Assumptions.bf16Exact]
    cases op with
    | cvt c =>
      obtain ⟨k, w, hd⟩ := hc c rfl
      simp [hd]
    | _ => simp_all [plainOp]
  all_goals rfl

/-- Away from the software `exp2` instances a plain operation runs its Core rule. -/
theorem execLocalA_plain {t : TState} {op : Op}
    (hpc : Assumptions.emuSites.contains t.pc = false) (hop : plainOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op :=
  Core.execLocalA_of_noSeg_noRule (segFree_all hpc) (localRule_all hop)

/-- One unguarded local instruction whose outcome is known on the states of `P`. -/
theorem seg_one {pc : Nat} {op : Op} {P Q : (Nat → Option Value) → Prop}
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (h : ∀ t : TState, t.pc = pc → t.sub = 0 → t.acc = [] → t.fault = none → P t.regs →
      (∃ f, execLocalA Assumptions.all L g t op = .error f) ∨
      ∃ u, execLocalA Assumptions.all L g t op = .ok u ∧ u.pc = pc + 1 ∧ u.sub = 0 ∧
        u.acc = [] ∧ u.fault = none ∧ Q u.regs) :
    Seg L g pc (pc + 1) P Q := by
  intro t hpc hs ha hf hp
  have hc' : kernel.code[t.pc]? = some ⟨none, op⟩ := hpc ▸ hc
  rcases h t hpc hs ha hf hp with ⟨f, he⟩ | ⟨u, he, h1, h2, h3, h4, h5⟩
  · exact reaches_ub (f := f) (by simp [out, hf, hc', guardHolds, pure, Except.pure, hl, he])
  · exact reaches_tau (u := u) (by simp [out, hf, hc', guardHolds, pure, Except.pure, hl, he])
      ⟨u, .refl, .inl ⟨h1, h2, h3, h4, h5⟩⟩

/-- An unconditional branch. -/
theorem seg_jmp {pc target : Nat} {uni : Bool} {P : (Nat → Option Value) → Prop}
    (hc : kernel.code[pc]? = some ⟨none, .bra target uni⟩)
    (hemu : Assumptions.emuSites.contains pc = false) : Seg L g pc target P P := by
  intro t hpc hs ha hf hp
  have hc' : kernel.code[t.pc]? = some ⟨none, .bra target uni⟩ := hpc ▸ hc
  have he : execLocalA Assumptions.all L g t (.bra target uni) = .ok { t with pc := target } :=
    (execLocalA_plain (hpc ▸ hemu) rfl).trans rfl
  exact reaches_tau (u := { t with pc := target })
    (by simp [out, hf, hc', guardHolds, pure, Except.pure, Op.isLocal, he])
    ⟨_, .refl, .inl ⟨rfl, hs, ha, hf, hp⟩⟩

/-- A guarded branch whose predicate is known. -/
theorem seg_bra {pc target p : Nat} {neg uni : Bool} {P : (Nat → Option Value) → Prop} (b : Bool)
    (hc : kernel.code[pc]? = some ⟨some (p, neg), .bra target uni⟩)
    (hemu : Assumptions.emuSites.contains pc = false)
    (hP : ∀ R, P R → R p = some (.pred b)) :
    Seg L g pc (if (b != neg) = true then target else pc + 1) P P := by
  intro t hpc hs ha hf hp
  have hc' : kernel.code[t.pc]? = some ⟨some (p, neg), .bra target uni⟩ := hpc ▸ hc
  have hg : guardHolds t (some (p, neg)) = .ok (b != neg) := by
    simp [guardHolds, readReg, hP _ hp, bind, Except.bind, pure, Except.pure]
  cases hb : (b != neg)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact reaches_tau (u := skip t) (by simp [out, hf, hc', hg, hb])
      ⟨_, .refl, .inl ⟨by simp [skip, hpc], rfl, rfl, by simp [skip, hf], by simpa [skip]⟩⟩
  · have he : execLocalA Assumptions.all L g t (.bra target uni) = .ok { t with pc := target } :=
      (execLocalA_plain (hpc ▸ hemu) rfl).trans rfl
    simp only [↓reduceIte]
    exact reaches_tau (u := { t with pc := target })
      (by simp [out, hf, hc', hg, hb, Op.isLocal, he])
      ⟨_, .refl, .inl ⟨rfl, hs, ha, hf, hp⟩⟩

/-- A straight path of plain instructions evaluated by `execPath`. -/
theorem seg_path {a b : Nat} {p : List (Nat × Instr)} {P Q : (Nat → Option Value) → Prop}
    (htab : checkCodeTable kernel p)
    (hplain : p.all (fun e => !(Assumptions.emuSites.contains e.1) && plainOp e.2.op) = true)
    (h : ∀ t : TState, t.pc = a → t.sub = 0 → t.acc = [] → t.fault = none → P t.regs →
      ∃ u, execPath [] L g p t = some u ∧ u.pc = b ∧ u.sub = 0 ∧ u.acc = [] ∧
        u.fault = none ∧ Q u.regs) :
    Seg L g a b P Q := by
  intro t hpc hs ha hf hp
  obtain ⟨u, hx, h1, h2, h3, h4, h5⟩ := h t hpc hs ha hf hp
  have hx' : execPath Assumptions.all L g p t = some u := by
    rw [← hx]
    clear hx h hpc hs ha hf hp
    induction p generalizing t with
    | nil => rfl
    | cons e rest ih =>
      obtain ⟨pc, ins⟩ := e
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hplain
      obtain ⟨⟨h1, h2⟩, h3⟩ := hplain
      have htab' : checkCodeTable kernel rest := by
        simp only [checkCodeTable, List.map_cons, List.cons.injEq] at htab; exact htab.2
      simp only [execPath]
      split_ifs with hpc
      · have : execInstr Assumptions.all L g ins t = execInstr [] L g ins t := by
          simp only [execInstr, execLocalA_plain (L := L) (g := g) (hpc ▸ h1) h2,
            execLocalA_nil]
        rw [this]
        cases execInstr [] L g ins t with
        | none => rfl
        | some t1 => exact ih htab' h3 t1
      · rfl
  exact ⟨u, run_rtg (runPath_generic htab hx'), .inl ⟨h1, h2, h3, h4, h5⟩⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open LocalFacts (SegU)
open PTX PTX.Proof

/-- The retry branches are a single negated, uniform branch back to the poll. -/
theorem poll_branch {L g pc r target F} (pick : Bool)
    (hc : kernel.code[pc]? = some ⟨some (r,true),.bra target true⟩)
    (hs : Assumptions.emuSites.contains pc = false) :
    SegU kernel Assumptions.all L g pc ((r,.pred pick)::F) (if pick then pc+1 else target) F := by
  intro t ht
  obtain ⟨pc0, sub, acc, fault, hp, tail⟩ := ht
  obtain ⟨u, hrun, hu | ⟨f, hf⟩⟩ :=
    Ref.Softmax.seg_bra (L := L) (g := g)
      (P := fun R => R r = some (.pred pick) ∧ Holds R F)
      pick hc hs (fun _ h => h.1) t pc0 sub acc fault ⟨hp, tail⟩
  · obtain ⟨hpc, hsub, hacc, hft, -, htail⟩ := hu
    have hpc' : u.pc = (if pick then pc + 1 else target) := by cases pick <;> simpa using hpc
    exact .inl ⟨u, hrun, hpc', hsub, hacc, hft, htail⟩
  · exact .inr ⟨u, f, hrun, hf⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end
