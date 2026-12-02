-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Base

/-! ## Ref.SoftmaxV5Cross -/

section

public section

/-! # Crossing tools of the softmax code (`Ref/SoftmaxV5Cross.lean`)

The register predicates the crossings carry, their stability across havoc stretches, the frame of
an evaluated path, and the hand-off inputs read from the frame. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

noncomputable section

variable {L : Launch} {g : Nat}

/-! ## Stability -/

theorem stable_frame {keep : List Nat} {R0 : Nat → Option Value} :
    Stable keep softmaxWrites (fun R => Frame R0 { regs := R }) :=
  fun _ _ _ hW hF r hr => (hW r hr).trans (hF r hr)

theorem stable_and {keep W : List Nat} {P Q : (Nat → Option Value) → Prop}
    (hP : Stable keep W P) (hQ : Stable keep W Q) : Stable keep W (fun R => P R ∧ Q R) :=
  fun R R' hk hW h => ⟨hP R R' hk hW h.1, hQ R R' hk hW h.2⟩

theorem stable_reg {keep W : List Nat} {r : Nat} {v : Value} (hr : r ∈ keep) :
    Stable keep W (fun R => R r = some v) :=
  fun _ _ hk _ h => (hk r hr).trans h

theorem stable_true {keep W : List Nat} : Stable keep W (fun _ => True) :=
  fun _ _ _ _ _ => trivial

/-! ## The frame of an evaluated path -/

/-- The registers a path may write. -/
@[expose] def pathWrites (p : List (Nat × Instr)) : List Nat :=
  p.flatMap fun e => Proof.writesRegs e.2.op

/-- An evaluated path changes no register outside its writes. -/
theorem execPath_frame : ∀ {p : List (Nat × Instr)} {t u : TState},
    execPath [] L g p t = some u → ∀ r, r ∉ pathWrites p → u.regs r = t.regs r
  | [], t, u, h, r, _ => by simp only [execPath, Option.some.injEq] at h; subst h; rfl
  | (pc, ins) :: rest, t, u, h, r, hr => by
    simp only [pathWrites, List.flatMap_cons, List.mem_append, not_or] at hr
    simp only [execPath] at h
    split_ifs at h with hpc
    cases h1 : execInstr [] L g ins t with
    | none => simp [h1] at h
    | some t1 =>
      simp only [h1, Option.bind_some] at h
      rw [execPath_frame h r hr.2]
      unfold execInstr at h1
      split at h1
      · cases h1
      · split at h1
        · cases h1
        · simp only [Option.some.injEq] at h1; subst h1; rfl
        · split at h1
          · split at h1
            · rename_i t' hex
              simp only [Option.some.injEq] at h1; subst h1
              rw [execLocalA_nil] at hex
              exact (Proof.execLocal_frame hex).regs r hr.1
            · cases h1
          · cases h1

/-- The writes of a certified path inside the softmax code are softmax writes. -/
theorem pathWrites_sub {p : List (Nat × Instr)} (htab : checkCodeTable kernel p)
    (hreg : ∀ e ∈ p, e.1 ∈ regionPcs) : ∀ r ∈ pathWrites p, r ∈ softmaxWrites := by
  intro r hr
  obtain ⟨⟨pc, ins⟩, he, hw⟩ := List.mem_flatMap.mp hr
  have hc : kernel.code[pc]? = some ins := codeTable_getElem? htab he
  have hi : instrAt pc = ins := by simp [instrAt, hc]
  exact mem_writes (hreg _ he) (by rw [hi]; exact List.mem_append_left _ hw)

/-- **A crossing by an evaluated path**: the frame and the stable facts of `keep` survive, and the
evaluation proves the new facts. -/
theorem seg_eval {a b : Nat} {p : List (Nat × Instr)} {keep : List Nat}
    {C Q : (Nat → Option Value) → Prop} {R0 : Nat → Option Value}
    (htab : checkCodeTable kernel p)
    (hplain : p.all (fun e => !(Assumptions.emuSites.contains e.1) && plainOp e.2.op) = true)
    (hreg : ∀ e ∈ p, e.1 ∈ regionPcs)
    (hkeep : ∀ r ∈ keep, r ∉ pathWrites p) (hC : Stable keep softmaxWrites C)
    (h : ∀ t : TState, t.pc = a → t.sub = 0 → t.acc = [] → t.fault = none →
      Frame R0 t → C t.regs →
      ∃ u, execPath [] L g p t = some u ∧ u.pc = b ∧ u.sub = 0 ∧ u.acc = [] ∧
        u.fault = none ∧ Q u.regs) :
    SegL L g a b (fun R => Frame R0 { regs := R } ∧ C R)
      (fun R => Frame R0 { regs := R } ∧ C R ∧ Q R) := by
  apply seg_pathL htab hplain
  intro t hpc hs ha hf ⟨hF, hc⟩
  obtain ⟨u, hx, h1, h2, h3, h4, hq⟩ := h t hpc hs ha hf hF hc
  have fr := execPath_frame hx
  have sub := pathWrites_sub htab hreg
  refine ⟨u, hx, h1, h2, h3, h4, ?_, ?_, hq⟩
  · intro r hr
    rw [fr r (fun hm => hr (sub r hm))]
    exact hF r hr
  · exact hC _ _ (fun r hr => fr r (hkeep r hr))
      (fun r hr => fr r (fun hm => hr (sub r hm))) hc

/-! ## The hand-off inputs -/

/-- The prologue's registers the softmax code reads are never written by it. -/
theorem inputs_fresh :
    [462, 481, 478, 483, 486, 487, 532, 490, 177, 463, 491, 666, 623].all
      (fun r => !softmaxWrites.contains r) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  have hn := not_written_of_scans hr (by decide +kernel) (by decide +kernel)
  simpa only [Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem, decide_eq_false_iff_not]
    using hn

theorem input_fresh {r : Nat} (hr : r ∈ [462, 481, 478, 483, 486, 487, 532, 490, 177, 463, 491,
    666, 623]) : r ∉ softmaxWrites := by
  intro hm
  have := List.all_eq_true.mp inputs_fresh r hr
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hm] at this
  cases this

theorem input_regs {e : Entry} {R0 : Nat → Option Value} {R : Nat → Option Value}
    (hE : EntryRegs e L g R0) (hF : Frame R0 { regs := R }) :
    R 462 = some (b32 (g % L.block)) ∧ R 481 = some (b32 e.qlen) ∧
    R 478 = some (b32 e.split) ∧ R 483 = some (b32 e.nbias) ∧
    R 486 = some (b32 e.blocks) ∧ R 487 = some (b32 e.limit) ∧
    R 532 = some (b32 e.splits) ∧ R 490 = some (b32 e.head) ∧
    R 177 = some (.pred (decide (g % L.block % 128 = 0))) := by
  have hw : ∀ r ∈ [462, 481, 478, 483, 486, 487, 532, 490, 177], r ∉ softmaxWrites :=
    fun r hr => input_fresh (by simp at hr ⊢; omega)
  have e1 := hE.tid; have e2 := hE.qlen; have e3 := hE.split; have e4 := hE.nbias
  have e5 := hE.blocks; have e6 := hE.limit; have e7 := hE.splits; have e8 := hE.head
  have e9 := hE.lead
  soft_regs
  exact ⟨(hF _ (hw _ (by simp))).trans e1, (hF _ (hw _ (by simp))).trans e2,
    (hF _ (hw _ (by simp))).trans e3, (hF _ (hw _ (by simp))).trans e4,
    (hF _ (hw _ (by simp))).trans e5, (hF _ (hw _ (by simp))).trans e6,
    (hF _ (hw _ (by simp))).trans e7, (hF _ (hw _ (by simp))).trans e8,
    (hF _ (hw _ (by simp))).trans e9⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end
