-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.NotEvent
public import Lemmas.Execution.NoTma

@[expose] public section

/-! # A kernel without Tensor Core copy instructions issues no copy

A proof tool. Only a `tcgen05.cp` instruction fires a Tensor Core copy event; the other templates
a thread's next step can be (undefined behaviour, a skip) fire none. So a kernel whose code has no
`tcgen05.cp` (`Kernel.NoTcCp`, decided on the code) issues no copy in any consistent execution
(`noCp_of_consistent`), which is the premise of the obligation cover (`Descent.cover`). -/

namespace PTX

/-- The kernel's code has no Tensor Core copy instruction. -/
def Kernel.NoTcCp (K : Kernel) : Bool :=
  K.code.all fun ins => PTX.V5.opEventClass ins.op != .tcCp

namespace Flow

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

private theorem fires_notTcCp_op {pc : Nat} {t : TState} {op : Op} {e : Event}
    {o : Option TState} (hop : PTX.V5.opEventClass op != .tcCp)
    (hf : Fires pc (eventTmpl A L g t op) e o) {spec : TcCopy.Spec} :
    e.kind ≠ .tc (.cp spec) := by
  intro hk
  have hc := PTX.V5.fires_eventClass hf
  rw [hk] at hc
  cases h : PTX.V5.opEventClass op <;> simp_all [PTX.V5.EventInClass]

private theorem estep_notTcCp (hK : K.NoTcCp = true) {t : TState} {e : Event}
    {o : Option TState} (h : EStep K A L g t e o) {spec : TcCopy.Spec} :
    e.kind ≠ .tc (.cp spec) := by
  obtain ⟨m, hm, hf⟩ := h
  unfold out at hm
  split at hm
  · cases hm; intro hk; obtain ⟨rfl, -⟩ := hf; cases hk
  · split at hm
    · cases hm; intro hk; obtain ⟨rfl, -⟩ := hf; cases hk
    · rename_i ins hins
      split at hm
      · cases hm; intro hk; obtain ⟨rfl, -⟩ := hf; cases hk
      · cases hm
      · split at hm
        · split at hm
          · cases hm
          · cases hm; intro hk; obtain ⟨rfl, -⟩ := hf; cases hk
        · cases hm
          have hop := List.all_eq_true.mp hK ins (List.mem_of_getElem? hins)
          exact fires_notTcCp_op hop hf

/-- No event of a run of a kernel without copy instructions is a copy. -/
theorem run_notTcCp (hK : K.NoTcCp = true) {t : TState} {l : List Event} {o : Option TState}
    (h : Run K A L g t l o) :
    ∀ e ∈ l, ∀ spec, e.kind ≠ .tc (.cp spec) := by
  induction h with
  | nil => simp
  | step _ he _ ih =>
    intro e' h'
    rcases List.mem_cons.mp h' with rfl | h'
    · exact fun _ => estep_notTcCp hK he
    · exact ih e' h'
  | last _ he =>
    intro e' h'
    rcases List.mem_singleton.mp h' with rfl
    exact fun _ => estep_notTcCp hK he

end Flow

/-- **A kernel without copy instructions issues no Tensor Core copy.** -/
theorem noCp_of_consistent {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
    {X : Execution} (hK : K.NoTcCp = true) (hX : Consistent L K A mem0 X) :
    ∀ e spec, ¬ X.CpIssue e spec := by
  rintro v spec ⟨pc, hv⟩
  have hlt : v.2 < (X.tr v.1).length := by
    unfold Execution.get at hv; exact (List.getElem?_eq_some_iff.mp hv).1
  have hg : v.1 < L.threads := by
    by_contra hn; rw [hX.outside v.1 (by omega)] at hlt; simp at hlt
  obtain ⟨o, hr⟩ := hX.thr v.1 hg
  have hmem : (⟨pc, .tc (.cp spec)⟩ : Event) ∈ X.tr v.1 := by
    unfold Execution.get at hv; exact List.mem_of_getElem? hv
  exact Flow.run_notTcCp hK hr _ hmem spec rfl

end PTX
