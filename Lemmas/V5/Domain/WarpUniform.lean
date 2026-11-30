-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Assembly.Execution
public import Lemmas.Register.RegisterFrame
public import Lemmas.V5.Domain.Trace
public import Lemmas.V5.Kernel.Next
public import Lemmas.V5.NotEvent

@[expose] public section

/-! # Warp-uniform poll branches

The static check `pollGuardsOk` restricts lane comparisons to uniform branches
guarded by the preceding wait's predicate. Every visit to such a branch follows a
poll. Lanes polling one object are exempt at branches selected by `uniPoll`.
At other branches the poll ordering puts the branch visits in dependency order. -/

namespace PTX.V5.Domain

open PTX PTX.EventFrame PTX.Proof

/-! ## Records -/

@[simp] private theorem visit_pc (K : Kernel) (L : Launch) (g : Nat) (t : TState)
    (ev : Option Event) : (visit K L g t ev).pc = t.pc := rfl

@[simp] private theorem visit_ev (K : Kernel) (L : Launch) (g : Nat) (t : TState)
    (ev : Option Event) : (visit K L g t ev).ev = ev := rfl

private theorem visit_guard {K : Kernel} {L : Launch} {g : Nat} {t : TState}
    {ev : Option Event} {b : Bool} (h : (visit K L g t ev).guard = some b) :
    ∃ ins, K.code[t.pc]? = some ins ∧ ins.op.uniform = true ∧ ins.guard.isSome = true := by
  unfold visit at h
  simp only at h
  split at h
  · rename_i ins hins
    split_ifs at h with hc
    · simp only [Bool.and_eq_true] at hc
      exact ⟨ins, hins, hc.1, hc.2⟩
  · cases h

/-- The instruction compares a value between the threads of its uniform scope: a guard that must
be uniform (`Op.uniform` with a guard), or the index of a `brx.idx.uni`, which the rule compares
whether or not the instruction is guarded. -/
def laneCompared (ins : Instr) : Bool :=
  (ins.op.uniform && ins.guard.isSome) || match ins.op with
    | .brx _ _ true => true
    | _ => false

/-- The instruction of a record with a guard value compares a lane value between the threads of
its uniform scope. -/
private theorem visit_compared_guard {K : Kernel} {L : Launch} {g : Nat} {t : TState}
    {ev : Option Event} {b : Bool} (h : (visit K L g t ev).guard = some b) :
    ∃ ins, K.code[t.pc]? = some ins ∧ laneCompared ins = true := by
  obtain ⟨ins, hins, hu, hg⟩ := visit_guard h
  exact ⟨ins, hins, by simp [laneCompared, hu, hg]⟩

/-- The instruction of a record with an index compares a lane value between the threads of its
uniform scope. -/
private theorem visit_compared_index {K : Kernel} {L : Launch} {g : Nat} {t : TState}
    {ev : Option Event} {x : Nat} (h : (visit K L g t ev).index = some x) :
    ∃ ins, K.code[t.pc]? = some ins ∧ laneCompared ins = true := by
  dsimp only [visit] at h
  split at h
  · rename_i ins hins
    refine ⟨ins, hins, ?_⟩
    unfold uniIndex at h
    split at h
    · simp_all [laneCompared]
    · cases h
  · cases h

/-! ## Static checks -/

/-- Some instruction of the kernel branches to `pc`. -/
def branchTarget (K : Kernel) (pc : Nat) : Bool :=
  K.code.any fun ins => match ins.op with
    | .bra target _ => target == pc
    | .brx _ targets _ => targets.contains pc
    | _ => false

/-- The instruction at `pc` is a `bra.uni` guarded by the predicate that the unguarded
`mbarrier.try_wait` at `pc - 1` writes, and no branch enters `pc`. -/
def pollBranch (K : Kernel) (pc : Nat) : Bool :=
  0 < pc && !branchTarget K pc &&
    match K.code[pc]?, K.code[pc - 1]? with
    | some ⟨some (p, _), .bra _ true⟩, some ⟨none, .mbarWait dst ..⟩ => p == dst
    | _, _ => false

/-- Every instruction that compares a guard or an index between lanes is a poll branch. -/
def pollGuardsOk (K : Kernel) : Bool :=
  K.code.zipIdx.all fun p => !laneCompared p.1 || pollBranch K p.2

private theorem branchTarget_of {K : Kernel} {q tgt : Nat} {ins : Instr} {u : Bool}
    (hc : K.code[q]? = some ins) (hop : ins.op = .bra tgt u) : branchTarget K tgt = true := by
  unfold branchTarget
  refine List.any_eq_true.mpr ⟨ins, List.mem_of_getElem? hc, ?_⟩
  simp [hop]

private theorem branchTarget_of_brx {K : Kernel} {q pc : Nat} {ins : Instr} {i : Opnd}
    {targets : List Nat} {u : Bool} (hc : K.code[q]? = some ins) (hop : ins.op = .brx i targets u)
    (hm : pc ∈ targets) : branchTarget K pc = true := by
  unfold branchTarget
  refine List.any_eq_true.mpr ⟨ins, List.mem_of_getElem? hc, ?_⟩
  simp [hop, hm]

/-- A local step of the instruction at `t.pc` to a `pc` that no branch targets lands at the next
position. -/
private theorem localFrame_pc_succ {K : Kernel} {ins : Instr} {t t' : TState}
    (hc : K.code[t.pc]? = some ins) (hf : LocalFrame ins.op t t')
    (hnt : branchTarget K t'.pc = false) : t'.pc = t.pc + 1 := by
  rcases hf.pc with hpc | hpc
  · unfold nextPc at hpc
    split at hpc
    · rename_i tgt u hop
      rw [hpc, branchTarget_of hc hop] at hnt
      cases hnt
    · exact hpc
  · unfold BrxTarget at hpc
    split at hpc
    · rename_i i targets u hop
      rw [branchTarget_of_brx hc hop hpc] at hnt
      cases hnt
    · exact hpc.elim

private theorem pollBranch_spec {K : Kernel} {pc : Nat} (h : pollBranch K pc = true) :
    0 < pc ∧ branchTarget K pc = false ∧ ∃ dst neg tgt base off par acq sc,
      K.code[pc]? = some ⟨some (dst, neg), .bra tgt true⟩ ∧
      K.code[pc - 1]? = some ⟨none, .mbarWait dst base off par acq sc⟩ := by
  unfold pollBranch at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨h0, hb⟩, hm⟩ := h
  refine ⟨h0, hb, ?_⟩
  split at hm
  · rename_i p neg tgt dst base off par acq sc hc hp
    simp only [beq_iff_eq] at hm
    subst hm
    exact ⟨p, neg, tgt, base, off, par, acq, sc, hc, hp⟩
  · cases hm

/-- An instruction that compares a guard or an index between lanes is a poll branch. -/
private theorem pollGuardsOk_lane {K : Kernel} (hK : pollGuardsOk K = true) {pc : Nat} {ins : Instr}
    (hc : K.code[pc]? = some ins) (hl : laneCompared ins = true) : pollBranch K pc = true := by
  have h := List.all_eq_true.mp hK (ins, pc) (List.mem_zipIdx_iff_getElem?.mpr hc)
  simpa [hl] using h

/-! ## Walks -/

section Walks
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- One step of a walk: a local step (`ev = none`) or an event with a next state. -/
private def WStep (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat) (s : TState)
    (ev : Option Event) (s' : TState) : Prop :=
  (ev = none ∧ Tau K A L g s s') ∨ ∃ e, ev = some e ∧ EStep K A L g s e (some s')

private theorem walk_events {t : TState} {es : List Event} {vs : List Visit}
    (h : Walk K A L g t es vs) : es = vs.filterMap Visit.ev := by
  induction h with
  | stop => rfl
  | tau _ _ ih => simp only [List.filterMap_cons, visit_ev, ih]
  | ev _ _ ih => simp only [List.filterMap_cons, visit_ev, ih]
  | last _ => simp only [List.filterMap_cons, visit_ev, List.filterMap_nil]

private theorem walk_drop {t : TState} {es : List Event} {vs : List Visit}
    (h : Walk K A L g t es vs) : ∀ r, ∃ s es', Walk K A L g s es' (vs.drop r) := by
  induction h with
  | stop t => intro r; exact ⟨t, [], by simpa using Walk.stop t⟩
  | @tau t t' es vs ht hw ih =>
    intro r
    cases r with
    | zero => exact ⟨t, es, .tau ht hw⟩
    | succ r => simpa using ih r
  | @ev t t' e es vs he hw ih =>
    intro r
    cases r with
    | zero => exact ⟨t, e :: es, .ev he hw⟩
    | succ r => simpa using ih r
  | @last t e he =>
    intro r
    cases r with
    | zero => exact ⟨t, [e], .last he⟩
    | succ r => exact ⟨t, [], by simpa using Walk.stop t⟩

private theorem walk_cons_inv {s : TState} {es : List Event} {v : Visit} {rest : List Visit}
    (h : Walk K A L g s es (v :: rest)) :
    ∃ ev, v = visit K L g s ev ∧
      ((∃ s' es', WStep K A L g s ev s' ∧ Walk K A L g s' es' rest) ∨
        (∃ e, ev = some e ∧ EStep K A L g s e none ∧ rest = [])) := by
  cases h with
  | tau ht hw => exact ⟨none, rfl, .inl ⟨_, _, .inl ⟨rfl, ht⟩, hw⟩⟩
  | ev he hw => exact ⟨_, rfl, .inl ⟨_, _, .inr ⟨_, rfl, he⟩, hw⟩⟩
  | last he => exact ⟨_, rfl, .inr ⟨_, rfl, he, rfl⟩⟩

private theorem walk_get_at {t : TState} {es : List Event} {vs : List Visit}
    (h : Walk K A L g t es vs) {r : Nat} {v : Visit} (hv : vs[r]? = some v) :
    ∃ s es' rest, Walk K A L g s es' (v :: rest) ∧ vs.drop r = v :: rest := by
  obtain ⟨s, es', hw⟩ := walk_drop h r
  obtain ⟨hlt, hv'⟩ := List.getElem?_eq_some_iff.mp hv
  rw [List.drop_eq_getElem_cons hlt, hv'] at hw
  exact ⟨s, es', _, hw, by rw [List.drop_eq_getElem_cons hlt, hv']⟩

/-- Every record is the record of a step from some state. -/
private theorem walk_state {t : TState} {es : List Event} {vs : List Visit}
    (h : Walk K A L g t es vs) {r : Nat} {v : Visit} (hv : vs[r]? = some v) :
    ∃ s ev, v = visit K L g s ev := by
  obtain ⟨s, es', rest, hw, hd⟩ := walk_get_at h hv
  obtain ⟨ev, rfl, -⟩ := walk_cons_inv hw
  exact ⟨s, ev, rfl⟩

private theorem walk_zero_pc {t : TState} {es : List Event} {vs : List Visit}
    (h : Walk K A L g t es vs) {v : Visit} (hv : vs[0]? = some v) : v.pc = t.pc := by
  cases vs with
  | nil => simp at hv
  | cons w rest =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
    subst hv
    obtain ⟨ev, rfl, -⟩ := walk_cons_inv h
    rfl

/-- Records `r` and `r + 1`: the step from the state of record `r` leads to the state of
record `r + 1`. -/
private theorem walk_step_at {t : TState} {es : List Event} {vs : List Visit}
    (h : Walk K A L g t es vs) {r : Nat} {v w : Visit} (hv : vs[r]? = some v)
    (hw : vs[r + 1]? = some w) :
    ∃ s ev s' ev', v = visit K L g s ev ∧ w = visit K L g s' ev' ∧ WStep K A L g s ev s' := by
  obtain ⟨s, es', rest, hws, hd⟩ := walk_get_at h hv
  have hr : rest[0]? = some w := by
    have h1 : (v :: rest)[1]? = vs[r + 1]? := by rw [← hd, List.getElem?_drop]
    simpa [hw] using h1
  cases rest with
  | nil => simp at hr
  | cons w' rest =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    obtain ⟨ev, rfl, hst⟩ := walk_cons_inv hws
    rcases hst with ⟨s', es', hstep, hw'⟩ | ⟨-, -, -, hnil⟩
    · obtain ⟨ev', rfl, -⟩ := walk_cons_inv hw'
      exact ⟨s, ev, s', ev', rfl, rfl, hstep⟩
    · cases hnil

/-- The event of record `r` is the thread's event after the events of the records before. -/
private theorem walk_event_get {X : Execution} {t : TState} {es : List Event} {vs : List Visit}
    (h : Walk K A L g t es vs) (hp : es <+: X.tr g) {r : Nat} {v : Visit} {e : Event}
    (hv : vs[r]? = some v) (he : v.ev = some e) :
    X.get (g, ((vs.take r).filterMap Visit.ev).length) = some e ∧
      (X.tr g).take ((vs.take r).filterMap Visit.ev).length = (vs.take r).filterMap Visit.ev := by
  obtain ⟨tl, htl⟩ := hp
  have hsplit : vs = vs.take r ++ v :: vs.drop (r + 1) := by
    obtain ⟨hlt, hv'⟩ := List.getElem?_eq_some_iff.mp hv
    conv_lhs => rw [← List.take_append_drop r vs]
    rw [List.drop_eq_getElem_cons hlt, hv']
  have hes := walk_events h
  rw [hsplit, List.filterMap_append, List.filterMap_cons, he] at hes
  rw [hes, List.append_assoc, List.cons_append] at htl
  have hget : X.get (g, ((vs.take r).filterMap Visit.ev).length) =
      (X.tr g)[((vs.take r).filterMap Visit.ev).length]? := rfl
  rw [hget, ← htl]
  simp

/-! ## Steps -/

/-- A step from an unguarded poll records a wait event. -/
private theorem wstep_poll {s s' : TState} {ev : Option Event} (hs : WStep K A L g s ev s')
    {dst base : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope}
    (hc : K.code[s.pc]? = some ⟨none, .mbarWait dst base off par acq sc⟩) :
    ∃ m p ok sc', ev = some ⟨s.pc, .wait m p ok acq sc'⟩ := by
  rcases hs with ⟨rfl, ht⟩ | ⟨e, rfl, he⟩
  · exfalso
    unfold Tau out at ht
    cases hf : s.fault <;> simp [hf, hc, guardHolds, Op.isLocal, pure, Except.pure] at ht
  · obtain ⟨ins, hc', -, hfire⟩ := estep_event_source he
    rw [hc] at hc'
    cases hc'
    obtain ⟨m, p, ok, sc', rfl, -, -⟩ := mbarWait_fires hfire
    exact ⟨m, p, ok, sc', rfl⟩

/-- A step into a local instruction that no branch targets comes from the position before it. -/
private theorem wstep_into {s s' : TState} {ev : Option Event} (hs : WStep K A L g s ev s')
    (hloc : ∀ t op t', execLocalA A L g t op = .ok t' → LocalFrame op t t')
    (hnt : branchTarget K s'.pc = false) {ins : Instr} (hc : K.code[s'.pc]? = some ins)
    (hl : ins.op.isLocal = true) : s.pc + 1 = s'.pc := by
  rcases hs with ⟨-, ht⟩ | ⟨e, -, he⟩
  · unfold Tau out at ht
    cases hf : s.fault with
    | some f => simp [hf] at ht
    | none =>
      simp only [hf] at ht
      cases hc' : K.code[s.pc]? with
      | none => simp [hc'] at ht
      | some ins' =>
        simp only [hc'] at ht
        cases hg : guardHolds s ins'.guard with
        | error f => simp [hg] at ht
        | ok b =>
          cases b with
          | false =>
            simp only [hg, Out.tau.injEq] at ht
            subst ht
            rfl
          | true =>
            simp only [hg] at ht
            split at ht
            · split at ht
              · rename_i t1 hex
                simp only [Out.tau.injEq] at ht
                subst ht
                exact (localFrame_pc_succ hc' (hloc _ _ _ hex) hnt).symm
              · cases ht
            · cases ht
  · obtain ⟨-, hpc⟩ := estep_return_pc he hloc
    rcases hpc with hpc | hpc
    · obtain ⟨ins', hc', hl', -⟩ := estep_event_source he
      rw [← hpc, hc] at hc'
      cases hc'
      rw [hl] at hl'
      cases hl'
    · exact hpc.symm

/-! ## The poll before a poll branch -/

/-- At a poll branch, the record before is the poll's event. -/
private theorem walk_poll_before {es : List Event} {vs : List Visit} (h : Walk K A L g {} es vs)
    (hloc : ∀ t op t', execLocalA A L g t op = .ok t' → LocalFrame op t t')
    {i : Nat} {v : Visit} (hv : vs[i]? = some v) (hb : pollBranch K v.pc = true) :
    0 < i ∧ ∃ u m p ok acq sc, vs[i - 1]? = some u ∧
      u.ev = some ⟨v.pc - 1, .wait m p ok acq sc⟩ := by
  obtain ⟨h0, hnt, dst, neg, tgt, base, off, par, acq, sc, hcb, hcw⟩ := pollBranch_spec hb
  have hi : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have := walk_zero_pc h hv
      simp only at this
      omega
    · exact hi
  refine ⟨hi, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, vs[i - 1]? = some u := by
    have := (List.getElem?_eq_some_iff.mp hv).1
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hv' : vs[i - 1 + 1]? = some v := by rwa [Nat.sub_add_cancel hi]
  obtain ⟨s, ev, s', ev', rfl, rfl, hst⟩ := walk_step_at h hu hv'
  simp only [visit_pc] at hnt hcb hcw h0 ⊢
  have hpc := wstep_into hst hloc hnt hcb rfl
  rw [← hpc, Nat.add_sub_cancel] at hcw
  obtain ⟨m, p, ok, sc', rfl⟩ := wstep_poll hst hcw
  refine ⟨_, m, p, ok, acq, sc', hu, ?_⟩
  simp only [visit_ev, ← hpc, Nat.add_sub_cancel]

end Walks

/-- The record after a record with an event counts one more event. -/
private theorem visit_events_succ {vs : List Visit} {i : Nat} {u : Visit} (hu : vs[i]? = some u)
    {e : Event} (he : u.ev = some e) : Visit.events vs (i + 1) = Visit.events vs i + 1 := by
  unfold Visit.events
  rw [List.take_add_one, hu]
  simp [List.filterMap_append, he]

/-- `WarpDivergent` (ERR-NONUNIFORM-GUARD) with the compared records at a position that `U`
selects. -/
def WarpDivergentAt (U : Nat → Prop) (L : Launch) (K : Kernel) (A : List Assumption)
    (X : Execution) : Prop :=
  ∃ g h, g < L.threads ∧ h < L.threads ∧ g ≠ h ∧
    ∃ eg eh vg vh, eg <+: X.tr g ∧ eh <+: X.tr h ∧ Walk K A L g {} eg vg ∧
      Walk K A L h {} eh vh ∧
      ∃ i j pc vi vj, U pc ∧ vg[i]? = some vi ∧ vh[j]? = some vj ∧ vi.pc = pc ∧ vj.pc = pc ∧
        SameUniformGroup L (K.uniformScopeAt pc) g h ∧ vi.Disagree vj ∧
        ¬ VisitBefore L K X g vg i h vh j ∧ ¬ VisitBefore L K X h vh j g vg i ∧
        ¬ PollAgreeExempt K A pc vg vh i j

/-- **No warp-divergent execution** for a kernel whose guarded uniform instructions are the
branches of its wait loops or positions selected by `U`. The selected positions must be
uniform, poll objects must be warp-uniform, and polls without `uniPoll` must be ordered. -/
theorem not_warpDivergent_polls' {U : Nat → Prop} {L : Launch} {K : Kernel}
    {A : List Assumption} {X : Execution}
    (hK : ∀ pc ins, K.code[pc]? = some ins → laneCompared ins = true →
      pollBranch K pc = true ∨ U pc)
    (hU : ¬ WarpDivergentAt U L K A X)
    (hloc : ∀ g t op t', execLocalA A L g t op = .ok t' → LocalFrame op t t')
    (hobj : PollObjUniform L X) (hord : PollOrdered L K A X) : ¬ WarpDivergent L K A X := by
  rintro ⟨g, h, hg, hh, hgh, eg, eh, vg, vh, hpg, hph, hwg, hwh, i, j, pc, vi, vj, hvi, hvj,
    hpi, hpj, hgrp, hdis, hng, hnh, hnot⟩
  obtain ⟨s, ev, rfl⟩ := walk_state hwg hvi
  obtain ⟨ins, hins, hl⟩ : ∃ ins, K.code[s.pc]? = some ins ∧ laneCompared ins = true := by
    rcases hdis with ⟨b, -, hb, -, -⟩ | ⟨x, -, hx, -, -⟩
    · exact visit_compared_guard hb
    · exact visit_compared_index hx
  simp only [visit_pc] at hpi
  subst hpi
  rcases hK _ _ hins hl with hpb | hu
  swap
  · exact hU ⟨g, h, hg, hh, hgh, eg, eh, vg, vh, hpg, hph, hwg, hwh, i, j, s.pc, _, vj,
      hu, hvi, hvj, rfl, hpj, hgrp, hdis, hng, hnh, hnot⟩
  obtain ⟨h0, -, dst, neg, tgt, base, off, par, acq, sc, hcb, hcw⟩ := pollBranch_spec hpb
  have hw : SameWarp L g h := by
    simpa [Kernel.uniformScopeAt, hcb, Op.uniformScope, SameUniformGroup] using hgrp
  obtain ⟨hi, ug, mg, pg, okg, acqg, scg, hug, hugev⟩ := walk_poll_before hwg (hloc g) hvi hpb
  have hpb' : pollBranch K vj.pc = true := by rw [hpj]; exact hpb
  obtain ⟨hj, uh, mh, ph, okh, acqh, sch, huh, huhev⟩ := walk_poll_before hwh (hloc h) hvj hpb'
  rw [hpj] at huhev
  simp only [visit_pc] at hugev
  obtain ⟨hxg, -⟩ := walk_event_get hwg hpg hug hugev
  obtain ⟨hxh, -⟩ := walk_event_get hwh hph huh huhev
  have hm : mg = mh := hobj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg hh hw hxg hxh
  subst hm
  have hig : Visit.events vg i = Visit.events vg (i - 1) + 1 := by
    have := visit_events_succ hug hugev
    rwa [Nat.sub_add_cancel hi] at this
  have hjh : Visit.events vh j = Visit.events vh (j - 1) + 1 := by
    have := visit_events_succ huh huhev
    rwa [Nat.sub_add_cancel hj] at this
  cases hs : A.any (·.uniPoll s.pc) with
  | true =>
    exact hnot ⟨hs, ⟨dst, neg, tgt, _, base, off, par, acq, sc, hcb, hcw, rfl⟩,
      ug, uh, mg, pg, ph, okg, okh, acqg, acqh, scg, sch, hug, huh, hi, hj, hugev, huhev⟩
  | false =>
    have hs' : A.any (·.uniPoll (s.pc - 1 + 1)) = false := by rwa [Nat.sub_add_cancel h0]
    rcases hord _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg hh hgh hw hxg hxh hs' with
      ⟨a, ha, hab⟩ | ⟨a, ha, hab⟩
    · exact hng ⟨a, _, by unfold Visit.events at hig ⊢; omega,
        by unfold Visit.events at hjh ⊢; omega, hab⟩
    · exact hnh ⟨a, _, by unfold Visit.events at hjh ⊢; omega,
        by unfold Visit.events at hig ⊢; omega, hab⟩

/-- When every lane-compared instruction is a poll branch, no extra positions are needed. -/
theorem not_warpDivergent_polls {L : Launch} {K : Kernel} {A : List Assumption} {X : Execution}
    (hK : pollGuardsOk K = true)
    (hloc : ∀ g t op t', execLocalA A L g t op = .ok t' → LocalFrame op t t')
    (hobj : PollObjUniform L X) (hord : PollOrdered L K A X) : ¬ WarpDivergent L K A X :=
  not_warpDivergent_polls' (U := fun _ => False)
    (fun _ _ hc hl => .inl (pollGuardsOk_lane hK hc hl))
    (by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf, _⟩; exact hf)
    hloc hobj hord

end PTX.V5.Domain
