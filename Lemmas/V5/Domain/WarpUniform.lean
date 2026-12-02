-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Assembly.Execution
public import Lemmas.Hw.Register.RegisterFrame
public import Lemmas.V5.Domain.Trace
public import Lemmas.V5.Kernel.Next
public import Lemmas.V5.NotEvent
public import Lemmas.V5.Machine
public import Lemmas.Exec.Order.ElectOrdinal
public import Lemmas.Hw.Step.WarpShfl
public import Lemmas.Hw.Step.ExitLast
public import Assumption.SegmentExact
public import Assumption.PairEven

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

/-! ## Local steps that may jump (`LocalLands`)

`not_warpDivergent_polls` reads a poll branch at `pc` as entered from the poll at `pc - 1`, which
needs only that a local step not landing at the instruction's next position does not land on a
poll branch. A segment an assumption selects (`segmentRule`, THREAD-LOCAL) is one local step that
may continue at any `pc`. -/

/-- `pollBranch` here is the `PTX.V5.pollBranch` of `Lemmas.V5.Machine`. -/
theorem pollBranch_eq_v5 (K : Kernel) (pc : Nat) : pollBranch K pc = PTX.V5.pollBranch K pc :=
  rfl

/-- Every local step of the instruction at the thread's `pc`, and every local step of the values
the instruction's changing special registers read (THREAD-SREG), lands at the instruction's next
position or at a `pc` that is not a poll branch. -/
structure LocalLands (K : Kernel) (A : List Assumption) (L : Launch) : Prop where
  /-- A local step of the instruction lands at its next position or off the poll branches. -/
  step : ∀ g (t : TState) (ins : Instr) (t' : TState), K.code[t.pc]? = some ins →
    execLocalA A L g t ins.op = .ok t' → t'.pc = nextPc ins.op t.pc ∨ pollBranch K t'.pc = false
  /-- The local rule of the values the instruction's changing special registers read lands the
  same way. -/
  sreg : ∀ g (t : TState) (ins : Instr) (vs : List Nat) (t' : TState),
    K.code[t.pc]? = some ins → execLocalA A L g t (ins.op.withSregValues vs) = .ok t' →
    t'.pc = nextPc ins.op t.pc ∨ pollBranch K t'.pc = false

/-- A `brx.idx` target is not a poll branch. -/
private theorem brxTarget_not_pollBranch {K : Kernel} {ins : Instr} {pc pc' : Nat}
    (hc : K.code[pc]? = some ins) (hpc : BrxTarget ins.op pc') : pollBranch K pc' = false := by
  unfold BrxTarget at hpc
  split at hpc
  · rename_i i targets u hop
    have hb := branchTarget_of_brx hc hop hpc
    unfold pollBranch
    simp [hb]
  · exact hpc.elim

/-- A local step that keeps the frame lands at the next position, or at a target of a `brx.idx`,
which is not a poll branch. -/
theorem LocalFrame.lands {K : Kernel} {ins : Instr} {t t' : TState}
    (hc : K.code[t.pc]? = some ins) (hf : LocalFrame ins.op t t') :
    t'.pc = nextPc ins.op t.pc ∨ pollBranch K t'.pc = false := by
  rcases hf.pc with hpc | hpc
  · exact .inl hpc
  · exact .inr (brxTarget_not_pollBranch hc hpc)

private theorem nextPc_withSregValues' (op : Op) (vs : List Nat) (pc : Nat) :
    nextPc (op.withSregValues vs) pc = nextPc op pc := by
  cases op <;> rfl

private theorem brxTarget_withSregValues' (op : Op) (vs : List Nat) (pc : Nat) :
    BrxTarget (op.withSregValues vs) pc ↔ BrxTarget op pc := by
  cases op <;> simp [Op.withSregValues, BrxTarget]

/-- The frame of the local rule of the values changing special registers read lands as the
instruction's own step does. -/
theorem LocalFrame.lands_sreg {K : Kernel} {ins : Instr} {t t' : TState}
    {vs : List Nat} (hc : K.code[t.pc]? = some ins)
    (hf : LocalFrame (ins.op.withSregValues vs) t t') :
    t'.pc = nextPc ins.op t.pc ∨ pollBranch K t'.pc = false := by
  rcases hf.pc with hpc | hpc
  · left
    rwa [nextPc_withSregValues'] at hpc
  · rw [brxTarget_withSregValues'] at hpc
    exact .inr (brxTarget_not_pollBranch hc hpc)

/-- Local steps that keep the frame land at the next position or off the poll branches. -/
theorem LocalLands.of_frames {K : Kernel} {A : List Assumption} {L : Launch}
    (h : ∀ g t op t', execLocalA A L g t op = .ok t' → LocalFrame op t t') :
    LocalLands K A L where
  step g t ins t' hc hex := LocalFrame.lands hc (h g t ins.op t' hex)
  sreg g t ins vs t' hc hex := LocalFrame.lands_sreg hc (h g t (ins.op.withSregValues vs) t' hex)

/-! ### Event steps -/

private theorem sregTmpl_lands {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {op : Op} {e : Event} {u : TState}
    (hop : (∃ i, op = .int i) ∨ (∃ m, op = .move m) ∨ ∃ c, op = .cvt c)
    (hsreg : ∀ (vs : List Nat) (u' : TState),
      execLocalA A L g t (op.withSregValues vs) = .ok u' →
      u'.pc = nextPc op t.pc ∨ pollBranch K u'.pc = false)
    (hfire : Fires t.pc (sregTmpl A L g t op) e (some u)) :
    (u.pc = t.pc ∨ u.pc = t.pc + 1) ∨ pollBranch K u.pc = false := by
  unfold sregTmpl at hfire
  simp only [Fires, Option.some.injEq] at hfire
  obtain ⟨vals, -, -, ho⟩ := hfire
  subst ho
  cases h : execLocalA A L g t (op.withSregValues vals) with
  | error f => exact .inl (.inl rfl)
  | ok u' =>
    rcases hsreg vals u' h with h' | h'
    · rcases hop with ⟨i, rfl⟩ | ⟨m, rfl⟩ | ⟨c, rfl⟩ <;>
        exact .inl (.inr (by simpa only [Op.withSregValues, nextPc] using h'))
    · exact .inr h'

private theorem localSreg_lands {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {op : Op} {r : RuleId} {e : Event} {u : TState}
    (hop : (∃ i, op = .int i) ∨ (∃ m, op = .move m) ∨ ∃ c, op = .cvt c)
    (hsreg : ∀ (vs : List Nat) (u' : TState),
      execLocalA A L g t (op.withSregValues vs) = .ok u' →
      u'.pc = nextPc op t.pc ∨ pollBranch K u'.pc = false)
    (hfire : Fires t.pc (localSregTmpl A L g t r op) e (some u)) :
    (u.pc = t.pc ∨ u.pc = t.pc + 1) ∨ pollBranch K u.pc = false := by
  cases r <;> simp only [localSregTmpl] at hfire
  case threadInt | threadMove | threadCvt => exact sregTmpl_lands hop hsreg hfire
  all_goals
    simp only [Fires] at hfire
    obtain ⟨-, h⟩ := hfire
    cases h

/-- An event step leaves the thread at its position or the next one, unless it reads changing
special registers: the local rule of the values read then decides. -/
private theorem eventTmpl_lands {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {t : TState} {op : Op} {e : Event} {u : TState}
    (hsreg : ∀ (vs : List Nat) (u' : TState),
      execLocalA A L g t (op.withSregValues vs) = .ok u' →
      u'.pc = nextPc op t.pc ∨ pollBranch K u'.pc = false)
    (hfire : Fires t.pc (eventTmpl A L g t op) e (some u)) :
    (u.pc = t.pc ∨ u.pc = t.pc + 1) ∨ pollBranch K u.pc = false := by
  cases op <;> simp only [eventTmpl] at hfire
  case mem => exact .inl (callbackFrame_fires mem_frame hfire)
  case warp => exact .inl (callbackFrame_fires warp_frame hfire)
  case matrix => exact .inl (callbackFrame_fires matrix_frame hfire)
  case barSync | barSyncN | barArrive => exact .inl (callbackFrame_fires bar_frame hfire)
  case cluster =>
    simp only [Fires, Option.some.injEq] at hfire
    obtain ⟨-, ho⟩ := hfire
    subst ho
    exact .inl (.inr rfl)
  case setMaxReg => exact .inl (callbackFrame_fires setMaxNReg_frame hfire)
  case cpTensor => exact .inl (callbackFrame_fires tensor_frame hfire)
  case prefetchTensor | prefetchBulk => exact .inl (callbackFrame_fires tensorPrefetch_frame hfire)
  case cpAsync | cpAsyncCommit | cpAsyncWait | cpAsyncArrive =>
    exact .inl (callbackFrame_fires cpAsync_frame hfire)
  case asyncStore => exact .inl (callbackFrame_fires asyncStore_frame hfire)
  case cpTensorStore | bulkCommit | bulkWait =>
    exact .inl (callbackFrame_fires tensorStore_frame hfire)
  case clcTryCancel | clcQuery => exact .inl (callbackFrame_fires clc_frame hfire)
  case fence => exact .inl (callbackFrame_fires fence_frame hfire)
  case mbarInit | mbarInval | fenceMbarInit | mbarArrive | mbarWait | cpBulk =>
    exact .inl (callbackFrame_fires (widen_frame tma_frame) hfire)
  case tcCommit => exact .inl (callbackFrame_fires tcCommit_frame hfire)
  case tcLd => exact .inl (callbackFrame_fires tcLd_frame hfire)
  case tcSt => exact .inl (callbackFrame_fires tcSt_frame hfire)
  case tcAlloc | tcDealloc | tcRelinquish | tcMma | tcFenceBefore | tcFenceAfter | tcWaitLd |
      tcWaitSt | tcCp | tcShift => exact .inl (callbackFrame_fires tc_frame hfire)
  case int i =>
    simp only [Op.rule] at hfire
    split at hfire
    · exact localSreg_lands (.inl ⟨i, rfl⟩) hsreg hfire
    · exact absurd hfire.2 (by simp)
  case move m =>
    simp only [Op.rule] at hfire
    split at hfire
    · exact localSreg_lands (.inr (.inl ⟨m, rfl⟩)) hsreg hfire
    · exact absurd hfire.2 (by simp)
  case cvt c =>
    simp only [Op.rule] at hfire
    split at hfire
    · exact localSreg_lands (.inr (.inr ⟨c, rfl⟩)) hsreg hfire
    · exact absurd hfire.2 (by simp)
  all_goals
    simp only [Fires] at hfire
    obtain ⟨-, h⟩ := hfire
    cases h

/-! ### Walks -/

section WalksLands
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- A step into a poll branch comes from the position before it. -/
private theorem wstep_into_lands {s s' : TState} {ev : Option Event}
    (hs : WStep K A L g s ev s') (hloc : LocalLands K A L) (hpb : pollBranch K s'.pc = true)
    {ins : Instr} (hc : K.code[s'.pc]? = some ins) (hl : ins.op.isLocal = true) :
    s.pc + 1 = s'.pc := by
  have hnt := (pollBranch_spec hpb).2.1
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
                rcases hloc.step g s ins' t1 hc' hex with hpc | hpc
                · unfold nextPc at hpc
                  split at hpc
                  · rename_i tgt u hop
                    rw [hpc] at hnt hc
                    rw [branchTarget_of hc' hop] at hnt
                    cases hnt
                  · exact hpc.symm
                · rw [hpc] at hpb
                  cases hpb
              · cases ht
            · cases ht
  · obtain ⟨ins', hc', hl', hfire⟩ := estep_event_source he
    rcases eventTmpl_lands (K := K) (A := A) (L := L) (g := g) (t := s) (op := ins'.op) (e := e)
      (u := s') (fun vs u' hex => hloc.sreg g s ins' vs u' hc' hex) hfire with
      (hpc | hpc) | hpb'
    · rw [hpc] at hc
      rw [hc] at hc'
      cases hc'
      rw [hl] at hl'
      cases hl'
    · exact hpc.symm
    · rw [hpb'] at hpb
      cases hpb

/-- At a poll branch, the record before is the poll's event, when local steps land. -/
private theorem walk_poll_before_lands {es : List Event} {vs : List Visit}
    (h : Walk K A L g {} es vs) (hloc : LocalLands K A L) {i : Nat} {v : Visit}
    (hv : vs[i]? = some v) (hb : pollBranch K v.pc = true) :
    0 < i ∧ ∃ u m p ok acq sc, vs[i - 1]? = some u ∧
      u.ev = some ⟨v.pc - 1, .wait m p ok acq sc⟩ := by
  obtain ⟨h0, -, dst, neg, tgt, base, off, par, acq, sc, hcb, hcw⟩ := pollBranch_spec hb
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
  simp only [visit_pc] at hb hcb hcw h0 ⊢
  have hpc := wstep_into_lands hst hloc hb hcb rfl
  rw [← hpc, Nat.add_sub_cancel] at hcw
  obtain ⟨m, p, ok, sc', rfl⟩ := wstep_poll hst hcw
  refine ⟨_, m, p, ok, acq, sc', hu, ?_⟩
  simp only [visit_ev, ← hpc, Nat.add_sub_cancel]

end WalksLands

/-! ### Discharging `LocalLands` -/

/-- Every segment the assumption selects lands at the next position of the instruction it
starts at, or at a `pc` that is not a poll branch. -/
def SegLands (K : Kernel) (a : Assumption) : Prop :=
  ∀ L g (t t' : TState), a.segmentRule L g t = some (.ok t') →
    (∃ ins, K.code[t.pc]? = some ins ∧ t'.pc = nextPc ins.op t.pc) ∨ pollBranch K t'.pc = false

/-- Every assumption of the list lands its segments (`SegLands`). -/
def SegLandsAll (K : Kernel) (A : List Assumption) : Prop := ∀ a ∈ A, SegLands K a

/-- An assumption that selects no segment. -/
theorem SegLands.of_none {K : Kernel} {a : Assumption}
    (h : ∀ L g (t : TState), a.segmentRule L g t = none) : SegLands K a := by
  intro L g t t' ht
  rw [h] at ht
  cases ht

theorem SegLandsAll.nil {K : Kernel} : SegLandsAll K [] := nofun

theorem SegLandsAll.cons {K : Kernel} {a : Assumption} {A : List Assumption}
    (ha : SegLands K a) (h : SegLandsAll K A) : SegLandsAll K (a :: A) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact h b hb

/-- A segment step continues at the end of the instance. -/
theorem execSegment_pc {σ : Type} [DecidableEq σ] {fn : ℝ → ℝ} {m : PTX.Assumption.SegMatch σ}
    {t t' : TState} (h : PTX.Assumption.execSegment fn m t = .ok t') : t'.pc = m.stop := by
  unfold PTX.Assumption.execSegment at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | cases h; rfl
    | simp_all

/-- The peer-bit step continues at the next position. -/
theorem execPairEven_pc {L : Launch} {g d a : Nat} {t t' : TState}
    (h : PTX.Assumption.execPairEven L g t d a = .ok t') : t'.pc = t.pc + 1 := by
  unfold PTX.Assumption.execPairEven at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | cases h; rfl
    | simp_all

/-- No instance of a template shape started at a site ends at a poll branch. -/
def segStopsOk {σ : Type} (K : Kernel) (T : PTX.Assumption.SegTemplate σ) (sites : List Nat) :
    Bool :=
  sites.all fun pc => T.shapes.all fun sh => !pollBranch K (pc + sh.body.length)

/-- A `segmentExact` whose shapes started at its sites end off the poll branches lands its
segments. -/
theorem segmentExact_segLands {σ : Type} [DecidableEq σ] {K : Kernel} {name why : String}
    {T : PTX.Assumption.SegTemplate σ} {sites : List Nat} (h : segStopsOk K T sites = true) :
    SegLands K (PTX.Assumption.segmentExact K name T sites why) := by
  intro L g t t' ht
  right
  simp only [PTX.Assumption.segmentExact] at ht
  split_ifs at ht with hs
  obtain ⟨m, hm, hex⟩ := Option.map_eq_some_iff.mp ht
  rw [execSegment_pc hex]
  unfold PTX.Assumption.SegTemplate.matchAt at hm
  obtain ⟨sh, hsh, hm'⟩ := List.exists_of_findSome?_eq_some hm
  obtain ⟨asg, -, rfl⟩ := Option.map_eq_some_iff.mp hm'
  have hs' : t.pc ∈ sites := by simpa using hs.1
  have := List.all_eq_true.mp (List.all_eq_true.mp h t.pc hs') sh hsh
  simpa using this

/-- A `pairEvenAt` lands its segments at the next position. -/
theorem pairEvenAt_segLands {K : Kernel} {name why : String} {sites : List Nat} :
    SegLands K (PTX.Assumption.pairEvenAt K name sites why) := by
  intro L g t t' ht
  left
  simp only [PTX.Assumption.pairEvenAt] at ht
  split_ifs at ht
  split at ht
  · rename_i d a m hc
    split_ifs at ht
    exact ⟨_, hc, execPairEven_pc (Option.some.inj ht)⟩
  · cases ht

private theorem LocalLands.of_rules_step {K : Kernel} {A : List Assumption} {L : Launch}
    (hF : RulesFrame A) (hS : SegLandsAll K A) {g : Nat} {t : TState} {ins : Instr} {op : Op}
    {t' : TState} (hc : K.code[t.pc]? = some ins)
    (hop : op = ins.op ∨ ∃ vs, op = ins.op.withSregValues vs)
    (h : execLocalA A L g t op = .ok t') :
    t'.pc = nextPc ins.op t.pc ∨ pollBranch K t'.pc = false := by
  cases hf : A.findSome? (fun a => a.segmentRule L g t) with
  | some r =>
    unfold execLocalA at h
    rw [hf] at h
    subst h
    obtain ⟨a, ha, hr⟩ := List.exists_of_findSome?_eq_some hf
    rcases hS a ha L g t t' hr with ⟨ins', hc', hpc⟩ | hpb
    · rw [hc] at hc'
      cases hc'
      exact .inl hpc
    · exact .inr hpb
  | none =>
    rw [execLocalA_noSegment (List.findSome?_eq_none_iff.mp hf)] at h
    unfold execLocalRule at h
    cases hf' : A.findSome? (fun a => a.localRule L g t op) with
    | none =>
      simp only [hf'] at h
      rcases hop with rfl | ⟨vs, rfl⟩
      · exact LocalFrame.lands hc (execLocal_frame h)
      · exact LocalFrame.lands_sreg hc (execLocal_frame h)
    | some r =>
      simp only [hf'] at h
      obtain ⟨a, ha, hr⟩ := List.exists_of_findSome?_eq_some hf'
      rw [h] at hr
      rcases hop with rfl | ⟨vs, rfl⟩
      · exact LocalFrame.lands hc (hF a ha L g t ins.op t' hr)
      · exact LocalFrame.lands_sreg hc (hF a ha L g t (ins.op.withSregValues vs) t' hr)

/-- **Local steps land** when the assumptions' local rules write only their destinations and
their segments land at the next position or off the poll branches. -/
theorem LocalLands.of_rules {K : Kernel} {A : List Assumption} {L : Launch}
    (hF : RulesFrame A) (hS : SegLandsAll K A) : LocalLands K A L where
  step _ _ _ _ hc h := LocalLands.of_rules_step hF hS hc (Or.inl rfl) h
  sreg _ _ _ _ _ hc h := LocalLands.of_rules_step hF hS hc (Or.inr ⟨_, rfl⟩) h

/-! ## Polls of one position that disagree are ordered (`PollSynced`) -/

/-- **No warp-divergent execution** for a kernel whose guarded uniform instructions are the
branches of its wait loops, when its local steps land at the next position or off the poll
branches and polls of one position are ordered unless an assumption exempts them
(`PTX.V5.PollSynced`). -/
theorem not_warpDivergent_synced {L : Launch} {K : Kernel} {A : List Assumption}
    {X : Execution} (hK : pollGuardsOk K = true) (hloc : LocalLands K A L)
    (hsync : PollSynced L K A X) : ¬ WarpDivergent L K A X := by
  rintro ⟨g, h, hg, hh, hgh, eg, eh, vg, vh, hpg, hph, hwg, hwh, i, j, pc, vi, vj, hvi, hvj,
    hpi, hpj, hgrp, hdis, hng, hnh, hnot⟩
  obtain ⟨s, ev, rfl⟩ := walk_state hwg hvi
  obtain ⟨ins, hins, hl⟩ : ∃ ins, K.code[s.pc]? = some ins ∧ laneCompared ins = true := by
    rcases hdis with ⟨b, -, hb, -, -⟩ | ⟨x, -, hx, -, -⟩
    · exact visit_compared_guard hb
    · exact visit_compared_index hx
  have hpb := pollGuardsOk_lane hK hins hl
  simp only [visit_pc] at hpi
  subst hpi
  obtain ⟨h0, -, dst, neg, tgt, base, off, par, acq, sc, hcb, hcw⟩ := pollBranch_spec hpb
  have hw : SameWarp L g h := by
    simpa [Kernel.uniformScopeAt, hcb, Op.uniformScope, SameUniformGroup] using hgrp
  obtain ⟨hi, ug, mg, pg, okg, acqg, scg, hug, hugev⟩ := walk_poll_before_lands hwg hloc hvi hpb
  have hpb' : pollBranch K vj.pc = true := by rw [hpj]; exact hpb
  obtain ⟨hj, uh, mh, ph, okh, acqh, sch, huh, huhev⟩ := walk_poll_before_lands hwh hloc hvj hpb'
  rw [hpj] at huhev
  simp only [visit_pc] at hugev
  obtain ⟨hxg, -⟩ := walk_event_get hwg hpg hug hugev
  obtain ⟨hxh, -⟩ := walk_event_get hwh hph huh huhev
  have hig : Visit.events vg i = Visit.events vg (i - 1) + 1 := by
    have := visit_events_succ hug hugev
    rwa [Nat.sub_add_cancel hi] at this
  have hjh : Visit.events vh j = Visit.events vh (j - 1) + 1 := by
    have := visit_events_succ huh huhev
    rwa [Nat.sub_add_cancel hj] at this
  by_cases hs : mg = mh ∧ A.any (·.uniPoll s.pc) = true
  · obtain ⟨rfl, hs⟩ := hs
    exact hnot ⟨hs, ⟨dst, neg, tgt, _, base, off, par, acq, sc, hcb, hcw, rfl⟩, ug, uh, mg, pg,
      ph, okg, okh, acqg, acqh, scg, sch, hug, huh, hi, hj, hugev, huhev⟩
  · have hd : mg ≠ mh ∨ A.any (·.uniPoll (s.pc - 1 + 1)) = false := by
      rw [Nat.sub_add_cancel h0]
      by_cases hm : mg = mh
      · exact .inr (by simpa [hm] using hs)
      · exact .inl hm
    have hpb1 : PTX.V5.pollBranch K (s.pc - 1 + 1) = true := by
      rw [Nat.sub_add_cancel h0, ← pollBranch_eq_v5]; exact hpb
    rcases hsync _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg hh hgh hw hxg hxh hpb1 hd with
      ⟨a, ha, hab⟩ | ⟨a, ha, hab⟩
    · exact hng ⟨a, _, by unfold Visit.events at hig ⊢; omega,
        by unfold Visit.events at hjh ⊢; omega, hab⟩
    · exact hnh ⟨a, _, by unfold Visit.events at hjh ⊢; omega,
        by unfold Visit.events at hig ⊢; omega, hab⟩

/-! ## Rounds of a poll met through warp collectives

Two lanes' collectives of one ordinal are one instance, so the issue of one precedes the return of
the other (`coll_depStep`): shuffles by DEP-WARP-INSTANCE (`shfl_witness`), elections by
DEP-WARP-ELECT and `ElectOrdinal`. -/

/-- Thread `g`'s event `a` is its collective of ordinal `c`: its `c.2`-th shuffle (`c.1 = false`),
or a full-mask election with `c.2` elections of the thread before it (`c.1 = true`). -/
def CollAt (X : Execution) (g a : Nat) : Bool × Nat → Prop
  | (false, n) => X.ShflK (g, a) n
  | (true, n) => (∃ pc inst l, X.Elect (g, a) pc 4294967295 inst l) ∧ elections X g a = n

/-- Two elections of one thread with equally many elections before them are one event. -/
private theorem elect_eq_of_elections' {X : Execution}
    {h j b pc pc' mask mask' inst inst' l l' : Nat}
    (hj : X.Elect (h, j) pc mask inst l) (hb : X.Elect (h, b) pc' mask' inst' l')
    (he : elections X h j = elections X h b) : j = b := by
  have mono : ∀ {x y pc mask inst l}, X.Elect (h, x) pc mask inst l → x < y →
      elections X h x < elections X h y := fun {x y _ _ _ _} hx hxy => by
    have h1 := ElectOrd.elections_succ hx
    have h2 : elections X h (x + 1) ≤ elections X h y :=
      (List.take_sublist_take_left (by omega)).countP_le
    omega
  rcases Nat.lt_trichotomy j b with hlt | rfl | hgt
  · exact absurd he (Nat.ne_of_lt (mono hj hlt))
  · rfl
  · exact absurd he.symm (Nat.ne_of_lt (mono hb hgt))

/-- The shuffle count grows by one over a shuffle. -/
private theorem shfl_count_succ' {X : Execution} {g a n : Nat} (h : X.ShflK (g, a) n) :
    ((X.tr g).take (a + 1)).countP Execution.isShfl = n + 1 := by
  obtain ⟨⟨pc, m, x, b, c, r, o, hs⟩, hk⟩ := h
  have hp : (X.tr g)[a]? = some ⟨pc, .shfl m x b c r o⟩ := hs
  rw [List.take_add_one, hp, Option.toList_some, List.countP_append]
  simp only at hk
  rw [hk]
  simp [Execution.isShfl]

/-- Two shuffles of one thread with one ordinal are one event. -/
private theorem shflK_eq_of_ord {X : Execution} {g j a n : Nat} (hj : X.ShflK (g, j) n)
    (ha : X.ShflK (g, a) n) : j = a := by
  have mono : ∀ {x y nx ny}, X.ShflK (g, x) nx → X.ShflK (g, y) ny → x < y → nx < ny :=
    fun {x y _ _} hx hy hxy => by
      have h1 := shfl_count_succ' hx
      have h2 := PTX.V5.Core.countP_take_mono Execution.isShfl (X.tr g) (show x + 1 ≤ y by omega)
      have h3 := hy.2
      simp only at h3
      omega
  rcases Nat.lt_trichotomy j a with hlt | rfl | hgt
  · exact absurd (mono hj ha hlt) (Nat.lt_irrefl _)
  · rfl
  · exact absurd (mono ha hj hgt) (Nat.lt_irrefl _)

/-- **A shuffle is a witness of the return of each shuffle of its ordinal in its warp**: the
return waits for each lane's shuffle of the instance (DEP-WARP-INSTANCE, DEP-ORDER), and the lane
of the issuing shuffle has not exited before it. -/
theorem shfl_witness {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0}
    {X : Execution} (hX : Consistent L K A mem0 X) {g h a b n : Nat} (hw : SameWarp L g h)
    (hg : X.ShflK (g, a) n) (hh : X.ShflK (h, b) n) : Witness L X (.thread (g, a)) (h, b) := by
  obtain ⟨⟨pc, md, x, bb, c, r, o, hget⟩, -⟩ := id hh
  have hr : Ready L X (h, b) := hX.dependency.ready _ (by simp [Returned, hget, Kind.resume])
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  have hmem := maskNeeds_mem L shflClass X (h, b) hget rfl hl
    (Nat.testBit_two_pow_sub_one 32 _ ▸ decide_eq_true hl)
  have hneed : Need.node (fun x => ∃ j, x = .thread (warpLane L (h, b).1 (laneOf L g), j) ∧
      MaskWait L shflClass X (warpLane L (h, b).1 (laneOf L g), j) (h, b)) ∈ Needs L X (h, b) := by
    simpa only [Needs, hget, KindNeeds] using hmem
  obtain ⟨-, -, j, rfl, hmw⟩ := hr _ hneed
  have hwl : warpLane L h (laneOf L g) = g := Step.warpLane_of_sameWarp (sameWarp_symm hw)
  have hja : j = a := by
    obtain ⟨-, m', n', q, hat, hx⟩ := hmw
    rw [hwl] at hx
    obtain ⟨hm', hk'⟩ := (maskK_shflClass _ _ _ _).mp hat.1
    have hn' : n' = n := hk'.2.symm.trans hh.2
    subst hn' hm'
    rcases hx with hx | ⟨-, hx⟩
    · exact shflK_eq_of_ord ((maskK_shflClass _ _ _ _).mp hx.1).2 hg
    · obtain ⟨pce, hex, hc⟩ := (maskExitK_shflClass _ _ _ _).mp hx
      have hlast := Execution.exit_last hX hw.1.1 hex
      have hal := hg.lt
      have hne : a ≠ j := by
        rintro rfl
        obtain ⟨⟨_, _, _, _, _, _, _, hs⟩, -⟩ := hg
        rw [hs] at hex
        simp at hex
      have h1 := shfl_count_succ' hg
      have h2 := PTX.V5.Core.countP_take_mono Execution.isShfl (X.tr g) (show a + 1 ≤ j by
        simp only at hal; omega)
      omega
  subst hja
  obtain ⟨⟨_, _, _, _, _, _, _, hs⟩, -⟩ := hg
  refine Witness.of_need L hneed ⟨_, hs⟩ ⟨j, by rw [hwl], ?_⟩
  exact hwl ▸ hmw

/-- **Two lanes' collectives of one ordinal are one instance**: the issue of one precedes the
return of the other in the dependency order. -/
theorem coll_depStep {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0}
    {X : Execution} (hX : Consistent L K A mem0 X) (hord : ElectOrdinal L X) {g h a b : Nat}
    {c : Bool × Nat} (hw : SameWarp L g h) (hg : CollAt X g a c) (hh : CollAt X h b c) :
    DepStep L K X (.thread (g, a), false) (.thread (h, b), true) := by
  obtain ⟨e, n⟩ := c
  cases e with
  | false => exact DepStep.of_witness L (shfl_witness hX hw hg hh)
  | true =>
    obtain ⟨⟨pc, inst, l, hga⟩, hgn⟩ := hg
    obtain ⟨⟨pc', inst', l', hhb⟩, hhn⟩ := hh
    have hm : electMember 4294967295 (laneOf L h) := by
      have hl : laneOf L h < 32 := Nat.mod_lt _ (by decide)
      revert hl
      generalize laneOf L h = lane
      revert lane
      decide
    obtain ⟨j, pj, pj', mj, mj', ij, lj, lj', hga', hj⟩ := ElectOrd.partner hX hw hga hm
    have ho := hord hw hga' hj
    have hjb : j = b := elect_eq_of_elections' hj hhb (by
      change elections X g a = elections X h j at ho
      omega)
    subst hjb
    exact ElectOrd.depStep hX hw ⟨pj, pj', mj, mj', ij, lj, lj', hga', hj⟩

/-- Two lanes' collectives of one ordinal: the issue of one precedes each later event of the
other's thread in the execution-dependency order. -/
theorem coll_depBefore {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0}
    {X : Execution} (hX : Consistent L K A mem0 X) (hord : ElectOrdinal L X) {g h a b k : Nat}
    {c : Bool × Nat} (hw : SameWarp L g h) (hg : CollAt X g a c) (hh : CollAt X h b c)
    (hbk : b < k) (hk : k < (X.tr h).length) : DepBefore L K X (g, a) (h, k) := by
  have hret : ∃ ev b', X.get (h, b) = some ev ∧ ev.kind.resume = .blocking b' := by
    obtain ⟨e, n⟩ := c
    cases e with
    | false =>
      obtain ⟨⟨pc, m, x, bb, cc, r, o, hs⟩, -⟩ := hh
      exact ⟨_, _, hs, rfl⟩
    | true =>
      obtain ⟨⟨pc, inst, l, hs⟩, -⟩ := hh
      exact ⟨_, _, hs, rfl⟩
  obtain ⟨ev, b', hget, hres⟩ := hret
  exact .tail (.single (.inl (coll_depStep hX hord hw hg hh)))
    (.inl (DepStep.of_resumes L (Resumes.of_blocking hget hres ⟨rfl, hbk, hk⟩)))

/-- **Rounds of a poll are met** (`PTX.V5.PollRounds`) when, at the positions `S` names, each
lane performs after its poll of a round, and before each poll of a later round, the collective of
an ordinal fixed by its warp, the position and the round, and at the other positions followed by
a poll branch the rounds are ordered in the execution-dependency order (`PollBefore`), except
polls of one object at the branches an assumption selects with `uniPoll`. -/
theorem PollRounds.of_collectives {L : Launch} {K : Kernel} {A : List Assumption}
    {mem0 : Mem0} {X : Execution} {κ : Type} (hX : Consistent L K A mem0 X)
    (hord : ElectOrdinal L X) (S : Nat → Bool)
    (key : Nat → κ) (hkey : ∀ {g h}, SameWarp L g h → key g = key h)
    (C : κ → Nat → Nat → Bool × Nat)
    (after : ∀ {g h k k' pc m m' p p' ok ok' acq acq' sc sc'}, g < L.threads → h < L.threads →
      g ≠ h → SameWarp L g h → X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
      X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩ → S (pc + 1) = true →
      pollRound pc ((X.tr g).take k) < pollRound pc ((X.tr h).take k') →
      ∃ a, k < a ∧ CollAt X g a (C (key g) pc (pollRound pc ((X.tr g).take k))))
    (before : ∀ {g k pc m p ok acq sc r}, g < L.threads →
      X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ → S (pc + 1) = true →
      r < pollRound pc ((X.tr g).take k) → ∃ b, b < k ∧ CollAt X g b (C (key g) pc r))
    (rest : ∀ g h k k' pc m m' p p' ok ok' acq acq' sc sc', g < L.threads → h < L.threads →
      g ≠ h → SameWarp L g h → X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
      X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩ → PTX.V5.pollBranch K (pc + 1) = true →
      S (pc + 1) = false → (m ≠ m' ∨ A.any (·.uniPoll (pc + 1)) = false) →
      pollRound pc ((X.tr g).take k) < pollRound pc ((X.tr h).take k') →
      PollBefore L K X (g, k) (h, k')) :
    PollRounds L K A X := by
  intro g h k k' pc m m' p p' ok ok' acq acq' sc sc' hg hh hgh hw he he' hpb hd hlt
  cases hs : S (pc + 1) with
  | false =>
    exact rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg hh hgh hw he he' hpb hs hd hlt
  | true =>
    obtain ⟨a, ha, hca⟩ := after hg hh hgh hw he he' hs hlt
    obtain ⟨b, hb, hcb⟩ := before hh he' hs hlt
    rw [hkey hw] at hca
    exact ⟨a, ha, coll_depBefore hX hord hw hca hcb hb (List.getElem?_eq_some_iff.mp he').1⟩

/-! ## Two lanes' polls met through a warp collective

Of two lanes `g`, `h` of a warp, if `h` has made more collectives of a kind before its event at
`k'` than `g` before its event at `k`, and `g`'s event at `k` is no such collective, then `g`'s
collective of the ordinal `g` had reached at `k` comes after `k` and is one instance with `h`'s of
that ordinal, so it precedes `h`'s event in the execution-dependency order (`PollBefore`). -/

private theorem count_after {X : Execution} {p : Event → Bool} {g k a : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hne : p e = false)
    (ha : ((X.tr g).take a).countP p = ((X.tr g).take k).countP p)
    (hpa : ∃ ea, X.get (g, a) = some ea ∧ p ea = true) : k < a := by
  obtain ⟨ea, hea, hpe⟩ := hpa
  rcases Nat.lt_trichotomy k a with h | h | h
  · exact h
  · subst h; rw [he] at hea; cases hea; rw [hne] at hpe; cases hpe
  · have h1 := PTX.V5.Core.countP_take_succ hea hpe
    have h2 := PTX.V5.Core.countP_take_mono p (X.tr g) (show a + 1 ≤ k by omega)
    omega

private theorem pos_before {X : Execution} {p : Event → Bool} {g k' b : Nat} {n : Nat}
    (hn : ((X.tr g).take b).countP p = n)
    (hk' : n + 1 ≤ ((X.tr g).take k').countP p) : b < k' := by
  by_contra hge
  have := PTX.V5.Core.countP_take_mono p (X.tr g) (show k' ≤ b by omega)
  omega

/-- **Met through shuffles**, when `g` has not exited with `c` shuffles. -/
theorem meet_shfl {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}
    (hX : Consistent L K A mem0 X) (hord : ElectOrdinal L X) {g h k k' c : Nat}
    {e : Event} (hw : SameWarp L g h) (he : X.get (g, k) = some e)
    (hne : Execution.isShfl e = false) (hc : ((X.tr g).take k).countP Execution.isShfl = c)
    (hh : c + 1 ≤ ((X.tr h).take k').countP Execution.isShfl) (hk' : k' < (X.tr h).length)
    (hex : ¬ ShflExited X g c) : PollBefore L K X (g, k) (h, k') := by
  have hcnt : c + 1 ≤ (X.tr h).countP Execution.isShfl := by
    have := PTX.V5.Core.countP_take_mono Execution.isShfl (X.tr h)
      (show k' ≤ (X.tr h).length by omega)
    rw [List.take_length] at this
    omega
  obtain ⟨b, hb⟩ := Step.exists_shflK (X := X) hcnt
  obtain ⟨⟨pcb, mb, ab, bb, cb, rb, ob, hgetb⟩, hnb⟩ := id hb
  have hbk : b < k' := pos_before hnb hh
  rcases Step.shfl_lane_of_ready hX hgetb hb (sameWarp_symm hw) with ⟨a, ha⟩ | hx
  · obtain ⟨⟨pca, ma, aa, ba, ca, ra, oa, hgeta⟩, hna⟩ := id ha
    have hka : k < a := count_after he hne (hna.trans hc.symm)
      ⟨_, hgeta, by simp [Execution.isShfl]⟩
    exact ⟨a, hka, coll_depBefore (c := (false, c)) hX hord hw ha hb hbk hk'⟩
  · exact absurd hx hex

/-- **Met through full-mask elections.** -/
theorem meet_elect {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}
    (hX : Consistent L K A mem0 X) (hord : ElectOrdinal L X) {g h k k' c : Nat}
    {e : Event} (hw : SameWarp L g h) (he : X.get (g, k) = some e)
    (hne : isElectEv e = false) (hc : elections X g k = c)
    (hh : c + 1 ≤ elections X h k') (hk' : k' < (X.tr h).length)
    (hfull : ∀ {i : EvId} {pc mask inst l}, X.Elect i pc mask inst l → mask = 4294967295) :
    PollBefore L K X (g, k) (h, k') := by
  have hcnt : c + 1 ≤ (X.tr h).countP isElectEv := by
    have := PTX.V5.Core.countP_take_mono isElectEv (X.tr h) (show k' ≤ (X.tr h).length by omega)
    rw [List.take_length] at this
    unfold elections at hh
    omega
  obtain ⟨b, x, hx, hp, hcb⟩ := MbarRing.Slot.exists_nth_countP isElectEv hcnt
  obtain ⟨pcx, kx⟩ := x
  cases kx with
  | elect mask inst l =>
    have hgetb : X.get (h, b) = some ⟨pcx, .elect mask inst l⟩ := hx
    have hEb : X.Elect (h, b) pcx mask inst l := hgetb
    have hbk : b < k' := pos_before hcb (by unfold elections at hh; omega)
    have hm : electMember mask (laneOf L g) := by
      rw [hfull hEb]
      have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
      revert hl
      generalize laneOf L g = lane
      revert lane
      decide
    obtain ⟨a, hpar⟩ := ElectOrd.partner hX (sameWarp_symm hw) hEb hm
    obtain ⟨p1, p2, m1, m2, i1, l1, l2, h1, h2⟩ := hpar
    have hord' := hord (sameWarp_symm hw) h1 h2
    have hna : elections X g a = c := by
      unfold elections
      rw [← hord']
      exact hcb
    have hka : k < a := count_after (p := isElectEv) he hne (by unfold elections at hna hc; omega)
      ⟨_, h2, by simp [isElectEv]⟩
    have h2' := h2
    rw [hfull h2] at h2'
    have hEb' := hEb
    rw [hfull hEb] at hEb'
    exact ⟨a, hka, coll_depBefore (c := (true, c)) hX hord hw ⟨⟨_, _, _, h2'⟩, hna⟩
      ⟨⟨_, _, _, hEb'⟩, by unfold elections; exact hcb⟩ hbk hk'⟩
  | _ => simp [isElectEv] at hp

/-- **A poll is met through shuffles**: when `h` has made more shuffles before its event at `k'`
than `g` before its poll at `k`, the poll precedes `h`'s event (`PollBefore`). Unlike `meet_shfl`
no exit premise is needed: if `g` exited before the shuffle of that ordinal, its exit is the
witness of `h`'s shuffle and comes after the poll. -/
theorem meet_poll_shfl {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0}
    {X : Execution} (hX : Consistent L K A mem0 X) {g h k k' pc : Nat} {l : Loc} {p : Nat}
    {ok acq : Bool} {sc : MbarScope} (hw : SameWarp L g h)
    (he : X.get (g, k) = some ⟨pc, .wait l p ok acq sc⟩)
    (hlt : ((X.tr g).take k).countP Execution.isShfl <
      ((X.tr h).take k').countP Execution.isShfl)
    (hk' : k' < (X.tr h).length) : PollBefore L K X (g, k) (h, k') := by
  let c := ((X.tr g).take k).countP Execution.isShfl
  have hcnt := PTX.V5.Core.countP_take_mono Execution.isShfl (X.tr h) (Nat.le_of_lt hk')
  rw [List.take_length] at hcnt
  obtain ⟨b, hb⟩ := Step.exists_shflK (X := X)
    (show c + 1 ≤ (X.tr h).countP Execution.isShfl by dsimp [c]; omega)
  obtain ⟨⟨pb, md, x, y, z, r, o, hget⟩, hnb⟩ := id hb
  have hbk : b < k' := pos_before hnb hlt
  have hr : Ready L X (h, b) := hX.dependency.ready _ (by simp [Returned, hget, Kind.resume])
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  have hmem := maskNeeds_mem L shflClass X (h, b) hget rfl hl
    (Nat.testBit_two_pow_sub_one 32 _ ▸ decide_eq_true hl)
  have hneed : Need.node (fun t => ∃ j, t = .thread (warpLane L h (laneOf L g), j) ∧
      MaskWait L shflClass X (warpLane L h (laneOf L g), j) (h, b)) ∈ Needs L X (h, b) := by
    simpa only [Needs, hget, KindNeeds] using hmem
  obtain ⟨-, hpres, j, rfl, hmw⟩ := hr _ hneed
  have hwl := Step.warpLane_of_sameWarp (sameWarp_symm hw)
  have hmw' := hwl ▸ hmw
  obtain ⟨_, m', n', _, hat, hj⟩ := hmw'
  obtain ⟨rfl, hb'⟩ := (maskK_shflClass _ _ _ _).mp hat.1
  have heq := hb'.2.symm.trans hnb
  change n' = c at heq
  subst n'
  have hkj : k < j := by
    rcases hj with hs | ⟨-, hx⟩
    · obtain ⟨⟨_, _, _, _, _, _, _, hsg⟩, hnu⟩ := ((maskK_shflClass _ _ _ _).mp hs.1).2
      exact count_after he rfl hnu ⟨_, hsg, rfl⟩
    · obtain ⟨p', hge, -⟩ := (maskExitK_shflClass _ _ _ _).mp hx
      have hlast := Execution.exit_last hX hw.1.1 hge
      have hseen := (List.getElem?_eq_some_iff.mp he).1
      change k < (X.tr g).length at hseen
      change j + 1 = (X.tr g).length at hlast
      have hne : k ≠ j := by rintro rfl; rw [he] at hge; cases hge
      omega
  have hwit : Witness L X (.thread (g, j)) (h, b) :=
    Witness.of_need L hneed (hwl ▸ hpres) ⟨j, by rw [hwl], hmw⟩
  exact ⟨j, hkj, .tail (.single (.inl (DepStep.of_witness L hwit)))
    (.inl (DepStep.of_resumes L (Resumes.of_blocking hget rfl ⟨rfl, hbk, hk'⟩)))⟩

/-- **Rounds of a poll met through shuffles** (`PTX.V5.PollRounds`): at every position followed by
a poll branch, of two distinct lanes of a warp polling there, the lane in the earlier round has
made fewer shuffles before its poll than the other before its poll (`meet_poll_shfl`). -/
theorem PollRounds.of_shfl {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0}
    {X : Execution} (hX : Consistent L K A mem0 X)
    (hshfl : ∀ g h k k' pc m m' p p' ok ok' acq acq' sc sc', g < L.threads → h < L.threads →
      g ≠ h → SameWarp L g h → X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
      X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩ → PTX.V5.pollBranch K (pc + 1) = true →
      (m ≠ m' ∨ A.any (·.uniPoll (pc + 1)) = false) →
      pollRound pc ((X.tr g).take k) < pollRound pc ((X.tr h).take k') →
      ((X.tr g).take k).countP Execution.isShfl < ((X.tr h).take k').countP Execution.isShfl) :
    PollRounds L K A X := by
  intro g h k k' pc m m' p p' ok ok' acq acq' sc sc' hg hh hgh hw he he' hpb hd hlt
  exact meet_poll_shfl hX hw he
    (hshfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg hh hgh hw he he' hpb hd hlt)
    (List.getElem?_eq_some_iff.mp he').1

end PTX.V5.Domain
