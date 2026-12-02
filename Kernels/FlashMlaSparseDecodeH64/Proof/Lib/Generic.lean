-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Machine
public import Lemmas.V5.Frame
public import Lemmas.V5.Progress.Poll
public import Lemmas.V5.Kernel.Next
public import Lemmas.V5.Domain.Trace
public import Lemmas.V5.Progress.Bar
public import Lemmas.V5.Progress.Warp
public import Lemmas.Hw.Step.WarpVoteMode
public import Lemmas.V5.Cert.StaticSafe
public import Lemmas.Hw.Step.ReadSource
public import Lemmas.Hw.Step.BulkWaitReady
public import Lemmas.Hw.Step.BarArrival
public import Lemmas.Hw.Step.RegIssue
public import Lemmas.Hw.Tmem.Tmem1ReadyG
public import Lemmas.Hw.Step.TmemPair
public import Lemmas.Exec.Quiet.Step.CtaBarFinishExit
public import Lemmas.Hw.Step.WarpVote
public import Lemmas.Kernel.SharedLifetime
public import Lemmas.Protocol.FirstPublished
public import Lemmas.Protocol.ObjectSource
public import Lemmas.Protocol.PairTmaRing.Hyp
public import Core.Thread.SetMaxNReg

public section

/-! # Kernel-generic facts without a thread machine

Facts about a consistent execution that do not mention a thread machine: undefined behaviour and
the exit end a thread, mode votes agree, and the object, register-request and shared-lifetime
classes of `Unsafe` from their kernel-level premises. They are stated over `PTX.V5` and Core only,
so a proof that uses them does not reach the legacy site-machine layer. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5.Core AsyncCopy

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **No event of a thread follows its undefined-behaviour event.** -/
theorem ubLast (hX : Consistent L K A mem0 X) {j k pc : Nat}
    {f : Fault} {e : Event} (hj : X.get (g, j) = some ⟨pc, .ub f⟩) (he : X.get (g, k) = some e) :
    k ≤ j := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨o, hr⟩ := hX.thr g hg
  have h1 := V5.run_end_last hr hj (.inl ⟨f, rfl⟩)
  have h2 := (List.getElem?_eq_some_iff.mp he).1
  change k < (X.tr g).length at h2
  omega

/-- **In a complete execution a launched thread that was not canceled ends with an exit.** -/
theorem exitLast (hc : Complete L X) (hg : g < L.threads) (hcl : ¬ ClcCanceled L X g) :
    ∃ k pc, k + 1 = (X.tr g).length ∧ X.get (g, k) = some ⟨pc, .exit⟩ := by
  rcases hc.1 g hg with h | ⟨pc, hl⟩
  · exact absurd h hcl
  · have hne : X.tr g ≠ [] := fun h => by rw [h] at hl; cases hl
    have hpos : 0 < (X.tr g).length := List.length_pos_iff.mpr hne
    refine ⟨(X.tr g).length - 1, pc, by omega, ?_⟩
    change (X.tr g)[(X.tr g).length - 1]? = _
    rw [← List.getLast?_eq_getElem?, hl]

/-- **Two lanes of a warp receive the same result from their `n`-th mode votes with mask `m`**,
when every vote with mask `m` of a lane of the warp has mode `q`. -/
theorem voteModeSame (hX : Consistent L K A mem0 X) (hb : L.block % 32 = 0) {g h i j n m : Nat}
    {q : VoteMode} {pc pc' : Nat} {a a' r r' : Bool} (hg : g < L.threads)
    (hq : ∀ y k e p, SameWarp L g y → X.get (y, k) = some e → voteClass e.kind = some p →
      p.mask = m → p.qual = q)
    (hs : SameWarp L g h) (he : X.get (g, i) = some ⟨pc, .voteMode q m a r⟩)
    (he' : X.get (h, j) = some ⟨pc', .voteMode q m a' r'⟩)
    (hk : X.MaskK voteClass (g, i) m n) (hk' : X.MaskK voteClass (h, j) m n) : r = r' := by
  classical
  let part : Nat → Option Bool := fun l =>
    if hA : l < 32 ∧ m.testBit l = true ∧ ∃ j, X.MaskK voteClass (g - laneOf L g + l, j) m n then
      some (Classical.choose (Classical.choose_spec (Classical.choose_spec hA.2.2).1)).input
    else none
  have hMI : MaskInstance L voteClass X g m n q part := by
    intro l hl
    obtain ⟨hsw, -⟩ := Step.sameWarp_lane hb hg hl
    refine ⟨fun hbit => ?_, fun hbit => by simp [part, hbit]⟩
    by_cases hA : ∃ j, X.MaskK voteClass (g - laneOf L g + l, j) m n
    · left
      have hA' : l < 32 ∧ m.testBit l = true ∧ ∃ j, X.MaskK voteClass (g - laneOf L g + l, j) m n :=
        ⟨hl, hbit, hA⟩
      have hcnt := (Classical.choose_spec hA'.2.2).2
      obtain ⟨hget, hp, hpm⟩ := Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec hA'.2.2).1)
      set ev := Classical.choose (Classical.choose_spec hA'.2.2).1
      set p := Classical.choose (Classical.choose_spec (Classical.choose_spec hA'.2.2).1)
      refine ⟨_, ev.pc, ev.kind, p.input, hget, ?_, ⟨⟨ev, p, hget, hp, hpm⟩, hcnt⟩, ?_⟩
      · rw [hp, ← hq _ _ _ p hsw hget hp hpm, ← hpm]
      · show (if hA : _ then _ else _) = _
        rw [dite_eq_left_of_eq_true (eq_true hA')]
    · right
      obtain ⟨k, pck, hx⟩ := (Step.vote_lane_of_ready hX hk hsw (by
        rw [(Step.sameWarp_lane hb hg hl).2]; exact hbit)).resolve_left hA
      refine ⟨⟨k, pck, hx, ?_⟩, by simp [part, hA]⟩
      by_contra hgt
      obtain ⟨j0, e0, -, he0, hv0, hc0⟩ := exists_nthEv (X := X)
        (p := fun ev => (voteClass ev.kind).any (·.mask == m)) (g := g - laneOf L g + l)
        (k := k) (n := n) (by omega)
      simp only [Option.any_eq_true, beq_iff_eq] at hv0
      obtain ⟨p0, hp0, hpm0⟩ := hv0
      exact hA ⟨j0, ⟨e0, p0, he0, hp0, hpm0⟩, hc0⟩
  have hMI' : MaskInstance L voteClass X h m n q part := by
    have hl : h - laneOf L h = g - laneOf L g := by
      have := Step.warpLane_of_sameWarp hs
      unfold warpLane at this
      have : laneOf L h ≤ h := Nat.le_trans (Nat.mod_le _ _) (Nat.mod_le _ _)
      omega
    intro l hl'
    rw [hl]
    exact hMI l hl'
  rw [hX.warpValue.1 g i pc q m a r n he hk part hMI,
    hX.warpValue.1 h j pc' q m a' r' n he' hk' part hMI']

/-- **Two lanes of two warps receive the same result from their `n`-th mode votes with mask `m`**,
when every lane of the mask has its `n`-th vote in both warps with equal inputs. -/
theorem voteModePair (hX : Consistent L K A mem0 X) {g h i j n m : Nat} {q : VoteMode}
    {pc pc' : Nat} {a a' r r' : Bool} (hm : ∀ l < 32, m.testBit l = true)
    (he : X.get (g, i) = some ⟨pc, .voteMode q m a r⟩)
    (he' : X.get (h, j) = some ⟨pc', .voteMode q m a' r'⟩)
    (hk : X.MaskK voteClass (g, i) m n) (hk' : X.MaskK voteClass (h, j) m n)
    (hlane : ∀ l < 32, ∃ v : Bool,
      (∃ i' pc1 r1, X.get (g - laneOf L g + l, i') = some ⟨pc1, .voteMode q m v r1⟩ ∧
        X.MaskK voteClass (g - laneOf L g + l, i') m n) ∧
      (∃ j' pc2 r2, X.get (h - laneOf L h + l, j') = some ⟨pc2, .voteMode q m v r2⟩ ∧
        X.MaskK voteClass (h - laneOf L h + l, j') m n)) : r = r' := by
  classical
  let part : Nat → Option Bool := fun l =>
    if hl : l < 32 then some (Classical.choose (hlane l hl)) else none
  have hMI : MaskInstance L voteClass X g m n q part := by
    intro l hl
    obtain ⟨⟨i', pc1, r1, hget, hmk⟩, -⟩ := Classical.choose_spec (hlane l hl)
    refine ⟨fun _ => Or.inl ⟨i', pc1, .voteMode q m _ r1, _, hget, rfl, hmk, ?_⟩,
      fun hbit => by rw [hm l hl] at hbit; cases hbit⟩
    simp [part, hl]
  have hMI' : MaskInstance L voteClass X h m n q part := by
    intro l hl
    obtain ⟨-, ⟨j', pc2, r2, hget, hmk⟩⟩ := Classical.choose_spec (hlane l hl)
    refine ⟨fun _ => Or.inl ⟨j', pc2, .voteMode q m _ r2, _, hget, rfl, hmk, ?_⟩,
      fun hbit => by rw [hm l hl] at hbit; cases hbit⟩
    simp [part, hl]
  rw [hX.warpValue.1 g i pc q m a r n he hk part hMI,
    hX.warpValue.1 h j pc' q m a' r' n he' hk' part hMI']

/-- **ERR-OBJECT-LIFETIME from initialization first** (no invalidation, initialization first and
published, fault-free records, no access of an object, no group overlap or unallocated range). -/
theorem noTmaUnsafeFirst (hX : Consistent L K A mem0 X)
    (hinval : ∀ v m, ¬ X.MbInval v m)
    (hfirst : ∀ m, (X.objects m) ≠ [] → ∃ c, PairTmaRing.InitFirst X m c)
    (hpub : ∀ m e c, X.MbInit e m c → ∀ s ∈ X.objects m, (∀ n, s.action ≠ .init n) →
      InitPublished L X e s.id.issuer m)
    (hfault : ∀ m r, r ∈ X.objects m → (∀ n, r.action ≠ .init n) → r.fault = none)
    (hacc : ∀ e a w i m c l, X.Intent e a w → X.MbInit i m c → a.Covers l →
      ¬ Acc.Covers { loc := m, size := 8 } l)
    (hov : ¬ CpAsyncOverlap X) (hmask : ¬ MaskedRangeUnalloc mem0 X) :
    ¬ TmaUnsafe L mem0 X := by
  have hfirst' : ∀ m r, r ∈ X.objects m → ∃ c r0, (X.objects m)[0]? = some r0 ∧
      r0.action = .init c ∧ r0.fault = none ∧
      ∀ q ∈ X.objects m, (∃ n, q.action = .init n) → q = r0 := by
    intro m r hr
    obtain ⟨c, hc⟩ := hfirst m (List.ne_nil_of_mem hr)
    obtain ⟨r0, h0, ha0, hf0, hone⟩ := hc r hr
    exact ⟨c, r0, h0, ha0, hf0, hone⟩
  rintro (⟨m, r, hrm, hf⟩ | ⟨m, r, hrm, hp⟩ | ⟨e, a, w, i, m, c, l, hint, hi, hla, hlm, -⟩ | h | h)
  · obtain ⟨c, r0, -, -, hf0, hone⟩ := hfirst' m r hrm
    by_cases hn : ∃ n, r.action = .init n
    · rw [fault_of_first hf0 hone hrm hn] at hf; exact absurd hf (by simp)
    · rw [hfault m r hrm fun n h => hn ⟨n, h⟩] at hf; exact absurd hf (by simp)
  · obtain ⟨c, r0, h0, ha0, hf0, -⟩ := hfirst' m r hrm
    cases record_source hX.tma.2.2.1 (List.mem_of_getElem? h0) with
    | @init g j pc c' hid he ha' =>
      rw [ha0] at ha'
      cases ha'
      exact hp (objectPublished_of_first hX h0 hid ha0 hf0 ⟨pc, he⟩ hinval
        (fun s hs hnon => hpub m (g, j) c ⟨pc, he⟩ s hs hnon) hrm)
    | inval _ _ ha' | arrive _ _ ha' | wait _ _ ha' | tensor _ _ _ ha' | commit _ _ _ ha'
    | clc _ _ _ _ ha' | increment _ _ ha' | arriveOn _ _ _ _ ha' | bulk _ _ _ _ ha' =>
      rw [ha0] at ha'; cases ha'
  · exact hacc e a w i m c l hint hi hla hlm
  · exact hov h
  · exact hmask h

/-- **ERR-OBJECT-LIFETIME for a kernel without linear copies.** -/
theorem noTmaUnsafeNoCopy (hX : Consistent L K A mem0 X)
    (hinval : ∀ v m, ¬ X.MbInval v m)
    (hfirst : ∀ m, (X.objects m) ≠ [] → ∃ c, PairTmaRing.InitFirst X m c)
    (hpub : ∀ m e c, X.MbInit e m c → ∀ s ∈ X.objects m, (∀ n, s.action ≠ .init n) →
      InitPublished L X e s.id.issuer m)
    (hfault : ∀ m r, r ∈ X.objects m → (∀ n, r.action ≠ .init n) → r.fault = none)
    (hacc : ∀ e a w i m c l, X.Intent e a w → X.MbInit i m c → a.Covers l →
      ¬ Acc.Covers { loc := m, size := 8 } l)
    (hcopy : ∀ i s, ¬ X.Copy i s) : ¬ TmaUnsafe L mem0 X :=
  noTmaUnsafeFirst hX hinval hfirst hpub hfault hacc
    (not_cpAsyncOverlap_of_none fun i s h _ => hcopy i s h)
    (not_maskedRangeUnalloc_of_none fun i s _ h _ => hcopy i s h)

namespace SetMaxNRegGen
open SetMaxNReg

/-- The request count a thread's earlier events leave, from the end. -/
theorem priorFoldl :
    ∀ (k : Nat) (es : List Event) {m : Nat},
      (es.take k).foldl (fun old ev => match ev.kind with
        | .setMaxReg _ n _ => some n | _ => old) none = some m →
      ∃ j < k, ∃ pc inc inst, es[j]? = some ⟨pc, .setMaxReg inc m inst⟩ ∧
        (es.take k).countP isRequest = (es.take j).countP isRequest + 1
  | 0, es, m, h => by simp at h
  | k + 1, es, m, h => by
    by_cases hk : k < es.length
    · rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
        List.foldl_append] at h
      simp only [List.foldl_cons, List.foldl_nil] at h
      have htk : (es.take (k + 1)).countP isRequest =
          (es.take k).countP isRequest + (if isRequest es[k] then 1 else 0) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
          List.countP_append]
        simp
      have hget : es[k]? = some es[k] := List.getElem?_eq_getElem hk
      generalize es[k] = x at h htk hget
      obtain ⟨pc, kd⟩ := x
      cases kd with
      | setMaxReg inc n inst =>
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨k, by omega, pc, inc, inst, hget, by simp [htk, isRequest]⟩
      | _ =>
        obtain ⟨j, hj, pc', inc, inst, hget', hc⟩ := priorFoldl k es h
        exact ⟨j, by omega, pc', inc, inst, hget', by simp [htk, isRequest, hc]⟩
    · have h1 : es.take (k + 1) = es.take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [h1] at h ⊢
      obtain ⟨j, hj, rest⟩ := priorFoldl k es h
      exact ⟨j, by omega, rest⟩

/-- **The prior count of a request is its thread's previous request's**, whose ordinal is one
less. -/
theorem priorEq {e : EvId} {m : Nat} (h : prior X e = some m) :
    ∃ j < e.2, ∃ pc inc inst, Request X (e.1, j) pc inc m inst ∧
      ordinal X (e.1, j) + 1 = ordinal X e := by
  obtain ⟨j, hj, pc, inc, inst, hget, hc⟩ := priorFoldl e.2 (X.tr e.1) h
  exact ⟨j, hj, pc, inc, inst, hget, hc.symm⟩

end SetMaxNRegGen

/-- **ERR-SETMAXNREG for threads that make one request each**: every request is a thread's first
(`hfirst`), so no prior count and no group clause apply; its direction and count are the
warpgroup's. -/
theorem noSetMaxNRegFirst {A : List Assumption} (hb : 0 < L.block ∧ L.block % 128 = 0)
    (R : Nat → Bool × Nat)
    (hR : ∀ g k pc inc n inst, X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩ → (inc, n) = R g)
    (hW : ∀ g h, SetMaxNReg.SameGroup L g h → R g = R h)
    (hfirst : ∀ e pc inc n inst, SetMaxNReg.Request X e pc inc n inst →
      SetMaxNReg.ordinal X e = 0) :
    ¬ SetMaxNReg.UnsafeAt A L X := by
  rintro ⟨⟨g, k⟩, pc, inc, n, inst, hr, ⟨m, hm, -⟩ | h2 | ⟨f, pc', inc', n', inst', hs, hf, -,
    hne⟩ | ⟨-, hpos, -⟩⟩
  · obtain ⟨j, -, pcj, incj, instj, hj, hord⟩ := SetMaxNRegGen.priorEq hm
    have := hfirst _ pc inc n inst hr
    omega
  · simp only at h2
    have hx : g % L.block < L.block := Nat.mod_lt _ hb.1
    omega
  · have e1 := hR g k pc inc n inst hr
    have e2 := hR f.1 f.2 pc' inc' n' inst' hf
    rw [← hW g f.1 hs, ← e1] at e2
    simp only [Prod.mk.injEq] at e2
    rcases hne with h1 | h1
    · exact h1 e2.1.symm
    · exact h1 e2.2.symm
  · have := hfirst _ pc inc n inst hr
    omega

/-- **A thread instruction that uses shared memory is no exit.** -/
theorem sharedUseThreadEvent {e : EvId} {c : Nat} (h : SharedUse L X (.thread e) c) :
    ∃ ev, X.get e = some ev ∧ ∀ pc, ev ≠ ⟨pc, .exit⟩ := by
  rcases h with ⟨-, ⟨a, w, hi, -⟩ | ⟨addr, act, ho⟩⟩ | ⟨i, s, he, ⟨pc, hc⟩, -⟩ | ⟨_, _, _, _, _, _,
      he, -⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩
  · rcases hi with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨old, new, pc, he⟩
    all_goals exact ⟨_, he, fun _ h => by cases h⟩
  · exact objectAction_thread ho
  · cases he
    exact ⟨_, hc, fun _ h => by cases h⟩
  · cases he
  · cases he
  · cases he

/-- **ERR-SHARED-LIFETIME for own-CTA shared memory**: every use is of the issuer's CTA, and every
asynchronous use is finished once its CTA has exited; thread uses are finished by program
order. -/
theorem noSharedLifetimeOwn (hX : Consistent L K A mem0 X)
    (hown : ∀ e c, SharedUse L X e c → c = e.issuer.1 / L.block)
    (hasync : ∀ i p c, SharedUse L X (.async i p) c → CtaExited L X c →
      SharedFinished L K A X (.async i p) c) :
    ¬ SharedLifetimeUnsafe L K A X := by
  rintro ⟨e, c, hu, (⟨hne, -⟩ | ⟨hx, hnf⟩)⟩
  · exact hne (hown e c hu)
  · rcases e with i | ⟨i, p⟩
    · obtain ⟨ev, he, hne⟩ := sharedUseThreadEvent hu
      have hc := hown _ c hu
      exact hnf (SharedFinished.of_thread (fun g hg => hX.outside g hg) he hne hc.symm hx)
    · exact hnf (hasync i p c hu hx)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

/-! ## Following, invariants and counts along a V5 site machine's states

The induction that follows every thread (`followedOn`, along an order with an induction principle
such as `lexOrder`), the invariant along a thread's states (`stateAt_inv`) and the ghost counts of
a counted machine (`count_closed`, `count_eq`), over `PTX.V5.Frame.stateAt` of any family of
`PTX.V5.SiteMachine`s. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.VFrame
open PTX PTX.V5 PTX.V5.Frame

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
  {C : (g : Nat) → SiteMachine mode K A L g} {X : Execution} {g : Nat}

/-- An induction principle on the events of `X` along `r`. -/
@[expose]
def Inductive (X : Execution) (r : EvId → EvId → Prop) : Prop :=
  ∀ Q : EvId → Prop,
    (∀ i e, X.get i = some e → (∀ j e', X.get j = some e' → r j i → Q j) → Q i) →
    ∀ i e, X.get i = some e → Q i

/-- The order by a measure, with the position in the trace as the tie-break. -/
@[expose]
def lexOrder (μ : EvId → Nat) (j i : EvId) : Prop :=
  μ j < μ i ∨ (μ j = μ i ∧ j.2 < i.2)

theorem inductive_lex (μ : EvId → Nat) : Inductive X (lexOrder μ) := by
  intro Q step
  have wf : WellFounded (lexOrder μ) := by
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) fun i : EvId => (μ i, i.2))
      ?_ (InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf))
    intro j i h
    rcases h with h | ⟨h1, h2⟩
    · exact Prod.Lex.left _ _ h
    · show Prod.Lex _ _ (μ j, j.2) (μ i, i.2)
      rw [h1]
      exact Prod.Lex.right _ h2
  intro i
  induction i using wf.induction with
  | h i ih => exact fun e he => step i e he fun j e' he' hr => ih j hr e' he'

/-- A good step: the machine does not stop, and the successor satisfies `J`. -/
@[expose]
def StepGood (C : (g : Nat) → SiteMachine mode K A L g) (J : ∀ g, (C g).D → Prop) (g : Nat)
    (d : (C g).D) (e : Event) : Prop :=
  (C g).next d e ≠ some none ∧ ∀ d', (C g).next d e = some (some d') → J g d'

/-- A bad event: fired from a followed state that satisfies `J`, by a step that is not good. -/
@[expose]
def Bad (C : (g : Nat) → SiteMachine mode K A L g) (J : ∀ g, (C g).D → Prop) (X : Execution)
    (i : EvId) : Prop :=
  ∃ d e, X.get i = some e ∧ stateAt C X i.1 i.2 = some (some d) ∧ J i.1 d ∧
    ¬ StepGood C J i.1 d e

variable {J : ∀ g, (C g).D → Prop}

/-- **A thread none of whose first `n` events is bad is followed before its `n`-th event.** -/
theorem followedAt_of_noBad (h0 : J g (C g).init) :
    ∀ n, (∀ j < n, ¬ Bad C J X (g, j)) → FollowedAt C J X g n := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨by rw [stateAt_zero]; simp, fun d hd => ?_⟩
    rw [stateAt_zero] at hd
    cases hd
    exact h0
  | succ n ih =>
    intro hb
    have hn := ih fun j hj => hb j (by omega)
    by_cases hlen : n < (X.tr g).length
    · obtain ⟨e, he⟩ : ∃ e, (X.tr g)[n]? = some e := ⟨_, List.getElem?_eq_getElem hlen⟩
      unfold FollowedAt
      rw [stateAt_succ he]
      cases hσ : stateAt C X g n with
      | none =>
        simp only [Option.bind_none]
        exact ⟨(fun h => by cases h), (fun d hd => by cases hd)⟩
      | some σ =>
        cases σ with
        | none => exact absurd hσ hn.1
        | some d =>
          have hgood : StepGood C J g d e := by
            by_contra hbad
            exact hb n (Nat.lt_succ_self n) ⟨d, e, he, hσ, hn.2 d hσ, hbad⟩
          exact ⟨hgood.1, fun d' hd' => hgood.2 d' hd'⟩
    · unfold FollowedAt at hn ⊢
      rw [stateAt_of_le (by omega)]
      rw [stateAt_of_le (by omega)] at hn
      exact hn

/-- **Every machine of a thread in `Q` is followed, at states that satisfy `J`**, when each event
of such a thread fired from a followed state that satisfies `J` makes a good step once no
`r`-predecessor in a thread of `Q` is bad. -/
theorem followedOn {Q : Nat → Prop} {r : EvId → EvId → Prop} (hr : Inductive X r)
    (h0 : ∀ g, Q g → J g (C g).init)
    (step : ∀ g k d e, Q g → X.get (g, k) = some e → stateAt C X g k = some (some d) → J g d →
      (∀ j, r j (g, k) → Q j.1 → ¬ Bad C J X j) → StepGood C J g d e)
    (hg : Q g) (k : Nat) : FollowedAt C J X g k := by
  have claim := hr (fun i => Q i.1 → ¬ Bad C J X i) fun i e he ih hQ => by
    rintro ⟨d, e', he', hσ, hJ, hbad⟩
    refine hbad (step i.1 i.2 d e' hQ he' hσ hJ fun j hj hQj hB => ?_)
    obtain ⟨_, ej, hej, -⟩ := id hB
    exact ih j ej hej hj hQj hB
  refine followedAt_of_noBad (h0 g hg) k fun j _ hB => ?_
  obtain ⟨_, e, he, -⟩ := id hB
  exact claim (g, j) e he hg hB

/-- One more event in a prefix adds its count. -/
theorem countP_take_succ_ite (P : Event → Bool) {l : List Event} {k : Nat} {e : Event}
    (he : l[k]? = some e) :
    (l.take (k + 1)).countP P = (l.take k).countP P + (if P e = true then 1 else 0) := by
  rw [List.take_add_one, he]
  simp [List.countP_append]

/-- **An invariant along the thread's states.** -/
theorem stateAt_inv (I : Nat → (C g).D → Prop) (h0 : I 0 (C g).init)
    (hs : ∀ k e s s', (X.tr g)[k]? = some e → stateAt C X g k = some (some s) → I k s →
      (C g).next s e = some (some s') → I (k + 1) s') :
    ∀ k s, k ≤ (X.tr g).length → stateAt C X g k = some (some s) → I k s := by
  intro k
  induction k with
  | zero =>
    intro s _ h
    rw [stateAt_zero] at h
    cases h
    exact h0
  | succ k ih =>
    intro s' hk h
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [stateAt_succ he] at h
    cases hσ : stateAt C X g k with
    | none => rw [hσ] at h; cases h
    | some o =>
      cases o with
      | none => rw [hσ] at h; cases h
      | some s =>
        rw [hσ] at h
        exact hs k e s s' he hσ (ih s (by omega) hσ) h

/-- **A count with a closed form**: the thread's events before a state that satisfy `P` number
`f` of the state. -/
theorem count_closed (P : Event → Bool) (f : (C g).D → Nat) (h0 : f (C g).init = 0)
    (hs : ∀ k e s s', (X.tr g)[k]? = some e → stateAt C X g k = some (some s) →
      ((X.tr g).take k).countP P = f s → (C g).next s e = some (some s') →
      f s' = f s + (if P e = true then 1 else 0)) :
    ∀ k s, stateAt C X g k = some (some s) → ((X.tr g).take k).countP P = f s := by
  have key := stateAt_inv (C := C) (X := X) (g := g)
    (fun k s => ((X.tr g).take k).countP P = f s) (by simp [h0]) (by
      intro k e s s' he hσ hI hn
      rw [countP_take_succ_ite P he, hI, hs k e s s' he hσ hI hn])
  intro k s h
  by_cases hk : k ≤ (X.tr g).length
  · exact key k s hk h
  · rw [stateAt_of_le (by omega)] at h
    rw [List.take_of_length_le (by omega), ← List.take_length (l := X.tr g)]
    exact key _ s le_rfl h

/-- **A ghost count is the count of the thread's events of its class so far.** -/
theorem count_eq {κ : Type} {C : (g : Nat) → SiteMachine mode K A L g}
    {cls : Nat → κ → Event → Bool} {k : Nat} {dn : ((C g).counted (cls g)).D}
    (h : stateAt (fun g => (C g).counted (cls g)) X g k = some (some dn)) (c : κ) :
    dn.2 c = ((X.tr g).take k).countP (cls g c) := by
  have hm := SiteMachine.counted_after_map (C := C g) (cls := cls g) ((X.tr g).take k)
    (some (C g).init) fun _ => 0
  have h' : ((C g).counted (cls g)).toMachine.after (some ((C g).init, fun _ => 0))
      ((X.tr g).take k) = some (some dn) := h
  simp only [Option.map_some] at hm
  rw [h'] at hm
  cases ha : (C g).toMachine.after (some (C g).init) ((X.tr g).take k) with
  | none => rw [ha] at hm; cases hm
  | some σ =>
    cases σ with
    | none => rw [ha] at hm; cases hm
    | some d =>
      rw [ha] at hm
      cases hm
      simp

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.VFrame

/-! ## Next events and producer lags in the V5 progress proof -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.VProgress
open PTX PTX.V5 PTX.V5.Progress MBarrier

noncomputable section

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
  {M : Timed mode K A L} {X : Execution} {g : Nat} {e : Event}

/-- **The next event of lane `g`**: a consistent execution extends `g`'s trace by `e`. -/
@[expose]
def NextEv (L : Launch) (K : Kernel) (A : List Assumption) (mem0 : Mem0) (X : Execution)
    (g : Nat) (e : Event) : Prop :=
  ∃ Y, Consistent L K A mem0 Y ∧ (Y.tr g).take (X.tr g).length = X.tr g ∧
    Y.get (g, (X.tr g).length) = some e

/-- A lane with a next event is launched. -/
theorem NextEv.lt (h : NextEv L K A mem0 X g e) : g < L.threads := by
  obtain ⟨Y, hY, -, he⟩ := h
  exact V5.Frame.lt_of_get hY he

section
variable (M : Timed mode K A L)

/-- **A channel's blocker shape at a wait on `m` with parity `q`**: `m` has a state, and when its
phase has the poll's parity the lane has a blocker. -/
@[expose]
def WaitBlk (X : Execution) (g : Nat) (m : Loc) (q : Nat) : Prop :=
  ∃ before, stateBefore (X.objects m) (X.objects m).length = some before ∧
    (before.phase % 2 = q % 2 → Blk M X g)

end

/-- **A lagging producer of the waiter's cluster is a blocker**, against the waiter's time. -/
theorem blk_of_lagsN (hX : Consistent L K A mem0 X) (hub : ¬ HasUb X) (hg : g < L.threads)
    (hne : X.tr g ≠ []) {y : Nat} (hy : y < L.threads)
    (hc : L.clusterOfCta (y / L.block) = L.clusterOfCta (g / L.block))
    (hl : Lags M X y (threadTime M X g)) : Blk M X g :=
  .inr ⟨y, pending_of_noExit hX hg hne hy hc (hl hub).1, (hl hub).2⟩

/-- **The schedule of a hand-off on `m`, with the waiter's fact on its time** (`Lag` without the
waiter's machine state): `τ` is monotone; a waiter is no earlier than `τ` of its successful polls;
a producer is earlier than `τ` of its counted events plus `δ`; a producer that exits has made at
least `U` counted events; a waiter has fewer than `U + δ` successful polls. A channel states
`cons` with `NextEv` (a lane whose next event polls `m`). -/
structure LagN (M : Timed mode K A L) (X : Execution) (m : Loc) (δ : Nat) (prod cons : Nat → Prop)
    (τ : Nat → Nat) (U : Nat) (cnt : Event → Bool) : Prop where
  /-- The schedule is monotone. -/
  mono : ∀ a b, a ≤ b → τ a ≤ τ b
  /-- A waiter is no earlier than `τ` of its successful polls. -/
  wait : ∀ g, cons g → τ (okPolls m (X.tr g)) ≤ threadTime M X g
  /-- A producer is earlier than `τ` of its counted events plus `δ`. -/
  early : ∀ y, prod y → y < L.threads → threadTime M X y < τ ((X.tr y).countP cnt + δ)
  /-- A producer that exits has made at least `U` counted events. -/
  exit : ∀ y k pc, prod y → X.get (y, k) = some ⟨pc, .exit⟩ → U ≤ (X.tr y).countP cnt
  /-- A waiter has fewer than `U + δ` successful polls. -/
  bound : ∀ g, cons g → okPolls m (X.tr g) < U + δ

namespace LagN

variable {m : Loc} {δ : Nat} {prod cons : Nat → Prop} {τ : Nat → Nat} {U : Nat}
  {cnt : Event → Bool}

/-- **A producer short of the waited use is a blocker** of a waiter of `m`. -/
theorem blk (H : LagN M X m δ prod cons τ U cnt) (hX : Consistent L K A mem0 X)
    (hub : ¬ HasUb X) (hg : g < L.threads) (hc : cons g) (hne : X.tr g ≠ [])
    {y : Nat} (hy : prod y) (hyt : y < L.threads)
    (hcl : L.clusterOfCta (y / L.block) = L.clusterOfCta (g / L.block))
    (hshort : (X.tr y).countP cnt + δ ≤ okPolls m (X.tr g)) : Blk M X g := by
  refine blk_of_lagsN hX hub hg hne hyt hcl fun _ => ⟨fun k pc hx => ?_, ?_⟩
  · have h1 := H.exit y k pc hy hx
    have h2 := H.bound g hc
    omega
  · exact (H.early y hy hyt).trans_le ((H.mono _ _ hshort).trans (H.wait g hc))

end LagN

/-- An acquiring mbarrier wait. -/
@[expose]
def waitOp : Op → Bool
  | .mbarWait _ _ _ _ acq _ => acq
  | _ => false

/-- **The template of a poll instruction**: undefined behaviour, or a wait with a parity below 2
and the instruction's acquire flag. -/
theorem eventTmpl_mbarWait_cases {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {p b : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope} :
    (∃ f, eventTmpl A L g t (.mbarWait p b off par acq sc) = .ub f) ∨
      ∃ m q k sc', q < 2 ∧
        eventTmpl A L g t (.mbarWait p b off par acq sc) = .wait m q k acq sc' := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure]
  cases hm : mbarLoc L g t b off with
  | error f =>
    left
    simp only [ofExec, widenMbarScope, ite_self]
    exact ⟨f, rfl⟩
  | ok m =>
    cases hq : readBits L g t 32 par with
    | error f =>
      left
      simp only [ofExec, widenMbarScope, ite_self]
      exact ⟨f, rfl⟩
    | ok q =>
      right
      simp only [ofExec]
      cases acq <;> cases sc <;> simp only [widenMbarScope] <;> split_ifs <;>
        exact ⟨m, _, _, _, Nat.mod_lt _ (by decide), rfl⟩

/-- **A released lane at a wait steps** when its next failed poll has a blocker. -/
theorem wait_site_stepsUN (hA : Assumption.WfQuiet (fun _ => true) L K mem0 A)
    (hmax : Maximal L K A mem0 X) (hub : ¬ HasUb X) (hC : ∀ g < L.threads, (M.code g).Sound)
    (hp : V5.Frame.Pending L X g) {d : (M.code g).D}
    (hσ : V5.Frame.stateAt M.code X g (X.tr g).length = some (some d)) (hne : X.tr g ≠ [])
    (hrel : Step.Released L X g)
    (hk : ∀ ins, K.code[(M.code g).pc d]? = some ins → waitOp ins.op = true)
    {P : Event → Prop}
    (hS : ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState}, (M.code g).AtD d t →
      (M.code g).inv d → K.code[(M.code g).pc d]? = some ins →
      Fires ((M.code g).pc d) (eventTmpl A L g t ins.op) e o → (∀ f, e.kind ≠ .ub f) → P e)
    (hfin : ∀ l q ok sc, P ⟨(M.code g).pc d, .wait l q ok true sc⟩ →
      ∃ before, stateBefore (X.objects l) (X.objects l).length = some before)
    (hblk : ∀ l q sc, P ⟨(M.code g).pc d, .wait l q false true sc⟩ →
      NextEv L K A mem0 X g ⟨(M.code g).pc d, .wait l q false true sc⟩ → WaitBlk M X g l q)
    (h2 : 2 ≤ M.time g d) : Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX hub hp
  rcases V5.Frame.end_at_or_dead hC hp.1 hrun hσ with hs | ⟨u, f, hl, ho⟩
  · obtain ⟨t1, ins, hl, hat, hinv, hins, hout⟩ := hs
    have hop := hk ins hins
    obtain ⟨gd, op⟩ := ins
    cases op <;> simp [waitOp] at hop
    rename_i pr b off par acq sc0
    subst hop
    have hpc : t1.pc = (M.code g).pc d := (M.code g).atD_pc hat
    rcases eventTmpl_mbarWait_cases (A := A) (L := L) (g := g) (t := t1) (p := pr) (b := b)
      (off := off) (par := par) (acq := true) (sc := sc0) with
      ⟨f, hf⟩ | ⟨l, q, k, sc, _, htm⟩
    · rw [hf] at hout
      exact V5.Descent.ub_steps_q hA hX hp.1 hne hrel hrun hl hout
    have hfire (ok : Bool) :
        Fires ((M.code g).pc d) (eventTmpl A L g t1 (.mbarWait pr b off par true sc0))
          ⟨(M.code g).pc d, .wait l q ok true sc⟩ (some (k ok)) := by
      rw [htm]
      exact ⟨ok, rfl, rfl⟩
    have hP : ∀ ok, P ⟨(M.code g).pc d, .wait l q ok true sc⟩ := fun ok =>
      hS hat hinv hins (hfire ok) (fun _ => nofun)
    obtain ⟨before, hst⟩ := hfin l q true sc (hP true)
    have htime := threadTime_of hσ
    refine V5.Descent.mbar_wait_steps_q (pcw := (M.code g).pc d) (par := q)
      (Q := fun s => s = sc) hA hub hmax hp hrel hne ?_ hst ?_
    · intro t' hr' ok
      obtain rfl : t' = t := Option.some.inj (V5.Core.run_det hr' hrun)
      exact ⟨t1, k ok, sc, hl, ⟨_, hout, by rw [hpc]; exact hfire ok⟩, fun _ => rfl⟩
    · intro s hsc hpar hY
      subst s
      have hnext : NextEv L K A mem0 X g ⟨(M.code g).pc d, .wait l q false true sc⟩ :=
        ⟨_, hY.1,
          by simp [Step.failedPoll, Execution.snocObject, Execution.appendObject, Execution.snoc],
          by simp [Step.failedPoll, Execution.snocObject, Execution.appendObject, Execution.snoc,
            Execution.get]⟩
      obtain ⟨before', hst', hb⟩ := hblk l q sc (hP false) hnext
      rw [hst] at hst'
      cases hst'
      obtain ⟨o, ho, hrank⟩ :=
        (blk_failedPoll (hb hpar)).rank_lt (τ := threadTime M X g) (by omega) (by omega)
      exact ⟨o, ho, by rw [rank_released hrel]; exact hrank⟩
  · exact V5.Descent.ub_steps_q hA hX hp.1 hne hrel hrun hl ho

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.VProgress

public section

/-! ## Released sites and blocked collective progress under quiet extensions -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.VProgress
open PTX PTX.V5 PTX.V5.Progress PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy

noncomputable section

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
  {X : Execution} {M : Timed mode K A L} {C : (g : Nat) → SiteMachine mode K A L g}

section Released
/-- The class of an instruction's event. -/
inductive NextKind where
  | wait | warp | cluster | bar | reg | alloc | tmem | init | arrive | tensorLoad | tensorStore
  | mma | commit | bulkWait | tcLoad | read | quiet | store | exit | other
  deriving DecidableEq

/-- **The class of an instruction.** -/
@[expose]
def opKind : Op → NextKind
  | .ret | .exit => .exit
  | .mem a => match a.kind, a.sem, a.nc with
    | .load, .weak, false | .load, .acquire, false => .read
    | .store, .weak, _ => .store
    | _, _, _ => .other
  | .fence (.proxy ..) | .fenceMbarInit | .bulkCommit | .clcQuery .. => .quiet
  | .mbarInit .. => .init
  | .mbarArrive .. => .arrive
  | .mbarWait .. => .wait
  | .bulkWait .. => .bulkWait
  | .cpTensor .. => .tensorLoad
  | .cpTensorStore .. => .tensorStore
  | .tcCommit .. => .commit
  | .tcMma .. => .mma
  | .tcLd .. | .tcWaitLd => .tcLoad
  | .tcAlloc .. => .alloc
  | .tcDealloc .. | .tcRelinquish .. => .tmem
  | .cluster _ => .cluster
  | .barSync .. | .barSyncN .. | .barArrive .. => .bar
  | .setMaxReg .. => .reg
  | .warp _ => .warp
  | _ => .other

/-- The kinds `released_steps` does not perform. -/
@[expose]
def NextKind.Rest : NextKind → Bool
  | .wait | .warp | .reg | .alloc | .other => true
  | _ => false

/-- The templates of each kind, apart from undefined behaviour. -/
@[expose]
def KindTmpl : NextKind → Tmpl → Prop
  | .exit, m => m = .exit
  | .read, m => ∃ a k, m = .read a k
  | .store, m => ∃ a bs t, m = .write a bs t ∧ a.release = false
  | .quiet, m => (∃ k o t, m = .fenceProxy k o t) ∨ (∃ t, m = .fenceMbarInit t) ∨
    (∃ q r t, m = .clcQuery q r t) ∨ ∃ t, m = .bulkCommit t
  | .init, m => ∃ l c t, m = .mbInit l c t
  | .arrive, m => ∃ l tx t c r s, m = .arrive l tx t c r s
  | .bulkWait, m => ∃ md n t, m = .bulkWait md n t
  | .tensorLoad, m => ∃ a s t, m = .tensorIssue a s t
  | .tensorStore, m => ∃ a s t, m = .tensorStore a s t
  | .commit, m => ∃ s t, m = .tc (.commit s) t
  | .mma, m => ∃ d s acc ms t, m = .tc (.mma d s acc ms) t
  | .tcLoad, m => (∃ a n sh k, m = .tcLd a n sh k) ∨ ∃ t, m = .tc .waitLd t
  | .tmem, m => ∃ grp act t, m = .tc (.resource grp none act) t ∧ ∀ n, act ≠ .alloc n
  | .cluster, m => ∃ op t, m = .cluster op t
  | .bar, m => ∃ id t c md, m = .bar id t c md
  | _, _ => True

/-- **An event of an instruction's class is of its kind.** -/
private theorem opEv_kind {L : Launch} {g : Nat} {op : Op} {m : Tmpl} (h : OpEv L g op m) :
    KindTmpl (opKind op) m := by
  cases op
  case cluster => obtain ⟨t, rfl⟩ := h; exact ⟨_, _, rfl⟩
  case fence f =>
    cases f <;> simp only [OpEv, opKind, KindTmpl] at h ⊢
    obtain ⟨t, rfl⟩ := h; exact .inl ⟨_, _, _, rfl⟩
  case mem a =>
    simp only [OpEv, opKind] at h ⊢
    revert h
    cases a.kind <;> cases a.sem <;> cases a.nc <;> simp [KindTmpl]
    intro x y h _; exact ⟨x, y, h⟩
  all_goals simp only [OpEv, opKind, KindTmpl] at h ⊢
  all_goals first
    | trivial
    | exact .inr h
    | exact .inr (.inr (.inl h))
    | exact .inr (.inr (.inr h))
    | (obtain ⟨t, rfl⟩ := h; simp)
    | (obtain ⟨id, t, c, rfl⟩ := h; exact ⟨_, _, _, _, rfl⟩)

/-- **The template at a concrete state is undefined behaviour or of its instruction's kind.** -/
private theorem tmpl_kind {A : List Assumption} {L : Launch} {g : Nat} {t : TState} (op : Op) :
    (∃ f, eventTmpl A L g t op = .ub f) ∨ KindTmpl (opKind op) (eventTmpl A L g t op) := by
  rcases eventTmpl_opTmpl (A := A) (L := L) (g := g) (t := t) op with h | h
  · exact .inl h
  · exact .inr (opEv_kind h)

/-- **What the steps of a released thread use of a maximal execution**: no undefined behaviour,
assumptions whose constraints survive the extensions without a commit arrive-on and survive a
read with a source, the order of the conflicts at the bytes that are read, synchronization kept
guarded (no releasing write, no thread fence), injective MMA layouts and 4-byte Tensor Memory
words. -/
structure NextEnvQ (L : Launch) (K : Kernel) (A : List Assumption) (mem0 : Mem0)
    (X : Execution) : Prop where
  max : Maximal L K A mem0 X
  noUb : ¬ HasUb X
  wf : Assumption.WfQuiet (fun _ => true) L K mem0 A
  readWf : ∀ g pc a bs r, (∀ e, NewRead L mem0 X g e r a bs) →
    ∀ a' ∈ A, a'.wf L mem0 (X.snoc g ⟨pc, .rd a bs⟩ r)
  reads : ReadsOrdered L X
  guard : SyncGuarded L K X
  no_release : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false
  no_release_rmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false
  no_fence : ∀ e sem s, ¬ X.ThreadFence e sem s
  layout : TcMma.LayoutInjective X
  words : ∀ s cell v, TcMma.Wrote L A X s cell v → v.bytes = 4

variable {ι : Sort _} {Obl : Execution → ι → Prop} {rank : Execution → ι → Nat} {o : ι}

/-- An extension by an event that is neither a read nor an exit keeps the assumptions'
constraints. -/
theorem NextEnvQ.snoc_wf (hc : NextEnvQ L K A mem0 X) {g : Nat} {e : Event}
    {r : Nat → Option AsyncCopy.Ref} (h : e.kind.readsMem = false)
    (hx : e.kind.isExit = false := by exact rfl) :
    ∀ a ∈ A, a.wf L mem0 (X.snoc g e r) :=
  hc.wf.quiet hc.max.1 le_snoc rfl (Execution.quietExt_snoc h hx)

/-- The event of lane 0 of a recorded warp request is made by lane 0 of its warp. -/
private theorem laneOf_event_zero (hX : Consistent L K A mem0 X) {cta : Nat}
    {x : Tmem.Pair.Requests} (hx : x ∈ X.tmemHistory cta) : laneOf L (x.own.event L 0).1 = 0 := by
  obtain ⟨-, hw, -⟩ := ((hX.tmemPair.1 cta).1 x hx).2.2
  simp only [laneOf, Tmem.Pair.WarpRequest.event, Fin.val_zero, Nat.add_zero]
  rw [show x.own.cta * L.block + x.own.warp * 32 = x.own.warp * 32 + L.block * x.own.cta by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show x.own.warp * 32 < L.block by omega),
    Nat.mul_mod_left]

/-- Dispatch a followed site by its instruction class, including fault templates. -/
private theorem next_classUQ (hc : NextEnvQ L K A mem0 X)
    (hC : ∀ g < L.threads, (C g).Sound) {g : Nat}
    (hp : V5.Frame.Pending L X g) {d : (C g).D}
    (hσ : V5.Frame.stateAt C X g (X.tr g).length = some (some d)) (hne : X.tr g ≠ [])
    (hrel : Step.Released L X g) {k : NextKind}
    (hk : ∀ ins, K.code[(C g).pc d]? = some ins → opKind ins.op = k)
    (h : ∀ t t1 m, Run K A L g {} (X.tr g) (some t) →
      Relation.ReflTransGen (Tau K A L g) t t1 → out K A L g t1 = .ev m → KindTmpl k m →
      V5.Descent.Steps L K A mem0 Obl rank X o) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hc.max.1 hc.noUb hp
  rcases V5.Frame.end_at_or_dead hC hp.1 hrun hσ with hsite | ⟨u, f, hl, hout⟩
  case inr => exact V5.Descent.ub_steps_q hc.wf hc.max.1 hp.1 hne hrel hrun hl hout
  obtain ⟨t1, ins, hl, -, -, hins, hout⟩ := hsite
  rcases tmpl_kind (A := A) (L := L) (g := g) (t := t1) ins.op with ⟨f, hf⟩ | hm
  · rw [hf] at hout
    exact V5.Descent.ub_steps_q hc.wf hc.max.1 hp.1 hne hrel hrun hl hout
  · rw [hk ins hins] at hm
    exact h t t1 _ hrun hl hout hm

section
variable (hc : NextEnvQ L K A mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) (hne : X.tr g ≠ [])
  (hrel : Step.Released L X g) {t t1 : TState} (hrun : Run K A L g {} (X.tr g) (some t))
  (hl : Relation.ReflTransGen (Tau K A L g) t t1) {m : Tmpl} (hout : out K A L g t1 = .ev m)

include hc hp hne hrel hrun hl hout

/-- **The exit**, when the assumptions' constraints hold of the execution with the thread's exit
appended. -/
private theorem exit_stepsQ (hexit : ∀ pc r, ∀ a ∈ A, a.wf L mem0 (X.snoc g ⟨pc, .exit⟩ r))
    (hm : KindTmpl .exit m) : V5.Descent.Steps L K A mem0 Obl rank X o := by
  subst hm
  exact .inl (Step.plain_counted_extension hc.max.1 hp.1 (.inl hne) hrel hrun hl (o := none)
    (e := ⟨t1.pc, .exit⟩) ⟨_, hout, rfl, rfl⟩ trivial rfl
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl
    (hc.max.1.tmemPairResult.snoc_not_wr nofun) (hexit _ _))

private theorem quiet_stepsQ (hm : KindTmpl .quiet m) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  have hq := fun {k : Kind} {u : TState} (hf : Fires t1.pc m ⟨t1.pc, k⟩ (some u))
      (hk : (∃ f s, k = .fenceProxy f s) ∨ k = .fenceMbarInit ∨ (∃ q r, k = .clcQuery q r) ∨
        k = .bulkCommit) =>
    V5.Descent.quiet_steps_q (Obl := Obl) (rank := rank) (o := o) hc.wf hc.max.1 hc.reads hc.guard
      hc.no_release hc.no_release_rmw hc.no_fence hp.1 (.inl hne) hrel hrun hl hout hf hk
  rcases hm with ⟨k, o', u, rfl⟩ | ⟨u, rfl⟩ | ⟨q, r, u, rfl⟩ | ⟨u, rfl⟩
  · exact hq ⟨rfl, rfl⟩ (.inl ⟨_, _, rfl⟩)
  · exact hq ⟨rfl, rfl⟩ (.inr (.inl rfl))
  · exact hq ⟨rfl, rfl⟩ (.inr (.inr (.inl ⟨_, _, rfl⟩)))
  · exact hq ⟨rfl, rfl⟩ (.inr (.inr (.inr rfl)))

private theorem arrive_stepsQ (hm : KindTmpl .arrive m) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨l, tx, u, c, rl, sc, rfl⟩ := hm
  refine V5.Descent.object_steps_q hc.wf hc.max.1 hc.reads hc.guard
    hc.no_release hc.no_release_rmw hc.no_fence hp.1 (.inl hne) hrel hrun hl hout ⟨rfl, rfl⟩
    (.inl ⟨l, tx, c, rl, sc, rfl⟩) (mb := l) (act := .arrive c tx) (fun _ _ h => by cases h)
    fun l' => ?_
  by_cases h : l' = l
  · subst h
    simp [objectAction, snoc_get_new]
  · simp [objectAction, snoc_get_new, h, Ne.symm h]

private theorem tensorLoad_stepsQ (hm : KindTmpl .tensorLoad m) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨a, s, u, rfl⟩ := hm
  exact .inl (Step.issue_counted_extension_reads hc.max.1 hc.reads hp.1 hne hrel hrun hl
    (e := ⟨t1.pc, .tensorIssue a s⟩) (o := some u) ⟨_, hout, rfl, rfl⟩ (.inl ⟨a, s, rfl⟩)
    (hc.snoc_wf rfl)
    (hc.guard.snoc hc.no_release hc.no_release_rmw hc.no_fence (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))

private theorem tensorStore_stepsQ (hm : KindTmpl .tensorStore m) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨a, s, u, rfl⟩ := hm
  exact .inl (Step.issue_counted_extension_reads hc.max.1 hc.reads hp.1 hne hrel hrun hl
    (e := ⟨t1.pc, .tensorStore a s⟩) (o := some u) ⟨_, hout, rfl, rfl⟩
    (.inr (.inl ⟨a, s, rfl⟩)) (hc.snoc_wf rfl)
    (hc.guard.snoc hc.no_release hc.no_release_rmw hc.no_fence (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))

private theorem mma_stepsQ (hm : KindTmpl .mma m) : V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨dc, s, acc, ms, u, rfl⟩ := hm
  exact .inl (Step.tc_counted_extension_reads hc.max.1 hc.reads hp.1 hne hrel hrun hl
    (o := some u) ⟨_, hout, rfl, rfl⟩ rfl (hc.snoc_wf rfl)
    (hc.guard.snoc hc.no_release hc.no_release_rmw hc.no_fence (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))

theorem commit_stepsQ (hm : KindTmpl .commit m) : V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨s, u, rfl⟩ := hm
  exact .inl (Step.tc_counted_extension_reads hc.max.1 hc.reads hp.1 hne hrel hrun hl
    (o := some u) ⟨_, hout, rfl, rfl⟩ rfl (hc.snoc_wf rfl)
    (hc.guard.snoc hc.no_release hc.no_release_rmw hc.no_fence (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))

private theorem cluster_stepsQ (hm : KindTmpl .cluster m) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨op, u, rfl⟩ := hm
  exact .inl (Step.cluster_counted_extension hc.max.1 hp.1 hne hrel (hc.snoc_wf rfl) hrun hl
    (o := some u) ⟨_, hout, rfl, rfl⟩)

private theorem bar_stepsQ (hm : KindTmpl .bar m) : V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨id, u, c, md, rfl⟩ := hm
  exact .inl (Step.barArrival_counted_extension hc.max.1 hp.1 (.inl hne) hrel (hc.snoc_wf rfl)
    hrun hl (o := some u) ⟨_, hout, rfl, rfl⟩)

private theorem tmem_stepsQ (hm : KindTmpl .tmem m) : V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨grp, act, u, rfl, -⟩ := hm
  exact .inl (Step.tccoll_counted_extension hc.max.1 hp.1 (.inl hne) hrel hrun hl (o := some u)
    ⟨_, hout, rfl, rfl⟩ rfl (hc.max.1.tmemPairResult.snoc_not_wr nofun)
    (hc.max.1.tcRead_snoc_tc fun _ _ _ h => by cases h) (hc.snoc_wf rfl))

private theorem bulkWait_stepsQ (hm : KindTmpl .bulkWait m) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨mode, n, u, rfl⟩ := hm
  exact .inl (Step.BulkWait.bulk_wait_counted_extension hc.max.1 hp.1 hne hrel (hc.snoc_wf rfl)
    hrun hl (u := u) ⟨_, hout, rfl, rfl⟩)

private theorem tcLoad_stepsQ (hm : KindTmpl .tcLoad m) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  rcases hm with ⟨a, n, sh, k, rfl⟩ | ⟨u, rfl⟩
  · refine .inl (Step.tc_load_counted_extension hc.max.1 hp.1 hne hrel hrun hl
      (o := some (k (Step.loadVals L A X g sh a n)))
      ⟨_, hout, _, Step.loadVals_length, rfl, rfl⟩ ?_ (hc.snoc_wf rfl))
    intro j v hj hv
    rw [Step.loadVals_length] at hj
    refine ⟨Step.loadVals_spec hc.max.1 hc.guard hc.layout hj hv, ?_⟩
    obtain ⟨s, hs, -⟩ := hv
    exact hc.words _ _ _ hs
  · exact .inl (Step.tccoll_counted_extension hc.max.1 hp.1 (.inl hne) hrel hrun hl (o := some u)
      ⟨_, hout, rfl, rfl⟩ rfl (hc.max.1.tmemPairResult.snoc_not_wr nofun)
      (hc.max.1.tcRead_snoc_tc nofun) (hc.snoc_wf rfl))

private theorem read_stepsQ (hm : KindTmpl .read m) : V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨a, k, rfl⟩ := hm
  exact .inl (Step.read_source_counted_extension hc.max.1 hp.1 hne hrel hrun hl hout
    (fun bs r h => hc.readWf g t1.pc a bs r h) hc.guard)

/-- A store, when the thread's last event is no allocation request of lane 0 of its warp. -/
private theorem store_stepsQ (hm : KindTmpl .store m)
    (hlast : ∀ pc grp dst n, X.get (g, (X.tr g).length - 1) =
      some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ → laneOf L g ≠ 0) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨a, bs, u, rfl, hr⟩ := hm
  have hres : Tmem.Pair.ResultOk L (X.snoc g ⟨t1.pc, .wr a bs⟩ (fun _ => none)) :=
    hc.max.1.tmemPairResult.snoc_last fun _ _ _ _ hget cta x hx hwi => by
      have h0 := laneOf_event_zero hc.max.1 hx
      rw [hwi] at h0
      exact hlast _ _ _ _ hget h0
  exact .inl (Step.plain_counted_extension hc.max.1 hp.1 (.inl hne) hrel hrun hl (o := some u)
    (e := ⟨t1.pc, .wr a bs⟩) ⟨_, hout, rfl, rfl⟩ hr (by simp [Kind.isTma, hr])
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl
    hres (hc.snoc_wf rfl))

private theorem init_stepsQ (hm : KindTmpl .init m) : V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨l, c, u, rfl⟩ := hm
  refine V5.Descent.object_steps_q hc.wf hc.max.1 hc.reads hc.guard
    hc.no_release hc.no_release_rmw hc.no_fence hp.1 (.inl hne) hrel hrun hl hout ⟨rfl, rfl⟩
    (.inr ⟨l, c, rfl⟩) (mb := l) (act := .init c) (fun _ _ h => by cases h) fun l' => ?_
  by_cases h : l' = l
  · subst h
    simp [objectAction, snoc_get_new]
  · simp [objectAction, snoc_get_new, h, Ne.symm h]


end

variable (hc : NextEnvQ L K A mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) (hne : X.tr g ≠ [])
    (hrel : Step.Released L X g)

include hc hp hne hrel

theorem released_stepsUQ (hC : ∀ g < L.threads, (C g).Sound) {d : (C g).D}
    (hσ : V5.Frame.stateAt C X g (X.tr g).length = some (some d))
    (hk : ∀ ins, K.code[(C g).pc d]? = some ins → (opKind ins.op).Rest = false)
    (hlast : ∀ ins, K.code[(C g).pc d]? = some ins → opKind ins.op = .store →
      ∀ pc grp dst n, X.get (g, (X.tr g).length - 1) =
        some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ → laneOf L g ≠ 0)
    (hexit : ∀ ins, K.code[(C g).pc d]? = some ins → opKind ins.op = .exit →
      ∀ pc r, ∀ a ∈ A, a.wf L mem0 (X.snoc g ⟨pc, .exit⟩ r)) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hc.max.1 hc.noUb hp
  rcases V5.Frame.end_at_or_dead hC hp.1 hrun hσ with hsite | ⟨u, f, hl, hout⟩
  case inr => exact V5.Descent.ub_steps_q hc.wf hc.max.1 hp.1 hne hrel hrun hl hout
  obtain ⟨t1, ins, -, -, -, hins, -⟩ := hsite
  have hr := hk ins hins
  have hk' : ∀ ins', K.code[(C g).pc d]? = some ins' → opKind ins'.op = opKind ins.op := by
    intro ins' h'
    rw [hins] at h'
    cases h'
    rfl
  generalize hkd : opKind ins.op = k at hr hk'
  refine next_classUQ hc hC hp hσ hne hrel hk' fun t t1 m hrun hl hout hm => ?_
  cases k
  case wait | warp | reg | alloc | other => simp [NextKind.Rest] at hr
  case cluster => exact cluster_stepsQ hc hp hne hrel hrun hl hout hm
  case bar => exact bar_stepsQ hc hp hne hrel hrun hl hout hm
  case tmem => exact tmem_stepsQ hc hp hne hrel hrun hl hout hm
  case init => exact init_stepsQ hc hp hne hrel hrun hl hout hm
  case arrive => exact arrive_stepsQ hc hp hne hrel hrun hl hout hm
  case tensorLoad => exact tensorLoad_stepsQ hc hp hne hrel hrun hl hout hm
  case tensorStore => exact tensorStore_stepsQ hc hp hne hrel hrun hl hout hm
  case mma => exact mma_stepsQ hc hp hne hrel hrun hl hout hm
  case commit => exact commit_stepsQ hc hp hne hrel hrun hl hout hm
  case bulkWait => exact bulkWait_stepsQ hc hp hne hrel hrun hl hout hm
  case tcLoad => exact tcLoad_stepsQ hc hp hne hrel hrun hl hout hm
  case read => exact read_stepsQ hc hp hne hrel hrun hl hout hm
  case quiet => exact quiet_stepsQ hc hp hne hrel hrun hl hout hm
  case store => exact store_stepsQ hc hp hne hrel hrun hl hout hm (hlast ins hins hkd)
  case exit => exact exit_stepsQ hc hp hne hrel hrun hl hout (hexit ins hins hkd) hm

end Released

section Other
variable {ι : Sort _} {Obl : Execution → ι → Prop} {rank : Execution → ι → Nat} {o : ι}

/-- A weak non-coherent load under THREAD-ACCESS. -/
@[expose]
def ncLoadOp : Op → Bool
  | .mem a => a.kind == .load && a.nc && a.sem == .weak && a.rule == some .threadAccess
  | _ => false

/-- A `tcgen05` fence, copy or shift: an issue that is no warp collective. -/
@[expose]
def tcIssueOp : Op → Bool
  | .tcFenceBefore | .tcFenceAfter | .tcCp .. | .tcShift .. => true
  | _ => false

/-- The instructions without a class that `other_next_stepsUQ` performs. -/
@[expose]
def otherOp (op : Op) : Bool := ncLoadOp op || tcIssueOp op

/-- The Tensor Core events of `tcIssueOp`. -/
@[expose]
def TcIssueKind (k : TcKind) : Prop :=
  k = .fenceBefore ∨ k = .fenceAfter ∨ (∃ s, k = .cp s) ∨ ∃ s, k = .shift s

/-- The templates of `otherOp`: undefined behaviour, a non-coherent read or a Tensor Core issue
that is no warp collective. -/
@[expose]
def OtherTmpl (m : Tmpl) : Prop :=
  (∃ f, m = .ub f) ∨ (∃ a k, m = .readNC a k) ∨ ∃ k u, m = .tc k u ∧ TcIssueKind k

theorem TcIssueKind.not_coll {k : TcKind} (h : TcIssueKind k) (pc : Nat) :
    isTcColl ⟨pc, .tc k⟩ = false := by
  rcases h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

variable {g : Nat} {t : TState}

private theorem ofExec_other {r : Exec Tmpl} (h : ∀ m, r = .ok m → OtherTmpl m) :
    OtherTmpl (ofExec r) := by
  cases r with
  | error f => exact .inl ⟨f, rfl⟩
  | ok m => exact h m rfl

private theorem loadTmpl_nc {sp : Space} {w : Nat} {ds : List Nat} {base : Nat} {off : Int} :
    OtherTmpl (loadTmpl A L g t sp true w ds base off) := by
  unfold loadTmpl
  split
  · exact .inl ⟨_, rfl⟩
  · simp only [↓reduceIte]
    split_ifs
    · exact .inr (.inl ⟨_, _, rfl⟩)
    · exact .inl ⟨_, rfl⟩

private theorem accessTmpl_nc {a : MemAccess} (hk : a.kind = .load) (hnc : a.nc = true) :
    OtherTmpl (accessTmpl A L g t a) := by
  unfold accessTmpl
  simp only [hk, hnc, ↓reduceIte]
  split
  · exact .inl ⟨_, rfl⟩
  · split_ifs
    · exact .inr (.inl ⟨_, _, rfl⟩)
    · exact .inl ⟨_, rfl⟩

/-- **The template of an instruction of `otherOp`.** -/
private theorem other_tmpl {op : Op} (h : otherOp op = true) :
    OtherTmpl (eventTmpl A L g t op) := by
  cases op <;> simp only [otherOp, ncLoadOp, tcIssueOp, Bool.or_false, Bool.false_or,
    Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  case mem a =>
    obtain ⟨⟨⟨hk, hnc⟩, hs⟩, hr⟩ := h
    simp only [eventTmpl, memTmpl, hr]
    split
    · simp only [hk, hs]
      rw [hnc]
      exact loadTmpl_nc
    · rename_i h
      cases h
    · rw [ite_eq_left (rfl : some RuleId.threadAccess = _)]
      exact accessTmpl_nc hk hnc
  all_goals simp only [eventTmpl, tcTmpl]
  · exact .inr (.inr ⟨_, _, rfl, .inl rfl⟩)
  · exact .inr (.inr ⟨_, _, rfl, .inr (.inl rfl)⟩)
  all_goals refine ofExec_other fun m hm => ?_
  all_goals
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hm
    repeat' split at hm
    all_goals first
      | (cases hm; done)
      | (cases hm; exact .inr (.inr ⟨_, _, rfl, .inr (.inr (.inl ⟨_, rfl⟩))⟩))
      | (cases hm; exact .inr (.inr ⟨_, _, rfl, .inr (.inr (.inr ⟨_, rfl⟩))⟩))


/-- **A released pending thread at an instruction of `otherOp` steps**, when the assumptions'
constraints hold of the execution with a non-coherent read of the launch content appended. -/
theorem other_next_stepsUQ (hc : NextEnvQ L K A mem0 X) (hC : ∀ g < L.threads, (C g).Sound)
    (hp : V5.Frame.Pending L X g) {d : (C g).D}
    (hσ : V5.Frame.stateAt C X g (X.tr g).length = some (some d)) (hne : X.tr g ≠ [])
    (hrel : Step.Released L X g)
    (hk : ∀ ins, K.code[(C g).pc d]? = some ins → otherOp ins.op = true)
    (hnc : ∀ pc a, ∀ a' ∈ A,
      a'.wf L mem0 (X.snoc g ⟨pc, .nc a (X.launchBytes mem0 a)⟩ (fun _ => none))) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  have hX := hc.max.1
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX hc.noUb hp
  rcases V5.Frame.end_at_or_dead hC hp.1 hrun hσ with hsite | ⟨u, f, hl, hout⟩
  case inr => exact V5.Descent.ub_steps_q hc.wf hX hp.1 hne hrel hrun hl hout
  obtain ⟨t1, ins, hl, -, -, hins, hout⟩ := hsite
  rcases other_tmpl (A := A) (L := L) (g := g) (t := t1) (hk ins hins) with
    ⟨f, hf⟩ | ⟨a, k, hf⟩ | ⟨k, u, hf, hkk⟩ <;> rw [hf] at hout
  · exact V5.Descent.ub_steps_q hc.wf hX hp.1 hne hrel hrun hl hout
  · exact .inl (Step.plain_counted_extension hX hp.1 (.inl hne) hrel hrun hl
      (e := ⟨t1.pc, .nc a (X.launchBytes mem0 a)⟩) (o := some (k (X.launchBytes mem0 a)))
      ⟨_, hout, _, by simp [Execution.launchBytes], rfl, rfl⟩ trivial rfl nofun nofun nofun rfl
      (hX.tmemPairResult.snoc_not_wr nofun) (hnc _ _))
  · exact .inl (Step.tc_counted_extension_reads hX hc.reads hp.1 hne hrel hrun hl
      (o := some u) ⟨_, hout, rfl, rfl⟩ (hkk.not_coll _) (hc.snoc_wf rfl)
      (hc.guard.snoc hc.no_release hc.no_release_rmw hc.no_fence (fun _ _ h => by cases h)
          (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))
/-- **A released lane whose run reaches undefined behaviour steps.** -/
theorem fault_extension (hX : Consistent L K A mem0 X) (hlaunch : ∀ h, Step.Launched L X h)
    (hc : NextEnvQ L K A mem0 X) :
    ∀ {h : Nat} {t t1 : TState} {f : Fault}, h < L.threads → Step.Released L X h →
      Run K A L h {} (X.tr h) (some t) → Relation.ReflTransGen (Tau K A L h) t t1 →
      out K A L h t1 = .ev (.ub f) → ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L :=
  fun hh hrl hrun hl hout => Step.plain_counted_extension hX hh (.inr (hlaunch _)) hrl hrun hl
    (o := none) ⟨_, hout, rfl, rfl⟩ trivial rfl nofun nofun nofun rfl
    (hX.tmemPairResult.snoc_not_wr nofun)
    (hc.wf.quiet hX le_snoc rfl (Execution.quietExt_snoc rfl))

end Other

section Issue
/-- A register allocation request. -/
@[expose]
def regOp : Op → Bool
  | .setMaxReg .. => true
  | _ => false

/-- A Tensor Memory allocation. -/
@[expose]
def allocOp : Op → Bool
  | .tcAlloc .. => true
  | _ => false

/-- A property true of both the implicit wait and ordinary stores is true of the store template. -/
private theorem tcStTmpl_pres {P : Tmpl → Prop} (hwait : ∀ t, P (.tc .waitLd t))
    (hub : P (.ub .noRule)) {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {ta : Nat} {ss : List Opnd} {sh : TcShape}
    (h : ∀ u, P (tcTmpl L g u (.tcSt ta ss sh))) : P (tcStTmpl A L g t ta ss sh) := by
  unfold tcStTmpl
  split
  · split
    · split
      · exact hwait _
      · exact hub
    · exact h _
  · exact h _

/-- A Tensor Memory store or a store wait. -/
@[expose]
def tcStoreOp : Op → Bool
  | .tcSt .. | .tcWaitSt => true
  | _ => false

/-- The template of such an operation: undefined behaviour, or a warp-collective event that is
neither a load nor an MMA. -/
@[expose]
def TcStTmpl (m : Tmpl) : Prop :=
  (∃ f, m = .ub f) ∨ ∃ k u, m = .tc k u ∧ (k = .waitLd ∨ k = .waitSt ∨ ∃ a v s, k = .st a v s)

private theorem ofExec_tcSt {r : Exec Tmpl} (h : ∀ m, r = .ok m → TcStTmpl m) :
    TcStTmpl (ofExec r) := by
  cases r with
  | error f => exact .inl ⟨f, rfl⟩
  | ok m => exact h m rfl

private theorem tcSt_core {g : Nat} {t : TState} {ta : Nat} {ss : List Opnd} {sh : TcShape} :
    TcStTmpl (tcTmpl L g t (.tcSt ta ss sh)) := by
  cases sh <;> simp only [tcTmpl] <;> refine ofExec_tcSt fun m hm => ?_
  all_goals
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hm
    repeat' split at hm
    all_goals first
      | (cases hm; done)
      | (cases hm; exact .inr ⟨_, _, rfl, .inr (.inr ⟨_, _, _, rfl⟩)⟩)

private theorem tcStore_tmpl {g : Nat} {t : TState} {op : Op} (h : tcStoreOp op = true) :
    TcStTmpl (eventTmpl A L g t op) := by
  cases op <;> simp only [tcStoreOp, Bool.false_eq_true] at h
  case tcSt ta ss sh =>
    exact tcStTmpl_pres (P := TcStTmpl) (fun t => .inr ⟨_, t, rfl, .inl rfl⟩) (.inl ⟨_, rfl⟩)
      fun u => tcSt_core
  case tcWaitSt =>
    simp only [eventTmpl, tcTmpl]
    refine ofExec_tcSt fun m hm => ?_
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hm
    repeat' split at hm
    all_goals first
      | (cases hm; done)
      | (cases hm; exact .inr ⟨_, _, rfl, .inr (.inl rfl)⟩)

/-- **A released pending thread at its first register request steps.** -/
theorem reg_next_stepsUQ (hA : Assumption.WfQuiet (fun _ => true) L K mem0 A)
    (hmax : Maximal L K A mem0 X) (hub : ¬ HasUb X) (hC : ∀ g < L.threads, (M.code g).Sound)
    {g : Nat} (hp : V5.Frame.Pending L X g) {d : (M.code g).D}
    (hσ : V5.Frame.stateAt M.code X g (X.tr g).length = some (some d)) (hne : X.tr g ≠ [])
    (hrel : Step.Released L X g)
    (hk : ∀ ins, K.code[(M.code g).pc d]? = some ins → regOp ins.op = true)
    (hno : ∀ j pc inc n inst, X.get (g, j) ≠ some ⟨pc, .setMaxReg inc n inst⟩) :
    Steps M mem0 X (.thread g) := by
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hmax.1 hub hp
  rcases V5.Frame.end_at_or_dead hC hp.1 hrun hσ with hs | ⟨u, f, hl, hout⟩
  case inr => exact V5.Descent.ub_steps_q hA hmax.1 hp.1 hne hrel hrun hl hout
  obtain ⟨t1, ins, hl, -, -, hins, hout⟩ := hs
  have hop := hk ins hins
  rcases eventTmpl_opTmpl (A := A) (L := L) (g := g) (t := t1) ins.op with ⟨f, hf⟩ | hm
  · rw [hf] at hout
    exact V5.Descent.ub_steps_q hA hmax.1 hp.1 hne hrel hrun hl hout
  · generalize ins.op = op at hop hm hout
    cases op <;> simp [regOp] at hop
    obtain ⟨inc, n, u, hm⟩ := hm
    rw [hm] at hout
    exact .inl (Step.reg_issue_counted_extension_of_started (inst := 0) hmax.1 hp.1 hne hrel.ready
      (fun j pc' inc' n' inst' => hno j pc' inc' n' inst') hrun hl (o := some u)
      ⟨_, hout, 0, rfl, rfl⟩
      (hA.quiet hmax.1 le_snoc rfl (Execution.quietExt_snoc rfl)))

/-- **A released pending thread at a Tensor Memory allocation steps**: it makes the request, or
lane 0 stores the allocation's column, when every recorded allocation is at column 0. -/
theorem alloc_next_stepsUQ (hA : Assumption.WfQuiet (fun _ => true) L K mem0 A)
    (hmax : Maximal L K A mem0 X) (hub : ¬ HasUb X) (hC : ∀ g < L.threads, (M.code g).Sound)
    {g : Nat} (hp : V5.Frame.Pending L X g) {d : (M.code g).D}
    (hσ : V5.Frame.stateAt M.code X g (X.tr g).length = some (some d)) (hne : X.tr g ≠ [])
    (hrel : Step.Released L X g)
    (hk : ∀ ins, K.code[(M.code g).pc d]? = some ins → allocOp ins.op = true)
    (hzero : ∀ {cta : Nat} {r : Tmem.Pair.Requests}, r ∈ X.tmemHistory cta →
      ∀ n col, r.action = .alloc n col → col = 0) :
    Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX hub hp
  rcases V5.Frame.end_at_or_dead hC hp.1 hrun hσ with hs | ⟨u, f, hl, hout⟩
  case inr => exact V5.Descent.ub_steps_q hA hmax.1 hp.1 hne hrel hrun hl hout
  obtain ⟨t1, ins, hl, -, -, hins, hout⟩ := hs
  have hop := hk ins hins
  rcases eventTmpl_opTmpl (A := A) (L := L) (g := g) (t := t1) ins.op with ⟨f, hf⟩ | hm
  · rw [hf] at hout
    exact V5.Descent.ub_steps_q hA hX hp.1 hne hrel hrun hl hout
  · generalize ins.op = op at hop hm hout
    cases op <;> simp [allocOp] at hop
    rcases hm with ⟨grp, dst, n, u, hm⟩ | ⟨dst, u, hm⟩
    · rw [hm] at hout
      exact .inl (Step.tccoll_counted_extension hX hp.1 (.inl hne) hrel hrun hl (o := some u)
        ⟨_, hout, rfl, rfl⟩ rfl (hX.tmemPairResult.snoc_not_wr nofun)
        (hX.tcRead_snoc_tc fun _ _ _ h => by cases h)
        (hA.quiet hX le_snoc rfl (Execution.quietExt_snoc rfl)))
    · rw [hm] at hout
      let e : Event := ⟨t1.pc, .wr { loc := dst, size := 4 }
        (Value.bits 32 (BitVec.ofNat 64 0)).toBytes⟩
      have hres : Tmem.Pair.ResultOk L (X.snoc g e (fun _ => none)) := by
        apply hX.tmemPairResult.snoc
        intro pc a bs he _ pc' grp dst' n hget key x base hx hwi hwa
        simp only [e, Event.mk.injEq, Kind.wr.injEq] at he
        obtain ⟨-, -, rfl⟩ := he
        rw [hzero hx n base hwa]
      exact .inl (Step.plain_counted_extension hX hp.1 (.inl hne) hrel hrun hl (o := some u)
        (e := e) ⟨_, hout, 0, by decide, rfl, rfl⟩ rfl (by simp [e, Kind.isTma])
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
        rfl hres (hA.quiet hX le_snoc rfl (Execution.quietExt_snoc rfl)))

/-- **A released pending thread at a Tensor Memory store or a store wait steps.** -/
theorem tcStore_next_stepsUQ (hA : Assumption.WfQuiet (fun _ => true) L K mem0 A)
    (hmax : Maximal L K A mem0 X) (hub : ¬ HasUb X) (hC : ∀ g < L.threads, (M.code g).Sound)
    {g : Nat} (hp : V5.Frame.Pending L X g) {d : (M.code g).D}
    (hσ : V5.Frame.stateAt M.code X g (X.tr g).length = some (some d)) (hne : X.tr g ≠ [])
    (hrel : Step.Released L X g)
    (hk : ∀ ins, K.code[(M.code g).pc d]? = some ins → tcStoreOp ins.op = true) :
    Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX hub hp
  rcases V5.Frame.end_at_or_dead hC hp.1 hrun hσ with hs | ⟨u, f, hl, hout⟩
  case inr => exact V5.Descent.ub_steps_q hA hmax.1 hp.1 hne hrel hrun hl hout
  obtain ⟨t1, ins, hl, -, -, hins, hout⟩ := hs
  rcases tcStore_tmpl (A := A) (L := L) (g := g) (t := t1) (hk ins hins) with
    ⟨f, hf⟩ | ⟨k, u, hf, hkk⟩
  · rw [hf] at hout
    exact V5.Descent.ub_steps_q hA hX hp.1 hne hrel hrun hl hout
  · rw [hf] at hout
    have hcoll : isTcColl ⟨t1.pc, .tc k⟩ = true := by
      rcases hkk with rfl | rfl | ⟨_, _, _, rfl⟩ <;> rfl
    refine .inl (Step.tccoll_counted_extension hX hp.1 (.inl hne) hrel hrun hl (o := some u)
      ⟨_, hout, rfl, rfl⟩ hcoll (hX.tmemPairResult.snoc_not_wr ?_) (hX.tcRead_snoc_tc ?_)
      (hA.quiet hX le_snoc rfl (Execution.quietExt_snoc rfl)))
    · rcases hkk with rfl | rfl | ⟨_, _, _, rfl⟩ <;> nofun
    · rcases hkk with rfl | rfl | ⟨_, _, _, rfl⟩ <;> nofun

end Issue

section Collective
variable {sel : Nat → Bool} {w : Nat}

/-- **Progress at a `bar.sync` whose generation is not done**, given the barrier's group and
the lag of a participant that has not made its arrival of the thread's ordinal. -/
private theorem bar_sync_stepsQ (hwf : Assumption.WfQuiet (fun _ => true) L K mem0 A)
    (hfault : ∀ Y, Consistent L K A mem0 Y → ¬ CtaBarFault L Y) (hmax : Maximal L K A mem0 X)
    {g : Nat} (hp : V5.Frame.Pending L X g) (hnr : ¬ Step.Released L X g) {id pc : Nat}
    {cnt : Option Nat} (hlen : 0 < (X.tr g).length)
    (hlast : X.IsBarrier (g, (X.tr g).length - 1) id cnt pc)
    {p : Finset Nat} (hG : NamedBar.Shape L cnt p id) (hS : NamedBar.Sources L X cnt p id)
    (hlag : ∀ y, y < L.block → y / 32 ∈ p →
      (X.tr (g / L.block * L.block + y)).countP (Execution.isBarId id) ≤
        ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) →
      (∀ k pc, X.get (g / L.block * L.block + y, k) ≠ some ⟨pc, .exit⟩) ∧
        threadTime M X (g / L.block * L.block + y) < threadTime M X g) :
    Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos hlen
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  have hc := NamedBar.cta_lt hg
  by_cases hA : ∃ y, y < L.block ∧ y / 32 ∈ p ∧
      (X.tr (g / L.block * L.block + y)).countP (Execution.isBarId id) ≤
        ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id)
  · obtain ⟨y, hy, hyp, hle⟩ := hA
    have hyt := NamedBar.cta_thread_lt hc hy
    have hdiv := (NamedBar.lane_cta (c := g / L.block) hb hy).1
    obtain ⟨hnx, hlt⟩ := hlag y hy hyp hle
    exact earlier_steps hmax hnr (pending_of_noExit hX hg hne hyt (by rw [hdiv]) hnx) hlt
  · push Not at hA
    obtain ⟨Y, hY, htr, hrel⟩ := NamedBar.sync_releaseQ hmax hwf hfault hG hS hg hlast
      (fun y hy hyp => by
        obtain ⟨j, ev, hj, hq, hjo⟩ :=
          NamedBar.exists_ordinal (Execution.isBarId id) _ (hA y hy hyp)
        obtain ⟨pcj, cntj, mj, rfl⟩ := NamedBar.isBarId_form hq
        have hget : X.get (g / L.block * L.block + y, j) = some ⟨pcj, .bar id cntj mj⟩ := hj
        have hcj := (hS (_, j) pcj cntj ⟨mj, hget⟩ (NamedBar.cta_thread_lt hc hy)).2
        subst hcj
        exact ⟨j, pcj, mj, hget, hjo⟩)
    exact same_trace_steps hp hne hnr hY htr hrel

/-- A blocked named-barrier lane steps, given the times of its participant group. -/
theorem barGroup_sync_stepsUQ (hwf : Assumption.WfQuiet (fun _ => true) L K mem0 A)
    (hC : ∀ g < L.threads, (M.code g).Sound) (hs : SafeGoal K A L mem0)
    {G : Nat → Nat → Prop}
    (hgroup : ∀ {g i pc id : Nat} {cnt : Option Nat} {m : BarMode}, g < L.threads →
      X.get (g, i) = some ⟨pc, .bar id cnt m⟩ →
      ∃ p : Finset Nat, NamedBar.Shape L cnt p id ∧ NamedBar.Sources L X cnt p id ∧
        ∀ w ∈ p, G id w)
    (hafter : ∀ {g j pc id : Nat} {cnt : Option Nat} {m : BarMode} {d : (M.code g).D},
      g < L.threads → X.get (g, j) = some ⟨pc, .bar id cnt m⟩ →
      V5.Frame.stateAt M.code X g j = some (some d) →
      (∃ d', V5.Frame.stateAt M.code X g (j + 1) = some (some d') ∧ M.time g d < M.time g d') ∨
        V5.Frame.stateAt M.code X g (j + 1) = none)
    (hlag_sync : ∀ {g y j pc id : Nat} {cnt : Option Nat} {d : (M.code g).D},
      g < L.threads → y < L.threads → y / L.block = g / L.block → G id (y % L.block / 32) →
      X.get (g, j) = some ⟨pc, .bar id cnt .sync⟩ → V5.Frame.stateAt M.code X g j = some (some d) →
      (X.tr y).countP (Execution.isBarId id) ≤ ((X.tr g).take j).countP (Execution.isBarId id) →
        (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧ threadTime M X y ≤ M.time g d)
    (htr : V5.Frame.Tracked M.code X) (hmax : Maximal L K A mem0 X) {g : Nat}
    (hp : V5.Frame.Pending L X g) (hnr : ¬ Step.Released L X g) (hw : BarWait L X g) :
    Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  obtain ⟨id, cnt, pc, hlen, hlast, -⟩ := hw
  have hg := hp.1
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  obtain ⟨p, hG, hS, hpg⟩ := hgroup hg hlast
  obtain ⟨db, hdb⟩ := V5.Frame.state_of_noUb hC hX htr (safe_noUb (hs.2 X hX)) hlast
  have hgt : M.time g db < threadTime M X g :=
    threadTime_after hlen hdb (hafter hg hlast hdb)
  refine bar_sync_stepsQ hwf (fun Y hY hf => hs.2 Y hY (by simp [Unsafe, hf]))
    hmax hp hnr hlen hlast hG hS fun y hy hyp hle => ?_
  obtain ⟨hdiv, hmod⟩ := NamedBar.lane_cta (c := g / L.block) hb hy
  obtain ⟨hnx, hlt⟩ := hlag_sync hg (NamedBar.cta_thread_lt (NamedBar.cta_lt hg) hy) hdiv
    (by rw [hmod]; exact hpg _ hyp) hlast hdb hle
  exact ⟨hnx, by omega⟩

/-- A thread that has made more than `k` warp-collective `tcgen05` events has a `k`-th. -/
private theorem tcK_of_lt {h k : Nat} (hk : k < (X.tr h).countP isTcColl) :
    ∃ j, X.TcK (h, j) k := by
  obtain ⟨j, e, hj, he, hjk⟩ := NamedBar.exists_ordinal isTcColl (X.tr h) hk
  exact ⟨j, ⟨e, hj, he⟩, hjk⟩

/-- **An open Tensor Memory obligation steps**, for a `cta_group::1` kernel. -/
theorem tmem_one_stepsQ (hA : Assumption.WfQuiet sel L K mem0 A) (hmax : Maximal L K A mem0 X)
    (hto : Tmem.One.Tmem1Ops L X w) (hcg : L.clusterGridValid) (htc : ¬ AlignedMismatch L K X)
    (ho : PTX.Descent.Obl L X .tmem) : Steps M mem0 X .tmem := by
  have hX := hmax.1
  simp only [PTX.Descent.Obl, Tmem.Pair.Drained, not_forall] at ho
  obtain ⟨⟨g, k⟩, pc, grp, dst, act, he, hnc⟩ := ho
  have hg := V5.Frame.lt_of_get hX he
  have hperf : ¬ Tmem.Pair.Performed L X (g, k) := fun h =>
    hnc (Tmem.One.covered_of_performed hX hto h)
  have hlast : k = (X.tr g).length - 1 := by
    have h1 := len_of_get he
    simp only at h1
    by_contra hne
    exact hperf (hX.tmemPairBlocking.performed he (by simp only; omega))
  have hlt0 : 0 < (X.tr g).length := by
    have h1 := len_of_get he
    simp only at h1
    omega
  rw [hlast] at he hperf
  clear hlast hnc
  generalize hK : (X.tr g).length - 1 = k' at he hperf
  have hk : X.TcK (g, k') (((X.tr g).take k').countP isTcColl) := ⟨⟨_, he, rfl⟩, rfl⟩
  by_cases hall : ∀ h, h < L.threads → SameWarp L g h →
      ∃ j, X.TcK (h, j) (((X.tr g).take k').countP isTcColl)
  · rw [← hK] at he hperf hk hall
    obtain ⟨c, r, hR⟩ := Tmem.One.entry_readyG hX hto hcg htc hg he hperf hk hall
    obtain ⟨Y, hY, hle, hsize, -⟩ := Step.entry_counted hX hR
      (hA.quiet hX Tmem.Pair.le_recordEntry rfl (Execution.quietExt_of_tr rfl))
    exact .inl ⟨Y, hY, hle, hsize⟩
  · obtain ⟨h, hh, hsw, hnh⟩ : ∃ h, h < L.threads ∧ SameWarp L g h ∧
        ∀ j, ¬ X.TcK (h, j) (((X.tr g).take k').countP isTcColl) := by
      by_contra hcon
      push Not at hcon
      exact hall fun h hh hw => hcon h hh hw
    have hle : (X.tr h).countP isTcColl ≤ ((X.tr g).take k').countP isTcColl := by
      by_contra hlt
      obtain ⟨j, hj⟩ := tcK_of_lt (Nat.lt_of_not_le hlt)
      exact hnh j hj
    have hnx : ∀ j pc, X.get (h, j) ≠ some ⟨pc, .exit⟩ := fun j pc hj =>
      htc ⟨.tc, .inr ⟨(g, k'), (h, j), _, hsw, he, rfl, rfl, ⟨pc, hj⟩, hle⟩⟩
    have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos hlt0
    have hph := pending_of_noExit hX hg hne hh (cluster_of_sameWarp hsw) hnx
    exact .inr ⟨X, .thread h, hmax, hph, rank_thread_lt_tmem hph.1⟩

/-- Two register requests of lanes of one warp match. -/
@[expose]
def RegMatch (L : Launch) (X : Execution) : Prop :=
  ∀ {e f : EvId} {pc pc' n n' inst inst' : Nat} {inc inc' : Bool}, e.1 < L.threads →
    f.1 < L.threads → SameWarp L e.1 f.1 → SetMaxNReg.Request X e pc inc n inst →
    SetMaxNReg.Request X f pc' inc' n' inst' → SetMaxNReg.SameRequest L X e f

/-- A thread exits after its register request. -/
@[expose]
def RegExit (L : Launch) (X : Execution) : Prop :=
  ∀ {h k pc : Nat}, h < L.threads → X.get (h, k) = some ⟨pc, .exit⟩ →
    1 ≤ SetMaxNReg.ordinal X (h, k)

/-- **A thread of the warp of `g` in a given lane**, when the block is a whole number of warps. -/
private theorem warp_mate (hb : L.block % 32 = 0) {g : Nat} (hg : g < L.threads) {lane : Nat}
    (hl : lane < 32) : ∃ h, h < L.threads ∧ SameWarp L g h ∧ laneOf L h = lane := by
  have hB : 0 < L.block := by
    rcases Nat.eq_zero_or_pos L.block with h0 | h0
    · simp only [Launch.threads, h0, Nat.mul_zero] at hg; omega
    · exact h0
  have hgr := Nat.div_add_mod' g L.block
  have hr := Nat.mod_lt g hB
  have hq : g / L.block < L.grid := (Nat.div_lt_iff_lt_mul hB).mpr hg
  set q := g / L.block
  set r := g % L.block
  have hs : r / 32 * 32 + lane < L.block := by omega
  have hd : (r / 32 * 32 + lane + q * L.block) / L.block = q := by
    rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hs, Nat.zero_add]
  have hm : (r / 32 * 32 + lane + q * L.block) % L.block = r / 32 * 32 + lane := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have hlt : r / 32 * 32 + lane + q * L.block < L.threads := by
    have := Nat.mul_le_mul_right L.block (show q + 1 ≤ L.grid by omega)
    rw [Nat.succ_mul] at this
    simp only [Launch.threads]
    omega
  refine ⟨r / 32 * 32 + lane + q * L.block, hlt, ⟨⟨hg, hlt, hd.symm⟩, ?_⟩, ?_⟩
  · rw [hm]; omega
  · simp only [laneOf, hm]; omega

/-- A thread whose events before `k` count a register request has a request event. -/
private theorem request_of_ordinal {h k : Nat} (hk : 1 ≤ SetMaxNReg.ordinal X (h, k)) :
    ∃ j pc inc n inst, X.get (h, j) = some ⟨pc, .setMaxReg inc n inst⟩ := by
  unfold SetMaxNReg.ordinal at hk
  obtain ⟨e, he, hp⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take he)
  obtain ⟨pc, kind⟩ := e
  cases kind with
  | setMaxReg inc n inst => exact ⟨j, pc, inc, n, inst, hj⟩
  | _ => simp [SetMaxNReg.isRequest] at hp

/-- **Progress at a register request, with a time per warp.** A pending thread whose last event
is a register request that not every lane of its warp has matched steps. -/
theorem reg_stepsW (hs : SafeGoal K A L mem0) (hmatch : RegMatch L X) (hexit : RegExit L X)
    (hb : L.block % 32 = 0) (T : Nat → Nat) (hT : ∀ {g h : Nat}, SameWarp L g h → T g = T h)
    (hbefore : ∀ {h : Nat}, h < L.threads →
      (∀ j pc inc n inst, X.get (h, j) ≠ some ⟨pc, .setMaxReg inc n inst⟩) →
      threadTime M X h ≤ T h)
    (hafter : ∀ {g k pc n inst : Nat} {inc : Bool}, g < L.threads →
      X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩ →
      ∃ d, V5.Frame.stateAt M.code X g (k + 1) = some (some d) ∧ T g < M.time g d)
    (hmax : Maximal L K A mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g)
    (hrel : ¬ Step.Released L X g) (hrw : RegWait L X g) : Steps M mem0 X (.thread g) := by
  obtain ⟨pc, inc, n, inst, hreq, hm⟩ := hrw
  have hX := hmax.1
  have hg := hp.1
  have hlast : X.get (g, (X.tr g).length - 1) = some ⟨pc, .setMaxReg inc n inst⟩ := hreq
  have hlen : 0 < (X.tr g).length := by
    have : (X.tr g).length - 1 < (X.tr g).length := len_of_get hlast
    omega
  have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos hlen
  obtain ⟨dg, hσg, hgt⟩ := hafter hg hlast
  rw [Nat.sub_add_cancel hlen] at hσg
  obtain ⟨lane, hl, hmiss⟩ := Step.missing_member_lane (hs.2 X hX) hreq hm
  obtain ⟨h, hh, hwh, hlane⟩ := warp_mate hb hg hl
  obtain ⟨hno, -⟩ := hmiss h hh hwh hlane
  have hnoreq : ∀ j pc' inc' n' inst', X.get (h, j) ≠ some ⟨pc', .setMaxReg inc' n' inst'⟩ := by
    intro j pc' inc' n' inst' hj
    exact hno j (hmatch (e := (g, _)) (f := (h, j)) hg hh hwh hreq hj)
  have hnx : ∀ j pc', X.get (h, j) ≠ some ⟨pc', .exit⟩ := by
    intro j pc' hj
    obtain ⟨j', pc'', inc', n', inst', hj'⟩ := request_of_ordinal (hexit hh hj)
    exact hnoreq j' pc'' inc' n' inst' hj'
  have hph := pending_of_noExit hX hg hne hh (cluster_of_sameWarp hwh) hnx
  refine earlier_steps hmax hrel hph ?_
  have h1 := hbefore hh hnoreq
  rw [threadTime_of hσg, ← hT hwh] at *
  omega

/-- A lane blocked on a warp-collective Tensor Core event steps. -/
theorem tc_stepsU (hC : ∀ g < L.threads, (M.code g).Sound) (hs : SafeGoal K A L mem0)
    (htr : V5.Frame.Tracked M.code X)
    (hlag : ∀ {g h j k : Nat} {d : (M.code g).D}, g < L.threads → h < L.threads →
      SameWarp L g h → X.TcK (g, j) k → V5.Frame.stateAt M.code X g j = some (some d) →
      (X.tr h).countP isTcColl ≤ k → threadTime M X h ≤ M.time g d)
    (hafter : ∀ {g j k : Nat} {d : (M.code g).D}, g < L.threads → X.TcK (g, j) k →
      V5.Frame.stateAt M.code X g j = some (some d) →
      (∃ d', V5.Frame.stateAt M.code X g (j + 1) = some (some d') ∧ M.time g d < M.time g d') ∨
        V5.Frame.stateAt M.code X g (j + 1) = none)
    (hmax : Maximal L K A mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g)
    (hrel : ¬ Step.Released L X g) (htw : TcWait L X g) : Steps M mem0 X (.thread g) := by
  obtain ⟨k, hlen, hk, hnd⟩ := htw
  have hX := hmax.1
  have hg := hp.1
  have hsafe := hs.2 X hX
  have hub := safe_noUb hsafe
  have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos hlen
  obtain ⟨h, hh, hsw, hnh⟩ : ∃ h, h < L.threads ∧ SameWarp L g h ∧ ∀ j, ¬ X.TcK (h, j) k := by
    by_contra hcon
    push Not at hcon
    exact hnd fun h hh hw => hcon h hh hw
  have hle : (X.tr h).countP isTcColl ≤ k := by
    by_contra hlt
    obtain ⟨j, hj⟩ := tcK_of_lt (Nat.lt_of_not_le hlt)
    exact hnh j hj
  have hnx : ∀ j pc, X.get (h, j) ≠ some ⟨pc, .exit⟩ := by
    intro j pc hj
    have htc : ¬ AlignedMismatch L K X := fun h => hsafe (by simp [Unsafe, h])
    obtain ⟨ev, hev, hcoll⟩ := hk.1
    refine htc ⟨.tc, .inr ⟨(g, (X.tr g).length - 1), (h, j), ev, hsw, hev, hcoll, rfl,
      ⟨pc, hj⟩, ?_⟩⟩
    show (X.tr h).countP isTcColl ≤ ((X.tr g).take ((X.tr g).length - 1)).countP isTcColl
    rw [hk.2]
    exact hle
  have hph := pending_of_noExit hX hg hne hh (cluster_of_sameWarp hsw) hnx
  obtain ⟨ev, hev, -⟩ := hk.1
  obtain ⟨d, hd⟩ := V5.Frame.state_of_noUb hC hX htr hub hev
  have h1 : threadTime M X h ≤ M.time g d := hlag hg hh hsw hk hd hle
  have h2 : M.time g d < threadTime M X g := threadTime_after hlen hd (hafter hg hk hd)
  exact earlier_steps hmax hrel hph (by omega)

end Collective

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.VProgress

public section

/-! ## Scheduling warp collectives by their shared ordinal -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.VProgress
open PTX PTX.V5 PTX.V5.Progress PTX.V5.Domain Classical

noncomputable section

variable {safetyMode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
  {M : Timed safetyMode K A L} {X : Execution} {κ : Type} {key : Nat → κ}
  {C : (g : Nat) → SiteMachine safetyMode K A L g}

section Warp

-- An immediate operand decoded as a 32-bit word.
@[expose]
def immNat : Opnd → Option Nat
  | .imm v => some (truncBits 32 (BitVec.ofInt 64 v)).toNat
  | _ => none

/-- The static part of a warp instruction with immediate operands. -/
@[expose]
def opShape : Op → Option CollShape
  | .warp w => match w.kind, w.srcs, w.mask with
    | .shfl m, [_, b, c], _ => match immNat b, immNat c with
      | some b', some c' => some (.shfl m b' c')
      | _, _ => none
    | .elect, _, some mask => (immNat mask).map .elect
    | .barWarp, _, some mask => (immNat mask).map .warpBar
    | .vote .ballot _, _, some mask => (immNat mask).map .vote
    | _, _, _ => none
  | _ => none

theorem readBits_imm {L : Launch} {g : Nat} {t : TState} {o : Opnd} {x : BitVec 64} {n : Nat}
    (h : readBits L g t 32 o = .ok x) (hi : immNat o = some n) : x.toNat = n := by
  cases o <;> simp [immNat] at hi
  simp only [readBits, pure, Except.pure, Except.ok.injEq] at h
  rw [← hi, ← h]


/-- **The static part of a warp instruction's template** is the instruction's. -/
theorem warpTmpl_shape {L : Launch} {g : Nat} {t : TState} {w : WarpInstr} {s s' : CollShape}
    (hs : opShape (.warp w) = some s) (hm : tmplShape (warpTmpl L g t w) = some s') : s' = s := by
  unfold warpTmpl at hm
  split at hm
  · rename_i m d p a b c mask hr hk hd hsr hmk
    simp only [opShape, hk, hsr] at hs
    unfold shflTmpl at hm
    split at hm
    · rename_i x1 x2 x3 x4 e1 e2 e3 e4
      split at hm
      · split at hm
        · simp only [tmplShape, Option.some.injEq] at hm
          cases hb : immNat b <;> cases hc : immNat c <;> simp [hb, hc] at hs
          rw [← hm, ← hs, readBits_imm e3 hb, readBits_imm e4 hc]
        · cases hm
      · cases hm
    all_goals cases hm
  · rename_i neg d a mask hr hk hd hsr hmk
    simp only [opShape, hk, hmk] at hs
    unfold voteTmpl at hm
    split at hm
    · rename_i x1 x2 e1 e2
      split at hm
      · simp only [tmplShape, Option.some.injEq] at hm
        cases hb : immNat mask <;> simp [hb] at hs
        rw [← hm, ← hs, readBits_imm e1 hb]
      · cases hm
    all_goals cases hm
  · unfold voteModeTmpl at hm
    split at hm
    · split at hm
      · split at hm <;> cases hm
      · cases hm
    all_goals cases hm
  · unfold reduxTmpl at hm
    repeat' split at hm
    all_goals cases hm
  · unfold matchTmpl at hm
    repeat' split at hm
    all_goals cases hm
  · simp [activemaskTmpl, tmplShape] at hm
  · rename_i d p mask hr hk hd hsr hmk
    simp only [opShape, hk, hmk] at hs
    unfold electTmpl at hm
    split at hm
    · cases hm
    · rename_i x1 e1
      split at hm
      · simp only [tmplShape, Option.some.injEq] at hm
        cases hb : immNat mask <;> simp [hb] at hs
        rw [← hm, ← hs, readBits_imm e1 hb]
      · cases hm
  · rename_i mask hr hk hd hsr hmk
    simp only [opShape, hk, hmk] at hs
    unfold warpBarTmpl at hm
    split at hm
    · cases hm
    · rename_i x1 e1
      split at hm
      · simp only [tmplShape, Option.some.injEq] at hm
        cases hb : immNat mask <;> simp [hb] at hs
        rw [← hm, ← hs, readBits_imm e1 hb]
      · cases hm
  · cases hm


/-- Lane `g`'s state `d` before its `k`-th event is at a warp collective: the event is one, or the
trace ends there and the state is at one. -/
@[expose]
def CollPos (M : Timed safetyMode K A L) (X : Execution) (AtColl : ∀ g, (M.code g).D → Prop)
    (g k : Nat) (d : (M.code g).D) : Prop :=
  V5.Frame.stateAt M.code X g k = some (some d) ∧
    ((∃ e, X.get (g, k) = some e ∧ isWarpColl e = true) ∨ (k = (X.tr g).length ∧ AtColl g d))

/-- **The facts of two lanes `g` and `h` of a warp.** -/
structure WarpPair (mem0 : Mem0) (M : Timed safetyMode K A L) (X : Execution)
    (AtColl : ∀ g, (M.code g).D → Prop) (S : ∀ g, (M.code g).D → CollShape) (g h : Nat) :
    Prop where
  /-- Two lanes at their `n`-th collective are at one position, with one static part. -/
  pc : ∀ {k k' : Nat} {d : (M.code g).D} {d' : (M.code h).D}, CollPos M X AtColl g k d →
    CollPos M X AtColl h k' d' →
    ((X.tr g).take k).countP isWarpColl = ((X.tr h).take k').countP isWarpColl →
    (M.code g).pc d = (M.code h).pc d' ∧ S g d = S h d'
  /-- Of two lanes at one collective, when one is released, the other is. -/
  released : ∀ {d : (M.code g).D} {d' : (M.code h).D},
    V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
    V5.Frame.stateAt M.code X h (X.tr h).length = some (some d') → AtColl h d' →
    (X.tr h).countP isWarpColl = (X.tr g).countP isWarpColl → Step.Released L X g →
    Step.Released L X h ∨ ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L
  /-- A lane exits after more collectives than a lane at one has made. -/
  exit : ∀ {k pc : Nat} {d : (M.code g).D} {d' : (M.code h).D},
    V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
    V5.Frame.stateAt M.code X h k = some (some d') → X.get (h, k) = some ⟨pc, .exit⟩ →
    (X.tr g).countP isWarpColl < ((X.tr h).take k).countP isWarpColl
  /-- A lane with at most as many collectives that is not at the collective is earlier. -/
  lag : ∀ {d : (M.code g).D},
    V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
    (X.tr h).countP isWarpColl ≤ (X.tr g).countP isWarpColl →
    ¬ ((X.tr h).countP isWarpColl = (X.tr g).countP isWarpColl ∧
      ∃ d', V5.Frame.stateAt M.code X h (X.tr h).length = some (some d') ∧ AtColl h d') →
    V5.Frame.stateAt M.code X h (X.tr h).length ≠ none →
    threadTime M X h < M.time g d
  /-- A pending lane whose machine stopped is released. -/
  dead : V5.Frame.Pending L X h → V5.Frame.stateAt M.code X h (X.tr h).length = none →
    Step.Released L X h

/-- **The static part of a state at a warp collective** is `S`: its instruction's template is
undefined behaviour or has that static part, which names the whole warp. -/
@[expose]
def ShapeAt (M : Timed safetyMode K A L) (S : ∀ g, (M.code g).D → CollShape)
    (g : Nat) (d : (M.code g).D) : Prop :=
  (S g d).Full ∧ ∀ t ins, (M.code g).AtD d t → (M.code g).inv d →
    K.code[(M.code g).pc d]? = some ins → ins.op.isLocal = false ∧
      ((∃ f, eventTmpl A L g t ins.op = .ub f) ∨
        tmplShape (eventTmpl A L g t ins.op) = some (S g d))

/-- The template at a warp instruction with a static part. -/
theorem warpOp_tmpl {g : Nat} {t : TState} {op : Op} {s : CollShape} (hs : opShape op = some s) :
    (∃ f, eventTmpl A L g t op = .ub f) ∨ tmplShape (eventTmpl A L g t op) = some s := by
  cases op <;> simp only [opShape, reduceCtorEq] at hs
  rename_i w
  rcases eventTmpl_opTmpl (A := A) (L := L) (g := g) (t := t) (.warp w) with hf | hm
  · exact .inl hf
  · right
    have key : ∃ s', tmplShape (eventTmpl A L g t (.warp w)) = some s' := by
      simp only [OpEv] at hm
      cases hk : w.kind <;> simp only [hk] at hm
      case shfl | elect | barWarp =>
        all_goals first
          | (obtain ⟨_, _, _, _, _, hm⟩ := hm; rw [hm]; exact ⟨_, rfl⟩)
          | (obtain ⟨_, _, hm⟩ := hm; rw [hm]; exact ⟨_, rfl⟩)
      case vote md neg =>
        cases md <;> simp only at hm
        case ballot => obtain ⟨_, _, _, hm⟩ := hm; rw [hm]; exact ⟨_, rfl⟩
        all_goals simp [hk] at hs
      all_goals simp [hk] at hs
    obtain ⟨s', hs'⟩ := key
    rw [hs', warpTmpl_shape (L := L) (g := g) (t := t) hs hs']

/-- A fired template's static part is its event's. -/
theorem fires_shape {pc : Nat} {m : Tmpl} {e : Event} {o : Option TState} (hf : Fires pc m e o)
    (hc : isWarpColl e = true) : ∃ s, tmplShape m = some s ∧ kindShape e.kind = some s := by
  obtain ⟨epc, ek⟩ := e
  cases m <;> simp only [Fires] at hf <;>
    aesop (add norm simp [tmplShape, kindShape, isWarpColl])

variable {AtColl : ∀ g, (M.code g).D → Prop}
  {S : ∀ g, (M.code g).D → CollShape}

open Classical in
/-- The position and the static part of the `n`-th collective of the warp of key `c`. -/
@[expose]
def collAt (M : Timed safetyMode K A L) (X : Execution) (key : Nat → κ)
    (AtColl : ∀ g, (M.code g).D → Prop) (S : ∀ g, (M.code g).D → CollShape)
    (c : κ) (n : Nat) : Nat × CollShape :=
  if h : ∃ g k, ∃ d : (M.code g).D, g < L.threads ∧ key g = c ∧ CollPos M X AtColl g k d ∧
      ((X.tr g).take k).countP isWarpColl = n then
    let g := Classical.choose h
    let d : (M.code g).D := Classical.choose (Classical.choose_spec h).choose_spec
    ((M.code g).pc d, S g d)
  else (0, .shfl .up 0 0)

/-- **The facts of a kernel's warp collectives**, with the lanes' release as a premise. -/
structure WarpCollRel (mem0 : Mem0) (M : Timed safetyMode K A L) (X : Execution) (key : Nat → κ)
    (AtColl : ∀ g, (M.code g).D → Prop) : Prop where
  /-- The static part of a lane's `n`-th warp collective and the position of its next one are a
  function of the warp and `n`; every mask names the whole warp. -/
  shape : ∃ F : κ → Nat → Nat × CollShape,
    (∀ c n, (F c n).2.Full) ∧
    (∀ {g k : Nat} {e : Event} {d : (M.code g).D}, g < L.threads →
      V5.Frame.stateAt M.code X g k = some (some d) → X.get (g, k) = some e →
      isWarpColl e = true →
      kindShape e.kind = some (F (key g) (((X.tr g).take k).countP isWarpColl)).2) ∧
    (∀ {g : Nat} {d : (M.code g).D} {t : TState} {m : Tmpl}, g < L.threads →
      V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
      (M.code g).AtD d t → (M.code g).inv d → out K A L g t = .ev m → (∃ f, m = .ub f) ∨
        (t.pc = (F (key g) ((X.tr g).countP isWarpColl)).1 ∧
          tmplShape m = some (F (key g) ((X.tr g).countP isWarpColl)).2))
  /-- Two lanes of a warp at one of its collectives, the one released: the other is released, or
  the execution has an extension (a lane's last event may block and wait for a record, for example
  an arrival at a named barrier whose warp is complete). -/
  released : ∀ {g h : Nat} {d : (M.code g).D} {d' : (M.code h).D}, g < L.threads →
    SameWarp L g h → V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
    V5.Frame.stateAt M.code X h (X.tr h).length = some (some d') → AtColl h d' →
    (X.tr h).countP isWarpColl = (X.tr g).countP isWarpColl → Step.Released L X g →
    Step.Released L X h ∨ ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L
  /-- A lane exits after a number of warp collectives fixed by its warp, more than a lane at a
  warp collective has made. -/
  exit : ∃ T : κ → Nat,
    (∀ {g : Nat} {d : (M.code g).D}, g < L.threads →
      V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
      (X.tr g).countP isWarpColl < T (key g)) ∧
    (∀ {g k pc : Nat} {d : (M.code g).D}, g < L.threads →
      V5.Frame.stateAt M.code X g k = some (some d) → X.get (g, k) = some ⟨pc, .exit⟩ →
      T (key g) ≤ ((X.tr g).take k).countP isWarpColl)
  /-- A pending lane whose machine stopped is released. -/
  dead : ∀ {h : Nat}, V5.Frame.Pending L X h →
    V5.Frame.stateAt M.code X h (X.tr h).length = none → Step.Released L X h
  /-- A lane of the warp of a thread at its `n`-th warp collective that has made at most `n` of
  them and is not at its `n`-th is earlier. -/
  lag : ∀ {g h : Nat} {d : (M.code g).D}, g < L.threads → h < L.threads → SameWarp L g h →
    V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
    (X.tr h).countP isWarpColl ≤ (X.tr g).countP isWarpColl →
    ¬ ((X.tr h).countP isWarpColl = (X.tr g).countP isWarpColl ∧
      ∃ d', V5.Frame.stateAt M.code X h (X.tr h).length = some (some d') ∧ AtColl h d') →
    V5.Frame.stateAt M.code X h (X.tr h).length ≠ none →
    threadTime M X h < M.time g d

/-- **The warp collectives' facts from the facts of two lanes of a warp**, for a kernel whose
elections' masks are registers: the static part is checked for a collective event by its own kind
(`hSev`), and by the instruction's template only for a lane waiting at a collective (`hSend`). -/
theorem warpCollRel_of_pairsV
    (hkey : ∀ {g h : Nat}, g < L.threads → h < L.threads → key g = key h → SameWarp L g h)
    (hSF : ∀ {g k : Nat} {d : (M.code g).D}, g < L.threads → CollPos M X AtColl g k d →
      (S g d).Full)
    (hSev : ∀ {g k : Nat} {e : Event} {d : (M.code g).D}, g < L.threads →
      V5.Frame.stateAt M.code X g k = some (some d) → X.get (g, k) = some e →
      isWarpColl e = true → kindShape e.kind = some (S g d))
    (hSend : ∀ {g : Nat} {d : (M.code g).D}, g < L.threads →
      V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtColl g d →
      ∀ t ins, (M.code g).AtD d t → (M.code g).inv d → K.code[(M.code g).pc d]? = some ins →
        ins.op.isLocal = false ∧ ((∃ f, eventTmpl A L g t ins.op = .ub f) ∨
          tmplShape (eventTmpl A L g t ins.op) = some (S g d)))
    (hp : ∀ {g h : Nat}, SameWarp L g h → WarpPair mem0 M X AtColl S g h) :
    WarpCollRel mem0 M X key AtColl := by
  -- the common value at a position
  have hF : ∀ {g k : Nat} {d : (M.code g).D}, g < L.threads → CollPos M X AtColl g k d →
      collAt M X key AtColl S (key g) (((X.tr g).take k).countP isWarpColl) =
        ((M.code g).pc d, S g d) := by
    intro g k d hg hd
    have hex : ∃ g' k', ∃ d' : (M.code g').D, g' < L.threads ∧ key g' = key g ∧
        CollPos M X AtColl g' k' d' ∧ ((X.tr g').take k').countP isWarpColl =
          ((X.tr g).take k).countP isWarpColl := ⟨g, k, d, hg, rfl, hd, rfl⟩
    unfold collAt
    simp only [hex, dite_true]
    obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec (Classical.choose_spec hex).choose_spec
    obtain ⟨e1, e2⟩ := (hp (hkey h1 hg h2)).pc h3 hd h4
    simp only [e1, e2]
  refine ⟨⟨collAt M X key AtColl S, fun c n => ?_, fun {g k e d} hg hσ he hc => ?_,
    fun {g d t m} hg hσ hd hAt hinv hout => ?_⟩, fun {g h d d'} hg hs => (hp hs).released, ?_,
    fun {h} hh => (hp ⟨⟨hh.1, hh.1, rfl⟩, rfl⟩ : WarpPair mem0 M X AtColl S h h).dead hh,
    fun {g h d} _ _ hs => (hp hs).lag⟩
  · unfold collAt
    split
    · rename_i h
      obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec (Classical.choose_spec h).choose_spec
      exact hSF h1 h3
    · trivial
  · have hpos : CollPos M X AtColl g k d := ⟨hσ, .inl ⟨e, he, hc⟩⟩
    rw [hF hg hpos]
    exact hSev hg hσ he hc
  · have hpos : CollPos M X AtColl g (X.tr g).length d := ⟨hσ, .inr ⟨rfl, hd⟩⟩
    have hpc := (M.code g).atD_pc hAt
    have hfault := (M.code g).atD_fault hAt
    rw [show ((X.tr g).countP isWarpColl) = ((X.tr g).take (X.tr g).length).countP isWarpColl by
      rw [List.take_length], hF hg hpos]
    unfold out at hout
    rw [hfault] at hout
    simp only [hpc] at hout ⊢
    cases hins : K.code[(M.code g).pc d]? with
    | none => rw [hins] at hout; cases hout; exact .inl ⟨_, rfl⟩
    | some ins =>
      rw [hins] at hout
      obtain ⟨hloc, hsh⟩ := hSend hg hσ hd t ins hAt hinv hins
      simp only [hloc, Bool.false_eq_true, ite_false] at hout
      split at hout
      · cases hout; exact .inl ⟨_, rfl⟩
      · cases hout
      · simp only [Out.ev.injEq] at hout
        subst hout
        rcases hsh with h | h
        · exact .inl h
        · exact .inr ⟨trivial, h⟩
  · classical
    let Ex : κ → Nat → Prop := fun c n => ∃ g k pc, ∃ d : (M.code g).D, g < L.threads ∧ key g = c ∧
      V5.Frame.stateAt M.code X g k = some (some d) ∧ X.get (g, k) = some ⟨pc, .exit⟩ ∧
      ((X.tr g).take k).countP isWarpColl = n
    refine ⟨fun c => if h : ∃ n, Ex c n then Nat.find h else
      ((Finset.range L.threads).sup fun g => (X.tr g).countP isWarpColl) + 1, ?_, ?_⟩
    · intro g d hg hσ hd
      by_cases h : ∃ n, Ex (key g) n
      · simp only [h, dite_true]
        obtain ⟨h', k, pc, d', hh, hk, hσ', he, hn⟩ := Nat.find_spec h
        rw [← hn]
        exact (hp (hkey hg hh hk.symm)).exit hσ hd hσ' he
      · simp only [h, dite_false]
        have := Finset.le_sup (f := fun g => (X.tr g).countP isWarpColl) (Finset.mem_range.mpr hg)
        omega
    · intro g k pc d hg hσ he
      have h : ∃ n, Ex (key g) n := ⟨_, g, k, pc, d, hg, rfl, hσ, he, rfl⟩
      simp only [h, dite_true]
      exact Nat.find_min' h ⟨g, k, pc, d, hg, rfl, hσ, he, rfl⟩
/-- **A lane of the warp of a lane at a warp collective has not exited** when it has made at most
as many warp collectives. -/
theorem WarpCollRel.lane_noExitU (hw : WarpCollRel mem0 M X key AtColl)
    (hkey : ∀ {g h : Nat}, SameWarp L g h → key g = key h) (hX : Consistent L K A mem0 X)
    (hsound : ∀ g < L.threads, (M.code g).Sound) (htr : V5.Frame.Tracked M.code X)
    (hub : ¬ HasUb X) (hcl : ∀ h, ¬ ClcCanceled L X h) {g h : Nat} {d : (M.code g).D}
    (hg : g < L.threads) (hs : SameWarp L g h)
    (hσ : V5.Frame.stateAt M.code X g (X.tr g).length = some (some d)) (hk : AtColl g d)
    (hle : (X.tr h).countP isWarpColl ≤ (X.tr g).countP isWarpColl) :
    V5.Frame.Pending L X h := by
  obtain ⟨T, hT1, hT2⟩ := hw.exit
  refine ⟨hs.1.2.1, hcl h, fun pc hl => ?_⟩
  have hex := exit_get hl
  obtain ⟨dx, hdx⟩ := V5.Frame.state_of_noUb hsound hX htr hub hex
  have h1 := hT1 hg hσ hk
  have h2 := hT2 hs.1.2.1 hdx hex
  have h3 := V5.Core.countP_take_mono isWarpColl (X.tr h) (Nat.sub_le (X.tr h).length 1)
  rw [List.take_length] at h3
  rw [← hkey hs] at h2
  omega

/-- **No lane is past a lane that has not exited**, in an execution without ballots. -/
private theorem no_aheadNB
    (hnb : ∀ {i : EvId} {pc m : Nat} {a : Bool} {b : BitVec 32}, X.get i ≠ some ⟨pc, .vote m a b⟩)
    (hk : ∀ {g h : Nat}, SameWarp L g h → key g = key h) (hX : Consistent L K A mem0 X)
    (hsound : ∀ g < L.threads, (C g).Sound) (htr : V5.Frame.Tracked C X)
    (hub : ¬ HasUb X) (hw : WarpRec C X key) {g h : Nat} (hg : g < L.threads)
    (hs : SameWarp L g h) {t : TState} (hr : Run K A L g {} (X.tr g) (some t))
    (hlt : (X.tr g).countP isWarpColl < (X.tr h).countP isWarpColl) : False := by
  obtain ⟨F, hfull, hrec⟩ := id hw
  have hh : h < L.threads := hs.1.2.1
  have hsh : SameWarp L h g := sameWarp_symm hs
  have hkey : key h = key g := (hk hs).symm
  have hrg := shape_rec hX hsound htr hub hrec hg
  have hrh := shape_rec hX hsound htr hub hrec hh
  obtain ⟨j, e, hj, hc, hjn⟩ := MbarRing.Slot.exists_nth_countP isWarpColl
    (xs := X.tr h) (c := (X.tr g).countP isWarpColl) hlt
  have hjl : j ≤ (X.tr h).length := (List.getElem?_eq_some_iff.mp hj).1.le
  -- the events of a kind before `h`'s `n`-th warp collective are as many as in `g`'s trace
  have cnt : ∀ (q : Event → Bool) (i : Nat), (∀ e, q e = true → isWarpColl e = true) →
      (∀ e s, kindShape e.kind = some s → q e = (s.tag == i)) →
      ((X.tr h).take j).countP q = (X.tr g).countP q := by
    intro q i hq hqr
    rw [count_shape F (key h) hrh q (fun s => s.tag == i) hq hqr j hjl,
      ← List.take_length (l := X.tr g),
      count_shape F (key g) hrg q (fun s => s.tag == i) hq hqr _ le_rfl, hjn, hkey,
      List.take_length]
  have hnx : ∀ k pc, X.get (g, k) ≠ some ⟨pc, .exit⟩ := fun k pc hk => hr.no_exit hk
  have hlg : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨pc, k⟩ := e
  cases k <;> simp only [isWarpColl, Bool.false_eq_true] at hc
  case shfl m a b c recv ok =>
    have hc' := cnt Execution.isShfl 0 shfl_coll shfl_tag
    rcases Step.shfl_lane_of_ready hX hj ⟨⟨_, _, _, _, _, _, _, hj⟩, rfl⟩ hsh with
      ⟨j', hk'⟩ | ⟨k, pce, hex, -⟩
    · have := Step.ShflK.lt_count hk'
      simp only at this
      omega
    · exact hnx k pce hex
  case elect mask inst leader =>
    have hc' := cnt isElectEv 1 elect_coll elect_tag
    have hef : ∀ {e : EvId} {pc mask inst l : Nat}, X.Elect e pc mask inst l →
        mask = 4294967295 := fun {e} _ _ _ _ he' =>
      rec_mask hX hsound htr hub hw (x := e.1) (k := e.2) he' rfl rfl
    have hel : X.Elect (h, j) pc mask inst leader := hj
    have hmem : ∀ {x y} z pc' m i l, X.Elect (x, z) pc' m i l → electMember m (laneOf L y) :=
      fun z _ _ _ _ he' => by
        rw [hef he']; exact full_member (Nat.mod_lt _ (by decide))
    obtain ⟨x, hp⟩ := ElectOrd.partner hX hsh hel (hmem j _ _ _ _ hel)
    have heq := ElectOrd.ordinal_eq hX hsh (fun z => hmem z) (fun z => hmem z) hp
    obtain ⟨_, _, _, _, _, _, _, -, hx⟩ := hp
    obtain ⟨hxl, hxe⟩ := List.getElem?_eq_some_iff.mp (show (X.tr g)[x]? = _ from hx)
    have := PTX.countP_take_lt (p := isElectEv) (l := X.tr g) hxl (by rw [hxe]; rfl)
    simp only [elections] at heq
    omega
  case warpBar mask inst =>
    have hc' := cnt Execution.isWarpBar 2 warpBar_coll warpBar_tag
    have hmask : ∀ {x} (hx : x < L.threads) {y m i}, X.WarpBar (x, y) m i → m = 4294967295 := by
      intro x hx y m i ⟨p, hp⟩
      exact rec_full hfull (shape_rec hX hsound htr hub hrec hx y _ hp rfl) rfl
    have hwb : X.WarpBar (h, j) mask inst := ⟨pc, hj⟩
    obtain ⟨x, hp⟩ := WarpBar.partner hX hsh hwb (by rw [hmask hh hwb]; exact full_member hlg)
    have heq := WarpBar.ordinal_eq hX hsh
      (fun y m i hy => by rw [hmask hh hy]; exact full_member hlg)
      (fun y m i hy => by rw [hmask hg hy]; exact full_member (Nat.mod_lt _ (by decide))) hp
    obtain ⟨_, _, -, p', hp'⟩ := hp
    obtain ⟨hxl, hxe⟩ := List.getElem?_eq_some_iff.mp (show (X.tr g)[x]? = _ from hp')
    have := PTX.countP_take_lt (p := Execution.isWarpBar) (l := X.tr g) hxl (by rw [hxe]; rfl)
    simp only [warpBars] at heq
    omega
  case vote mask a ballot => exact hnb (i := (h, j)) hj



/-- **Progress at a warp collective**, in an execution without ballots: `warpColl_steps_relU`
with `no_aheadNB` for the order of the lanes. -/
theorem warpColl_steps_relNB
    (hnb : ∀ {i : EvId} {pc m : Nat} {a : Bool} {b : BitVec 32}, X.get i ≠ some ⟨pc, .vote m a b⟩)
    (hkey : ∀ {g h : Nat}, SameWarp L g h → key g = key h)
    (hsound : ∀ g < L.threads, (M.code g).Sound) (hs : SafeGoal K A L mem0)
    (htr : V5.Frame.Tracked M.code X) (hw : WarpCollRel mem0 M X key AtColl)
    (hb : L.block % 32 = 0) (hlaunch : ∀ h, Step.Launched L X h)
    (hcl : ∀ h, ¬ ClcCanceled L X h)
    (happ : ∀ (ds : List Nat) (ev : Nat → Event), (∀ x, (ev x).kind.readsMem = false) →
      ∀ a ∈ A, a.wf L mem0 (X.appendLanes ds ev))
    (hubx : ∀ {h : Nat} {t t1 : TState} {f : Fault}, h < L.threads → Step.Released L X h →
      Run K A L h {} (X.tr h) (some t) → Relation.ReflTransGen (Tau K A L h) t t1 →
      out K A L h t1 = .ev (.ub f) → ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L)
    (hmax : Maximal L K A mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : (M.code g).D}
    (hσ : V5.Frame.stateAt M.code X g (X.tr g).length = some (some d)) (hk : AtColl g d)
    (hrel : Step.Released L X g) : Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hub := safe_noUb (hs.2 X hX)
  have hwrec : WarpRec M.code X key := by
    obtain ⟨F, hfull, hrec, -⟩ := hw.shape
    exact ⟨fun c n => (F c n).2, hfull, hrec⟩
  obtain ⟨tg, hrg⟩ := V5.Frame.run_some hX hub hp
  have hle : ∀ h, SameWarp L g h → (X.tr h).countP isWarpColl ≤ (X.tr g).countP isWarpColl :=
    fun h hsw => Nat.le_of_not_lt fun hlt =>
      no_aheadNB hnb hkey hX hsound htr hub hwrec hg hsw hrg hlt
  obtain ⟨F, hfullF, -, hshape⟩ := hw.shape
  by_cases hall : ∀ h, SameWarp L g h →
      (X.tr h).countP isWarpColl = (X.tr g).countP isWarpColl ∧
      ∃ dh, V5.Frame.stateAt M.code X h (X.tr h).length = some (some dh) ∧ AtColl h dh
  · -- every lane at the collective
    by_cases hext : ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L
    · exact .inl hext
    have hrels : ∀ h, SameWarp L g h → Step.Released L X h := fun h hsw => by
      obtain ⟨hn, dh, hσh, hkh⟩ := hall h hsw
      exact (hw.released hg hsw hσ hk hσh hkh hn hrel).resolve_right hext
    have hfire : ∀ h, SameWarp L g h → ∃ t t1 m, Run K A L h {} (X.tr h) (some t) ∧
        Relation.ReflTransGen (Tau K A L h) t t1 ∧ out K A L h t1 = .ev m ∧
        ((∃ f, m = .ub f) ∨ (t1.pc = (F (key g) ((X.tr g).countP isWarpColl)).1 ∧
          tmplShape m = some (F (key g) ((X.tr g).countP isWarpColl)).2)) := by
      intro h hsw
      obtain ⟨hn, dh, hσh, hkh⟩ := hall h hsw
      have hh := hsw.1.2.1
      obtain ⟨t, hr⟩ := V5.Frame.run_some hX hub
        (hw.lane_noExitU hkey hX hsound htr hub hcl hg hsw hσ hk (hle h hsw))
      rcases V5.Frame.end_at_or_dead hsound hh hr hσh with hsite | ⟨u,f,hτ,ho⟩
      case inr => exact ⟨t,u,_,hr,hτ,ho,.inl ⟨f,rfl⟩⟩
      obtain ⟨t1, ins, hτ, hat, hinv, -, hout⟩ := hsite
      have hsh := hshape hh hσh hkh hat hinv hout
      rw [hn, ← hkey hsw] at hsh
      exact ⟨t, t1, _, hr, hτ, hout, hsh⟩
    by_cases hubl : ∃ h, SameWarp L g h ∧ ∃ t t1 f, Run K A L h {} (X.tr h) (some t) ∧
        Relation.ReflTransGen (Tau K A L h) t t1 ∧ out K A L h t1 = .ev (.ub f)
    · obtain ⟨h, hsw, t, t1, f, hr, hτ, hout⟩ := hubl
      exact .inl (hubx hsw.1.2.1 (hrels h hsw) hr hτ hout)
    · push Not at hubl
      refine .inl (coll_batch hX hb hg (pc := (F (key g) ((X.tr g).countP isWarpColl)).1)
        (hfullF (key g) ((X.tr g).countP isWarpColl)) (fun h hsw => ?_)
        (fun h _ => .inr (hlaunch h)) happ hrels)
      obtain ⟨t, t1, m, hr, hτ, hout, hm⟩ := hfire h hsw
      rcases hm with ⟨f, rfl⟩ | ⟨hpc, hsh⟩
      · exact (hubl h hsw t t1 f hr hτ hout).elim
      · exact ⟨t, t1, m, hr, hτ, hout, hpc, hsh⟩
  · -- a lane not at the collective is earlier
    push Not at hall
    obtain ⟨h, hsw, hnot⟩ := hall
    have hph := hw.lane_noExitU hkey hX hsound htr hub hcl hg hsw hσ hk (hle h hsw)
    by_cases hnone : V5.Frame.stateAt M.code X h (X.tr h).length = none
    · obtain ⟨t, hr⟩ := V5.Frame.run_some hX hub hph
      obtain ⟨t1, f, hτ, hout⟩ := V5.Frame.end_dead hsound hph.1 hr hnone
      exact .inl (hubx hph.1 (hw.dead hph hnone) hr hτ hout)
    have hlag := hw.lag hg hsw.1.2.1 hsw hσ hk (hle h hsw) (fun ⟨hn, dh, hσh, hkh⟩ =>
      hnot hn dh hσh hkh) hnone
    have htime : threadTime M X h < threadTime M X g := by
      rw [threadTime_of hσ]
      exact hlag
    refine .inr ⟨X, .thread h, hmax, hph, ?_⟩
    rw [rank_released hrel]
    exact rank_lt_of_time_lt htime

end Warp

section Vote

/-- **The facts of a kernel's mode vote** at the pc `pc` with the member mask `mask`, for the
states classified as at the vote (`AtVote`), with the lanes' warp key `key`. -/
structure WarpVoteRel (mem0 : Mem0) (M : Timed safetyMode K A L) (X : Execution) (key : Nat → κ)
    (AtVote : ∀ g, (M.code g).D → Prop) (pc mask : Nat) (mode : VoteMode) : Prop where
  /-- The template at a state at the vote is undefined behaviour or the vote with the mask. -/
  tmpl : ∀ {g : Nat} {d : (M.code g).D} {t : TState} {ins : Instr}, g < L.threads →
    V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtVote g d →
    (M.code g).AtD d t → (M.code g).inv d → K.code[(M.code g).pc d]? = some ins →
    (∃ f, eventTmpl A L g t ins.op = .ub f) ∨
      ∃ a k, eventTmpl A L g t ins.op = .voteMode mode mask a k ∧ t.pc = pc
  /-- A lane at the vote is released. -/
  released : ∀ {g : Nat} {d : (M.code g).D}, g < L.threads →
    V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtVote g d →
    Step.Released L X g
  /-- A lane exits after a number of votes fixed by its warp, more than a lane at the vote has
  made. -/
  exit : ∃ T : κ → Nat,
    (∀ {g : Nat} {d : (M.code g).D}, g < L.threads →
      V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtVote g d →
      Step.maskCount voteClass X g mask < T (key g)) ∧
    (∀ {g k pc' : Nat} {d : (M.code g).D}, g < L.threads →
      V5.Frame.stateAt M.code X g k = some (some d) → X.get (g, k) = some ⟨pc', .exit⟩ →
      T (key g) ≤ (((X.tr g).take k).countP fun ev => (voteClass ev.kind).any (·.mask == mask)))
  /-- A pending lane whose machine stopped is released. -/
  dead : ∀ {h : Nat}, V5.Frame.Pending L X h →
    V5.Frame.stateAt M.code X h (X.tr h).length = none → Step.Released L X h
  /-- A lane of the warp of a thread at the vote that has made at most as many votes and is not
  at the vote is earlier. -/
  lag : ∀ {g h : Nat} {d : (M.code g).D}, g < L.threads → h < L.threads → SameWarp L g h →
    V5.Frame.stateAt M.code X g (X.tr g).length = some (some d) → AtVote g d →
    Step.maskCount voteClass X h mask ≤ Step.maskCount voteClass X g mask →
    ¬ (Step.maskCount voteClass X h mask = Step.maskCount voteClass X g mask ∧
      ∃ d', V5.Frame.stateAt M.code X h (X.tr h).length = some (some d') ∧ AtVote h d') →
    V5.Frame.stateAt M.code X h (X.tr h).length ≠ none →
    threadTime M X h < M.time g d

variable {AtVote : ∀ g, (M.code g).D → Prop} {pc mask : Nat} {mode : VoteMode}

/-- **No lane of the warp is past a pending lane** in its votes with the member mask. -/
theorem vote_no_ahead (hX : Consistent L K A mem0 X)
    (hm : ∀ l, l < 32 → mask.testBit l = true) {g h : Nat} (hs : SameWarp L g h)
    {t : TState} (hr : Run K A L g {} (X.tr g) (some t)) :
    Step.maskCount voteClass X h mask ≤ Step.maskCount voteClass X g mask := by
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj⟩ := Step.exists_maskK (X := X) (c := voteClass) (g := h) (m := mask)
    (n := Step.maskCount voteClass X g mask) hlt
  rcases Step.vote_lane_of_ready hX hj (sameWarp_symm hs) (hm _ (Nat.mod_lt _ (by decide))) with
    ⟨j', hk'⟩ | ⟨k, pce, hex⟩
  · exact Nat.lt_irrefl _ (Step.MaskK.lt_count hk')
  · exact hr.no_exit hex

/-- **A lane of the warp of a lane at the vote has not exited** when it has made at most as many
votes. -/
theorem WarpVoteRel.lane_noExit (hw : WarpVoteRel mem0 M X key AtVote pc mask mode)
    (hkey : ∀ {g h : Nat}, SameWarp L g h → key g = key h) (hX : Consistent L K A mem0 X)
    (hsound : ∀ g < L.threads, (M.code g).Sound) (htr : V5.Frame.Tracked M.code X)
    (hub : ¬ HasUb X) (hcl : ∀ h, ¬ ClcCanceled L X h) {g h : Nat} {d : (M.code g).D}
    (hg : g < L.threads) (hs : SameWarp L g h)
    (hσ : V5.Frame.stateAt M.code X g (X.tr g).length = some (some d)) (hk : AtVote g d)
    (hle : Step.maskCount voteClass X h mask ≤ Step.maskCount voteClass X g mask) :
    V5.Frame.Pending L X h := by
  obtain ⟨T, hT1, hT2⟩ := hw.exit
  refine ⟨hs.1.2.1, hcl h, fun pc' hl => ?_⟩
  have hex := exit_get hl
  obtain ⟨dx, hdx⟩ := V5.Frame.state_of_noUb hsound hX htr hub hex
  have h1 := hT1 hg hσ hk
  have h2 := hT2 hs.1.2.1 hdx hex
  have h3 := V5.Core.countP_take_mono (fun ev => (voteClass ev.kind).any (·.mask == mask))
    (X.tr h) (Nat.sub_le (X.tr h).length 1)
  rw [List.take_length] at h3
  rw [← hkey hs] at h2
  unfold Step.maskCount at h1 hle
  omega

/-- **Progress at a mode vote.** A released pending thread whose state at its trace's end is at
the vote steps. -/
theorem warpVote_steps (hkey : ∀ {g h : Nat}, SameWarp L g h → key g = key h)
    (hsound : ∀ g < L.threads, (M.code g).Sound) (hs : SafeGoal K A L mem0)
    (htr : V5.Frame.Tracked M.code X) (hw : WarpVoteRel mem0 M X key AtVote pc mask mode)
    (hm : ∀ l, l < 32 → mask.testBit l = true)
    (hb : L.block % 32 = 0) (hlaunch : ∀ h, Step.Launched L X h)
    (hcl : ∀ h, ¬ ClcCanceled L X h)
    (happ : ∀ (ds : List Nat) (ev : Nat → Event), (∀ x, (ev x).kind.readsMem = false) →
      ∀ a ∈ A, a.wf L mem0 (X.appendLanes ds ev))
    (hubx : ∀ {h : Nat} {t t1 : TState} {f : Fault}, h < L.threads → Step.Released L X h →
      Run K A L h {} (X.tr h) (some t) → Relation.ReflTransGen (Tau K A L h) t t1 →
      out K A L h t1 = .ev (.ub f) → ∃ Y, Consistent L K A mem0 Y ∧ X.le Y ∧ X.size L < Y.size L)
    (hmax : Maximal L K A mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : (M.code g).D}
    (hσ : V5.Frame.stateAt M.code X g (X.tr g).length = some (some d)) (hk : AtVote g d) :
    Steps M mem0 X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hub := safe_noUb (hs.2 X hX)
  have hrel := hw.released hg hσ hk
  obtain ⟨tg, hrg⟩ := V5.Frame.run_some hX hub hp
  have hle : ∀ h, SameWarp L g h →
      Step.maskCount voteClass X h mask ≤ Step.maskCount voteClass X g mask :=
    fun h hsw => vote_no_ahead hX hm hsw hrg
  by_cases hall : ∀ h, SameWarp L g h →
      Step.maskCount voteClass X h mask = Step.maskCount voteClass X g mask ∧
      ∃ dh, V5.Frame.stateAt M.code X h (X.tr h).length = some (some dh) ∧ AtVote h dh
  · -- every lane at the vote
    have hrels : ∀ h, SameWarp L g h → Step.Released L X h := fun h hsw => by
      obtain ⟨-, dh, hσh, hkh⟩ := hall h hsw
      exact hw.released hsw.1.2.1 hσh hkh
    have hfire : ∀ h, SameWarp L g h → ∃ t t1 m, Run K A L h {} (X.tr h) (some t) ∧
        Relation.ReflTransGen (Tau K A L h) t t1 ∧ out K A L h t1 = .ev m ∧
        ((∃ f, m = .ub f) ∨ ∃ a k, m = .voteMode mode mask a k ∧ t1.pc = pc) := by
      intro h hsw
      obtain ⟨-, dh, hσh, hkh⟩ := hall h hsw
      have hh := hsw.1.2.1
      obtain ⟨t, hr⟩ := V5.Frame.run_some hX hub
        (hw.lane_noExit hkey hX hsound htr hub hcl hg hsw hσ hk (hle h hsw))
      rcases V5.Frame.end_at_or_dead hsound hh hr hσh with hsite | ⟨u, f, hτ, ho⟩
      case inr => exact ⟨t, u, _, hr, hτ, ho, .inl ⟨f, rfl⟩⟩
      obtain ⟨t1, ins, hτ, hat, hinv, hc, hout⟩ := hsite
      exact ⟨t, t1, _, hr, hτ, hout, hw.tmpl hh hσh hkh hat hinv hc⟩
    by_cases hubl : ∃ h, SameWarp L g h ∧ ∃ t t1 f, Run K A L h {} (X.tr h) (some t) ∧
        Relation.ReflTransGen (Tau K A L h) t t1 ∧ out K A L h t1 = .ev (.ub f)
    · obtain ⟨h, hsw, t, t1, f, hr, hτ, hout⟩ := hubl
      exact .inl (hubx hsw.1.2.1 (hrels h hsw) hr hτ hout)
    · push Not at hubl
      have hv : ∀ h, SameWarp L g h → ∃ (a : Bool) (t t1 : TState),
          Run K A L h {} (X.tr h) (some t) ∧ Relation.ReflTransGen (Tau K A L h) t t1 ∧
          ∃ k, out K A L h t1 = .ev (.voteMode mode mask a k) ∧ t1.pc = pc := by
        intro h hsw
        obtain ⟨t, t1, m, hr, hτ, hout, hm'⟩ := hfire h hsw
        rcases hm' with ⟨f, rfl⟩ | ⟨a, k, rfl, hpc⟩
        · exact (hubl h hsw t t1 f hr hτ hout).elim
        · exact ⟨a, t, t1, hr, hτ, k, hout, hpc⟩
      have : Nonempty TState := ⟨{}⟩
      choose! a t t1 hr hτ k hout hpc using hv
      refine .inl (Step.vote_mode_counted_extension (pc := pc) hX hb mode a hg
        (fun h _ => hm _ (Nat.mod_lt _ (by decide))) (fun h _ => .inr (hlaunch h))
        hrels (fun h hsw result => ⟨t h, t1 h, some (k h result), hr h hsw, hτ h hsw, ?_⟩)
        (fun result => ?_))
      · exact ⟨_, hout h hsw, result, by rw [hpc h hsw], rfl⟩
      · exact happ _ _ fun _ => rfl
  · -- a lane not at the vote is earlier
    push Not at hall
    obtain ⟨h, hsw, hnot⟩ := hall
    have hph := hw.lane_noExit hkey hX hsound htr hub hcl hg hsw hσ hk (hle h hsw)
    by_cases hnone : V5.Frame.stateAt M.code X h (X.tr h).length = none
    · obtain ⟨t, hr⟩ := V5.Frame.run_some hX hub hph
      obtain ⟨t1, f, hτ, hout⟩ := V5.Frame.end_dead hsound hph.1 hr hnone
      exact .inl (hubx hph.1 (hw.dead hph hnone) hr hτ hout)
    have hlag := hw.lag hg hsw.1.2.1 hsw hσ hk (hle h hsw) (fun ⟨hn, dh, hσh, hkh⟩ =>
      hnot hn dh hσh hkh) hnone
    have htime : threadTime M X h < threadTime M X g := by
      rw [threadTime_of hσ]
      exact hlag
    refine .inr ⟨X, .thread h, hmax, hph, ?_⟩
    rw [rank_released hrel]
    exact rank_lt_of_time_lt htime

end Vote

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.VProgress
