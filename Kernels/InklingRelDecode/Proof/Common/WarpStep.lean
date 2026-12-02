-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.ReleasedEvents
public import Kernels.InklingRelDecode.Proof.Common.WarpCollective

/-! ## Common.WarpStep -/

section

public section

/-! # A released lane at a warp collective steps

From the facts of the pairs of lanes of each warp (`WarpPair`), over the native thread
machine: the `n`-th collective of a warp has one position and static part (`collAt`), so no
lane is ahead of a lane at a collective (`V5.Progress.no_ahead`; the code has no mode vote); when
every lane of the warp is at the collective, the warp performs it (`V5.Progress.coll_batch`), and
otherwise a lane not at it is earlier. Every lane of a warp is launched, none is canceled, and the
extensions append events that read no memory. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Descent

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private theorem no_voteMode :
    kernel.code.all (fun ins => !V5.Progress.voteModeOp ins.op) = true := by
  decide +kernel

/-- **A released pending lane at a warp collective steps.** -/
theorem warp_steps (hp : Pre Q L m) (hc : ReleasedEvents.Env L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hpairs : ∀ {g h : Nat}, SameWarp L g h →
      WarpPair m (scheduleV Q L) X (CollAt Q L) (collS Q L) g h)
    (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g)
    {d : (thread Q L g).D}
    (hσ : V5.Frame.stateAt (thread Q L) X g (X.tr g).length = some (some d))
    (hat : CollAt Q L g d) : V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hc.max.1
  have hg := hpd.1
  have hub := hc.noUb
  have hC : ∀ g < L.threads, (thread Q L g).Sound := fun _ hg => thread_sound hp hg
  have ht : V5.Frame.Tracked (thread Q L) X := fun h k hh => (hf h hh k).1
  have hlaunch : ∀ h, Step.Launched L X h := fun _ ⟨_, _, _, ⟨_, hi⟩⟩ => (Lib.no_clc hX hi).elim
  have hcl : ∀ h, ¬ ClcCanceled L X h := by
    rintro h ⟨-, r, hr⟩
    obtain ⟨i, s, ts, -, ⟨pc, hi⟩, -⟩ := hX.clc.canceled_has_issue hr
    exact Lib.no_clc hX hi
  have happ : ∀ (ds : List Nat) (ev : Nat → Event), (∀ x, (ev x).kind.readsMem = false) →
      ∀ a ∈ Assumptions.all, a.wf L m (X.appendLanes ds ev) := fun ds ev h a ha =>
    Lib.assumptions_step _ _ hX le_appendLanes (Execution.notifiedInOrder_of_eq rfl)
      (noNewRead_appendLanes h) a ha
  have hubx : ∀ {h : Nat} {t t1 : TState} {f : Fault}, h < L.threads → Step.Released L X h →
      Run kernel Assumptions.all L h {} (X.tr h) (some t) → TauTo L h t t1 →
      out kernel Assumptions.all L h t1 = .ev (.ub f) →
      ∃ Y, Consistent L kernel Assumptions.all m Y ∧ X.le Y ∧ X.size L < Y.size L :=
    fun hh hrl hrun hl hout => Step.plain_counted_extension hX hh (.inr (hlaunch _)) hrl hrun hl
      (o := none) ⟨_, hout, rfl, rfl⟩ trivial rfl nofun nofun nofun rfl
      (hX.tmemPairResult.snoc_not_wr nofun) (hc.snoc_wf rfl)
  have hkey : ∀ {g h : Nat}, g < L.threads → h < L.threads → warpKey L g = warpKey L h →
      SameWarp L g h := fun hg hh hk => ⟨⟨hg, hh, congrArg Prod.fst hk⟩, congrArg Prod.snd hk⟩
  -- a state at a collective is at a warp instruction
  have hAt : ∀ {h k : Nat} {d : (thread Q L h).D},
      CollPos (scheduleV Q L) X (CollAt Q L) h k d → CollAt Q L h d := by
    intro h k d hpos
    rcases hpos.2 with ⟨e, he, hc⟩ | ⟨-, hat⟩
    · have hu : ∀ f, e.kind ≠ .ub f := fun f hf => by
        obtain ⟨pc, kd⟩ := e
        simp only at hf
        subst hf
        simp [V5.Progress.isWarpColl] at hc
      obtain ⟨t, ins, o, -, -, hins, hf⟩ :=
        Frame5.fired_siteU (C := thread Q L) hC hX he hpos.1 hu
      exact ⟨ins, hins, coll_warp_op hf hc⟩
    · exact hat
  -- the common position and static part of a warp's collective
  have hF : ∀ {h k : Nat} {d : (thread Q L h).D}, h < L.threads →
      CollPos (scheduleV Q L) X (CollAt Q L) h k d →
      collAt (scheduleV Q L) X (warpKey L) (CollAt Q L) (collS Q L) (warpKey L h)
        (((X.tr h).take k).countP V5.Progress.isWarpColl) =
        (((scheduleV Q L).code h).pc d, collS Q L h d) := by
    intro h k d hh hd
    have hex : ∃ g' k', ∃ d' : ((scheduleV Q L).code g').D, g' < L.threads ∧
        warpKey L g' = warpKey L h ∧ CollPos (scheduleV Q L) X (CollAt Q L) g' k' d' ∧
        ((X.tr g').take k').countP V5.Progress.isWarpColl =
          ((X.tr h).take k).countP V5.Progress.isWarpColl := ⟨h, k, d, hh, rfl, hd, rfl⟩
    unfold collAt
    simp only [hex, dite_true]
    obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec (Classical.choose_spec hex).choose_spec
    obtain ⟨e1, e2⟩ := (hpairs (hkey h1 hh h2)).pc h3 hd h4
    simp only [e1, e2]
  have hfull : ∀ c n,
      (collAt (scheduleV Q L) X (warpKey L) (CollAt Q L) (collS Q L) c n).2.Full := by
    intro c n
    unfold collAt
    split
    · rename_i h
      obtain ⟨-, -, h3, -⟩ := Classical.choose_spec (Classical.choose_spec h).choose_spec
      exact (collS_shape (hAt h3)).1
    · trivial
  have hwrec : V5.Progress.WarpRec (thread Q L) X (warpKey L) := by
    refine ⟨fun c n =>
      (collAt (scheduleV Q L) X (warpKey L) (CollAt Q L) (collS Q L) c n).2, hfull, ?_⟩
    intro h k e d hh hσh he hc
    have hpos : CollPos (scheduleV Q L) X (CollAt Q L) h k d :=
      ⟨hσh, .inl ⟨e, he, hc⟩⟩
    dsimp only
    rw [hF hh hpos]
    have hu : ∀ f, e.kind ≠ .ub f := fun f hf => by
      obtain ⟨pc, kd⟩ := e
      simp only at hf
      subst hf
      simp [V5.Progress.isWarpColl] at hc
    obtain ⟨t, ins, o, -, -, hins, hfi⟩ := Frame5.fired_siteU (C := thread Q L) hC hX he hσh hu
    obtain ⟨s, hs, hk⟩ := fires_shape hfi hc
    rcases ((collS_shape (hAt hpos)).2 t ins hins).2 with ⟨f, h'⟩ | h'
    · rw [h'] at hs
      cases hs
    · rw [hk, ← hs, h']
  obtain ⟨tg, hrg⟩ := V5.Frame.run_some hX hub hpd
  have hle : ∀ h, SameWarp L g h →
      (X.tr h).countP V5.Progress.isWarpColl ≤ (X.tr g).countP V5.Progress.isWarpColl := by
    intro h hsw
    refine Nat.le_of_not_lt fun hlt => V5.Progress.no_ahead no_voteMode
      (fun hsw => warpKey_eq hsw) hX hC ht hub hwrec hg hsw hrg ?_
    exact hlt
  have hσF := hσ
  -- a lane of the warp with no more collectives has not exited
  have hnoExit : ∀ h, SameWarp L g h →
      (X.tr h).countP V5.Progress.isWarpColl ≤ (X.tr g).countP V5.Progress.isWarpColl →
      V5.Frame.Pending L X h := by
    intro h hsw hle'
    refine ⟨hsw.1.2.1, hcl h, fun pc hl => ?_⟩
    have hex := V5.Progress.exit_get hl
    obtain ⟨dx, hdx⟩ := V5.Frame.state_of_noUb hC hX ht hub hex
    have h1 := (hpairs hsw).exit hσF hat hdx hex
    have h3 : ((X.tr h).take ((X.tr h).length - 1)).countP V5.Progress.isWarpColl ≤
        (X.tr h).countP V5.Progress.isWarpColl := (List.take_sublist _ _).countP_le
    omega
  by_cases hall : ∀ h, SameWarp L g h →
      (X.tr h).countP V5.Progress.isWarpColl = (X.tr g).countP V5.Progress.isWarpColl ∧
      ∃ dh, V5.Frame.stateAt (thread Q L) X h (X.tr h).length = some (some dh) ∧ CollAt Q L h dh
  · -- every lane at the collective
    by_cases hext : ∃ Y, Consistent L kernel Assumptions.all m Y ∧ X.le Y ∧ X.size L < Y.size L
    · exact .inl hext
    have hrels : ∀ h, SameWarp L g h → Step.Released L X h := fun h hsw => by
      obtain ⟨hn, dh, hσh, hkh⟩ := hall h hsw
      exact ((hpairs hsw).released hσF hat hσh hkh hn hrel).resolve_right hext
    obtain ⟨⟨pc0, s0⟩, hP⟩ : ∃ P, collAt (scheduleV Q L) X (warpKey L) (CollAt Q L)
        (collS Q L) (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl) = P := ⟨_, rfl⟩
    have hfire : ∀ h, SameWarp L g h → ∃ t t1 mt, Run kernel Assumptions.all L h {} (X.tr h)
        (some t) ∧ TauTo L h t t1 ∧ out kernel Assumptions.all L h t1 = .ev mt ∧
        ((∃ f, mt = .ub f) ∨ (t1.pc = pc0 ∧ V5.Progress.tmplShape mt = some s0)) := by
      intro h hsw
      obtain ⟨hn, dh, hσh, hkh⟩ := hall h hsw
      have hh := hsw.1.2.1
      obtain ⟨t, hr⟩ := V5.Frame.run_some hX hub (hnoExit h hsw (hle h hsw))
      rcases V5.Frame.end_at_or_dead hC hh hr hσh with
        ⟨t1, ins, hτ, hat', -, hins, hout⟩ | ⟨u, f, hτ, ho⟩
      case inr => exact ⟨t, u, _, hr, hτ, ho, .inl ⟨f, rfl⟩⟩
      have hpos : CollPos (scheduleV Q L) X (CollAt Q L) h (X.tr h).length dh :=
        ⟨hσh, .inr ⟨rfl, hkh⟩⟩
      have e := hF hh hpos
      rw [List.take_length, hn, ← warpKey_eq hsw, hP] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine ⟨t, t1, _, hr, hτ, hout, ?_⟩
      rcases ((collS_shape hkh).2 t1 ins hins).2 with h' | h'
      · exact .inl h'
      · exact .inr ⟨((thread Q L h).atD_pc hat').trans e1.symm,
          h'.trans (congrArg some e2.symm)⟩
    by_cases hubl : ∃ h, SameWarp L g h ∧ ∃ t t1 f, Run kernel Assumptions.all L h {} (X.tr h)
        (some t) ∧ TauTo L h t t1 ∧ out kernel Assumptions.all L h t1 = .ev (.ub f)
    · obtain ⟨h, hsw, t, t1, f, hr, hτ, hout⟩ := hubl
      exact .inl (hubx hsw.1.2.1 (hrels h hsw) hr hτ hout)
    · push Not at hubl
      have hs0 : s0.Full := by
        have := hfull (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl)
        rw [hP] at this
        exact this
      refine .inl (V5.Progress.coll_batch hX (by rw [hp.block]) hg (pc := pc0) (s := s0)
        hs0 (fun h hsw => ?_) (fun h _ => .inr (hlaunch h)) happ hrels)
      obtain ⟨t, t1, mt, hr, hτ, hout, hm⟩ := hfire h hsw
      rcases hm with ⟨f, rfl⟩ | ⟨hpc, hsh⟩
      · exact (hubl h hsw t t1 f hr hτ hout).elim
      · exact ⟨t, t1, mt, hr, hτ, hout, hpc, hsh⟩
  · -- a lane not at the collective is earlier
    push Not at hall
    obtain ⟨h, hsw, hnot⟩ := hall
    have hph := hnoExit h hsw (hle h hsw)
    by_cases hnone : V5.Frame.stateAt (thread Q L) X h (X.tr h).length = none
    · obtain ⟨t, hr⟩ := V5.Frame.run_some hX hub hph
      obtain ⟨t1, f, hτ, hout⟩ := V5.Frame.end_dead hC hph.1 hr hnone
      exact .inl (hubx hph.1 ((hpairs ⟨⟨hph.1, hph.1, rfl⟩, rfl⟩).dead hph hnone)
        hr hτ hout)
    have hlag := (hpairs hsw).lag hσF hat (hle h hsw)
      (fun ⟨hn, dh, hσh, hkh⟩ => hnot hn dh hσh hkh)
      (fun e => hnone e)
    have htime : V5.Progress.threadTime (scheduleV Q L) X h <
        V5.Progress.threadTime (scheduleV Q L) X g := by
      have := V5.Progress.threadTime_of (M := scheduleV Q L) (g := g) hσF
      omega
    refine .inr ⟨X, .thread h, hc.max, hph, ?_⟩
    rw [V5.Progress.rank_released hrel]
    exact V5.Progress.rank_lt_of_time_lt htime

end PTX.Kernels.InklingRelDecode.Proof

end
end
