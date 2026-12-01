-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.StepsPolls
import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsCorrMma
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsMmaCover
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsPollColl
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsRoles
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsSoftRegs
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsStoreCorr
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsWarps
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Lemmas.Tensor.TensorMulticast

public section

-- (merged from Ref.FactsCollLast)
/-! # `WarpCollFacts.last`

The `n`-th warp collective of a lane of warp `key` is at time `S key n` of the schedule
(`Cross.WarpSched`), so at the position `collPc (Work.n L) (S key n)` (`state_pc`). Its last
event is fired from the state before it, and never blocks unless that state's kind is blocking
(`fires_unblocking`); a machine steps from a blocking kind to a warp collective only in two
places (`pred_blocking`), each recognized from the warp and the time:

* the loader's first broadcast, the only loader warp collective at time `base`
  (`loader_base`), follows its `setmaxnreg`, the thread's first request with its warp's position
  and operands (`reg_request`);
* a softmax warp barrier, at the position of a warp barrier, follows the tile's second
  `tcgen05.wait::st` (`soft_pred`), a warp-collective `tcgen05` event other than a paired Tensor
  Memory operation. Before the barrier of tile `τ` of item `i` the thread has made
  `14 (n i + τ + 1)` warp-collective `tcgen05` events (`Softmax.Counts.tcColl`), so the
  `tcgen05.wait::st` is the one of ordinal `14 (n i + τ) + 13`; the barrier's time is in global
  slot `i (n + 1) + τ`, from which `tcOrd` computes that ordinal.

Every other last event never blocks. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow Cross Sched Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Sched

/-- The position of a softmax warp barrier. -/
@[expose] def WarpBarPc (pc : Nat) : Prop :=
  pc = (Softmax.Site.warpBar false).pc ∨ pc = (Softmax.Site.warpBar true).pc

instance (pc : Nat) : Decidable (WarpBarPc pc) := by unfold WarpBarPc; infer_instance

/-- The ordinal of the `tcgen05.wait::st` before the softmax warp barrier at time `τ`. -/
@[expose] def tcOrd (n τ : Nat) : Nat :=
  14 * ((τ - base) / span - (τ - base) / span / (n + 1)) + 13

theorem tcOrd_at {n i s o : Nat} (hs : s ≤ n) (ho : o < span) :
    tcOrd n (slotTime n i s o) = 14 * (n * i + s) + 13 := by
  have h : slotTime n i s o - base = o + span * (i * (n + 1) + s) := by
    unfold slotTime gslot; omega
  have h1 : (o + span * (i * (n + 1) + s)) / span = i * (n + 1) + s := by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ho, Nat.zero_add]
  have h2 : (i * (n + 1) + s) / (n + 1) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n),
      Nat.div_eq_of_lt (Nat.lt_succ_of_le hs), Nat.zero_add]
  simp only [tcOrd, h, h1, h2]
  have : i * (n + 1) + s - i = n * i + s := by
    rw [Nat.mul_succ, Nat.mul_comm]; omega
  rw [this]

/-- No prologue or softmax warp collective but a warp barrier is at a warp barrier's
position. -/
theorem warpBar_of_pc {g : Nat} {d : ThreadD} (hk : nextKind d = .warp)
    (hw : (∃ p, d = .inl p) ∨ ∃ s, d = .inr (.softmax s))
    (hp : WarpBarPc ((code L g).pc d)) : ∃ s lp, d = .inr (.softmax s) ∧ s.site = .warpBar lp := by
  have he : ∀ e : Fin 14, ¬ WarpBarPc (Prologue.Site.elect e).pc := by decide +kernel
  rcases hw with ⟨⟨site⟩, rfl⟩ | ⟨s, rfl⟩
  · exfalso
    have hp' : WarpBarPc site.pc := hp
    cases site <;> simp only [nextKind, prologueKind, reduceCtorEq] at hk
    all_goals first | exact he _ hp' | exact absurd hp' (by decide +kernel)
  · refine ⟨s, ?_⟩
    have hp' : WarpBarPc s.site.pc := hp
    obtain ⟨site, i, t, w, m, l⟩ := s
    cases site <;> simp only [nextKind, softmaxKind, reduceCtorEq] at hk
    · exact ⟨_, rfl, rfl⟩
    · rename_i lp
      exfalso
      cases lp <;> exact absurd (show WarpBarPc (Softmax.Site.el _).pc from hp') (by decide +kernel)

end Sched

/-- **`WarpCollFacts.last`.** -/
theorem WarpCollFacts_last (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L) {S : Nat × Nat → Nat → Nat}
    (hs : WarpSched L X S) :
    ∃ R : Nat × Nat → Nat → Option ((Nat × Bool × Nat) ⊕ Nat),
      ∀ {g : Nat} {d : ThreadD}, g < L.threads → St L X g (X.tr g).length = some (some d) →
        nextKind d = .warp →
        match R (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl) with
        | none => ∀ q, X.get (g, (X.tr g).length - 1) = some q → V5.Progress.Unblocking q.kind
        | some (.inl (pc, inc, n)) => ∃ inst,
          X.get (g, (X.tr g).length - 1) = some ⟨pc, .setMaxReg inc n inst⟩ ∧
            SetMaxNReg.ordinal X (g, (X.tr g).length - 1) = 0
        | some (.inr k) => X.TcK (g, (X.tr g).length - 1) k ∧
          ∀ pc grp dst act, X.get (g, (X.tr g).length - 1) ≠
            some ⟨pc, .tc (.resource grp dst act)⟩ := by
  refine ⟨fun key n => if key.2 = 14 ∧ S key n = base then
      some (.inl (Safety.regPc key.2, (Safety.regOf key.2).1, (Safety.regOf key.2).2))
    else if key.2 < 8 ∧ WarpBarPc (collPc (Work.n L) (S key n)) then
      some (.inr (tcOrd (Work.n L) (S key n)))
    else none, ?_⟩
  intro g d hg hσ hk
  have hτ := hs.endAt hg hσ hk
  obtain ⟨hJ, hinv, hw⟩ := state_facts hpre hX ht hok hg le_rfl hσ
  have hpc : (code L g).pc d = collPc (Work.n L) (S (warpKey L g) ((X.tr g).countP
      V5.Progress.isWarpColl)) :=
    by rw [state_pc hinv hk, hτ]
  have hkey : (warpKey L g).2 = warpOf L g := rfl
  -- a state other than the first has a last event, fired from the state before it
  have hlen : (∀ p, d ≠ .inl p) → 0 < (X.tr g).length := by
    intro hd
    by_contra h0
    have h0' : (X.tr g).length = 0 := by omega
    have := V5.Frame.stateAt_zero (C := code L) (X := X) (g := g)
    rw [← h0'] at this
    change St L X g _ = _ at this
    rw [hσ] at this
    exact hd _ (Option.some.inj (Option.some.inj this))
  have hstep : (hl : 0 < (X.tr g).length) → ∃ d0 t ins u, (code L g).AtD d0 t ∧
      (code L g).inv d0 ∧ kernel.code[(code L g).pc d0]? = some ins ∧
      Fires ((code L g).pc d0) (eventTmpl asms L g t ins.op) (X.tr g)[(X.tr g).length - 1]
        (some u) ∧ (code L g).next d0 (X.tr g)[(X.tr g).length - 1] = some (some d) ∧
      X.get (g, (X.tr g).length - 1) = some (X.tr g)[(X.tr g).length - 1] ∧
      St L X g ((X.tr g).length - 1) = some (some d0) := by
    intro hl
    obtain ⟨d0, hσ0⟩ := V5.Frame.stateAt_live (C := code L) ht hg hσ (Nat.sub_le _ 1)
    obtain ⟨t, ins, u, h⟩ := last_step hpre hX hok hg hσ hl hσ0
    exact ⟨d0, t, ins, u, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
      List.getElem?_eq_getElem (show (X.tr g).length - 1 < (X.tr g).length by omega), hσ0⟩
  by_cases hA : warpOf L g = 14 ∧ S (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl) = base
  · simp only [hkey, hA, and_self, ↓reduceIte]
    -- the state is the loader's first broadcast
    obtain ⟨l, rfl, hh, hi0⟩ : ∃ l, d = .inr (.loader l) ∧ l.site = .head ∧ l.i = 0 := by
      rcases role_cases hw with ⟨⟨p⟩, rfl⟩ | ⟨h15, -⟩ | ⟨-, l, rfl⟩ | ⟨h12, -⟩ | ⟨h13, -⟩ |
          ⟨h8, -⟩ | ⟨h8, h12, -⟩
      · have := Progress.Time.prologue_lt_reg p
        simp only [stateTime] at hτ
        rw [hA.2] at hτ
        simp only [regT, base] at this hτ
        omega
      · omega
      · exact ⟨l, rfl, Sched.loader_base hk (hτ.trans hA.2)⟩
      all_goals omega
    obtain ⟨d0, t, ins, u, hat, hinv0, hc0, hf, hn, hget, -⟩ := hstep (hlen (by simp))
    -- the state before is the loader's request
    have hreg : nextKind d0 = .reg := by
      rcases d0 with p | r
      · obtain ⟨p', hp'⟩ := Sched.pro_succ hn hk
        cases hp'
      obtain ⟨r', hr', hkr⟩ := code_next_inr hn
      cases r <;> cases r' <;> simp only [Role.kind, reduceCtorEq] at hkr <;>
        simp only [Sum.inr.injEq, reduceCtorEq] at hr'
      rename_i l0 l1
      simp only [Role.loader.injEq] at hr'
      subst hr'
      have hm := next_role (fun _ _ h => by cases h; rfl) hn
      simp [nextKind, Sched.loader_head_pred hm hh hi0, loaderKind]
    rcases tmpl_kind hat hc0 with ⟨f, hub⟩ | hm
    · exact absurd hub (hok g hg d0 t ins hat hinv0 hc0 f)
    rw [hreg] at hm
    obtain ⟨inc, n, t', hm⟩ := hm
    rw [hm] at hf
    obtain ⟨inst, he, -⟩ := hf
    rw [he] at hget
    obtain ⟨h0, hp, hrn⟩ := reg_request hpre hX ht hg hget
    refine ⟨inst, ?_, h0⟩
    rw [hA.1] at hp hrn
    rw [hget, hp, ← hrn]
  by_cases hB : warpOf L g < 8 ∧
      WarpBarPc (collPc (Work.n L) (S (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl)))
  · simp only [hkey, hA, hB, and_self, ↓reduceIte]
    -- the state is a softmax warp barrier
    obtain ⟨sd, lp, rfl, hsite⟩ := warpBar_of_pc hk (by
      rcases role_cases hw with ⟨p, rfl⟩ | ⟨h15, -⟩ | ⟨h14, -⟩ | ⟨h12, -⟩ | ⟨h13, -⟩ |
          ⟨-, s, rfl⟩ | ⟨h8, h12, -⟩
      · exact .inl ⟨p, rfl⟩
      · omega
      · omega
      · omega
      · omega
      · exact .inr ⟨s, rfl⟩
      · omega) (by rw [hpc]; exact hB.2)
    have hl := hlen (by simp)
    obtain ⟨d0, t, ins, u, hat, hinv0, hc0, hf, hn, hget, hσ0⟩ := hstep hl
    -- the state before is the tile's second `tcgen05.wait::st`
    have hwait : nextKind d0 = .tcStore := by
      rcases d0 with p | r
      · obtain ⟨p', hp'⟩ := Sched.pro_succ hn hk
        cases hp'
      obtain ⟨r', hr', hkr⟩ := code_next_inr hn
      cases r <;> cases r' <;> simp only [Role.kind, reduceCtorEq] at hkr <;>
        simp only [Sum.inr.injEq, reduceCtorEq] at hr'
      rename_i s0 s1
      simp only [Role.softmax.injEq] at hr'
      subst hr'
      have hm := next_role (fun _ _ h => by cases h; rfl) hn
      obtain ⟨lp', h0, -⟩ := Sched.soft_pred hm hk (.inr ⟨lp, hsite⟩)
      simp [nextKind, h0, softmaxKind]
    have hfk := fired_kind hpre hX hok hg hσ0 hget
    rw [hwait] at hfk
    have htc : isTcColl (X.tr g)[(X.tr g).length - 1] = true := by
      rw [hfk.2.1]; rfl
    have hnot : Tmem.Pair.isTmemOp (X.tr g)[(X.tr g).length - 1] = false := by
      rw [hfk.2.2.1]; rfl
    refine ⟨⟨⟨_, hget, htc⟩, ?_⟩, fun pc grp dst act he => ?_⟩
    · -- the ordinal, from the softmax counts at the barrier
      have hc : (X.tr g).countP isTcColl =
          ((X.tr g).take ((X.tr g).length - 1)).countP isTcColl + 1 := by
        have hsp := V5.Progress.split_last (X := X) (g := g) hl
        conv_lhs => rw [hsp]
        rw [List.countP_append]
        simp [htc]
      have hcnt : (X.tr g).countP isTcColl = 14 * Softmax.trips L * sd.i + Softmax.tcPos sd := by
        have h := hJ
        rw [List.take_length] at h
        exact h.tcColl
      have hi : Softmax.Inv L g sd := hinv
      have hst : Softmax.stOf L g < 2 := by
        have := hi.warp; simp only [Softmax.stOf]; omega
      obtain ⟨site, i, tt, w, m, l⟩ := sd
      simp only at hsite
      subst hsite
      have hτ' := hτ
      simp only [stateTime, Progress.Time.softmax] at hτ'
      rw [← hτ']
      have hN : Softmax.trips L = Work.n L := rfl
      cases lp
      · simp only [softSlot, Bool.false_eq_true, ↓reduceIte] at hτ' ⊢
        rw [tcOrd_at (Nat.zero_le _) (by simp only [bandS, span]; omega)]
        simp only [Softmax.tcPos, Softmax.ldPos, Softmax.wlPos, Softmax.stPos, Softmax.waitPos,
          Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.inTrip] at hcnt
        simp at hcnt
        rw [hN, Nat.mul_assoc] at hcnt
        omega
      · have htr := hi.trip rfl
        simp only at htr
        simp only [softSlot, ↓reduceIte] at hτ' ⊢
        rw [tcOrd_at (by rw [← hN]; omega) (by simp only [bandS, span]; omega)]
        simp only [Softmax.tcPos, Softmax.ldPos, Softmax.wlPos, Softmax.stPos, Softmax.waitPos,
          Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.inTrip] at hcnt
        simp at hcnt
        rw [hN, Nat.mul_assoc] at hcnt
        omega
    · rw [hget] at he
      rw [Option.some.inj he] at hnot
      cases hnot
  · simp only [hkey, hA, hB, ↓reduceIte]
    intro q hq
    have hl : 0 < (X.tr g).length := by
      rcases Nat.eq_zero_or_pos (X.tr g).length with h0 | h0
      · have : X.tr g = [] := List.length_eq_zero_iff.mp h0
        simp [Execution.get, this] at hq
      · exact h0
    obtain ⟨d0, hσ0⟩ := V5.Frame.stateAt_live (C := code L) ht hg hσ (Nat.sub_le _ 1)
    obtain ⟨t, ins, u, hat, hinv0, hc0, hf, hn⟩ := last_step hpre hX hok hg hσ hl hσ0
    have hget : X.get (g, (X.tr g).length - 1) = some (X.tr g)[(X.tr g).length - 1] :=
      List.getElem?_eq_getElem (show (X.tr g).length - 1 < (X.tr g).length by omega)
    rw [hget] at hq
    obtain rfl := Option.some.inj hq
    by_cases hb : Sched.Blocking (nextKind d0)
    · exfalso
      rcases pred_blocking hn hk hb with ⟨l, rfl, hh, hi0⟩ | ⟨sd, lp, rfl, hsite⟩
      · have hw14 : warpOf L g = 14 := by
          have := hw _ rfl
          simpa [Role.kind, RoleKind.Warp] using this
        refine hA ⟨hw14, ?_⟩
        rw [← hτ]
        obtain ⟨site, i, t, s, ph, qp⟩ := l
        simp only at hh hi0
        subst hh hi0
        simp [stateTime, Progress.Time.loader, loaderUse, slotTime, gslot]
      · have hw8 : warpOf L g < 8 := by
          have := hw _ rfl
          simpa [Role.kind, RoleKind.Warp] using this
        refine hB ⟨hw8, ?_⟩
        rw [← hpc]
        change WarpBarPc sd.site.pc
        rw [hsite]
        cases lp
        · exact .inl rfl
        · exact .inr rfl
    rcases tmpl_kind hat hc0 with ⟨f, hub⟩ | hm
    · exact absurd hub (hok g hg d0 t ins hat hinv0 hc0 f)
    exact fires_unblocking hm hf hb

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsCollShape)
/-! # `WarpCollFacts.shape`

The `n`-th warp collective of a lane of warp `key` is at time `S key n` of the warp collectives'
schedule (`Cross.WarpSched`: its `atEv` clause for a collective of the trace, its `endAt`
clause for the state at the trace's end). Its position is the position of that time
(`state_pc`, `collPc`), and its static part is that position's (`fired_shape`, `out_shape`,
`pcShape`), whose masks are full (`pcShape_full`). So `F key n` is the position of the time
`S key n` with the static part of that position. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow Cross Sched PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **`WarpCollFacts.shape`.** -/
theorem WarpCollFacts_shape (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L) {S : Nat × Nat → Nat → Nat}
    (hs : WarpSched L X S) :
    ∃ F : Nat × Nat → Nat → Nat × V5.Progress.CollShape,
      (∀ key n, (F key n).2.Full) ∧
      (∀ {g k : Nat} {e : Event} {d : ThreadD}, g < L.threads → St L X g k = some (some d) →
        X.get (g, k) = some e → V5.Progress.isWarpColl e = true →
        V5.Progress.kindShape e.kind = some (F (warpKey L g) (((X.tr g).take k).countP
            V5.Progress.isWarpColl)).2) ∧
      (∀ {g : Nat} {d : ThreadD} {t : TState} {m : Tmpl}, g < L.threads →
        St L X g (X.tr g).length = some (some d) → nextKind d = .warp → (code L g).AtD d t →
        out kernel asms L g t = .ev m → (∃ f, m = .ub f) ∨
          (t.pc = (F (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl)).1 ∧
            V5.Progress.tmplShape m = some
                (F (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl)).2 ) ) := by
  refine ⟨fun key n => (collPc (Work.n L) (S key n), pcShape (collPc (Work.n L) (S key n))),
    fun _ _ => pcShape_full _, ?_, ?_⟩
  · intro g k e d hg hσ he hw
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨hkw, hsh⟩ := fired_shape hpre hX hok hg hσ he hw
    obtain ⟨-, hinv, -⟩ := state_facts hpre hX ht hok hg hk.le hσ
    rw [hsh, state_pc hinv hkw,
      show stateTime L g d = _ from hs.sched.atEv hg trivial hσ he hw]
  · intro g d t m hg hσ hk hat hout
    rcases out_shape hat hk hout with hub | ⟨hpc, hsh⟩
    · exact .inl hub
    obtain ⟨-, hinv, -⟩ := state_facts hpre hX ht hok hg le_rfl hσ
    have hp : t.pc = collPc (Work.n L)
        (S (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl)) := by
      rw [hpc, state_pc hinv hk, hs.endAt hg hσ hk]
    exact .inr ⟨hp, by rw [hsh, hp]⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsLagsOutput)
/-! # Producer lag at the output polls (`StagedPollFacts.lag`, `FreePollFacts.lag`)

**Staged.** A store lane at `wait st` of item `i` has made `i` successful polls of the staged
barrier (`Store.Counts.staged`). A correction thread of its CTA with at most `i` staged arrivals
of the stage (`Correction.Counts.staged`: `i' + stagedPos`) is in an item before `i`, or in item
`i` no later than its `staged st` site (`corr_staged_le`, offset `+176` of band C `st` in slot
`n`); the store lane's poll is in band ST of that slot.

**Free.** A correction thread at `fWait st` of item `i` has made `i` successful polls of the
free barrier, at the tail's `tailWait` `T` (`Correction.Counts.oFree`). A store lane of its CTA
with fewer free arrivals of the stage (`Store.Counts.freed`: `done + before`) is no later than
its `free st` site of item `i - 1` (`store_free_le`), in slot `n` of an earlier item than the
poll. Neither producer is at its exit, which comes after all its arrivals. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow Progress PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Lag

/-- Two threads of one CTA have the cluster's items. -/
theorem T_eq_of_cta {y g : Nat} (h : ctaOf L y = ctaOf L g) : Work.T L y = Work.T L g := by
  simp only [Work.T, Work.cid, clusterOf]
  rw [h]

/-- **A store state with fewer free arrivals of stage `st` than `i ≤ T`** is no later than its
`free st` site of item `i - 1`, and not at its exit. -/
theorem store_free_le {y : Nat} {d : Store.D} {st : Fin 2} {i : Nat} (hi : i ≤ Work.T L y)
    (hc : Store.done L y d + Store.before (.free st) d < i) :
    Time.store (Work.n L) (Work.T L y) d ≤
      Time.storeAt (Work.n L) (i - 1) (18 + 4 * st.val) ∧ d.site ≠ .exit := by
  obtain ⟨site, di⟩ := d
  rcases site with _ | st' | ⟨st', hh⟩ | st' | st' | st' | _
  all_goals (try rcases Store.fin2_cases st' with rfl | rfl)
  all_goals (try rcases Store.fin2_cases hh with rfl | rfl)
  all_goals rcases Store.fin2_cases st with rfl | rfl
  all_goals first
    | (exfalso
       simp [Store.done, Store.before, Store.Site.pos] at hc
       omega)
    | (refine ⟨?_, by simp⟩
       simp only [Store.done, Store.before, Store.Site.pos, Time.store, Time.storeAt,
        Fin.val_zero, Fin.val_one, Fin.isValue, reduceCtorEq, Nat.reduceLT, ite_true,
        ite_false] at hc ⊢
       refine slotTime_le le_rfl ?_ ?_ <;>
         (try simp only [Time.bandST, Time.span, true_and]) <;> omega)
    | (refine ⟨fixed_le_slotTime ?_, ?_⟩ <;> simp [Time.store, Time.regT, Time.base])

/-- **A correction state with at most `i` staged arrivals of stage `st`**, `i` an item of the
cluster, is no later than its `staged st` site of item `i`, and not at its exit. -/
theorem corr_staged_le {y : Nat} {c : Correction.D} (hinv : Correction.Inv L y c) {st : Fin 2}
    {i : Nat} (hi : i < Correction.items L y) (hn1 : 1 ≤ Work.n L)
    (hc : c.i + Correction.stagedPos st.val c < i + 1) :
    Time.correction (Work.n L) (Work.T L y) c ≤
      Time.slotTime (Work.n L) i (Work.n L) (Time.bandC st.val + 176) ∧ c.site ≠ .exit := by
  have hn : Correction.trips L = Work.n L := rfl
  obtain ⟨site, ci, ct, aw, a⟩ := c
  have htrip := hinv.trip
  have htail := hinv.tail
  simp only at htrip htail hc ⊢
  rw [hn] at htrip
  rcases site with _ | _ | st' | ⟨st', gen⟩ | a | st' | st' | ⟨st', j⟩ | ⟨st', j⟩ | ⟨st', j⟩ |
    st' | ⟨st', fin⟩ | st' | st' | st' | ⟨st', j⟩ | ⟨st', j⟩ | ⟨st', j, hh, el⟩ | st' | st' | _ |
    _ | _
  all_goals (try rcases Store.fin2_cases st' with rfl | rfl)
  all_goals rcases Store.fin2_cases st with rfl | rfl
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals (try rcases fin6_cases a with rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals (try have := j.isLt)
  all_goals (try have := hh.isLt)
  all_goals (try have := el.isLt)
  all_goals first
    | (simp [Correction.Site.inItem] at htail
       simp only [Correction.stagedPos] at hc
       omega)
    | (refine ⟨?_, by simp⟩
       simp only [Correction.Site.inTrip, Correction.stagedPos, Time.correction, Fin.val_zero,
         Fin.val_one, Fin.isValue, Bool.false_eq_true, ↓reduceIte,
         forall_const] at htrip hc ⊢
       refine slotTime_le ?_ ?_ ?_ <;>
         (try simp only [Time.bandC, Time.span, true_and]) <;> omega)
    | (refine ⟨fixed_le_slotTime ?_, ?_⟩ <;>
        simp [Time.correction, Time.base, Time.regT, Time.bar0T, Time.freeT])

/-- The KV tiles of an item: at least one. -/
theorem n_pos {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0) : 1 ≤ Work.n L :=
  trips_pos hpre

end Lag

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

open Lag in
/-- **The field `StagedPollFacts.lag`**. -/
theorem StagedPollFacts_lag :
    ∀ {g y : Nat} {d : Store.D} {st : Fin 2}, g < L.threads → y < L.threads →
    ctaOf L y = ctaOf L g → 8 ≤ warpOf L y → warpOf L y < 12 →
    St L X g (X.tr g).length = some (some (.inr (.store d))) → d.site = .wait st →
    arrivals (stagedBar L (ctaOf L g) st) (X.tr y) ≤ okPolls (stagedBar L (ctaOf L g) st) (X.tr g) →
      Lags L X y g (.inr (.store d)) := by
  intro g y d st hg hy hcta hw1 hw2 hσ hs hle hub
  obtain ⟨hJ, hinv⟩ := end_state hpre hX ht hub hg hσ
  change Store.Counts L g d (X.tr g) at hJ
  change d.site = .setMaxReg ∨ Store.Inv L g d at hinv
  have hi : d.i < Work.T L g :=
    (hinv.resolve_left (by rw [hs]; simp)) (by rw [hs]; simp)
  have hp := hJ.staged st
  have hloc : stagedBar L (ctaOf L g) st = Store.stagedAt L g st := by
    simp [stagedBar, Store.stagedAt, ctaOf, Nat.add_assoc]
  have hdone : Store.done L g d + Store.before (.wait st) d = d.i := by
    obtain ⟨site, i⟩ := d
    simp only at hs
    subst hs
    rcases Store.fin2_cases st with rfl | rfl <;> simp [Store.done, Store.before, Store.Site.pos]
  rw [← hloc, hdone] at hp
  have hT := T_eq_of_cta hcta
  refine lags_corr hpre hX ht hub hy ⟨hw1, hw2⟩ (arrivesOn (stagedBar L (ctaOf L g) st))
    (d.i + 1) (Time.slotTime (Work.n L) d.i (Work.n L) (Time.bandC st.val + 176))
    (fixed_le_slotTime (by decide)) (fun c es _ hJc hinvc hcnt => ?_) ?_ ?_
  · have h := hJc.staged st.val st.isLt
    have hl : Correction.ownLoc L y (256 + 8 * st.val) = stagedBar L (ctaOf L g) st := by
      simp [Correction.ownLoc, stagedBar, hcta, Correction.sb]
    rw [hl] at h
    change (es.countP (arrivesOn _)) = _ at h
    exact corr_staged_le hinvc (by rw [Correction.items_eq, hT]; exact hi) (n_pos hpre)
      (by omega)
  · change arrivals _ _ ≤ _ at hle
    unfold arrivals at hle
    omega
  · show _ < Time.store (Work.n L) (Work.T L g) d
    obtain ⟨site, i⟩ := d
    simp only at hs hi ⊢
    subst hs
    refine slotTime_lt le_rfl ?_ ?_ <;> rcases Store.fin2_cases st with rfl | rfl <;>
      simp [Time.bandC, Time.span, Time.bandST]

open Lag in
/-- **The field `FreePollFacts.lag`**. -/
theorem FreePollFacts_lag :
    ∀ {g y : Nat} {d : Correction.D} {st : Fin 2}, g < L.threads → y < L.threads →
    ctaOf L y = ctaOf L g → warpOf L y = 13 →
    St L X g (X.tr g).length = some (some (.inr (.corr d))) → FreeSite d.site st →
    arrivals (freeBar L (ctaOf L g) st) (X.tr y) + 1 ≤ okPolls (freeBar L (ctaOf L g) st) (X.tr g) →
      Lags L X y g (.inr (.corr d)) := by
  intro g y d st hg hy hcta hw hσ hs hle hub
  obtain ⟨hJ, hinv⟩ := end_state hpre hX ht hub hg hσ
  change Correction.Counts L g d (X.tr g) at hJ
  change Correction.Inv L g d at hinv
  have hp := hJ.oFree st.val st.isLt
  have hloc : Correction.ownLoc L g (272 + 8 * st.val) = freeBar L (ctaOf L g) st := by
    simp [Correction.ownLoc, freeBar, Correction.sb]
  rw [hloc] at hp
  have hT := T_eq_of_cta hcta
  -- the waiter's item: `i < T` at `fWait`, `T` at the tail; its successful polls are `i`
  have hfp : Correction.fPos st.val d = 0 := by
    rcases hs with hs | ⟨hs, rfl⟩ <;> rw [Correction.fPos, hs]
    rcases Store.fin2_cases st with rfl | rfl <;> rfl
  have hiT : d.i ≤ Work.T L g := by
    rcases hs with hs | ⟨hs, -⟩
    · exact (hinv.item (by rw [hs]; rfl)).le
    · exact (hinv.tail (by rw [hs]; rfl) (by rw [hs]; simp) (by rw [hs]; simp)
        (fun _ => by rw [hs]; simp)).le
  rw [hfp, Nat.add_zero] at hp
  refine lags_store hpre hX ht hub hy hw (arrivesOn (freeBar L (ctaOf L g) st)) d.i
    (Time.storeAt (Work.n L) (d.i - 1) (18 + 4 * st.val)) (fixed_le_slotTime (by decide))
    (fun c es _ hJc _ hcnt => ?_) ?_ ?_
  · have h := hJc.freed st
    have hl : Store.freeAt L y st = freeBar L (ctaOf L g) st := by
      have hc' : y / L.block = ctaOf L g := hcta
      simp [Store.freeAt, freeBar, hc', Nat.add_assoc]
    rw [hl] at h
    change (es.countP (arrivesOn _)) = _ at h
    exact store_free_le (by rw [hT]; exact hiT) (by omega)
  · change arrivals _ _ + 1 ≤ _ at hle
    unfold arrivals at hle
    change okPolls _ _ = _ at hp
    omega
  · have h1 : 1 ≤ d.i := by
      change arrivals _ _ + 1 ≤ _ at hle
      omega
    show _ < Time.correction (Work.n L) (Work.T L g) d
    unfold Time.storeAt
    obtain ⟨site, i, t, aw, a⟩ := d
    simp only at hs h1 hiT ⊢
    rcases hs with hs | ⟨hs, rfl⟩ <;> subst hs
    · have hi : i < Work.T L g := hinv.item rfl
      refine slotTime_lt le_rfl ?_ (.inl (by dsimp only; omega))
      rcases Store.fin2_cases st with rfl | rfl <;> simp [Time.bandST, Time.span]
    · have hi : i = Work.T L g := hinv.tail rfl (by simp) (by simp) (fun _ => by simp)
      subst hi
      exact slotTime_lt le_rfl (by simp [Time.bandST, Time.span]) (.inl (by omega))

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsLagsCredit)
/-! # Producer lag at the statistics credit polls (`CreditPollFacts.lag`)

A softmax thread of stage `st` at `statsW k` of item `i` has `(n + 1) i + s` successful polls of
its stage's credit barrier (`Softmax.Counts.stats`), with `s` the slot of its poll: `0`, `1`,
`t + 2` for the trip's poll, and `0` with `i = T` at the tail (`statsW 3`). Its poll is at the
start of band S `st` of slot `s` of item `i`. A correction thread of its CTA with fewer credits
of the stage (`Correction.Counts.credit`: `(n + 1) i' + creditPos`) is in an earlier item, or in
item `i` at a site with fewer than `s` credits of the stage before it (`mul_add_lt`); every such
site is before band S `st` of slot `s` (`corr_credit_lt`): a stage-0 credit of trip `t` is in
slot `t + 1`, a stage-1 credit of trip `t` in band C 0 of slot `t + 1`, the item's last credits
in slot `n`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow Progress PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Lag

/-- **A correction state with fewer credits of stage `st` than `(n + 1) i + s`** is before band
S `st` of slot `s` of item `i` (`s ≤ n`; an item of the cluster unless `s = 0`), and not at its
exit. -/
theorem corr_credit_lt {y : Nat} {c : Correction.D} (hinv : Correction.Inv L y c)
    (hn1 : 1 ≤ Work.n L) {st i s : Nat} (hst : st < 2) (hs : s ≤ Work.n L)
    (hiT : i < Correction.items L y ∨ (s = 0 ∧ i ≤ Correction.items L y))
    (hc : c.i < i ∨ c.i = i ∧ Correction.creditPos L st c < s) :
    Time.correction (Work.n L) (Work.T L y) c + 1 < Time.slotTime (Work.n L) i s (Time.bandS st) ∧
      c.site ≠ .exit := by
  have hn : Correction.trips L = Work.n L := rfl
  obtain ⟨site, ci, ct, aw, a⟩ := c
  have htrip := hinv.trip
  have htail := hinv.tail
  simp only at htrip htail hc ⊢
  rw [hn] at htrip
  have hitem := hinv.item
  simp only at hitem
  by_cases hI : site.inItem = false
  · rcases site with _ | _ | st' | ⟨st', gen⟩ | a | st' | st' | ⟨st', j⟩ | ⟨st', j⟩ | ⟨st', j⟩ |
      st' | ⟨st', fin⟩ | st' | st' | st' | ⟨st', j⟩ | ⟨st', j⟩ | ⟨st', j, hh, el⟩ | st' | st' | _ |
      _ | _ <;> simp only [Correction.Site.inItem, Bool.true_eq_false] at hI
    any_goals (rcases Store.fin2_cases st' with rfl | rfl)
    all_goals first
      | (simp [Correction.Site.inItem] at htail
         simp only [Correction.creditPos] at hc
         omega)
      | (refine ⟨lt_of_lt_of_le ?_ (fixed_le_slotTime le_rfl), ?_⟩ <;>
         simp [Time.correction, Time.base, Time.regT, Time.bar0T, Time.freeT])
  have hci := hitem (by simpa using hI)
  rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl
  all_goals
    rcases site with _ | _ | st' | ⟨st', gen⟩ | a | st' | st' | ⟨st', j⟩ | ⟨st', j⟩ | ⟨st', j⟩ |
      st' | ⟨st', fin⟩ | st' | st' | st' | ⟨st', j⟩ | ⟨st', j⟩ | ⟨st', j, hh, el⟩ | st' | st' | _ |
      _ | _
  all_goals simp only [Correction.Site.inItem, Bool.true_eq_false, not_true_eq_false] at hI
  all_goals (try rcases Store.fin2_cases st' with rfl | rfl)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals (try rcases fin6_cases a with rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals (try have := j.isLt)
  all_goals (try have := hh.isLt)
  all_goals (try have := el.isLt)
  all_goals
    refine ⟨?_, by simp⟩
    simp only [Correction.Site.inTrip, Correction.creditPos, Time.correction, Fin.val_zero,
      Fin.val_one, Fin.isValue, Bool.false_eq_true, ↓reduceIte, forall_const, hn,
      Nat.one_ne_zero] at htrip hc ⊢
    refine slotTime_lt ?_ ?_ ?_ <;>
      (try simp only [Time.bandC, Time.bandS, Time.span]) <;> omega

end Lag

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

open Lag in
/-- **The field `CreditPollFacts.lag`**. -/
theorem CreditPollFacts_lag :
    ∀ {g y : Nat} {d : Softmax.D}, g < L.threads → y < L.threads →
    ctaOf L y = ctaOf L g → 8 ≤ warpOf L y → warpOf L y < 12 →
    St L X g (X.tr g).length = some (some (.inr (.softmax d))) → (∃ k, d.site = .statsW k) →
    arrivals (statsBar L (ctaOf L g) (warpOf L g / 4)) (X.tr y) + 1 ≤
      okPolls (statsBar L (ctaOf L g) (warpOf L g / 4)) (X.tr g) →
      Lags L X y g (.inr (.softmax d)) := by
  intro g y d hg hy hcta hw1 hw2 hσ hk hle hub
  obtain ⟨hJ, hinv⟩ := end_state hpre hX ht hub hg hσ
  change Softmax.Counts L g d (X.tr g) at hJ
  change Softmax.Inv L g d at hinv
  have hst : warpOf L g / 4 < 2 := by have := hinv.warp; omega
  have hp := hJ.stats
  have hloc : Softmax.ownLoc L g (240 + 8 * Softmax.stOf L g) =
      statsBar L (ctaOf L g) (warpOf L g / 4) := by
    simp [Softmax.ownLoc, statsBar, Softmax.sb]
  rw [hloc] at hp
  have hT := T_eq_of_cta hcta
  have hn1 := n_pos hpre
  have hn : Softmax.trips L = Work.n L := rfl
  -- the waiter's item `i` and slot `s`: `(n + 1) i + s` successful polls, its poll at band S of
  -- slot `s` of item `i`
  obtain ⟨i, s, hs, hiT, hpoll, htime⟩ : ∃ i s, s ≤ Work.n L ∧
      (i < Work.T L g ∨ (s = 0 ∧ i ≤ Work.T L g)) ∧
      okPolls (statsBar L (ctaOf L g) (warpOf L g / 4)) (X.tr g) = (Work.n L + 1) * i + s ∧
      stateTime L g (.inr (.softmax d)) =
        Time.slotTime (Work.n L) i s (Time.bandS (warpOf L g / 4)) := by
    obtain ⟨k, hks⟩ := hk
    obtain ⟨site, i, t⟩ := d
    simp only at hks
    subst hks
    rw [hn] at hp
    have hitem := hinv.item
    have htail := hinv.tail
    have htrip := hinv.trip
    rw [hn] at htrip
    simp only [Softmax.Site.inItem, Softmax.Site.inTrip] at hitem htrip hp
    rcases Softmax.fin4_cases k with rfl | rfl | rfl | rfl
    · refine ⟨i, 0, Nat.zero_le _, .inl (hitem rfl), ?_, rfl⟩
      rw [hp]; simp only [Softmax.statsPos, ↓reduceIte]
    · refine ⟨i, 1, hn1, .inl (hitem rfl), ?_, rfl⟩
      rw [hp]; simp only [Softmax.statsPos, Softmax.Site.tile0, ↓reduceIte]
    · refine ⟨i, t + 2, by have := htrip rfl; omega, .inl (hitem rfl), ?_, rfl⟩
      rw [hp]; simp only [Softmax.statsPos, Softmax.Site.tile0, Bool.false_eq_true, ↓reduceIte]
      omega
    · obtain ⟨hi, -⟩ := htail (.inl rfl)
      refine ⟨i, 0, Nat.zero_le _, .inr ⟨rfl, hi.le⟩, ?_, ?_⟩
      · rw [hp]; simp only [Softmax.tailPos, Bool.false_eq_true, ↓reduceIte]
      · simp only at hi
        subst hi
        rfl
  have hW : Time.base + 2 ≤ stateTime L g (.inr (.softmax d)) := by
    rw [htime]; exact le_slotTime_of (by simp only [Time.bandS, Time.base]; omega)
  refine lags_corr hpre hX ht hub hy ⟨hw1, hw2⟩
    (arrivesOn (statsBar L (ctaOf L g) (warpOf L g / 4))) ((Work.n L + 1) * i + s)
    (stateTime L g (.inr (.softmax d)) - 2) (by omega) (fun c es _ hJc hinvc hcnt => ?_) ?_
    (by omega)
  · have h := hJc.credit (warpOf L g / 4) hst
    have hl : Correction.ownLoc L y (240 + 8 * (warpOf L g / 4)) =
        statsBar L (ctaOf L g) (warpOf L g / 4) := by
      simp [Correction.ownLoc, statsBar, hcta, Correction.sb]
    rw [hl] at h
    change (es.countP (arrivesOn _)) = _ at h
    have hlt : (Work.n L + 1) * c.i + Correction.creditPos L (warpOf L g / 4) c <
        (Work.n L + 1) * i + s := by
      have hn : Correction.trips L = Work.n L := rfl
      rw [hn] at h; rw [← h]; exact hcnt
    obtain ⟨h1, h2⟩ := corr_credit_lt hinvc hn1 hst hs
      (by rw [Correction.items_eq, hT]; exact hiT) (mul_add_lt (by omega) hlt)
    rw [htime]
    exact ⟨by omega, h2⟩
  · change arrivals _ _ + 1 ≤ _ at hle
    unfold arrivals at hle
    omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsLagsMma)
/-! # Producer lag of the MMA warp (`OFullPollFacts.lag`, `SFullPollFacts.lag`,
`HandshakePollFacts.lag`)

An MMA state of an item is in band M of a slot of its item: slot 0 before the trip loop, slot
`t + 1` in trip `t`, slot `n` after it (`mma_item`); its position in the item (`Site.ord`) is
below 100, in `[100, 200)` and from 200 on in these three parts (`region_ord`). Before the items
its time is fixed; after them (the exit stage, in the tail) the leader CTA's lane has done every
item of the cluster (`Mma.Counts.done`).

* **O full.** A correction thread at `oWait st` of item `i` has made `i` successful polls of the
  O-full object (`Correction.Counts.oFull`). A self-elected lane of the pair leader's MMA warp
  with at most `i` O-full commits of the stage (`Mma.Counts.oFull`: `i' + ofA`) is in an item no
  later than `i`, in band M, before the poll in band C of slot `n` of item `i`.
* **S full.** A softmax thread at `sW` of item `i` in slot `s` (`0`, or `t + 1` in trip `t`) has
  made `n i + s` successful polls (`Softmax.Counts.score`). A self-elected MMA lane with at most
  as many S-full commits of the stage (`n i' + sA + t'` in or after the loop) is in an earlier
  item, or in item `i` in band M of slot at most `s`: each trip's commit follows its part's
  first site (`mma_sfull_lt`).
* **Handshake.** The other CTA's MMA lane with no arrival on the waiter's handshake barrier
  (`Mma.Counts.handoff`) is before its `arrivePeer`, in an item of the cluster or the exit
  stage's first sites, before the waiter's `waitDealloc`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow Progress PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Lag

/-- Two threads of one cluster have its items. -/
theorem T_eq_of_pair (hpre : Pre P L mem0) {y g : Nat} (h : ctaOf L y / 2 = ctaOf L g / 2) :
    Work.T L y = Work.T L g := by
  simp only [Work.T, Work.cid]
  rw [clusterOf_eq hpre, clusterOf_eq hpre, h]

/-- Every election of a self-elected thread's trace prefix returned its lane. -/
theorem electLead_of_self {y : Nat} (hse : SelfElected L X y) (k : Nat) :
    ElectLead L y ((X.tr y).take k) := by
  intro e he mask inst ld hk
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (List.mem_of_mem_take he)
  obtain ⟨pc, kind⟩ := e
  simp only at hk
  subst hk
  exact hse j pc mask inst ld (by
    show (X.tr y)[j]? = _
    rw [List.getElem?_eq_getElem hj, hje])

theorem mmaOff_lt (s : Mma.Site) : Time.mmaOff s < 100 := by
  cases s with
  | qWait k => revert k; decide
  | kvWait k => revert k; decide
  | pWait k => revert k; decide
  | p2Wait k b => revert k b; decide
  | shfl k => revert k; decide
  | elM b => revert b; decide
  | mma b j => revert b j; decide
  | elC c => revert c; decide
  | commit c => revert c; decide
  | _ => decide

/-- The part of the item of an item site, and its position in the item. -/
theorem region_ord (s : Mma.Site) (h : s.phase = 1) :
    (Mma.region s = 1 ∧ 1 ≤ s.ord ∧ s.ord < 100) ∨
      (Mma.region s = 2 ∧ 100 ≤ s.ord ∧ s.ord < 200) ∨ (Mma.region s = 3 ∧ 200 ≤ s.ord) := by
  cases s with
  | qWait k => revert k; decide
  | kvWait k => revert k; decide
  | pWait k => revert k; decide
  | p2Wait k b => revert k b; decide
  | shfl k => revert k; decide
  | elM b => revert b; decide
  | mma b j => revert b j; decide
  | elC c => revert c; decide
  | commit c => revert c; decide
  | _ => simp [Mma.Site.phase] at h

/-- A site outside the items has position 0, and is one of the item sites otherwise. -/
theorem ord_of_phase (s : Mma.Site) (h : s.phase ≠ 1) : s.ord = 0 := by
  cases s <;> simp_all [Mma.Site.phase, Mma.Site.ord]

theorem itemSite_of_phase (s : Mma.Site) (h : s.phase = 1) : Mma.ItemSite s := by
  cases s <;> simp_all [Mma.Site.phase, Mma.ItemSite]

theorem phase_cases (s : Mma.Site) : s.phase = 0 ∨ s.phase = 1 ∨ s.phase = 2 := by
  cases s <;> simp [Mma.Site.phase]

/-- An MMA site before the items is at a fixed time. -/
theorem mma_fixed (n T : Nat) (c : Mma.D) (h : c.site.phase = 0) :
    Time.mma n T c ≤ Time.base := by
  obtain ⟨site, i, t, b⟩ := c
  cases site <;> simp_all [Mma.Site.phase, Time.mma, Time.regT, Time.allocT, Time.allocWriteT,
    Time.bar0T, Time.ldBaseT, Time.shflQT, Time.base]

/-- The time of an item site: band M of slot 0, `t + 1` or `n` by its part. -/
theorem mma_time (n T : Nat) (c : Mma.D) (h : c.site.phase = 1) :
    Time.mma n T c = Time.mmaAt n c.i
      (if Mma.region c.site = 1 then 0 else if Mma.region c.site = 2 then c.t + 1 else n)
      (Time.mmaOff c.site) := by
  obtain ⟨site, i, t, b⟩ := c
  cases site <;> (try simp [Mma.Site.phase] at h) <;> simp only [Time.mma] <;> split_ifs <;> rfl

/-- **An MMA state of an item** is in band M of slot `0`, `t + 1` or `n` of its item, by the
part of the item its position is in. -/
theorem mma_item {y : Nat} (T : Nat) {c : Mma.D} (hinv : Mma.Inv L y c) (h : c.site.phase = 1) :
    ∃ s o, Time.mma (Work.n L) T c = Time.slotTime (Work.n L) c.i s (Time.bandM + o) ∧
      o < 100 ∧ ((s = 0 ∧ 1 ≤ c.site.ord ∧ c.site.ord < 100) ∨
        (s = c.t + 1 ∧ 100 ≤ c.site.ord ∧ c.site.ord < 200 ∧ c.t + 1 < Work.n L) ∨
        (s = Work.n L ∧ 200 ≤ c.site.ord ∧ c.t + 1 = Work.n L)) := by
  have hn : Mma.trips L = Work.n L := rfl
  rw [mma_time _ _ c h]
  have htrip := hinv.trip
  unfold Mma.TripOk at htrip
  rw [hn] at htrip
  rcases region_ord c.site h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;>
    simp only [h1] at htrip ⊢ <;> simp only [Nat.reduceEqDiff, ↓reduceIte]
  · exact ⟨0, _, rfl, mmaOff_lt _, .inl ⟨rfl, h2, h3⟩⟩
  · exact ⟨c.t + 1, _, rfl, mmaOff_lt _, .inr (.inl ⟨rfl, h2, h3, htrip⟩)⟩
  · exact ⟨Work.n L, _, rfl, mmaOff_lt _, .inr (.inr ⟨rfl, h2, htrip⟩)⟩

/-- An MMA state after the items, of the leader CTA, has done every item of the cluster. -/
theorem mma_done (hpre : Pre P L mem0) {y : Nat} {c : Mma.D} {es : List Event}
    (hJ : Mma.Counts L y c es) (hrank : Mma.rank L y = 0) (h : c.site.phase = 2) :
    Work.T L y ≤ c.i := by
  have h1 := hJ.done h hrank
  by_contra hc
  have := (Work.mma_work_lt (g := y) (i := c.i) hpre).mpr (by omega)
  omega

/-- **A self-elected MMA state with at most `i` O-full commits of stage `k`**, `i` an item of
the cluster, is before band C of slot `n` of item `i`, and not at its exit. -/
theorem mma_ofull_lt (hpre : Pre P L mem0) {y : Nat} {c : Mma.D} {es : List Event}
    (hJ : Mma.Counts L y c es) (hinv : Mma.Inv L y c) (hel : ElectLead L y es)
    (hrank : Mma.rank L y = 0) {k : Fin 2} {i o : Nat} (hiT : i < Work.T L y) (ho : 300 ≤ o)
    (hc : es.countP (commitsTo (Mma.bar L y (.oFull k))) < i + 1) :
    Time.mma (Work.n L) (Work.T L y) c + 1 < Time.slotTime (Work.n L) i (Work.n L) o ∧
      c.site ≠ .exit := by
  have h := hJ.oFull hel k
  rw [h] at hc
  simp only [Mma.cnt, Nat.zero_mul, Nat.zero_add, Nat.one_mul] at hc
  rcases phase_cases c.site with h0 | h1 | h2
  · refine ⟨?_, fun he => by rw [he] at h0; simp [Mma.Site.phase] at h0⟩
    have h1 := mma_fixed (Work.n L) (Work.T L y) c h0
    have h2 : Time.base + 2 ≤ Time.slotTime (Work.n L) i (Work.n L) o :=
      le_slotTime_of (by simp only [Time.base]; omega)
    omega
  · obtain ⟨s, o', ht, ho', hcase⟩ := mma_item (Work.T L y) hinv h1
    refine ⟨?_, fun he => by rw [he] at h1; simp [Mma.Site.phase] at h1⟩
    rw [ht]
    refine slotTime_lt ?_ ?_ ?_ <;> (try simp only [Time.bandM, Time.span]) <;> omega
  · exfalso
    have := mma_done hpre hJ hrank h2
    have h0 := ord_of_phase c.site (by omega)
    simp only [Mma.ofA, Mma.Site.after, h0, Nat.not_lt_zero, ↓reduceIte] at hc
    omega

/-- **A self-elected MMA state with at most `n i + s` S-full commits of stage `k`** (`s < n`), `i`
an item of the cluster, is before band S of slot `s` of item `i`, and not at its exit. -/
theorem mma_sfull_lt (hpre : Pre P L mem0) {y : Nat} {c : Mma.D} {es : List Event}
    (hJ : Mma.Counts L y c es) (hinv : Mma.Inv L y c) (hel : ElectLead L y es)
    (hrank : Mma.rank L y = 0) {k : Fin 2} {i s o : Nat} (hiT : i < Work.T L y)
    (hs : s + 1 ≤ Work.n L) (ho : 300 ≤ o)
    (hc : es.countP (commitsTo (Mma.bar L y (.sFull k))) < Work.n L * i + s + 1) :
    Time.mma (Work.n L) (Work.T L y) c + 1 < Time.slotTime (Work.n L) i s o ∧
      c.site ≠ .exit := by
  have hn : Mma.trips L = Work.n L := rfl
  have h := hJ.sFull hel k
  rw [h] at hc
  simp only [Mma.cnt, Nat.one_mul, Nat.add_zero, hn] at hc
  have hlt := mul_add_lt (m := Work.n L) (a := c.i) (b := i)
    (x := Mma.sA k c.site + c.t * c.site.loop) (y := s + 1) hs (by omega)
  have hk := k.isLt
  rcases phase_cases c.site with h0 | h1 | h2
  · refine ⟨?_, fun he => by rw [he] at h0; simp [Mma.Site.phase] at h0⟩
    have h1 := mma_fixed (Work.n L) (Work.T L y) c h0
    have h2 : Time.base + 2 ≤ Time.slotTime (Work.n L) i s o :=
      le_slotTime_of (by simp only [Time.base]; omega)
    omega
  · obtain ⟨s', o', ht, ho', hcase⟩ := mma_item (Work.T L y) hinv h1
    refine ⟨?_, fun he => by rw [he] at h1; simp [Mma.Site.phase] at h1⟩
    rw [ht]
    simp only [Mma.sA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop] at hlt
    refine slotTime_lt ?_ ?_ ?_ <;> (try simp only [Time.bandM, Time.span]) <;>
      split_ifs at hlt <;> omega
  · exfalso
    have := mma_done hpre hJ hrank h2
    omega

/-- **An MMA state with no arrival on its peer's handshake barrier** is before the
`waitDealloc` of the cluster's tail, and not at its exit. -/
theorem mma_hand_lt (hpre : Pre P L mem0) {y : Nat} {c : Mma.D} {es : List Event}
    (hJ : Mma.Counts L y c es) (hinv : Mma.Inv L y c)
    (hc : arrivals (FBar.loc L (Mma.peer L y) .dealloc) es = 0) :
    Time.mma (Work.n L) (Work.T L y) c + 1 < Time.mmaTail (Work.n L) (Work.T L y) 20 ∧
      c.site ≠ .exit := by
  rw [hJ.handoff] at hc
  rcases phase_cases c.site with h0 | h1 | h2
  · refine ⟨?_, fun he => by rw [he] at h0; simp [Mma.Site.phase] at h0⟩
    have h1 := mma_fixed (Work.n L) (Work.T L y) c h0
    have h2 : Time.base + 2 ≤ Time.mmaTail (Work.n L) (Work.T L y) 20 :=
      le_slotTime_of (by simp only [Time.base]; omega)
    omega
  · obtain ⟨s', o', ht, ho', hcase⟩ := mma_item (Work.T L y) hinv h1
    refine ⟨?_, fun he => by rw [he] at h1; simp [Mma.Site.phase] at h1⟩
    rw [ht]
    have hi := (Work.mma_work_lt hpre).mp (hinv.i (itemSite_of_phase _ h1)).1
    unfold Time.mmaTail Time.tailTime
    refine slotTime_lt ?_ ?_ (.inl hi) <;> (try simp only [Time.bandM, Time.span]) <;> omega
  · obtain ⟨site, i, t, b⟩ := c
    simp only at h2 hc ⊢
    cases site <;> simp [Mma.Site.phase, Mma.handoffA] at h2 hc <;>
      simp [Time.mma, Time.mmaTail, Time.tailTime, Time.slotTime]

/-- The rank of a thread of a pair-leader CTA. -/
theorem rank_lead {y g : Nat} (h : ctaOf L y = leadCta (ctaOf L g)) : Mma.rank L y = 0 := by
  have h' : y / L.block = ctaOf L g / 2 * 2 := h
  simp only [Mma.rank, h']
  omega

end Lag

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

open Lag in
/-- **The field `OFullPollFacts.lag`**. -/
theorem OFullPollFacts_lag :
    ∀ {g y : Nat} {d : Correction.D} {st : Fin 2}, g < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.corr d))) → d.site = .oWait st →
    y < L.threads → warpOf L y = 12 → ctaOf L y = leadCta (ctaOf L g) → SelfElected L X y →
    (X.tr y).countP (commitsTo (oFullBar L (ctaOf L y) st)) ≤
      okPolls (oFullBar L (ctaOf L g) st) (X.tr g) →
      Lags L X y g (.inr (.corr d)) := by
  intro g y d st hg hσ hs hy hw hcta hse hle hub
  obtain ⟨hJ, hinv⟩ := end_state hpre hX ht hub hg hσ
  change Correction.Counts L g d (X.tr g) at hJ
  change Correction.Inv L g d at hinv
  have hp := hJ.oFull st.val st.isLt
  have hloc : Correction.ownLoc L g (192 + 8 * st.val) = oFullBar L (ctaOf L g) st := by
    simp [Correction.ownLoc, oFullBar, Correction.sb]
  have hop : Correction.oPos st.val d = 0 := by
    rw [Correction.oPos, hs]; rcases Store.fin2_cases st with rfl | rfl <;> rfl
  rw [hloc, hop, Nat.add_zero] at hp
  have hi : d.i < Work.T L g := hinv.item (by rw [hs]; rfl)
  have hT : Work.T L y = Work.T L g :=
    T_eq_of_pair hpre (by rw [hcta]; simp only [leadCta]; omega)
  have hW : stateTime L g (.inr (.corr d)) =
      Time.slotTime (Work.n L) d.i (Work.n L) (Time.bandC st.val + 8) := by
    obtain ⟨site, i, t, aw, a⟩ := d
    simp only at hs
    subst hs
    rfl
  have hW0 : Time.base + 2 ≤ stateTime L g (.inr (.corr d)) := by
    rw [hW]; exact le_slotTime_of (by simp only [Time.bandC, Time.base]; omega)
  refine lags_mma hpre hX ht hub hy hw (commitsTo (oFullBar L (ctaOf L y) st)) (d.i + 1)
    (stateTime L g (.inr (.corr d)) - 2) (by omega) (fun c es hk0 hJc hinvc hcnt => ?_)
    (by omega) (by omega)
  obtain ⟨k, rfl⟩ := hk0
  obtain ⟨h1, h2⟩ := mma_ofull_lt hpre hJc hinvc (electLead_of_self hse k) (rank_lead hcta)
    (k := st) (o := Time.bandC st.val + 8) (by rw [hT]; exact hi)
    (by simp only [Time.bandC]; omega) hcnt
  rw [hW, hT] at *
  exact ⟨by omega, h2⟩

open Lag in
/-- **The field `SFullPollFacts.lag`**. -/
theorem SFullPollFacts_lag :
    ∀ {g y : Nat} {d : Softmax.D} {lp : Bool}, g < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.softmax d))) → d.site = .sW lp →
    y < L.threads → warpOf L y = 12 → ctaOf L y = leadCta (ctaOf L g) → SelfElected L X y →
    (X.tr y).countP (commitsTo (sFullBar L (ctaOf L y) (warpOf L g / 4))) ≤
      okPolls (sFullBar L (ctaOf L g) (warpOf L g / 4)) (X.tr g) →
      Lags L X y g (.inr (.softmax d)) := by
  intro g y d lp hg hσ hs hy hw hcta hse hle hub
  obtain ⟨hJ, hinv⟩ := end_state hpre hX ht hub hg hσ
  change Softmax.Counts L g d (X.tr g) at hJ
  change Softmax.Inv L g d at hinv
  have hst : warpOf L g / 4 < 2 := by have := hinv.warp; omega
  have hn : Softmax.trips L = Work.n L := rfl
  have hn1 := n_pos hpre
  have hp := hJ.score
  have hloc : Softmax.ownLoc L g (128 + 8 * Softmax.stOf L g) =
      sFullBar L (ctaOf L g) (warpOf L g / 4) := by
    simp [Softmax.ownLoc, sFullBar, Softmax.sb]
  rw [hloc, hn] at hp
  have hi : d.i < Work.T L g := hinv.item (by rw [hs]; rfl)
  have hT : Work.T L y = Work.T L g :=
    T_eq_of_pair hpre (by rw [hcta]; simp only [leadCta]; omega)
  -- the waiter's slot `s`: `n i + s` successful polls, its poll at band S of slot `s`
  obtain ⟨s, hs1, hps, hW⟩ : ∃ s, s + 1 ≤ Work.n L ∧
      okPolls (sFullBar L (ctaOf L g) (warpOf L g / 4)) (X.tr g) = Work.n L * d.i + s ∧
      stateTime L g (.inr (.softmax d)) =
        Time.slotTime (Work.n L) d.i s (Time.bandS (warpOf L g / 4) + 2) := by
    have htrip := hinv.trip
    rw [hn] at htrip
    obtain ⟨site, i, t⟩ := d
    simp only at hs htrip hp ⊢
    subst hs
    cases lp
    · exact ⟨0, hn1, by rw [hp]; simp [Softmax.sPos, Softmax.Site.tile0Ld, Softmax.Site.inTrip],
        rfl⟩
    · refine ⟨t + 1, by have := htrip rfl; omega, ?_, rfl⟩
      rw [hp]; simp only [Softmax.sPos]; omega
  have hW0 : Time.base + 2 ≤ stateTime L g (.inr (.softmax d)) := by
    rw [hW]; exact le_slotTime_of (by simp only [Time.bandS, Time.base]; omega)
  refine lags_mma hpre hX ht hub hy hw
    (commitsTo (sFullBar L (ctaOf L y) (warpOf L g / 4))) (Work.n L * d.i + s + 1)
    (stateTime L g (.inr (.softmax d)) - 2) (by omega) (fun c es hk0 hJc hinvc hcnt => ?_)
    (by omega) (by omega)
  obtain ⟨k, rfl⟩ := hk0
  obtain ⟨h1, h2⟩ := mma_sfull_lt hpre hJc hinvc (electLead_of_self hse k) (rank_lead hcta)
    (k := ⟨warpOf L g / 4, hst⟩) (o := Time.bandS (warpOf L g / 4) + 2)
    (by rw [hT]; exact hi) hs1 (by simp only [Time.bandS]; omega) hcnt
  rw [hW, hT] at *
  exact ⟨by omega, h2⟩

open Lag in
/-- **The field `HandshakePollFacts.lag`**. -/
theorem HandshakePollFacts_lag :
    ∀ {g y : Nat} {d : Mma.D}, g < L.threads → y < L.threads →
    ctaOf L y = pairCta (ctaOf L g) → warpOf L y = 12 →
    St L X g (X.tr g).length = some (some (.inr (.mma d))) → d.site = .waitDealloc →
    arrivals (FBar.loc L (ctaOf L g) .dealloc) (X.tr y) = 0 →
      Lags L X y g (.inr (.mma d)) := by
  intro g y d hg hy hcta hw hσ hs h0 hub
  have hT : Work.T L y = Work.T L g :=
    T_eq_of_pair hpre (by rw [hcta]; simp only [pairCta]; omega)
  have hpeer : Mma.peer L y = ctaOf L g := by
    have h' : y / L.block = ctaOf L g / 2 * 2 + (1 - ctaOf L g % 2) := hcta
    simp only [Mma.peer, Mma.rank, clusterOf_eq hpre, ctaOf, h']
    simp only [ctaOf] at h'
    omega
  have hW : stateTime L g (.inr (.mma d)) = Time.mmaTail (Work.n L) (Work.T L g) 20 := by
    obtain ⟨site, i, t, b⟩ := d
    simp only at hs
    subst hs
    rfl
  have hW0 : Time.base + 2 ≤ stateTime L g (.inr (.mma d)) := by
    rw [hW]; exact le_slotTime_of (by simp only [Time.base]; omega)
  refine lags_mma hpre hX ht hub hy hw (arrivesOn (FBar.loc L (ctaOf L g) .dealloc)) 1
    (stateTime L g (.inr (.mma d)) - 2) (by omega) (fun c es _ hJc hinvc hcnt => ?_)
    (by change arrivals _ _ < 1; omega) (by omega)
  have hc : arrivals (FBar.loc L (Mma.peer L y) .dealloc) es = 0 := by
    rw [hpeer]; change es.countP _ = 0; omega
  obtain ⟨h1, h2⟩ := mma_hand_lt hpre hJc hinvc hc
  rw [hW, ← hT]
  exact ⟨by omega, h2⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsLagsRing)
/-! # Producer lag at the MMA warp's ring polls (`MmaRingPollFacts.arrive`, `copies`)

An MMA thread at `qWait k` of item `i` has made `i` successful polls of Q stage `k`'s full
barrier and polls in band M of slot 0; at `kvWait k` of trip `t` it polls the full barrier of the
slot of ring use `U = 2 n i + u` (`u = kvU k t`, `u < 2 n`), has made as many successful polls of
it as the ring uses below `U` on that slot (`slotCount U (U % 6)`), and polls in band M of slot
`(u + 1) / 2` (`mma_ring`).

A self-elected loader lane counts, per slot, its arrivals and copies of the ring uses below
`kvArrived` and `kvDone` (`Loader.Ledger`: `kvArr`, `kvIss`), and per Q stage `qArrived` and
`qIssued`. A lane with no more arrivals (fewer copies) on the polled slot than the waiter's polls
(times the copies per use, plus one use) has `kvArrived ≤ U` (`kvDone ≤ U`): the slot counts of
`U` and `U + 1` differ by one. A loader state of an item is in band L of slot `s` with
`2 n i' + 2 s` at most each of these counts (`loader_shape`), so such a state is in an earlier
item, or in item `i` in a slot at most `u / 2`, before the poll in band M of slot `(u + 1) / 2`
(`loader_kv_lt`). For Q stage `k` the lane has `qArrived ≤ i` (`qIssued < 2 (i + 1)`), so it is
in an earlier item or in slot 0 of item `i` (`loader_q_lt`). After the items each count is that
of all the cluster's items, above the waiter's. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow Progress PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Lag

theorem uB_step {i j : Nat} (h : i < j) : Loader.uB L i + 2 * Work.n L ≤ Loader.uB L j := by
  unfold Loader.uB
  have := Nat.mul_le_mul_left (2 * Work.n L) h
  rw [Nat.mul_succ] at this
  exact this

theorem kvUse_eq (i u : Nat) : Mma.kvUse L i u = Loader.uB L i + u := rfl

/-- **A loader state of an item** is in band L of slot `s` of its item (`s < n`), and its counts
of KV arrivals and completed KV uses are at least `2 n i + 2 s`; in a trip's slot (`s > 0`) it
has made both Q stages' arrivals and copies of its item. -/
theorem loader_shape {y : Nat} (T : Nat) {c : Loader.D} (hinv : Loader.Inv L y c)
    (hn1 : 1 ≤ Work.n L) (h : c.site.inItem = true) :
    ∃ s o, Time.loader (Work.n L) T c = Time.slotTime (Work.n L) c.i s o ∧ o < 64 ∧
      s + 1 ≤ Work.n L ∧ Loader.uB L c.i + 2 * s ≤ Loader.kvArrived L y c ∧
      Loader.uB L c.i + 2 * s ≤ Loader.kvDone L y c ∧
      ∀ st, c.i ≤ Loader.qArrived L y c st ∧ 2 * c.i ≤ Loader.qIssued L y c st ∧
        (0 < s → Loader.qArrived L y c st = c.i + 1 ∧ Loader.qIssued L y c st = 2 * c.i + 2) := by
  obtain ⟨site, i, t, s, ph, qp⟩ := c
  have htrip := hinv.trip
  simp only at htrip h ⊢
  rcases site with _ | _ | u | u | u | ⟨u, j⟩ | ⟨u, j⟩ | k | _ | _ | _ | _ <;>
    simp only [Loader.Site.inItem, Bool.false_eq_true] at h
  all_goals (try cases u)
  all_goals (try rcases Store.fin2_cases j with rfl | rfl)
  all_goals
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, fun st => ⟨?_, ?_, fun h0 => ⟨?_, ?_⟩⟩⟩ <;>
    (try simp only [Loader.Site.inTrip, Time.loaderSlot, Time.loaderBand, Time.bandL,
      Loader.kvArrived, Loader.kvPolled, Loader.kvDone, Loader.qArrived, Loader.qIssued,
      Fin.val_zero, Fin.val_one, Fin.isValue, reduceCtorEq, forall_const] at *) <;>
    (try split_ifs) <;> omega

/-- The counts after the items: those of all the cluster's items. -/
theorem loader_tail {y : Nat} {c : Loader.D} (h : c.site.inItem = false)
    (hs : c.site ≠ .setMaxReg) :
    Loader.kvArrived L y c = Loader.uB L (Work.T L y) ∧
      Loader.kvDone L y c = Loader.uB L (Work.T L y) ∧
      ∀ st, Work.T L y ≤ Loader.qArrived L y c st ∧ Loader.qIssued L y c st = 2 * Work.T L y := by
  obtain ⟨site, i, t, s, ph, qp⟩ := c
  simp only at h hs ⊢
  rcases site with _ | _ | u | u | u | ⟨u, j⟩ | ⟨u, j⟩ | k | _ | _ | _ | _ <;>
    simp only [Loader.Site.inItem, Bool.true_eq_false] at h <;>
    simp only [ne_eq, not_true_eq_false] at hs <;>
    refine ⟨rfl, rfl, fun st => ⟨?_, rfl⟩⟩ <;>
    simp only [Loader.qArrived] <;> omega

theorem loader_fixed (n T : Nat) {c : Loader.D} (hs : c.site = .setMaxReg) :
    Time.loader n T c ≤ Time.base := by
  obtain ⟨site, i, t, s, ph, qp⟩ := c
  simp only at hs
  subst hs
  simp [Time.loader, Time.regT, Time.base]

/-- **A loader state that has not arrived on (or completed the copies of) ring use `U = 2 n i
+ u`** (`u < 2 n`, `i` an item of the cluster) is before band M of slot `(u + 1) / 2` of item `i`,
and not at its exit. -/
theorem loader_kv_lt {y : Nat} {c : Loader.D} (hinv : Loader.Inv L y c) (hn1 : 1 ≤ Work.n L)
    {i u o : Nat} (hiT : i < Work.T L y) (hu : u < 2 * Work.n L)
    (hc : Loader.kvArrived L y c ≤ Loader.uB L i + u ∨ Loader.kvDone L y c ≤ Loader.uB L i + u) :
    Time.loader (Work.n L) (Work.T L y) c + 1 <
      Time.slotTime (Work.n L) i ((u + 1) / 2) (Time.bandM + o) ∧ c.site ≠ .exit := by
  by_cases hI : c.site.inItem = true
  · obtain ⟨s, o', ht, ho', hs, h1, h2, -⟩ := loader_shape (y := y) (Work.T L y) hinv hn1 hI
    refine ⟨?_, fun he => by rw [he] at hI; simp [Loader.Site.inItem] at hI⟩
    rw [ht]
    rcases Nat.lt_trichotomy c.i i with hlt | heq | hgt
    · exact slotTime_lt (by omega) (by simp only [Time.span]; omega) (.inl hlt)
    · rw [heq] at h1 h2 ⊢
      refine slotTime_lt (by omega) (by simp only [Time.span]; omega) (.inr ⟨rfl, ?_⟩)
      simp only [Time.bandM]
      omega
    · have := uB_step (L := L) hgt
      omega
  · by_cases hs : c.site = .setMaxReg
    · refine ⟨?_, by rw [hs]; simp⟩
      have h1 := loader_fixed (Work.n L) (Work.T L y) hs
      have h2 : Time.base + 2 ≤ Time.slotTime (Work.n L) i ((u + 1) / 2) (Time.bandM + o) :=
        le_slotTime_of (by simp only [Time.base, Time.bandM]; omega)
      omega
    · obtain ⟨h1, h2, -⟩ := loader_tail (L := L) (y := y) (by simpa using hI) hs
      have := uB_step (L := L) hiT
      have := uB_step (L := L) (show i < i + 1 by omega)
      have : Loader.uB L (i + 1) ≤ Loader.uB L (Work.T L y) := by
        rcases Nat.lt_or_ge (i + 1) (Work.T L y) with h | h
        · have := uB_step (L := L) h; omega
        · rw [show Work.T L y = i + 1 by omega]
      omega

/-- **A loader state that has not arrived on (or completed the copies of) Q stage `st` of item
`i`** (an item of the cluster) is before band M of slot 0 of item `i`, and not at its exit. -/
theorem loader_q_lt {y : Nat} {c : Loader.D} (hinv : Loader.Inv L y c) (hn1 : 1 ≤ Work.n L)
    {i st o : Nat} (hiT : i < Work.T L y)
    (hc : Loader.qArrived L y c st ≤ i ∨ Loader.qIssued L y c st < 2 * i + 2) :
    Time.loader (Work.n L) (Work.T L y) c + 1 < Time.slotTime (Work.n L) i 0 (Time.bandM + o) ∧
      c.site ≠ .exit := by
  by_cases hI : c.site.inItem = true
  · obtain ⟨s, o', ht, ho', hs, -, -, hq⟩ := loader_shape (y := y) (Work.T L y) hinv hn1 hI
    obtain ⟨hq1, hq2, hq3⟩ := hq st
    refine ⟨?_, fun he => by rw [he] at hI; simp [Loader.Site.inItem] at hI⟩
    rw [ht]
    refine slotTime_lt (by omega) (by simp only [Time.span]; omega) ?_
    simp only [Time.bandM]
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · omega
    · have := hq3 h0; omega
  · by_cases hs : c.site = .setMaxReg
    · refine ⟨?_, by rw [hs]; simp⟩
      have h1 := loader_fixed (Work.n L) (Work.T L y) hs
      have h2 : Time.base + 2 ≤ Time.slotTime (Work.n L) i 0 (Time.bandM + o) :=
        le_slotTime_of (by simp only [Time.base, Time.bandM]; omega)
      omega
    · obtain ⟨-, -, h3⟩ := loader_tail (L := L) (y := y) (by simpa using hI) hs
      have := h3 st
      omega

/-- **An MMA thread at a ring poll** of item `i` (an item of the cluster, its CTA a pair leader)
polls Q stage `k` with `i` successful polls, in band M of slot 0, or the slot of ring use
`U = 2 n i + u` (`u < 2 n`) with the ring uses below `U` on that slot, in band M of slot
`(u + 1) / 2`. -/
theorem mma_ring (hpre : Pre P L mem0) {g : Nat} {d : Mma.D} {es : List Event} {b : FBar}
    (hJ : Mma.Counts L g d es) (hinv : Mma.Inv L g d)
    (hs : (∃ k, d.site = .qWait k) ∨ ∃ k, d.site = .kvWait k) (hb : Mma.pollBar L d = some b) :
    d.i < Work.T L g ∧ Mma.rank L g = 0 ∧
      ((∃ k : Fin 2, b = .qFull k ∧ okPolls (b.loc L (ctaOf L g)) es = d.i ∧
          Time.mma (Work.n L) (Work.T L g) d =
            Time.slotTime (Work.n L) d.i 0 (Time.bandM + Time.mmaOff d.site)) ∨
        (∃ u, u < 2 * Work.n L ∧ b = .kvFull (Mma.slotOf L d.i u) ∧
          okPolls (b.loc L (ctaOf L g)) es =
            Loader.slotCount (Mma.kvUse L d.i u) (Mma.kvUse L d.i u % 6) ∧
          Time.mma (Work.n L) (Work.T L g) d =
            Time.slotTime (Work.n L) d.i ((u + 1) / 2) (Time.bandM + Time.mmaOff d.site))) := by
  have hn : Mma.trips L = Work.n L := rfl
  have hn1 := n_pos hpre
  have hph : d.site.phase = 1 := by rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl
  have hT := mma_time (Work.n L) (Work.T L g) d hph
  have hi := (hinv.i (itemSite_of_phase _ hph))
  have hiT := (Work.mma_work_lt hpre).mp hi.1
  refine ⟨hiT, hi.2, ?_⟩
  have htrip := hinv.trip
  unfold Mma.TripOk at htrip
  rw [hn] at htrip
  obtain ⟨site, i, t, bb⟩ := d
  simp only at hs hb hT htrip ⊢
  rcases hs with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hq := hJ.qFull k
    simp only [Mma.pollBar, Option.some.injEq] at hb
    subst hb
    refine .inl ⟨k, rfl, ?_, ?_⟩
    · rw [show (FBar.qFull k).loc L (ctaOf L g) = Mma.bar L g (.qFull k) from rfl, hq]
      fin_cases k <;> simp [Mma.cnt, Mma.qA, Mma.Site.after, Mma.Site.ord, Mma.qOrd]
    · rw [hT]; fin_cases k <;> rfl
  · have hk := hJ.kvFull (Mma.slotOf L i (Mma.kvU k t))
    simp only [Mma.pollBar, Option.some.injEq] at hb
    subst hb
    refine .inr ⟨Mma.kvU k t, ?_, rfl, ?_, ?_⟩
    · fin_cases k <;> simp [Mma.region, Mma.kvU] at htrip ⊢ <;> omega
    · rw [show (FBar.kvFull (Mma.slotOf L i (Mma.kvU k t))).loc L (ctaOf L g) =
        Mma.bar L g (.kvFull (Mma.slotOf L i (Mma.kvU k t))) from rfl, hk]
      simp only [Mma.slots, Loader.slotCount, Mma.slotOf, Mma.kvSlot]
      congr 2
      fin_cases k <;> simp [Mma.cnt, Mma.kvA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop,
        Mma.Site.ord, Mma.kvOrd, Mma.kvU, Mma.kvUse, Mma.kvBase, hn] <;> ring
    · rw [hT]
      fin_cases k <;> simp [Mma.region, Mma.kvU, Time.mmaAt] at htrip ⊢ <;> congr 1 <;> omega

end Lag

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- The waiter's facts at a ring poll, from its end state. -/
theorem Lag.ring_waiter (hub : ¬ HasUb X) {g : Nat} {d : Mma.D} {b : FBar}
    (hg : g < L.threads) (hσ : St L X g (X.tr g).length = some (some (.inr (.mma d))))
    (hs : (∃ k, d.site = .qWait k) ∨ ∃ k, d.site = .kvWait k) (hb : Mma.pollBar L d = some b) :
    d.i < Work.T L g ∧ ctaOf L g % 2 = 0 ∧
      ((∃ k : Fin 2, b = .qFull k ∧ okPolls (b.loc L (ctaOf L g)) (X.tr g) = d.i ∧
          stateTime L g (.inr (.mma d)) =
            Time.slotTime (Work.n L) d.i 0 (Time.bandM + Time.mmaOff d.site)) ∨
        (∃ u, u < 2 * Work.n L ∧ b = .kvFull (Mma.slotOf L d.i u) ∧
          okPolls (b.loc L (ctaOf L g)) (X.tr g) =
            Loader.slotCount (Mma.kvUse L d.i u) (Mma.kvUse L d.i u % 6) ∧
          stateTime L g (.inr (.mma d)) =
            Time.slotTime (Work.n L) d.i ((u + 1) / 2) (Time.bandM + Time.mmaOff d.site))) := by
  obtain ⟨hJ, hinv⟩ := Lag.end_state hpre hX ht hub hg hσ
  change Mma.Counts L g d (X.tr g) at hJ
  obtain ⟨h1, h2, h3⟩ := Lag.mma_ring hpre hJ hinv.1 hs hb
  exact ⟨h1, h2, h3⟩

open Lag in
/-- **The field `MmaRingPollFacts.arrive`**. -/
theorem MmaRingPollFacts_arrive :
    ∀ {g y : Nat} {d : Mma.D} {b : FBar}, g < L.threads → y < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.mma d))) →
    ((∃ k, d.site = .qWait k) ∨ ∃ k, d.site = .kvWait k) → Mma.pollBar L d = some b →
    ctaOf L y = ctaOf L g → warpOf L y = 14 → SelfElected L X y →
    arrivals (b.loc L (ctaOf L g)) (X.tr y) ≤ okPolls (b.loc L (ctaOf L g)) (X.tr g) →
    Lags L X y g (.inr (.mma d)) := by
  intro g y d b hg hy hσ hs hb hcta hw hse hle hub
  obtain ⟨hiT, hev, hcase⟩ := ring_waiter hpre hX ht hub hg hσ hs hb
  have hT := T_eq_of_cta hcta
  have hn1 := n_pos hpre
  have hr : Work.rank L y = 0 := by simp only [Work.rank]; rw [hcta]; exact hev
  rcases hcase with ⟨k, rfl, hp, hW⟩ | ⟨u, hu, rfl, hp, hW⟩
  · have hW0 : Time.base + 2 ≤ stateTime L g (.inr (.mma d)) := by
      rw [hW]; exact le_slotTime_of (by simp only [Time.bandM, Time.base]; omega)
    refine lags_loader hpre hX ht hub hy hw (arrivesOn ((FBar.qFull k).loc L (ctaOf L g)))
      (d.i + 1) (stateTime L g (.inr (.mma d)) - 2) (by omega)
      (fun c es hk0 hJc hinvc hcnt => ?_) (by change arrivals _ _ < _; omega) (by omega)
    obtain ⟨j, rfl⟩ := hk0
    have h := hJc.qArr (electLead_of_self hse j) k
    simp only [hr, ↓reduceIte] at h
    rw [hcta] at h
    change List.countP _ _ = _ at h
    obtain ⟨h1, h2⟩ := loader_q_lt hinvc hn1 (st := k.val) (o := Time.mmaOff d.site)
      (by rw [hT]; exact hiT) (.inl (by omega))
    rw [hW]
    exact ⟨by omega, h2⟩
  · have hW0 : Time.base + 2 ≤ stateTime L g (.inr (.mma d)) := by
      rw [hW]; exact le_slotTime_of (by simp only [Time.bandM, Time.base]; omega)
    refine lags_loader hpre hX ht hub hy hw
      (arrivesOn ((FBar.kvFull (Mma.slotOf L d.i u)).loc L (ctaOf L g)))
      (Loader.slotCount (Mma.kvUse L d.i u) (Mma.kvUse L d.i u % 6) + 1)
      (stateTime L g (.inr (.mma d)) - 2) (by omega)
      (fun c es hk0 hJc hinvc hcnt => ?_) (by change arrivals _ _ < _; omega) (by omega)
    obtain ⟨j, rfl⟩ := hk0
    have h := hJc.kvArr (electLead_of_self hse j) (Mma.slotOf L d.i u)
    simp only [hr, ↓reduceIte] at h
    rw [hcta] at h
    change List.countP _ _ = _ at h
    have hA : Loader.kvArrived L y c ≤ Mma.kvUse L d.i u := by
      simp only [Loader.slotCount, Mma.slotOf, Mma.kvSlot] at h hcnt
      omega
    rw [kvUse_eq] at hA
    obtain ⟨h1, h2⟩ := loader_kv_lt hinvc hn1 (o := Time.mmaOff d.site)
      (by rw [hT]; exact hiT) hu (.inl hA)
    rw [hW]
    exact ⟨by omega, h2⟩

open Lag in
/-- **The field `MmaRingPollFacts.copies`**. -/
theorem MmaRingPollFacts_copies :
    ∀ {g y : Nat} {d : Mma.D} {b : FBar}, g < L.threads → y < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.mma d))) →
    ((∃ k, d.site = .qWait k) ∨ ∃ k, d.site = .kvWait k) → Mma.pollBar L d = some b →
    ctaOf L y / 2 = ctaOf L g / 2 → warpOf L y = 14 → SelfElected L X y →
    (X.tr y).countP (issuesTo (b.loc L (ctaOf L g))) <
      b.copies * (okPolls (b.loc L (ctaOf L g)) (X.tr g) + 1) →
    Lags L X y g (.inr (.mma d)) := by
  intro g y d b hg hy hσ hs hb hcta hw hse hle hub
  obtain ⟨hiT, hev, hcase⟩ := ring_waiter hpre hX ht hub hg hσ hs hb
  have hT := T_eq_of_pair hpre hcta
  have hn1 := n_pos hpre
  have he : Loader.evenCta L y = ctaOf L g := by
    simp only [Loader.evenCta]; omega
  rcases hcase with ⟨k, rfl, hp, hW⟩ | ⟨u, hu, rfl, hp, hW⟩
  · have hW0 : Time.base + 2 ≤ stateTime L g (.inr (.mma d)) := by
      rw [hW]; exact le_slotTime_of (by simp only [Time.bandM, Time.base]; omega)
    rw [hp] at hle
    refine lags_loader hpre hX ht hub hy hw (issuesTo ((FBar.qFull k).loc L (ctaOf L g)))
      (2 * (d.i + 1)) (stateTime L g (.inr (.mma d)) - 2) (by omega)
      (fun c es hk0 hJc hinvc hcnt => ?_) hle (by omega)
    obtain ⟨j, rfl⟩ := hk0
    have h := hJc.qIss (electLead_of_self hse j) k
    rw [he] at h
    obtain ⟨h1, h2⟩ := loader_q_lt hinvc hn1 (st := k.val) (o := Time.mmaOff d.site)
      (by rw [hT]; exact hiT) (.inr (by omega))
    rw [hW]
    exact ⟨by omega, h2⟩
  · have hW0 : Time.base + 2 ≤ stateTime L g (.inr (.mma d)) := by
      rw [hW]; exact le_slotTime_of (by simp only [Time.bandM, Time.base]; omega)
    rw [hp] at hle
    refine lags_loader hpre hX ht hub hy hw
      (issuesTo ((FBar.kvFull (Mma.slotOf L d.i u)).loc L (ctaOf L g)))
      ((FBar.kvFull (Mma.slotOf L d.i u)).copies *
        (Loader.slotCount (Mma.kvUse L d.i u) (Mma.kvUse L d.i u % 6) + 1))
      (stateTime L g (.inr (.mma d)) - 2) (by omega)
      (fun c es hk0 hJc hinvc hcnt => ?_) hle (by omega)
    obtain ⟨j, rfl⟩ := hk0
    have h := hJc.kvIss (electLead_of_self hse j) (Mma.slotOf L d.i u)
    rw [he] at h
    have hD : Loader.kvDone L y c ≤ Mma.kvUse L d.i u := by
      rw [h] at hcnt
      simp only [Loader.kvIssued, Loader.slotCount, Mma.slotOf, Mma.kvSlot, FBar.copies,
        Fin.val_mk] at hcnt
      by_contra hc
      by_cases hpar : Mma.kvUse L d.i u % 6 % 2 = 0 <;>
        by_cases hm : Loader.kvDone L y c % 6 = Mma.kvUse L d.i u % 6 <;>
        simp only [hpar, hm, ↓reduceIte] at hcnt <;> omega
    rw [kvUse_eq] at hD
    obtain ⟨h1, h2⟩ := loader_kv_lt hinvc hn1 (o := Time.mmaOff d.site)
      (by rw [hT]; exact hiT) hu (.inr hD)
    rw [hW]
    exact ⟨by omega, h2⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsLagsLoader)
/-! # Producer lag at the loader's empty polls (`LoaderPollFacts.lag`)

A loader thread at a poll site has made, on the polled empty barrier, the successful polls of
the polls before it (`Loader.Ledger`: `qPoll`, `kvPoll`; `loader_wait`):

* Q stage `st`: `P` polls, `P = i` at `wait q0`, `wait q1` of item `i`, `P = T` at the drain's
  last poll; the poll is at slot 0 of item `P` (the tail is the slot time of item `T`).
* the KV ring: the polls of the uses below `U = kvPolled` on the slot of `U`, `U = 2 n i + u`
  (`u < 2 n`) at a use's poll, in band L of slot `u / 2` of item `i`, and `U = 2 n T + k` at the
  drain's poll `k`, in the tail.

The pair leader's MMA lane, self-elected, counts its commits to each Q-empty object (`i' + qeA`)
and to each KV-empty object (the ring uses below `R = cnt relA` on the slot). With fewer commits
than the waiter's polls it is in an item before `P` (`mma_lt_item`), or has `R + 6 ≤ U`: it has
not released the ring use six before `U`, which the MMA warp releases in its consuming slot. A
state of an item in slot `s` has released at least `2 s - 1` uses of its item (`mma_rel`), so it
is in an earlier item or in a slot below `u / 2` of item `i`, in band M before the loader's band
L of slot `u / 2` (`mma_kv_lt`). After the items the MMA lane has released every use and Q stage
of the cluster's items. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow Progress PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Lag

/-- An MMA site before the items is two below the slots' start. -/
theorem mma_fixed_lt (n T : Nat) (c : Mma.D) (h : c.site.phase = 0) :
    Time.mma n T c + 2 ≤ Time.base := by
  obtain ⟨site, i, t, b⟩ := c
  cases site <;> simp_all [Mma.Site.phase, Time.mma, Time.regT, Time.allocT, Time.allocWriteT,
    Time.bar0T, Time.ldBaseT, Time.shflQT, Time.base]

/-- The KV uses an MMA state has released: `2 n` per item, and those of its item. -/
theorem rel_eq (c : Mma.D) :
    Mma.cnt L Mma.relA 2 0 c = Loader.uB L c.i + (Mma.relA c.site + 2 * (c.t * c.site.loop)) := by
  have hn : Mma.trips L = Work.n L := rfl
  simp only [Mma.cnt, Loader.uB, Nat.add_zero, hn]
  omega

/-- **An MMA state that is in an item before `i`, or before the items**, is before slot 0 of
item `i`, and not at its exit. -/
theorem mma_lt_item {y : Nat} {c : Mma.D} (hinv : Mma.Inv L y c) {i o : Nat}
    (hph : c.site.phase ≠ 2) (hci : c.site.phase = 1 → c.i < i) :
    Time.mma (Work.n L) (Work.T L y) c + 1 < Time.slotTime (Work.n L) i 0 o ∧ c.site ≠ .exit := by
  rcases phase_cases c.site with h0 | h1 | h2
  · refine ⟨?_, fun he => by rw [he] at h0; simp [Mma.Site.phase] at h0⟩
    have h1 := mma_fixed_lt (Work.n L) (Work.T L y) c h0
    have h2 : Time.base ≤ Time.slotTime (Work.n L) i 0 o := le_slotTime_of (by omega)
    omega
  · obtain ⟨s, o', ht, ho', hcase⟩ := mma_item (Work.T L y) hinv h1
    refine ⟨?_, fun he => by rw [he] at h1; simp [Mma.Site.phase] at h1⟩
    rw [ht]
    have := hci h1
    exact slotTime_lt (by omega) (by simp only [Time.bandM, Time.span]; omega) (.inl this)
  · exact absurd h2 hph

/-- A state of an item in slot `s` has released at least `2 s - 1` of its item's KV uses. -/
theorem mma_rel {y : Nat} (T : Nat) {c : Mma.D} (hinv : Mma.Inv L y c) (h1 : c.site.phase = 1) :
    ∃ s o, Time.mma (Work.n L) T c = Time.slotTime (Work.n L) c.i s (Time.bandM + o) ∧
      o < 100 ∧ s ≤ Work.n L ∧ 2 * s ≤ Mma.relA c.site + 2 * (c.t * c.site.loop) + 1 := by
  obtain ⟨s, o, ht, ho, hcase⟩ := mma_item T hinv h1
  refine ⟨s, o, ht, ho, by omega, ?_⟩
  simp only [Mma.relA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop]
  split_ifs <;> omega

/-- **A self-elected MMA state that has not released ring use `U - 6`** (`U = 2 n i + u`,
`u < 2 n`, `i` an item of the cluster) is before band L of slot `u / 2` of item `i`, and not at
its exit. -/
theorem mma_kv_lt (hpre : Pre P L mem0) {y : Nat} {c : Mma.D} {es : List Event}
    (hJ : Mma.Counts L y c es) (hinv : Mma.Inv L y c) (hrank : Mma.rank L y = 0) {i u o : Nat}
    (hiT : i < Work.T L y) (hu : u < 2 * Work.n L)
    (hR : Mma.cnt L Mma.relA 2 0 c + 6 ≤ Loader.uB L i + u) :
    Time.mma (Work.n L) (Work.T L y) c + 1 < Time.slotTime (Work.n L) i (u / 2) o ∧
      c.site ≠ .exit := by
  rw [rel_eq] at hR
  rcases phase_cases c.site with h0 | h1 | h2
  · refine ⟨?_, fun he => by rw [he] at h0; simp [Mma.Site.phase] at h0⟩
    have h1 := mma_fixed_lt (Work.n L) (Work.T L y) c h0
    have h2 : Time.base ≤ Time.slotTime (Work.n L) i (u / 2) o := le_slotTime_of (by omega)
    omega
  · obtain ⟨s, o', ht, ho', hs, hrel⟩ := mma_rel (Work.T L y) hinv h1
    refine ⟨?_, fun he => by rw [he] at h1; simp [Mma.Site.phase] at h1⟩
    rw [ht]
    rcases Nat.lt_trichotomy c.i i with hlt | heq | hgt
    · exact slotTime_lt hs (by simp only [Time.bandM, Time.span]; omega) (.inl hlt)
    · rw [heq] at hR ⊢
      exact slotTime_lt hs (by simp only [Time.bandM, Time.span]; omega)
        (.inr ⟨rfl, .inl (by omega)⟩)
    · have := uB_step (L := L) hgt
      omega
  · exfalso
    have hd := mma_done hpre hJ hrank h2
    have h0 := ord_of_phase c.site (by omega)
    simp only [Mma.relA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop, h0, Nat.not_lt_zero,
      false_and, ↓reduceIte] at hR
    have := uB_step (L := L) (show i < c.i by omega)
    omega

/-- **A loader thread at a poll site**: its successful polls of the polled empty barrier, and
the time of its poll. -/
theorem loader_wait {g : Nat} {d : Loader.D} {es : List Event} (hJ : Loader.Counts L g d es)
    (hinv : Loader.Inv L g d) (hn1 : 1 ≤ Work.n L) (hk : loaderKind d.site = .wait) :
    (∃ st : Fin 2, (loaderPollBar d).partner = .qEmpty st ∧ ∃ p o, p ≤ Work.T L g ∧ 2 ≤ o ∧
      okPolls (FBar.loc L (ctaOf L g) (.qEmpty st)) es = p ∧
      Time.loader (Work.n L) (Work.T L g) d = Time.slotTime (Work.n L) p 0 o) ∨
    (∃ U, (loaderPollBar d).partner = .kvEmpty ⟨U % 6, Nat.mod_lt _ (by decide)⟩ ∧
      okPolls (FBar.loc L (ctaOf L g) (.kvEmpty ⟨U % 6, Nat.mod_lt _ (by decide)⟩)) es =
        Loader.slotCount U (U % 6) ∧
      ((∃ u o, u < 2 * Work.n L ∧ U = Loader.uB L d.i + u ∧ d.i < Work.T L g ∧
          Time.loader (Work.n L) (Work.T L g) d = Time.slotTime (Work.n L) d.i (u / 2) o) ∨
        (∃ k, k < 6 ∧ U = Loader.uB L (Work.T L g) + k ∧
          Time.loader (Work.n L) (Work.T L g) d = Time.slotTime (Work.n L) (Work.T L g) 0 (2 * k))))
    := by
  have hring := hJ.ring.1
  have hitem := hinv.item
  have htrip := hinv.trip
  obtain ⟨site, i, t, s, ph, qp⟩ := d
  simp only at hring hitem htrip hk ⊢
  rcases site with _ | _ | u | u | u | ⟨u, j⟩ | ⟨u, j⟩ | k | _ | _ | _ | _ <;>
    simp only [loaderKind, reduceCtorEq] at hk
  · cases u
    · refine .inr ⟨Loader.uB L i, ?_, ?_, .inl ⟨0, _, by omega, rfl, hitem rfl, rfl⟩⟩
      · simp only [loaderPollBar, FBar.partner, Loader.kvB] at hring ⊢; congr 2; omega
      · rw [hJ.kvPoll]; rfl
    · refine .inl ⟨0, rfl, i, Time.bandL + 16 * 1 + 1, (hitem rfl).le, by decide, ?_, rfl⟩
      rw [hJ.qPoll]; rfl
    · refine .inl ⟨1, rfl, i, Time.bandL + 16 * 2 + 1, (hitem rfl).le, by decide, ?_, rfl⟩
      rw [hJ.qPoll]; simp [Loader.qPolled]
    · refine .inr ⟨Loader.uB L i + 1, ?_, ?_, .inl ⟨1, _, by omega, rfl, hitem rfl, rfl⟩⟩
      · simp only [loaderPollBar, FBar.partner, Loader.kvB] at hring ⊢; congr 2; omega
      · rw [hJ.kvPoll]; rfl
    · have ht2 := htrip rfl
      refine .inr ⟨Loader.uB L i + (2 + 2 * t), ?_, ?_,
        .inl ⟨2 + 2 * t, Time.bandL + 16 * 0 + 1, by omega, rfl, hitem rfl, ?_⟩⟩
      · simp only [loaderPollBar, FBar.partner, Loader.kvB] at hring ⊢; congr 2; omega
      · rw [hJ.kvPoll]; simp only [Loader.kvPolled]; congr 1; omega
      · simp only [Time.loader, Time.loaderUse, Time.loaderSlot, Time.loaderBand]
        congr 1; omega
    · have ht2 := htrip rfl
      refine .inr ⟨Loader.uB L i + (3 + 2 * t), ?_, ?_,
        .inl ⟨3 + 2 * t, Time.bandL + 16 * 1 + 1, by omega, rfl, hitem rfl, ?_⟩⟩
      · simp only [loaderPollBar, FBar.partner, Loader.kvB] at hring ⊢; congr 2; omega
      · rw [hJ.kvPoll]; simp only [Loader.kvPolled]; congr 1; omega
      · simp only [Time.loader, Time.loaderUse, Time.loaderSlot, Time.loaderBand]
        congr 1; omega
  · refine .inr ⟨Loader.uB L (Work.T L g) + k.val, ?_, ?_, .inr ⟨k.val, k.isLt, rfl, rfl⟩⟩
    · simp only [loaderPollBar, FBar.partner, Loader.kvB] at hring ⊢; congr 2; omega
    · rw [hJ.kvPoll]; rfl
  · refine .inl ⟨1, rfl, Work.T L g, 12, le_rfl, by decide, ?_, rfl⟩
    rw [hJ.qPoll]; rfl

end Lag

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

open Lag in
/-- **The field `LoaderPollFacts.lag`**. -/
theorem LoaderPollFacts_lag :
    ∀ {g y : Nat} {d : Loader.D}, g < L.threads → y < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.loader d))) → loaderKind d.site = .wait →
    warpOf L y = 12 → ctaOf L y = pairBase L g → SelfElected L X y →
    (X.tr y).countP (commitsTo ((loaderPollBar d).partner.loc L (ctaOf L y))) + 1 ≤
      okPolls ((loaderPollBar d).partner.loc L (ctaOf L g)) (X.tr g) →
    Lags L X y g (.inr (.loader d)) := by
  intro g y d hg hy hσ hk hw hcta hse hle hub
  obtain ⟨hJ, hinv⟩ := end_state hpre hX ht hub hg hσ
  change Loader.Counts L g d (X.tr g) at hJ
  change Loader.Inv L g d at hinv
  have hn1 := n_pos hpre
  have hT : Work.T L y = Work.T L g :=
    T_eq_of_pair hpre (by rw [hcta]; simp only [pairBase]; omega)
  have hrank : Mma.rank L y = 0 := by
    have h' : y / L.block = 2 * (ctaOf L g / 2) := hcta
    simp only [Mma.rank, h']
    omega
  have hW := fun (x : Nat) (h : x = Time.loader (Work.n L) (Work.T L g) d) =>
    (show stateTime L g (.inr (.loader d)) = x from h.symm)
  rcases loader_wait hJ hinv hn1 hk with ⟨st, hpb, p, o, hpT, ho, hp, htime⟩ |
    ⟨U, hpb, hp, hcase⟩
  · rw [hpb, hp] at hle
    have hS := hW _ htime.symm
    have hW0 : Time.base + 2 ≤ stateTime L g (.inr (.loader d)) := by
      rw [hS]; exact le_slotTime_of (by omega)
    refine lags_mma hpre hX ht hub hy hw (commitsTo ((FBar.qEmpty st).loc L (ctaOf L y))) p
      (stateTime L g (.inr (.loader d)) - 2) (by omega)
      (fun c es hk0 hJc hinvc hcnt => ?_) (by omega) (by omega)
    obtain ⟨j, rfl⟩ := hk0
    have h := hJc.qEmpty (electLead_of_self hse j) st
    change List.countP (commitsTo (FBar.loc L (ctaOf L y) _)) _ = _ at h
    rw [h] at hcnt
    simp only [Mma.cnt, Nat.zero_mul, Nat.zero_add, Nat.one_mul] at hcnt
    have hph : c.site.phase ≠ 2 := by
      intro h2
      have := mma_done hpre hJc hrank h2
      omega
    obtain ⟨h1, h2⟩ := mma_lt_item hinvc (i := p) (o := o) hph (fun _ => by omega)
    rw [hS]
    exact ⟨by omega, h2⟩
  · rw [hpb, hp] at hle
    rcases hcase with ⟨u, o, hu, hU, hiT, htime⟩ | ⟨k, hk6, hU, htime⟩
    · have hS := hW _ htime.symm
      have hU6 : 6 ≤ U := by
        simp only [Loader.slotCount] at hle; omega
      have hW0 : Time.base + 2 ≤ stateTime L g (.inr (.loader d)) := by
        rw [hS]
        have := le_slotTime_of (n := Work.n L) (i := d.i) (s := u / 2) (o := o) (x := Time.base)
          (by omega)
        by_cases hi0 : d.i = 0
        · subst hU
          rw [hi0] at hU6 ⊢
          simp only [Loader.uB, Nat.mul_zero, Nat.zero_add] at hU6
          unfold Time.slotTime Time.gslot
          simp only [Time.base, Time.span]
          omega
        · unfold Time.slotTime Time.gslot
          have : 1 ≤ d.i * (Work.n L + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
          simp only [Time.base, Time.span]
          omega
      refine lags_mma hpre hX ht hub hy hw
        (commitsTo ((FBar.kvEmpty ⟨U % 6, Nat.mod_lt _ (by decide)⟩).loc L (ctaOf L y)))
        (Loader.slotCount U (U % 6)) (stateTime L g (.inr (.loader d)) - 2) (by omega)
        (fun c es hk0 hJc hinvc hcnt => ?_) (by omega) (by omega)
      obtain ⟨j, rfl⟩ := hk0
      have h := hJc.kvEmpty (electLead_of_self hse j) ⟨U % 6, Nat.mod_lt _ (by decide)⟩
      change List.countP (commitsTo (FBar.loc L (ctaOf L y) _)) _ = _ at h
      rw [h] at hcnt
      have hR : Mma.cnt L Mma.relA 2 0 c + 6 ≤ Loader.uB L d.i + u := by
        simp only [Mma.slots, Loader.slotCount] at hcnt; omega
      obtain ⟨h1, h2⟩ := mma_kv_lt hpre hJc hinvc hrank (o := o) (by rw [hT]; exact hiT) hu hR
      rw [hS]
      exact ⟨by omega, h2⟩
    · have hS := hW _ htime.symm
      have hTp : 1 ≤ Work.T L g := by
        by_contra h0
        have : Work.T L g = 0 := by omega
        rw [this] at hU
        simp only [Loader.uB, Nat.mul_zero, Nat.zero_add] at hU
        simp only [Loader.slotCount] at hle
        omega
      have hW0 : Time.base + 2 ≤ stateTime L g (.inr (.loader d)) := by
        rw [hS]
        unfold Time.slotTime Time.gslot
        have : 1 ≤ Work.T L g * (Work.n L + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
        simp only [Time.base, Time.span]
        omega
      refine lags_mma hpre hX ht hub hy hw
        (commitsTo ((FBar.kvEmpty ⟨U % 6, Nat.mod_lt _ (by decide)⟩).loc L (ctaOf L y)))
        (Loader.slotCount U (U % 6)) (stateTime L g (.inr (.loader d)) - 2) (by omega)
        (fun c es hk0 hJc hinvc hcnt => ?_) (by omega) (by omega)
      obtain ⟨j, rfl⟩ := hk0
      have h := hJc.kvEmpty (electLead_of_self hse j) ⟨U % 6, Nat.mod_lt _ (by decide)⟩
      change List.countP (commitsTo (FBar.loc L (ctaOf L y) _)) _ = _ at h
      rw [h, rel_eq] at hcnt
      have hph : c.site.phase ≠ 2 := by
        intro h2
        have hd := mma_done hpre hJc hrank h2
        have h0 := ord_of_phase c.site (by omega)
        simp only [Mma.slots, Loader.slotCount, Mma.relA, Mma.Site.after, Mma.Site.inTrip,
          Mma.Site.loop, h0, Nat.not_lt_zero, false_and, ↓reduceIte] at hcnt
        rcases Nat.lt_or_ge (Work.T L g) c.i with hlt | hge
        · have := uB_step (L := L) hlt; omega
        · rw [show c.i = Work.T L g by omega] at hcnt; omega
      have hci : c.site.phase = 1 → c.i < Work.T L g := fun h1 => by
        have := (Work.mma_work_lt (g := y) hpre).mp (hinvc.i (itemSite_of_phase _ h1)).1
        omega
      obtain ⟨h1, h2⟩ := mma_lt_item hinvc (i := Work.T L g) (o := 2 * k) hph hci
      rw [hS]
      exact ⟨by omega, h2⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsLagsReady)
/-! # Producer lag at the P-ready polls (`PReadyPollFacts.lag_soft`, `lag_corr`,
`P2PollFacts.lag_soft`)

An MMA thread at `pWait k` or `p2Wait k _` of item `i` in trip `t` (the last trip `n - 1` after
the loop) has made `n i + t` successful polls of the polled object (`Mma.Counts.pReady`,
`pReady2`), and polls in band M of slot `t + 1` of item `i` (`mma_ready`).

* A softmax thread of the stage with at most `n i + t` arrivals (`Softmax.Counts.pReady`,
  `pReady2`: `n i' + pPos`, `n i' + p2Pos`) is in an earlier item or, in item `i`, has not made
  its arrival of tile `t` (`tileNo + afterP ≤ t`): it is in band S of a slot at most `t`
  (`soft_ready_lt`).
* A correction thread with at most `n i + t` O-free arrivals of the stage
  (`Correction.Counts.free`: `n i' + freePos`, counting the initial arrival) has not made the
  arrival of trip `t - 1` of item `i` (the end of item `i - 1`, or the initial one, for `t = 0`):
  it is in a slot at most `t` of item `i`, an earlier item, or before the items
  (`corr_free_lt`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow Progress PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Lag

/-- **A softmax state that has not made its P-ready arrival (or its elected arrival) of tile
`t` of item `i`** (`t < n`, `i` an item of the cluster) is before band M of slot `t + 1` of item
`i`, and not at its exit. -/
theorem soft_ready_lt {y : Nat} {c : Softmax.D} (hinv : Softmax.Inv L y c) (hn1 : 1 ≤ Work.n L)
    {st i t o : Nat} (hst : st < 2) (ht : t + 1 ≤ Work.n L) (hiT : i < Softmax.items L y)
    (hc : c.i < i ∨ c.i = i ∧ (Softmax.pPos c ≤ t ∨ Softmax.p2Pos c ≤ t)) :
    Time.softmax (Work.n L) (Work.T L y) st c + 1 < Time.slotTime (Work.n L) i (t + 1) o ∧
      c.site ≠ .exit := by
  have hn : Softmax.trips L = Work.n L := rfl
  obtain ⟨site, ci, ct⟩ := c
  have htrip := hinv.trip
  have htail := hinv.tail
  have hlast := hinv.last
  have hitem := hinv.item
  simp only [hn] at htrip htail hlast hitem hc ⊢
  rcases site with _ | _ | w | lp | ⟨lp, cc⟩ | ⟨lp, cc⟩ | _ | j | ⟨lp, cc⟩ | ⟨lp, cc⟩ | lp |
    lp | lp | lp | _ | _ | _
  all_goals (try rcases Softmax.fin4_cases w with rfl | rfl | rfl | rfl)
  all_goals (try rcases Softmax.fin4_cases cc with rfl | rfl | rfl | rfl)
  all_goals (try rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl)
  all_goals (try cases lp)
  all_goals first
    | (simp at htail
       omega)
    | (refine ⟨?_, by simp⟩
       simp only [Softmax.Site.inTrip, Softmax.Site.tile0, Softmax.Site.inItem, Softmax.pPos,
         Softmax.p2Pos, Softmax.tileNo, Softmax.Site.afterP, Softmax.Site.afterP2,
         Time.softmax, Time.softSlot, Bool.false_eq_true, Bool.true_or, Bool.or_true,
         Bool.or_false, decide_true, decide_false, reduceCtorEq, ↓reduceIte,
         forall_const, true_or, or_true, Fin.isValue,
         Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceLT] at htrip hlast hitem hc ⊢
       refine slotTime_lt ?_ ?_ ?_ <;>
         (try simp only [Time.bandS, Time.span]) <;> omega)
    | (refine ⟨lt_of_lt_of_le ?_ (fixed_le_slotTime le_rfl), ?_⟩ <;>
        simp [Time.softmax, Time.base, Time.regT, Time.bar0T])

/-- **A correction state with at most `n i + t` O-free arrivals of stage `st`** (`t < n`, `i` an
item of the cluster) is before band M of slot `t + 1` of item `i`, and not at its exit. -/
theorem corr_free_lt {y : Nat} {c : Correction.D} (hinv : Correction.Inv L y c)
    (hn1 : 1 ≤ Work.n L) {st i t o : Nat} (hst : st < 2) (ht : t + 1 ≤ Work.n L)
    (hiT : i < Correction.items L y)
    (hc : c.i < i ∨ c.i = i ∧ Correction.freePos L st c ≤ t) :
    Time.correction (Work.n L) (Work.T L y) c + 1 < Time.slotTime (Work.n L) i (t + 1) o ∧
      c.site ≠ .exit := by
  have hn : Correction.trips L = Work.n L := rfl
  obtain ⟨site, ci, ct, aw, a⟩ := c
  have htrip := hinv.trip
  have htail := hinv.tail
  simp only at htrip htail hc ⊢
  rw [hn] at htrip
  rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl
  all_goals
    rcases site with _ | _ | st' | ⟨st', gen⟩ | a | st' | st' | ⟨st', j⟩ | ⟨st', j⟩ | ⟨st', j⟩ |
      st' | ⟨st', fin⟩ | st' | st' | st' | ⟨st', j⟩ | ⟨st', j⟩ | ⟨st', j, hh, el⟩ | st' | st' | _ |
      _ | _
  all_goals (try rcases Store.fin2_cases st' with rfl | rfl)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals (try rcases fin6_cases a with rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals (try have := j.isLt)
  all_goals (try have := hh.isLt)
  all_goals (try have := el.isLt)
  all_goals first
    | (simp [Correction.Site.inItem] at htail
       omega)
    | (refine ⟨?_, by simp⟩
       simp only [Correction.Site.inTrip, Correction.freePos, Time.correction, Fin.val_zero,
         Fin.val_one, Fin.isValue, Bool.false_eq_true, ↓reduceIte, forall_const, hn,
         Nat.one_ne_zero] at htrip hc ⊢
       refine slotTime_lt ?_ ?_ ?_ <;>
         (try simp only [Time.bandC, Time.span]) <;> omega)
    | (refine ⟨lt_of_lt_of_le ?_ (fixed_le_slotTime le_rfl), ?_⟩ <;>
        simp [Time.correction, Time.base, Time.regT, Time.bar0T, Time.freeT])

/-- **An MMA thread at a P-ready poll** of item `i` in trip `t` has `n i + t` successful polls
of the polled object, `t < n`, `i` is an item of the cluster, and the poll is in band M of slot
`t + 1`. -/
theorem mma_ready (hpre : Pre P L mem0) {g : Nat} {d : Mma.D} {es : List Event}
    (hJ : Mma.Counts L g d es) (hinv : Mma.Inv L g d) {k : Fin 4}
    (hs : d.site = .pWait k ∨ ∃ lead, d.site = .p2Wait k lead) :
    d.t + 1 ≤ Work.n L ∧ d.i < Work.T L g ∧
      (d.site = .pWait k →
        okPolls (Mma.bar L g (.pReady (Mma.stOf k))) es = Work.n L * d.i + d.t) ∧
      (∀ lead, d.site = .p2Wait k lead →
        okPolls (Mma.bar L g (.pReady2 (Mma.stOf k))) es = Work.n L * d.i + d.t) ∧
      Time.mma (Work.n L) (Work.T L g) d =
        Time.slotTime (Work.n L) d.i (d.t + 1) (Time.bandM + Time.mmaOff d.site) := by
  have hn : Mma.trips L = Work.n L := rfl
  have hp := hJ.pReady (Mma.stOf k)
  have hp2 := hJ.pReady2 (Mma.stOf k)
  have htrip := hinv.trip
  have hi := hinv.i
  have hph : d.site.phase = 1 := by rcases hs with h | ⟨_, h⟩ <;> rw [h] <;> rfl
  have hT := mma_time (Work.n L) (Work.T L g) d hph
  obtain ⟨site, i, t, b⟩ := d
  simp only [Mma.cnt, Nat.one_mul, Nat.add_zero, hn] at hp hp2 htrip hi hT ⊢
  unfold Mma.TripOk at htrip
  rw [hn] at htrip
  have hiT := (Work.mma_work_lt hpre).mp (hi (itemSite_of_phase _ hph)).1
  rcases hs with rfl | ⟨lead, rfl⟩
  · refine ⟨?_, hiT, fun _ => ?_, (fun _ h => by cases h), ?_⟩ <;> fin_cases k <;>
      simp [Mma.region, Mma.pA, Mma.Site.inTrip, Mma.Site.after, Mma.Site.loop, Mma.Site.ord,
        Mma.pOrd, Mma.stOf, Time.mmaAt] at htrip hp hT ⊢ <;>
      first | omega | (rw [hT]; congr 1; omega)
  · refine ⟨?_, hiT, (fun h => by cases h), fun _ _ => ?_, ?_⟩ <;> fin_cases k <;>
      simp [Mma.region, Mma.p2A, Mma.Site.inTrip, Mma.Site.after, Mma.Site.loop, Mma.Site.ord,
        Mma.p2Ord, Mma.stOf, Time.mmaAt] at htrip hp2 hT ⊢ <;>
      first | omega | (rw [hT]; congr 1; omega)

end Lag

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- The waiter's facts at a P-ready poll, from its end state: `n i + t` successful polls of the
object, `t < n`, `i < T`, and its time in band M of slot `t + 1` of item `i`. -/
theorem Lag.ready_waiter (hub : ¬ HasUb X) {g : Nat} {d : Mma.D} {k : Fin 4} {b : FBar}
    (hg : g < L.threads) (hσ : St L X g (X.tr g).length = some (some (.inr (.mma d))))
    (hs : d.site = .pWait k ∧ b = .pReady (Mma.stOf k) ∨
      ∃ lead, d.site = .p2Wait k lead ∧ b = .pReady2 (Mma.stOf k)) :
    d.t + 1 ≤ Work.n L ∧ d.i < Work.T L g ∧
      okPolls (b.loc L (ctaOf L g)) (X.tr g) = Work.n L * d.i + d.t ∧
      stateTime L g (.inr (.mma d)) =
        Time.slotTime (Work.n L) d.i (d.t + 1) (Time.bandM + Time.mmaOff d.site) := by
  obtain ⟨hJ, hinv⟩ := Lag.end_state hpre hX ht hub hg hσ
  change Mma.Counts L g d (X.tr g) at hJ
  replace hinv : Mma.Inv L g d := hinv.1
  rcases hs with ⟨hs, rfl⟩ | ⟨lead, hs, rfl⟩
  · obtain ⟨h1, h2, h3, -, h5⟩ := Lag.mma_ready hpre hJ hinv (.inl hs)
    exact ⟨h1, h2, h3 hs, h5⟩
  · obtain ⟨h1, h2, -, h4, h5⟩ := Lag.mma_ready hpre hJ hinv (.inr ⟨lead, hs⟩)
    exact ⟨h1, h2, h4 lead hs, h5⟩

open Lag in
/-- **The field `PReadyPollFacts.lag_soft`**. -/
theorem PReadyPollFacts_lag_soft :
    ∀ {g y : Nat} {d : Mma.D} {k : Fin 4}, g < L.threads → y < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.mma d))) → d.site = .pWait k →
    leadCta (ctaOf L y) = ctaOf L g → warpOf L y < 8 → warpOf L y / 4 = k.val % 2 →
    arrivals (pReadyBar L (ctaOf L g) (k.val % 2)) (X.tr y) ≤
      okPolls (pReadyBar L (ctaOf L g) (k.val % 2)) (X.tr g) →
      Lags L X y g (.inr (.mma d)) := by
  intro g y d k hg hy hσ hs hlead hw hst hle hub
  obtain ⟨ht1, hiT, hp, hW⟩ :=
    ready_waiter hpre hX ht hub (b := .pReady (Mma.stOf k)) hg hσ (.inl ⟨hs, rfl⟩)
  change okPolls (pReadyBar L (ctaOf L g) (k.val % 2)) (X.tr g) = _ at hp
  have hT : Work.T L y = Work.T L g :=
    T_eq_of_pair hpre (by simp only [leadCta] at hlead; omega)
  have hn1 := n_pos hpre
  have hW0 : Time.base + 2 ≤ stateTime L g (.inr (.mma d)) := by
    rw [hW]; exact le_slotTime_of (by simp only [Time.bandM, Time.base]; omega)
  refine lags_soft hpre hX ht hub hy hw (arrivesOn (pReadyBar L (ctaOf L g) (k.val % 2)))
    (Work.n L * d.i + d.t + 1) (stateTime L g (.inr (.mma d)) - 2) (by omega)
    (fun c es _ hJc hinvc hcnt => ?_) (by change arrivals _ _ < _; omega) (by omega)
  have h := hJc.pReady
  have hl : Softmax.leadLoc L y (144 + 8 * Softmax.stOf L y) =
      pReadyBar L (ctaOf L g) (k.val % 2) := by
    simp only [Softmax.leadLoc, pReadyBar, Softmax.sb, Softmax.stOf, hst]
    simp only [leadCta] at hlead
    congr 1
    omega
  rw [hl] at h
  change es.countP _ = _ at h
  have hn : Softmax.trips L = Work.n L := rfl
  rw [hn] at h
  have hlt := mul_add_lt (m := Work.n L) (a := c.i) (b := d.i) (x := Softmax.pPos c)
    (y := d.t + 1) ht1 (by omega)
  obtain ⟨h1, h2⟩ := soft_ready_lt hinvc hn1 (st := Softmax.stOf L y)
    (o := Time.bandM + Time.mmaOff d.site) (by simp only [Softmax.stOf]; omega) ht1
    (by simp only [Softmax.items]; rw [hT]; exact hiT) (by omega)
  rw [hW]
  exact ⟨by omega, h2⟩

open Lag in
/-- **The field `PReadyPollFacts.lag_corr`**. -/
theorem PReadyPollFacts_lag_corr :
    ∀ {g y : Nat} {d : Mma.D} {k : Fin 4}, g < L.threads → y < L.threads →
    St L X g (X.tr g).length = some (some (.inr (.mma d))) → d.site = .pWait k →
    leadCta (ctaOf L y) = ctaOf L g → 8 ≤ warpOf L y → warpOf L y < 12 →
    arrivals (pReadyBar L (ctaOf L g) (k.val % 2)) (X.tr y) ≤
      okPolls (pReadyBar L (ctaOf L g) (k.val % 2)) (X.tr g) →
      Lags L X y g (.inr (.mma d)) := by
  intro g y d k hg hy hσ hs hlead hw1 hw2 hle hub
  obtain ⟨ht1, hiT, hp, hW⟩ :=
    ready_waiter hpre hX ht hub (b := .pReady (Mma.stOf k)) hg hσ (.inl ⟨hs, rfl⟩)
  change okPolls (pReadyBar L (ctaOf L g) (k.val % 2)) (X.tr g) = _ at hp
  have hT : Work.T L y = Work.T L g :=
    T_eq_of_pair hpre (by simp only [leadCta] at hlead; omega)
  have hn1 := n_pos hpre
  have hW0 : Time.base + 2 ≤ stateTime L g (.inr (.mma d)) := by
    rw [hW]; exact le_slotTime_of (by simp only [Time.bandM, Time.base]; omega)
  have hk2 : k.val % 2 < 2 := Nat.mod_lt _ (by decide)
  refine lags_corr hpre hX ht hub hy ⟨hw1, hw2⟩
    (arrivesOn (pReadyBar L (ctaOf L g) (k.val % 2))) (Work.n L * d.i + d.t + 1)
    (stateTime L g (.inr (.mma d)) - 2) (by omega) (fun c es _ hJc hinvc hcnt => ?_)
    (by change arrivals _ _ < _; omega) (by omega)
  have h := hJc.free (k.val % 2) hk2
  have hl : Correction.leadLoc L y (144 + 8 * (k.val % 2)) =
      pReadyBar L (ctaOf L g) (k.val % 2) := by
    simp only [Correction.leadLoc, pReadyBar, Correction.sb]
    simp only [leadCta] at hlead
    congr 1
    omega
  rw [hl] at h
  change es.countP _ = _ at h
  have hn : Correction.trips L = Work.n L := rfl
  rw [hn] at h
  have hlt := mul_add_lt (m := Work.n L) (a := c.i) (b := d.i)
    (x := Correction.freePos L (k.val % 2) c) (y := d.t + 1) ht1 (by omega)
  obtain ⟨h1, h2⟩ := corr_free_lt hinvc hn1 (o := Time.bandM + Time.mmaOff d.site) hk2 ht1
    (by rw [Correction.items_eq, hT]; exact hiT) (by omega)
  rw [hW]
  exact ⟨by omega, h2⟩

open Lag in
/-- **The field `P2PollFacts.lag_soft`**. -/
theorem P2PollFacts_lag_soft :
    ∀ {g y : Nat} {d : Mma.D} {k : Fin 4} {lead : Bool}, g < L.threads →
    y < L.threads → St L X g (X.tr g).length = some (some (.inr (.mma d))) →
    d.site = .p2Wait k lead → leadCta (ctaOf L y) = ctaOf L g → warpOf L y < 8 →
    warpOf L y / 4 = k.val % 2 → SelfElected L X y →
    arrivals (pReady2Bar L (ctaOf L g) (k.val % 2)) (X.tr y) ≤
      okPolls (pReady2Bar L (ctaOf L g) (k.val % 2)) (X.tr g) →
      Lags L X y g (.inr (.mma d)) := by
  intro g y d k lead hg hy hσ hs hlead hw hst hse hle hub
  obtain ⟨ht1, hiT, hp, hW⟩ :=
    ready_waiter hpre hX ht hub (b := .pReady2 (Mma.stOf k)) hg hσ (.inr ⟨lead, hs, rfl⟩)
  change okPolls (pReady2Bar L (ctaOf L g) (k.val % 2)) (X.tr g) = _ at hp
  have hT : Work.T L y = Work.T L g :=
    T_eq_of_pair hpre (by simp only [leadCta] at hlead; omega)
  have hn1 := n_pos hpre
  have hW0 : Time.base + 2 ≤ stateTime L g (.inr (.mma d)) := by
    rw [hW]; exact le_slotTime_of (by simp only [Time.bandM, Time.base]; omega)
  refine lags_soft hpre hX ht hub hy hw (arrivesOn (pReady2Bar L (ctaOf L g) (k.val % 2)))
    (Work.n L * d.i + d.t + 1) (stateTime L g (.inr (.mma d)) - 2) (by omega)
    (fun c es hk0 hJc hinvc hcnt => ?_) (by change arrivals _ _ < _; omega) (by omega)
  obtain ⟨j, rfl⟩ := hk0
  have h := hJc.pReady2 (electLead_of_self hse j)
  have hl : Softmax.leadLoc L y (160 + 8 * Softmax.stOf L y) =
      pReady2Bar L (ctaOf L g) (k.val % 2) := by
    simp only [Softmax.leadLoc, pReady2Bar, Softmax.sb, Softmax.stOf, hst]
    simp only [leadCta] at hlead
    congr 1
    omega
  rw [hl] at h
  change List.countP _ _ = _ at h
  have hn : Softmax.trips L = Work.n L := rfl
  rw [hn] at h
  have hlt := mul_add_lt (m := Work.n L) (a := c.i) (b := d.i) (x := Softmax.p2Pos c)
    (y := d.t + 1) ht1 (by omega)
  obtain ⟨h1, h2⟩ := soft_ready_lt hinvc hn1 (st := Softmax.stOf L y)
    (o := Time.bandM + Time.mmaOff d.site) (by simp only [Softmax.stOf]; omega) ht1
    (by simp only [Softmax.items]; rw [hT]; exact hiT) (by omega)
  rw [hW]
  exact ⟨by omega, h2⟩
end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsPollsMma)
/-! # The MMA lane's polls

The `poll` fields of the MMA warp's poll classes (`MmaRingPollFacts`, `PReadyPollFacts`,
`P2PollFacts`, `HandshakePollFacts`): an MMA lane at a poll site polls the site's barrier
(`Mma.pollBar`) of its CTA with the site's parity (`Mma.site_event`, `wait_ev`), which is that of
its successful polls of the barrier (`Mma.Counts`: `qFull`, `kvFull`, `pReady`, `pReady2`,
`dealloc`, with the trip register's range `Mma.Inv.trip`). The poll sites of an item are the
leader CTA's (`Mma.Inv.i`), after the warp's `bar.sync 2` (`Mma.Counts.bar2`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- An MMA poll site's event is a wait on the site's barrier with the site's parity. -/
theorem mma_poll_site (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) {d : Mma.D}
    {B : FBar} (hB : Mma.pollBar L d = some B) :
    (∀ t ins, (code L g).AtD (.inr (.mma d)) t → (code L g).inv (.inr (.mma d)) →
      kernel.code[(code L g).pc (.inr (.mma d))]? = some ins → ∀ f,
        eventTmpl asms L g t ins.op ≠ .ub f) ∧
    ∀ t ins, (code L g).AtD (.inr (.mma d)) t → (code L g).inv (.inr (.mma d)) →
      kernel.code[(code L g).pc (.inr (.mma d))]? = some ins → ∀ l p ok acq sc u,
      Fires ((code L g).pc (.inr (.mma d))) (eventTmpl asms L g t ins.op)
        ⟨(code L g).pc (.inr (.mma d)), .wait l p ok acq sc⟩ (some u) →
        l = Mma.bar L g B ∧ p = Mma.pollPar L d := by
  refine ⟨fun t ins hat hi hc f hf => ?_, fun t ins hat hi hc l p ok acq sc u hfire => ?_⟩
  · have hfu : Fires d.site.pc (eventTmpl asms L g t ins.op) ⟨d.site.pc, .ub f⟩ none := by
      rw [hf]
      exact ⟨rfl, rfl⟩
    have hev := Mma.site_event hpre hg hat hi hc hfu
    obtain ⟨site, i, tt, base⟩ := d
    cases site <;> simp [Mma.pollBar] at hB <;> simp [Mma.Ev] at hev
  · obtain ⟨B', hB', hl, hp⟩ := wait_ev (Mma.site_event hpre hg hat hi hc hfire) rfl
    rw [hB] at hB'
    obtain rfl := Option.some.inj hB'
    exact ⟨hl, hp⟩

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

/-- The common part of an MMA poll: `PollsOn` of the site's barrier, from the parity relation of
the role's counts at the trace's end. -/
theorem mma_pollsOn (ht : V5.Frame.Tracked (code L) X) {g : Nat} {d : Mma.D} {B : FBar} {δ : Nat}
    (hg : g < L.threads) (hσ : St L X g (X.tr g).length = some (some (.inr (.mma d))))
    (hk : mmaKind d.site = .wait) (hB : Mma.pollBar L d = some B)
    (hpar : Mma.Counts L g d (X.tr g) → Mma.Inv L g d →
      Mma.pollPar L d % 2 = (okPolls (B.loc L (ctaOf L g)) (X.tr g) + δ) % 2) :
    PollsOn L X g (B.loc L (ctaOf L g)) δ := by
  obtain ⟨hub, hev⟩ := mma_poll_site hpre hg hB
  refine pollsOn_of_end hpre hX ht hg hσ hk (fun _ t ins hat hi hc => hub t ins hat hi hc)
    (fun hJ t ins hat hi hc l p ok acq sc u hf => ?_)
  obtain ⟨rfl, rfl⟩ := hev t ins hat hi hc l p ok acq sc u hf
  exact ⟨rfl, hpar hJ hi.1⟩

/-- The MMA lane at an item site is the leader CTA's lane of warp 12, past its `bar.sync 2`. -/
theorem mma_item_state (ht : V5.Frame.Tracked (code L) X) (hok : Cross.SitesTmplOk L) {g : Nat}
    {d : Mma.D} (hg : g < L.threads) (hσ : St L X g (X.tr g).length = some (some (.inr (.mma d))))
    (hs : Mma.ItemSite d.site) :
    warpOf L g = 12 ∧ ctaOf L g % 2 = 0 ∧
      ∃ j pc, X.get (g, j) = some ⟨pc, .bar 2 (some 416) .sync⟩ := by
  have hw := Cross.role_of_state hpre hX hg hσ
  obtain ⟨hJ, hi⟩ := end_good hpre hX ht hok hg hσ
  have hJ' : Mma.Counts L g d ((X.tr g).take (X.tr g).length) := by
    rw [List.take_length]; exact hJ
  have hi' : Mma.Inv L g d := hi.1
  have hr := (hi'.i hs).2
  have hb : 0 < Mma.bar2A d.site := by
    obtain ⟨site, _⟩ := d
    cases site <;> simp_all [Mma.ItemSite, Mma.bar2A]
  obtain ⟨b, -, pc, hb, -⟩ := bar2_nth hJ' hb
  exact ⟨hw, by simpa [Mma.rank, ctaOf] using hr, b, pc, hb⟩

/-- **`MmaRingPollFacts.poll`**. -/
theorem MmaRingPollFacts_poll (ht : V5.Frame.Tracked (code L) X) (hok : Cross.SitesTmplOk L) :
    ∀ {g : Nat} {d : Mma.D}, g < L.threads →
      St L X g (X.tr g).length = some (some (.inr (.mma d))) →
      ((∃ k, d.site = .qWait k) ∨ ∃ k, d.site = .kvWait k) →
      ctaOf L g % 2 = 0 ∧ warpOf L g = 12 ∧
        (∃ j pc, X.get (g, j) = some ⟨pc, .bar 2 (some 416) .sync⟩) ∧
        ∀ b, Mma.pollBar L d = some b → PollsOn L X g (b.loc L (ctaOf L g)) 0 := by
  intro g d hg hσ hs
  have hitem : Mma.ItemSite d.site := by
    rcases hs with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk] <;> trivial
  obtain ⟨hw, hc, hbar⟩ := mma_item_state hpre hX ht hok hg hσ hitem
  refine ⟨hc, hw, hbar, fun b hB => ?_⟩
  have hk : mmaKind d.site = .wait := by
    rcases hs with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk] <;> rfl
  refine mma_pollsOn hpre hX ht hg hσ hk hB fun hJ hi => ?_
  obtain ⟨site, ii, tt, base⟩ := d
  rcases hs with ⟨kk, hk'⟩ | ⟨kk, hk'⟩ <;> simp only at hk' <;> subst hk' <;>
    simp only [Mma.pollBar, Option.some.injEq] at hB <;> subst hB
  · rw [Nat.add_zero]
    change _ = okPolls (Mma.bar L g (.qFull kk)) _ % 2
    rw [hJ.qFull]
    fin_cases kk <;> simp [Mma.pollPar, Mma.cnt, Mma.qA, Mma.Site.after, Mma.Site.ord, Mma.qOrd]
  · rw [Nat.add_zero]
    change _ = okPolls (Mma.bar L g (.kvFull _)) _ % 2
    rw [hJ.kvFull, Mma.kv_cnt]
    simp only [Mma.pollPar, Mma.kvPar, Mma.slots, Mma.slotOf, Mma.kvSlot]
    omega

/-- **`PReadyPollFacts.poll`**. -/
theorem PReadyPollFacts_poll (ht : V5.Frame.Tracked (code L) X) (hok : Cross.SitesTmplOk L) :
    ∀ {g : Nat} {d : Mma.D} {k : Fin 4}, g < L.threads →
      St L X g (X.tr g).length = some (some (.inr (.mma d))) → d.site = .pWait k →
        warpOf L g = 12 ∧ leadCta (ctaOf L g) = ctaOf L g ∧
          PollsOn L X g (pReadyBar L (ctaOf L g) (k.val % 2)) 0 := by
  intro g d k hg hσ hs
  obtain ⟨hw, hc, -⟩ := mma_item_state hpre hX ht hok hg hσ (by rw [hs]; trivial)
  refine ⟨hw, by simp only [leadCta]; omega, ?_⟩
  have hB : Mma.pollBar L d = some (.pReady (Mma.stOf k)) := by simp [Mma.pollBar, hs]
  refine mma_pollsOn hpre hX ht hg hσ (by rw [hs]; rfl) hB fun hJ hi => ?_
  rw [Nat.add_zero]
  change _ = okPolls (Mma.bar L g (.pReady (Mma.stOf k))) _ % 2
  rw [hJ.pReady]
  have htr := hi.trip
  obtain ⟨site, ii, tt, base⟩ := d
  simp only at hs
  subst hs
  fin_cases k <;> simp [Mma.TripOk, Mma.region] at htr <;>
    simp [Mma.pollPar, Mma.pPar, Mma.pBase, Mma.cnt, Mma.pA, Mma.Site.after, Mma.Site.inTrip,
      Mma.Site.loop, Mma.Site.ord, Mma.pOrd, Mma.stOf]

/-- **`P2PollFacts.poll`**. -/
theorem P2PollFacts_poll (ht : V5.Frame.Tracked (code L) X) (hok : Cross.SitesTmplOk L) :
    ∀ {g : Nat} {d : Mma.D} {k : Fin 4} {lead : Bool}, g < L.threads →
      St L X g (X.tr g).length = some (some (.inr (.mma d))) → d.site = .p2Wait k lead →
        warpOf L g = 12 ∧ leadCta (ctaOf L g) = ctaOf L g ∧
          PollsOn L X g (pReady2Bar L (ctaOf L g) (k.val % 2)) 0 := by
  intro g d k lead hg hσ hs
  obtain ⟨hw, hc, -⟩ := mma_item_state hpre hX ht hok hg hσ (by rw [hs]; trivial)
  refine ⟨hw, by simp only [leadCta]; omega, ?_⟩
  have hB : Mma.pollBar L d = some (.pReady2 (Mma.stOf k)) := by simp [Mma.pollBar, hs]
  refine mma_pollsOn hpre hX ht hg hσ (by rw [hs]; rfl) hB fun hJ hi => ?_
  rw [Nat.add_zero]
  change _ = okPolls (Mma.bar L g (.pReady2 (Mma.stOf k))) _ % 2
  rw [hJ.pReady2]
  have htr := hi.trip
  obtain ⟨site, ii, tt, base⟩ := d
  simp only at hs
  subst hs
  fin_cases k <;> simp [Mma.TripOk, Mma.region] at htr <;>
    simp [Mma.pollPar, Mma.pPar, Mma.pBase, Mma.cnt, Mma.p2A, Mma.Site.after, Mma.Site.inTrip,
      Mma.Site.loop, Mma.Site.ord, Mma.p2Ord, Mma.stOf]

/-- **`HandshakePollFacts.poll`**. -/
theorem HandshakePollFacts_poll (ht : V5.Frame.Tracked (code L) X) (hok : Cross.SitesTmplOk L) :
    ∀ {g : Nat} {d : Mma.D}, g < L.threads →
      St L X g (X.tr g).length = some (some (.inr (.mma d))) → d.site = .waitDealloc →
        PollsOn L X g (FBar.loc L (ctaOf L g) .dealloc) 0 ∧
          okPolls (FBar.loc L (ctaOf L g) .dealloc) (X.tr g) = 0 := by
  intro g d hg hσ hs
  have hzero : Mma.Counts L g d (X.tr g) →
      okPolls (FBar.loc L (ctaOf L g) .dealloc) (X.tr g) = 0 := fun hJ => by
    have := hJ.dealloc
    rw [hs] at this
    exact this
  have hB : Mma.pollBar L d = some .dealloc := by simp [Mma.pollBar, hs]
  refine ⟨mma_pollsOn hpre hX ht hg hσ (by rw [hs]; rfl) hB fun hJ _ => ?_,
    hzero (end_good hpre hX ht hok hg hσ).1⟩
  rw [hzero hJ]
  simp [Mma.pollPar, hs]

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsMmaRingCommits)
/-! # The MMA lanes' commits to a ring empty barrier, against a lane's polls of its full barrier

The field `MmaRingPollFacts.commits`: a lane `y` of the waiter's warp with no more elections than
the waiter has committed to the partner empty barrier of the polled full barrier no more often
than the waiter's successful polls of it.

Suppose `y` made one more such commit. That commit (`exists_nthEv`) is at an MMA commit state
(`commit_state`) of the elected lane (`lead_of_site`), whose count of earlier commits to the
barrier is the waiter's count of successful polls. By the role's counts (`Mma.Counts`: `qEmpty`,
`kvEmpty` against `qFull`, `kvFull`), the commit releases the Q stage or the ring use the waiter
polls for (`Mma.rel_cnt`, `Mma.kv_cnt`; the ring use numbers of one slot are told apart by
their count, `slots`). The commit of a use comes after the use's poll and two more elections in
program order (`q_gap`, `kv_gap`), so `y` made more elections before the commit than the waiter
made in all (`Mma.Counts.elects`), against the premise. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Mma

/-- The item of an affine count with a remainder below the step. -/
theorem affine_inj {m a b i j : Nat} (ha : a < m) (hb : b < m) (h : m * i + a = m * j + b) :
    i = j := by
  have hm : 0 < m := by omega
  have h1 : (m * i + a) / m = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ha, Nat.zero_add]
  have h2 : (m * j + b) / m = j := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hb, Nat.zero_add]
  rw [← h1, ← h2, h]

/-- The commit of Q stage `k` of an item comes after the item's poll of the stage and more
elections. -/
theorem q_gap {L : Launch} {d dx : D} {k : Fin 2} {c : Fin 12} (hs : d.site = .qWait k)
    (hx : dx.site = .commit c) (hc : cBar L dx c = .qEmpty k) (htr : TripOk L dx)
    (heq : cnt L (qeA k) 0 1 dx = cnt L (qA k) 0 1 d) :
    cnt L elA 8 4 d < cnt L elA 8 4 dx := by
  obtain ⟨site, i, t, b⟩ := d
  obtain ⟨sx, ix, tx, bx⟩ := dx
  simp only at hs hx heq htr hc ⊢
  subst hs hx
  fin_cases k <;> fin_cases c <;> simp [cBar] at hc <;> simp [TripOk, region] at htr <;>
    simp [cnt, qeA, qA, elA, Site.after, Site.inTrip, Site.loop, Site.ord, elCOrd,
      qOrd] at heq ⊢ <;>
    subst heq <;> omega

/-- The commit of a ring use comes after its poll and more elections. -/
theorem kv_gap {L : Launch} {d dx : D} {k : Fin 4} {c : Fin 12} (hs : d.site = .kvWait k)
    (hx : dx.site = .commit c) (hk : cKind c = 2) (hn : 0 < trips L) (htr : TripOk L d)
    (htrx : TripOk L dx) (heq : kvUse L dx.i (relU c dx.t) = kvUse L d.i (kvU k d.t)) :
    cnt L elA 8 4 d < cnt L elA 8 4 dx := by
  obtain ⟨site, i, t, b⟩ := d
  obtain ⟨sx, ix, tx, bx⟩ := dx
  simp only at hs hx heq htr htrx ⊢
  subst hs hx
  unfold kvUse kvBase at heq
  have hb1 : relU c tx < 2 * trips L := by
    fin_cases c <;> simp [cKind] at hk <;> simp [TripOk, region] at htrx <;> simp [relU] <;>
      omega
  have hb2 : kvU k t < 2 * trips L := by
    fin_cases k <;> simp [TripOk, region] at htr <;> simp [kvU] <;> omega
  obtain rfl := affine_inj hb1 hb2 heq
  have heq' : relU c tx = kvU k t := by omega
  fin_cases k <;> fin_cases c <;> simp [cKind] at hk <;> simp [TripOk, region] at htr htrx <;>
    simp [relU, kvU] at heq' <;>
    simp [cnt, elA, Site.after, Site.inTrip, Site.loop, Site.ord, elCOrd, kvOrd] <;> omega

/-- A KV-empty commit names the slot of the use it releases. -/
theorem cBar_rel {L : Launch} {d : D} {c : Fin 12} (hk : cKind c = 2) :
    cBar L d c = .kvEmpty (slotOf L d.i (relU c d.t)) := by
  fin_cases c <;> simp [cKind] at hk <;> simp [cBar, relU]

/-- A commit to a ring empty barrier is a KV-empty commit. -/
theorem cKind_of_kvEmpty {L : Launch} {d : D} {c : Fin 12} {s : Fin 6}
    (h : cBar L d c = .kvEmpty s) : cKind c = 2 := by
  fin_cases c <;> simp [cBar] at h <;> rfl

end Mma

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The field `MmaRingPollFacts.commits`.** -/
theorem MmaRingPollFacts_commits (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) (hok : Cross.SitesTmplOk L) :
    ∀ {g y : Nat} {d : Mma.D} {b : FBar}, g < L.threads → SameWarp L g y →
      St L X g (X.tr g).length = some (some (.inr (.mma d))) →
      ((∃ k, d.site = .qWait k) ∨ ∃ k, d.site = .kvWait k) → Mma.pollBar L d = some b →
      SelfElected L X y → (X.tr y).countP isElectEv ≤ (X.tr g).countP isElectEv →
      (X.tr y).countP (commitsTo (b.partner.loc L (ctaOf L g))) ≤
        okPolls (b.loc L (ctaOf L g)) (X.tr g) := by
  intro g y d b hg hw hσ hs hB _ hel
  obtain ⟨hJ, hi⟩ := end_good hpre hX ht hok hg hσ
  change Mma.Counts L g d (X.tr g) at hJ
  replace hi : Mma.Inv L g d := hi.1
  have hcta : y / L.block = g / L.block := hw.1.2.2.symm
  by_contra hlt
  obtain ⟨j, e, -, he, hp, hcnt⟩ := exists_nthEv (X := X) (g := y) (k := (X.tr y).length)
    (p := commitsTo (b.partner.loc L (ctaOf L g)))
    (n := okPolls (b.loc L (ctaOf L g)) (X.tr g)) (by rw [List.take_length]; omega)
  unfold commitsTo at hp
  split at hp
  case h_2 => cases hp
  rename_i sp hk
  have he' : X.get (y, j) = some ⟨e.pc, .tc (.commit sp)⟩ := by rw [he, ← hk]
  obtain ⟨-, dx, c, hJx, hix, hsx, hsp, -, -⟩ := commit_state hpre hX ht he'
  have hL := (lead_of_site hX hJx (by rw [hsx]; rfl)).take j
  have hm : sp.mbar = b.partner.loc L (ctaOf L y) := by
    rw [show ctaOf L y = ctaOf L g from hcta]
    simpa using hp
  have hb := commit_bar hsp hm
  -- the elections before the commit are at most the waiter's
  have hfe : Mma.isElectE = isElectEv := funext isElectE_eq
  have hele : Mma.cnt L Mma.elA 8 4 dx ≤ Mma.cnt L Mma.elA 8 4 d := by
    have h1 := hJx.elects
    have h2 := hJ.elects
    rw [hfe] at h1 h2
    have h3 := (List.take_sublist j (X.tr y)).countP_le (p := isElectEv)
    omega
  rcases hs with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hbq : b = .qFull k := by
      obtain ⟨site, i, tt, base⟩ := d
      simp only at hk
      subst hk
      simpa [Mma.pollBar] using hB.symm
    subst hbq
    have h1 := hJx.qEmpty hL k
    have h2 := hJ.qFull k
    change ((X.tr y).take j).countP (commitsTo ((FBar.qEmpty k).loc L (ctaOf L y))) = _ at h1
    rw [show ctaOf L y = ctaOf L g from hcta] at h1
    change okPolls ((FBar.qFull k).loc L (ctaOf L g)) (X.tr g) = _ at h2
    simp only [FBar.partner] at hcnt hb
    have := Mma.q_gap hk hsx hb hix.trip (by omega)
    omega
  · set s := Mma.slotOf L d.i (Mma.kvU k d.t) with hsd
    have hbk : b = .kvFull s := by
      obtain ⟨site, i, tt, base⟩ := d
      simp only at hk
      subst hk
      simpa [Mma.pollBar] using hB.symm
    subst hbk
    simp only [FBar.partner] at hcnt hb
    have hk2 := Mma.cKind_of_kvEmpty hb
    have h1 := hJx.kvEmpty hL s
    have h2 := hJ.kvFull s
    change ((X.tr y).take j).countP (commitsTo ((FBar.kvEmpty s).loc L (ctaOf L y))) = _ at h1
    rw [show ctaOf L y = ctaOf L g from hcta] at h1
    change okPolls ((FBar.kvFull s).loc L (ctaOf L g)) (X.tr g) = _ at h2
    have hrel : Mma.cnt L Mma.relA 2 0 dx = Mma.kvUse L dx.i (Mma.relU c dx.t) := by
      obtain ⟨site, i, tt, base⟩ := dx
      simp only at hsx ⊢
      subst hsx
      exact Mma.rel_cnt c hk2 i tt base
    have hpoll : Mma.cnt L Mma.kvA 2 0 d = Mma.kvUse L d.i (Mma.kvU k d.t) := by
      obtain ⟨site, i, tt, base⟩ := d
      simp only at hk ⊢
      subst hk
      exact Mma.kv_cnt k i tt base
    have hsx' : s = Mma.slotOf L dx.i (Mma.relU c dx.t) := by
      have := Mma.cBar_rel (L := L) (d := dx) hk2
      rw [hb] at this
      exact FBar.kvEmpty.inj this
    have hs1 : s.val = Mma.kvUse L dx.i (Mma.relU c dx.t) % 6 := by
      rw [hsx']; rfl
    have hs2 : s.val = Mma.kvUse L d.i (Mma.kvU k d.t) % 6 := by
      rw [hsd]; rfl
    rw [hrel] at h1
    rw [hpoll] at h2
    have hs6 := s.isLt
    have heq : Mma.kvUse L dx.i (Mma.relU c dx.t) = Mma.kvUse L d.i (Mma.kvU k d.t) := by
      simp only [Mma.slots] at h1 h2
      omega
    have := Mma.kv_gap hk hsx hk2 (mma_trips_pos hpre) hi.trip hix.trip heq
    omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsPollsCorrRegs)
/-! # The correction warps' registers at their poll sites

The address and parity registers of each correction poll site (`oWait st`, `fWait st`,
`tailWait`), from the state's facts (`regv`). They are stated here, with the correction events'
imports only, so that the table lookups stay quick. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {L : Launch} {g i tt : Nat} {aw : Value} {a : ℝ} {o : List Value} {t : TState}

theorem regs_oWait0 (h : AtD L g ⟨.oWait 0, i, tt, aw, a, o⟩ t) :
    t.regs rB192 = some (b32 (sb L + 192)) ∧ t.regs rPh0 = some (b32 (i % 2)) :=
  ⟨(atD_polls h rfl).1, (atD_polls h rfl).2.2.2.2.1⟩

theorem regs_oWait1 (h : AtD L g ⟨.oWait 1, i, tt, aw, a, o⟩ t) :
    t.regs rB200 = some (b32 (sb L + 200)) ∧ t.regs rPh0 = some (b32 (i % 2)) :=
  ⟨(atD_polls h rfl).2.1, (atD_polls h rfl).2.2.2.2.1⟩

theorem regs_fWait0 (h : AtD L g ⟨.fWait 0, i, tt, aw, a, o⟩ t) :
    t.regs rB272 = some (b32 (sb L + 272)) ∧ t.regs rPh1 = some (b32 ((i + 1) % 2)) :=
  ⟨(atD_polls h rfl).2.2.1, (atD_polls h rfl).2.2.2.2.2⟩

theorem regs_fWait1 (h : AtD L g ⟨.fWait 1, i, tt, aw, a, o⟩ t) :
    t.regs rB280 = some (b32 (sb L + 280)) ∧ t.regs rPh1 = some (b32 ((i + 1) % 2)) :=
  ⟨(atD_polls h rfl).2.2.2.1, (atD_polls h rfl).2.2.2.2.2⟩

theorem regs_tailWait (h : AtD L g ⟨.tailWait, i, tt, aw, a, o⟩ t) :
    t.regs rB280 = some (b32 (sb L + 280)) ∧ t.regs rPh1 = some (b32 ((i + 1) % 2)) :=
  atD_tail h rfl

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction

-- (merged from Ref.FactsPollsCorr)
/-! # The correction warps' polls

`OFullPollFacts.poll` and `FreePollFacts.poll`: a correction thread at its O-full poll
(`oWait st`) or its staging-free poll (`fWait st`, or the last one `tailWait` of stage 1) polls
the stage's barrier of its CTA with the parity its register holds (`Correction.ev_waitOwn`; the
address and parity registers evaluate, so the template is not undefined behaviour), which is that
of its successful polls of the barrier, plus one for the free barrier (`Correction.Counts.oFull`,
`Correction.Counts.oFree`), as in `Facts.Corr.o_poll` and `Facts.Corr.free_poll`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A correction poll site: its template is a wait on the thread's CTA's barrier at `off`, with
the parity its register holds. -/
theorem corr_wait_site (hpre : Pre P L mem0) {g : Nat} {t : TState} {ins : Instr}
    {pc p r q off x : Nat}
    (hcode : kernel.code[pc]? = some ⟨none, .mbarWait p r 0 (.reg q) true .cta⟩)
    (hr : t.regs r = some (b32 (Correction.sb L + off))) (hq : t.regs q = some (b32 (x % 2)))
    (hoff : off < 1024) (h8 : off % 8 = 0) (hins : kernel.code[pc]? = some ins) :
    (∀ f, eventTmpl asms L g t ins.op ≠ .ub f) ∧
      ∀ l p' ok acq sc u, Fires pc (eventTmpl asms L g t ins.op) ⟨pc, .wait l p' ok acq sc⟩
        (some u) → l = Correction.ownLoc L g off ∧ p' = x % 2 := by
  refine ⟨fun f => ?_, fun l p' ok acq sc u hf => ?_⟩
  · obtain rfl := Option.some.inj (hins.symm.trans hcode)
    have hbase := hpre.sharedRange
    have hal := hpre.sharedAlignment
    unfold sharedBytes at hbase
    obtain ⟨k, sc', h⟩ := eventTmpl_mbarWait_ok (A := asms) (p := p) (acq := true) (sc := .cta)
      (mbarLoc_b32 (L := L) (g := g) hr (by simp only [Correction.sb]; omega)
        (by simp only [Correction.sb]; omega)) (Correction.ev_readBits_word hq (by omega))
    rw [h]
    simp
  · obtain ⟨-, ok', acq', sc', hk⟩ := Correction.ev_waitOwn hpre hins hcode hr hq hoff h8 hf
    simp only [Kind.wait.injEq] at hk
    exact ⟨hk.1, hk.2.1⟩

/-- The common part of a correction poll. -/
theorem corr_pollsOn (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g : Nat} {d : Correction.D} {off δ : Nat}
    (hg : g < L.threads) (hσ : St L X g (X.tr g).length = some (some (.inr (.corr d))))
    (hk : corrKind d.site = .wait)
    (hsite : ∀ t ins, Correction.AtD L g d t →
      kernel.code[d.site.pc]? = some ins → ∃ x,
      (∀ f, eventTmpl asms L g t ins.op ≠ .ub f) ∧
      (∀ l p' ok acq sc u, Fires d.site.pc (eventTmpl asms L g t ins.op)
        ⟨d.site.pc, .wait l p' ok acq sc⟩ (some u) → l = Correction.ownLoc L g off ∧
          p' = x % 2) ∧
      (Correction.Counts L g d (X.tr g) →
        x % 2 = (okPolls (Correction.ownLoc L g off) (X.tr g) + δ) % 2)) :
    PollsOn L X g (Correction.ownLoc L g off) δ := by
  refine pollsOn_of_end hpre hX ht hg hσ hk (fun _ t ins hat _ hc f => ?_)
    (fun hJ t ins hat _ hc l p ok acq sc u hf => ?_)
  · obtain ⟨x, hub, -⟩ := hsite t ins hat hc
    exact hub f
  · obtain ⟨x, -, hev, hpar⟩ := hsite t ins hat hc
    obtain ⟨rfl, rfl⟩ := hev l p ok acq sc u hf
    exact ⟨rfl, by rw [Nat.mod_mod]; exact hpar hJ⟩

/-- **`OFullPollFacts.poll`**. -/
theorem OFullPollFacts_poll (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g : Nat} {d : Correction.D} {st : Fin 2}, g < L.threads →
      St L X g (X.tr g).length = some (some (.inr (.corr d))) → d.site = .oWait st →
        PollsOn L X g (oFullBar L (ctaOf L g) st) 0 := by
  intro g d st hg hσ hsd
  obtain ⟨site, i, tt, aw, a, o⟩ := d
  simp only at hsd
  subst hsd
  rcases Store.fin2_cases st with rfl | rfl
  · show PollsOn L X g (Correction.ownLoc L g 192) 0
    have h1 := corr_pollsOn (off := 192) (δ := 0) hpre hX ht hg hσ rfl
    refine h1 fun t ins h4 hcode => ?_
    obtain ⟨hu, hv⟩ := corr_wait_site (x := i) (off := 192) hpre Cert.Shard8.code_mbarWait_36
      (Correction.regs_oWait0 h4).1
      (Correction.regs_oWait0 h4).2 (by decide) (by decide) hcode
    refine ⟨i, hu, hv, fun hc => ?_⟩
    rw [Nat.add_zero, hc.oFull 0 (by decide)]
    simp [Correction.oPos]
  · show PollsOn L X g (Correction.ownLoc L g 200) 0
    have h1 := corr_pollsOn (off := 200) (δ := 0) hpre hX ht hg hσ rfl
    refine h1 fun t ins h4 hcode => ?_
    obtain ⟨hu, hv⟩ := corr_wait_site (x := i) (off := 200) hpre Cert.Shard8.code_mbarWait_38
      (Correction.regs_oWait1 h4).1
      (Correction.regs_oWait1 h4).2 (by decide) (by decide) hcode
    refine ⟨i, hu, hv, fun hc => ?_⟩
    rw [Nat.add_zero, hc.oFull 1 (by decide)]
    simp [Correction.oPos]

/-- **`FreePollFacts.poll`**. -/
theorem FreePollFacts_poll (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g : Nat} {d : Correction.D} {st : Fin 2}, g < L.threads →
      St L X g (X.tr g).length = some (some (.inr (.corr d))) → FreeSite d.site st →
        PollsOn L X g (freeBar L (ctaOf L g) st) 1 := by
  intro g d st hg hσ hsd
  obtain ⟨site, i, tt, aw, a, o⟩ := d
  rcases hsd with hsd | ⟨hsd, rfl⟩ <;> simp only at hsd <;> subst hsd
  · rcases Store.fin2_cases st with rfl | rfl
    · show PollsOn L X g (Correction.ownLoc L g 272) 1
      have h1 := corr_pollsOn (off := 272) (δ := 1) hpre hX ht hg hσ rfl
      refine h1 fun t ins h4 hcode => ?_
      obtain ⟨hu, hv⟩ := corr_wait_site (x := i + 1) (off := 272) hpre Cert.Shard8.code_mbarWait_37
        (Correction.regs_fWait0 h4).1 (Correction.regs_fWait0 h4).2 (by decide) (by decide) hcode
      refine ⟨i + 1, hu, hv, fun hc => ?_⟩
      rw [hc.oFree 0 (by decide)]
      simp [Correction.fPos]
    · show PollsOn L X g (Correction.ownLoc L g 280) 1
      have h1 := corr_pollsOn (off := 280) (δ := 1) hpre hX ht hg hσ rfl
      refine h1 fun t ins h4 hcode => ?_
      obtain ⟨hu, hv⟩ := corr_wait_site (x := i + 1) (off := 280) hpre Cert.Shard8.code_mbarWait_39
        (Correction.regs_fWait1 h4).1 (Correction.regs_fWait1 h4).2 (by decide) (by decide) hcode
      refine ⟨i + 1, hu, hv, fun hc => ?_⟩
      rw [hc.oFree 1 (by decide)]
      simp [Correction.fPos]
  · show PollsOn L X g (Correction.ownLoc L g 280) 1
    have h1 := corr_pollsOn (off := 280) (δ := 1) hpre hX ht hg hσ rfl
    refine h1 fun t ins h4 hcode => ?_
    obtain ⟨hu, hv⟩ := corr_wait_site (x := i + 1) (off := 280) hpre Cert.Shard9.code_mbarWait_40
      (Correction.regs_tailWait h4).1 (Correction.regs_tailWait h4).2 (by decide) (by decide) hcode
    refine ⟨i + 1, hu, hv, fun hc => ?_⟩
    rw [hc.oFree 1 (by decide)]
    simp [Correction.fPos]

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsPollsLoader)
/-! # The loader's polls

`LoaderPollFacts.poll`: a loader thread at a poll site is a lane of warp 14, whose next event
polls the empty barrier of its CTA that the site's ring use names (`Loader.wait_fact`; the ring
register is the use's slot, `Loader.Counts.ring`), with the parity of its successful polls of it
plus one; the site's template is never undefined behaviour (`Cross.SitesTmplOk_loader`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The barrier a loader poll site polls is the partner of `loaderPollBar`. -/
theorem waitBar_partner {g : Nat} {d : Loader.D} (hk : loaderKind d.site = .wait)
    (hs : d.s = Loader.kvB L g d % 6) :
    Loader.waitBar d.site (Loader.kvB L g d) = (loaderPollBar d).partner := by
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  simp only at hs
  cases site <;> simp only [loaderKind, reduceCtorEq] at hk
  case wait u =>
    cases u <;> simp only [Loader.waitBar, loaderPollBar, FBar.partner, FBar.kvEmpty.injEq,
      Fin.ext_iff] <;> omega
  case drain k =>
    simp only [Loader.waitBar, loaderPollBar, FBar.partner, FBar.kvEmpty.injEq, Fin.ext_iff]
    omega
  case drainQ => rfl

/-- **`LoaderPollFacts.poll`**. -/
theorem LoaderPollFacts_poll (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g : Nat} {d : Loader.D}, g < L.threads →
      St L X g (X.tr g).length = some (some (.inr (.loader d))) → loaderKind d.site = .wait →
        warpOf L g = 14 ∧ PollsOn L X g ((loaderPollBar d).partner.loc L (ctaOf L g)) 1 := by
  intro g d hg hσ hk
  refine ⟨Cross.role_of_state hpre hX hg hσ, ?_⟩
  refine pollsOn_of_end hpre hX ht hg hσ hk
    (fun _ t ins hat hi hc f => Cross.SitesTmplOk_loader hpre hg d t ins hat hi hc f)
    (fun hJ t ins hat hi hc l p ok acq sc u hf => ?_)
  have hJ' : Loader.Counts L g d (X.tr g) := hJ
  obtain ⟨b, hb, hm, hp, -, hbw, -⟩ := Loader.wait_fact hpre hg hJ' hi
    hat hc hf rfl
  rw [waitBar_partner hk hJ'.ring.1] at hbw
  subst hbw
  refine ⟨hm, ?_⟩
  have hoff : ((loaderPollBar d).partner).pollOffset = 1 := by
    revert hb
    cases (loaderPollBar d).partner <;> simp [FBar.isEmpty, FBar.pollOffset]
  rw [hp, ← hm, hoff]

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsPollsSoft)
/-! # The softmax warps' polls

`CreditPollFacts.poll` and `SFullPollFacts.poll`: a softmax thread at a statistics-credit poll
(`statsW k`) or an S-full poll (`sW lp`) polls its stage's barrier of its CTA with the parity its
register holds (`Softmax.regs_*`, `ev_waitPar`; the address and parity registers evaluate, so the
template is not undefined behaviour), which is that of its successful polls of the barrier, plus
one for the credit (`Softmax.Counts.stats`, `Softmax.Counts.score`, with `Softmax.Inv.tile0` and
`Softmax.Inv.tail`), as in `soft_wait`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A softmax poll site: its template is a wait on the thread's CTA's barrier at `off`, with the
parity its register holds. -/
theorem soft_wait_site (hpre : Pre P L mem0) {g : Nat} {t : TState} {ins : Instr}
    {pc p r q off x : Nat}
    (hcode : kernel.code[pc]? = some ⟨none, .mbarWait p r 0 (.reg q) true .cta⟩)
    (hr : t.regs r = some (Prologue.sb L off)) (hq : t.regs q = some (b32 (x % 2)))
    (hoff : off < 1024) (h8 : off % 8 = 0) (hins : kernel.code[pc]? = some ins) :
    (∀ f, eventTmpl asms L g t ins.op ≠ .ub f) ∧
      ∀ l p' ok acq sc u, Fires pc (eventTmpl asms L g t ins.op) ⟨pc, .wait l p' ok acq sc⟩
        (some u) → l = Softmax.ownLoc L g off ∧ p' = x % 2 := by
  refine ⟨fun f => ?_, fun l p' ok acq sc u hf => ?_⟩
  · obtain rfl := Option.some.inj (hins.symm.trans hcode)
    have hbase := hpre.sharedRange
    have hal := hpre.sharedAlignment
    unfold sharedBytes at hbase
    have hr' := hr
    simp only [Prologue.sb] at hr'
    obtain ⟨k, sc', h⟩ := eventTmpl_mbarWait_ok (A := asms) (p := p) (acq := true) (sc := .cta)
      (mbarLoc_b32 (L := L) (g := g) hr' (by omega) (by omega)) (readBits_b32 hq (by omega))
    rw [h]
    simp
  · obtain ⟨ok', acq', sc', hk⟩ := ev_waitPar hpre hcode hr hq hoff h8 hins hf
    simp only [Kind.wait.injEq] at hk
    exact ⟨hk.1, hk.2.1⟩

/-- The common part of a softmax poll. -/
theorem soft_pollsOn (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g : Nat} {d : Softmax.D} {off δ : Nat}
    (hg : g < L.threads) (hσ : St L X g (X.tr g).length = some (some (.inr (.softmax d))))
    (hk : softmaxKind d.site = .wait)
    (hsite : ∀ t ins, Softmax.AtD L g d t →
      kernel.code[d.site.pc]? = some ins → ∃ x,
      (∀ f, eventTmpl asms L g t ins.op ≠ .ub f) ∧
      (∀ l p' ok acq sc u, Fires d.site.pc (eventTmpl asms L g t ins.op)
        ⟨d.site.pc, .wait l p' ok acq sc⟩ (some u) → l = Softmax.ownLoc L g off ∧ p' = x % 2) ∧
      (Softmax.Counts L g d (X.tr g) → Softmax.Inv L g d →
        x % 2 = (okPolls (Softmax.ownLoc L g off) (X.tr g) + δ) % 2)) :
    PollsOn L X g (Softmax.ownLoc L g off) δ := by
  refine pollsOn_of_end hpre hX ht hg hσ hk (fun _ t ins hat _ hc f => ?_)
    (fun hJ t ins hat hi hc l p ok acq sc u hf => ?_)
  · obtain ⟨x, hub, -⟩ := hsite t ins hat hc
    exact hub f
  · obtain ⟨x, -, hev, hpar⟩ := hsite t ins hat hc
    obtain ⟨rfl, rfl⟩ := hev l p ok acq sc u hf
    exact ⟨rfl, by rw [Nat.mod_mod]; exact hpar hJ hi⟩

/-- **`CreditPollFacts.poll`**. -/
theorem CreditPollFacts_poll (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g : Nat} {d : Softmax.D}, g < L.threads →
      St L X g (X.tr g).length = some (some (.inr (.softmax d))) → (∃ k, d.site = .statsW k) →
        PollsOn L X g (statsBar L (ctaOf L g) (warpOf L g / 4)) 1 := by
  intro g d hg hσ ⟨w, hsd⟩
  have hst : Softmax.stOf L g < 2 := by
    have hw : warpOf L g < 8 := Cross.role_of_state hpre hX hg hσ
    simp only [Softmax.stOf]
    omega
  show PollsOn L X g (Softmax.ownLoc L g (240 + 8 * Softmax.stOf L g)) 1
  refine soft_pollsOn hpre hX ht hg hσ (by rw [hsd]; rfl) fun t ins h4 hcode => ?_
  rw [hsd] at hcode
  rcases Softmax.fin4_cases w with rfl | rfl | rfl | rfl
  · obtain ⟨h1, h2⟩ := Softmax.regs_statsW0 hsd h4
    obtain ⟨hu, hv⟩ := soft_wait_site hpre Cert.Shard2.code_mbarWait_30 h1 h2 (by omega)
        (by omega) hcode
    refine ⟨_, hu, by rw [hsd]; exact hv, fun hc hi => ?_⟩
    have hs := hc.stats
    have ht0 := hi.tile0
    rw [hs]
    have := ht0 (by rw [hsd]; rfl)
    simp [Softmax.statsIdx, Softmax.statsPos, Softmax.Site.inItem, hsd] at this ⊢
    omega
  · obtain ⟨h1, h2⟩ := Softmax.regs_statsW1 hsd h4
    obtain ⟨hu, hv⟩ := soft_wait_site hpre Cert.Shard5.code_mbarWait_32 h1 h2 (by omega)
        (by omega) hcode
    refine ⟨_, hu, by rw [hsd]; exact hv, fun hc hi => ?_⟩
    have hs := hc.stats
    have ht0 := hi.tile0
    rw [hs]
    have := ht0 (by rw [hsd]; rfl)
    simp [Softmax.statsIdx, Softmax.statsPos, Softmax.Site.inItem, Softmax.Site.tile0, hsd]
      at this ⊢
    omega
  · obtain ⟨h1, h2⟩ := Softmax.regs_statsW2 hsd h4
    obtain ⟨hu, hv⟩ := soft_wait_site hpre Cert.Shard7.code_mbarWait_34 h1 h2 (by omega)
        (by omega) hcode
    refine ⟨_, hu, by rw [hsd]; exact hv, fun hc hi => ?_⟩
    rw [hc.stats]
    simp [Softmax.statsIdx, Softmax.statsPos, Softmax.Site.inItem, Softmax.Site.tile0, hsd]
    omega
  · obtain ⟨h1, h2⟩ := Softmax.regs_statsW3 hsd h4
    obtain ⟨hu, hv⟩ := soft_wait_site hpre Cert.Shard7.code_mbarWait_35 h1 h2 (by omega)
        (by omega) hcode
    refine ⟨_, hu, by rw [hsd]; exact hv, fun hc hi => ?_⟩
    rw [hc.stats]
    have := (hi.tail (.inl hsd)).2
    simp [Softmax.statsIdx, Softmax.tailPos, Softmax.Site.inItem, hsd] at this ⊢
    omega

/-- **`SFullPollFacts.poll`**. -/
theorem SFullPollFacts_poll (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g : Nat} {d : Softmax.D} {lp : Bool}, g < L.threads →
      St L X g (X.tr g).length = some (some (.inr (.softmax d))) → d.site = .sW lp →
        PollsOn L X g (sFullBar L (ctaOf L g) (warpOf L g / 4)) 0 := by
  intro g d lp hg hσ hsd
  have hst : Softmax.stOf L g < 2 := by
    have hw : warpOf L g < 8 := Cross.role_of_state hpre hX hg hσ
    simp only [Softmax.stOf]
    omega
  show PollsOn L X g (Softmax.ownLoc L g (128 + 8 * Softmax.stOf L g)) 0
  refine soft_pollsOn hpre hX ht hg hσ (by rw [hsd]; rfl) fun t ins h4 hcode => ?_
  rw [hsd] at hcode
  cases lp
  · obtain ⟨h1, h2⟩ := Softmax.regs_sW0 hsd h4
    obtain ⟨hu, hv⟩ := soft_wait_site hpre Cert.Shard2.code_mbarWait_31 h1 h2 (by omega)
        (by omega) hcode
    refine ⟨_, hu, by rw [hsd]; exact hv, fun hc hi => ?_⟩
    rw [hc.score]
    have := hi.tile0 (by rw [hsd]; rfl)
    simp [Softmax.tileIdx, Softmax.sPos, hsd, Softmax.Site.tile0Ld, Softmax.Site.tile0,
      Softmax.Site.inTrip] at this ⊢
  · obtain ⟨h1, h2⟩ := Softmax.regs_sW1 hsd h4
    obtain ⟨hu, hv⟩ := soft_wait_site hpre Cert.Shard5.code_mbarWait_33 h1 h2 (by omega)
        (by omega) hcode
    refine ⟨_, hu, by rw [hsd]; exact hv, fun hc hi => ?_⟩
    rw [hc.score]
    simp [Softmax.tileIdx, Softmax.sPos, hsd, Softmax.Site.tile0]
    omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsPollsStore)
/-! # The store lane's staged polls

`StagedPollFacts.poll`: a store lane at its `wait st` site of item `i` polls stage `st`'s staged
barrier of its CTA with the parity `i % 2` (`Store.Ev`), which is that of its
successful polls of the barrier, one per earlier item (`Store.Counts.staged`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **`StagedPollFacts.poll`**. -/
theorem StagedPollFacts_poll (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g : Nat} {d : Store.D} {st : Fin 2}, g < L.threads →
      St L X g (X.tr g).length = some (some (.inr (.store d))) → d.site = .wait st →
        PollsOn L X g (stagedBar L (ctaOf L g) st) 0 := by
  intro g d st hg hσ hs
  obtain ⟨site, i⟩ := d
  simp only at hs
  subst hs
  refine pollsOn_of_end hpre hX ht hg hσ rfl (fun _ t ins hat hi hc f hf => ?_)
    (fun hJ t ins hat hi hc l p ok acq sc u hfire => ?_)
  · have hfu : Fires (Store.Site.wait st).pc (eventTmpl asms L g t ins.op)
        ⟨(Store.Site.wait st).pc, .ub f⟩ none := by
      rw [hf]
      exact ⟨rfl, rfl⟩
    obtain ⟨_, h⟩ := Store.shapeT hpre hg hat hi hc hfu
    cases h
  · obtain ⟨_, hs, rfl, rfl, -⟩ := Store.ev_wait (Store.shapeT hpre hg hat hi hc hfire)
    cases hs
    have hJ' : Store.Counts L g ⟨.wait st, i⟩ (X.tr g) := hJ
    have hs := hJ'.staged st
    rw [Store.stagedAt_eq] at hs ⊢
    refine ⟨rfl, ?_⟩
    rw [hs]
    simp [Store.done, Store.before]

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsResid2Async)
/-! # The tensor loads' routes and the tensor stores' specifications

`ProgressAsyncFacts.copy_route` and `ProgressAsyncFacts.store_valid`. A unicast tensor load
through a cluster address, with or without a cache policy, issues its copy only when the copy is
routed from the issuing CTA, and the map it reads has a valid descriptor
(`fires_cpTensor_route_policy`). Every tensor load of the kernel is such a tile-mode load
(`kernel_copy_form`), so every copy is routed and has a valid descriptor. A tile-mode tensor
store fired by its instruction has a valid specification (`Flow.fires_cpTensorStore_form`), and
every tensor store of the kernel is in tile mode (`kernel_store_form`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A tensor load's route, under any cache policy.** A unicast tensor load through a cluster
address issues a copy routed from the issuing CTA. -/
theorem fires_cpTensor_route_policy {A : List Assumption} {g : Nat} {t : TState}
    {o : Option TState} {grp : Bool} {dst mb : Nat} {off moff : Int} {map : Opnd}
    {cs : List Opnd} {lm : TensorMode} {pol : Option Opnd} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.cpTensor true grp dst off map cs mb moff none lm pol)) e o)
    {a : Nat} {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    TensorCopy.RoutingOk L (g / L.block) s := by
  have hf' : Fires pc (tensorTmpl L g t (.cpTensor true grp dst off map cs mb moff none lm pol)) e
      o := hf
  simp only [tensorTmpl, ofExec, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hf'
  rcases hp : cachePolicyRead L g t pol with f | ⟨⟩ <;> rw [hp] at hf'
  · simp only [Fires] at hf'; rw [hf'.1] at hk; cases hk
  · rcases hc : tensorLoadCopy L g t true grp dst off map cs mb moff lm with f | ⟨a', s'⟩ <;>
      rw [hc] at hf'
    · simp only [Fires] at hf'; rw [hf'.1] at hk; cases hk
    · dsimp only at hf'
      split_ifs at hf' with hr
      · simp only [Fires] at hf'
        rw [hf'.1] at hk
        cases hk
        exact hr
      · simp only [Fires] at hf'; rw [hf'.1] at hk; cases hk

/-- A tile-mode unicast tensor load through a cluster address. -/
@[expose] def copyForm : Op → Bool
  | .cpTensor ca _ _ _ _ _ _ _ mc mode _ => ca && mc.isNone && mode == .tile
  | _ => false

/-- Every tensor load of the kernel is a tile-mode unicast load through a cluster address. -/
theorem kernel_copy_form :
    OpPcsFast kernel.code (fun op => tensorOp op && !copyForm op) [] = true := by
  decide +kernel

/-- Every tensor store of the kernel is in tile mode. -/
theorem kernel_store_form : OpPcsFast kernel.code
    (fun op => match op with | .cpTensorStore _ _ _ _ _ mode _ => mode != .tile | _ => false)
    [] = true := by
  decide +kernel

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **`ProgressAsyncFacts.copy_route`**: a tensor load's copy is routed from the issuing CTA and
its descriptor is valid. -/
theorem ProgressAsyncFacts_copy_route : ∀ {i : EvId} {pc a : Nat} {s : TensorCopy.Spec},
    X.get i = some ⟨pc, .tensorIssue a s⟩ →
      TensorCopy.RoutingOk L (i.1 / L.block) s ∧ TensorDescriptor.Valid s.descriptor := by
  rintro ⟨g, k⟩ pc a s he
  obtain ⟨d, t, ins, o, -, -, -, -, hc, hf⟩ :=
    event_origin_of (fun _ hg => sound hpre hg) hX ht (J := fun _ _ _ => True)
        (fun g _ => Cross.trueJ_run L g) he
      (fun _ _ h => by cases h)
  have hk : (⟨pc, .tensorIssue a s⟩ : Event).kind = .tensorIssue a s := rfl
  have htop := Loader.tensorOp_of hf hk
  have hform : copyForm ins.op = true := by
    by_contra hne
    exact absurd (OpPcsFast.mem kernel_copy_form hc (by simp [htop, hne])) (by simp)
  generalize ins.op = op at hf hform
  cases op <;> simp only [copyForm, Bool.false_eq_true] at hform
  rename_i ca grp dst off map cs mb moff mc mode pol
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hform
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hform
  refine ⟨fires_cpTensor_route_policy hf hk, ?_⟩
  obtain ⟨-, -, d', hd, hv, hdesc, -⟩ := tensorLoadCopy_ok (fires_cpTensor_copy hf hk)
  rw [hdesc]
  exact hv

/-- **`ProgressAsyncFacts.store_valid`**: a tensor store's specification is valid. -/
theorem ProgressAsyncFacts_store_valid : ∀ {i : EvId} {pc a : Nat} {s : TensorStore.Spec},
    X.get i = some ⟨pc, .tensorStore a s⟩ → TensorStore.Valid (i.1 / L.block) s := by
  rintro ⟨g, k⟩ pc a s he
  obtain ⟨d, t, ins, o, -, -, -, -, hc, hf⟩ :=
    event_origin_of (fun _ hg => sound hpre hg) hX ht (J := fun _ _ _ => True)
        (fun g _ => Cross.trueJ_run L g) he
      (fun _ _ h => by cases h)
  have hk : (⟨pc, .tensorStore a s⟩ : Event).kind = .tensorStore a s := rfl
  have hop := fires_tensorStore_op hf hk
  generalize hins : ins.op = op at hf hop
  cases op <;> simp only [V5.Domain.tensorStoreOp, Bool.false_eq_true] at hop
  rename_i map cs src off pol mode red
  cases mode
  · exact (fires_cpTensorStore_form hf a s hk).1
  · exact absurd (OpPcsFast.mem kernel_store_form hc (by rw [hins]; rfl)) (by simp)

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsResid2LoaderUse)
/-! # A copy of the use a loader poll waits for comes after the poll's elections

A loader thread `g` at a poll site waits for one use of a ring barrier: the full barrier
`loaderPollBar d`, in the round of its successful polls of the partner empty barrier (`kvPoll`,
`qPoll` of `Loader.Ledger`). A copy of a loader thread `y` of the same CTA on that barrier, in
that round, is a copy of the same use: for a KV slot the copy's use number is the poll's
(`kvPolled`), so the item and the position in it agree (`uB_inj`); for a Q stage the item
agrees. The copy's state has made the elections of the use's poll, the arrival's on the leader
CTA and those of the copies up to it, so more than `g` at the poll (`lane_elects`). No copy is
in the round of a drain poll, since every copy belongs to an item before the drain. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow Work PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {L : Launch}

/-- A use number, written as an item's first use plus a position below `2 n`, determines the item
and the position. -/
theorem uB_inj {i i' r r' : Nat} (hr : r < 2 * n L) (hr' : r' < 2 * n L)
    (h : uB L i + r = uB L i' + r') : i = i' ∧ r = r' := by
  have h1 := uB_div (L := L) (i := i) hr
  have h2 := uB_div (L := L) (i := i') hr'
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- The uses of the items before item `b` are below its first use. -/
theorem uB_lt {i b r : Nat} (hi : i < b) (hr : r < 2 * n L) : uB L i + r < uB L b := by
  have h := Nat.mul_le_mul_left (2 * n L) (show i + 1 ≤ b by omega)
  unfold uB
  rw [Nat.mul_succ] at h
  omega

/-- A KV use (a K or V tile, not a Q stage). -/
@[expose] def UseK.kv : UseK → Bool
  | .q0 | .q1 => false
  | _ => true

/-- The position of a KV use in its item: the item's last K and V tiles, then K and V of each
trip. -/
@[expose] def pos (u : UseK) (t : Nat) : Nat :=
  match u with
  | .k0 => 0
  | .v0 => 1
  | .k => 2 + 2 * t
  | .v => 3 + 2 * t
  | .q0 | .q1 => 0

/-- A KV use's position is below the item's `2 n` uses. -/
theorem pos_lt {u : UseK} {t : Nat} (hn1 : 1 ≤ n L)
    (htr : (u = .k ∨ u = .v) → t + 2 ≤ n L) :
    pos u t < 2 * n L := by
  cases u <;> simp only [pos] <;> first | omega | (have := htr (by simp); omega)

/-- A KV copy completes on the full barrier of its use's slot, in the round of its use. -/
theorem copy_kv {u : UseK} {j : Fin 2} {i t : Nat} (hu : u.kv = true) :
    CopyId.bar L ⟨u, j, i, t⟩ =
        .kvFull ⟨(uB L i + pos u t) % 6, Nat.mod_lt _ (by decide)⟩ ∧
      CopyId.round L ⟨u, j, i, t⟩ = (uB L i + pos u t) / 6 := by
  cases u <;> simp only [UseK.kv, Bool.false_eq_true] at hu <;>
    simp only [CopyId.bar, CopyId.round, CopyId.use, pos, Nat.add_zero, Nat.add_assoc, and_self]

/-- Two KV uses at the same position are at the same elections of the item. -/
theorem pre_pos {g : Nat} {u u' : UseK} {t t' : Nat} (hu : u.kv = true) (hu' : u'.kv = true)
    (h : pos u t = pos u' t') : preElects L g u t = preElects L g u' t' := by
  cases u <;> cases u' <;> simp only [UseK.kv, Bool.false_eq_true] at hu hu' <;>
    simp only [pos] at h
  all_goals first
    | omega
    | rfl
    | (have ht : t = t' := by omega
       subst ht
       rfl)

/-- The elections of an item depend on the thread only through the leader rank. -/
theorem itemElects_congr {g y : Nat} (hr : r0 L y = r0 L g) : itemElects L y = itemElects L g := by
  simp only [itemElects, hr]

/-- The elections of an item before a use depend on the thread only through the leader rank. -/
theorem preElects_congr {g y : Nat} (hr : r0 L y = r0 L g) (u : UseK) (t : Nat) :
    preElects L y u t = preElects L g u t := by
  cases u <;> simp only [preElects, hr]

/-- **A copy of the use a loader poll waits for**, of a thread of the same CTA (so with the
same items and the same leader rank), has made more elections than the poll's state. -/
theorem lane_elects {g y P : Nat} {d d' : D} {u' : UseK} {j' : Fin 2}
    (hn1 : 1 ≤ n L) (hT : T L y = T L g) (hr : r0 L y = r0 L g)
    (hinv : Inv L g d) (hring : d.s = kvB L g d % 6) (hk : loaderKind d.site = .wait)
    (hi' : Inv L y d') (hs' : d'.site = .copy u' j')
    (hbar : CopyId.bar L ⟨u', j', d'.i, d'.t⟩ = loaderPollBar d)
    (hround : CopyId.round L ⟨u', j', d'.i, d'.t⟩ = P)
    (hkv : ∀ s, loaderPollBar d = .kvFull s → P = slotCount (kvPolled L g d) s)
    (hq : ∀ st, loaderPollBar d = .qFull st → P = qPolled L g d st) :
    electOf L g d < electOf L y d' := by
  obtain ⟨site, i, t, s, ph, qp⟩ := d
  obtain ⟨site', i', t', s', ph', qp'⟩ := d'
  simp only at hs'
  subst hs'
  have hit' : i' < T L y := hi'.item rfl
  have htr' : (u' = .k ∨ u' = .v) → t' + 2 ≤ n L := fun h => hi'.trip (by
    rcases h with rfl | rfl <;> rfl)
  have hit : site.inItem = true → i < T L g := hinv.item
  have htr : site.inTrip = true → t + 2 ≤ n L := hinv.trip
  have hel' : electOf L y ⟨.copy u' j', i', t', s', ph', qp'⟩ =
      i' * itemElects L g + preElects L g u' t' + r0 L g + j'.val + 1 := by
    simp only [electOf, itemElects_congr hr, preElects_congr hr, hr]
  rw [hel']
  simp only at hit htr hring hbar hround ⊢
  rcases site with _ | _ | u | u | u | ⟨u, j⟩ | ⟨u, j⟩ | k | _ | _ | _ | _ <;>
    simp only [loaderKind, reduceCtorEq] at hk
  · -- a poll of an item's use
    have hit := hit rfl
    simp only [electOf]
    by_cases hu : u.kv = true
    · have hw : loaderPollBar ⟨.wait u, i, t, s, ph, qp⟩ =
            .kvFull ⟨(uB L i + pos u t) % 6, Nat.mod_lt _ (by decide)⟩ ∧
          kvPolled L g ⟨.wait u, i, t, s, ph, qp⟩ = uB L i + pos u t := by
        cases u <;> simp only [UseK.kv, Bool.false_eq_true] at hu <;> constructor <;>
          simp only [loaderPollBar, kvPolled, kvB, pos, FBar.kvFull.injEq,
            Fin.ext_iff] at hring ⊢ <;>
          omega
      have hP := hkv _ hw.1
      rw [hw.2] at hP
      rw [hw.1] at hbar
      by_cases hu' : u'.kv = true
      · obtain ⟨hb', hr'⟩ := copy_kv (L := L) (j := j') (i := i') (t := t') hu'
        rw [hb', FBar.kvFull.injEq, Fin.ext_iff, Fin.val_mk, Fin.val_mk] at hbar
        rw [hr'] at hround
        simp only [slotCount] at hP
        have huse : uB L i + pos u t = uB L i' + pos u' t' := by omega
        obtain ⟨rfl, hpos⟩ := uB_inj (pos_lt hn1 (fun h => htr (by
          rcases h with rfl | rfl <;> rfl))) (pos_lt hn1 htr') huse
        rw [pre_pos hu hu' hpos]
        omega
      · cases u' <;> simp only [UseK.kv, not_true_eq_false] at hu' <;>
          simp only [CopyId.bar, reduceCtorEq] at hbar
    · cases u <;> simp only [UseK.kv, not_true_eq_false] at hu <;>
        cases u' <;> simp only [CopyId.bar, loaderPollBar, reduceCtorEq, FBar.qFull.injEq,
          zero_ne_one, one_ne_zero] at hbar <;>
        simp only [CopyId.round] at hround <;>
        · have hP := hq _ rfl
          simp only [qPolled, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte,
            Nat.add_zero] at hP
          subst hround
          simp only [hP, preElects]
          omega
  · -- a drain poll of the KV ring: no copy of the items is in its round
    exfalso
    have hw : loaderPollBar ⟨.drain k, i, t, s, ph, qp⟩ =
          .kvFull ⟨(uB L (T L g) + k.val) % 6, Nat.mod_lt _ (by decide)⟩ ∧
        kvPolled L g ⟨.drain k, i, t, s, ph, qp⟩ = uB L (T L g) + k.val := by
      refine ⟨?_, rfl⟩
      simp only [loaderPollBar, kvB, FBar.kvFull.injEq, Fin.ext_iff] at hring ⊢
      omega
    have hP := hkv _ hw.1
    rw [hw.2] at hP
    rw [hw.1] at hbar
    by_cases hu' : u'.kv = true
    · obtain ⟨hb', hr'⟩ := copy_kv (L := L) (j := j') (i := i') (t := t') hu'
      rw [hb', FBar.kvFull.injEq, Fin.ext_iff, Fin.val_mk, Fin.val_mk] at hbar
      rw [hr'] at hround
      simp only [slotCount] at hP
      have hlt := uB_lt (L := L) (r := pos u' t') (show i' < T L g by omega) (pos_lt hn1 htr')
      omega
    · cases u' <;> simp only [UseK.kv, not_true_eq_false] at hu' <;>
        simp only [CopyId.bar, reduceCtorEq] at hbar
  · -- the drain's Q poll: no copy of the items is in its round
    exfalso
    have hP := hq 1 rfl
    simp only [qPolled] at hP
    cases u' <;> simp only [CopyId.bar, loaderPollBar, reduceCtorEq, FBar.qFull.injEq,
      zero_ne_one] at hbar
    simp only [CopyId.round] at hround
    omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Loader

-- (merged from Ref.FactsResid2Loader)
/-! # The loader's polls: its start and its warp's elections

`LoaderPollFacts.started`: a thread at a loader poll site is at a role state whose site is not a
register request, so it has made its register request (`Cross.reg_made`), an event of a kind the
prologue does not make and not undefined behaviour.

`LoaderPollFacts.lane`: a thread `g` at a loader poll site has, at its trace's end, the loader's
counts (`end_good`, the site templates being well formed, `Cross.sitesTmplOk`): its successful
polls `P` of the polled empty barrier and its elections are those of its state. A lane `y` of its
warp with at least `copies * (P + 1)` copies on the pair's full barrier `loaderPollBar d` has a
copy with `copies * P` copies before it there. Every copy is an elected loader lane's copy of a
use (`Loader.copy_origin`), and the copies before it number `CopyId.before`, so this copy is in
round `P` of the barrier: a copy of the use `g` waits for. At the copy `y` has made more
elections than `g` at its poll (`Loader.lane_elects`), and it has made no fewer since. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **`LoaderPollFacts.started`**. -/
theorem LoaderPollFacts_started (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (_ht : V5.Frame.Tracked (code L) X) :
    ∀ {g : Nat} {d : Loader.D}, g < L.threads →
      St L X g (X.tr g).length = some (some (.inr (.loader d))) → loaderKind d.site = .wait →
        ∃ j ev, X.get (g, j) = some ev ∧ ¬ PreKind ev.kind ∧ ∀ f, ev.kind ≠ .ub f := by
  intro g d hg hσ hk
  have hnr : nextKind (.inr (.loader d)) ≠ .reg := by
    change loaderKind d.site ≠ .reg
    rw [hk]
    decide
  obtain ⟨x, hx, hr⟩ := Cross.reg_made hpre hX hg _ _ hσ hnr
  rw [List.take_length] at hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  refine ⟨j, _, List.getElem?_eq_getElem hj, ?_, ?_⟩
  all_goals
    revert hr
    generalize (X.tr g)[j] = ev
    obtain ⟨pc, kd⟩ := ev
    cases kd <;> simp [Cross.isReg, PreKind]

/-- A loader poll's full barrier has copies. -/
theorem loaderPollBar_copies (d : Loader.D) : 0 < (loaderPollBar d).copies := by
  unfold loaderPollBar
  split <;> simp only [FBar.copies] <;> (try split_ifs) <;> omega

/-- **`LoaderPollFacts.lane`**. -/
theorem LoaderPollFacts_lane (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g y : Nat} {d : Loader.D}, g < L.threads → y < L.threads → SameWarp L g y →
      St L X g (X.tr g).length = some (some (.inr (.loader d))) → loaderKind d.site = .wait →
      (loaderPollBar d).copies *
          (okPolls ((loaderPollBar d).partner.loc L (ctaOf L g)) (X.tr g) + 1) ≤
        (X.tr y).countP (issuesTo ((loaderPollBar d).loc L (pairBase L g))) →
        (X.tr g).countP isElectEv < (X.tr y).countP isElectEv := by
  intro g y d hg hy hsw hσ hk hcnt
  obtain ⟨hJ, hinv⟩ := end_good hpre hX ht (Cross.sitesTmplOk hpre) hg hσ
  change Loader.Counts L g d (X.tr g) at hJ
  change Loader.Inv L g d at hinv
  have hcta : ctaOf L y = ctaOf L g := hsw.1.2.2.symm
  have hT : Work.T L y = Work.T L g := Lag.T_eq_of_pair hpre (by rw [hcta])
  have hr : Loader.r0 L y = Loader.r0 L g := by simp only [Loader.r0, Work.rank, hcta]
  have hpos := loaderPollBar_copies d
  generalize hP : okPolls ((loaderPollBar d).partner.loc L (ctaOf L g)) (X.tr g) = np at hcnt
  -- the copy of `y` with `copies * np` copies before it on the barrier
  have hlt : (loaderPollBar d).copies * np <
      ((X.tr y).take (X.tr y).length).countP
        (issuesTo ((loaderPollBar d).loc L (pairBase L g))) := by
    rw [List.take_length, Nat.mul_succ] at *
    omega
  obtain ⟨k, -, e, hek, hie, hck⟩ := nth_countP hlt
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [issuesTo, Bool.false_eq_true, decide_eq_true_eq] at hie
  rename_i a sp
  obtain ⟨d', -, -, hJ', hi', -, u', j', hs', hci, hcnt'⟩ := Loader.copy_origin hpre hX ht hek
  obtain ⟨hb, -⟩ := FBar.loc_inj (hie.symm.trans hci.mbar)
  rw [hie, hck] at hcnt'
  obtain ⟨-, hj⟩ := Loader.copy_round hs' hJ' hi'
  have hround : Loader.CopyId.round L ⟨u', j', d'.i, d'.t⟩ = np := by
    rw [← (Loader.before_div hj).1, ← hcnt', ← hb, Nat.mul_div_cancel_left _ hpos]
  have hel := Loader.lane_elects (Lag.n_pos hpre) hT hr hinv hJ.ring.1 hk hi' hs' hb.symm hround
    (fun s hs => by rw [← hP, hs]; exact hJ.kvPoll s)
    (fun st hs => by rw [← hP, hs]; exact hJ.qPoll st)
  have hfe : Loader.isElectE = isElectEv := funext isElectE_eq_ev
  have hg' := hJ.elects
  have hy' := hJ'.elects
  rw [hfe] at hg' hy'
  rw [hg']
  exact lt_of_lt_of_le (hy' ▸ hel) ((List.take_sublist _ _).countP_le)

end
end PTX.Kernels.FlashAttn4Fwd.Proof
