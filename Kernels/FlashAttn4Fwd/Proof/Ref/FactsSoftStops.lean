-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5
public import Lemmas.Hw.Tcgen05.MmaOperandObservations
public import Lemmas.Hw.Tcgen05.TcMmaACell

public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsSoftShapes
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsSoftRegs

public section

-- ===== from FactsSoftStops =====
/-! # The softmax part of `Cross.NextStopsAtExitOrBadRead`

The softmax machine rejects an event of its site only at its exit, at a load's wait whose run
does not accept the words (`WaitOk`), at a tile's named barrier whose exponentials do not accept
them (`ExpOk0`, `ExpOk1`), and at a statistics poll whose row sum does not accept its operands
(`StatsOk`). The words of the state are the values the current tile's loads returned, or their
selected halves (`Counts.words`); when no load before the event returned a value that is not a
single-precision number (no `BadRead`), the words are such numbers, so are the reference maximum
and the row sum (`Counts.refs`), and the runs accept them (`FactsSoftAccept*`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The softmax machine rejects its site's event only at its exit, a load's wait, the named
barriers `gen 0`, `gen 1` and a statistics poll. -/
theorem soft_next_some {g : Nat} {d : Softmax.D} {e : Event} (hev : Softmax.Ev L g d e)
    (h1 : d.site ≠ .exit) (h2 : ∀ lp c, d.site ≠ .ldW lp c) (h3 : d.site ≠ .gen 0)
    (h4 : d.site ≠ .gen 1) (h5 : ∀ w, d.site ≠ .statsW w) : Softmax.next L g d e ≠ none := by
  obtain ⟨site, i, t, w, m, l⟩ := d
  rcases e with ⟨epc, ek⟩
  simp only at h1 h2 h3 h4 h5
  rcases site with _ | _ | w | lp | ⟨lp, c⟩ | ⟨lp, c⟩ | _ | j | ⟨lp, c⟩ | ⟨lp, c⟩ | lp |
    lp | lp | lp | _ | _ | _
  all_goals (try rcases Softmax.fin3_cases j with rfl | rfl | rfl)
  all_goals (try rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl)
  all_goals (try rcases Softmax.fin2_cases c with rfl | rfl)
  all_goals simp only [Softmax.Ev] at hev
  all_goals repeat' (first | (obtain rfl := hev) | (obtain ⟨_, hev⟩ := hev))
  all_goals simp_all [Softmax.next]
  all_goals split_ifs <;> simp

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **Without a bad read before it, a softmax state's words are single-precision numbers.** -/
theorem soft_words_f32 {g i : Nat} {d : Softmax.D} (hw : warpOf L g < 8)
    (hc : Softmax.Counts L g d ((X.tr g).take i)) (hbad : ∀ j < i, ¬ BadRead L X g j) :
    ∃ R : Nat → Value, (∀ k < 32 * Softmax.chunks d, RTy.Has .f32 (R k)) ∧
      ∀ k < 32 * Softmax.chunks d,
        d.w k = if d.site.halved then Softmax.half R k else R k := by
  obtain ⟨R, hR, hwr⟩ := hc.words
  refine ⟨R, fun k hk => ?_, hwr⟩
  obtain ⟨vals, ⟨kk, pc, hkk, -⟩, hr⟩ := hR (k / 32) (by omega) (k % 32) (Nat.mod_lt _ (by decide))
  have hlt : kk < i := by
    have := (List.getElem?_eq_some_iff.mp hkk).1
    simp only [List.length_take] at this
    omega
  have hget : X.get (g, kk) =
      some ⟨pc, .tc (.ld (Softmax.tmem L g (32 * (k / 32))) vals .s32x32b)⟩ := by
    have h2 : ((X.tr g).take i)[kk]? = (X.tr g)[kk]? := List.getElem?_take_of_lt hlt
    rw [h2] at hkk
    exact hkk
  obtain ⟨-, -, -, -, -, -, -, -, hl⟩ := soft_tld hpre hX ht hw hget
  have hf : F32s vals := by
    by_contra hn
    exact hbad kk hlt (.inl ⟨pc, _, vals, hget, hn⟩)
  have hk : 32 * (k / 32) + k % 32 = k := Nat.div_add_mod k 32
  rw [hk] at hr
  rw [hr]
  exact hf _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _)

/-- **Without a bad read before it, every load of a softmax thread's trace prefix returned
32 single-precision numbers.** -/
theorem soft_loadsF32_noBad {g i : Nat} (hw : warpOf L g < 8)
    (hbad : ∀ j < i, ¬ BadRead L X g j) :
    Softmax.LoadsF32 ((X.tr g).take i) := by
  intro x hx pc a vals hxe
  subst hxe
  obtain ⟨j, hj, hget⟩ := get_of_mem_take hx
  have hl := (soft_tld hpre hX ht hw hget).choose_spec.choose_spec.choose_spec.2.2.2.2.2
  refine ⟨hl, fun v hv => ?_⟩
  by_contra hn
  exact hbad j hj (.inl ⟨pc, a, vals, hget, fun h => hn (h v hv)⟩)

/-- **The softmax part of `Cross.NextStopsAtExitOrBadRead`.** -/
theorem Cross.NextStops_soft {g i : Nat} {d : Softmax.D} {e : Event}
    (hσ : St L X g i = some (some (.inr (.softmax d)))) (he : X.get (g, i) = some e)
    (hn : (code L g).next (.inr (.softmax d)) e = none) :
    (∃ pc, e = ⟨pc, .exit⟩) ∨ ∃ j ≤ i, BadRead L X g j := by
  have hσ' : V5.Frame.stateAt (code L) X g i = some (some (.inr (.softmax d))) := hσ
  obtain ⟨hev, hc, hi⟩ := soft_ev_at hpre hX ht hσ' he
  have hw := hi.warp
  have hn' : Softmax.next L g d e = none := by
    simp only [code] at hn
    cases h : Softmax.next L g d e with
    | none => rfl
    | some o => rw [h] at hn; cases hn
  by_cases hx : ∃ pc, e = ⟨pc, .exit⟩
  · exact .inl hx
  refine .inr ?_
  by_contra hb
  have hbad : ∀ j < i, ¬ BadRead L X g j := fun j hj h => hb ⟨j, by omega, h⟩
  obtain ⟨R, hR, hwr⟩ := soft_words_f32 hpre hX ht hw hc hbad
  have hsc : Softmax.ScaleOk L := Softmax.scale_ok hpre
  obtain ⟨hH, hRl⟩ := hc.refs (soft_loadsF32_noBad hpre hX ht hw hbad) hsc
  obtain ⟨site, ii, tt, ww, mm, ll⟩ := d
  simp only at hR hwr hev hn' hH hRl
  -- the words of the state, by site
  have hf : ∀ (n : Nat), n ≤ Softmax.chunks ⟨site, ii, tt, ww, mm, ll⟩ →
      site.halved = false → ∀ k < 32 * n, RTy.Has .f32 (ww k) := by
    intro n hnn hh k hk
    rw [hwr k (by omega), hh]
    exact hR k (by omega)
  have hW : Softmax.chunks ⟨site, ii, tt, ww, mm, ll⟩ = 4 → Softmax.WordsF32 ww := by
    intro h4 k hk
    have hR' : Softmax.WordsF32 R := fun k hk => hR k (by omega)
    rw [hwr k (by omega)]
    split
    · rw [Softmax.half_eq hR' hk]
      exact hR' k hk
    · exact hR' k hk
  by_cases hex : site = .exit
  · subst hex
    simp only [Softmax.Ev] at hev
    exact hx ⟨e.pc, by obtain ⟨epc, ek⟩ := e; simp only at hev; rw [hev]⟩
  by_cases hld : ∃ lp c, site = .ldW lp c
  · obtain ⟨lp, c, rfl⟩ := hld
    simp only [Softmax.next] at hn'
    split_ifs at hn' with hok
    apply hok
    have hf' := hf (c.val + 1) (by simp [Softmax.chunks]) rfl
    rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl
    · rw [Softmax.waitOk_lt (by decide)]
      cases lp
      · exact Softmax.packs_ok_F0 (fun k hk => hf' k (by simpa using hk))
      · exact Softmax.packs_ok_T0 (fun k hk => hf' k (by simpa using hk))
    · rw [Softmax.waitOk_lt (by decide)]
      cases lp
      · exact Softmax.packs_ok_F1 (fun k hk => hf' k (by simpa using hk))
      · exact Softmax.packs_ok_T1 (fun k hk => hf' k (by simpa using hk))
    · rw [Softmax.waitOk_lt (by decide)]
      cases lp
      · exact Softmax.packs_ok_F2 (fun k hk => hf' k (by simpa using hk))
      · exact Softmax.packs_ok_T2 (fun k hk => hf' k (by simpa using hk))
    · have h128 : ∀ k < 128, RTy.Has .f32 (ww k) := fun k hk => hf' k (by simpa using hk)
      have hW' := hW (by simp [Softmax.chunks])
      cases lp
      · rw [Softmax.waitOk_max0]
        exact ⟨Softmax.packs_ok_F3 h128, Softmax.accept_1341 h128, Softmax.accept_1455 h128,
          Softmax.accept_1569 h128, Softmax.accept_1683 h128, Softmax.max0T_ok hW'⟩
      · obtain ⟨hm, -⟩ := hRl (.inl rfl)
        rw [Softmax.waitOk_max1]
        exact ⟨Softmax.packs_ok_T3 h128, Softmax.accept_2796 h128 ⟨_, hm⟩,
          Softmax.max1T_ok hsc hm hW'⟩
  by_cases hst : ∃ w, site = .statsW w
  · obtain ⟨w, rfl⟩ := hst
    simp only [Softmax.next] at hn'
    split at hn'
    · split_ifs at hn' with hok hs
      apply hs
      rcases Softmax.fin4_cases w with rfl | rfl | rfl | rfl
      · exact Softmax.statsOk_0
      · rw [Softmax.statsOk_1]
        exact Softmax.sumOk0_of hsc (hH rfl) (hW (by simp [Softmax.chunks]))
      · obtain ⟨hm, hl⟩ := hRl (.inl rfl)
        rw [Softmax.statsOk_2]
        exact Softmax.sumOk1_of hsc hm hl (hW (by simp [Softmax.chunks]))
      · exact Softmax.statsOk_3
    · obtain ⟨p, ok, acq, sc, hk⟩ := hev
      rename_i hne
      exact hne _ _ _ _ _ hk
  by_cases hg0 : site = .gen 0
  · subst hg0
    simp only [Softmax.next] at hn'
    split_ifs at hn' with hok
    exact hok (Softmax.expOk0_of hsc (hH rfl) (hW (by simp [Softmax.chunks])))
  by_cases hg1 : site = .gen 1
  · subst hg1
    simp only [Softmax.next] at hn'
    split_ifs at hn' with hok
    obtain ⟨hm, -⟩ := hRl (.inl rfl)
    exact hok (Softmax.expOk1_of hsc hm (hW (by simp [Softmax.chunks])))
  exact soft_next_some hev hex (fun lp c h => hld ⟨lp, c, h⟩) hg0 hg1 (fun w h => hst ⟨w, h⟩) hn'

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsSoftTcAgree =====
/-! # The softmax parts of `Cross.TcAgree`, `Cross.TcExitAgree` and `Cross.TcExitAbove`

A softmax thread makes fourteen warp-collective `tcgen05` events per tile (`Counts.tcColl`):
the loads `ld lp c` and their waits `ldW lp c` (offsets `2 c`, `2 c + 1`), the stores
`pst lp c` (offsets `8 + c` for `c < 3`, `12` for `c = 3`) and the waits `pwait lp 0`, `pwait lp 1`
(offsets `11`, `13`). Its `N`-th one is at offset `N % 14` of tile `N / 14 % n` of its item
(`n` the trips), a loop tile exactly when that tile is not `0`: its position and static operands
(`softTcAt`) depend only on the warp. At its exit it has made `14 n T` of them, `T` its cluster's
items, more than the ordinal of any of them. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The site at offset `off` of a tile. -/
@[expose] def tcSite (lp : Bool) (off : Nat) : Softmax.Site :=
  if off < 8 then
    (if off % 2 = 0 then .ld lp ⟨off / 2 % 4, Nat.mod_lt _ (by decide)⟩
      else .ldW lp ⟨off / 2 % 4, Nat.mod_lt _ (by decide)⟩)
  else if off = 11 then .pwait lp 0
  else if off = 13 then .pwait lp 1
  else if off = 12 then .pst lp 3
  else .pst lp ⟨(off - 8) % 4, Nat.mod_lt _ (by decide)⟩

/-- The static operands at offset `off` of a tile. -/
@[expose] def tcKindAt (L : Launch) (g off : Nat) : TcKind :=
  if off < 8 then
    (if off % 2 = 0 then .ld (Softmax.tmem L g (32 * (off / 2))) [] .s32x32b else .waitLd)
  else if off = 11 ∨ off = 13 then .waitSt
  else if off = 12 then .st (Softmax.tmem L g 112) [] .s32x32b
  else .st (Softmax.tmem L g (64 + 16 * (off - 8))) [] .s32x32b

/-- The offset of a site in its tile. -/
@[expose] def tcOff : Softmax.Site → Nat
  | .ld _ c => 2 * c.val
  | .ldW _ c => 2 * c.val + 1
  | .pst _ c => if c.val < 3 then 8 + c.val else 12
  | .pwait _ h => if h.val = 0 then 11 else 13
  | _ => 0

/-- The position and static operands of a softmax thread's `N`-th warp-collective `tcgen05`
event. -/
@[expose] def softTcAt (L : Launch) (g N : Nat) : Nat × TcKind :=
  ((tcSite (decide (N / 14 % Softmax.trips L ≠ 0)) (N % 14)).pc, tcKindAt L g (N % 14))

theorem softTcAt_warp {g h : Nat} (hs : SameWarp L g h) (N : Nat) :
    softTcAt L g N = softTcAt L h N := by
  obtain ⟨⟨-, -, hc⟩, hw⟩ := hs
  have hk : Softmax.kOf L g = Softmax.kOf L h := by
    simp only [Softmax.kOf, warpOf]; rw [hw]
  have hst : Softmax.stOf L g = Softmax.stOf L h := by
    simp only [Softmax.stOf, warpOf]; rw [hw]
  simp only [softTcAt, tcKindAt, Softmax.tmem, hk, hst]

/-- The ordinal of a warp-collective `tcgen05` event decomposes into item, tile and offset. -/
theorem tc_decomp {n i T off : Nat} (hT : T < n) (ho : off < 14) :
    (14 * n * i + (14 * T + off)) % 14 = off ∧
      (14 * n * i + (14 * T + off)) / 14 % n = T := by
  have e : 14 * n * i + (14 * T + off) = 14 * (n * i + T) + off := by ring
  rw [e]
  refine ⟨by omega, ?_⟩
  rw [show (14 * (n * i + T) + off) / 14 = n * i + T by omega, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hT]

/-- The tile structure of a `tcgen05` site: its count, its tile and its offset. -/
theorem soft_tc_site {L : Launch} {g : Nat} {d : Softmax.D} (hT : 1 ≤ Softmax.trips L)
    (hi : Softmax.Inv L g d)
    (hs : (∃ lp c, d.site = .ld lp c) ∨ (∃ lp c, d.site = .ldW lp c) ∨
      (∃ lp c, d.site = .pst lp c) ∨ ∃ lp h, d.site = .pwait lp h) :
    Softmax.tcPos d = 14 * Softmax.tileNo d + tcOff d.site ∧ tcOff d.site < 14 ∧
      Softmax.tileNo d < Softmax.trips L ∧
      tcSite (decide (Softmax.tileNo d ≠ 0)) (tcOff d.site) = d.site := by
  have ht0 := hi.tile0
  have htr := hi.trip
  obtain ⟨site, ii, tt, ww, mm, ll⟩ := d
  simp only at ht0 htr hs ⊢
  rcases hs with ⟨lp, c, rfl⟩ | ⟨lp, c, rfl⟩ | ⟨lp, c, rfl⟩ | ⟨lp, c, rfl⟩
  · cases lp <;> rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl
    all_goals simp [Softmax.tcPos, Softmax.ldPos, Softmax.wlPos, Softmax.stPos, Softmax.waitPos,
      Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.inTrip, tcOff, tcSite] at ht0 htr ⊢
    all_goals omega
  · cases lp <;> rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl
    all_goals simp [Softmax.tcPos, Softmax.ldPos, Softmax.wlPos, Softmax.stPos, Softmax.waitPos,
      Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.inTrip, tcOff, tcSite] at ht0 htr ⊢
    all_goals omega
  · cases lp <;> rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl
    all_goals simp [Softmax.tcPos, Softmax.ldPos, Softmax.wlPos, Softmax.stPos, Softmax.waitPos,
      Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.inTrip, tcOff, tcSite] at ht0 htr ⊢
    all_goals omega
  · cases lp <;> rcases Softmax.fin2_cases c with rfl | rfl
    all_goals simp [Softmax.tcPos, Softmax.ldPos, Softmax.wlPos, Softmax.stPos, Softmax.waitPos,
      Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.inTrip, tcOff, tcSite] at ht0 htr ⊢
    all_goals omega

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **A softmax thread's `N`-th warp-collective `tcgen05` event is at `softTcAt L g N`**, and
`N` is below `14 n T`. -/
theorem soft_tc_at {g k pc : Nat} {kd : TcKind} (hw : warpOf L g < 8)
    (he : X.get (g, k) = some ⟨pc, .tc kd⟩) :
    (pc, tcStatic kd) = softTcAt L g (((X.tr g).take k).countP isTcColl) ∧
      ((X.tr g).take k).countP isTcColl < 14 * Softmax.trips L * Softmax.items L g := by
  obtain ⟨d, t, ins, o, -, hcn, hi, -, -, hf, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  have hpc : d.site.pc = pc := (fires_pc hf).symm
  rw [hcn.tcColl]
  have hT := soft_trips_pos hpre
  have hs : (∃ lp c, d.site = .ld lp c) ∨ (∃ lp c, d.site = .ldW lp c) ∨
      (∃ lp c, d.site = .pst lp c) ∨ ∃ lp h, d.site = .pwait lp h := by
    unfold Softmax.Ev at hev
    cases hsd : d.site <;> simp only [hsd, reduceCtorEq, exists_false] at hev
    all_goals first
      | exact .inl ⟨_, _, rfl⟩
      | exact .inr (.inl ⟨_, _, rfl⟩)
      | exact .inr (.inr (.inl ⟨_, _, rfl⟩))
      | exact .inr (.inr (.inr ⟨_, _, rfl⟩))
  obtain ⟨h1, h2, h3, h4⟩ := soft_tc_site hT hi hs
  have hit := hi.item (by rcases hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
    rw [h] <;> rfl)
  rw [h1]
  obtain ⟨hm, hdv⟩ := tc_decomp (i := d.i) h3 h2
  refine ⟨?_, ?_⟩
  · unfold softTcAt
    rw [hm, hdv, h4, hpc]
    congr 1
    unfold Softmax.Ev at hev
    rcases hs with ⟨lp, c, hsd⟩ | ⟨lp, c, hsd⟩ | ⟨lp, c, hsd⟩ | ⟨lp, c, hsd⟩ <;>
      simp only [hsd] at hev ⊢
    · obtain ⟨vals, hk⟩ := hev
      injection hk with hk
      subst hk
      rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl <;> simp [tcOff, tcKindAt, tcStatic]
    · injection hev with hk
      subst hk
      rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl <;> simp [tcOff, tcKindAt, tcStatic]
    · obtain ⟨vals, hk⟩ := hev
      injection hk with hk
      subst hk
      rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl <;> simp [tcOff, tcKindAt, tcStatic]
    · injection hev with hk
      subst hk
      rcases Softmax.fin2_cases c with rfl | rfl <;> simp [tcOff, tcKindAt, tcStatic]
  · have : 14 * Softmax.trips L * (d.i + 1) ≤ 14 * Softmax.trips L * Softmax.items L g :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add] at this
    omega

/-- **The softmax part of `Cross.TcAgree`.** -/
theorem Cross.TcAgree_soft {g h k k' pc pc' n : Nat} {kd kd' : TcKind} (hw : warpOf L g < 8)
    (hs : SameWarp L g h) (he : X.get (g, k) = some ⟨pc, .tc kd⟩)
    (he' : X.get (h, k') = some ⟨pc', .tc kd'⟩) (hn : X.TcK (g, k) n) (hn' : X.TcK (h, k') n) :
    pc = pc' ∧ tcStatic kd = tcStatic kd' := by
  have hw' : warpOf L h < 8 := by
    have : warpOf L g = warpOf L h := hs.2
    omega
  have a := (soft_tc_at hpre hX ht hw he).1
  have b := (soft_tc_at hpre hX ht hw' he').1
  rw [hn.2, softTcAt_warp hs] at a
  rw [hn'.2] at b
  rw [← b] at a
  injection a with a1 a2
  exact ⟨a1, a2⟩

/-- At its exit a softmax thread has made `14 n T` warp-collective `tcgen05` events. -/
theorem soft_tc_exit {g k pc : Nat} (hw : warpOf L g < 8) (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    ((X.tr g).take k).countP isTcColl = 14 * Softmax.trips L * Softmax.items L g := by
  obtain ⟨d, -, hc, hi, hs⟩ := soft_exit_state hpre hX ht hw he
  rw [hc.tcColl]
  have hti := (hi.tail (.inr (.inr hs))).1
  obtain ⟨site, ii, tt, ww, mm, ll⟩ := d
  simp only at hs hti ⊢
  subst hs hti
  simp [Softmax.tcPos, Softmax.ldPos, Softmax.wlPos, Softmax.stPos, Softmax.waitPos,
    Softmax.Site.tile0, Softmax.Site.inTrip]

/-- **The softmax part of `Cross.TcExitAgree`.** -/
theorem Cross.TcExitAgree_soft {g h k k' pc pc' : Nat} (hw : warpOf L g < 8)
    (hs : SameWarp L g h) (he : X.get (g, k) = some ⟨pc, .exit⟩)
    (he' : X.get (h, k') = some ⟨pc', .exit⟩) :
    ((X.tr g).take k).countP isTcColl = ((X.tr h).take k').countP isTcColl := by
  have hw' : warpOf L h < 8 := by
    have : warpOf L g = warpOf L h := hs.2
    omega
  rw [soft_tc_exit hpre hX ht hw he, soft_tc_exit hpre hX ht hw' he']
  obtain ⟨⟨-, -, hc⟩, -⟩ := hs
  have hi : Softmax.items L g = Softmax.items L h := by
    simp only [Softmax.items, Work.T, Work.cid, clusterOf, ctaOf]
    rw [hc]
  rw [hi]

/-- **The softmax part of `Cross.TcExitAbove`.** -/
theorem Cross.TcExitAbove_soft {g h k k' pc n : Nat} (hw : warpOf L g < 8)
    (hs : SameWarp L g h) (he' : X.get (h, k') = some ⟨pc, .exit⟩) (hn : X.TcK (g, k) n) :
    n < ((X.tr h).take k').countP isTcColl := by
  have hw' : warpOf L h < 8 := by
    have : warpOf L g = warpOf L h := hs.2
    omega
  obtain ⟨⟨⟨epc, ek⟩, hx, hcl⟩, hn⟩ := hn
  obtain ⟨tk, rfl⟩ : ∃ tk, ek = .tc tk := by cases ek <;> simp_all [isTcColl]
  have := (soft_tc_at hpre hX ht hw hx).2
  rw [soft_tc_exit hpre hX ht hw' he', ← hn]
  obtain ⟨⟨-, -, hc⟩, -⟩ := hs
  have hi : Softmax.items L g = Softmax.items L h := by
    simp only [Softmax.items, Work.T, Work.cid, clusterOf, ctaOf]
    rw [hc]
  rw [← hi]
  exact this

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof
