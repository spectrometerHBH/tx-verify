-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.FactsRows
public import Kernels.TmlFa4Fwd.Proof.Ref.CollPins
public import Kernels.TmlFa4Fwd.Proof.Ref.Time
public import Kernels.TmlFa4Fwd.Proof.Ref.LocalUb
public import Kernels.TmlFa4Fwd.Proof.Ref.Agree
public import Kernels.TmlFa4Fwd.Proof.Ref.Orders
import Tactics.KernelRfl
import Lemmas.Async.ReadReuse
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5
import Kernels.TmlFa4Fwd.Proof.Ref.Local

public section

/-! # The loader warps' collectives in closed form (`CollPins.WarpRole` for `.loader b`)

A loader lane's `n`-th warp collective (shuffle, ballot or election) has the static part
`lw_F p L b (cta, warp) n`: the startup's three shuffles and the scheduler's first pass
(`CollPins.passVF`), then, if the first pass picks a tile, per K/V packet its 32 page-row
shuffles (`.shfl .idx (i % 8) 6175` at `xl`/`xh`) followed by the packet's Bias-group elections
(warp 14 only: four groups after the first K packet, two after each warm round's K packet, one
after the warm rounds when `lw_cond`; three elections each), the second pass
(`CollPins.scanShape … true`), and last the drain's election (`de`).

* `lw_inv`: along a loader lane's trace, its elections are `lw_E` of its state and commits;
* `ld_warpRole`: the loader warps' share of `WarpRec`; `ld_warpRole_ex` in the form of
  `CollPins.warpRec_of`'s premise `hl`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.V5.Progress

noncomputable section

section LwDefs
open PTX.Kernels.TmlFa4Fwd.Proof.Loader

/-- The reference tile setup of CTA `c` (its first lane's). -/
@[expose] def lw_su (p : Params) (L : Launch) (c : Nat) : Setup :=
  setup p L (c * L.block) (vRef p L (c * L.block))

/-- Whether warp 14 (`b = false`) of CTA `c` runs the last Bias group (`tw 6`). -/
@[expose] def lw_cond (p : Params) (L : Launch) (b : Bool) (c : Nat) : Bool :=
  !b && (scmpi .gt .s (lw_su p L c).r28 10 && scmpi .lt .s (lw_su p L c).r29 0)

/-- The elections after packet `j` of a loader warp of CTA `c`: four Bias groups after the
first K packet, two after each warm round's K packet, one after the last warm round (warp 14
only), three elections per group. -/
@[expose] def lw_G (p : Params) (L : Launch) (b : Bool) (c j : Nat) : Nat :=
  if b = true then 0
  else if j = 0 then 12
  else if 2 ≤ j ∧ j % 2 = 0 ∧ j < 2 + 2 * w0 (lw_su p L c).r28 then 6
  else if j = 1 + 2 * w0 (lw_su p L c).r28 ∧ lw_cond p L b c = true then 3 else 0

/-- The elections before packet `q`. -/
@[expose] def lw_Eb (p : Params) (L : Launch) (b : Bool) (c : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => lw_Eb p L b c q + lw_G p L b c q

/-- The group index of a Bias group within its block. -/
@[expose] def lw_gOff (t : Fin 7) : Nat :=
  if t.val < 4 then t.val else if t.val < 6 then t.val - 4 else 0

/-- **The elections before a loader state**, with `nc` commits before it. -/
@[expose] def lw_E (Eb : Nat → Nat) (s : Site) (nc : Nat) : Nat :=
  match s with
  | .tw t => Eb (nc - 1) + 3 * lw_gOff t
  | .te t i => Eb (nc - 1) + 3 * lw_gOff t + i.val
  | .ta t => Eb (nc - 1) + 3 * lw_gOff t + 1
  | .tc t c => Eb (nc - 1) + 3 * lw_gOff t + 2 + c.val
  | .arrive _ _ => Eb (nc - 1)
  | _ => Eb nc

/-- The Bias-group sites. -/
@[expose] def lw_grp : Site → Bool
  | .tw _ | .te _ _ | .ta _ | .tc _ _ => true
  | _ => false

/-- The sites of the last Bias group. -/
@[expose] def lw_g6 : Site → Bool
  | .tw t | .te t _ | .ta t | .tc t _ => decide (t.val = 6)
  | _ => false

/-- The sites after the drain's election. -/
@[expose] def lw_fin : Site → Bool
  | .da | .exit => true
  | _ => false

/-- The sites whose elections before are `Eb nc` (no Bias group, no arrival). -/
@[expose] def lw_pt : Site → Bool
  | .tw _ | .te _ _ | .ta _ | .tc _ _ | .arrive _ _ => false
  | _ => true

/-- **The election invariant at a site**, `x` elections and `nc` commits before it. -/
@[expose] def lw_Ok (p : Params) (L : Launch) (b : Bool) (c : Nat) (s : Site) (x nc : Nat) :
    Prop :=
  (lw_fin s = false → x = lw_E (lw_Eb p L b c) s nc) ∧ (lw_grp s = true → b = false) ∧
    (lw_g6 s = true → lw_cond p L b c = true)

/-- Whether an event is an election. -/
@[expose] def lw_isEl (e : Event) : Bool :=
  match e.kind with
  | .elect .. => true
  | _ => false

/-- An election adds one. -/
abbrev lw_el (e : Event) : Nat := if lw_isEl e then 1 else 0

end LwDefs

section LwStep
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {p : Params} {L : Launch} {g : Nat}

theorem lw_not14 (b : Bool) : not14 (wOf b) = b := by cases b <;> decide

theorem lw_E_pt {Eb : Nat → Nat} {s : Site} (h : lw_pt s = true) (nc : Nat) :
    lw_E Eb s nc = Eb nc := by
  cases s <;> simp_all [lw_pt, lw_E]

theorem lw_ok_pt {b : Bool} {c : Nat} {s : Site} {x nc : Nat} (h : lw_pt s = true)
    (hx : x = lw_Eb p L b c nc) : lw_Ok p L b c s x nc := by
  refine ⟨fun _ => by rw [lw_E_pt h]; exact hx, fun h' => ?_, fun h' => ?_⟩ <;>
    cases s <;> simp_all [lw_pt, lw_grp, lw_g6]

theorem lw_ok_fin {b : Bool} {c : Nat} {s : Site} {x nc : Nat} (h : lw_fin s = true) :
    lw_Ok p L b c s x nc := by
  refine ⟨fun h' => by simp_all, fun h' => ?_, fun h' => ?_⟩ <;>
    cases s <;> simp_all [lw_fin, lw_grp, lw_g6]

/-- The setup's block word is the CTA's. -/
theorem lw_su_eq (hb : 0 < L.block) :
    (lw_su p L (g / L.block)).r28 = (setup p L g (vRef p L g)).r28 ∧
      (lw_su p L (g / L.block)).r29 = (setup p L g (vRef p L g)).r29 := by
  have hc : g / L.block * L.block / L.block = g / L.block := Nat.mul_div_cancel _ hb
  unfold lw_su vRef Loader.setup Loader.coords Loader.ctaW
  simp only [hc, and_self]

/-! ### The election counts -/

theorem lw_G_true {c j : Nat} : lw_G p L true c j = 0 := by simp [lw_G]

theorem lw_G_zero {c : Nat} : lw_G p L false c 0 = 12 := by simp [lw_G]

theorem lw_G_warm {c r : Nat} (h2 : 2 ≤ sv (lw_su p L c).r28)
    (hr : r < wRn (lw_su p L c).r28) : lw_G p L false c (2 + 2 * r) = 6 := by
  have := w0_of h2
  unfold lw_G
  split_ifs <;> first | rfl | omega

theorem lw_G_odd {b : Bool} {c j : Nat} (hj : j % 2 = 1)
    (hn : j ≠ 1 + 2 * w0 (lw_su p L c).r28) : lw_G p L b c j = 0 := by
  unfold lw_G
  split_ifs <;> omega

theorem lw_G_even {b : Bool} {c j : Nat} (hj : j % 2 = 0)
    (hn : 2 + 2 * w0 (lw_su p L c).r28 ≤ j) : lw_G p L b c j = 0 := by
  unfold lw_G
  split_ifs <;> omega

theorem lw_G_last {b : Bool} {c : Nat} (hc : lw_cond p L b c = true) :
    lw_G p L b c (1 + 2 * w0 (lw_su p L c).r28) = 3 := by
  have hb : b = false := by cases b <;> simp_all [lw_cond]
  subst hb
  unfold lw_G
  split_ifs <;> first | rfl | omega | simp_all

theorem lw_G_nolast {b : Bool} {c : Nat} (hc : lw_cond p L b c = false) :
    lw_G p L b c (1 + 2 * w0 (lw_su p L c).r28) = 0 := by
  unfold lw_G
  split_ifs <;> first | rfl | omega | simp_all

/-! ### Targets -/

theorem lw_pt_early {s : Site} (h : Rd.early s = true) : lw_pt s = true := by
  cases s <;> simp_all [Rd.early, lw_pt]

theorem lw_pt_pgEnter (d : D) (per : Per) (it : Fin 2) :
    lw_pt (pgEnter p L g d per it).site = true := by
  unfold pgEnter D.iteS; split_ifs <;> rfl

theorem lw_pt_afterTail (d : D) : lw_pt (afterTail p L g d).site = true := by
  unfold afterTail D.iteS
  split
  · exact lw_pt_early (Rd.early_passStart ..)
  · exact lw_pt_pgEnter ..

/-- A step's successor holds `Eb nc` elections. -/
@[expose] def lw_Tgt (p : Params) (L : Launch) (g w : Nat) (s : Site) : Prop :=
  ∀ (v : V) (kk : Fin 2) (e : Event) (d' : D), succ p L g w ⟨s, v, kk⟩ e = some (some d') →
    lw_pt d'.site = true ∧ (lw_fin s = true → lw_fin d'.site = true)

set_option hygiene false in
/-- Reduce a step to its successor and close `lw_Tgt`. -/
macro "lw_tgt" : tactic => `(tactic| (
  intro v kk e d' hn
  obtain ⟨pc, kd⟩ := e
  cases kd <;> (try simp only [succ, word32, toExit, reduceCtorEq] at hn) <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hn) <;>
    (try subst hn)
  all_goals refine ⟨?_, by simp [lw_fin]⟩
  all_goals first
    | rfl
    | exact lw_pt_early (Rd.early_passStart ..)
    | exact lw_pt_early (Rd.early_afterTotal ..)
    | exact lw_pt_pgEnter ..
    | (simp only [Option.map_eq_some_iff, Option.some.injEq] at hn
       obtain ⟨a, ha, rfl⟩ := hn
       exact lw_pt_early (Rd.early_afterTiles ha))
    | (simp only [D.ite]; split_ifs <;> rfl)
    | (unfold pkStart; split_ifs <;> rfl)
    | (fin_cases i <;> (try simp only [dwNext, D.ite]) <;> (try split_ifs) <;> rfl)))

variable {w : Nat}
theorem lw_tgt_setmax : lw_Tgt p L g w .setmax := by lw_tgt
theorem lw_tgt_word {k : Epilogue.Scan} : lw_Tgt p L g w (.word k) := by lw_tgt
theorem lw_tgt_down {k : Epilogue.Scan} : lw_Tgt p L g w (.down k) := by lw_tgt
theorem lw_tgt_up {k : Epilogue.Scan} {j : Fin 5} : lw_Tgt p L g w (.up k j) := by lw_tgt
theorem lw_tgt_total {k : Epilogue.Scan} : lw_Tgt p L g w (.total k) := by lw_tgt
theorem lw_tgt_vote {l : Bool} : lw_Tgt p L g w (.vote l) := by lw_tgt
theorem lw_tgt_pre {l : Bool} : lw_Tgt p L g w (.pre l) := by lw_tgt
theorem lw_tgt_tiles {l : Bool} : lw_Tgt p L g w (.tiles l) := by lw_tgt
theorem lw_tgt_q0 : lw_Tgt p L g w .q0 := by lw_tgt
theorem lw_tgt_q1 : lw_Tgt p L g w .q1 := by lw_tgt
theorem lw_tgt_uk : lw_Tgt p L g w .uk := by lw_tgt
theorem lw_tgt_pgLd {per : Per} {it : Fin 2} : lw_Tgt p L g w (.pgLd per it) := by lw_tgt
theorem lw_tgt_pgSt {per : Per} {it : Fin 2} : lw_Tgt p L g w (.pgSt per it) := by lw_tgt
theorem lw_tgt_rwSt {per : Per} {it : Fin 2} : lw_Tgt p L g w (.rwSt per it) := by lw_tgt
theorem lw_tgt_slot {per : Per} {hv : Bool} : lw_Tgt p L g w (.slot per hv) := by lw_tgt
theorem lw_tgt_ptP {per : Per} {hv : Bool} {it : Fin 2} : lw_Tgt p L g w (.ptP per hv it) := by
  lw_tgt
theorem lw_tgt_ptR {per : Per} {hv : Bool} {it : Fin 2} : lw_Tgt p L g w (.ptR per hv it) := by
  lw_tgt
theorem lw_tgt_ptS {per : Per} {hv : Bool} {it : Fin 2} : lw_Tgt p L g w (.ptS per hv it) := by
  lw_tgt
theorem lw_tgt_lw {per : Per} {hv : Bool} {h : Fin 2} : lw_Tgt p L g w (.lw per hv h) := by
  lw_tgt
theorem lw_tgt_xl {per : Per} {hv : Bool} {i : Fin 16} : lw_Tgt p L g w (.xl per hv i) := by
  lw_tgt
theorem lw_tgt_xh {per : Per} {hv : Bool} {i : Fin 16} : lw_Tgt p L g w (.xh per hv i) := by
  lw_tgt
theorem lw_tgt_cp {per : Per} {hv : Bool} {i : Fin 16} {c : Fin 2} :
    lw_Tgt p L g w (.cp per hv i c) := by lw_tgt
theorem lw_tgt_dw {i : Fin 3} : lw_Tgt p L g w (.dw i) := by lw_tgt
theorem lw_tgt_dq : lw_Tgt p L g w .dq := by lw_tgt
theorem lw_tgt_da : lw_Tgt p L g w .da := by lw_tgt
theorem lw_tgt_exit : lw_Tgt p L g w .exit := by lw_tgt

/-! ### The election step -/

/-- Only the Bias groups' and the drain's elections are elections. -/
theorem lw_ev_el {d : D} {e : Event} (hev : Ev p L g w d e) (hel : lw_isEl e = true) :
    (∃ t i, d.site = .te t i) ∨ d.site = .de := by
  rcases d with ⟨site, v, k⟩
  obtain ⟨pc, kind⟩ := e
  cases kind <;> simp only [lw_isEl, Bool.false_eq_true] at hel
  cases site
  case word sk => cases sk <;> simp [Ev] at hev
  case te t i => exact .inl ⟨t, i, rfl⟩
  case de => exact .inr rfl
  all_goals simp [Ev] at hev

theorem lw_el_zero {d : D} {e : Event} (hev : Ev p L g w d e) (hte : ∀ t i, d.site ≠ .te t i)
    (hde : d.site ≠ .de) : lw_el e = 0 := by
  cases h : lw_isEl e
  · simp [lw_el, h]
  · rcases lw_ev_el hev h with ⟨t, i, h'⟩ | h'
    · exact absurd h' (hte t i)
    · exact absurd h' hde

variable (p L) in
/-- **The step obligation of the election invariant at site `s`.** -/
@[expose] def lw_StepOk (b : Bool) (g : Nat) (s : Site) : Prop :=
  ∀ (v : V) (kk : Fin 2) (e : Event) (d' : D) (x nc ns nv : Nat),
    lw_Ok p L b (g / L.block) s x nc → LFits p L g ⟨s, v, kk⟩ ns nv nc →
    Ev p L g (wOf b) ⟨s, v, kk⟩ e → succ p L g (wOf b) ⟨s, v, kk⟩ e = some (some d') →
    lw_Ok p L b (g / L.block) d'.site (x + lw_el e) (nc + cm e)

theorem lw_step_pt {b : Bool} {s : Site} (hT : lw_Tgt p L g (wOf b) s) (hpt : lw_pt s = true)
    (hc : cmAt s = 0) (hte : ∀ t i, s ≠ .te t i) (hde : s ≠ .de) : lw_StepOk p L b g s := by
  intro v kk e d' x nc ns nv hO _ hev hn
  rw [lw_el_zero hev hte hde, (ev_counts hev).2.2, hc, Nat.add_zero, Nat.add_zero]
  obtain ⟨h1, h2⟩ := hT v kk e d' hn
  by_cases hf : lw_fin s = true
  · exact lw_ok_fin (h2 hf)
  · have hx := hO.1 (by simpa using hf)
    rw [lw_E_pt hpt] at hx
    by_cases hf' : lw_fin d'.site = true
    · exact lw_ok_fin hf'
    · exact lw_ok_pt h1 hx

theorem lw_step_de {b : Bool} : lw_StepOk p L b g .de := by
  intro v kk e d' x nc ns nv _ _ _ hn
  apply lw_ok_fin
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [succ, toExit, reduceCtorEq] at hn
  split at hn
  · simp only [Option.some.injEq] at hn; subst hn; rfl
  · split at hn
    · simp only [Option.some.injEq] at hn; subst hn; rfl
    · cases hn

theorem lw_step_commit {b : Bool} {per : Per} {hv : Bool} :
    lw_StepOk p L b g (.commit per hv) := by
  intro v kk e d' x nc ns nv hO _ hev hn
  rw [lw_el_zero hev (by simp) (by simp), (ev_counts hev).2.2]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  have hx := hO.1 rfl
  refine ⟨fun _ => ?_, fun h => by simp [lw_grp] at h, fun h => by simp [lw_g6] at h⟩
  simp only [lw_E, cmAt, Nat.add_zero] at hx ⊢
  simp [hx]

/-! ### The ends of the packets -/

theorem lw_blk (hb0 : 0 < L.block) {s : Site} {v : V} {kk : Fin 2} {ns nv nc : Nat}
    (hb : (bc s).isSome = true) (hF : LFits p L g ⟨s, v, kk⟩ ns nv nc) :
    v.su.r28 = (lw_su p L (g / L.block)).r28 ∧ v.su.r29 = (lw_su p L (g / L.block)).r29 ∧
      v.su.r31 = addi v.su.r28 (-1) ∧ RoundsB (bc s) (inBlk s) v nc := by
  obtain ⟨-, -, hsu, ⟨h31, hR⟩, -, -⟩ := (lfits_blk hb).mp hF
  exact ⟨by rw [hsu, (lw_su_eq hb0).1], by rw [hsu, (lw_su_eq hb0).2], h31, hR⟩

theorem lw_ok_afterWarm {b : Bool} {c : Nat} {d : D} {x nc : Nat}
    (h28 : d.v.su.r28 = (lw_su p L c).r28) (h29 : d.v.su.r29 = (lw_su p L c).r29)
    (hx : x = lw_Eb p L b c (nc - 1)) (hx0 : lw_cond p L b c = false → x = lw_Eb p L b c nc) :
    lw_Ok p L b c (afterWarm p L g (wOf b) d).site x nc := by
  rw [afterWarm_eq, lw_not14, h28, h29]
  have hk : (b || !(scmpi .gt .s (lw_su p L c).r28 10 && scmpi .lt .s (lw_su p L c).r29 0)) =
      !lw_cond p L b c := by
    unfold lw_cond; cases b <;> simp
  rw [hk]
  cases hc : lw_cond p L b c <;>
    simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
  · exact lw_ok_pt (lw_pt_afterTail _) (hx0 hc)
  · refine ⟨fun _ => ?_, fun _ => ?_, fun _ => hc⟩
    · simp [lw_E, lw_gOff, hx]
    · cases b <;> simp_all [lw_cond]

theorem lw_step_arrive_pf (hb0 : 0 < L.block) {b : Bool} :
    lw_StepOk p L b g (.arrive .prime false) := by
  intro v kk e d' x nc ns nv hO hF hev hn
  rw [lw_el_zero hev (by simp) (by simp), (ev_counts hev).2.2]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨-, -, -, hR⟩ := lw_blk hb0 rfl hF
  have hx := hO.1 rfl
  simp only [RoundsB, bc, inBlk, Bool.false_eq_true, ↓reduceIte] at hR
  simp only [lw_E, cmAt, Nat.add_zero] at hx ⊢
  subst hR
  cases b
  · simp only [afterArrive, D.ite, D.mk', lw_not14, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun _ => ?_, fun _ => rfl, fun h => by simp [lw_g6] at h⟩
    simp [lw_E, lw_gOff, hx]
  · simp only [afterArrive, D.ite, D.mk', lw_not14, ↓reduceIte]
    exact lw_ok_pt rfl (by simp [hx, lw_Eb, lw_G_true])

theorem lw_step_arrive_pt (hb0 : 0 < L.block) {b : Bool} :
    lw_StepOk p L b g (.arrive .prime true) := by
  intro v kk e d' x nc ns nv hO hF hev hn
  rw [lw_el_zero hev (by simp) (by simp), (ev_counts hev).2.2]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨h28, h29, -, hR⟩ := lw_blk hb0 rfl hF
  have hx := hO.1 rfl
  simp only [RoundsB, bc, inBlk, ↓reduceIte] at hR
  simp only [lw_E, cmAt, Nat.add_zero] at hx ⊢
  subst hR
  simp only [afterArrive]
  rw [afterPrime_eq]
  by_cases hc : sv v.su.r28 < 2
  · rw [iteS_pos (by rw [scmpi_lt_s _ (by decide) (by decide)]; exact decide_eq_true hc)
      (afterWarm_k _)]
    refine lw_ok_afterWarm h28 h29 hx fun hc0 => ?_
    have hw : w0 (lw_su p L (g / L.block)).r28 = 0 := by
      rw [← h28]; unfold w0; simp [hc]
    have h1 := lw_G_nolast (p := p) (L := L) hc0
    rw [hw] at h1
    rw [hx]
    show _ = lw_Eb p L b _ 1 + lw_G p L b _ 1
    rw [h1]; rfl
  · rw [iteS_neg (by rw [scmpi_lt_s _ (by decide) (by decide)]; exact decide_eq_false hc)
      (pgEnter_k _ _ _)]
    refine lw_ok_pt (lw_pt_pgEnter ..) ?_
    have hw := w0_of (show 2 ≤ sv v.su.r28 by omega)
    have hp1 := wRn_pos (show 2 ≤ sv v.su.r28 by omega)
    rw [h28] at hw hp1
    rw [hx]
    show _ = lw_Eb p L b _ 1 + lw_G p L b _ 1
    rw [lw_G_odd (by decide) (by omega)]; rfl

theorem lw_step_arrive_wf (hb0 : 0 < L.block) {b : Bool} :
    lw_StepOk p L b g (.arrive .warm false) := by
  intro v kk e d' x nc ns nv hO hF hev hn
  rw [lw_el_zero hev (by simp) (by simp), (ev_counts hev).2.2]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨-, -, -, hR⟩ := lw_blk hb0 rfl hF
  have hx := hO.1 rfl
  simp only [RoundsB, bc, inBlk, Bool.false_eq_true, ↓reduceIte] at hR
  obtain ⟨r, -, -, -, hnc⟩ := hR
  simp only [lw_E, cmAt, Nat.add_zero] at hx ⊢
  obtain ⟨q, rfl⟩ : ∃ q, nc = q + 1 := ⟨nc - 1, by omega⟩
  cases b
  · simp only [afterArrive, D.ite, D.mk', lw_not14, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun _ => ?_, fun _ => rfl, fun h => by simp [lw_g6] at h⟩
    simp [lw_E, lw_gOff, hx]
  · simp only [afterArrive, D.ite, D.mk', lw_not14, ↓reduceIte]
    exact lw_ok_pt rfl (by simp [hx, lw_Eb, lw_G_true])

theorem lw_step_arrive_wt (hb0 : 0 < L.block) {b : Bool} :
    lw_StepOk p L b g (.arrive .warm true) := by
  intro v kk e d' x nc ns nv hO hF hev hn
  rw [lw_el_zero hev (by simp) (by simp), (ev_counts hev).2.2]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨h28, h29, h31, hR⟩ := lw_blk hb0 rfl hF
  have hx := hO.1 rfl
  simp only [RoundsB, bc, inBlk, ↓reduceIte] at hR
  obtain ⟨r, hr, h2, hlt, hnc⟩ := hR
  simp only [lw_E, cmAt, Nat.add_zero] at hx ⊢
  simp only [afterArrive]
  have h9 := wRn_le v.su.r28
  have hw := w0_of h2
  have ha : addi v.rnd 1 = W (r + 1) := by rw [hr]; exact addi1_W (by omega)
  rw [warmEnd_eq]
  rw [ha, warmRounds_eq h31, scmp_ne_b_W (by omega) (by omega)]
  rw [h28] at hw hlt h9
  have hEb : lw_Eb p L b (g / L.block) nc =
      lw_Eb p L b (g / L.block) (nc - 1) + lw_G p L b (g / L.block) (3 + 2 * r) := by
    obtain ⟨q, rfl⟩ : ∃ q, nc = q + 1 := ⟨nc - 1, by omega⟩
    rw [show 3 + 2 * r = q by omega]; rfl
  by_cases hc : r + 1 = wRn v.su.r28
  · rw [iteS_neg (decide_eq_false (not_not.mpr hc)) (afterWarm_k _)]
    rw [h28] at hc
    refine lw_ok_afterWarm h28 h29 hx fun hc0 => ?_
    rw [hEb, hx, show 3 + 2 * r = 1 + 2 * w0 (lw_su p L (g / L.block)).r28 by omega,
      lw_G_nolast hc0]; rfl
  · rw [iteS_pos (decide_eq_true hc) (pgEnter_k _ _ _)]
    rw [h28] at hc
    refine lw_ok_pt (lw_pt_pgEnter ..) ?_
    rw [hEb, hx, lw_G_odd (by omega) (by omega)]; rfl

theorem lw_step_arrive_sf (hb0 : 0 < L.block) {b : Bool} :
    lw_StepOk p L b g (.arrive .steady false) := by
  intro v kk e d' x nc ns nv hO hF hev hn
  rw [lw_el_zero hev (by simp) (by simp), (ev_counts hev).2.2]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨h28, -, -, hR⟩ := lw_blk hb0 rfl hF
  have hx := hO.1 rfl
  simp only [RoundsB, bc, inBlk, Bool.false_eq_true, ↓reduceIte] at hR
  obtain ⟨r, -, hle, -, hnc⟩ := hR
  simp only [lw_E, cmAt, Nat.add_zero] at hx ⊢
  rw [h28] at hle hnc
  simp only [afterArrive]
  refine lw_ok_pt rfl ?_
  obtain ⟨q, rfl⟩ : ∃ q, nc = q + 1 := ⟨nc - 1, by omega⟩
  rw [hx]
  show _ = lw_Eb p L b _ q + lw_G p L b _ q

  rw [lw_G_even (by omega) (by omega)]; rfl

theorem lw_step_arrive_st (hb0 : 0 < L.block) {b : Bool} :
    lw_StepOk p L b g (.arrive .steady true) := by
  intro v kk e d' x nc ns nv hO hF hev hn
  rw [lw_el_zero hev (by simp) (by simp), (ev_counts hev).2.2]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  obtain ⟨h28, -, -, hR⟩ := lw_blk hb0 rfl hF
  have hx := hO.1 rfl
  simp only [RoundsB, bc, inBlk, ↓reduceIte] at hR
  obtain ⟨r, -, hle, -, hnc⟩ := hR
  simp only [lw_E, cmAt, Nat.add_zero] at hx ⊢
  rw [h28] at hle hnc
  simp only [afterArrive]
  have hpt : lw_pt (steadyEnd p L g ⟨.arrive .steady true, v, kk⟩).site = true := by
    rw [steadyEnd_eq]; unfold D.iteS; split
    · exact lw_pt_pgEnter ..
    · exact lw_pt_early (Rd.early_passStart ..)
  refine lw_ok_pt hpt ?_
  obtain ⟨q, rfl⟩ : ∃ q, nc = q + 1 := ⟨nc - 1, by omega⟩
  rw [hx]
  show _ = lw_Eb p L b _ q + lw_G p L b _ q
  rw [lw_G_odd (by omega) (by omega)]; rfl

/-! ### The Bias groups -/

variable (p L) in
/-- The commits before a Bias group `t`'s sites. -/
@[expose] def lw_GN (c : Nat) (t : Fin 7) (nc : Nat) : Prop :=
  if t.val < 4 then nc = 1
  else if t.val < 6 then ∃ r, 2 ≤ sv (lw_su p L c).r28 ∧ r < wRn (lw_su p L c).r28 ∧
    nc = 3 + 2 * r
  else 2 ≤ sv (lw_su p L c).r28 ∧ nc = 2 + 2 * wRn (lw_su p L c).r28

theorem lw_gn_of {c : Nat} {t : Fin 7} {v : V} {nc : Nat}
    (h28 : v.su.r28 = (lw_su p L c).r28)
    (h : RoundsB (some (if t.val < 4 then .prime else if t.val < 6 then .warm else .tma6))
      (if t.val < 6 then 1 else 0) v nc) : lw_GN p L c t nc := by
  unfold lw_GN
  rw [← h28]
  by_cases h4 : t.val < 4
  · simp only [h4, show t.val < 6 by omega, ↓reduceIte, RoundsB] at h ⊢; exact h
  · by_cases h6 : t.val < 6
    · simp only [h4, h6, ↓reduceIte, RoundsB] at h ⊢
      obtain ⟨r, -, h2, hlt, hnc⟩ := h
      exact ⟨r, h2, hlt, by omega⟩
    · simp only [h4, h6, ↓reduceIte, RoundsB] at h ⊢
      exact ⟨h.2.1, by omega⟩

theorem lw_Eb_succ {b : Bool} {c : Nat} (q : Nat) :
    lw_Eb p L b c (q + 1) = lw_Eb p L b c q + lw_G p L b c q := rfl

theorem lw_ok_groupEnd {c : Nat} {d : D} {t : Fin 7} {x nc : Nat} (hN : lw_GN p L c t nc)
    (h6 : t.val = 6 → lw_cond p L false c = true)
    (hx : x = lw_Eb p L false c (nc - 1) + 3 * lw_gOff t + 3) :
    lw_Ok p L false c (groupEnd p L g d t).site x nc := by
  have hg : ∀ (s : Site), lw_grp s = true → lw_g6 s = false → lw_fin s = false →
      x = lw_E (lw_Eb p L false c) s nc → lw_Ok p L false c s x nc :=
    fun s _ h6' _ hx' => ⟨fun _ => hx', fun _ => rfl, fun h => by rw [h6'] at h; cases h⟩
  unfold lw_GN at hN
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩
  · exact hg (.tw 1) rfl rfl rfl (by simp [lw_E, lw_gOff, hx])
  · exact hg (.tw 2) rfl rfl rfl (by simp [lw_E, lw_gOff, hx])
  · exact hg (.tw 3) rfl rfl rfl (by simp [lw_E, lw_gOff, hx])
  · simp only [show 3 < 4 by omega, ↓reduceIte] at hN
    refine lw_ok_pt (s := .slot .prime true) rfl ?_
    rw [hx, hN]
    simp [lw_Eb, lw_G_zero, lw_gOff]
  · exact hg (.tw 5) rfl rfl rfl (by simp [lw_E, lw_gOff, hx])
  · simp only [show ¬ (5 < 4) by omega, show 5 < 6 by omega, ↓reduceIte] at hN
    obtain ⟨r, h2, hlt, rfl⟩ := hN
    refine lw_ok_pt (s := .slot .warm true) rfl ?_
    rw [hx, show 3 + 2 * r = (2 + 2 * r) + 1 by omega, lw_Eb_succ, lw_G_warm h2 hlt,
      Nat.add_sub_cancel]
    simp [lw_gOff]
  · simp only [show ¬ (6 < 4) by omega, show ¬ (6 < 6) by omega, ↓reduceIte] at hN
    obtain ⟨h2, hnc⟩ := hN
    show lw_Ok p L false c (afterTail p L g d).site x _
    refine lw_ok_pt (lw_pt_afterTail _) ?_
    have := lw_G_last (p := p) (L := L) (h6 rfl)
    rw [w0_of h2] at this
    rw [hx, hnc, show 2 + 2 * wRn (lw_su p L c).r28 = (1 + 2 * wRn (lw_su p L c).r28) + 1 by omega,
      lw_Eb_succ, this, Nat.add_sub_cancel]
    simp [lw_gOff]
  · omega

theorem lw_grp_nc (hb0 : 0 < L.block) {s : Site} {t : Fin 7} {v : V} {kk : Fin 2}
    {ns nv nc : Nat}
    (hs : s = .tw t ∨ (∃ i, s = .te t i) ∨ s = .ta t ∨ ∃ c, s = .tc t c)
    (hF : LFits p L g ⟨s, v, kk⟩ ns nv nc) : lw_GN p L (g / L.block) t nc := by
  have hb : (bc s).isSome = true := by
    rcases hs with rfl | ⟨i, rfl⟩ | rfl | ⟨c, rfl⟩ <;> rfl
  obtain ⟨h28, -, -, hR⟩ := lw_blk hb0 hb hF
  refine lw_gn_of h28 ?_
  rcases hs with rfl | ⟨i, rfl⟩ | rfl | ⟨c, rfl⟩ <;> exact hR

theorem lw_step_tw {b : Bool} {t : Fin 7} : lw_StepOk p L b g (.tw t) := by
  intro v kk e d' x nc ns nv hO _ hev hn
  rw [lw_el_zero hev (by simp) (by simp), (ev_counts hev).2.2]
  simp only [cmAt, Nat.add_zero]
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [succ, reduceCtorEq] at hn
  simp only [Option.some.injEq] at hn
  subst hn
  split
  · have hx := hO.1 rfl
    refine ⟨fun _ => ?_, fun _ => hO.2.1 rfl, fun h => hO.2.2 h⟩
    simp only [lw_E] at hx ⊢
    simpa using hx
  · exact hO

theorem lw_step_ta {b : Bool} {t : Fin 7} : lw_StepOk p L b g (.ta t) := by
  intro v kk e d' x nc ns nv hO _ hev hn
  rw [lw_el_zero hev (by simp) (by simp), (ev_counts hev).2.2]
  simp only [cmAt, Nat.add_zero]
  simp only [succ, Option.some.injEq] at hn
  subst hn
  have hx := hO.1 rfl
  refine ⟨fun _ => ?_, fun _ => hO.2.1 rfl, fun h => hO.2.2 h⟩
  simp only [lw_E] at hx ⊢
  simpa using hx

theorem lw_step_tc (hb0 : 0 < L.block) {b : Bool} {t : Fin 7} {c : Fin 2} :
    lw_StepOk p L b g (.tc t c) := by
  intro v kk e d' x nc ns nv hO hF hev hn
  rw [lw_el_zero hev (by simp) (by simp), (ev_counts hev).2.2]
  simp only [cmAt, Nat.add_zero]
  have hx := hO.1 rfl
  have hb := hO.2.1 rfl
  subst hb
  simp only [succ] at hn
  split at hn
  · rename_i hc
    simp only [Option.some.injEq] at hn
    subst hn
    refine ⟨fun _ => ?_, fun _ => rfl, fun h => hO.2.2 h⟩
    simp only [lw_E] at hx ⊢
    rw [hc] at hx
    simpa using hx
  · rename_i hc
    simp only [Option.some.injEq] at hn
    subst hn
    refine lw_ok_groupEnd (lw_grp_nc hb0 (.inr (.inr (.inr ⟨_, rfl⟩))) hF)
      (fun h6 => hO.2.2 (by simp [lw_g6, h6])) ?_
    simp only [lw_E] at hx
    rw [show c.val = 1 by omega] at hx
    omega

theorem lw_step_te (hb0 : 0 < L.block) {b : Bool} {t : Fin 7} {i : Fin 3} :
    lw_StepOk p L b g (.te t i) := by
  intro v kk e d' x nc ns nv hO hF hev hn
  rw [(ev_counts hev).2.2]
  simp only [cmAt, Nat.add_zero]
  have hx := hO.1 rfl
  have hb := hO.2.1 rfl
  subst hb
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [succ, reduceCtorEq] at hn
  simp only [Option.some.injEq] at hn
  subst hn
  simp only [lw_el, lw_isEl, ↓reduceIte]
  simp only [lw_E] at hx
  split
  · fin_cases i
    · refine ⟨fun _ => ?_, fun _ => rfl, fun h => hO.2.2 h⟩
      simp [teElected, lw_E, hx]
    · refine ⟨fun _ => ?_, fun _ => rfl, fun h => hO.2.2 h⟩
      simp [teElected, lw_E, hx]
    · refine ⟨fun _ => ?_, fun _ => rfl, fun h => hO.2.2 h⟩
      simp [teElected, lw_E, hx]
  · fin_cases i
    · refine ⟨fun _ => ?_, fun _ => rfl, fun h => hO.2.2 h⟩
      simp [teNext, lw_E, hx]
    · refine ⟨fun _ => ?_, fun _ => rfl, fun h => hO.2.2 h⟩
      simp [teNext, lw_E, hx]
    · refine lw_ok_groupEnd (lw_grp_nc hb0 (.inr (.inl ⟨_, rfl⟩)) hF)
        (fun h6 => hO.2.2 (by simp [lw_g6, h6])) ?_
      simp only at hx
      omega

/-- **Every loader step keeps the election invariant.** -/
theorem lw_step_all (hb0 : 0 < L.block) {b : Bool} (s : Site) : lw_StepOk p L b g s := by
  cases s
  case arrive per hv =>
    cases per <;> cases hv
    · exact lw_step_arrive_pf hb0
    · exact lw_step_arrive_pt hb0
    · exact lw_step_arrive_wf hb0
    · exact lw_step_arrive_wt hb0
    · exact lw_step_arrive_sf hb0
    · exact lw_step_arrive_st hb0
  case commit => exact lw_step_commit
  case de => exact lw_step_de
  case tw => exact lw_step_tw
  case te => exact lw_step_te hb0
  case ta => exact lw_step_ta
  case tc => exact lw_step_tc hb0
  case setmax => exact lw_step_pt lw_tgt_setmax rfl rfl (by simp) (by simp)
  case word => exact lw_step_pt lw_tgt_word rfl rfl (by simp) (by simp)
  case down => exact lw_step_pt lw_tgt_down rfl rfl (by simp) (by simp)
  case up => exact lw_step_pt lw_tgt_up rfl rfl (by simp) (by simp)
  case total => exact lw_step_pt lw_tgt_total rfl rfl (by simp) (by simp)
  case vote => exact lw_step_pt lw_tgt_vote rfl rfl (by simp) (by simp)
  case pre => exact lw_step_pt lw_tgt_pre rfl rfl (by simp) (by simp)
  case tiles => exact lw_step_pt lw_tgt_tiles rfl rfl (by simp) (by simp)
  case q0 => exact lw_step_pt lw_tgt_q0 rfl rfl (by simp) (by simp)
  case q1 => exact lw_step_pt lw_tgt_q1 rfl rfl (by simp) (by simp)
  case uk => exact lw_step_pt lw_tgt_uk rfl rfl (by simp) (by simp)
  case pgLd => exact lw_step_pt lw_tgt_pgLd rfl rfl (by simp) (by simp)
  case pgSt => exact lw_step_pt lw_tgt_pgSt rfl rfl (by simp) (by simp)
  case rwSt => exact lw_step_pt lw_tgt_rwSt rfl rfl (by simp) (by simp)
  case slot => exact lw_step_pt lw_tgt_slot rfl rfl (by simp) (by simp)
  case ptP => exact lw_step_pt lw_tgt_ptP rfl rfl (by simp) (by simp)
  case ptR => exact lw_step_pt lw_tgt_ptR rfl rfl (by simp) (by simp)
  case ptS => exact lw_step_pt lw_tgt_ptS rfl rfl (by simp) (by simp)
  case lw => exact lw_step_pt lw_tgt_lw rfl rfl (by simp) (by simp)
  case xl => exact lw_step_pt lw_tgt_xl rfl rfl (by simp) (by simp)
  case xh => exact lw_step_pt lw_tgt_xh rfl rfl (by simp) (by simp)
  case cp => exact lw_step_pt lw_tgt_cp rfl rfl (by simp) (by simp)
  case dw => exact lw_step_pt lw_tgt_dw rfl rfl (by simp) (by simp)
  case dq => exact lw_step_pt lw_tgt_dq rfl rfl (by simp) (by simp)
  case da => exact lw_step_pt lw_tgt_da rfl rfl (by simp) (by simp)
  case exit => exact lw_step_pt lw_tgt_exit rfl rfl (by simp) (by simp)

end LwStep

/-! ## The election invariant along the trace -/

section LwTrace
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L} {g : Nat}
  {b0 : Bool}

/-- The elections of thread `g` before its event `k`. -/
abbrev lw_elc (X : Execution) (g k : Nat) : Nat := ((X.tr g).take k).countP lw_isEl

/-- **No election at a startup state of a warp other than warp 0.** -/
theorem lw_start_noEl (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hw0 : Thread.warp L g ≠ 0) {k : Nat} {s : Startup.D} {e : Event}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inl s)))
    (he : X.get (g, k) = some e) : lw_isEl e = false := by
  by_cases hu : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hu
    obtain ⟨pc, kd⟩ := e
    simp only at hf; subst hf; rfl
  have hnu : ∀ f, e.kind ≠ .ub f := fun f h => hu ⟨f, h⟩
  have hE := Thread.start_ev hp hX he hnu hσ
  have hx := Thread.inl_exit (R := Thread.roleCtl p L) hσ
  have hei := NextLag.no_ei hp hX hg hw0 hσ
  obtain ⟨pc, kd⟩ := e
  obtain ⟨site, x1, x2, x3⟩ := s
  cases site with
  | sh j =>
    rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
      first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl) | omega
  | elect j => cases hei
  | init n => cases hei
  | fence => have h : kd = .fenceMbarInit := hE; subst h; rfl
  | bar => have h : kd = .bar 0 none .sync := hE; subst h; rfl
  | enter r => simp [Thread.exit] at hx

/-- No election before a startup state's next event. -/
theorem lw_start_elc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hw0 : Thread.warp L g ≠ 0) {k : Nat} {s : Startup.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inl s))) :
    lw_elc X g (k + 1) = 0 := by
  apply Thread.countP_zero
  intro j hj e he
  obtain ⟨s', hσ'⟩ := Thread.inl_le (R := Thread.roleCtl p L) hσ (Nat.le_of_lt_succ hj)
  exact lw_start_noEl hp hX hg hw0 hσ' he

theorem lw_warp_ne0 (hr : Role.ofWarp (Thread.warp L g) = .loader b0) : Thread.warp L g ≠ 0 := by
  intro h; rw [h] at hr; simp [Role.ofWarp] at hr

variable (p L X S) in
/-- **The loader lane's election invariant**. -/
@[expose] def lw_Inv (b : Bool) (g : Nat) (d : D) (k : Nat) : Prop :=
  k < (X.tr g).length → RecvBefore L X S g k →
    lw_Ok p L b (g / L.block) d.site (lw_elc X g k) (cmc X g k)

theorem lw_inv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0) :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b0, d⟩)) →
      lw_Inv p L X S b0 g d k := by
  have hb0 : 0 < L.block := by rw [hp.block]; omega
  have hU : UsedK p X := fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he
  have hI := Local.inputWords hp hX
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b0)
    (fun d k => lw_Inv p L X S b0 g d k) ?_ ?_
  · intro k s e hσ he h1 hk hrb
    have hF := linv hp hX hI hU hS hg hr (k + 1) _ hk.le h1 hk hrb
    have hc0 : cmc X g (k + 1) = 0 := by
      have := hF; simp only [LFits, ↓reduceIte] at this; exact this.2.2
    refine lw_ok_pt (s := .setmax) rfl ?_
    rw [lw_start_elc hp hX hg (lw_warp_ne0 hr) hσ, hc0]; rfl
  · intro k d e d' hσ hP he hn hlt hrb
    have hk : k < (X.tr g).length := by omega
    have hrb' : RecvBefore L X S g k := fun i hi => hrb i (by omega)
    have hO := hP hk hrb'
    have hub := Thread.not_last hX he hlt
    obtain ⟨hF, hev⟩ := fits_at hp hX hI hU hS hg hr hσ hrb' he hub
    obtain ⟨s, v, kk⟩ := d
    have h2 := lw_step_all hb0 s v kk e d' _ _ _ _ hO hF hev hn
    have he1 := Thread.countP_succ (X := X) he lw_isEl
    have hc1 := Thread.countP_succ (X := X) he TraceLoader.isACom
    show lw_Ok p L b0 (g / L.block) d'.site (lw_elc X g (k + 1)) (cmc X g (k + 1))
    simp only [lw_elc, cmc] at h2 ⊢
    rw [he1, hc1]
    exact h2

end LwTrace

/-! ## The loader warps' collectives in closed form -/

section LwShape
open PTX.Kernels.TmlFa4Fwd.Proof.Loader

/-- The tile's packets (32 page-row shuffles each, then the packet's elections), from packet `q`,
`m` packets left, then `tail`. -/
@[expose] def lw_bodyF (p : Params) (L : Launch) (b : Bool) (c : Nat) (tail : Nat → CollShape) :
    Nat → Nat → Nat → CollShape
  | 0, _, o => tail o
  | m + 1, q, o =>
    if o < 32 then .shfl .idx (o / 2 % 8) 6175
    else if o - 32 < lw_G p L b c q then .elect 4294967295
    else lw_bodyF p L b c tail m (q + 1) (o - 32 - lw_G p L b c q)

/-- After the tile's packets: the second pass, then the drain's election. -/
@[expose] def lw_tail (p : Params) (c o : Nat) : CollShape :=
  if o < passLen p c true then CollPins.scanShape p c true o else .elect 4294967295

/-- **The loader warp `b`'s static parts**: the startup's shuffles and the first pass, then, if
the first pass picks a tile, the packets with their elections and the second pass; last the
drain's election. -/
@[expose] def lw_F (p : Params) (L : Launch) (b : Bool) (key : Nat × Nat) (n : Nat) :
    CollShape :=
  if n < 3 + passLen p key.1 false then CollPins.passVF p key.1 0 n
  else if picks p key.1 then
    lw_bodyF p L b key.1 (lw_tail p key.1) (ldPk p L (key.1 * L.block)) 0
      (n - (3 + passLen p key.1 false))
  else .elect 4294967295

variable {p : Params} {L : Launch}

theorem lw_ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem lw_ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem lw_bodyF_full {b : Bool} {c : Nat} {tail : Nat → CollShape}
    (ht : ∀ o, (tail o).Full) : ∀ m q o, (lw_bodyF p L b c tail m q o).Full
  | 0, _, o => ht o
  | m + 1, q, o => by
    unfold lw_bodyF
    split_ifs
    · trivial
    · rfl
    · exact lw_bodyF_full ht m (q + 1) _

theorem lw_tail_full (c o : Nat) : (lw_tail p c o).Full := by
  unfold lw_tail; split_ifs
  · exact CollPins.scanShape_full ..
  · rfl

theorem lw_F_full (b : Bool) : CollPins.FullF (lw_F p L b) := by
  intro key n
  unfold lw_F
  split_ifs
  · exact CollPins.passVF_full ..
  · generalize ldPk p L (key.1 * L.block) = M
    generalize n - (3 + passLen p key.1 false) = o
    exact (@lw_bodyF_full p L b key.1 (lw_tail p key.1) (lw_tail_full key.1)) _ _ _
  · show (4294967295 : Nat) = 4294967295
    rfl

/-- **Skipping `n` packets.** -/
theorem lw_bodyF_skip {b : Bool} {c : Nat} {tail : Nat → CollShape} :
    ∀ n m o, lw_bodyF p L b c tail (n + m) 0 (32 * n + lw_Eb p L b c n + o) =
      lw_bodyF p L b c tail m n o
  | 0, m, o => by simp [lw_Eb]
  | n + 1, m, o => by
    have ih := lw_bodyF_skip (b := b) (c := c) (tail := tail) n (m + 1)
      (32 + lw_G p L b c n + o)
    rw [show n + (m + 1) = n + 1 + m by omega,
      show 32 * n + lw_Eb p L b c n + (32 + lw_G p L b c n + o) =
        32 * (n + 1) + lw_Eb p L b c (n + 1) + o by rw [lw_Eb_succ]; omega] at ih
    rw [ih]
    simp only [lw_bodyF]
    rw [lw_ite_f (by omega), lw_ite_f (by omega)]
    congr 1
    omega

theorem lw_bodyF_sh {b : Bool} {c : Nat} {tail : Nat → CollShape} {n m s : Nat}
    (hs : s < 32) :
    lw_bodyF p L b c tail (n + (m + 1)) 0 (32 * n + lw_Eb p L b c n + s) =
      .shfl .idx (s / 2 % 8) 6175 := by
  rw [lw_bodyF_skip]
  simp only [lw_bodyF, hs, ↓reduceIte]

theorem lw_bodyF_el {b : Bool} {c : Nat} {tail : Nat → CollShape} {n m u : Nat}
    (hu : u < lw_G p L b c n) :
    lw_bodyF p L b c tail (n + (m + 1)) 0 (32 * n + lw_Eb p L b c n + (32 + u)) =
      .elect 4294967295 := by
  rw [lw_bodyF_skip]
  simp only [lw_bodyF, show ¬ (32 + u < 32) by omega, show 32 + u - 32 = u by omega, hu,
    ↓reduceIte]

theorem lw_bodyF_tail {b : Bool} {c : Nat} {tail : Nat → CollShape} {n o : Nat} :
    lw_bodyF p L b c tail n 0 (32 * n + lw_Eb p L b c n + o) = tail o := by
  have := lw_bodyF_skip (p := p) (L := L) (b := b) (c := c) (tail := tail) n 0 o
  rw [Nat.add_zero] at this
  rw [this]; rfl

end LwShape

/-! ## Positions of the collectives -/

section LwPos
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **A scan collective's position** in its pass. -/
theorem lw_scan_pos (hp : Pre p L m) {d : Epilogue.D} {ns nv : Nat} {e : Event}
    (hF : Fits p L g d ns nv) (hev : Epilogue.Ev p L g d e) (hc : isWarpColl e = true) :
    ∃ o n0 v0, PassStart p (g / L.block) (Corr.eLate d.site) n0 v0 ∧
      o < passLen p (g / L.block) (Corr.eLate d.site) ∧ ns + nv = n0 + v0 + o := by
  obtain ⟨pc, kd⟩ := e
  cases hs : d.site <;> simp only [Epilogue.Ev, hs] at hev <;>
    simp only [Fits, hs] at hF <;> simp only [Corr.eLate]
  case down k' =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    have := NextLag.pl_reached hp hR.1
    exact ⟨7 * r, n0, v0, hP, by omega, by omega⟩
  case up k' j =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    have := NextLag.pl_reached hp hR.1
    have := j.isLt
    exact ⟨7 * r + 1 + j.val, n0, v0, hP, by omega, by omega⟩
  case total k' =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    have := NextLag.pl_reached hp hR.1
    exact ⟨7 * r + 6, n0, v0, hP, by omega, by omega⟩
  case vote late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -⟩ := hF
    have := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    exact ⟨7 * (R + 1), n0, v0, hP, by omega, by omega⟩
  case pre late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -⟩ := hF
    have := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have hs1 := (selN_pos (balv p (g / L.block) late R)).1
    exact ⟨7 * (R + 1) + 1, n0, v0, hP, by omega, by omega⟩
  case tiles late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, -⟩ := hF
    have := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have hbal := hB.unique (balOf_balv _)
    rw [hbal] at h1
    have hs1 := (selN_pos (balv p (g / L.block) late R)).1
    exact ⟨7 * (R + 1) + selN (balv p (g / L.block) late R), n0, v0, hP, by omega, by omega⟩
  all_goals (exfalso; cases kd <;> simp_all [isWarpColl, Epilogue.isStore])

/-- **The drain's position**: after the first pass without a tile, or after the second. -/
theorem lw_exit_pos (hp : Pre p L m) {d : Epilogue.D} {l : Bool} {ns nv : Nat}
    (hF : Fits p L g d ns nv) (hs : d.site = .exit l) :
    ns + nv = 3 + (if l then passLen p (g / L.block) false else 0) +
      passLen p (g / L.block) l := by
  simp only [Fits, hs] at hF
  obtain ⟨n0, v0, hP, R, hE, h⟩ := hF
  obtain ⟨h1, -⟩ := passStart_pos hp hP
  rcases h with ⟨hgx, hns, hnv⟩ | ⟨bal, hB, hgx, hns, hnv, -⟩
  · rw [NextLag.pl_novote hp hE hgx]; omega
  · rw [NextLag.pl_vote hp hE hgx, ← hB.unique (balOf_balv _)]; omega

/-- **A tile load's position**: after the first pass and 32 shuffles per committed packet. -/
theorem lw_blk_pos (hp : Pre p L m) {d : D} {ns nv nc : Nat} (hb : (bc d.site).isSome = true)
    (hF : LFits p L g d ns nv nc) :
    ns + nv = 3 + passLen p (g / L.block) false + 32 * nc + pktSh d.site ∧
      picks p (g / L.block) = true := by
  obtain ⟨f1, f2, -, -, -, -⟩ := (lfits_blk hb).mp hF
  have hF' := f2
  simp only [Fits, toE, siteE_blk _ hb] at hF'
  obtain ⟨R, bal, ⟨⟨hPk, -⟩, hns, hnv⟩, -⟩ := hF'
  obtain ⟨rfl, rfl, hpk⟩ := picked_eq hp hPk
  have hv : votes p (g / L.block) false = true := by simp [votes, hPk.2.2.1]
  have hpl : passLen p (g / L.block) false =
      7 * (endR p (g / L.block) false + 1) + 1 +
        selN (balv p (g / L.block) false (endR p (g / L.block) false)) := by
    simp only [passLen, hv, ↓reduceIte]; omega
  exact ⟨by omega, hpk⟩

theorem lw_ldPk (hb0 : 0 < L.block) : ldPk p L (g / L.block * L.block) = ldPk p L g :=
  ldPk_cta (Nat.mul_div_cancel _ hb0)

theorem lw_ldPk_ge : 2 ≤ ldPk p L g := by unfold ldPk; split_ifs <;> omega

end LwPos

/-! ## The shapes at the loader's states -/

section LwRole
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {p : Params} {L : Launch} {m : Mem0} {g : Nat} {b : Bool}

theorem lw_lateS {d : D}
    (hsc : ScanSite d.site ∨ d.site = .tiles false ∨ d.site = .tiles true) :
    lateS d = Corr.eLate (toE d).site := by
  rcases d with ⟨site, v, kk⟩
  rcases hsc with h | h | h <;> cases site <;>
    simp_all [ScanSite, lateS, Corr.eLate, toE, siteE]

theorem lw_pt_scan {s : Site} (hsc : ScanSite s ∨ s = .tiles false ∨ s = .tiles true) :
    lw_pt s = true ∧ lw_fin s = false := by
  rcases hsc with h | h | h <;> cases s <;> simp_all [ScanSite, lw_pt, lw_fin]

/-- **A scan collective of a loader lane** has the static part `lw_F` of its count. -/
theorem lw_shape_scan (hp : Pre p L m) (hg : g < L.threads) {d : D} {e : Event}
    {ns nv nc x w' : Nat}
    (hsc : ScanSite d.site ∨ d.site = .tiles false ∨ d.site = .tiles true)
    (hF : LFits p L g d ns nv nc) (hO : lw_Ok p L b (g / L.block) d.site x nc)
    (hev : Ev p L g (wOf b) d e) (hc : isWarpColl e = true) :
    kindShape e.kind = some (lw_F p L b (g / L.block, w') (ns + nv + x)) := by
  have hb0 : 0 < L.block := by rw [hp.block]; omega
  have hcta := TraceSoft.cta_eq hp hg false
  obtain ⟨h0, hbs, -⟩ := scan_off hsc
  obtain ⟨hle, hFit, hnc, -, -⟩ := (lfits_off h0 hbs).mp hF
  have hevE := evE_of hcta hev hsc
  have hsh := CollPins.scan_site (x := 0) hp hFit hevE hc
  simp only [Bool.cond_self, Nat.add_zero] at hsh
  obtain ⟨o, n0, v0, hP, ho, hpos⟩ := lw_scan_pos hp hFit hevE hc
  obtain ⟨hpt, hfin⟩ := lw_pt_scan hsc
  have hx := hO.1 hfin
  rw [lw_E_pt hpt] at hx
  rw [lw_lateS hsc] at hnc
  rw [hsh]
  congr 1
  unfold lw_F
  dsimp only
  cases hL : Corr.eLate (toE d).site
  · simp only [hL, Bool.false_eq_true, ↓reduceIte] at hnc ho
    rw [hL] at hP
    obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP
    subst hnc
    rw [hx, lw_ite_t (by simp [lw_Eb]; omega)]
    congr 1
  · simp only [hL, ↓reduceIte] at hnc ho
    rw [hL] at hP
    have hpos2 := NextLag.pl_start2 hp hP
    have hk := (passStart_pos hp hP).2 rfl
    rw [hnc] at hx hle hpos
    rw [hx, lw_ite_f (by omega), lw_ite_t hk, lw_ldPk hb0,
      show ns + nv + lw_Eb p L b (g / L.block) (ldPk p L g) - (3 + passLen p (g / L.block) false)
        = 32 * ldPk p L g + lw_Eb p L b (g / L.block) (ldPk p L g) + o by omega,
      lw_bodyF_tail]
    unfold lw_tail CollPins.passVF
    rw [lw_ite_t ho, lw_ite_f (by omega), lw_ite_f (by omega), lw_ite_f (by omega)]
    congr 1
    omega

/-- **A page-row shuffle of a loader lane** has the static part `lw_F` of its count. -/
theorem lw_shape_xl (hp : Pre p L m) {d : D} {e : Event} {ns nv nc x w' : Nat}
    (hb : (bc d.site).isSome = true) (hF : LFits p L g d ns nv nc)
    (hO : lw_Ok p L b (g / L.block) d.site x nc) (hev : Ev p L g (wOf b) d e)
    {pc : Nat} {md : ShflMode} {a r : Value} {bb cc : Nat} {o : Bool}
    (he : e = ⟨pc, .shfl md a bb cc r o⟩) :
    kindShape e.kind = some (lw_F p L b (g / L.block, w') (ns + nv + x)) := by
  have hb0 : 0 < L.block := by rw [hp.block]; omega
  subst he
  obtain ⟨hpos, hpk⟩ := lw_blk_pos hp hb hF
  obtain ⟨-, -, f3, ⟨-, f4⟩, -, -⟩ := (lfits_blk hb).mp hF
  have hpk' := ldPk_of (p := p) (L := L) f3
  rcases d with ⟨site, v, kk⟩
  replace hpos : ns + nv = 3 + passLen p (g / L.block) false + 32 * nc + pktSh site := hpos
  have hsite : ∃ per hv j, (site = .xl per hv j ∨ site = .xh per hv j) := by
    obtain ⟨c1, -, -⟩ := ev_counts hev
    cases site <;> simp_all [shAt, bc, sh, Execution.isShfl]
  obtain ⟨per, hv', j, hsj⟩ := hsite
  have hlt := nc_lt f4 (by rcases hsj with h | h <;> subst h <;> cases per <;> simp [bc])
    (by rcases hsj with h | h <;> subst h <;> cases hv' <;> simp [inBlk])
  rw [hpk'] at hlt
  have hpt : lw_pt site = true := by rcases hsj with h | h <;> subst h <;> rfl
  have hx := hO.1 (by rcases hsj with h | h <;> subst h <;> rfl)
  rw [lw_E_pt hpt] at hx
  have hj := j.isLt
  have hsh : pktSh site < 32 ∧ pktSh site / 2 % 8 = j.val % 8 := by
    rcases hsj with h | h <;> subst h <;> simp only [pktSh] <;> omega
  have hk : kindShape (Kind.shfl md a bb cc r o) = some (.shfl .idx (j.val % 8) 6175) := by
    rcases hsj with h | h <;> subst h <;> simp only [Ev] at hev <;>
      obtain ⟨_, _, h⟩ := hev <;> simp only [Kind.shfl.injEq] at h <;>
      obtain ⟨rfl, -, rfl, rfl, -⟩ := h <;> rfl
  rw [hk]
  refine congrArg some ?_
  unfold lw_F
  dsimp only
  rw [hx, lw_ite_f (by omega), lw_ite_t hpk, lw_ldPk hb0,
    show ns + nv + lw_Eb p L b (g / L.block) nc - (3 + passLen p (g / L.block) false) =
      32 * nc + lw_Eb p L b (g / L.block) nc + pktSh site by omega,
    show ldPk p L g = nc + (ldPk p L g - nc - 1 + 1) by omega]
  generalize ldPk p L g - nc - 1 = M
  rw [lw_bodyF_sh hsh.1, hsh.2]

/-- **A Bias-group election of a loader lane** has the static part `lw_F` of its count. -/
theorem lw_shape_te (hp : Pre p L m) {d : D} {e : Event} {ns nv nc x w' : Nat}
    {t : Fin 7} {i : Fin 3} (hs : d.site = .te t i) (hF : LFits p L g d ns nv nc)
    (hO : lw_Ok p L b (g / L.block) d.site x nc) (hev : Ev p L g (wOf b) d e)
    (hc : isWarpColl e = true) :
    kindShape e.kind = some (lw_F p L b (g / L.block, w') (ns + nv + x)) := by
  have hb0 : 0 < L.block := by rw [hp.block]; omega
  rcases d with ⟨site, v, kk⟩
  simp only at hs
  subst hs
  have hb : b = false := hO.2.1 rfl
  subst hb
  have hx := hO.1 rfl
  simp only [lw_E] at hx
  obtain ⟨hpos, hpk⟩ := lw_blk_pos hp rfl hF
  simp only [pktSh, Nat.add_zero] at hpos
  obtain ⟨h28, -, -, -⟩ := lw_blk hb0 rfl hF
  obtain ⟨-, -, f3, -, -, -⟩ :=
    (lfits_blk (show (bc (Site.te t i)).isSome = true from rfl)).mp hF
  have hpk' := ldPk_of (p := p) (L := L) f3
  rw [h28] at hpk'
  have hN := lw_grp_nc (t := t) hb0 (.inr (.inl ⟨i, rfl⟩)) hF
  have hi := i.isLt
  -- the group's elections are within the packet's
  have key : 1 ≤ nc ∧ nc - 1 < ldPk p L g ∧
      3 * lw_gOff t + i.val < lw_G p L false (g / L.block) (nc - 1) := by
    have h2 := lw_ldPk_ge (p := p) (L := L) (g := g)
    unfold lw_GN at hN
    by_cases h4 : t.val < 4
    · simp only [h4, ↓reduceIte] at hN
      rw [hN]
      simp only [lw_gOff, h4, ↓reduceIte, Nat.sub_self, lw_G_zero]
      have := t.isLt
      omega
    · by_cases h6 : t.val < 6
      · simp only [h4, h6, ↓reduceIte] at hN
        obtain ⟨r, h2', hlt, hnc⟩ := hN
        have hw := w0_of h2'
        have hp2 : pkts (lw_su p L (g / L.block)).r28 = ldPk p L g := hpk'
        unfold pkts at hp2
        rw [show nc - 1 = 2 + 2 * r by omega, lw_G_warm h2' hlt]
        simp only [lw_gOff, h4, h6, ↓reduceIte]
        have ht7 := t.isLt
        clear * - hnc hlt hp2 hw hi h4 h6 h2 ht7 h2'
        omega
      · simp only [h4, h6, ↓reduceIte] at hN
        obtain ⟨h2', hnc⟩ := hN
        have hw := w0_of h2'
        have hc6 : lw_cond p L false (g / L.block) = true :=
          hO.2.2 (by simp [lw_g6]; have := t.isLt; omega)
        have := lw_G_last (p := p) (L := L) hc6
        rw [hw] at this
        have hp2 : pkts (lw_su p L (g / L.block)).r28 = ldPk p L g := hpk'
        unfold pkts at hp2
        rw [show nc - 1 = 1 + 2 * wRn (lw_su p L (g / L.block)).r28 by omega, this]
        simp only [lw_gOff, h4, h6, ↓reduceIte]
        clear * - hnc hp2 hw hi h2 h2'
        omega
  obtain ⟨k1, k2, k3⟩ := key
  have hk : kindShape e.kind = some (.elect 4294967295) := by
    simp only [Ev] at hev
    rcases hev with ⟨_, _, -, h⟩ | ⟨f, h⟩
    · rw [h]; rfl
    · obtain ⟨pc, kd⟩ := e; simp only at h; subst h; simp [isWarpColl] at hc
  rw [hk]
  refine congrArg some ?_
  unfold lw_F
  dsimp only
  rw [hx, lw_ite_f (by omega), lw_ite_t hpk, lw_ldPk hb0,
    show ns + nv + (lw_Eb p L false (g / L.block) (nc - 1) + 3 * lw_gOff t + i.val) -
      (3 + passLen p (g / L.block) false) = 32 * (nc - 1) +
        lw_Eb p L false (g / L.block) (nc - 1) + (32 + (3 * lw_gOff t + i.val)) by omega,
    show ldPk p L g = nc - 1 + (ldPk p L g - nc + 1) by omega]
  generalize ldPk p L g - nc = M
  rw [lw_bodyF_el k3]

/-- **The drain's election of a loader lane** has the static part `lw_F` of its count. -/
theorem lw_shape_de (hp : Pre p L m) {d : D} {e : Event} {ns nv nc x w' : Nat}
    (hs : d.site = .de) (hF : LFits p L g d ns nv nc)
    (hO : lw_Ok p L b (g / L.block) d.site x nc) (hev : Ev p L g (wOf b) d e)
    (hc : isWarpColl e = true) :
    kindShape e.kind = some (lw_F p L b (g / L.block, w') (ns + nv + x)) := by
  have hb0 : 0 < L.block := by rw [hp.block]; omega
  rcases d with ⟨site, v, kk⟩
  simp only at hs
  subst hs
  have hx := hO.1 rfl
  simp only [lw_E] at hx
  obtain ⟨hle, hFit, hnc, -, -⟩ := (lfits_off (by simp) (by simp [bc])).mp hF
  have hes : (toE ⟨.de, v, kk⟩).site = .exit (decide (v.qp = i32 0)) := rfl
  have hpk := exit_picks hp hFit hes
  have hpos := lw_exit_pos hp hFit hes
  have hl : lateS ⟨.de, v, kk⟩ = decide (v.qp = i32 0) := rfl
  rw [hl] at hnc
  have hk : kindShape e.kind = some (.elect 4294967295) := by
    simp only [Ev] at hev
    rcases hev with ⟨_, _, -, h⟩ | ⟨f, h⟩
    · rw [h]; rfl
    · obtain ⟨pc, kd⟩ := e; simp only at h; subst h; simp [isWarpColl] at hc
  rw [hk]
  refine congrArg some ?_
  unfold lw_F
  dsimp only
  cases hq : decide (v.qp = i32 0)
  · rw [hq] at hpk hpos hnc
    simp only [Bool.false_eq_true, ↓reduceIte] at hnc hpos
    subst hnc
    rw [hx, lw_ite_f (by simp [lw_Eb]; omega), hpk]
    rfl
  · rw [hq] at hpk hpos hnc
    simp only [↓reduceIte] at hnc hpos
    rw [hnc] at hx hle
    rw [hx, lw_ite_f (by omega), lw_ite_t hpk, lw_ldPk hb0,
      show ns + nv + lw_Eb p L b (g / L.block) (ldPk p L g) - (3 + passLen p (g / L.block) false)
        = 32 * ldPk p L g + lw_Eb p L b (g / L.block) (ldPk p L g) + passLen p (g / L.block) true
        by omega, lw_bodyF_tail]
    unfold lw_tail
    simp

end LwRole

/-! ## The loader warps' share of `WarpRec` -/

section LwWarp
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat} {b : Bool}

/-- An event that is no warp barrier. -/
@[expose] def lw_okW (e : Event) : Bool :=
  match e.kind with
  | .warpBar .. => false
  | _ => true

/-- Over events without warp barriers, the warp collectives are the shuffles, the ballots and
the elections. -/
theorem lw_counts {l : List Event} (h : ∀ e ∈ l, lw_okW e = true) :
    l.countP isWarpColl =
      l.countP Execution.isShfl + l.countP isVoteE + l.countP lw_isEl := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have h1 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have he := h e (List.mem_cons_self ..)
    simp only [List.countP_cons, h1]
    obtain ⟨pc, k⟩ := e
    cases k <;> simp_all [lw_okW, isWarpColl, Execution.isShfl, isVoteE, lw_isEl] <;> omega

/-- **A loader lane makes no warp barrier.** -/
theorem lw_okW_ld (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) (hg : g < L.threads)
    (hw : Role.ofWarp (Thread.warp L g) = .loader b) {j : Nat} {e : Event}
    (he : X.get (g, j) = some e) : lw_okW e = true := by
  by_cases hu : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hu
    obtain ⟨pc, kd⟩ := e
    simp only at hf; subst hf; rfl
  have hue : ∀ f, e.kind ≠ .ub f := fun f h => hu ⟨f, h⟩
  rcases Thread.role_at hp hX htr he hue hw with ⟨s, hσ⟩ | ⟨d, hσ⟩
  · obtain ⟨pc, kd⟩ := e
    rcases TraceStart.start_kind hp hX hg he hue ⟨s, hσ⟩ with ⟨_, _, _, _, _, _, h⟩ |
      ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> simp only at h <;> subst h <;> rfl
  · cases hk : lw_okW e
    · exfalso
      obtain ⟨pc, kd⟩ := e
      cases kd <;> simp only [lw_okW, reduceCtorEq] at hk
      exact TraceLoader.not_kind hp hX ⟨hw, d, hσ⟩ he rfl (by simp [TraceLoader.QuietK])
        (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
        (by intros; simp) (by intros; simp)
    · rfl

/-- **A loader lane's warp collectives** are its shuffles, ballots and elections. -/
theorem lw_ncoll (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) (hg : g < L.threads)
    (hw : Role.ofWarp (Thread.warp L g) = .loader b) (k : Nat) :
    ((X.tr g).take k).countP isWarpColl = shc X g k + vtc X g k + lw_elc X g k := by
  refine lw_counts fun e he => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hjl : j < (X.tr g).length := by
    have := List.length_take_le k (X.tr g); rw [List.length_take] at hj; omega
  refine lw_okW_ld hp hX htr hg hw (j := j) ?_
  rw [List.getElem_take]; exact List.getElem?_eq_getElem hjl

/-- A warp collective at a startup state of a loader lane: one of the startup's three
shuffles. -/
theorem lw_start_site (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) (hg : g < L.threads) (hw0 : Thread.warp L g ≠ 0) {k : Nat}
    {s : Startup.D} {e : Event}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inl s)))
    (he : X.get (g, k) = some e) (hc : isWarpColl e = true) :
    kindShape e.kind = some (.shfl .idx 0 31) ∧ shc X g k + vtc X g k < 3 := by
  have hnu := Time.noUb_get hub he
  have hE := Thread.start_ev hp hX he hnu hσ
  have hx := Thread.inl_exit (R := Thread.roleCtl p L) hσ
  have hei := NextLag.no_ei hp hX hg hw0 hσ
  have hv0 : vtc X g k = 0 := by
    have h1 := TraceStart.start_countP hp hX hg hσ isVoteE
      (fun j e _ hk => by
        rcases hk with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
          obtain ⟨pc, kd⟩ := e <;> simp only at h <;> subst h <;> rfl)
      (fun e x h => by obtain ⟨pc, kd⟩ := e; simp only at h; subst h; rfl)
    have h2 := Thread.countP_mono (X := X) (g := g) isVoteE (show k ≤ k + 1 by omega)
    simp only [vtc]
    omega
  obtain ⟨pc, kd⟩ := e
  obtain ⟨site, x1, x2, x3⟩ := s
  cases site with
  | sh j =>
    have hj := (Thread.words hp hX hg hσ).2.2.2 j rfl
    have hsh : shc X g k = j.val := hj
    rw [hsh, hv0]
    refine ⟨?_, by have := j.isLt; omega⟩
    rcases j with ⟨_ | _ | _ | j, hj'⟩
    · obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl
    · obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl
    · obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl
    · omega
  | elect j => cases hei
  | init n => cases hei
  | fence => have h : kd = .fenceMbarInit := hE; subst h; cases hc
  | bar => have h : kd = .bar 0 none .sync := hE; subst h; cases hc
  | enter r => simp [Thread.exit] at hx

/-- **The loader warps' share of `WarpRec`** (`CollPins.WarpRole`): a loader lane's `n`-th warp
collective has the static part `lw_F p L b (cta, warp) n`, for a schedule that schedules the
loader warps as `ldColl` and whose values every lane received. -/
theorem ld_warpRole (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hS : Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    CollPins.WarpRole p L X (.loader b) (lw_F p L b) := by
  intro g k e d hg hw hd he hc
  rw [lw_ncoll hp hX htr hg hw k]
  have hw0 := lw_warp_ne0 hw
  rcases d with s | ⟨i, d⟩
  · obtain ⟨h1, h2⟩ := lw_start_site hp hX hub hg hw0 hd he hc
    have he0 : lw_elc X g k = 0 := by
      have := lw_start_elc hp hX hg hw0 hd
      have := Thread.countP_mono (X := X) (g := g) lw_isEl (show k ≤ k + 1 by omega)
      simp only [lw_elc] at *; omega
    rw [h1, he0, Nat.add_zero]
    congr 1
    unfold lw_F CollPins.passVF
    simp only [show shc X g k + vtc X g k < 3 + passLen p (NextLag.wkey L g).1 false by omega,
      h2, ↓reduceIte]
  · have hi := Thread.no_stub hp hX hg hd
    rw [hw] at hi
    subst hi
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hU : UsedK p X := fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he
    have hI := Local.inputWords hp hX
    have hnu := Time.noUb_get hub he
    obtain ⟨hF, hev⟩ := fits_at hp hX hI hU hS hg hw hd (hrb g hg k) he hnu
    have hO := lw_inv hp hX hS hg hw k d hk.le hd hk (hrb g hg k)
    obtain ⟨pc, kd⟩ := e
    cases kd
    case shfl =>
      rcases ev_shfl_site hev with hsc | hb
      · exact lw_shape_scan hp hg hsc hF hO hev hc
      · exact lw_shape_xl hp hb hF hO hev rfl
    case elect =>
      rcases lw_ev_el hev rfl with ⟨t, i, hs⟩ | hs
      · exact lw_shape_te hp hs hF hO hev hc
      · exact lw_shape_de hp hs hF hO hev hc
    case warpBar =>
      have := lw_okW_ld hp hX htr hg hw he
      simp [lw_okW] at this
    case vote => exact lw_shape_scan hp hg (.inl (ev_vote_site hev)) hF hO hev hc
    all_goals simp [isWarpColl] at hc

/-- **The loader warps' share of `WarpRec`**, in the form `CollPins.warpRec_of` takes. -/
theorem ld_warpRole_ex (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    ∀ b, ∃ F, CollPins.FullF F ∧ CollPins.WarpRole p L X (.loader b) F :=
  fun b => ⟨_, lw_F_full b, ld_warpRole hp hX htr hub (hS b) hrb⟩

end LwWarp

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

/-! # The loader-scan premises (`LdScanPrem`, `LdScanPrem2.slot`) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section

section Inv
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L} {b0 : Bool}
  {g : Nat}

/-- No undefined behaviour among a thread's events before `k`. -/
abbrev ls_NoUb (X : Execution) (g k : Nat) : Prop :=
  ∀ j < k, ∀ e, X.get (g, j) = some e → ∀ f, e.kind ≠ .ub f

theorem ls_noUb (hub : ¬ HasUb X) (g k : Nat) : ls_NoUb X g k := by
  intro j _ e he f hf
  obtain ⟨pc, kd⟩ := e
  simp only at hf
  subst hf
  exact hub ⟨_, pc, f, he⟩

/-- **The loader lane's reference values** at every followed state (the end of the trace
included) whose earlier events are not undefined behaviour. -/
theorem ls_linv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0) :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b0, d⟩)) →
      ls_NoUb X g k → RecvBefore L X S g k →
      LFits p L g d (shc X g k) (vtc X g k) (cmc X g k) := by
  have hcta : ctaW L g = Epilogue.ctaW L g := TraceSoft.cta_eq hp hg false
  have hU : UsedK p X := fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he
  have hI := Local.inputWords hp hX
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b0)
    (fun d k => ls_NoUb X g k → RecvBefore L X S g k →
      LFits p L g d (shc X g k) (vtc X g k) (cmc X g k)) ?_ ?_
  · intro k s e hσ he h1 _ _
    obtain ⟨h3, h0⟩ := entry_counts hp hX hg hσ he h1
    obtain ⟨j, A, R, t6, -, hC, -, -⟩ :=
      TraceLoader.led_entry (b := b0) (W := false) hp hX hg hσ
    have hco := hC.2.2.1
    show LFits p L g (D.mk' .setmax {}) _ _ _
    simp only [LFits, ↓reduceIte]
    refine ⟨h3, h0, ?_⟩
    have : cmc X g (k + 1) = TraceLoader.acoms X g (k + 1) := rfl
    rw [this, hco]
    simp [TraceLoader.snap, TraceLoader.kvPos, TraceLoader.isArr]
  · intro k d e d' hσ hP he hn hnub hrb
    have hF := hP (fun j hj => hnub j (by omega)) fun i hi => hrb i (by omega)
    have hub := hnub k (by omega) e he
    obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hev : Ev p L g (wOf b0) d e := Loader.shape hp hi hat hc hf
    have hE := lexpect hp hI hU hS hg hr hcta he hF (colls_eq X g k) hev (fun _ => hrb)
    have h2 := lfits_next hp hcta hF hE hev hn
    have hs := Thread.countP_succ (X := X) he Execution.isShfl
    have hv := Thread.countP_succ (X := X) he isVoteE
    have hc := Thread.countP_succ (X := X) he TraceLoader.isACom
    simp only [shc, vtc, cmc] at h2 ⊢
    rw [hs, hv, hc]
    exact h2

end Inv

/-! ## Per-site facts of the reference values -/

section Sites
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {p : Params} {L : Launch} {m : Mem0} {g : Nat} {ns nv nc : Nat}

theorem ls_cv (hp : Pre p L m) {c R : Nat} {bal : BitVec 64} {d : Epilogue.D}
    (h : ChosenVals p c R bal d ns nv) : ns ≤ 7 * p.batch + 13 := by
  obtain ⟨hC, hns, -⟩ := h
  have := reached_le hp hC.1.1.1
  have := selN_pos bal
  omega

/-- **A scheduler-phase state has made at most `7 * p.batch + 13` shuffles.** -/
theorem ls_sched_bound (hp : Pre p L m) {d : D} (hph : TraceLoader.ph d.site = .sched)
    (hF : LFits p L g d ns nv nc) : ns ≤ 7 * p.batch + 13 := by
  rcases d with ⟨s, v, kk⟩
  cases s <;> simp only [TraceLoader.ph, reduceCtorEq] at hph
  case setmax => simp only [LFits, ↓reduceIte] at hF; omega
  case word k | down k | total k =>
    cases k <;> simp only [scanLate, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hph <;>
      simp only [LFits, bc, lateS, reduceCtorEq, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true, Epilogue.Scan.late] at hF <;>
      obtain ⟨-, hFit, rfl, -⟩ := hF <;>
      simp only [Fits, toE, siteE] at hFit <;>
      obtain ⟨r, n0, v0, hP, hR, hns, -⟩ := hFit <;>
      simp only [PassStart, Epilogue.Scan.late, Bool.false_eq_true, ↓reduceIte] at hP <;>
      have := reached_le hp hR.1 <;> omega
  case up k j =>
    cases k <;> simp only [scanLate, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hph <;>
      simp only [LFits, bc, lateS, reduceCtorEq, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true, Epilogue.Scan.late] at hF <;>
      obtain ⟨-, hFit, rfl, -⟩ := hF <;>
      simp only [Fits, toE, siteE] at hFit <;>
      obtain ⟨r, n0, v0, hP, hR, hns, -⟩ := hFit <;>
      simp only [PassStart, Epilogue.Scan.late, Bool.false_eq_true, ↓reduceIte] at hP <;>
      have := reached_le hp hR.1 <;> have := j.isLt <;> omega
  case vote l | pre l | tiles l =>
    obtain rfl : l = false := by cases l <;> simp_all
    simp only [LFits, bc, lateS, reduceCtorEq, ↓reduceIte, Option.isSome_none,
      Bool.false_eq_true] at hF
    obtain ⟨-, hFit, rfl, -⟩ := hF
    simp only [Fits, toE, siteE] at hFit
    obtain ⟨R, n0, v0, hP, hE, hns, -⟩ := hFit
    simp only [PassStart, Bool.false_eq_true, ↓reduceIte] at hP
    have := reached_le hp hE.1.1
    have := selN_pos v.sc.bal
    omega
  case q0 | q1 | uk =>
    simp only [LFits, bc, lateS, reduceCtorEq, ↓reduceIte, Option.isSome_none,
      Bool.false_eq_true] at hF
    obtain ⟨-, hFit, rfl, -⟩ := hF
    simp only [Fits, toE, siteE] at hFit
    obtain ⟨R, bal, hC⟩ := hFit
    first | exact ls_cv hp hC | exact ls_cv hp hC.1
  all_goals (exfalso; revert hph; unfold TraceLoader.blkPh; split <;> simp)

end Sites

/-! ## Undefined behaviour does not enter the scheduler phase -/

section Ub
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {p : Params} {L : Launch} {g w : Nat}

/-- A state off the scheduler phase. -/
abbrev ls_NS (d : D) : Prop := TraceLoader.ph d.site ≠ .sched

theorem ls_blk (per : Per) (v : Bool) : TraceLoader.blkPh per v ≠ .sched := by
  cases per <;> cases v <;> simp [TraceLoader.blkPh]

theorem ls_ns_iteS {c : Bool} {a b : D} (ha : ls_NS a) (hb : ls_NS b) : ls_NS (D.iteS c a b) := by
  unfold D.iteS ls_NS; split <;> assumption

theorem ls_ns_ite {c : Bool} {a b : D} (ha : ls_NS a) (hb : ls_NS b) : ls_NS (D.ite c a b) := by
  unfold D.ite; split <;> assumption

theorem ls_ns_pgEnter (d : D) (per : Per) (it : Fin 2) : ls_NS (pgEnter p L g d per it) :=
  ls_ns_iteS (ls_blk per false) (ls_blk per false)

theorem ls_ns_passStart (d : D) : ls_NS (passStart p L g true d) := by
  unfold passStart
  exact ls_ns_ite (by simp [TraceLoader.ph, scanLate]) (by simp [TraceLoader.ph, scanLate])

theorem ls_ns_afterTail (d : D) : ls_NS (afterTail p L g d) :=
  ls_ns_iteS (ls_ns_passStart _) (ls_ns_pgEnter _ _ _)

theorem ls_ns_afterWarm (d : D) : ls_NS (afterWarm p L g w d) :=
  ls_ns_iteS (ls_ns_afterTail _) (by simp [TraceLoader.ph])

theorem ls_ns_afterArrive (d : D) (per : Per) (v : Bool) : ls_NS (afterArrive p L g w d per v) := by
  cases per <;> cases v <;> simp only [afterArrive]
  · exact ls_ns_ite (by simp [TraceLoader.ph, TraceLoader.blkPh]) (by simp [TraceLoader.ph])
  · exact ls_ns_iteS (ls_ns_afterWarm _) (ls_ns_pgEnter _ _ _)
  · exact ls_ns_ite (by simp [TraceLoader.ph, TraceLoader.blkPh]) (by simp [TraceLoader.ph])
  · exact ls_ns_iteS (ls_ns_pgEnter _ _ _) (ls_ns_afterWarm _)
  · simp [TraceLoader.ph, TraceLoader.blkPh]
  · exact ls_ns_iteS (ls_ns_pgEnter _ _ _) (ls_ns_passStart _)

theorem ls_ns_groupEnd (d : D) (t : Fin 7) : ls_NS (groupEnd p L g d t) := by
  fin_cases t <;> simp only [groupEnd]
  all_goals first | exact ls_ns_afterTail _ | simp [TraceLoader.ph, TraceLoader.blkPh]

/-- **An undefined-behaviour event moves a loader state into the scheduler phase only from its
first state.** -/
theorem ls_ub_step {d d' : D} {e : Event} {f : Fault} (hk : e.kind = .ub f)
    (hn : succ p L g w d e = some (some d')) (hs : TraceLoader.ph d'.site = .sched) :
    d.site = .setmax := by
  rcases d with ⟨s, v, kk⟩
  cases s <;> simp only [succ, hk, reduceCtorEq] at hn
  case setmax => rfl
  all_goals exfalso
  all_goals (try unfold toExit at hn)
  all_goals
    (try split_ifs at hn) <;> simp only [Option.some.injEq, reduceCtorEq] at hn <;> subst hn
  all_goals first
    | exact ls_ns_pgEnter _ _ _ hs
    | exact ls_ns_afterArrive _ _ _ hs
    | exact ls_ns_groupEnd _ _ hs
    | exact ls_blk _ _ (by simpa only [TraceLoader.ph] using hs)
    | (unfold pkStart at hs
       split_ifs at hs <;> exact ls_blk _ _ (by simpa only [TraceLoader.ph] using hs))
    | simp [TraceLoader.ph] at hs

end Ub

/-! ## `LdScanPrem.first` -/

section First
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L}

/-- **`LdScanPrem.first`**: a first-pass loader state has made at most `7 * p.batch + 13`
shuffles. -/
theorem ls_first (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g k, RecvBefore L X S g k) :
    ∀ {y k : Nat} {b : Bool} {d : Loader.D}, y < L.threads → k ≤ (X.tr y).length →
      Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.loader b, d⟩)) →
      TraceLoader.ph d.site = .sched → Time.cnt X y k Execution.isShfl ≤ 7 * p.batch + 13 := by
  intro y k b d hy hk hσ hph
  have hr : Role.ofWarp (Thread.warp L y) = .loader b := (Thread.no_stub hp hX hy hσ).symm
  show shc X y k ≤ _
  by_cases hn : ls_NoUb X y k
  · exact ls_sched_bound hp hph (ls_linv hp hX (hS b) hy hr k d hk hσ hn (hrb y k))
  simp only [ls_NoUb, not_forall, Classical.not_not] at hn
  obtain ⟨j, hj, e, he, f, hf⟩ := hn
  have hjl : j < (X.tr y).length := (List.getElem?_eq_some_iff.mp he).1
  have hj1 : k = j + 1 := by
    by_contra hne
    exact Thread.not_last hX he (by omega) f hf
  subst hj1
  rcases Thread.step_of (C := Thread.ctl p L) hσ with ⟨hl, -⟩ | ⟨σ0, e', hσ0, he', hn'⟩
  · omega
  rw [he] at he'
  obtain rfl := Option.some.inj he'
  have hc := Thread.countP_succ (X := X) he Execution.isShfl
  have hsh : Execution.isShfl e = false := by
    obtain ⟨pc, kd⟩ := e
    simp only at hf
    subst hf
    rfl
  simp only [hsh, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
  simp only [shc]
  rw [hc]
  rcases σ0 with s | ⟨i, d0⟩
  · have := (entry_counts hp hX hy hσ0 he hσ).1
    simp only [shc, hc] at this
    omega
  obtain ⟨rfl, hn''⟩ := Thread.br_next_inr_some (R := Thread.roleCtl p L) hn'
  have h0 := ls_ub_step hf hn'' hph
  have hnub : ls_NoUb X y j := fun i hi e he f =>
    Thread.not_last hX he (by omega) f
  have hF := ls_linv hp hX (hS b) hy hr j d0 hjl.le hσ0 hnub (hrb y j)
  simp only [LFits, h0, ↓reduceIte] at hF
  simp only [shc] at hF
  omega

end First

/-! ## Published packets -/

section Kv
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Off an arrive-on site a loader lane's published packets are its commits.** -/
theorem ls_kv_cmc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {y k : Nat}
    {b : Bool} {d : D} (hy : y < L.threads) (hk : k ≤ (X.tr y).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.loader b, d⟩)))
    (hnub : ls_NoUb X y k) (ha : TraceLoader.isArr d.site = false) :
    Iface.kvPackets L X y k = cmc X y k := by
  obtain ⟨j, A, R, t6, -, hC, -, -⟩ := TraceLoader.led_le hp hX hy hσ hk hnub
  have h1 : Iface.kvPackets L X y k =
      (TraceLoader.snap b (TraceLoader.Won L X y) d.site j A R t6).np := by
    unfold Iface.kvPackets
    rw [(hC.1 (.kvFull 0)).2.2.2, (hC.1 (.kvFull 1)).2.2.2, (hC.1 (.kvFull 2)).2.2.2]
    simp only [TraceLoader.FO, TraceLoader.cnt, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  have h2 : cmc X y k = TraceLoader.acoms X y k := rfl
  rw [h1, h2, hC.2.2.1]
  simp [TraceLoader.snap, ha]

end Kv

/-! ## `LdScanPrem.past` and `LdScanPrem2.slot` -/

section Past
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {p : Params} {L : Launch} {m : Mem0} {g : Nat} {ns nv nc : Nat}

/-- A second-pass state picked a tile and has committed all its packets. -/
theorem ls_late (hp : Pre p L m) {d : D} (hph : TraceLoader.ph d.site = .late)
    (hF : LFits p L g d ns nv nc) : picks p (g / L.block) = true ∧ nc = ldPk p L g := by
  rcases d with ⟨s, v, kk⟩
  cases s <;> simp only [TraceLoader.ph, reduceCtorEq] at hph
  case word k | down k | total k | up k _ =>
    cases k <;> simp only [scanLate, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hph <;>
      simp only [LFits, bc, lateS, reduceCtorEq, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true, Epilogue.Scan.late] at hF <;>
      obtain ⟨-, hFit, hnc, -⟩ := hF <;>
      simp only [Fits, toE, siteE] at hFit <;>
      obtain ⟨r, n0, v0, hP, -⟩ := hFit <;>
      exact ⟨(passStart_pos hp hP).2 rfl, hnc⟩
  case vote l | pre l | tiles l =>
    obtain rfl : l = true := by cases l <;> simp_all
    simp only [LFits, bc, lateS, reduceCtorEq, ↓reduceIte, Option.isSome_none] at hF
    obtain ⟨-, hFit, hnc, -⟩ := hF
    simp only [Fits, toE, siteE] at hFit
    obtain ⟨R, n0, v0, hP, -⟩ := hFit
    exact ⟨(passStart_pos hp hP).2 rfl, hnc⟩
  all_goals (exfalso; revert hph; unfold TraceLoader.blkPh; split <;> simp)

/-- A drain state: the first pass picked a tile and all its packets are committed, or it picked
none and none are. -/
theorem ls_drain (hp : Pre p L m) {d : D} {i : Nat} (hph : TraceLoader.ph d.site = .drain i)
    (hF : LFits p L g d ns nv nc) :
    (picks p (g / L.block) = true ∧ nc = ldPk p L g) ∨
      (picks p (g / L.block) = false ∧ nc = 0) := by
  have h0 : d.site ≠ .setmax ∧ (bc d.site).isSome = false ∧
      (toE d).site = .exit (decide (d.v.qp = i32 0)) ∧ lateS d = decide (d.v.qp = i32 0) := by
    rcases d with ⟨s, v, kk⟩
    cases s <;> simp only [TraceLoader.ph, reduceCtorEq] at hph <;>
      first
        | (exfalso; revert hph; unfold TraceLoader.blkPh; split <;> simp)
        | (exfalso; revert hph; split <;> simp)
        | simp [bc, toE, siteE, lateS]
  obtain ⟨-, hFit, hnc, -⟩ := (lfits_off h0.1 h0.2.1).mp hF
  have hpk := exit_picks hp hFit h0.2.2.1
  rw [h0.2.2.2] at hnc
  rw [hpk]
  by_cases hq : d.v.qp = i32 0
  · left; rw [hnc]; simp [hq]
  · right; rw [hnc]; simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte, and_self]

/-- A slot wait of a warm or steady block picked a tile and has committed fewer than its
packets. -/
theorem ls_slot (hp : Pre p L m) {d : D} {per : Per} {v : Bool} (hs : d.site = .slot per v)
    (hper : per ≠ .prime) (hF : LFits p L g d ns nv nc) :
    picks p (g / L.block) = true ∧ nc < ldPk p L g := by
  have hb : (bc d.site).isSome = true := by rw [hs]; rfl
  obtain ⟨-, hFit, hsu, ⟨-, hR⟩, -, -⟩ := (lfits_blk hb).mp hF
  refine ⟨?_, ?_⟩
  · simp only [Fits, toE, siteE_blk _ hb] at hFit
    obtain ⟨R, bal, ⟨⟨hPk, -⟩, -⟩, -⟩ := hFit
    exact (picked_eq hp hPk).2.2
  · rw [← ldPk_of hsu]
    have hib : inBlk d.site ≤ 1 := by rw [hs]; simp only [inBlk]; split <;> omega
    rw [hs] at hR hib
    cases per
    · exact absurd rfl hper
    · simp only [bc, RoundsB] at hR
      obtain ⟨r, -, h2, h3, h4⟩ := hR
      rw [pkts, w0_of h2]
      omega
    · simp only [bc, RoundsB] at hR
      obtain ⟨r, -, h2, h3, h4⟩ := hR
      rw [pkts]
      omega

end Past

/-! ## The premises -/

section Prem
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L}

theorem ls_isArr {s : Site} (h : ∀ per v, s ≠ .arrive per v) : TraceLoader.isArr s = false := by
  cases s <;> simp_all [TraceLoader.isArr]

/-- **`LdScanPrem.past`, restated**: a loader state of the second pass or the drain is of a CTA
whose first pass picked a tile and has published the tile's packets, or (only in the drain) of a
CTA whose first pass picked none and has published none. -/
theorem ls_past (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g k, RecvBefore L X S g k) :
    ∀ {y k : Nat} {b : Bool} {d : Loader.D}, ¬ HasUb X → y < L.threads →
      k ≤ (X.tr y).length →
      Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.loader b, d⟩)) →
      (TraceLoader.ph d.site = .late ∨ ∃ i, TraceLoader.ph d.site = .drain i) →
      (picks p (y / L.block) = true ∧ Iface.kvPackets L X y k = TraceScanLd.ldPk p L y) ∨
        (picks p (y / L.block) = false ∧ Iface.kvPackets L X y k = 0 ∧
          ∃ i, TraceLoader.ph d.site = .drain i) := by
  intro y k b d hub hy hk hσ hph
  have hr : Role.ofWarp (Thread.warp L y) = .loader b := (Thread.no_stub hp hX hy hσ).symm
  have hn := ls_noUb hub y k
  have hF := ls_linv hp hX (hS b) hy hr k d hk hσ hn (hrb y k)
  have ha : TraceLoader.isArr d.site = false := ls_isArr fun per v h => by
    rw [h] at hph
    simp only [TraceLoader.ph] at hph
    rcases hph with h | ⟨i, h⟩ <;> revert h <;> cases per <;> cases v <;>
      simp [TraceLoader.blkPh]
  rw [ls_kv_cmc hp hX hy hk hσ hn ha]
  rcases hph with hl | ⟨i, hd⟩
  · exact .inl (ls_late hp hl hF)
  · rcases ls_drain hp hd hF with h | h
    · exact .inl h
    · exact .inr ⟨h.1, h.2, i, hd⟩

/-- **`LdScanPrem.past` as stated**, for a CTA whose first pass picks a tile. -/
theorem ls_past_picks (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g k, RecvBefore L X S g k) :
    ∀ {y k : Nat} {b : Bool} {d : Loader.D}, ¬ HasUb X → y < L.threads →
      k ≤ (X.tr y).length →
      Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.loader b, d⟩)) →
      (TraceLoader.ph d.site = .late ∨ ∃ i, TraceLoader.ph d.site = .drain i) →
      picks p (y / L.block) = true →
      picks p (y / L.block) = true ∧ Iface.kvPackets L X y k = TraceScanLd.ldPk p L y := by
  intro y k b d hub hy hk hσ hph hpk
  rcases ls_past hp hX hS hrb hub hy hk hσ hph with h | h
  · exact h
  · rw [hpk] at h; cases h.1

/-- **`LdScanPrem2.slot`.** -/
theorem ls_slot2 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g k, RecvBefore L X S g k) :
    ∀ {y k : Nat} {b : Bool} {d : Loader.D} {per : Loader.Per} {v : Bool}, ¬ HasUb X →
      y < L.threads → k ≤ (X.tr y).length →
      Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.loader b, d⟩)) →
      d.site = .slot per v → per ≠ .prime →
      picks p (y / L.block) = true ∧ Iface.kvPackets L X y k < TraceScanLd.ldPk p L y := by
  intro y k b d per v hub hy hk hσ hs hper
  have hr : Role.ofWarp (Thread.warp L y) = .loader b := (Thread.no_stub hp hX hy hσ).symm
  have hn := ls_noUb hub y k
  have hF := ls_linv hp hX (hS b) hy hr k d hk hσ hn (hrb y k)
  have ha : TraceLoader.isArr d.site = false := by rw [hs]; rfl
  rw [ls_kv_cmc hp hX hy hk hσ hn ha]
  exact ls_slot hp hs hper hF

end Prem

/-! ## `LdScanPrem3.pick` -/

section Pick
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L}

/-- A state of the tile's loads picked a tile. -/
theorem ls_blk_picks (hp : Pre p L m) {g ns nv nc : Nat} {d : D}
    (hb : (bc d.site).isSome = true) (hF : LFits p L g d ns nv nc) :
    picks p (g / L.block) = true := by
  obtain ⟨-, hFit, -⟩ := (lfits_blk hb).mp hF
  simp only [Fits, toE, siteE_blk _ hb] at hFit
  obtain ⟨R, bal, ⟨⟨hPk, -⟩, -⟩, -⟩ := hFit
  exact (picked_eq hp hPk).2.2

/-- The phases off the tile's loads: the scheduler scans and the drain. -/
theorem ls_ph_cases (s : Site) :
    (bc s).isSome = true ∨ TraceLoader.ph s = .sched ∨ TraceLoader.ph s = .late ∨
      ∃ i, TraceLoader.ph s = .drain i := by
  cases s <;> simp only [bc, TraceLoader.ph, Option.isSome_some, true_or, reduceCtorEq,
    false_or, or_true]
  all_goals first
    | (split <;> simp)
    | simp

/-- **`LdScanPrem3.pick`**: a warp-14 state past its scheduler scan (a drain with packets) is of
a CTA whose first pass picked a tile. -/
theorem ls_pick (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g k, RecvBefore L X S g k) :
    ∀ {y k : Nat} {d : Loader.D} {j A R : Nat} {t6 : Bool}, y < L.threads →
      Iface.warp L y = 14 → k ≤ (X.tr y).length →
      (∀ i < k, ∀ e, X.get (y, i) = some e → ∀ f, e.kind ≠ .ub f) →
      Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.loader false, d⟩)) →
      TraceLoader.Words false (TraceLoader.Won L X y) d.site d.v j A R →
      TraceLoader.Counts L X y k (TraceLoader.Won L X y)
        (TraceLoader.snap false (TraceLoader.Won L X y) d.site j A R t6) →
      TraceLoader.ph d.site ≠ .sched → (∀ i, TraceLoader.ph d.site = .drain i → A ≠ 0) →
      picks p (y / L.block) = true := by
  intro y k d j A R t6 hy _ hk hn hσ _ hC hs hA
  have hr : Role.ofWarp (Thread.warp L y) = .loader false := (Thread.no_stub hp hX hy hσ).symm
  have hF := ls_linv hp hX (hS false) hy hr k d hk hσ hn (hrb y k)
  rcases ls_ph_cases d.site with hb | h | h | ⟨i, h⟩
  · exact ls_blk_picks hp hb hF
  · exact absurd h hs
  · exact (ls_late hp h hF).1
  · rcases ls_drain hp h hF with h' | h'
    · exact h'.1
    · exfalso
      apply hA i h
      have hco : cmc X y k = A := by
        have h2 : cmc X y k = TraceLoader.acoms X y k := rfl
        rw [h2, hC.2.2.1]
        rcases d with ⟨s, v, kk⟩
        cases s <;> simp only [TraceLoader.ph, reduceCtorEq] at h
        all_goals first
          | (simp [TraceLoader.snap, TraceLoader.kvPos, TraceLoader.isArr]; done)
          | (exfalso; revert h; unfold TraceLoader.blkPh; split <;> simp)
          | (exfalso; revert h; split <;> simp)
      omega

end Pick

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

/-! # The loaders' stop and site premises (area `ldmma`)

The loaders' `LdDiv` and `LdPgBase` premises of
`LocalUb.NoUb.roleSafe_ld`, from the loader scan invariant of `Ref/FactsRows.lean`. They must
live downstream of both `Ref/FactsRows.lean` and `Ref/LocalUb.lean`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

open TraceScan TraceSched Arith32 TraceScanLd in
/-- **The loaders' first-pass divisions are defined** (`LdDiv`): at the `tiles` site a loader
lane holds the scan's reference values (`TraceScanLd.fits_at`) and receives the chosen request's
tile count (`TraceScanLd.lexpect`), so the divisors are those of the CTA's work item. -/
theorem ldDiv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} (hI : InputWords p X) (hU : UsedK p X)
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) : LdDiv p L X := by
  intro b g hg hw k d pc md a b' c x ok he hσ hs
  have hub : ∀ f, Kind.shfl md a b' c (.bits 32 x) ok ≠ .ub f := fun f h => by cases h
  obtain ⟨hF, hev⟩ := fits_at hp hX hI hU (hS b) hg hw hσ (hrb g hg k) he hub
  have hcta : Loader.ctaW L g = Epilogue.ctaW L g := TraceSoft.cta_eq hp hg false
  have hE := lexpect hp hI hU (hS b) hg hw hcta he hF (colls_eq X g k) hev
    (fun _ => hrb g hg (k + 1))
  have hsE : (toE d).site = .tiles false := by simp only [toE, siteE, hs]
  have hb0 : (bc d.site).isSome = false := by rw [hs]; rfl
  have h0 : d.site ≠ .setmax := by rw [hs]; simp
  obtain ⟨-, hFit, -, -, -⟩ := (lfits_off h0 hb0).mp hF
  have hE' : Expect p L g (toE d) (shc X g k - 32 * cmc X g k)
      ⟨pc, .shfl md a b' c (.bits 32 x) ok⟩ := by
    simpa [LExpect, hs] using hE
  simp only [Fits, hsE] at hFit
  obtain ⟨R, n0, v0, hP, ⟨hEnd, htot, hgx, hcur, hge⟩, -, -, -, hB, hpv⟩ := hFit
  simp only [Expect, hsE] at hE'
  have hx := hE' R n0 v0 hP hEnd
  simp only [Value.bits.injEq, true_and] at hx
  have hc : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  obtain ⟨n, hW, -, hntv, hitem, -⟩ := pick_vals hp hc ⟨hEnd, hB, hge⟩
  have hr : sub32 (Epilogue.ctaW L g) (add32 (sub32 (toE d).cur
      (mul32 (toE d).tot (Epilogue.headsW p))) (toE d).pv) =
      W (g / L.block - tilePrefix p n * p.heads) := by
    rw [← hitem, itemV, baseV, htot, hcur, hpv trivial]
  obtain ⟨hco, h1, h2⟩ := coords_W (d := { toE d with nt := x }) hp
    (coord_of_work hp hW) hr (by rw [hx]; exact hntv)
  have e1 : (Loader.coords p L g { d.v.sc with nt := x }).n1 =
      (Epilogue.coords p L g { toE d with nt := x }).n1 := by
    simp only [Loader.coords, Epilogue.coords, hcta]; rfl
  have e2 : (Loader.coords p L g { d.v.sc with nt := x }).d1 =
      (Epilogue.coords p L g { toE d with nt := x }).d1 := by
    simp only [Loader.coords, Epilogue.coords, hcta]
  have e3 : (Loader.coords p L g { d.v.sc with nt := x }).n2 =
      (Epilogue.coords p L g { toE d with nt := x }).n2 := by
    simp only [Loader.coords, Epilogue.coords, hcta]; rfl
  have e4 : (Loader.coords p L g { d.v.sc with nt := x }).d2 =
      (Epilogue.coords p L g { toE d with nt := x }).d2 := by
    simp only [Loader.coords, Epilogue.coords, hcta]; rfl
  have h1' : divOk (Loader.coords p L g { d.v.sc with nt := x }).n1
      (Loader.coords p L g { d.v.sc with nt := x }).d1 = true := by
    rw [e1, e2, hco]; exact h1
  have h2' : divOk (Loader.coords p L g { d.v.sc with nt := x }).n2
      (Loader.coords p L g { d.v.sc with nt := x }).d2 = true := by
    rw [e3, e4, hco]; exact h2
  simp only [Loader.afterTiles, h1', h2', ↓reduceIte, ne_eq, reduceCtorEq,
    not_false_eq_true]

-- BEGIN ldsite pgbase (needs `TraceScanLd.BodyAt`, so after Ref/FactsRows.lean)

/-- **The loaders' first page-table row is 4-aligned** (`LdPgBase`), from the loaders' body
facts (`TraceScanLd.body_at`: the state's tile setup is the reference one, whose row
`rd11 = ptRow` is 4-aligned, `ValuesLoader.ptRow_al`). -/
theorem ldPgBase_of_body (hp : Pre p L m) {S : TraceSched.CollSched L}
    (hbody : ∀ b, ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .loader b →
      TraceScanLd.BodyAt p L X S g b)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) : LdPgBase p L X := by
  intro b g hg hw k d e he hσ it hs
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hsu, -⟩ := hbody b g hg hw k d hk hσ (hrb g hg k)
    (by rw [hs]; simp [TraceScanLd.perOf])
  rw [hsu]
  exact ValuesLoader.ptRow_al hp (TraceScanLd.vRef p L g)

-- END ldsite pgbase

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.Next
open PTX.Kernels.TmlFa4Fwd.Proof.NextColl PTX.Kernels.TmlFa4Fwd.Proof.NextLag

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

section GroupLd

/-- The event at a loader lane's first state is its register request. -/
private theorem gl_init_req (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {b : Bool} {h j : Nat} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X h j =
      some (some (.inr ⟨.loader b, (roleCtl p L h (.loader b)).init⟩)))
    (he : X.get (h, j) = some e) : SetMaxNReg.isRequest e = true := by
  have hnu := Time.noUb_get hub he
  obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := fires hp hX he hnu hσ
  have hE := Loader.shape hp hin hat hc hf
  obtain ⟨inc, n, inst, hk⟩ := hE
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  rfl

/-- A loader lane at a role state before its trace's end has made its register request. -/
private theorem gl_role_req (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {b : Bool} {h j : Nat} (hh : h < L.threads)
    (hG : RoleGrp L (.loader b) h) {i : Role} {d : (roleCtl p L h i).D}
    (hσ : Frame.stateAt (ctl p L) X h j = some (some (.inr ⟨i, d⟩)))
    (hj : j < (X.tr h).length) : 0 < (X.tr h).countP SetMaxNReg.isRequest := by
  have hi := no_stub hp hX hh hσ
  rw [hG] at hi
  subst hi
  obtain ⟨k0, hk0, s, e, -, -, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
  obtain ⟨e', he'⟩ := get_of_lt (X := X) (g := h) (show k0 + 1 < (X.tr h).length by omega)
  have hq := gl_init_req hp hX hub h3 he'
  exact List.countP_pos_iff.mpr ⟨e', List.mem_of_getElem? he', hq⟩

/-- **A loader lane without a register request** has not exited and is no later than the
first scan's base. -/
private theorem gl_quiet (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {b : Bool} {h : Nat}
    (hh : h < L.threads) (hG : RoleGrp L (.loader b) h)
    (h0 : (X.tr h).countP SetMaxNReg.isRequest = 0) :
    (∀ k pc, X.get (h, k) ≠ some ⟨pc, .exit⟩) ∧ threadTime (timed p L) X h ≤ scanBase := by
  have hnr : ∀ {j i} {d : (roleCtl p L h i).D},
      Frame.stateAt (ctl p L) X h j = some (some (.inr ⟨i, d⟩)) → j < (X.tr h).length →
      False := fun hσ hj => by
    have := gl_role_req hp hX hub hh hG hσ hj; omega
  refine ⟨fun k pc hk => ?_, ?_⟩
  · have hnu := Time.noUb_get hub hk
    have hkl : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨σ, hσ⟩ := followed hp hX ht hk hnu
    rcases σ with s | ⟨i, d⟩
    · exact start_not_exit (start_ev hp hX hk hnu hσ) (inl_exit (R := roleCtl p L) hσ) rfl
    · exact hnr hσ hkl
  · rcases threadTime_cases (p := p) (L := L) (X := X) (g := h) with
      ⟨σ, hσ, htt⟩ | ⟨σ, hσ, hnone, htt⟩ | htt
    · rw [htt]
      rcases σ with s | ⟨i, d⟩
      · have := startTime_le hσ; simp only [Time.time, scanBase]; omega
      · have hi := no_stub hp hX hh hσ
        rw [hG] at hi
        subst hi
        obtain ⟨k0, hk0, s, e, -, -, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
        rcases Nat.lt_or_ge (k0 + 1) (X.tr h).length with hlt | hge
        · exact (hnr h3 hlt).elim
        · have hk' : k0 + 1 = (X.tr h).length := by omega
          rw [hk'] at h3
          rw [h3] at hσ
          simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
            at hσ
          subst hσ
          simp [Time.time, roleTime, Ld.time]
    · rw [htt]
      rcases σ with s | ⟨i, d⟩
      · have := startTime_le hσ; simp only [Time.time, scanBase]; omega
      · have hl : 0 < (X.tr h).length := by
          rcases Nat.eq_zero_or_pos (X.tr h).length with h0 | h0
          · rw [h0, Frame.stateAt_zero] at hnone; cases hnone
          · exact h0
        exact (hnr hσ (by omega)).elim
    · rw [htt]; exact Nat.zero_le _

private theorem gl_base (p : Params) : scanBase ≤ endBase p := by
  have := scanBase_le_clk p (bmax p + 1) 0
  simp only [endBase, tailBase]; omega

/-- **The loader warps' blocked register requests**: a lane of the warp without a request is in
its startup or at the role's first state, before the blocked lane's next state (the scan's first
site, after the startup's three shuffles). -/
theorem ld_reg (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    (b : Bool) : BlockedLag p L X (RoleGrp L (.loader b)) SetMaxNReg.isRequest (RegWait L X) := by
  intro g h hg hG _ _ hR hw hc
  obtain ⟨pc, inc, n, inst, hreq, -⟩ := hR
  obtain ⟨k0, s, hk, h1, h3⟩ := req_entry hp hX ht (wl_roleFacts hp hX ht hf) hg hreq
  rw [hG] at h3
  have hreq' : X.get (g, (X.tr g).length - 1) = some ⟨pc, .setMaxReg inc n inst⟩ := hreq
  have hlt : (X.tr g).length - 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hreq').1
  have hzero : ((X.tr g).take ((X.tr g).length - 1)).countP SetMaxNReg.isRequest = 0 := by
    rw [hk]
    refine TraceStart.start_countP hp hX hg h1 _ (fun j e _ hK => ?_) fun e x hx => ?_
    · rcases hK with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
        simp [SetMaxNReg.isRequest, h]
    · simp [SetMaxNReg.isRequest, hx]
  have hcz : ((X.tr g).take ((X.tr g).length - 1)).countP isCommitGroup = 0 := by
    rw [hk]
    refine TraceStart.start_countP hp hX hg h1 _ (fun j e _ hK => ?_) fun e x hx => ?_
    · rcases hK with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
        simp [isCommitGroup, h]
    · simp [isCommitGroup, hx]
  rw [hzero] at hc
  have hh : h < L.threads := hw.1.2.1
  obtain ⟨hnx, hth⟩ := gl_quiet hp hX ht hub hh (roleGrp_closed hw hG) (by omega)
  refine ⟨⟨hh, noCanceled hX, fun pc' hx => hnx _ _ (exit_get hx)⟩, ?_⟩
  -- the counts at the trace's end: three shuffles, no commit group
  have hshc : 3 ≤ cnt X g (X.tr g).length Execution.isShfl := by
    obtain ⟨e0, he0⟩ := get_of_lt (X := X) (g := g) (show k0 < (X.tr g).length by omega)
    have h3' : Frame.stateAt (ctl p L) X g (k0 + 1) = some (some (.inr ⟨.loader b,
        (roleCtl p L g (.loader b)).init⟩)) := by rw [← hk]; exact h3
    have := (TraceScan.entry_counts hp hX hg h1 he0 h3').1
    have hm := countP_mono (X := X) (g := g) Execution.isShfl
      (show k0 + 1 ≤ (X.tr g).length by omega)
    simp only [TraceScan.shc] at this
    simp only [cnt]; omega
  have hcc : cnt X g (X.tr g).length isCommitGroup = 0 := by
    have h2 := countP_succ (X := X) hreq' isCommitGroup
    rw [show (X.tr g).length - 1 + 1 = (X.tr g).length by omega] at h2
    simp only [cnt, h2, hcz]
    simp [isCommitGroup]
  have hd' : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some (.inr ⟨.loader b,
      Loader.passStart p L g false (roleCtl p L g (.loader b)).init⟩)) := by
    rw [show (X.tr g).length = (X.tr g).length - 1 + 1 by omega, Frame.stateAt_succ hreq', h3]
    rfl
  rw [threadTime_of hd']
  simp only [Time.time, roleTime]
  generalize cnt X g (X.tr g).length = n at hshc hcc
  simp only [Loader.passStart, Loader.D.ite]
  split_ifs <;> simp [Ld.time, Ld.late, Ld.coll, Ld.ballots, passTime, hcc, Epilogue.Scan.late]
  all_goals (have : scanBase ≤ endBase p := gl_base p; omega)

/-- No loader lane makes a `bar.arrive`. -/
theorem ld_no_arrive (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {b : Bool} {g j pc id : Nat} {cnt : Option Nat}
    (hg : g < L.threads) (hw : RoleGrp L (.loader b) g)
    (he : X.get (g, j) = some ⟨pc, .bar id cnt .arrive⟩) : False := by
  have hnu : ∀ f, Kind.bar id cnt .arrive ≠ .ub f := fun f h => by cases h
  rcases Thread.role_at hp hX ht he hnu hw with ⟨s, hσ⟩ | ⟨d, hσ⟩
  · rcases TraceStart.start_kind hp hX hg he hnu ⟨s, hσ⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
  · exact TraceLoader.not_kind hp hX ⟨hw, d, hσ⟩ he rfl (by simp [TraceLoader.QuietK])
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
      (by intros; simp) (by intros; simp)

/-- **The loader warps' group lag** from their warp schedule: they make no warp-collective
`tcgen05` event (`noTc_ld`) and no `bar.arrive` (`ld_no_arrive`), and their blocked register
requests are `ld_reg`. -/
theorem ldGroupLag (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X) (b : Bool)
    (hcoll : ∃ (isC : ∀ g, (ctl p L g).D → Bool) (S : Nat × Nat → Nat → Nat),
      WarpSched p L X (RoleGrp L (.loader b)) isC S ∧ ∀ c n, 0 < S c n) :
    GroupLag p L X (RoleGrp L (.loader b)) where
  closed := roleGrp_closed
  coll := hcoll
  reg := ld_reg hp hX ht hub hf b
  tc := fun hg hG _ _ hW _ _ => by
    obtain ⟨k, ⟨e, he, hce⟩, -⟩ := hW
    rw [noTc_ld hp hX ht hub hg hG he] at hce
    cases hce
  bar := by
    intro _ _ _ hg hG _ _ hW _ _
    obtain ⟨pc, cnt, he⟩ := hW
    exact (ld_no_arrive hp hX ht hg hG he).elim
  shape := fun hg hG he => (ld_no_arrive hp hX ht hg hG he).elim

/-- **The loader warps' group lags** (`leaf_ldGroup`), given each loader warp's warp schedule. -/
theorem ldGroupLag_all (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    (hcoll : ∀ b, ∃ (isC : ∀ g, (ctl p L g).D → Bool) (S : Nat × Nat → Nat → Nat),
      WarpSched p L X (RoleGrp L (.loader b)) isC S ∧ ∀ c n, 0 < S c n) :
    ∀ b, GroupLag p L X (RoleGrp L (.loader b)) :=
  fun b => ldGroupLag hp hX ht hub hf b (hcoll b)

end GroupLd

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

-- BEGIN kv (area ldmma, sub-agent kv): `LdReads`, `QRefs`

/-! # The loaders' coordinates at the tile's loads (area `ldmma`)

`co_inv`: at a request read or a tile load a loader state's coordinates are its scheduler
words' (`Loader.coords`); `succ_tc_ub`: a step into a TMA copy site is an election. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof PTX.Kernels.TmlFa4Fwd.Proof.Loader

noncomputable section

variable {p : Params} {L : Launch} {g w : Nat}

/-- The sites at which a loader state holds its tile's coordinates: the request reads and the
tile's loads. -/
@[expose] def InCo (s : Site) : Prop := s = .q0 ∨ s = .q1 ∨ s = .uk ∨ (bc s).isSome = true

/-- A loader state's coordinates are its scheduler words'. -/
abbrev CoK (p : Params) (L : Launch) (g : Nat) (d : D) : Prop := d.v.co = coords p L g d.v.sc

/-- **A loader step keeps the tile's coordinates**: past the first pass's tile count the
coordinates are the scheduler words'. -/
theorem co_step {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    (h : InCo d.site → CoK p L g d) : InCo d'.site → CoK p L g d' := by
  rcases d with ⟨s, v, kk⟩
  obtain ⟨pc, kind⟩ := e
  cases s
  all_goals simp only [InCo, bc, Option.isSome, reduceCtorEq, or_self, or_false,
    false_imp_iff, forall_const, or_true] at h
  all_goals simp only [succ, word32, scAt, D.mk', pgEnter, D.iteS, D.ite, pkStart, afterArrive,
    groupEnd, teNext, teElected, afterPrime, afterWarm, afterTail, warmEnd, steadyEnd, passStart,
    toExit, dwNext, scanExit, loopHead, afterTotal, afterTiles, withSetup] at hn
  all_goals (repeat' split at hn)
  all_goals simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn
  all_goals try subst hn
  all_goals first
    | (intro _; exact h)
    | simp [InCo, bc]

/-- A loader step into a TMA copy site is an election, no undefined behaviour. -/
theorem succ_tc_ub {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    {tg : Fin 7} {c : Fin 2} (hs : d'.site = .tc tg c) : ∀ f, e.kind ≠ .ub f := by
  intro f hf
  rcases d with ⟨s, v, kk⟩
  obtain ⟨pc, kind⟩ := e
  simp only at hf
  subst hf
  cases s
  all_goals simp only [succ, scAt, D.mk', pgEnter, D.iteS, D.ite, pkStart, afterArrive,
    groupEnd, afterPrime, afterWarm, afterTail, warmEnd, steadyEnd, passStart, toExit] at hn
  all_goals (repeat' split at hn)
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hn
  all_goals try subst hn
  all_goals simp_all

/-- **A followed loader state at a request read or the tile's loads holds its scheduler words'
coordinates.** -/
theorem co_inv {X : Execution} {b : Bool} :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
      InCo d.site → CoK p L g d := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b)
    (fun d _ => InCo d.site → CoK p L g d) ?_ ?_
  · intro k s e _ _ _
    show InCo (D.mk' .setmax {}).site → _
    simp [InCo, bc]
  · intro k d e d' _ hP _ hn
    exact co_step (w := wOf b) hn hP

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

/-! # The loaders' reads rebuild (area `ldmma`, `kv`)

`LdReads`: every read of a loader lane at a followed state rebuilds. The scheduler's, request
and used-K words and the page-table words are the reference's (`TraceScanLd.lexpect`,
`TraceScanLd.Rd.page_read`); the lane's `.local` re-reads read bytes of its own earlier stores
(`TraceScanLd.Rd.need_inv`), which are bytes of 32- or 64-bit words, inside the word. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Four bytes of words, each inside its word, rebuild. -/
theorem rebuild4_ok {bs : List (Option Byte)} (hl : bs.length = 4)
    (hb : ∀ o ∈ bs, ∃ w x j, j < w / 8 ∧ o = some (.bits w x, j)) :
    ∃ v, rebuild 3 bs = .ok v := by
  have hh : ∃ v, rebuild.halves 2 bs = .ok v := by
    have hn : none ∉ bs := fun h => by
      obtain ⟨w, x, j, -, h'⟩ := hb none h
      cases h'
    have hall : bs.all intByte = true := List.all_eq_true.mpr fun o ho => by
      obtain ⟨w, x, j, -, rfl⟩ := hb o ho
      rfl
    have hle : ∃ n, littleEndianBits bs = some n := by
      clear hl hn hall
      induction bs with
      | nil => exact ⟨0, rfl⟩
      | cons o t ih =>
        obtain ⟨w, x, j, hj, rfl⟩ := hb o (by simp)
        obtain ⟨n, hn⟩ := ih (fun o ho => hb o (by simp [ho]))
        exact ⟨x.toNat / 256 ^ j % 256 + 256 * n,
          by simp [littleEndianBits, hn, byteBits, Value.bitPattern, Value.bytes, hj]⟩
    obtain ⟨n, hn'⟩ := hle
    unfold rebuild.halves
    simp only [hn, ↓reduceIte, hall, true_or]
    unfold rebuildBits
    simp only [hn', hl]
    exact ⟨_, rfl⟩
  unfold rebuild
  split
  · split
    · exact ⟨_, rfl⟩
    · exact hh
  · exact hh

/-- A loader event that writes stores the bytes of a 32- or 64-bit word, as wide as its
access. -/
theorem ev_wr_bits {g w : Nat} {d : Loader.D} {e : Event} (hE : Loader.Ev p L g w d e)
    {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs) :
    ∃ n x, (n = 32 ∨ n = 64) ∧ bs = (Value.bits n x).toBytes ∧ a.size = n / 8 := by
  rcases d with ⟨s, v, kk⟩
  cases s
  case pgSt per it =>
    simp only [Loader.Ev] at hE
    rcases hE with ⟨v', hv, he⟩ | ⟨f, he⟩ <;> rw [hk] at he <;> cases he
    rw [storeValue_of_bytes (by simp [Value.bytes])] at hv
    cases hv
    exact ⟨32, _, .inl rfl, rfl, rfl⟩
  case rwSt per it =>
    simp only [Loader.Ev] at hE
    rcases hE with ⟨v', hv, he⟩ | ⟨f, he⟩ <;> rw [hk] at he <;> cases he
    rw [storeValue_of_bytes (by simp [Value.bytes])] at hv
    cases hv
    exact ⟨32, _, .inl rfl, rfl, rfl⟩
  case ptS per half it =>
    simp only [Loader.Ev] at hE
    rcases hE with ⟨v', hv, he⟩ | ⟨f, he⟩ <;> rw [hk] at he <;> cases he
    rw [storeValue_of_bytes (by simp [Value.bytes])] at hv
    cases hv
    exact ⟨64, _, .inr rfl, rfl, rfl⟩
  case word sk => cases sk <;> simp [Loader.Ev, hk] at hE
  all_goals simp [Loader.Ev, hk] at hE

/-- **Every write of a loader lane before an event stores a word as wide as its access.** -/
theorem prior_bits (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} {b : Bool} {d : Loader.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    (hk : k < (X.tr g).length) {j : Nat} (hj : j < k) {dst : Acc} {bytes : List Byte}
    (hw : X.MemWrites (.thread (g, j)) dst bytes) :
    ∃ n x, (n = 32 ∨ n = 64) ∧ bytes = (Value.bits n x).toBytes ∧ dst.size = n / 8 := by
  obtain ⟨k0, -, s, e0, h1, -, -, h4⟩ := Thread.inr_entry (R := Thread.roleCtl p L) hσ
  have hcase : ∀ {ev : Event}, X.get (g, j) = some ev →
      (∀ a bs, ev.kind = .wr a bs →
        ∃ n x, (n = 32 ∨ n = 64) ∧ bs = (Value.bits n x).toBytes ∧ a.size = n / 8) ∧
        ∀ a o n, ev.kind ≠ .rmw a o n := by
    intro ev hev
    have hub := Thread.not_last hX hev (by omega)
    have hg := Frame.lt_of_get hX hev
    by_cases hjk : j ≤ k0
    · obtain ⟨s', hs'⟩ := Thread.inl_le h1 hjk
      have hK := TraceStart.start_kind hp hX hg hev hub ⟨s', hs'⟩
      refine ⟨fun a bs hk' => ?_, fun a o n hk' => ?_⟩ <;>
        rcases hK with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
        rw [hk'] at h <;> cases h
    · obtain ⟨d', hd'⟩ := h4 j (by omega) (by omega)
      obtain ⟨t, ins, o', hat, hinv, hc, hf⟩ := Thread.fires hp hX hev hub hd'
      have hE := Loader.shape hp hinv hat hc hf
      exact ⟨fun a bs hk' => ev_wr_bits hE hk',
        fun a o n => TraceScanLd.Rd.ev_no_rmw hE⟩
  rcases hw with ⟨pc, hwe⟩ | ⟨old, pc, hwe⟩
  · exact (hcase hwe).1 _ _ rfl
  · exact absurd rfl ((hcase hwe).2 _ _ _)

/-- **A loader lane's 4-byte `.local` read of bytes it stored rebuilds.** -/
theorem local_ok (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} {b : Bool} {d : Loader.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    (hk : k < (X.tr g).length) {pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hl : a.loc.space = .local) (hc : a.loc.cta = g)
    (hs : a.size = 4) (hcov : ∀ i < 4, TraceScanLd.Rd.Wrote X g k (a.loc.at i)) :
    ∃ v, rebuild 3 bs = .ok v := by
  have hr : X.Reads (g, k) a bs := ⟨pc, he⟩
  have hlen := (hX.rf (.thread (g, k)) a bs (Or.inl hr)).1
  refine rebuild4_ok (by rw [hlen, hs]) (fun ob hob => ?_)
  obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hob
  have hi4 : i < 4 := by omega
  obtain ⟨j, hj, dst, written, hw, hcv⟩ := hcov i hi4
  obtain ⟨j', dst', bytes, hj', hmw, hcv', hval⟩ :=
    Domain.local_read_src hX hr hl hc (by omega) hw hj hcv
  obtain ⟨n, x, -, rfl, hsz⟩ := prior_bits hp hX hσ hk hj' hmw
  rw [List.getElem?_eq_getElem hi, hbi, Option.some.injEq] at hval
  subst hval
  obtain ⟨-, -, h1, h2⟩ := hcv'
  have hlt : (a.loc.at i).addr - dst'.loc.addr < n / 8 := by omega
  refine ⟨n, x, _, hlt, ?_⟩
  simp [wbyte, Value.toBytes, Value.bytes, hlt, Value.byteAt]

open TraceScanLd.Rd Loader Arith32 in
/-- **The loader's stack reads rebuild**: a read at a page-table pointer site (`ptP`, `ptR`) or
a row-address site (`lw`) of a followed loader state reads bytes the lane stored
(`TraceScanLd.Rd.need_inv`). -/
theorem stack_read_ok (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} {b : Bool} {d : Loader.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    {e : Event} (he : X.get (g, k) = some e)
    (hs : ∃ per v it, d.site = .ptP per v it ∨ d.site = .ptR per v it ∨ d.site = .lw per v it)
    {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .rd a bs) :
    ∃ v, rebuild 3 bs = .ok v := by
  have hlen := (List.getElem?_eq_some_iff.mp he).1
  have hlb := hp.localMemory.2.1
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intro f h; cases h
  obtain ⟨t, ins, o', hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hE := Loader.shape hp hinv hat hc hf
  have hN := need_inv hp hX k d hlen.le hσ hlen
  have he' : X.get (g, k) = some ⟨e.pc, .rd a bs⟩ := by rw [he, ← hk]
  refine local_ok hp hX hσ hlen he' ?_ ?_ ?_ ?_
  all_goals obtain ⟨per, hv', it, hs | hs | hs⟩ := hs
  all_goals rcases d with ⟨s, dv, kk⟩
  all_goals simp only at hs
  all_goals subst hs
  all_goals simp only [Ev, hk, Kind.rd.injEq] at hE
  all_goals obtain ⟨_, rfl, -⟩ := hE
  all_goals try (simp [lacc, Loc.at]; done)
  all_goals intro i hi
  all_goals have := it.isLt
  · have h2 := shl2 it
    have := hN (96 + 4 * it.val + i) (by simp only [TraceScanLd.Rd.Need]; omega)
    have ha := addr_lb (L := L) (c := 96) (S := shl64 (m64 ((it.val : Nat) : Int)) 2) hlb
      (by rw [h2]; omega)
    simp only [lacc, Loc.at, ha, h2]
    simpa [lb8, Nat.add_assoc] using this
  · have h2 := shl2 it
    have := hN (64 + 4 * it.val + i) (by simp only [TraceScanLd.Rd.Need]; omega)
    have ha := addr_lb (L := L) (c := 64) (S := shl64 (m64 ((it.val : Nat) : Int)) 2) hlb
      (by rw [h2]; omega)
    simp only [lacc, Loc.at, ha, h2]
    simpa [lb8, Nat.add_assoc] using this
  · have hk2 := kk.isLt
    have hB : pkB per hv' ≤ 32 := by unfold pkB; split_ifs <;> omega
    have hoff : (if it.val = 0 then (0 : Int) else 8) = 0 ∨
        (if it.val = 0 then (0 : Int) else 8) = 8 := by split_ifs <;> simp
    have hdst : (if pk per hv' = 2 ∨ pk per hv' = 4 then lb L 32 else lb L 0) =
        lb L (pkB per hv') := by unfold pkB; split_ifs <;> rfl
    have hO : (if it.val = 0 then (0 : Int) else 8).toNat = 8 * it.val := by
      split_ifs with h0 <;> simp <;> omega
    have := hN (pkB per hv' + 8 * it.val + 4 * kk.val + i)
      (by simp only [TraceScanLd.Rd.Need]; omega)
    simp only [lacc, Loc.at, hdst, addr_off hlb hoff hB, hO]
    simpa [lb8, Nat.add_assoc] using this

open TraceScan TraceSched TraceScanLd Loader in
/-- **The loaders' reads rebuild** (`LdReads`): the scheduler's, request and used-K words are
the reference's (`TraceScanLd.lexpect`), the page-table words the launch's
(`TraceScanLd.Rd.page_read`), the stack words the lane's own (`stack_read_ok`). -/
theorem ldReads (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) : LdReads p L X := by
  intro b g hg hw k d pc a bs he hσ
  have hI := Local.inputWords hp hX
  have hU : UsedK p X := fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he
  have hub : ∀ f, Kind.rd a bs ≠ .ub f := fun f h => by cases h
  obtain ⟨hF, hev⟩ := fits_at hp hX hI hU (hS b) hg hw hσ (hrb g hg k) he hub
  have hcta : ctaW L g = Epilogue.ctaW L g := TraceSoft.cta_eq hp hg false
  have hE := lexpect hp hI hU (hS b) hg hw hcta he hF (colls_eq X g k) hev
    (fun _ => hrb g hg (k + 1))
  have hlen := (List.getElem?_eq_some_iff.mp he).1
  rcases d with ⟨site, vv, kk⟩
  cases site
  case word sk =>
    obtain ⟨-, hFit, -, -, -⟩ := (lfits_off (by simp) (by simp [bc])).mp hF
    have hE' := lexp_off (by simp) hE
    simp only [Fits, toE, siteE] at hFit
    obtain ⟨r, n0, v0, hP, hR, hns, -⟩ := hFit
    simp only [Expect, toE, siteE] at hE'
    exact ⟨_, hE' r n0 v0 hP hR hns⟩
  case q0 | q1 =>
    have hE' := lexp_off (by simp) hE
    simp only [Expect, toE, siteE] at hE'
    exact ⟨_, hE'⟩
  case uk =>
    simp only [LExpect] at hE
    exact ⟨_, hE⟩
  case pgLd per it =>
    obtain ⟨b', hb, hch, hrd, hu, hr0⟩ := pg_facts hp hX hI hU (hS b) hg hw hσ (hrb g hg k) hlen
      (d := ⟨.pgLd per it, vv, kk⟩) rfl
    exact ⟨_, Rd.page_read hp hX (Local.pageWords hp hX) hσ he rfl hb hch hrd hu hr0 rfl⟩
  case ptP per v' it => exact stack_read_ok hp hX hσ he ⟨per, v', it, .inl rfl⟩ rfl
  case ptR per v' it => exact stack_read_ok hp hX hσ he ⟨per, v', it, .inr (.inl rfl)⟩ rfl
  case lw per v' h => exact stack_read_ok hp hX hσ he ⟨per, v', h, .inr (.inr rfl)⟩ rfl
  all_goals (try cases ‹Epilogue.Scan›) <;> simp [Ev] at hev

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

open TraceScanLd Loader in
/-- No event before a followed TMA copy state of a loader lane is undefined behaviour. -/
theorem noUb_tc (hX : Consistent L kernel Assumptions.all m X) {g k : Nat} {b : Bool}
    {d : Loader.D} (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    {tg : Fin 7} {c : Fin 2} (hs : d.site = .tc tg c) : ls_NoUb X g k := by
  intro j hj e he f hf
  have hjl := (List.getElem?_eq_some_iff.mp he).1
  by_cases hl : j + 1 < (X.tr g).length
  · exact Thread.not_last hX he hl f hf
  · obtain rfl : k = j + 1 := by omega
    rcases Thread.step_of hσ with ⟨h1, -⟩ | ⟨σ, e', -, he', hn⟩
    · omega
    · rw [he] at he'
      cases he'
      cases σ with
      | inl s =>
        obtain ⟨s', -, -, hd⟩ := Thread.br_next_inl_inr hn
        cases hd
        exact absurd hs (show (D.mk' .setmax {} : D).site ≠ .tc tg c by simp)
      | inr a =>
        obtain ⟨i0, d0⟩ := a
        obtain ⟨rfl, hn'⟩ := Thread.br_next_inr_some hn
        exact succ_tc_ub (w := wOf b) hn' hs f hf

open TraceScan TraceSched TraceScanLd Arith32 in
/-- **The loader's tile coordinates at its TMA copies** (`ValuesLoader.QRefs`): at a `.tc` site
the lane holds the reference setup (`TraceScanLd.LFits`) and its scheduler words' coordinates
(`TraceScanLd.co_inv`), which are the CTA's tile's (`TraceScan.scan_tile`). -/
theorem qRefs (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    ValuesLoader.QRefs p L X (Thread.tileMap p L) := by
  intro g k0 v kk tg c hg hσ0 t hT
  -- the state at the end of the trace if `k0` is past it
  obtain ⟨k, hk, hσ⟩ : ∃ k, k ≤ (X.tr g).length ∧ Frame.stateAt (Thread.ctl p L) X g k =
      some (some (.inr ⟨.loader false, ⟨.tc tg c, v, kk⟩⟩)) := by
    by_cases h : k0 ≤ (X.tr g).length
    · exact ⟨k0, h, hσ0⟩
    · exact ⟨_, le_refl _, (Frame.stateAt_of_le (by omega)).symm.trans hσ0⟩
  have hr : Role.ofWarp (Thread.warp L g) = .loader false := (Thread.no_stub hp hX hg hσ).symm
  have hF := ls_linv hp hX (hS false) hg hr k _ hk hσ (noUb_tc hX hk hσ rfl) (hrb g hg k)
  have hb : (bc (Loader.Site.tc tg c)).isSome = true := rfl
  obtain ⟨-, hFit, hsu, -, -, -⟩ := (lfits_blk hb).mp hF
  have hco := co_inv (p := p) (L := L) k _ hk hσ (.inr (.inr (.inr hb)))
  simp only [Fits, toE, siteE] at hFit
  obtain ⟨R, bal, ⟨⟨hPk, htot, hgx, hcur, hbal, hpv, hnt⟩, -, -⟩, hc0, -⟩ := hFit
  obtain ⟨rfl, rfl, -⟩ := picked_eq hp hPk
  have hc : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  obtain ⟨-, hch, hW, ht', -, -, hcoF⟩ := (scan_tile hp hc).1 t hT
  obtain ⟨hrow, hhead, -, -⟩ := hcoF g rfl
  have hcta : Loader.ctaW L g = Epilogue.ctaW L g := TraceSoft.cta_eq hp hg false
  have hLc : Loader.coords p L g v.sc = Loader.coords p L g (schedRef p (g / L.block)) :=
    lcoords_congr hcur htot hpv hnt
  have hEh : (Loader.coords p L g (schedRef p (g / L.block))).head =
      (Epilogue.coords p L g (chosenD p (g / L.block) (endR p (g / L.block) false)
        (balv p (g / L.block) false (endR p (g / L.block) false)))).head := by
    simp only [Loader.coords, Epilogue.coords, schedRef, chosenD, hcta]
  have hEr : (Epilogue.coords p L g (chosenD p (g / L.block) (endR p (g / L.block) false)
        (balv p (g / L.block) false (endR p (g / L.block) false)))).row =
      addi (shl (Loader.coords p L g (schedRef p (g / L.block))).row 8) 1073741824 := by
    simp only [Loader.coords, Epilogue.coords, schedRef, chosenD, hcta]
  obtain ⟨hb, hlo, hhi⟩ := hW
  obtain ⟨hv1, hv2⟩ := Epilogue.assignedCoordinates_valid hp hlo hhi
  have hrowt : t.row = 256 * (Epilogue.assignedCoordinates p t.batch (g / L.block)).1 := by
    rw [ht']; rfl
  have hheadt : t.head = (Epilogue.assignedCoordinates p t.batch (g / L.block)).2 := by
    rw [ht']; rfl
  have hq1 := qOffset_lt hp (show t.batch + 1 ≤ p.batch by omega)
  have hmono := hp.qOffset_mono (show t.batch ≤ t.batch + 1 by omega)
    (show t.batch + 1 ≤ p.batch by omega)
  have hql : p.qLength t.batch = p.qOffset (t.batch + 1) - p.qOffset t.batch := rfl
  have hhd := heads_lt hp
  have hbl := batch_lt hp
  have hsh : shl (Loader.coords p L g (schedRef p (g / L.block))).row 8 = W t.row :=
    Corr.addi30_inv (Corr.shl_lt _ _) (by omega) (by rw [← hEr, hrow])
  have hr741 : v.su.r741 = W t.row := by
    rw [hsu, ← hsh]; rfl
  have hch' : Loader.chosen v.sc = W t.batch := by
    rw [← hch]
    simp only [Loader.chosen, chosenV]
    rw [show v.sc.bal = _ from hbal, show v.sc.gx = _ from hgx]
  have hc0' : v.sc.c0 = W (p.qOffset t.batch) := by
    rw [hc0]
    exact (congrArg (qv p) hch').trans (qv_W hp (by omega))
  refine ⟨?_, ?_, by omega, by omega⟩
  · rw [hc0', hr741, add32_W (by omega)]
  · rw [hco, hLc, hEh, hhead]
end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb

-- END kv

-- BEGIN kv cp (area ldmma, sub-agent kv): `LdCpSrc`, `roleSafe_ld_of`

/-! # The loaders' row-copy sources are 16-aligned (area `ldmma`)

A row copy's source is the row's pair of words `x0 ||| x1 << 32` plus a multiple of 16. The
low word `x0` is what the lane's low row shuffle received (`x0_inv`): the source lane's own low
row-address word `l0` at the same packet's `xl` site (`xl_recv_al`, by the collective's position
in the loader schedule `ldColl`), or `0`. A lane's `l0` is the low word of a row address it
stored at its `ptS` site (`cp_lw_lo`, `l0_inv`), and every stored row address is 16-aligned
(`cp_wr_slot`: 16-aligned K/V bases, 8-aligned strides, `Pre.alignment`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat}

theorem cp_tr64 (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp [truncBits, x.isLt]

theorem cp_dvd_tr {k n : Nat} (hk : k ∣ 2 ^ 64) (h : k ∣ n) : k ∣ n % 2 ^ 64 :=
  (Nat.dvd_mod_iff hk).mpr h

/-- A row address `base + ((rs · y + ps · z) << 1)` with 16-aligned base and 8-aligned strides
is 16-aligned. -/
theorem cp_ad_al {base : BitVec 64} {rs ps : Nat} (hb : 16 ∣ base.toNat) (hrs : 8 ∣ rs)
    (hps : 8 ∣ ps) (y z : BitVec 64) :
    16 ∣ (add64 base (shl64 (mad64 (BitVec.ofNat 64 rs) y
      (mul64 (BitVec.ofNat 64 ps) z)) 1)).toNat := by
  have h1 : (i32 1).toNat = 1 := by decide
  simp only [add64, shl64, mad64, mul64, r64, cp_tr64, h1, show ¬ (1 ≥ 64) by decide,
    ↓reduceIte]
  have hd : (16 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 60, by norm_num⟩
  have hd8 : (8 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 61, by norm_num⟩
  have hrs' : 8 ∣ (BitVec.ofNat 64 rs).toNat := by
    rw [BitVec.toNat_ofNat]; exact cp_dvd_tr hd8 hrs
  have hps' : 8 ∣ (BitVec.ofNat 64 ps).toNat := by
    rw [BitVec.toNat_ofNat]; exact cp_dvd_tr hd8 hps
  have hm : 8 ∣ (BitVec.ofNat 64 rs * y + BitVec.ofNat 64 ps * z).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul]
    exact cp_dvd_tr hd8 (Nat.dvd_add (cp_dvd_tr hd8 (Dvd.dvd.mul_right hrs' _))
      (cp_dvd_tr hd8 (Dvd.dvd.mul_right hps' _)))
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  refine cp_dvd_tr hd (Nat.dvd_add hb (cp_dvd_tr hd ?_))
  rw [pow_one]
  exact Nat.mul_dvd_mul hm (dvd_refl 2)

/-- The tile setup's K and V head bases are 16-aligned. -/
theorem cp_base_al (hp : Pre p L m) (v0 : V) :
    16 ∣ (setup p L g v0).rd12.toNat ∧ 16 ∣ (setup p L g v0).rd13.toNat := by
  obtain ⟨hkb, hvb, -, hkh, -, -, hvh, -⟩ := hp.alignment
  have h1 : (i32 1).toNat = 1 := by decide
  have hd : (16 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 60, by norm_num⟩
  have hd8 : (8 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 61, by norm_num⟩
  have key : ∀ (b hs : Nat) (y : BitVec 64), b % 16 = 0 → hs % 8 = 0 →
      16 ∣ (add64 (BitVec.ofNat 64 b) (shl64 (mul64 (BitVec.ofNat 64 hs) y) 1)).toNat := by
    intro b hs y hb hh
    simp only [add64, shl64, mul64, r64, cp_tr64, h1, show ¬ (1 ≥ 64) by decide, ↓reduceIte]
    have hh' : 8 ∣ (BitVec.ofNat 64 hs * y).toNat := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
      exact cp_dvd_tr hd8 (Dvd.dvd.mul_right (cp_dvd_tr hd8 (Nat.dvd_of_mod_eq_zero hh)) _)
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    refine cp_dvd_tr hd (Nat.dvd_add (cp_dvd_tr hd (Nat.dvd_of_mod_eq_zero hb)) (cp_dvd_tr hd ?_))
    simpa using Nat.mul_dvd_mul hh' (dvd_refl 2)
  exact ⟨key _ _ _ hkb hkh, key _ _ _ hvb hvh⟩

/-- A loader event that writes is at a site of the tile's loads. -/
theorem cp_wr_blk {d : D} {e : Event} (hE : Ev p L g w d e) {a : Acc} {bs : List Byte}
    (hk : e.kind = .wr a bs) : (bc d.site).isSome = true := by
  rcases d with ⟨s, v, kk⟩
  cases s
  case pgSt | rwSt | ptS => rfl
  case word sk => cases sk <;> simp [Ev, hk] at hE
  all_goals simp [Ev, hk] at hE

/-- **A loader store covering a row-address slot** (stack offset `o < 48`, `o % 8 = 0`) is a
page-row store (`ptS`) of a 16-aligned row address, starting at the slot. -/
theorem cp_wr_slot (hp : Pre p L m) {d : D} {e : Event} (hE : Ev p L g w d e) {v0 : V}
    (hsu : d.v.su = setup p L g v0) {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs)
    {o : Nat} (ho : o < 48) (h8 : o % 8 = 0) (hc : a.Covers (Rd.lb8 L g o)) :
    a.loc.addr = L.localBase + o ∧
      ∃ ad : BitVec 64, 16 ∣ ad.toNat ∧ bs = (Value.bits 64 ad).toBytes := by
  have hlb := hp.localMemory.2.1
  obtain ⟨-, -, hkr, -, hkp, hvr, -, hvp, -⟩ := hp.alignment
  rcases d with ⟨s, v, kk⟩
  cases s
  case pgSt per it =>
    simp only [Ev] at hE
    rcases hE with ⟨v', -, he⟩ | ⟨f, he⟩ <;> rw [hk] at he <;> cases he
    have h4 := Rd.wu4 it
    have hit := it.isLt
    simp only [Acc.Covers, Loc.InRange, lacc, Loc.at, h4,
      Rd.addr_lb (c := 96) (S := wideU4 (i32 ((it.val : Nat) : Int))) hlb
        (by rw [h4]; omega)] at hc
    omega
  case rwSt per it =>
    simp only [Ev] at hE
    rcases hE with ⟨v', -, he⟩ | ⟨f, he⟩ <;> rw [hk] at he <;> cases he
    have h4 := Rd.wu4 it
    have hit := it.isLt
    simp only [Acc.Covers, Loc.InRange, lacc, Loc.at, h4,
      Rd.addr_lb (c := 64) (S := wideU4 (i32 ((it.val : Nat) : Int))) hlb
        (by rw [h4]; omega)] at hc
    omega
  case ptS per half it =>
    simp only [Ev] at hE
    rcases hE with ⟨v', hv, he⟩ | ⟨f, he⟩ <;> rw [hk] at he <;> cases he
    rw [storeValue_of_bytes (by simp [Value.bytes])] at hv
    cases hv
    have hdst : (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0) =
        lb L (Rd.pkB per half) := by unfold Rd.pkB; split_ifs <;> rfl
    have h8' := Rd.shl3 it
    have hit := it.isLt
    have hB : Rd.pkB per half ≤ 32 := by unfold Rd.pkB; split_ifs <;> omega
    have hB8 : Rd.pkB per half % 8 = 0 := by unfold Rd.pkB; split_ifs <;> rfl
    simp only [hdst, Acc.Covers, Loc.InRange, lacc, Loc.at, h8',
      Rd.addr_lb (c := Rd.pkB per half) (S := shl64 (m64 ((it.val : Nat) : Int)) 3) hlb
        (by rw [h8']; omega)] at hc ⊢
    refine ⟨by omega, _, ?_, rfl⟩
    simp only at hsu
    obtain ⟨h12, h13⟩ := cp_base_al hp (g := g) v0
    rw [hsu]
    split_ifs
    · exact cp_ad_al h12 (Nat.dvd_of_mod_eq_zero hkr) (Nat.dvd_of_mod_eq_zero hkp) _ _
    · exact cp_ad_al h13 (Nat.dvd_of_mod_eq_zero hvr) (Nat.dvd_of_mod_eq_zero hvp) _ _
  case word sk => cases sk <;> simp [Ev, hk] at hE
  all_goals simp [Ev, hk] at hE

/-- A 4-byte read whose first byte is the low byte of a 16-aligned 64-bit word rebuilds, if to
a 32-bit word, to a 16-aligned one. -/
theorem cp_rebuild_lo {bs : List (Option Byte)} (hl : bs.length = 4) {ad : BitVec 64}
    (h0 : bs[0]? = some (some (.bits 64 ad, 0))) (hd : 16 ∣ ad.toNat) {y : BitVec 64}
    (h : rebuild 3 bs = .ok (.bits 32 y)) : 16 ∣ y.toNat := by
  obtain ⟨b1, b2, b3, rfl⟩ : ∃ b1 b2 b3, bs = [some (.bits 64 ad, 0), b1, b2, b3] := by
    match bs, hl, h0 with
    | [_, b1, b2, b3], _, h0 => simp at h0; subst h0; exact ⟨b1, b2, b3, rfl⟩
  have hh : rebuild.halves 2 [some (.bits 64 ad, 0), b1, b2, b3] = .ok (.bits 32 y) := by
    unfold rebuild at h
    simp only [Value.bytes, List.length_cons, List.length_nil] at h
    split_ifs at h with hc
    · exact absurd hc.1 (by decide)
    · exact h
  unfold rebuild.halves at hh
  split_ifs at hh with hn hall
  · cases hr : rebuildBits [some (.bits 64 ad, 0), b1, b2, b3] with
    | none => rw [hr] at hh; cases hh
    | some v =>
      rw [hr] at hh
      simp only [pure, Except.pure, Except.ok.injEq] at hh
      subst hh
      simp [rebuildBits, littleEndianBits, byteBits, Value.bitPattern, Value.bytes] at hr
      cases hx : littleEndianBits [b1, b2, b3] with
      | none => rw [hx] at hr; cases hr
      | some xs =>
        rw [hx] at hr
        simp only [Option.bind_some, Option.some.injEq, Value.bits.injEq, true_and] at hr
        subst hr
        rw [BitVec.toNat_ofNat]
        have hd' : (16 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 60, by norm_num⟩
        refine cp_dvd_tr hd' (Nat.dvd_add ?_ (Dvd.dvd.mul_right (by norm_num) _))
        exact (Nat.dvd_mod_iff (by norm_num)).mpr hd
  · exfalso
    simp only [bind, Except.bind] at hh
    split at hh
    · cases hh
    · split at hh
      · cases hh
      · simp [pure, Except.pure] at hh

open TraceScan TraceSched in
/-- **A loader lane's low row-address read is 16-aligned**: the first `lw` read of a packet half
(`d.k = 0`) reads the low word of a row address the lane stored at its `ptS` site, which is a
16-aligned 64-bit word (`cp_wr_slot`). -/
theorem cp_lw_lo (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} {b : Bool} (hS : Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .loader b)
    (hrb : ∀ k, RecvBefore L X S g k) {k : Nat} {d : D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    {per : Per} {half : Bool} {hh : Fin 2} (hs : d.site = .lw per half hh) (hk0 : d.k = 0)
    {pc : Nat} {a : Acc} {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨pc, .rd a bs⟩)
    {y : BitVec 64} (hy : rebuild 3 bs = .ok (.bits 32 y)) : 16 ∣ y.toNat := by
  have hI := Local.inputWords hp hX
  have hU : UsedK p X := fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he
  have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hlb := hp.localMemory.2.1
  have hub : ∀ f, Kind.rd a bs ≠ .ub f := fun f h => by cases h
  obtain ⟨t, ins, o', hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hE := Loader.shape hp hinv hat hc hf
  have hB : Rd.pkB per half ≤ 32 := by unfold Rd.pkB; split_ifs <;> omega
  have hB8 : Rd.pkB per half % 8 = 0 := by unfold Rd.pkB; split_ifs <;> rfl
  have hdst : (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0) =
      lb L (Rd.pkB per half) := by unfold Rd.pkB; split_ifs <;> rfl
  have hoff : (if hh.val = 0 then (0 : Int) else 8) = 0 ∨
      (if hh.val = 0 then (0 : Int) else 8) = 8 := by split_ifs <;> simp
  have hO : (if hh.val = 0 then (0 : Int) else 8).toNat = 8 * hh.val := by
    have := hh.isLt
    split_ifs with h0 <;> simp <;> omega
  have hhl := hh.isLt
  -- the read's first byte
  have ha : a = lacc g (lb L (Rd.pkB per half)) (if hh.val = 0 then 0 else 8) 4 0 := by
    rcases d with ⟨s', dv, kk⟩
    simp only at hs hk0
    subst hs hk0
    simp only [Ev, Kind.rd.injEq, hdst] at hE
    obtain ⟨_, rfl, -⟩ := hE
    rfl
  have ha0 : a.loc.at 0 = Rd.lb8 L g (Rd.pkB per half + 8 * hh.val) := by
    rw [ha]
    simp only [lacc, Loc.at, Rd.lb8, Rd.addr_off hlb hoff hB, hO]
    simp only [Nat.mul_zero, Nat.add_zero, Loc.mk.injEq, true_and]
    omega
  have hN := Rd.need_inv hp hX k d hlen.le hσ hlen (Rd.pkB per half + 8 * hh.val)
    (by rw [hs]; simp only [Rd.Need]; omega)
  obtain ⟨j, hj, dst, written, hw, hcv⟩ := hN
  have hrd : X.Reads (g, k) a bs := ⟨pc, he⟩
  have hl : a.loc.space = .local := by rw [ha]; rfl
  have hcta : a.loc.cta = g := by rw [ha]; rfl
  have hsz : a.size = 4 := by rw [ha]; rfl
  rw [← ha0] at hcv
  obtain ⟨j', dst', bytes, hj', hmw, hcv', hval⟩ :=
    Domain.local_read_src hX hrd hl hcta (by omega) hw hj hcv
  rw [ha0] at hcv' hval
  have hbl : bs.length = 4 := by rw [← hsz]; exact (hX.rf (.thread (g, k)) a bs (Or.inl hrd)).1
  -- the store
  obtain ⟨k0, -, s0, e0, h1, -, -, h4⟩ := Thread.inr_entry (R := Thread.roleCtl p L) hσ
  have hcase : ∀ {ev : Event}, X.get (g, j') = some ev →
      (∀ a' bs', ev.kind = .wr a' bs' → a'.Covers (Rd.lb8 L g (Rd.pkB per half + 8 * hh.val)) →
        a'.loc.addr = L.localBase + (Rd.pkB per half + 8 * hh.val) ∧
          ∃ ad : BitVec 64, 16 ∣ ad.toNat ∧ bs' = (Value.bits 64 ad).toBytes) ∧
        ∀ a' o n, ev.kind ≠ .rmw a' o n := by
    intro ev hev
    have hub' := Thread.not_last hX hev (by omega)
    by_cases hjk : j' ≤ k0
    · obtain ⟨s', hs'⟩ := Thread.inl_le h1 hjk
      have hK := TraceStart.start_kind hp hX hg hev hub' ⟨s', hs'⟩
      refine ⟨fun a' bs' hk' => ?_, fun a' o n hk' => ?_⟩ <;>
        rcases hK with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
        rw [hk'] at h <;> cases h
    · obtain ⟨d', hd'⟩ := h4 j' (by omega) (by omega)
      obtain ⟨t', ins', o'', hat', hinv', hc', hf'⟩ := Thread.fires hp hX hev hub' hd'
      have hE' := Loader.shape hp hinv' hat' hc' hf'
      refine ⟨fun a' bs' hk' hcov => ?_, fun a' o n => Rd.ev_no_rmw hE'⟩
      have hbk := cp_wr_blk hE' hk'
      obtain ⟨hF', -⟩ := fits_at hp hX hI hU hS hg hr hd' (hrb j') hev hub'
      obtain ⟨-, -, hsu, -⟩ := (lfits_blk hbk).mp hF'
      exact cp_wr_slot hp hE' hsu hk' (by omega) (by omega) hcov
  have hw' : ∃ ad : BitVec 64, 16 ∣ ad.toNat ∧ bytes = (Value.bits 64 ad).toBytes ∧
      dst'.loc.addr = L.localBase + (Rd.pkB per half + 8 * hh.val) := by
    rcases hmw with ⟨pc', hwe⟩ | ⟨old, pc', hwe⟩
    · obtain ⟨h1, ad, h2, h3⟩ := (hcase hwe).1 _ _ rfl hcv'
      exact ⟨ad, h2, h3, h1⟩
    · exact absurd rfl ((hcase hwe).2 _ _ _)
  obtain ⟨ad, hd, rfl, haddr⟩ := hw'
  refine cp_rebuild_lo hbl (ad := ad) ?_ hd hy
  rw [hval]
  simp [wbyte, haddr, Value.toBytes, Value.bytes, Value.byteAt]

/-- The loader states that hold a packet half's low row-address word `l0`: the second `lw` read,
the row shuffles and the row copies. -/
@[expose] def l0S (d : D) : Bool :=
  match d.site with
  | .xl .. | .xh .. | .cp .. => true
  | .lw .. => decide (d.k.val = 1)
  | _ => false

/-- A loader step into a state holding `l0` keeps it, or is the first `lw` read, which loads
it. -/
theorem l0_step {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    (h' : l0S d' = true) :
    (l0S d = true ∧ d'.v.l0 = d.v.l0) ∨
      (d.k.val = 0 ∧ (∃ per v h, d.site = .lw per v h) ∧
        ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (.bits 32 d'.v.l0)) := by
  rcases d with ⟨s, v, kk⟩
  obtain ⟨pc, kind⟩ := e
  cases s
  all_goals simp only [succ, word32, scAt, D.mk', pgEnter, D.iteS, D.ite, pkStart, afterArrive,
    groupEnd, teNext, teElected, afterPrime, afterWarm, afterTail, warmEnd, steadyEnd, passStart,
    toExit, dwNext, scanExit, loopHead, afterTotal, afterTiles, withSetup] at hn
  all_goals (repeat' split at hn)
  all_goals simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn
  all_goals try subst hn
  all_goals first
    | (simp [l0S] at h'; done)
    | (exact .inl ⟨rfl, rfl⟩)
    | (exact .inl ⟨by simp only [l0S, decide_eq_true_eq]; omega, rfl⟩)
    | (exact .inr ⟨‹_›, ⟨_, _, _, rfl⟩, _, _, rfl, ‹_›⟩)

open TraceScan TraceSched in
/-- **A loader lane's low row-address word is 16-aligned** at every followed state that holds
it. -/
theorem l0_inv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} {b : Bool} (hS : Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .loader b)
    (hrb : ∀ k, RecvBefore L X S g k) :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
      l0S d = true → 16 ∣ d.v.l0.toNat := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b)
    (fun d _ => l0S d = true → 16 ∣ d.v.l0.toNat) ?_ ?_
  · intro k s e _ _ _
    show l0S (D.mk' .setmax {}) = true → _
    simp [l0S]
  · intro k d e d' hσ hP he hn h'
    rcases l0_step (w := wOf b) hn h' with ⟨h1, h2⟩ | ⟨hk0, ⟨per, v, hh, hs⟩, a, bs, hk, hy⟩
    · rw [h2]; exact hP h1
    · have he' : X.get (g, k) = some ⟨e.pc, .rd a bs⟩ := by rw [he, ← hk]
      exact cp_lw_lo hp hX hS hg hr hrb hσ hs (Fin.ext hk0) he' hy

open TraceScan TraceSched in
/-- A shuffle at a startup state of a loader lane is one of its first three collectives. -/
theorem cp_start_colls (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hw0 : Thread.warp L g ≠ 0) {k : Nat} {s : Startup.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inl s)))
    {pc : Nat} {md : ShflMode} {a : Value} {bb cc : Nat} {r : Value} {o : Bool}
    (he : X.get (g, k) = some ⟨pc, .shfl md a bb cc r o⟩) : colls X g k < 3 := by
  have hnu : ∀ f, Kind.shfl md a bb cc r o ≠ .ub f := fun f h => by cases h
  have hE := Thread.start_ev hp hX he hnu hσ
  have hx := Thread.inl_exit (R := Thread.roleCtl p L) hσ
  have hei := NextLag.no_ei hp hX hg hw0 hσ
  have hv0 : vtc X g k = 0 := by
    have h1 := TraceStart.start_countP hp hX hg hσ isVoteE
      (fun j e _ hk => by
        rcases hk with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
          obtain ⟨pc, kd⟩ := e <;> simp only at h <;> subst h <;> rfl)
      (fun e x h => by obtain ⟨pc, kd⟩ := e; simp only at h; subst h; rfl)
    have h2 := Thread.countP_mono (X := X) (g := g) isVoteE (show k ≤ k + 1 by omega)
    simp only [vtc]
    omega
  rw [colls_eq]
  obtain ⟨site, x1, x2, x3⟩ := s
  cases site with
  | sh j =>
    have hj := (Thread.words hp hX hg hσ).2.2.2 j rfl
    have hsh : shc X g k = j.val := hj
    have := j.isLt
    omega
  | elect j => cases hei
  | init n => cases hei
  | fence => have h : Kind.shfl md a bb cc r o = .fenceMbarInit := hE; cases h
  | bar => have h : Kind.shfl md a bb cc r o = .bar 0 none .sync := hE; cases h
  | enter r => simp [Thread.exit] at hx

open TraceScan TraceSched in
/-- **A loader lane's row shuffle receives a 16-aligned word**: the source lane's operand of the
same collective (the schedule records it, `xlOp`) is its own low row-address word at the same
packet's `xl` site (`l0_inv`), or no operand at all (`0`). -/
theorem xl_recv_al (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {b : Bool} (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b) {k : Nat} {d : D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    {per : Per} {hv : Bool} {i : Fin 16} (hs : d.site = .xl per hv i)
    {pc : Nat} {md : ShflMode} {a : Value} {bb cc : Nat} {y : BitVec 64} {o : Bool}
    (he : X.get (g, k) = some ⟨pc, .shfl md a bb cc (.bits 32 y) o⟩) : 16 ∣ y.toNat := by
  have hI := Local.inputWords hp hX
  have hU : UsedK p X := fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he
  have hb0 : 0 < L.block := by rw [hp.block]; omega
  have hub : ∀ f, Kind.shfl md a bb cc (.bits 32 y) o ≠ .ub f := fun f h => by cases h
  obtain ⟨hF, hev⟩ := fits_at hp hX hI hU (hS b) hg hr hσ (hrb g hg k) he hub
  have hb : (bc d.site).isSome = true := by rw [hs]; cases per <;> rfl
  obtain ⟨hpos, hpk⟩ := lw_blk_pos hp hb hF
  obtain ⟨-, -, f3, ⟨-, f4⟩, -, -⟩ := (lfits_blk hb).mp hF
  have hpk' := ldPk_of (p := p) (L := L) f3
  have hlt := nc_lt f4 (by rw [hs]; cases per <;> simp [bc]) (by rw [hs]; cases hv <;> simp [inBlk])
  rw [hpk'] at hlt
  rw [hs] at hpos
  simp only [pktSh] at hpos
  have hn : colls X g k = shc X g k + vtc X g k := colls_eq X g k
  -- the source lane
  have hrecv := ((hrb g hg (k + 1)) k (by omega)).1 pc md a bb cc _ o he
  have hbl : L.block % 32 = 0 := by rw [hp.block]
  obtain ⟨hwh, -⟩ := Step.sameWarp_lane hbl hg
    (Step.shflSource_lt md (show laneOf L g < 32 from Nat.mod_lt _ (by decide)) bb cc)
  have hwh' : SameWarp L g (Thread.shflSrc L g md bb cc) := hwh
  generalize Thread.shflSrc L g md bb cc = h at hrecv hwh'
  clear hwh
  replace hwh := hwh'
  have hhg : h < L.threads := hwh.1.2.1
  have hcta : g / L.block = h / L.block := hwh.1.2.2
  have hrh : Role.ofWarp (Thread.warp L h) = .loader b := by
    have hw2 : Thread.warp L h = Thread.warp L g := hwh.2.symm
    rw [hw2]; exact hr
  obtain ⟨-, hcol⟩ := hS b h hhg hrh
  have htot : ldTotal p L h = ldTotal p L g := (ldColl_warp (p := p) (X := X) hwh).1.symm
  have hpkh : ldPk p L h = ldPk p L g := ldPk_cta hcta.symm
  set n := colls X g k with hnd
  have hnlt : n < ldTotal p L h := by
    rw [htot]; unfold ldTotal; simp only [hpk, ↓reduceIte]; omega
  have hcn := hcol n hnlt
  have hlc : ldColl p L X h n = .shfl (xlOp X h n) := by
    have e1 : ¬ (n < 3) := by omega
    have e2 : ¬ (n < 3 + passLen p (h / L.block) false) := by rw [← hcta]; omega
    have e3 : n - (3 + passLen p (h / L.block) false) < 32 * ldPk p L h := by
      rw [← hcta, hpkh]; omega
    simp only [ldColl, e1, e2, e3, ↓reduceIte]
  rw [hlc] at hcn
  have hop : S.op h n = xlOp X h n := by
    unfold col at hcn
    split at hcn
    · exact Coll.shfl.inj hcn
    · cases hcn
  rw [hop] at hrecv
  -- the source's operand
  by_cases hex : ∃ i pc md a b c r o, X.get (h, i) = some ⟨pc, .shfl md a b c r o⟩ ∧
      colls X h i = n
  swap
  · have : xlOp X h n = .bits 32 0 := by
      unfold xlOp
      split
      · exact absurd ‹_› hex
      · rfl
    rw [this] at hrecv
    simp only [Value.bits.injEq, true_and] at hrecv
    rw [hrecv]; simp
  obtain ⟨j', pc', md', a', b', c', r', o', he', hc'⟩ := hex
  rw [← hc', xlOp_eq he'] at hrecv
  have hub' : ∀ f, Kind.shfl md' a' b' c' r' o' ≠ .ub f := fun f h => by cases h
  rcases Thread.role_at hp hX htr he' hub' hrh with ⟨s', hs'⟩ | ⟨d', hd'⟩
  · have := cp_start_colls hp hX hhg (lw_warp_ne0 hrh) hs' he'
    omega
  obtain ⟨hF', hev'⟩ := fits_at hp hX hI hU (hS b) hhg hrh hd' (hrb h hhg j') he' hub'
  have hcta' : ctaW L h = Epilogue.ctaW L h := TraceSoft.cta_eq hp hhg false
  rcases ev_shfl_site hev' with hsc | hb'
  · exfalso
    obtain ⟨h0, hbs, -⟩ := scan_off hsc
    obtain ⟨hle, hFit, hnc, -, -⟩ := (lfits_off h0 hbs).mp hF'
    have hevE := evE_of hcta' hev' hsc
    obtain ⟨o2, n0, v0, hP, ho, hpos'⟩ := lw_scan_pos hp hFit hevE rfl
    rw [lw_lateS hsc] at hnc
    have hn' : colls X h j' = shc X h j' + vtc X h j' := colls_eq X h j'
    cases hL : Corr.eLate (toE d').site
    · rw [hL] at hP ho hnc
      obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP
      simp only [Bool.false_eq_true, ↓reduceIte] at hnc
      rw [hnc] at hpos'
      rw [← hcta] at ho
      omega
    · rw [hL] at hP ho hnc
      have h2 := NextLag.pl_start2 hp hP
      simp only [↓reduceIte] at hnc
      rw [← hcta] at h2
      rw [hpkh] at hnc
      omega
  · obtain ⟨hpos', -⟩ := lw_blk_pos hp hb' hF'
    rw [← hcta] at hpos'
    have hn' : colls X h j' = shc X h j' + vtc X h j' := colls_eq X h j'
    rcases d' with ⟨site', v', kk'⟩
    have hsite : ∃ per' hv' j, (site' = .xl per' hv' j ∨ site' = .xh per' hv' j) := by
      obtain ⟨c1, -, -⟩ := ev_counts hev'
      cases site' <;> simp_all [shAt, bc, sh, Execution.isShfl]
    obtain ⟨per', hv', j, hsj | hsj⟩ := hsite
    · subst hsj
      simp only [Ev, Kind.shfl.injEq] at hev'
      obtain ⟨_, _, -, rfl, -⟩ := hev'
      simp only [Value.bits.injEq, true_and] at hrecv
      rw [hrecv]
      exact l0_inv hp hX (hS b) hhg hrh (hrb h hhg) j' _
        (List.getElem?_eq_some_iff.mp he').1.le hd' rfl
    · exfalso
      subst hsj
      simp only [pktSh] at hpos'
      omega

/-- The loader states that hold a received low row-address word `x0`: the high row shuffles
and the row copies. -/
@[expose] def x0S (d : D) : Bool :=
  match d.site with
  | .xh .. | .cp .. => true
  | _ => false

/-- A loader step into a state holding `x0` keeps it, or is the low row shuffle, which receives
it. -/
theorem x0_step {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    (h' : x0S d' = true) :
    (x0S d = true ∧ d'.v.x0 = d.v.x0) ∨
      ((∃ per v i, d.site = .xl per v i) ∧
        ∃ pc md a bb cc o, e = ⟨pc, .shfl md a bb cc (.bits 32 d'.v.x0) o⟩) := by
  rcases d with ⟨s, v, kk⟩
  obtain ⟨pc, kind⟩ := e
  cases s
  all_goals simp only [succ, word32, scAt, D.mk', pgEnter, D.iteS, D.ite, pkStart, afterArrive,
    groupEnd, teNext, teElected, afterPrime, afterWarm, afterTail, warmEnd, steadyEnd, passStart,
    toExit, dwNext, scanExit, loopHead, afterTotal, afterTiles, withSetup] at hn
  all_goals (repeat' split at hn)
  all_goals simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn
  all_goals try subst hn
  all_goals first
    | (simp [x0S] at h'; done)
    | (exact .inl ⟨rfl, rfl⟩)
    | (exact .inr ⟨⟨_, _, _, rfl⟩, _, _, _, _, _, _, rfl⟩)

open TraceScan TraceSched in
/-- **A loader lane's received low row-address word is 16-aligned** at every followed state
that holds it (`xl_recv_al`). -/
theorem x0_inv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {b : Bool} (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b) :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
      x0S d = true → 16 ∣ d.v.x0.toNat := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b)
    (fun d _ => x0S d = true → 16 ∣ d.v.x0.toNat) ?_ ?_
  · intro k s e _ _ _
    show x0S (D.mk' .setmax {}) = true → _
    simp [x0S]
  · intro k d e d' hσ hP he hn h'
    rcases x0_step (w := wOf b) hn h' with ⟨h1, h2⟩ |
        ⟨⟨per, v, i, hs⟩, pc, md, a, bb, cc, o, rfl⟩
    · rw [h2]; exact hP h1
    · exact xl_recv_al hp hX htr hS hrb hg hr hσ hs he

/-- The row copies' column offsets are multiples of 16. -/
theorem cpCol_al (L : Launch) (g : Nat) (per : Per) (half : Bool) :
    Al 4 (ValuesLoader.cpCol L g per half) := by
  unfold ValuesLoader.cpCol
  split
  · exact al_and_right (by unfold Al; decide)
  · have h8 : Al 3 (andi (shl (tidW L g) 3) 56) := al_andi (by unfold Al; decide)
    have h8' := al_r32 (by decide) h8
    unfold Al at h8' ⊢
    have h2 : (i32 2).toNat = 2 := by decide
    unfold wideU2 mulWide
    simp only [show (some IType.u == some IType.s) = false by decide, Bool.false_eq_true,
      ↓reduceIte, BitVec.toNat_ofNat, h2]
    omega

/-- **A row copy's source is 16-aligned** when the row's low word is. -/
theorem cp_src_al {x0 x1 col : BitVec 64} (h0 : 16 ∣ x0.toNat) (hc : Al 4 col) (c : Fin 2) :
    (add64 (x0 ||| x1 <<< 32) col + BitVec.ofInt 64 (cpOff c)).toNat % 16 = 0 := by
  have hx0 : Al 4 x0 := by unfold Al; exact Nat.mod_eq_zero_of_dvd h0
  have hx1 : Al 4 (x1 <<< 32) := by
    unfold Al
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have : (16 : Nat) ∣ x1.toNat * 2 ^ 32 % 2 ^ 64 :=
      cp_dvd_tr ⟨2 ^ 60, by norm_num⟩ (Dvd.dvd.mul_left ⟨2 ^ 28, by norm_num⟩ _)
    exact Nat.mod_eq_zero_of_dvd this
  have hor := al_or hx0 hx1
  unfold Al at hor hc
  have hoff : (BitVec.ofInt 64 (cpOff c)).toNat % 16 = 0 := by
    unfold cpOff; split <;> decide
  simp only [add64, r64, cp_tr64, BitVec.toNat_add]
  omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

open TraceScan TraceSched TraceScanLd in
/-- **The loaders' row-copy sources are 16-aligned** (`LdCpSrc`): at a row copy the lane holds
the low row-address word its row shuffle received (`TraceScanLd.x0_inv`), the source lane's
16-aligned low word (`TraceScanLd.xl_recv_al`, `TraceScanLd.l0_inv`), and the column offsets
are multiples of 16. -/
theorem ldCpSrc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) : LdCpSrc p L X := by
  intro b g hg hw k d e he hσ per half i c hs
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hx := x0_inv hp hX htr hS hrb hg hw k d hk hσ (by rw [x0S, hs])
  exact cp_src_al hx (cpCol_al L g per half) c

open TraceScan TraceSched TraceScanLd in
/-- **The loader lanes' three obligations** (`RoleSafe`) with all their premises discharged
(`ldCpSrc`, `ldPgBase_of_body` with `TraceScanLd.body_at`, `ldReads`, `ldDiv`), for a schedule
that schedules the loader warps as `ldColl` and whose values every lane received. -/
theorem roleSafe_ld_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (b : Bool) :
    RoleSafe p L X (.loader b) :=
  roleSafe_ld hp hX (ldCpSrc hp hX htr hS hrb)
    (ldPgBase_of_body hp (fun b _ hg hw => body_at hp hX (hS b) hg hw) hrb)
    (ldReads hp hX hS hrb)
    (ldDiv hp hX (Local.inputWords hp hX)
      (fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he) hS hrb) b

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb

-- END kv cp

/-! # The Bias phases of warp 14 (`Agree.LdScanPrem3.ph`) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section

section PInvLe
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L} {b0 : Bool}
  {g : Nat}

/-- The body facts at every followed state without undefined behaviour before it. -/
theorem ls_bf (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0) {k : Nat} {d : D}
    (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b0, d⟩)))
    (hn : ls_NoUb X g k) (hrb : RecvBefore L X S g k) : BF (suR p L g) d := by
  intro hper
  have hF := ls_linv hp hX hS hg hr k d hk hσ hn hrb
  obtain ⟨per, hpe⟩ := Option.ne_none_iff_exists'.mp hper
  obtain ⟨hbc, -, -⟩ := perOf_bc hpe
  have hb : (bc d.site).isSome = true := by rw [hbc]; rfl
  obtain ⟨-, -, f3, ⟨r1, r2⟩, -, -⟩ := (lfits_blk hb).mp hF
  have h28 := r28_gt p L g (vRef p L g)
  rw [← f3] at h28
  rw [hbc] at r2
  refine ⟨f3, ?_⟩
  unfold RndOk
  rw [hpe]
  cases per
  · have h0 := rinv (p := p) (L := L) (X := X) (g := g) k d hk hσ (by
      rcases d with ⟨site, v, kk⟩
      simp only at hbc ⊢
      cases site <;> simp_all [pre1, bc, blkOf])
    rw [h0]; rfl
  · simp only [RoundsB, blkOf] at r2
    obtain ⟨r, h1, h2, h3, -⟩ := r2
    rw [h1, warmRounds_eq r1, r32_W' (by have := wRn_le d.v.su.r28; omega),
      r32_W' (by have := wRn_le d.v.su.r28; omega)]
    exact h3
  · simp only [RoundsB, blkOf] at r2
    obtain ⟨r, h1, h2, h3, -⟩ := r2
    have hs := sv_spec (addi d.v.su.r28 (-1))
    have hw : d.v.su.r31 = W (sv (addi d.v.su.r28 (-1))).toNat := by
      rw [r1]; exact word_of_sv (x := addi d.v.su.r28 (-1))
        (trunc32_lt (r32 d.v.su.r28 + i32 (-1))) (by omega)
    rw [h1, warmRounds_eq r1, hw]
    have h9 := wRn_le d.v.su.r28
    generalize wRn d.v.su.r28 = wr at h2 h9 ⊢
    generalize sv (addi d.v.su.r28 (-1)) = sw at h3 hs ⊢
    rw [r32_W' (by omega), r32_W' (by omega), r32_W' (by omega)]
    omega

/-- **The poll-count invariant** at every followed state without undefined behaviour before it
(the end of the trace included). -/
theorem ls_pinv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b0) (hrb : ∀ k, RecvBefore L X S g k) :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b0, d⟩)) →
      ls_NoUb X g k → ∃ na r, PosS (suR p L g) b0 d.site d.v na r ∧
        ∀ q : Pp, pollRound q.site.pc ((X.tr g).take k) = PF (suR p L g) b0 q d.site na := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b0)
    (fun d k => ls_NoUb X g k → ∃ na r, PosS (suR p L g) b0 d.site d.v na r ∧
        ∀ q : Pp, pollRound q.site.pc ((X.tr g).take k) = PF (suR p L g) b0 q d.site na) ?_ ?_
  · intro k s e hs he h1 _
    refine ⟨0, 0, ⟨nofun, rfl⟩, fun q => ?_⟩
    change pollRound _ _ = PF _ _ q .setmax 0
    rw [pf_zero]
    exact TraceStart.start_countP hp hX hg hs _ (fun j e _ h => okPoll_start h)
      (fun e x h => by obtain ⟨pc, kd⟩ := e; simp only at h; subst h; rfl)
  · intro k d e d' hσ hP he hn hnub
    change succ p L g (wOf b0) d e = some (some d') at hn
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hnub' : ls_NoUb X g k := fun j hj => hnub j (by omega)
    obtain ⟨na, r, hpos, hcnt⟩ := hP hnub'
    have hub := hnub k (by omega) e he
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hpc : e.pc = d.site.pc := PTX.Proof.fires_event_pc hf
    have hσ' : Frame.stateAt (Thread.ctl p L) X g (k + 1) =
        some (some (.inr ⟨.loader b0, d'⟩)) := by
      rw [Thread.step_role (R := Thread.roleCtl p L) hσ he]
      change (succ p L g (wOf b0) d e).map _ = _
      rw [hn]; rfl
    have hB := ls_bf hp hX hS hg hr hk.le hσ hnub' (hrb k)
    have hB' := ls_bf hp hX hS hg hr (by omega) hσ' hnub (hrb (k + 1))
    rcases d with ⟨s, v, kk⟩
    obtain ⟨na', r', hpos', hpf⟩ := pstep s v kk e d' na r hpos hB hB' hub hpc hn
    refine ⟨na', r', hpos', fun q => ?_⟩
    change ((X.tr g).take (k + 1)).countP (okPollAt _) = _
    rw [Thread.countP_succ he, hpf q]
    change pollRound _ _ + _ = _
    rw [hcnt q]
    rfl

end PInvLe

/-! ## Bias-empty polls by program counter -/

section Link
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The barrier offset of TMA group `t`'s wait. -/
@[expose] def ls_twOff (t : Fin 7) : Nat := [16, 336, 24, 344, 336, 344, 336].getD t.val 0

/-- **The object a loader wait polls**: TMA group `t`'s at `ls_twOff t`, otherwise one below
the K/V-empty ring's end. -/
theorem ls_poll_off (hp : Pre p L m) {s : Site} {v : V} {b W : Bool} {j A R : Nat}
    (hW : TraceLoader.Words b W s v j A R) (hs : isPollS s = true) :
    ∃ o, smLoc L g (waitWords L v s).1 0 = Tm.bar L (Iface.cta L g) o ∧
      ((∃ t, s = .tw t ∧ o = ls_twOff t) ∨ (o < 80 ∧ ∀ t, s ≠ .tw t)) := by
  have hph := hW.2.2.1
  cases s <;> simp only [isPollS, reduceCtorEq] at hs
  case tw t =>
    refine ⟨ls_twOff t, ?_, .inl ⟨t, rfl, rfl⟩⟩
    fin_cases t <;> simp only [waitWords] <;>
      exact TraceLoader.smLoc_addi hp _ (by decide)
  case dq =>
    exact ⟨24, TraceLoader.smLoc_addi hp _ (by decide), .inr ⟨by decide, nofun⟩⟩
  case slot per h =>
    cases per <;> cases h
    · exact ⟨56, TraceLoader.smLoc_addi hp _ (by decide), .inr ⟨by decide, nofun⟩⟩
    · exact ⟨64, TraceLoader.smLoc_addi hp _ (by decide), .inr ⟨by decide, nofun⟩⟩
    all_goals simp only [TraceLoader.ph, TraceLoader.blkPh] at hph
    all_goals obtain ⟨⟨hsl, -⟩, -⟩ := hph
    · refine ⟨56 + 8 * (j % 3), ?_, .inr ⟨by omega, nofun⟩⟩
      show smLoc L g (addi (add32 (sbW L) (shl v.slot 3)) 56) 0 = _
      rw [hsl]; exact TraceLoader.smLoc_empty hp j
    · refine ⟨56 + 8 * ((j + 1) % 3), ?_, .inr ⟨by omega, nofun⟩⟩
      show smLoc L g (addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56) 0 = _
      rw [hsl, TraceLoader.nslot_mod]; exact TraceLoader.smLoc_empty hp (j + 1)
    · refine ⟨56 + 8 * (j % 3), ?_, .inr ⟨by omega, nofun⟩⟩
      show smLoc L g (addi (add32 (sbW L) (shl v.slot 3)) 56) 0 = _
      rw [hsl]; exact TraceLoader.smLoc_empty hp j
    · refine ⟨56 + 8 * ((j + 1) % 3), ?_, .inr ⟨by omega, nofun⟩⟩
      show smLoc L g (addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56) 0 = _
      rw [hsl, TraceLoader.nslot_mod]; exact TraceLoader.smLoc_empty hp (j + 1)
  case dw i =>
    simp only [TraceLoader.ph] at hph
    obtain ⟨hsl, -⟩ := hph
    fin_cases i
    · refine ⟨56 + 8 * (A % 3), ?_, .inr ⟨by omega, nofun⟩⟩
      show smLoc L g (emptyAt L v.slot) 0 = _
      rw [hsl]; exact TraceLoader.emptyAt_loc hp A
    · refine ⟨56 + 8 * ((A + 1) % 3), ?_, .inr ⟨by omega, nofun⟩⟩
      show smLoc L g (emptyAt L (nslot v.slot)) 0 = _
      rw [hsl, TraceLoader.nslot_mod]; exact TraceLoader.emptyAt_loc hp (A + 1)
    · refine ⟨56 + 8 * ((A + 1 + 1) % 3), ?_, .inr ⟨by omega, nofun⟩⟩
      show smLoc L g (emptyAt L (nslot (nslot v.slot))) 0 = _
      rw [hsl, TraceLoader.nslot_mod, TraceLoader.nslot_mod]
      exact TraceLoader.emptyAt_loc hp (A + 1 + 1)

/-- The successful polls at stage `st`'s Bias-empty waits (groups 1, 4, 6 and 3, 5). -/
@[expose] def ls_bpc (st : Fin 2) (es : List Event) : Nat :=
  if st.val = 0 then pollRound 704 es + pollRound 1146 es + pollRound 1361 es
  else pollRound 756 es + pollRound 1175 es

/-- A poll site's program counter is a TMA group's only at its waits. -/
theorem ls_pc_off {s : Site} (hs : isPollS s = true) (h : ∀ t, s ≠ .tw t) (x : Nat)
    (hx : x = 704 ∨ x = 1146 ∨ x = 1361 ∨ x = 756 ∨ x = 1175) : s.pc ≠ x := by
  cases s <;> simp only [isPollS, reduceCtorEq] at hs
  case tw t => exact absurd rfl (h t)
  case slot per v => cases per <;> cases v <;> simp [Site.pc, slotPc, pk] <;> omega
  case dw i => fin_cases i <;> simp [Site.pc] <;> omega
  case dq => simp [Site.pc]; omega

/-- **One event's Bias-empty polls are its polls at the stage's waits.** -/
theorem ls_ev_bias (hp : Pre p L m) {w : Nat} {d : D} {e : Event} {b W : Bool} {j A R : Nat}
    (hW : TraceLoader.Words b W d.site d.v j A R) (hE : Ev p L g w d e)
    (hpc : e.pc = d.site.pc) (st : Fin 2) :
    (if okPoll (Iface.Mb.loc L (Iface.cta L g) (.biasEmpty st)) e then 1 else 0) =
      (if st.val = 0 then
        (if okPollAt 704 e then 1 else 0) + (if okPollAt 1146 e then 1 else 0) +
          (if okPollAt 1361 e then 1 else 0)
      else (if okPollAt 756 e then 1 else 0) + (if okPollAt 1175 e then 1 else 0)) := by
  obtain ⟨pc, kd⟩ := e
  simp only at hpc
  subst hpc
  cases kd
  case wait ml par ok acq sc =>
    cases ok
    · fin_cases st <;> simp [sourceWaitSuccess, okPollAt]
    obtain ⟨hs, hml, -⟩ := ev_wait hE rfl
    obtain ⟨o, ho, hc⟩ := ls_poll_off (g := g) hp hW hs
    subst hml
    rw [ho]
    rcases hc with ⟨t, hst, rfl⟩ | ⟨ho8, hnt⟩
    · rw [hst]
      fin_cases t <;> fin_cases st <;>
        simp [sourceWaitSuccess, okPollAt, Site.pc, twPc, ls_twOff, Iface.Mb.loc, Iface.Mb.off]
    · have h1 := ls_pc_off hs hnt
      have hne : ∀ st' : Fin 2, Tm.bar L (Iface.cta L g) o ≠
          Iface.Mb.loc L (Iface.cta L g) (.biasEmpty st') := fun st' h => by
        simp only [Iface.Mb.loc, Iface.Mb.off, Tm.bar, Loc.mk.injEq] at h
        omega
      have e1 := h1 704 (by omega)
      have e2 := h1 1146 (by omega)
      have e3 := h1 1361 (by omega)
      have e4 := h1 756 (by omega)
      have e5 := h1 1175 (by omega)
      have h0 := hne st
      fin_cases st <;> simp_all [sourceWaitSuccess, okPollAt]
  all_goals fin_cases st <;> simp [sourceWaitSuccess, okPollAt]

/-- **A loader lane's Bias-empty polls are its polls at the stage's waits.** -/
theorem ls_link (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) {b0 : Bool} (st : Fin 2) :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b0, d⟩)) →
      ls_NoUb X g k →
      Iface.polls L X g k (.biasEmpty st) = ls_bpc st ((X.tr g).take k) := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b0)
    (fun d k => ls_NoUb X g k →
      Iface.polls L X g k (.biasEmpty st) = ls_bpc st ((X.tr g).take k)) ?_ ?_
  · intro k s e hs he h1 _
    obtain ⟨j, A, R, t6, -, hC, -, -⟩ :=
      TraceLoader.led_entry (b := b0) (W := false) hp hX hg hs
    rw [(hC.1 (.biasEmpty st)).1]
    have hz : ∀ x, pollRound x ((X.tr g).take (k + 1)) = 0 := fun x =>
      TraceStart.start_countP hp hX hg hs _ (fun j e _ h => okPoll_start h)
        (fun e x h => by obtain ⟨pc, kd⟩ := e; simp only at h; subst h; rfl)
    simp only [ls_bpc, hz]
    fin_cases st <;> simp [TraceLoader.FP, TraceLoader.snap, TraceLoader.prog, TraceLoader.ph]
  · intro k d e d' hσ hP he _ hnub
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hnub' : ls_NoUb X g k := fun j hj => hnub j (by omega)
    have h0 := hP hnub'
    have hub := hnub k (by omega) e he
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hpc : e.pc = d.site.pc := PTX.Proof.fires_event_pc hf
    have hE := Loader.shape hp hinv hat hc hf
    obtain ⟨j, A, R, t6, hW, -⟩ := TraceLoader.led_le hp hX hg hσ hk.le hnub'
    have h1 := ls_ev_bias hp hW hE hpc st
    simp only [Iface.polls, okPolls, Iface.pre] at h0 ⊢
    rw [Thread.countP_succ he, h0]
    simp only [ls_bpc, pollRound] at h1 ⊢
    rw [Thread.countP_succ he, Thread.countP_succ he, Thread.countP_succ he,
      Thread.countP_succ he, Thread.countP_succ he]
    fin_cases st <;> simp only [↓reduceIte, one_ne_zero] at h1 ⊢ <;> omega

end Link

/-! ## The tile's Bias rounds -/

section Tile
open PTX.Kernels.TmlFa4Fwd.Proof.Agree PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
variable {p : Params} {L : Launch} {m : Mem0} {y : Nat}

theorem ls_sv_sub {a n : Nat} (ha : a < 2 ^ 30) (hn : n < 2 ^ 30) :
    sv (sub32 (W a) (W n)) = (a : Int) - n := by
  have h := sv_spec (sub32 (W a) (W n))
  have h2 := t_sub32 (W a) (W n)
  rw [t_W (by omega), t_W (by omega)] at h2
  rw [h2] at h
  omega

theorem ls_r29_eq (g : Nat) (v : Loader.V) : (Loader.setup p L g v).r29 =
    sub32 (min32 (Correction.ceil128 v.ukw) (Correction.ceil128 (addi (add32
      (add32 (shl v.co.row 8) v.ukw) (sub32 v.sc.c0 v.sc.c1)) 128)))
      (Loader.setup p L g v).r28 := by
  simp only [Loader.setup, Correction.ceil128]

/-- **The loader's tile words**: the block word is the tile's block count and the tail group's
word `r29` is stage 0's key blocks less it. -/
theorem ls_tile_words (hp : Pre p L m) (hy : y < L.threads) {t : Iface.Tile}
    (hT : Thread.tileMap p L (y / L.block) = some t) :
    sv (suR p L y).r28 = t.n ∧
    sv (suR p L y).r29 = (stageBlocks (p.kLength t.batch) (p.qLength t.batch) t.row 0 : Int) -
      t.n ∧
    stageBlocks (p.kLength t.batch) (p.qLength t.batch) t.row 1 = t.n ∧
    t.n ≤ stageBlocks (p.kLength t.batch) (p.qLength t.batch) t.row 0 + 1 ∧
    stageBlocks (p.kLength t.batch) (p.qLength t.batch) t.row 0 ≤ t.n := by
  have h28 := ld_blocks hp hy hT
  obtain ⟨hrow, hch, hl, hb, hn, hr⟩ := epi_row hp hy hT
  obtain ⟨hu, hc0, hc1⟩ := chosen_words hp hb hch
  have hQ := hp.qLength_fits hb
  obtain ⟨-, hqk, hk31⟩ := hp.lengths t.batch hb
  have hrowL : shl (Loader.coords p L y (TraceScanLd.schedRef p (y / L.block))).row 8 =
      W t.row := by
    have hcta : Loader.ctaW L y = Epilogue.ctaW L y := Corr.cta_eq hp hy
    have hco : (Loader.coords p L y (TraceScanLd.schedRef p (y / L.block))).row =
        add32 (chosenD p (y / L.block) (endR p (y / L.block) false)
          (balv p (y / L.block) false (endR p (y / L.block) false))).nt (not32 (fdiv
          (Epilogue.coords p L y (chosenD p (y / L.block) (endR p (y / L.block) false)
            (balv p (y / L.block) false (endR p (y / L.block) false)))).n2
          (Epilogue.coords p L y (chosenD p (y / L.block) (endR p (y / L.block) false)
            (balv p (y / L.block) false (endR p (y / L.block) false)))).d2)) := by
      simp only [Loader.coords, Epilogue.coords, TraceScanLd.schedRef, chosenD, hcta]
    rw [hco]
    exact hrow
  have hn31 : t.n < 2 ^ 30 := by rw [hn]; simp only [Thread.tileBlocks]; omega
  have hB : (suR p L y).r28 = W t.n := by
    have hx : ((suR p L y).r28).toNat < 2 ^ 32 := by
      show (TraceScanLd.ldB p L y).toNat < 2 ^ 32
      unfold TraceScanLd.ldB Loader.setup
      simp only [min32]
      split <;> exact r32_toNat_lt _
    have := word_of_sv hx (by
      show 0 ≤ sv (TraceScanLd.ldB p L y)
      have : sv (TraceScanLd.ldB p L y) = t.n := h28
      omega)
    rw [this]
    show W (sv (TraceScanLd.ldB p L y)).toNat = _
    have : sv (TraceScanLd.ldB p L y) = t.n := h28
    rw [this]; rfl
  have hm : min32 (Correction.ceil128 (W (p.kLength t.batch))) (Correction.ceil128 (addi (add32
      (add32 (W t.row) (W (p.kLength t.batch))) (sub32 (W (p.qOffset t.batch))
        (W (p.qOffset (t.batch + 1))))) 128)) = W (min ((p.kLength t.batch + 127) / 128)
      ((p.kLength t.batch + t.row - p.qLength t.batch + 128 + 127) / 128)) := by
    rw [arg_W' hp hb (by omega), show (128 : Int) = ((128 : Nat) : Int) from rfl,
      addi_W (by norm_num) (by omega), Corr.ceil128_W (by omega), Corr.ceil128_W (by omega),
      min32_W (by omega) (by omega)]
  have h29 : (suR p L y).r29 = sub32 (W (min ((p.kLength t.batch + 127) / 128)
      ((p.kLength t.batch + t.row - p.qLength t.batch + 128 + 127) / 128))) (suR p L y).r28 := by
    have e1 : (TraceScanLd.vRef p L y).ukw = W (p.kLength t.batch) := hu
    have e2 : (TraceScanLd.vRef p L y).sc.c0 = W (p.qOffset t.batch) := hc0
    have e3 : (TraceScanLd.vRef p L y).sc.c1 = W (p.qOffset (t.batch + 1)) := hc1
    have e4 : shl (TraceScanLd.vRef p L y).co.row 8 = W t.row := hrowL
    rw [ls_r29_eq, e1, e2, e3, e4, hm]
  rw [hB] at h29
  refine ⟨by rw [hB]; exact toSigned_W (by omega), ?_, ?_, ?_, ?_⟩
  · rw [h29, ls_sv_sub (by omega) hn31]
    simp only [stageBlocks]
    omega
  all_goals simp only [stageBlocks]; rw [hn]; simp only [Thread.tileBlocks]; omega

/-- The tile's stage-0 key blocks. -/
abbrev ls_sb0 (p : Params) (t : Iface.Tile) : Nat :=
  stageBlocks (p.kLength t.batch) (p.qLength t.batch) t.row 0

theorem ls_wrn_arith {n : Nat} (h : 1 ≤ n) :
    (min (max ((n : Int) - 1) 0) 9).toNat = min n 10 - 1 := by
  rw [min_def, max_def, Nat.min_def]
  split_ifs <;> omega

theorem ls_wRv {su : Loader.Setup} (h : su.r31 = addi su.r28 (-1)) :
    wRv su = W (wRn su.r28) :=
  warmRounds_eq (v := ({ su := su } : Loader.V)) h

/-- **The loader's warm-round and tail-group words** of a CTA with tile `t`. -/
theorem ls_tile_rounds (hp : Pre p L m) (hy : y < L.threads) {t : Iface.Tile}
    (hT : Thread.tileMap p L (y / L.block) = some t) :
    wRN (suR p L y) = min t.n 10 - 1 ∧ nW (suR p L y) = wRN (suR p L y) ∧
      (c6 (suR p L y) = true ↔ 10 < t.n ∧ ls_sb0 p t + 1 = t.n) ∧
      (isW (suR p L y) = true ↔ 2 ≤ t.n) := by
  obtain ⟨h28, h29, -, -, -⟩ := ls_tile_words hp hy hT
  have hn1 := tile_n_pos hp hT
  have hn31 : t.n < 2 ^ 30 := by
    obtain ⟨-, -, -, hb, hn, -⟩ := epi_row hp hy hT
    obtain ⟨-, -, hk31⟩ := hp.lengths t.batch hb
    rw [hn]; simp only [Thread.tileBlocks]; omega
  have hw : wRv (suR p L y) = W (wRn (suR p L y).r28) :=
    ls_wRv (setup_r31 _)
  have hwr : wRn (suR p L y).r28 = min t.n 10 - 1 := by
    have h1 : sv (addi (suR p L y).r28 (-1)) = (t.n : Int) - 1 := by
      rw [sv_addi_neg1 _ (by rw [h28]; omega), h28]
    unfold wRn
    rw [h1]
    exact ls_wrn_arith hn1
  have hW' : wRN (suR p L y) = min t.n 10 - 1 := by
    show (r32 (wRv (suR p L y))).toNat = _
    rw [hw, lp_r32_W' (by have := wRn_le (suR p L y).r28; omega), hwr]
  have hisW : isW (suR p L y) = true ↔ 2 ≤ t.n := by
    have e := scmpi_lt_s (suR p L y).r28 (n := 2) (by norm_num) (by norm_num)
    simp only [isW, e, h28, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  refine ⟨hW', ?_, ?_, hisW⟩
  · unfold nW
    split
    · rfl
    · rename_i h
      rw [hW']
      have : ¬ 2 ≤ t.n := fun h' => h (hisW.2 h')
      omega
  · have e1 := scmpi_gt_s (suR p L y).r28 (n := 10) (by norm_num) (by norm_num)
    have e2 := scmpi_lt_s (suR p L y).r29 (n := 0) (by norm_num) (by norm_num)
    simp only [c6, e1, e2, h28, h29, Bool.and_eq_true, decide_eq_true_eq]
    have := (ls_tile_words hp hy hT).2.2.2
    simp only [ls_sb0]
    omega

/-- **The Bias rounds of a softmax lane** of stage `st` of a CTA with tile `t`. -/
theorem ls_bias (hp : Pre p L m) (hy : y < L.threads) {t : Iface.Tile}
    (hT : Thread.tileMap p L (y / L.block) = some t) {st g : Nat}
    (hg : lb_SL L (y / L.block) st g) :
    biasRounds p L g t =
      min t.n 10 - 1 + (if st = 0 ∧ 10 < t.n ∧ ls_sb0 p t + 1 = t.n then 1 else 0) := by
  obtain ⟨-, -, h1, h2, h3⟩ := ls_tile_words hp hy hT
  have hn1 := tile_n_pos hp hT
  obtain ⟨-, hs, -, hst⟩ := hg
  have hstg := stg_eq (L := L) (g := g) hs
  have hsb : sbOf p L g t = stageBlocks (p.kLength t.batch) (p.qLength t.batch) t.row st := by
    unfold sbOf
    rw [hstg]
    simp only [Iface.softStage] at hst
    unfold Iface.IsSoft at hs
    congr 1
    split_ifs with h <;> simp at h <;> omega
  unfold biasRounds plainW
  rw [hsb]
  have hst2 : st < 2 := by unfold Iface.IsSoft at hs; simp only [Iface.softStage] at hst; omega
  rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl
  · simp only [ls_sb0, Nat.min_def, true_and]
    split_ifs <;> omega
  · rw [h1]
    simp only [Nat.min_def, one_ne_zero, false_and, ↓reduceIte]
    split_ifs <;> omega

end Tile

/-! ## The phases -/

section Phases
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {su : Setup} {s : Site} {v : V} {kk : Fin 2} {na r R j A nc : Nat} {t6 : Bool}

/-- The Bias-group progress of a phase. -/
abbrev ls_P (s : Site) (R : Nat) (t6 : Bool) (A : Nat) : Fin 7 → Nat :=
  TraceLoader.prog false (TraceLoader.ph s) R t6 A

theorem ls_W_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [W, BitVec.toNat_ofNat] at this
  omega

/-- **The descriptor of a K/V-loop site**: its half `h`, its packets into the block `e`, and
the closed forms the phases read off it. -/
theorem ls_desc {per : Per} (hper : perOf s = some per) :
    ∃ h e, TraceLoader.ph s = TraceLoader.blkPh per h ∧
      (e = bt h ∨ e = bt h + 1 ∨ (h = false ∧ e = 0)) ∧
      (∀ su b v na r, PosS su b s v na r → LoopP su b per h e v na r) ∧
      (∀ j A, (TraceLoader.kvPos s j A).2 + (if TraceLoader.isArr s then 1 else 0) =
        TraceLoader.pbase per j + inBlk s) ∧
      inR5 s = (decide (per = .warm) && h && decide (e = bt h)) ∧
      inR4 s = (decide (per = .warm) && h && decide (e = bt h)) ∧
      in6 s = false ∧ post6 s = decide (per = .steady) ∧ bc s = some (blkOf per) := by
  cases s <;> simp only [perOf, reduceCtorEq, Option.some.injEq] at hper
  all_goals subst hper
  case pgLd q it | pgSt q it | rwSt q it =>
    refine ⟨false, 0, rfl, .inr (.inr ⟨rfl, rfl⟩), fun _ _ _ _ _ h => h.2, ?_⟩
    cases q <;> simp [TraceLoader.kvPos, TraceLoader.isArr, inBlk, inR5, inR4, in6, post6,
      perOf, bc, blkOf]
  case slot q h =>
    refine ⟨h, bt h, rfl, .inl rfl, fun _ _ _ _ _ h => h.2, ?_⟩
    cases q <;> cases h <;> simp [TraceLoader.kvPos, TraceLoader.isArr, TraceLoader.pkt,
      inBlk, inR5, inR4, in6, post6, perOf, bc, blkOf]
  case arrive q h =>
    refine ⟨h, bt h + 1, rfl, .inr (.inl rfl), fun _ _ _ _ _ h => h.2, ?_⟩
    cases q <;> cases h <;> simp [TraceLoader.kvPos, TraceLoader.isArr, TraceLoader.pkt,
      inBlk, inR5, inR4, in6, post6, perOf, bc, blkOf]
  case commit q h =>
    refine ⟨h, bt h + 1, rfl, .inr (.inl rfl), fun _ _ _ _ _ h => h.2, ?_⟩
    cases q <;> cases h <;> simp [TraceLoader.kvPos, TraceLoader.isArr, TraceLoader.pkt,
      inBlk, inR5, inR4, in6, post6, perOf, bc, blkOf]
  case cp q h _ _ =>
    refine ⟨h, bt h + 1, rfl, .inr (.inl rfl), fun _ _ _ _ _ h => h.2, ?_⟩
    cases q <;> cases h <;> simp [TraceLoader.kvPos, TraceLoader.isArr, TraceLoader.pkt,
      inBlk, inR5, inR4, in6, post6, perOf, bc, blkOf]
  all_goals
    rename_i q h _
    refine ⟨h, bt h + 1, rfl, .inr (.inl rfl), fun _ _ _ _ _ h => h.2, ?_⟩
    cases q <;> cases h <;> simp [TraceLoader.kvPos, TraceLoader.isArr, TraceLoader.pkt,
      inBlk, inR5, inR4, in6, post6, perOf, bc, blkOf]

/-- **The warm block's arithmetic**: the round's Bias-empty polls of stage 1 fix `R`. -/
theorem ls_warm_core {h : Bool} {e na r R j nc ib A w : Nat} {t6 : Bool}
    (he : e = bt h ∨ e = bt h + 1 ∨ (h = false ∧ e = 0))
    (hna : na = 2 + 2 * r + e) (hr : r < w) (hkv : nc = j + ib) (hnc : nc = 2 + 2 * r + ib)
    (E1 : TraceLoader.pollsOf (TraceLoader.prog false (TraceLoader.blkPh .warm h) R t6 A 3) +
      TraceLoader.pollsOf (TraceLoader.prog false (TraceLoader.blkPh .warm h) R t6 A 5) =
      1 + (cls .warm true na w + bt (h && decide (e = bt h)))) :
    j = 2 * R + 2 ∧ R + 1 ≤ w := by
  have p3 : TraceLoader.prog false (TraceLoader.blkPh .warm h) R t6 A 3 = 7 := by
    cases h <;> rfl
  have p5 : TraceLoader.prog false (TraceLoader.blkPh .warm h) R t6 A 5 = 7 * R + 7 * bt h := by
    cases h <;> simp [TraceLoader.prog, TraceLoader.blkPh, TraceLoader.late4]
  rw [p3, p5] at E1
  simp only [TraceLoader.pollsOf, cls, ↓reduceIte] at E1
  have hmin : min na (2 + 2 * w) = na := Nat.min_eq_left (by
    rcases he with he | he | ⟨-, he⟩ <;> cases h <;> (try simp only [bt_true, bt_false] at he) <;>
      omega)
  rw [hmin] at E1
  cases h <;> rcases he with he | he | ⟨he1, he⟩ <;>
    (try simp only [bt_true, bt_false] at he) <;> (try cases he1) <;> subst he <;>
    simp at E1 <;> exact ⟨by omega, by omega⟩

/-- **Past the warm rounds**: stage 1's Bias-empty polls fix `R`, stage 0's fix `t6`. -/
theorem ls_post_core {na R w : Nat} {t6 c : Bool} {P : Fin 7 → Nat}
    (hP : ∀ t, P t = TraceLoader.late4 (7 * R) (7 * R) (if t6 then 7 else 0) t)
    (hna : 2 + 2 * w ≤ na)
    (E1 : TraceLoader.pollsOf (P 3) + TraceLoader.pollsOf (P 5) = 1 + (cls .warm true na w + 0))
    (E0 : TraceLoader.pollsOf (P 1) + TraceLoader.pollsOf (P 4) + TraceLoader.pollsOf (P 6) =
      1 + (cls .warm true na w + 0) + (0 + bt c)) :
    R = w ∧ t6 = c := by
  have p1 : P 1 = 7 := by rw [hP]; rfl
  have p3 : P 3 = 7 := by rw [hP]; rfl
  have p4 : P 4 = 7 * R := by rw [hP]; rfl
  have p5 : P 5 = 7 * R := by rw [hP]; rfl
  have p6 : P 6 = if t6 then 7 else 0 := by rw [hP]; rfl
  have hc : cls .warm true na w = w := by
    simp only [cls, ↓reduceIte, Nat.min_eq_right hna]; omega
  rw [p3, p5, hc] at E1
  rw [p1, p4, p6, hc] at E0
  simp only [TraceLoader.pollsOf] at E1 E0
  cases t6 <;> cases c <;> simp only [bt, Bool.false_eq_true, ↓reduceIte] at E0 <;>
    first | (exact ⟨by omega, rfl⟩) | (exfalso; omega)

/-- **The descriptor of a TMA-group site** of group `t`, `σ` steps in. -/
theorem ls_gdesc {t : Fin 7} {σ : Nat} (hph : TraceLoader.ph s = .grp t σ) :
    (∀ su b v na r, PosS su b s v na r → ∃ z, GrpP su t z v na r) ∧
      (∀ j A, (TraceLoader.kvPos s j A).2 + (if TraceLoader.isArr s then 1 else 0) =
        if t.val < 4 then 1 else if t.val < 6 then j + 1 else j) ∧
      inR5 s = decide (t.val = 5 ∧ σ ≠ 0) ∧
      bc s = some (if t.val < 4 then .prime else if t.val < 6 then .warm else .tma6) ∧
      inBlk s = (if t.val < 6 then 1 else 0) ∧ σ ≤ 6 := by
  cases s <;> simp only [TraceLoader.ph, reduceCtorEq] at hph
  all_goals try (exfalso; revert hph; unfold TraceLoader.blkPh; split <;> simp)
  all_goals try (exfalso; revert hph; split <;> simp)
  case tw t' =>
    obtain ⟨rfl, rfl⟩ := TraceLoader.Ph.grp.inj hph
    refine ⟨fun _ _ _ _ _ h => ⟨false, h.2⟩, ?_⟩
    have := ‹Fin _›.isLt
    fin_cases t' <;> simp [TraceLoader.kvPos, TraceLoader.isArr, inR5, bc, inBlk]
  case te t' i =>
    obtain ⟨rfl, rfl⟩ := TraceLoader.Ph.grp.inj hph
    refine ⟨fun _ _ _ _ _ h => ⟨false, h.2⟩, ?_⟩
    have := ‹Fin _›.isLt
    fin_cases t' <;> simp [TraceLoader.kvPos, TraceLoader.isArr, inR5, bc, inBlk] <;> omega
  case ta t' =>
    obtain ⟨rfl, rfl⟩ := TraceLoader.Ph.grp.inj hph
    refine ⟨fun _ _ _ _ _ h => ⟨false, h.2⟩, ?_⟩
    have := ‹Fin _›.isLt
    fin_cases t' <;> simp [TraceLoader.kvPos, TraceLoader.isArr, inR5, bc, inBlk]
  case tc t' c =>
    obtain ⟨rfl, rfl⟩ := TraceLoader.Ph.grp.inj hph
    refine ⟨fun _ _ _ _ _ h => ⟨_, h.2⟩, ?_⟩
    have := ‹Fin _›.isLt
    fin_cases t' <;> simp [TraceLoader.kvPos, TraceLoader.isArr, inR5, bc, inBlk] <;> omega

/-- **The descriptor of a second-pass site.** -/
theorem ls_ldesc (hph : TraceLoader.ph s = .late) :
    (∀ su b v na r, PosS su b s v na r → ∃ z, LateP su z v na) ∧
      inR4 s = false ∧ inR5 s = false ∧ in6 s = false ∧ post6 s = true ∧
      (∀ j A, (TraceLoader.kvPos s j A).2 + (if TraceLoader.isArr s then 1 else 0) = A) := by
  cases s <;> simp only [TraceLoader.ph, reduceCtorEq] at hph
  all_goals try (exfalso; revert hph; unfold TraceLoader.blkPh; split <;> simp)
  case word k | down k | total k | up k _ =>
    cases k <;> simp [scanLate] at hph <;>
      exact ⟨fun _ _ _ _ _ h => ⟨_, h.2⟩, by
        simp [inR4, inR5, in6, post6, scanLate, TraceLoader.kvPos, TraceLoader.isArr]⟩
  case vote l | pre l | tiles l =>
    cases l <;> simp at hph
    exact ⟨fun _ _ _ _ _ h => ⟨_, h.2⟩, by
      simp [inR4, inR5, in6, post6, TraceLoader.kvPos, TraceLoader.isArr]⟩

/-- **The descriptor of a drain site.** -/
theorem ls_ddesc {i : Nat} (hph : TraceLoader.ph s = .drain i) :
    (∀ su b v na r, PosS su b s v na r → DrainP su v na) ∧
      inR4 s = false ∧ inR5 s = false ∧ in6 s = false ∧ post6 s = true ∧
      (∀ j A, (TraceLoader.kvPos s j A).2 + (if TraceLoader.isArr s then 1 else 0) = A) ∧
      s ≠ .setmax ∧ bc s = none ∧ (toE ⟨s, v, kk⟩).site = .exit (decide (v.qp = i32 0)) ∧
      lateS ⟨s, v, kk⟩ = decide (v.qp = i32 0) := by
  cases s <;> simp only [TraceLoader.ph, reduceCtorEq] at hph
  all_goals try (exfalso; revert hph; unfold TraceLoader.blkPh; split <;> simp)
  all_goals try (exfalso; revert hph; split <;> simp)
  all_goals simp [PosS, inR4, inR5, in6, post6, TraceLoader.kvPos, TraceLoader.isArr, bc, toE,
    siteE, lateS]

end Phases

/-! ## The phases' Bias facts -/

section Cases
open PTX.Kernels.TmlFa4Fwd.Proof.Loader PTX.Kernels.TmlFa4Fwd.Proof.Agree
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
variable {p : Params} {L : Launch} {g c : Nat} {tt : Iface.Tile} {su : Setup} {s : Site}
  {v : V} {kk : Fin 2} {na r R j A nc ns nv n sb0 : Nat} {t6 : Bool}

theorem ls_ldPk_ge2 (p : Params) (L : Launch) (g : Nat) : 2 ≤ ldPk p L g := by
  unfold ldPk; split <;> omega

/-- The tile facts the phases read. -/
structure ls_TF (p : Params) (L : Launch) (c : Nat) (tt : Iface.Tile) (su : Setup)
    (n sb0 : Nat) : Prop where
  wR : wRN su = min n 10 - 1
  w : wRn su.r28 = wRN su
  nW : nW su = wRN su
  c6 : c6 su = true ↔ 10 < n ∧ sb0 + 1 = n
  bias : ∀ st g, lb_SL L c st g →
    biasRounds p L g tt = min n 10 - 1 + if st = 0 ∧ 10 < n ∧ sb0 + 1 = n then 1 else 0

theorem ls_twc3 (h : 2 ≤ na) : twc su 3 s na = 1 := by simp [twc, h]

theorem ls_twc5 : twc su 5 s na = cls .warm true na (nW su) + bt (inR5 s) := rfl

theorem ls_twc4 : twc su 4 s na = cls .warm true na (nW su) + bt (inR4 s) := rfl

theorem ls_twc6 : twc su 6 s na = bt (in6 s) + bt (c6 su && post6 s && decide (2 ≤ na)) := rfl

theorem ls_twc1 (h : 2 ≤ na) : twc su 1 s na = 1 := by simp [twc, h]

/-- **A warm block's Bias facts.** -/
theorem ls_case_warm (T : ls_TF p L c tt su n sb0) (hper : perOf s = some .warm)
    (hpos : PosS su false s v na r) (hF : LFits p L g ⟨s, v, kk⟩ ns nv nc)
    (hco : nc = (TraceLoader.kvPos s j A).2 + (if TraceLoader.isArr s then 1 else 0))
    (E1 : TraceLoader.pollsOf (ls_P s R t6 A 3) + TraceLoader.pollsOf (ls_P s R t6 A 5) =
      twc su 3 s na + twc su 5 s na) :
    LdBiasPh p L c tt (TraceLoader.ph s) j R t6 := by
  obtain ⟨h, e, hph, he, hL, hkv, h5, -, -, -, hbc⟩ := ls_desc hper
  have hb : (bc s).isSome = true := by rw [hbc]; rfl
  obtain ⟨-, -, -, ⟨-, hRB⟩, -, -⟩ := (lfits_blk hb).mp hF
  rw [hbc] at hRB
  simp only [RoundsB, blkOf] at hRB
  obtain ⟨r', hrnd', h2, hr', hnc⟩ := hRB
  obtain ⟨hsu, hna, hR, -, -⟩ := hL su false v na r hpos
  obtain ⟨hrnd, hr31, -⟩ := hR (fun h => by cases h)
  simp only [blk] at hna
  rw [hsu, T.w] at hr'
  rw [hrnd] at hrnd'
  have h9 := (wRv_W su).2
  obtain rfl := ls_W_inj (by omega) (by omega) hrnd'
  have hna2 : 2 ≤ na := by omega
  rw [ls_twc3 hna2] at E1
  rw [ls_twc5, T.nW, h5] at E1
  simp only [decide_true, Bool.true_and] at E1
  rw [hkv j A] at hco
  simp only [TraceLoader.pbase] at hco
  simp only [ls_P, hph] at E1
  obtain ⟨hj, hR1⟩ := ls_warm_core he hna hr' hco hnc E1
  rw [hph]
  have key : ∀ st g, lb_SL L c st g → R + 1 ≤ biasRounds p L g tt := by
    intro st g hg
    rw [T.bias st g hg]
    have := T.wR
    omega
  cases h <;> exact ⟨hj, key⟩

/-- **Past the warm rounds** at a site with the post-warm flags: `R` and `t6` are the tile's. -/
theorem ls_case_post (T : ls_TF p L c tt su n sb0)
    (hP : ∀ t, ls_P s R t6 A t = TraceLoader.late4 (7 * R) (7 * R) (if t6 then 7 else 0) t)
    (hna : 2 + 2 * nW su ≤ na) (h4 : inR4 s = false) (h5 : inR5 s = false)
    (h6 : in6 s = false) (hp6 : post6 s = true)
    (E1 : TraceLoader.pollsOf (ls_P s R t6 A 3) + TraceLoader.pollsOf (ls_P s R t6 A 5) =
      twc su 3 s na + twc su 5 s na)
    (E0 : TraceLoader.pollsOf (ls_P s R t6 A 1) + TraceLoader.pollsOf (ls_P s R t6 A 4) +
      TraceLoader.pollsOf (ls_P s R t6 A 6) = twc su 1 s na + twc su 4 s na + twc su 6 s na) :
    (∀ g, lb_SL L c 1 g → biasRounds p L g tt = R) ∧
      (∀ g, lb_SL L c 0 g → biasRounds p L g tt = R + if t6 then 1 else 0) := by
  have hna2 : 2 ≤ na := by omega
  rw [ls_twc3 hna2, ls_twc5, h5] at E1
  rw [ls_twc1 hna2, ls_twc4, ls_twc6, h4, h6, hp6] at E0
  simp only [bt_false, Bool.and_true, decide_eq_true hna2] at E0
  obtain ⟨hR, ht⟩ := ls_post_core (c := c6 su) hP hna E1 (by simpa using E0)
  rw [T.nW] at hR
  subst hR ht
  have hw := T.wR
  constructor
  · intro g hg
    rw [T.bias 1 g hg]
    simp only [one_ne_zero, false_and, ↓reduceIte]
    omega
  · intro g hg
    rw [T.bias 0 g hg]
    by_cases hc : 10 < n ∧ sb0 + 1 = n
    · have := T.c6.2 hc
      simp only [hc, this, and_self, ↓reduceIte]
      omega
    · have : c6 su = false := by
        cases h : c6 su
        · rfl
        · exact absurd (T.c6.1 h) hc
      simp only [hc, this, Bool.false_eq_true, ↓reduceIte, and_false]
      omega

/-- **A steady block's Bias facts.** -/
theorem ls_case_steady (T : ls_TF p L c tt su n sb0) (hper : perOf s = some .steady)
    (hpos : PosS su false s v na r)
    (E1 : TraceLoader.pollsOf (ls_P s R t6 A 3) + TraceLoader.pollsOf (ls_P s R t6 A 5) =
      twc su 3 s na + twc su 5 s na)
    (E0 : TraceLoader.pollsOf (ls_P s R t6 A 1) + TraceLoader.pollsOf (ls_P s R t6 A 4) +
      TraceLoader.pollsOf (ls_P s R t6 A 6) = twc su 1 s na + twc su 4 s na + twc su 6 s na) :
    LdBiasPh p L c tt (TraceLoader.ph s) j R t6 := by
  obtain ⟨h, e, hph, -, hL, -, h5, h4, h6, hp6, -⟩ := ls_desc hper
  obtain ⟨-, hna, -⟩ := hL su false v na r hpos
  simp only [blk] at hna
  have hP : ∀ t, ls_P s R t6 A t =
      TraceLoader.late4 (7 * R) (7 * R) (if t6 then 7 else 0) t := by
    intro t; simp only [ls_P, hph]; cases h <;> rfl
  obtain ⟨H1, H0⟩ := ls_case_post T hP (by omega) (by simp [h4]) (by simp [h5]) h6
    (by simp [hp6]) E1 E0
  rw [hph]
  have hs : TraceLoader.blkPh .steady h = .steady := by cases h <;> rfl
  rw [hs]
  refine ⟨H1, fun g hg => ?_⟩
  have := H0 g hg
  cases t6 <;> simp only [Bool.false_eq_true, ↓reduceIte] at this
  · exact ⟨by omega, (fun h => by cases h), (fun _ h => by omega)⟩
  · exact ⟨by omega, (fun _ => by omega), (fun h => by cases h)⟩

/-- **A second-pass state's Bias facts.** -/
theorem ls_case_late (T : ls_TF p L c tt su n sb0) (hph : TraceLoader.ph s = .late)
    (hpos : PosS su false s v na r)
    (E1 : TraceLoader.pollsOf (ls_P s R t6 A 3) + TraceLoader.pollsOf (ls_P s R t6 A 5) =
      twc su 3 s na + twc su 5 s na)
    (E0 : TraceLoader.pollsOf (ls_P s R t6 A 1) + TraceLoader.pollsOf (ls_P s R t6 A 4) +
      TraceLoader.pollsOf (ls_P s R t6 A 6) = twc su 1 s na + twc su 4 s na + twc su 6 s na) :
    LdBiasPh p L c tt (TraceLoader.ph s) j R t6 := by
  obtain ⟨hL, h4, h5, h6, hp6, -⟩ := ls_ldesc hph
  obtain ⟨z, hna, -⟩ := hL su false v na r hpos
  have hP : ∀ t, ls_P s R t6 A t =
      TraceLoader.late4 (7 * R) (7 * R) (if t6 then 7 else 0) t := by
    intro t; simp only [ls_P, hph]; rfl
  have hA : 2 + 2 * nW su ≤ na := by rw [hna]; simp only [Atot]; omega
  rw [hph]
  exact ls_case_post T hP hA h4 h5 h6 hp6 E1 E0

/-- **A drain state's Bias facts** (of a CTA that picked a tile). -/
theorem ls_case_drain {m : Mem0} (hp : Pre p L m) (T : ls_TF p L c tt su n sb0) {i : Nat}
    (hph : TraceLoader.ph s = .drain i) (hpos : PosS su false s v na r)
    (hF : LFits p L g ⟨s, v, kk⟩ ns nv nc) (hpk : picks p (g / L.block) = true)
    (hco : nc = (TraceLoader.kvPos s j A).2 + (if TraceLoader.isArr s then 1 else 0))
    (E1 : TraceLoader.pollsOf (ls_P s R t6 A 3) + TraceLoader.pollsOf (ls_P s R t6 A 5) =
      twc su 3 s na + twc su 5 s na)
    (E0 : TraceLoader.pollsOf (ls_P s R t6 A 1) + TraceLoader.pollsOf (ls_P s R t6 A 4) +
      TraceLoader.pollsOf (ls_P s R t6 A 6) = twc su 1 s na + twc su 4 s na + twc su 6 s na) :
    LdBiasPh p L c tt (TraceLoader.ph s) j R t6 := by
  obtain ⟨hL, h4, h5, h6, hp6, hkv, h0, hbc, hE, hl⟩ := ls_ddesc (v := v) (kk := kk) hph
  obtain ⟨-, hFit, hnc, -⟩ := (lfits_off h0 (by rw [hbc]; rfl)).mp hF
  have hq := exit_picks hp hFit hE
  rw [hpk] at hq
  have hq0 : v.qp = i32 0 := by simpa using hq.symm
  rw [hl, ← hq] at hnc
  simp only [↓reduceIte] at hnc
  rw [hkv] at hco
  have hA : A ≠ 0 := by
    have := ls_ldPk_ge2 p L g
    omega
  obtain ⟨hD, -, -, -⟩ := hL su false v na r hpos
  have hna := hD (by rw [hq0]; rfl)
  have hP : ∀ t, ls_P s R t6 A t =
      TraceLoader.late4 (7 * R) (7 * R) (if t6 then 7 else 0) t := by
    intro t; simp only [ls_P, hph, TraceLoader.prog, hA, ↓reduceIte, Bool.false_eq_true]
  have hA2 : 2 + 2 * nW su ≤ na := by rw [hna]; simp only [Atot]; omega
  rw [hph]
  exact ls_case_post T hP hA2 h4 h5 h6 hp6 E1 E0

/-- **A TMA-group state's Bias facts.** -/
theorem ls_case_grp (T : ls_TF p L c tt su n sb0) {t : Fin 7} {σ : Nat}
    (hph : TraceLoader.ph s = .grp t σ) (hpos : PosS su false s v na r)
    (hF : LFits p L g ⟨s, v, kk⟩ ns nv nc)
    (hco : nc = (TraceLoader.kvPos s j A).2 + (if TraceLoader.isArr s then 1 else 0))
    (E1 : TraceLoader.pollsOf (ls_P s R t6 A 3) + TraceLoader.pollsOf (ls_P s R t6 A 5) =
      twc su 3 s na + twc su 5 s na) :
    LdBiasPh p L c tt (TraceLoader.ph s) j R t6 := by
  obtain ⟨hG, hkv, h5, hbc, hib, hσ⟩ := ls_gdesc hph
  rw [hph]
  by_cases ht4 : t.val < 4
  · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
  obtain ⟨z, hsu, -, h45, h6⟩ := hG su false v na r hpos
  have hb : (bc s).isSome = true := by rw [hbc]; split_ifs <;> rfl
  obtain ⟨-, -, -, ⟨-, hRB⟩, -, -⟩ := (lfits_blk hb).mp hF
  rw [hkv] at hco
  have h9 := (wRv_W su).2
  have hP3 : ls_P s R t6 A 3 = 7 := by
    simp only [ls_P, hph, TraceLoader.prog, ht4, ↓reduceIte, Bool.false_eq_true]
    split_ifs <;> rfl
  rw [hP3] at E1
  by_cases ht6 : t.val = 6
  · obtain ⟨hna, -, -, hc6⟩ := h6 ht6
    rw [hbc, hib] at hRB
    simp only [ht6, ↓reduceIte, show ¬ (6 < 6) from by omega, RoundsB] at hRB
    obtain ⟨-, -, hnc⟩ := hRB
    rw [hsu, T.w] at hnc
    simp only [ht6, Nat.reduceLT, ↓reduceIte] at hco
    have hP5 : ls_P s R t6 A 5 = 7 * R := by
      simp only [ls_P, hph, TraceLoader.prog, ↓reduceIte, Bool.false_eq_true, ht6,
        TraceLoader.late4]
      rfl
    rw [hP5, ls_twc3 (by omega), ls_twc5, h5, T.nW] at E1
    simp only [ht6, show ¬ (6 = 5) from by omega, false_and, decide_false, bt_false] at E1
    simp only [TraceLoader.pollsOf, cls, ↓reduceIte, hna, T.nW, Nat.min_self] at E1
    have hR : R = wRN su := by omega
    obtain ⟨hn10, hsb⟩ := T.c6.1 hc6
    have hw := T.wR
    refine ⟨fun _ => by omega, fun h => absurd h (by omega), fun _ => ⟨fun g hg => ?_,
      fun g hg => ?_⟩⟩
    · rw [T.bias 0 g hg]; simp only [hn10, hsb, and_self, ↓reduceIte]; omega
    · rw [T.bias 1 g hg]; simp only [one_ne_zero, false_and, ↓reduceIte]; omega
  · have h45' : t.val = 4 ∨ t.val = 5 := by omega
    obtain ⟨hna, hrn, hrnd, -, -, -, -⟩ := h45 h45'
    rw [hbc, hib] at hRB
    simp only [ht4, ↓reduceIte, show (t : Nat) < 6 from by omega, RoundsB] at hRB
    obtain ⟨r', hrnd', -, hr', hnc⟩ := hRB
    rw [hrnd] at hrnd'
    rw [hsu, T.w] at hr'
    rw [T.nW] at hrn
    obtain rfl := ls_W_inj (by omega) (by omega) hrnd'
    simp only [ht4, ↓reduceIte, show (t : Nat) < 6 from by omega] at hco
    rw [ls_twc3 (by omega), ls_twc5, T.nW] at E1
    have hc : cls .warm true na (wRN su) = r := by
      simp only [cls, ↓reduceIte, hna, Nat.min_def]; split_ifs <;> omega
    rw [hc] at E1
    have hR : R = r := by
      rcases h45' with h4 | h5'
      · have hP5 : ls_P s R t6 A 5 = 7 * R := by
          simp only [ls_P, hph, TraceLoader.prog, ↓reduceIte, Bool.false_eq_true, h4,
            TraceLoader.late4]
          rfl
        rw [hP5] at E1
        simp only [h5, h4, show ¬ ((4 : Nat) = 5) from by omega, false_and, decide_false,
          bt_false, TraceLoader.pollsOf] at E1
        omega
      · have hP5 : ls_P s R t6 A 5 = 7 * R + σ := by
          simp only [ls_P, hph, TraceLoader.prog, ↓reduceIte, Bool.false_eq_true, h5',
            TraceLoader.late4]
          rfl
        rw [hP5] at E1
        simp only [h5, h5', true_and, TraceLoader.pollsOf] at E1
        by_cases hs0 : σ = 0
        · simp [hs0, bt] at E1; omega
        · simp [hs0, bt] at E1; omega
    subst hR
    have hw := T.wR
    refine ⟨fun _ => by omega, fun _ st g hg => ?_, fun h => absurd h (by omega)⟩
    rw [T.bias st g hg]
    omega

/-- The phases off the K/V loop's sites. -/
theorem ls_ph_none (h : perOf s = none) :
    TraceLoader.ph s = .sched ∨ TraceLoader.ph s = .late ∨
      (∃ t σ, TraceLoader.ph s = .grp t σ) ∨ ∃ i, TraceLoader.ph s = .drain i := by
  cases s <;> simp only [perOf, reduceCtorEq] at h
  all_goals first
    | (simp only [TraceLoader.ph]; split <;> simp)
    | simp [TraceLoader.ph]

end Cases

/-! ## `LdScanPrem3.ph` -/

section Main
open PTX.Kernels.TmlFa4Fwd.Proof.Loader PTX.Kernels.TmlFa4Fwd.Proof.Agree
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L}

/-- **`LdScanPrem3.ph`**: at a warp-14 state without undefined behaviour before it, with any
ledger witness, the phase's Bias facts hold for the CTA's tile. -/
theorem ls_ph (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g k, RecvBefore L X S g k) :
    ∀ {y k : Nat} {d : Loader.D} {j A R : Nat} {t6 : Bool} {t : Iface.Tile},
      y < L.threads → Iface.warp L y = 14 → k ≤ (X.tr y).length →
      (∀ i < k, ∀ e, X.get (y, i) = some e → ∀ f, e.kind ≠ .ub f) →
      Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.loader false, d⟩)) →
      TraceLoader.Words false (TraceLoader.Won L X y) d.site d.v j A R →
      TraceLoader.Counts L X y k (TraceLoader.Won L X y)
        (TraceLoader.snap false (TraceLoader.Won L X y) d.site j A R t6) →
      Thread.tileMap p L (y / L.block) = some t →
      LdBiasPh p L (y / L.block) t (TraceLoader.ph d.site) j R t6 := by
  intro y k d j A R t6 t hy _ hk hn hσ _ hC hT
  have hr : Role.ofWarp (Thread.warp L y) = .loader false := (Thread.no_stub hp hX hy hσ).symm
  have hF := ls_linv hp hX (hS false) hy hr k d hk hσ hn (hrb y k)
  obtain ⟨na, r, hpos, hpf⟩ := ls_pinv hp hX (hS false) hy hr (hrb y) k d hk hσ hn
  have hL1 := ls_link hp hX hy 1 k d hk hσ hn
  have hL0 := ls_link hp hX hy 0 k d hk hσ hn
  obtain ⟨hwR, hnW, hc6, -⟩ := ls_tile_rounds hp hy hT
  have T : ls_TF p L (y / L.block) t (suR p L y) t.n (ls_sb0 p t) :=
    { wR := hwR
      w := by
        rw [hwR]
        obtain ⟨h28, -⟩ := ls_tile_words hp hy hT
        have := sv_addi_neg1 (suR p L y).r28 (by rw [h28]; omega)
        have h1 : sv (addi (suR p L y).r28 (-1)) = (t.n : Int) - 1 := by rw [this, h28]
        unfold wRn; rw [h1]; exact ls_wrn_arith (tile_n_pos hp hT)
      nW := hnW
      c6 := hc6
      bias := fun st g hg => ls_bias hp hy hT hg }
  have hco : cmc X y k = (TraceLoader.kvPos d.site j A).2 +
      (if TraceLoader.isArr d.site then 1 else 0) := by
    have h2 : cmc X y k = TraceLoader.acoms X y k := rfl
    rw [h2, hC.2.2.1]; rfl
  have E1 : TraceLoader.pollsOf (ls_P d.site R t6 A 3) +
      TraceLoader.pollsOf (ls_P d.site R t6 A 5) =
      twc (suR p L y) 3 d.site na + twc (suR p L y) 5 d.site na := by
    have h1 := (hC.1 (.biasEmpty 1)).1
    rw [hL1] at h1
    have q3 := hpf (.tw 3)
    have q5 := hpf (.tw 5)
    simp only [ls_bpc, Pp.site, Site.pc, twPc, PF, Bool.false_eq_true, ↓reduceIte] at h1 q3 q5
    simp only [TraceLoader.FP, TraceLoader.snap] at h1
    simp only [ls_P]
    norm_num at h1 q3 q5
    omega
  have E0 : TraceLoader.pollsOf (ls_P d.site R t6 A 1) +
      TraceLoader.pollsOf (ls_P d.site R t6 A 4) + TraceLoader.pollsOf (ls_P d.site R t6 A 6) =
      twc (suR p L y) 1 d.site na + twc (suR p L y) 4 d.site na +
        twc (suR p L y) 6 d.site na := by
    have h1 := (hC.1 (.biasEmpty 0)).1
    rw [hL0] at h1
    have q1 := hpf (.tw 1)
    have q4 := hpf (.tw 4)
    have q6 := hpf (.tw 6)
    simp only [ls_bpc, Pp.site, Site.pc, twPc, PF, Bool.false_eq_true, ↓reduceIte] at h1 q1 q4 q6
    simp only [TraceLoader.FP, TraceLoader.snap] at h1
    simp only [ls_P]
    norm_num at h1 q1 q4 q6
    omega
  rcases d with ⟨s, v, kk⟩
  rcases hpo : perOf s with _ | per
  · rcases ls_ph_none hpo with h | h | ⟨tg, σ, h⟩ | ⟨i, h⟩
    · rw [h]; exact trivial
    · exact ls_case_late T h hpos E1 E0
    · exact ls_case_grp T h hpos hF hco E1
    · have hc : y / L.block < L.grid := by
        have hth : y < L.grid * L.block := hy
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
      exact ls_case_drain hp T h hpos hF ((picks_iff hp hc).2 ⟨t, hT⟩) hco E1 E0
  · cases per
    · obtain ⟨h, -, hph, -⟩ := ls_desc hpo
      rw [hph]; cases h <;> exact trivial
    · exact ls_case_warm T hpo hpos hF hco E1
    · exact ls_case_steady T hpo hpos E1 E0

end Main

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

/-! ## The Bias boxes and the Bias reads (`LdValues.bias_box`, `Values.BiasReadsG`) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section

section BiasBox
open PTX.Kernels.TmlFa4Fwd.Proof.Loader PTX.Kernels.TmlFa4Fwd.Proof.Iface

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- `biasCol` as a function of the words it reads. -/
@[expose] def bb_col (r29 rnd wr : BitVec 64) (tg : Fin 7) (c : Fin 2) : BitVec 64 :=
  let o : Int := 64 * c.val
  if tg.val = 1 then sub32 (i32 (1152 + o)) (shl (max32 r29 (i32 0)) 7)
  else if tg.val = 3 then i32 (1152 + o)
  else if tg.val = 4 then
    add32 (shl (r32 (shru r29 31) - add32 (max32 r29 (i32 0)) rnd) 7)
      (i32 (if c.val = 0 then 1024 else 1088))
  else if tg.val = 5 then sub32 (i32 (1024 + o)) (shl rnd 7)
  else sub32 (i32 (1152 + o)) (shl wr 7)

theorem bb_col_eq (v : V) (tg : Fin 7) (c : Fin 2) :
    biasCol v tg c = bb_col v.su.r29 v.rnd (warmRounds v) tg c := rfl

/-- The signed value of a column word. -/
abbrev bb_s (x : BitVec 64) : Int := (BitVec.ofNat 32 (truncBits 32 x).toNat).toInt

/-- The gap word of a tile (`-1`: stage 0 has a block fewer). -/
abbrev bb_z (s : Bool) : BitVec 64 := if s then i32 (-1) else i32 0

theorem bb_tab : ∀ (s : Bool) (c : Fin 2) (r : Fin 10),
    bb_s (bb_col (bb_z s) 0 0 1 c) = 1152 + 64 * (c.val : Int) ∧
    bb_s (bb_col (bb_z s) 0 0 3 c) = 1152 + 64 * (c.val : Int) ∧
    bb_s (bb_col (bb_z s) (W r.val) 0 4 c) =
      1152 + 64 * (c.val : Int) - 128 * ((r.val : Int) + 1) + (if s then 128 else 0) ∧
    bb_s (bb_col (bb_z s) (W r.val) 0 5 c) = 1152 + 64 * (c.val : Int) - 128 * ((r.val : Int) + 1) ∧
    bb_s (bb_col (bb_z s) 0 (W r.val) 6 c) = 1152 + 64 * (c.val : Int) - 128 * (r.val : Int) := by
  decide +kernel


/-- Stage 0's key blocks of tile `t` (`SoftRounds.stageBlocks` of stage 0). -/
abbrev bb_sb0 (p : Params) (t : Iface.Tile) : Nat :=
  min ((p.kLength t.batch + 127) / 128)
    ((t.row + p.kLength t.batch - p.qLength t.batch + 255) / 128)

/-- **The loader's block words of a CTA with tile `t`**: `r28 = t.n` and the gap word `r29` is
`-1` exactly when stage 0 has a block fewer (`Tile.short`). -/
theorem ld_r29 (hp : Pre p L m) (hg : g < L.threads) {t : Iface.Tile}
    (ht : Thread.tileMap p L (g / L.block) = some t) :
    (setup p L g (vRef p L g)).r28 = W t.n ∧
      (setup p L g (vRef p L g)).r29 = bb_z (t.short p) := by
  obtain ⟨hrow, hch, hl, hb, hn, hr⟩ := Agree.epi_row hp hg ht
  obtain ⟨hu, hc0, hc1⟩ := Agree.chosen_words hp hb hch
  have hQ := hp.qLength_fits hb
  obtain ⟨hq01, hqk, hk31⟩ := hp.lengths t.batch hb
  have hrowL : shl (coords p L g (schedRef p (g / L.block))).row 8 = W t.row := by
    have hcta : ctaW L g = Epilogue.ctaW L g := Corr.cta_eq hp hg
    have hco : (coords p L g (schedRef p (g / L.block))).row =
        add32 (chosenD p (g / L.block) (endR p (g / L.block) false)
          (balv p (g / L.block) false (endR p (g / L.block) false))).nt (not32 (fdiv
          (Epilogue.coords p L g (chosenD p (g / L.block) (endR p (g / L.block) false)
            (balv p (g / L.block) false (endR p (g / L.block) false)))).n2
          (Epilogue.coords p L g (chosenD p (g / L.block) (endR p (g / L.block) false)
            (balv p (g / L.block) false (endR p (g / L.block) false)))).d2)) := by
      simp only [coords, Epilogue.coords, schedRef, chosenD, hcta]
    rw [hco]
    exact hrow
  have e1 : (vRef p L g).ukw = W (p.kLength t.batch) := hu
  have e2 : (vRef p L g).sc.c0 = W (p.qOffset t.batch) := hc0
  have e3 : (vRef p L g).sc.c1 = W (p.qOffset (t.batch + 1)) := hc1
  have e4 : shl (vRef p L g).co.row 8 = W t.row := hrowL
  have harg := Agree.arg_W' hp hb (r := t.row) (by omega)
  have hn31 : t.n < 2 ^ 31 := by rw [hn]; simp only [Thread.tileBlocks]; omega
  have h28 : (setup p L g (vRef p L g)).r28 = W t.n := by
    unfold setup
    dsimp only
    rw [e1, e2, e3, e4]
    show min32 (Correction.ceil128 (W (p.kLength t.batch))) (Correction.ceil128 (addi (add32
      (add32 (W t.row) (W (p.kLength t.batch))) (sub32 (W (p.qOffset t.batch))
        (W (p.qOffset (t.batch + 1))))) 256)) = _
    refine Agree.blocks_arith hp hb hl hn hr ?_
    rw [harg, show (256 : Int) = ((256 : Nat) : Int) from rfl, addi_W (by norm_num) (by omega)]
    exact congrArg W (by omega)
  refine ⟨h28, ?_⟩
  have h0 : min32 (Correction.ceil128 (W (p.kLength t.batch))) (Correction.ceil128 (addi (add32
      (add32 (W t.row) (W (p.kLength t.batch))) (sub32 (W (p.qOffset t.batch))
        (W (p.qOffset (t.batch + 1))))) 128)) = W (bb_sb0 p t) := by
    rw [harg, show (128 : Int) = ((128 : Nat) : Int) from rfl, addi_W (by norm_num) (by omega),
      Corr.ceil128_W (by omega), Corr.ceil128_W (by omega), min32_W (by omega) (by omega)]
    exact congrArg W (by simp only [bb_sb0]; omega)
  have hz : (setup p L g (vRef p L g)).r29 = sub32 (W (bb_sb0 p t)) (W t.n) := by
    rw [← h28, ← h0]
    unfold setup
    dsimp only
    rw [e1, e2, e3, e4]
    rfl
  rw [hz]
  have hs0 : t.n ≤ bb_sb0 p t + 1 ∧ bb_sb0 p t ≤ t.n := by
    rw [hn]; simp only [Thread.tileBlocks, bb_sb0]; omega
  unfold Iface.Tile.short bb_z
  by_cases hlt : bb_sb0 p t < t.n
  · have hs : bb_sb0 p t + 1 = t.n := by omega
    simp only [show decide (min ((p.kLength t.batch + 127) / 128)
      ((t.row + p.kLength t.batch - p.qLength t.batch + 255) / 128) < t.n) = true from
        decide_eq_true hlt, ↓reduceIte]
    rw [← hs]
    apply BitVec.eq_of_toNat_eq
    simp only [sub32, r32, i32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_sub,
      BitVec.toNat_ofInt]
    omega
  · have hs : bb_sb0 p t = t.n := by omega
    simp only [show decide (min ((p.kLength t.batch + 127) / 128)
      ((t.row + p.kLength t.batch - p.qLength t.batch + 255) / 128) < t.n) = false from
        decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
    rw [hs]
    apply BitVec.eq_of_toNat_eq
    simp only [sub32, r32, i32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_sub,
      BitVec.toNat_ofInt]
    omega

/-- The Bias group of a copy completing on Bias-full object `st`: groups 1, 4, 6 (stage 0) or
3, 5 (stage 1). -/
theorem bb_group (hp : Pre p L m) {tg : Fin 7} {st : Fin 2}
    (hmb : smLoc L g (tmaBarSpec L tg).1 (tmaBarSpec L tg).2 = (Mb.biasFull st).loc L (cta L g)) :
    (st.val = 0 ∧ (tg.val = 1 ∨ tg.val = 4 ∨ tg.val = 6)) ∨
      (st.val = 1 ∧ (tg.val = 3 ∨ tg.val = 5)) := by
  rcases tg with ⟨_ | _ | _ | _ | _ | _ | _ | n, htg⟩ <;> simp only [tmaBarSpec] at hmb
  · rw [TraceLoader.loc_sb' hp (.qFull 0) (o := 0) rfl] at hmb
    have := TraceMma.mb_loc_inj hmb; cases this
  · rw [TraceLoader.loc_addi' hp (.biasFull 0) (o := 320) rfl] at hmb
    have := TraceMma.mb_loc_inj hmb; cases this; simp
  · rw [TraceLoader.loc_sb' hp (.qFull 1) (o := 8) rfl] at hmb
    have := TraceMma.mb_loc_inj hmb; cases this
  · rw [TraceLoader.loc_sb' hp (.biasFull 1) (o := 328) rfl] at hmb
    have := TraceMma.mb_loc_inj hmb; cases this; simp
  · rw [TraceLoader.loc_addi' hp (.biasFull 0) (o := 320) rfl] at hmb
    have := TraceMma.mb_loc_inj hmb; cases this; simp
  · rw [TraceLoader.loc_sb' hp (.biasFull 1) (o := 328) rfl] at hmb
    have := TraceMma.mb_loc_inj hmb; cases this; simp
  · rw [TraceLoader.loc_addi' hp (.biasFull 0) (o := 320) rfl] at hmb
    have := TraceMma.mb_loc_inj hmb; cases this; simp
  · omega

theorem bb_doff_chk : (List.finRange 7).all (fun tg => (List.finRange 2).all (fun c =>
    match kernel.code[tcPc tg c]? with
    | some ⟨none, .cpTensor false false 2535 doff _ _ _ _ none .tile _⟩ =>
      (!(tg.val == 1 || tg.val == 4 || tg.val == 6) || doff == 166912 + 16384 * (c.val : Int)) &&
      (!(tg.val == 3 || tg.val == 5) || doff == 199680 + 16384 * (c.val : Int))
    | _ => false)) = true := by kernel_rfl

/-- The instruction of a Bias TMA site: its destination offset is box `c` of the stage. -/
theorem bb_code {tg : Fin 7} {c : Fin 2} {st : Fin 2}
    (hgrp : (st.val = 0 ∧ (tg.val = 1 ∨ tg.val = 4 ∨ tg.val = 6)) ∨
      (st.val = 1 ∧ (tg.val = 3 ∨ tg.val = 5))) : ∃ mb moff hint,
    kernel.code[tcPc tg c]? = some ⟨none, .cpTensor false false 2535
      ((166912 + 32768 * st.val + 16384 * c.val : Nat) : Int)
      (.reg (cpTensorMapAt (tcPc tg c)))
      [.reg (cpTensorCoordAt (tcPc tg c) 0), .reg (cpTensorCoordAt (tcPc tg c) 1),
        .reg (cpTensorCoordAt (tcPc tg c) 2)] mb moff none .tile hint⟩ := by
  obtain ⟨doff, mb, moff, hint, hcode⟩ := ValuesLoader.tc_code_regs tg c
  have h := List.all_eq_true.mp (List.all_eq_true.mp bb_doff_chk tg (List.mem_finRange tg)) c
    (List.mem_finRange c)
  rw [hcode] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  refine ⟨mb, moff, hint, ?_⟩
  rw [hcode]
  have hc := c.isLt
  have hd : doff = ((166912 + 32768 * st.val + 16384 * c.val : Nat) : Int) := by
    rcases hgrp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h.1 with h3 | h3
      · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h3; omega
      · rw [h3, h1]; push_cast; ring
    · rcases h.2 with h3 | h3
      · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h3; omega
      · rw [h3, h1]; push_cast; ring
  rw [hd]

/-- **The box of a Bias copy**, from its instruction and registers. -/
theorem bb_site (hp : Pre p L m) {tg : Fin 7} {c : Fin 2} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {a : Nat} {sp : TensorCopy.Spec}
    {x0 x1 x2 : BitVec 64} {doff : Nat} {mb : Nat} {moff : Int} {hint : Option Opnd}
    (hcode : kernel.code[tcPc tg c]? = some ⟨none, .cpTensor false false 2535 (doff : Int)
      (.reg (cpTensorMapAt (tcPc tg c)))
      [.reg (cpTensorCoordAt (tcPc tg c) 0), .reg (cpTensorCoordAt (tcPc tg c) 1),
        .reg (cpTensorCoordAt (tcPc tg c) 2)] mb moff none .tile hint⟩)
    (hdoff : doff < 2 ^ 20)
    (hc : kernel.code[(Site.tc tg c).pc]? = some ins)
    (hf : Fires (Site.tc tg c).pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hk : e.kind = .tensorIssue a sp)
    (hmap : t.regs (cpTensorMapAt (tcPc tg c)) = some (tmap 11))
    (h0 : t.regs (cpTensorCoordAt (tcPc tg c) 0) = some (w32 x0))
    (h1 : t.regs (cpTensorCoordAt (tcPc tg c) 1) = some (w32 x1))
    (h2 : t.regs (cpTensorCoordAt (tcPc tg c) 2) = some (w32 x2))
    (hsb : t.regs 2535 = some (w32 (sbW L))) :
    a = p.biasMapAddress ∧ sp.toTensorBox = ⟨2, p.biasMap,
      ![bb_s x0, bb_s x1, bb_s x2], ⟨.shared, g / L.block, L.sharedBase + doff⟩, none⟩ := by
  have hi := Option.some.inj ((show kernel.code[(Site.tc tg c).pc]? = _ from hc).symm.trans hcode)
  subst hi
  have h := ValuesLoader.tensor_issue hf hk
  have hA := (ValuesLoader.copy_mapAddress (ValuesLoader.copy_map h))
  have ha : a = p.biasMapAddress :=
    ValuesLoader.mapAddress_param hp (b := ⟨2, p.biasMap⟩) (by simp) hmap hA.1
  subst ha
  obtain ⟨-, -, -, hq, -⟩ := hp.maps 11 p.biasMapAddress ⟨2, p.biasMap⟩ (by simp)
  have hd := Option.some.inj (hA.2.symm.trans hq)
  obtain ⟨dst, mbar, vs, hdst, -, hvs, horg, hsbase, hrows, -⟩ := ValuesLoader.copy_parts h
  refine ⟨rfl, ?_⟩
  rcases sp with ⟨⟨so, sd, sorg, ssb, srows⟩, smb, sca, sgr⟩
  simp only at hd horg hsbase hrows
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj hd
  cases eq_of_heq hd
  subst hsbase hrows
  simp only [List.mapM_cons, List.mapM_nil, readBits, readReg, h0, h1, h2, bind, Except.bind,
    pure, Except.pure] at hvs
  simp only [Except.ok.injEq] at hvs
  subst hvs
  simp only [sharedEffAddr, readReg, hsb, readBits, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hdst
  subst hdst horg
  simp only [TensorBox.mk.injEq, heq_eq_eq, true_and, and_true]
  have hs := hp.shared.2.1
  refine ⟨?_, ?_⟩
  · funext axis
    fin_cases axis <;> rfl
  · simp only [sbW, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
      Loc.mk.injEq, true_and]
    omega

theorem bb_s_w {N : Nat} (h : N < 2 ^ 31) : bb_s (BitVec.ofNat 64 N) = N :=
  ValuesLoader.toInt_w h


section FI
open TraceLoader in
theorem bb_fi (j A R : Nat) (t6 : Bool) (c : Fin 2) :
    FI true (snap false true (.tc 1 c) j A R t6) (.biasFull 0) = c.val ∧
    FI true (snap false true (.tc 3 c) j A R t6) (.biasFull 1) = c.val ∧
    FI true (snap false true (.tc 4 c) j A R t6) (.biasFull 0) = 2 + 2 * R + c.val ∧
    FI true (snap false true (.tc 5 c) j A R t6) (.biasFull 1) = 2 + 2 * R + c.val ∧
    FI true (snap false true (.tc 6 c) j A R t6) (.biasFull 0) = 2 + 2 * R + c.val := by
  fin_cases c <;>
    simp [FI, snap, ph, prog, issOf, wb, late4] <;> omega

open TraceLoader in
theorem bb_co (j A R : Nat) (t6 : Bool) (c : Fin 2) :
    (snap false true (.tc 4 c) j A R t6).co = j + 1 ∧
    (snap false true (.tc 5 c) j A R t6).co = j + 1 ∧
    (snap false true (.tc 6 c) j A R t6).co = j := by
  simp [snap, kvPos, isArr]
end FI

theorem bb_cols (r29 rnd wr : BitVec 64) (c : Fin 2) :
    bb_col r29 rnd wr 1 c = bb_col r29 0 0 1 c ∧ bb_col r29 rnd wr 3 c = bb_col r29 0 0 3 c ∧
    bb_col r29 rnd wr 4 c = bb_col r29 rnd 0 4 c ∧ bb_col r29 rnd wr 5 c = bb_col r29 rnd 0 5 c ∧
    bb_col r29 rnd wr 6 c = bb_col r29 0 wr 6 c := by
  simp [bb_col]

theorem bb_org (p : Params) (t : Tile) {st n R : Nat} {c : Fin 2} (h : n = 2 + 2 * R + c.val) :
    biasOrg p t st n = 1152 + 64 * (c.val : Int) - 128 * ((R : Int) + 1) +
      (if st = 0 ∧ t.short p = true then 128 else 0) := by
  have hc := c.isLt
  have h1 : n % 2 = c.val := by omega
  have h2 : n / 2 = R + 1 := by omega
  unfold biasOrg
  rw [h1, h2]
  push_cast
  simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, true_and]

/-- **The box of a Bias copy** (`Iface.LdValues.bias_box`): the `n`-th copy completing on Bias-full
object `st` (`n` = the issuing lane's earlier copies on it) is box `n % 2` of the stage's Bias
buffer, the Bias map's box at the column of round `n / 2` (`Iface.biasOrg`), the stage's first
query row and the tile's head. From the loader's ledger (`TraceLoader.led_at`: the copy's
ordinal), its loader-scan facts (`fits_at`: the round word; `lw_inv`: the tail group runs only
for a short stage 0), the Bias phases (`Agree.LdScanPrem3.ph`: a warm round's packet), the
block words of the tile (`ld_r29`) and the tile coordinates (`ValuesLoader.QRefs`). -/
theorem biasBox_ld (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) (hring : Iface.RingFacts L X)
    (hQ : ValuesLoader.QRefs p L X (Thread.tileMap p L)) {S : CollSched L}
    (hS : Follows L S (.loader false) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g k, RecvBefore L X S g k) (H3 : Agree.LdScanPrem3 p L X)
    {k : Nat} {e : Event} {a : Nat} {sp : TensorCopy.Spec} {st : Fin 2}
    (hg : g < L.threads) (he : Iface.At X g k e) (hk : e.kind = .tensorIssue a sp)
    (hm : sp.mbar = (Iface.Mb.biasFull st).loc L (Iface.cta L g)) (t : Iface.Tile)
    (hT : Thread.tileMap p L (Iface.cta L g) = some t) :
    a = p.biasMapAddress ∧ Iface.issues L X g k (.biasFull st) / 2 < t.n ∧
      sp.toTensorBox = ⟨2, p.biasMap,
        ![Iface.biasOrg p t st.val (Iface.issues L X g k (.biasFull st)),
        ((p.qOffset t.batch + t.row + 128 * st.val : Nat) : Int), ((t.head : Nat) : Int)],
      Iface.biasBoxLoc L (Iface.cta L g) st.val (Iface.issues L X g k (.biasFull st) % 2),
      none⟩ := by
  obtain ⟨tg, c, v, kk, tt, ins, o, hσ, hat, hc, hf, hE⟩ :=
    ValuesLoader.issue_at hp hX htr hring hg he hk
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intros; simp
  have hmb : sp.mbar = smLoc L g (tmaBarSpec L tg).1 (tmaBarSpec L tg).2 := by
    rcases hE with ⟨a', s', hk', hm'⟩ | ⟨f, hu⟩
    · rw [hk] at hk'
      simp only [Kind.tensorIssue.injEq] at hk'
      obtain ⟨rfl, rfl⟩ := hk'
      exact hm'
    · exact absurd hu (hub f)
  have hgrp := bb_group hp (hmb.symm.trans hm)
  have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  -- the ledger: the copy's ordinal
  obtain ⟨j, A, R, t6, hW, hC, -, -⟩ := TraceLoader.led_at hp hX hg hσ hlen
  have hWon : TraceLoader.Won L X g = true := hW.2.1 rfl
  have hn := (hC.1 (.biasFull st)).2.2.1
  have hco := hC.2.2.1
  have hw14 : Iface.warp L g = 14 := by
    obtain ⟨c0, -, hcp⟩ := hring.issue hg he hk
    cases c0 <;> simp_all [Mb.Copier]
  have hnub : ∀ i < k, ∀ e', X.get (g, i) = some e' → ∀ f, e'.kind ≠ .ub f :=
    fun i hi e' he' => Thread.not_last hX he' (by omega)
  have hT' : Thread.tileMap p L (g / L.block) = some t := hT
  have hph := H3.ph hg hw14 hlen.le hnub hσ hW hC hT'
  -- the loader scan: the reference words and the round
  have hr' : Role.ofWarp (Thread.warp L g) = .loader false := by
    change Role.ofWarp (Iface.warp L g) = _
    rw [hw14]; rfl
  have hU : UsedK p X := fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he
  obtain ⟨hF, -⟩ := fits_at hp hX (Local.inputWords hp hX) hU hS hg hr' hσ (hrb g k) he hub
  obtain ⟨-, -, hsu, ⟨h31, hR⟩, -, -⟩ := (lfits_blk (d := ⟨.tc tg c, v, kk⟩) rfl).mp hF
  have h29s := (ld_r29 hp hg hT').2
  have h29 : v.su.r29 = bb_z (t.short p) := by rw [hsu]; exact h29s
  have hcm : cmc X g k = TraceLoader.acoms X g k := rfl
  rw [hcm, hco] at hR
  have hwr := warmRounds_eq (v := v) h31
  have hw9 := wRn_le v.su.r28
  have hsv : sv v.su.r28 = t.n := by rw [hsu]; exact Agree.ld_blocks hp hg hT'
  have hnpos := Agree.tile_n_pos hp hT
  have hwn : (wRn v.su.r28 : Int) = min (max ((t.n : Int) - 1) 0) 9 := by
    unfold wRn; rw [sv_addi_neg1 _ (by omega), hsv]; omega
  -- the column and the box of the copy
  have hcol : bb_s (biasCol v tg c) = biasOrg p t st.val (issues L X g k (.biasFull st)) ∧
      issues L X g k (.biasFull st) % 2 = c.val ∧ issues L X g k (.biasFull st) / 2 < t.n := by
    have hc2 := c.isLt
    dsimp only at hn hco hR
    rw [hn, bb_col_eq, h29, hWon]
    obtain ⟨f1, f3, f4, f5, f6⟩ := bb_fi j A R t6 c
    obtain ⟨o4, o5, o6⟩ := bb_co j A R t6 c
    obtain ⟨k1, k3, k4, k5, k6⟩ := bb_cols (bb_z (t.short p)) v.rnd (warmRounds v) c
    rw [hWon] at hco hR
    rcases hgrp with ⟨hst, h | h | h⟩ | ⟨hst, h | h⟩ <;>
      (obtain rfl : st = _ := Fin.ext (show st.val = (⟨_, by decide⟩ : Fin 2).val from hst)) <;>
      (obtain rfl : tg = _ := Fin.ext (show tg.val = (⟨_, by decide⟩ : Fin 7).val from h))
    · rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, show (⟨1, _⟩ : Fin 7) = 1 from rfl, f1, k1,
        (bb_tab (t.short p) c 0).1]
      unfold biasOrg
      refine ⟨?_, Nat.mod_eq_of_lt hc2, by rw [Nat.div_eq_of_lt hc2]; exact hnpos⟩
      rw [Nat.mod_eq_of_lt hc2, Nat.div_eq_of_lt hc2]
      simp
    · -- group 4: warm round `R` of stage 0
      rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, show (⟨4, _⟩ : Fin 7) = 4 from rfl] at *
      have hj : j = 2 * R + 2 := by
        simp [TraceLoader.ph, Agree.LdBiasPh] at hph; exact hph.1
      simp only [RoundsB, bc, inBlk, o4] at hR
      obtain ⟨r, hr, -, hrw, hnc⟩ := hR
      norm_num at hnc
      have hrR : r = R := by omega
      subst hrR
      have hT := (bb_tab (t.short p) c ⟨r, by omega⟩).2.2.1
      simp only at hT
      rw [f4, k4, hr, hT, bb_org p t (st := ((0 : Fin 2) : Nat)) (R := r) rfl]
      refine ⟨by simp, by omega, by omega⟩
    · -- group 6: the tail group of a short stage 0
      rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, show (⟨6, _⟩ : Fin 7) = 6 from rfl] at *
      have hj : j = 2 * R + 2 := by
        simp [TraceLoader.ph, Agree.LdBiasPh] at hph; exact hph.1
      simp only [RoundsB, bc, inBlk, o6] at hR
      obtain ⟨hr, -, hnc⟩ := hR
      norm_num at hnc
      have hrR : wRn v.su.r28 = R := by omega
      have hb0 : 0 < L.block := by rw [hp.block]; omega
      have hO := (lw_inv hp hX hS hg hr' k _ hlen.le hσ hlen (hrb g k)).2.2 rfl
      unfold lw_cond at hO
      rw [(lw_su_eq hb0).2, h29s, (lw_su_eq hb0).1, ← hsu] at hO
      simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true] at hO
      have h10 : 10 < t.n := by
        have := hO.1
        rw [scmpi_gt_s _ (by decide) (by decide), hsv] at this
        simpa using this
      have hsh : t.short p = true := by
        cases hs : t.short p
        · rw [hs] at hO
          exact absurd hO.2 (by decide)
        · rfl
      rw [f6, k6, hwr]
      generalize wRn v.su.r28 = wn at hrR hw9 ⊢
      have hT := (bb_tab (t.short p) c ⟨wn, by omega⟩).2.2.2.2
      simp only at hT
      rw [hT, bb_org p t (st := ((0 : Fin 2) : Nat)) (R := R) rfl, hsh]
      refine ⟨by simp; omega, by omega, by omega⟩
    · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, show (⟨3, _⟩ : Fin 7) = 3 from rfl, f3, k3,
        (bb_tab (t.short p) c 0).2.1]
      unfold biasOrg
      refine ⟨?_, Nat.mod_eq_of_lt hc2, by rw [Nat.div_eq_of_lt hc2]; exact hnpos⟩
      rw [Nat.mod_eq_of_lt hc2, Nat.div_eq_of_lt hc2]
      simp
    · -- group 5: warm round `R` of stage 1
      rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, show (⟨5, _⟩ : Fin 7) = 5 from rfl] at *
      have hj : j = 2 * R + 2 := by
        simp [TraceLoader.ph, Agree.LdBiasPh] at hph; exact hph.1
      simp only [RoundsB, bc, inBlk, o5] at hR
      obtain ⟨r, hr, -, hrw, hnc⟩ := hR
      norm_num at hnc
      have hrR : r = R := by omega
      subst hrR
      have hT := (bb_tab (t.short p) c ⟨r, by omega⟩).2.2.2.1
      simp only at hT
      rw [f5, k5, hr, hT, bb_org p t (st := ((1 : Fin 2) : Nat)) (R := r) rfl]
      refine ⟨by simp, by omega, by omega⟩
  obtain ⟨hcol, hnc, hnt⟩ := hcol
  have h0' : tg.val ≠ 0 := by rcases hgrp with ⟨-, h | h | h⟩ | ⟨-, h | h⟩ <;> omega
  have h2' : tg.val ≠ 2 := by rcases hgrp with ⟨-, h | h | h⟩ | ⟨-, h | h⟩ <;> omega
  have hsb := ValuesLoader.sb_reg hat
  have hmapR := hat.2.2.2.2.2.2.2.1
  simp only [h0', h2', or_self, ↓reduceIte] at hmapR
  obtain ⟨x0, x1, x2⟩ := hat.2.2.2.2.2.2.2.2.1.2 h0' h2'
  obtain ⟨mb, moff, hint, hcode⟩ := bb_code (c := c) hgrp
  have hst := st.isLt
  have hc2 := c.isLt
  obtain ⟨ha, hbox⟩ := bb_site hp hcode (by omega) hc hf hk hmapR x0 x1 x2 hsb
  obtain ⟨hx1, hx2, hb1, hb2⟩ := hQ hg hσ t hT
  refine ⟨ha, hnt, hbox.trans ?_⟩
  have hrow : bb_s (if tg.val = 3 ∨ tg.val = 5 then
      truncBits 32 (add32 v.sc.c0 v.su.r741 + i32 128) else add32 v.sc.c0 v.su.r741) =
      ((p.qOffset t.batch + t.row + 128 * st.val : Nat) : Int) := by
    rw [hx1]
    rcases hgrp with ⟨hs0, h | h | h⟩ | ⟨hs1, h | h⟩
    all_goals first
      | (rw [ite_eq_right (by omega), hs0, Nat.mul_zero, Nat.add_zero]; exact bb_s_w (by omega))
      | (rw [ite_eq_left (by omega), hs1, ValuesLoader.trunc_add (by omega)]
         exact bb_s_w (by omega))
  have hloc : (⟨.shared, g / L.block, L.sharedBase + (166912 + 32768 * st.val + 16384 * c.val)⟩ :
      Loc) = biasBoxLoc L (cta L g) st.val (issues L X g k (.biasFull st) % 2) := by
    rw [hnc]
    simp only [biasBoxLoc, Sh.base, cta, Nat.mod_eq_of_lt hst, Loc.mk.injEq, true_and]
    omega
  rw [hcol, hrow, hx2, bb_s_w hb2, hloc]

end BiasBox

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

namespace PTX.Kernels.TmlFa4Fwd.Proof.Orders.Obs
open PTX PTX.V5 PTX.V5.Core PTX.MbarRing PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Orders.Fence

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (htr : Frame.Tracked (Thread.ctl p L) X)
  (hspin : ∀ w pc l q ok acq sc, X.get w = some ⟨pc, .wait l q ok acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit)
include hp hX ht htr hspin

/-- **The copies a softmax lane's `n`-th Bias-full poll observes exist**: box `q` of use `n` was
loaded by a notified tensor copy of warp 14 of the lane's CTA, its `2 n + q`-th on the object. -/
theorem bias_copy {h n : Nat} {st : Fin 2} (hh : h < L.threads) (hs : IsSoft L h)
    (hst : softStage L h = st.val)
    (hn : n < okPolls ((Mb.biasFull st).loc L (cta L h)) (X.tr h)) (q : Fin 2) :
    ∃ y i pc al sp o, At X y i ⟨pc, .tensorIssue al sp⟩ ∧ y < L.threads ∧
      cta L y = cta L h ∧ sp.mbar = (Mb.biasFull st).loc L (cta L h) ∧
      issues L X y i (.biasFull st) = 2 * n + q.val ∧ X.tensor (y, i) = some o ∧
      o.effects.notified = true := by
  set R := Protocol.biasRing hp hX ht (Protocol.loadExtra ht) hspin st (cta L h) with hRdef
  set F := (Mb.biasFull st).loc L (cta L h) with hFdef
  have hAlt : MBarrier.SelectedAlternates (objectThreadSelected h) (X.objects F) 0 :=
    R.cF.alt hX (fun hget' => (Protocol.wait_par hX ht hget').2.2)
  have hle : ∀ j' ≤ n, ∀ x ∈ R.SF, Counted.ph X F R.itF x = Unit.obsOf X F h j' → x.2 ≤ j' := by
    intro j' hj' x hx hph
    by_contra hgt
    have hjn : j' < okPolls F (X.tr h) := lt_of_le_of_lt hj' hn
    exact hX.depAcyclic _ ((obs_reach hp hX ht htr hspin hh hs hst hx (by omega) hjn).tail
      (DepStep.of_witness L (R.cF.observed hX (Nat.zero_le _) hAlt (Nat.zero_le _) hjn hx hph)))
  have hC := Items.content R.SF (Counted.ph X F R.itF) (Unit.obsOf X F h) n
    (fun j₁ j₂ h12 h2 => R.cF.lt hX (Nat.zero_le _) hAlt (Nat.zero_le _) h12
      (lt_of_le_of_lt h2 hn))
    (fun j' hj' => by
      have := (Protocol.tmaObj hp hX ht (Protocol.loadExtra ht) (Protocol.tmaFam_bias st)
        (cta L h)).card_phase hX (by decide) (by decide) (δ := 0) (Nat.zero_le _) hAlt
        (Nat.zero_le _) (lt_of_le_of_lt hj' hn)
      have h3 : Fintype.card (Fin 3) = 2 + 1 := by simp
      rw [h3]
      exact this)
    hle n le_rfl
  obtain ⟨hS, -⟩ := hC.2 ⟨q.val + 1, by omega⟩
  obtain ⟨⟨kk, r, hrec, hid, -, -⟩, -, h1⟩ :=
    (Protocol.tmaObj hp hX ht (Protocol.loadExtra ht) (Protocol.tmaFam_bias st) (cta L h)).source hS
  obtain ⟨⟨pc, al, sp, hget, hm⟩, hcnt⟩ := h1 (by simp)
  have hc' : cta L h < L.grid := Protocol.cta_lt' hh
  obtain ⟨hy, hyc, hyw⟩ := Protocol.elLane_cta (X := X) hp hc' (w := 14) (by decide)
  set y := Protocol.elLane L X (cta L h) 14 with hydef
  set i := (TmaUnits.op X F y 2 ⟨q.val + 1, by omega⟩ n).2 with hi
  have hop : TmaUnits.op X F y 2 ⟨q.val + 1, by omega⟩ n = (y, i) := rfl
  have hpres := object_record_present hX.tma (List.mem_of_getElem? hrec)
  rw [hid] at hpres
  have hit : TmaUnits.it X F y 2 ⟨q.val + 1, by omega⟩ n = .async (y, i) (.notify .load) := by
    simp [TmaUnits.it, hop]
  change X.RefPresent (TmaUnits.it X F y 2 ⟨q.val + 1, by omega⟩ n) at hpres
  rw [hit] at hpres
  obtain ⟨o, ho, hno⟩ := id hpres
  refine ⟨y, i, pc, al, sp, o, hget, hy, hyc, hm, ?_, ho, hno⟩
  simp only [issues, pre, hyc]
  simpa using hcnt

end
end PTX.Kernels.TmlFa4Fwd.Proof.Orders.Obs

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX TcMma PTX.V5 PTX.V5.Domain PTX.MbarRing
open PTX.Kernels.TmlFa4Fwd.Proof.Iface

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The Bias element a Bias box at origin `(col0, row0, h)` loads at slot `(x, y)`: the map's
element inside the map, the zero fill outside. -/
@[expose] def bIn (p : Params) (col0 : Int) (row0 h x y : Nat) : Option ℝ :=
  if 0 ≤ col0 + x ∧ col0 + x < 1280 ∧ row0 + y < p.totalQ + 128 then
    p.bias (row0 + y) h (col0 + x).toNat else some 0

theorem bbox_writeLoc {sp : TensorCopy.Spec} {org : Fin 3 → Int} {base : Loc}
    (h : sp.toTensorBox = ⟨2, p.biasMap, org, base, none⟩) (hb : base.addr % 1024 = 0)
    {x y z : Nat} (hx : x < 64) (hy : y < 128) (hz : z < 2) :
    TensorCopy.writeLoc sp x y z = some ⟨base.space, base.cta,
      base.addr + (128 * y + 16 * (x / 8 ^^^ y % 8) + 2 * (x % 8) + z)⟩ := by
  obtain ⟨⟨outer, desc, org', base', rows⟩, mbar, ca, grp⟩ := sp
  cases h
  unfold TensorCopy.writeLoc TensorTransfer.slotAt
  have h1 : TensorTile.count p.biasMap.box 0 = 64 := by
    simp [Params.biasMap, TensorTile.count, TensorTile.step]
  have h2 : TensorTile.rows p.biasMap.box = 128 := by
    simp [Params.biasMap, TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step]
  have h3 : p.biasMap.format.bytes = 2 := by simp [Params.biasMap]; rfl
  simp only [h1, h2, h3, hx, hy, hz, dite_true, Option.map_some]
  simp only [TensorBox.sharedLoc, TensorTile.sharedByte, TensorTile.linearByte,
    TensorTile.rowBytes, h1, h3]
  have e : max (64 * 2) (TensorTile.swizzleWidth p.biasMap.swizzle) = 128 := by
    simp [Params.biasMap, TensorTile.swizzleWidth]
  have e' : p.biasMap.swizzle = .b128 := by simp [Params.biasMap]
  rw [e, e', show y * 128 + x * 2 + z = 128 * y + (2 * x + z) by ring, swz hb (by omega)]
  congr 3
  have e1 : (2 * x + z) / 16 = x / 8 := by omega
  rw [e1]
  omega

theorem bbox_global {col0 : Int} {row0 h : Nat} (hh : h < p.heads)
    (slot : TensorTransfer.Slot p.biasMap) :
    TensorTransfer.globalAddress p.biasMap ![col0, ((row0 : Nat) : Int), ((h : Nat) : Int)] none
      slot =
      if 0 ≤ col0 + slot.1.val ∧ col0 + slot.1.val < 1280 ∧ row0 + slot.2.1.val < p.totalQ + 128
      then some ((p.biasLoc (row0 + slot.2.1.val) h (col0 + slot.1.val).toNat).addr +
        slot.2.2.val)
      else none := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := slot
  have h1 : TensorTile.count p.biasMap.box 0 = 64 := by
    simp [Params.biasMap, TensorTile.count, TensorTile.step]
  have h2 : TensorTile.rows p.biasMap.box = 128 := by
    simp [Params.biasMap, TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step]
  have h3 : p.biasMap.format.bytes = 2 := by simp [Params.biasMap]; rfl
  simp only [h1, h2, h3] at hx hy hz
  simp only
  have hc : TensorTile.coord p.biasMap.box ![col0, ((row0 : Nat) : Int), ((h : Nat) : Int)]
      (TensorTile.indexOf p.biasMap.box x y) =
      ![col0 + (x : Int), ((row0 + y : Nat) : Int), ((h : Nat) : Int)] := by
    have hd : y / 128 = 0 := Nat.div_eq_of_lt hy
    funext axis
    fin_cases axis <;>
      simp [TensorTile.coord, TensorTile.indexOf, TensorTile.unflatten, TensorTile.count,
        TensorTile.step, Params.biasMap, Nat.mod_eq_of_lt hy, hd] <;> rfl
  unfold TensorTransfer.globalAddress TensorAddress.lookup
  simp only [TensorTransfer.coord, TensorTransfer.index]
  simp only [hc]
  have hcond : ((∀ axis : Fin (2 + 1), 0 ≤ (![col0 + (x : Int), ((row0 + y : Nat) : Int),
      ((h : Nat) : Int)] : Fin 3 → Int) axis ∧ (![col0 + (x : Int),
      ((row0 + y : Nat) : Int), ((h : Nat) : Int)] : Fin 3 → Int) axis <
      ((TensorDescriptor.geometry p.biasMap).extent axis : Int)) ∧
      z < (TensorDescriptor.geometry p.biasMap).elementBytes) ↔
      (0 ≤ col0 + x ∧ col0 + x < 1280 ∧ row0 + y < p.totalQ + 128) := by
    constructor
    · rintro ⟨hall, -⟩
      have a0 := hall 0
      have a1 := (hall 1).2
      simp [TensorDescriptor.geometry, Params.biasMap] at a0 a1
      omega
    · intro hr
      refine ⟨fun axis => ?_, ?_⟩
      · fin_cases axis <;> simp [TensorDescriptor.geometry, Params.biasMap] <;> omega
      · show z < p.biasMap.format.bytes
        rw [h3]
        exact hz
  have haddr : 0 ≤ col0 + x → TensorAddress.byteAddress (TensorDescriptor.geometry p.biasMap)
      ![col0 + (x : Int), ((row0 + y : Nat) : Int), ((h : Nat) : Int)] z =
      (p.biasLoc (row0 + y) h (col0 + x).toNat).addr + z := by
    intro h0
    unfold TensorAddress.byteAddress
    rw [Fin.sum_univ_three]
    simp [TensorDescriptor.geometry, Params.biasMap, Params.biasLoc, globalLoc]
    have e2 : ((row0 : Int) + y).toNat = row0 + y := by omega
    have e3 : TensorDescriptor.Format.bf16.bytes = 2 := rfl
    have e4 : (Fin.cases 2 ![2560 * p.heads, 2560] (1 : Fin 3) : Nat) = 2560 * p.heads := rfl
    have e5 : (Fin.cases 2 ![2560 * p.heads, 2560] (2 : Fin 3) : Nat) = 2560 := rfl
    rw [e2, e3, e4, e5]
    ring
  by_cases hr : 0 ≤ col0 + x ∧ col0 + x < 1280 ∧ row0 + y < p.totalQ + 128
  · rw [ite_eq_left (hcond.mpr hr), ite_eq_left hr, haddr hr.1]
  · rw [ite_eq_right (fun h' => hr (hcond.mp h')), ite_eq_right hr]

theorem bbox_slot {s : TensorCopy.Spec} {org : Fin 3 → Int} {base : Loc}
    (hbox : s.toTensorBox = ⟨2, p.biasMap, org, base, none⟩)
    (slot : TensorTransfer.Slot s.descriptor) :
    slot.1.val < 64 ∧ slot.2.1.val < 128 ∧ slot.2.2.val < 2 := by
  obtain ⟨⟨outer, desc, org', base', rows⟩, mbar, ca, grp⟩ := s
  cases hbox
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := slot
  have h1 : TensorTile.count p.biasMap.box 0 = 64 := by
    simp [Params.biasMap, TensorTile.count, TensorTile.step]
  have h2 : TensorTile.rows p.biasMap.box = 128 := by
    simp [Params.biasMap, TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step]
  have h3 : p.biasMap.format.bytes = 2 := by simp [Params.biasMap]; rfl
  exact ⟨lt_of_lt_of_eq hx h1, lt_of_lt_of_eq hy h2, lt_of_lt_of_eq hz h3⟩

theorem bbox_source {s : TensorCopy.Spec} {col0 : Int} {row0 h : Nat} {base : Loc}
    (hh : h < p.heads)
    (hbox : s.toTensorBox = ⟨2, p.biasMap, ![col0, ((row0 : Nat) : Int), ((h : Nat) : Int)],
      base, none⟩) (slot : TensorTransfer.Slot s.descriptor) :
    TensorCopy.source s slot =
      if 0 ≤ col0 + slot.1.val ∧ col0 + slot.1.val < 1280 ∧ row0 + slot.2.1.val < p.totalQ + 128
      then .global ((p.biasLoc (row0 + slot.2.1.val) h (col0 + slot.1.val).toNat).addr +
        slot.2.2.val)
      else .fill .zero .bf16 slot.2.2.val := by
  obtain ⟨⟨outer, desc, org, base', rows⟩, mbar, ca, grp⟩ := s
  cases hbox
  have hg := bbox_global (col0 := col0) (row0 := row0) hh slot
  unfold TensorCopy.source
  simp only [TensorBox.globalAddress]
  rw [hg]
  split_ifs <;> rfl

/-- **The bytes a notified Bias box writes**: byte `z` of element `(x, y)` of a box of the Bias
map at origin `(col0, row0, h)` is that byte of the box's Bias element (`bIn`). -/
theorem bbox_written (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hts : TensorSources L m X) {i : EvId} {o : TensorCopy.Observation}
    (ho : X.tensor i = some o) (hn : o.effects.notified = true) {col0 : Int} {row0 h : Nat}
    {base : Loc} (hh : h < p.heads)
    (hbox : o.spec.toTensorBox = ⟨2, p.biasMap, ![col0, ((row0 : Nat) : Int),
      ((h : Nat) : Int)], base, none⟩) {x y z : Nat} {l : Loc}
    (hl : TensorCopy.writeLoc o.spec x y z = some l) :
    X.MemWrites (.async i (.write (.load x y z))) { loc := l, size := 1 }
      [(biasValue (bIn p col0 row0 h x y)).byteAt z] := by
  obtain ⟨⟨addr, hIssue⟩, hok, -⟩ := hX.tensor i o ho
  obtain ⟨slot, hslot, -⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨content, hcon⟩ := hok.complete hn slot
  have hf := hok.writes slot content hcon
  have hsrc := bbox_source hh hbox slot
  rw [hsrc] at hf
  obtain ⟨hx', hy', hz'⟩ := TensorCopy.slotAt_coordinates hslot
  obtain ⟨b1, -, b3⟩ := bbox_slot hbox slot
  have hwb : TensorCopy.writeByte o x y z = content.byte := by
    unfold TensorCopy.writeByte
    rw [hslot, Option.bind_some, hcon, Option.bind_some]
  subst hx' hy' hz'
  suffices hb : TensorCopy.writeByte o slot.1.val slot.2.1.val slot.2.2.val =
      some ((biasValue (bIn p col0 row0 h slot.1.val slot.2.1.val)).byteAt slot.2.2.val) from
    ⟨o, addr, _, ho, hIssue, hl, hb, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold bIn
  by_cases hr : 0 ≤ col0 + slot.1.val ∧ col0 + slot.1.val < 1280 ∧
      row0 + slot.2.1.val < p.totalQ + 128
  · rw [ite_eq_left hr] at hf hsrc
    obtain ⟨b, -, rfl⟩ := hf
    rw [ite_eq_left hr, hwb]
    obtain ⟨v, hm, hun⟩ := (hts i addr o.spec hIssue).2.2.2 slot _ hsrc
    have hrl : TensorCopy.readLoc o.spec slot.1.val slot.2.1.val slot.2.2.val = some ⟨.global, 0,
        (p.biasLoc (row0 + slot.2.1.val) h (col0 + slot.1.val).toNat).addr + slot.2.2.val⟩ := by
      rw [TensorCopy.readLoc_source, hslot, Option.bind_some, hsrc]
    have hq' := hp.biasBytes (row0 + slot.2.1.val) hr.2.2 h hh (col0 + slot.1.val).toNat
      (by omega) slot.2.2.val (by
        cases p.bias (row0 + slot.2.1.val) h (col0 + slot.1.val).toNat <;>
          (simp only [biasValue, Value.bytes, FloatFmt.bytes]; omega))
    have hqv : m ⟨.global, 0, (p.biasLoc (row0 + slot.2.1.val) h
        (col0 + slot.1.val).toNat).addr + slot.2.2.val⟩ = some (some ((biasValue (p.bias
          (row0 + slot.2.1.val) h (col0 + slot.1.val).toNat)).byteAt slot.2.2.val)) := by
      simpa [Params.biasLoc, globalLoc, Loc.at] using hq'
    rw [hm] at hqv
    have := tensor_writeByte_of_initial hX ho hIssue hrl (by rw [hwb]; rfl) hm hun
    rw [this, Option.some.inj (Option.some.inj hqv)]
    rfl
  · rw [ite_eq_right hr] at hf
    rw [ite_eq_right hr, hwb, hf]
    rfl

/-- **The Bias element of a read word's half** (column arithmetic): the element a Bias copy of
round `u` (box `w / 32`, `Iface.biasOrg`) loads at column `2 (w % 32) + z` of row `ρ` is the
half `biasRd` names for key `t.key u (2 w + z)`, unless the copy is the first round's of a short
stage 0 (whose keys are all masked: the guard). -/
theorem bIn_rd (hp : Pre p L m) {c : Nat} {t : Tile} (hT : Thread.tileMap p L c = some t)
    {st ρ u w z : Nat} (hst : st < 2) (hρ : ρ < 128) (hval : t.Valid p st ρ) (hu : u < t.n)
    (hw : w < 64)
    (hg : u ≠ 0 ∨ t.key u (2 * w) < p.keyCount t.batch (t.rowOf st ρ)) :
    bIn p (biasOrg p t st (2 * u + w / 32)) (p.qOffset t.batch + t.row + 128 * st) t.head
      (2 * (w % 32) + z) ρ = biasRd p t.batch t.head (t.rowOf st ρ) (t.key u (2 * w + z)) := by
  obtain ⟨-, b, hW, rfl⟩ := Thread.tileMap_some hT
  have hb := hW.1
  obtain ⟨-, hqk, -⟩ := hp.lengths b hb
  have htot := hp.qOffset_le_total (show b + 1 ≤ p.batch by omega)
  simp only [Thread.workTile, Tile.Valid, Tile.rowOf, Tile.key,
    Thread.tileBlocks] at hval hu hg ⊢
  generalize (Epilogue.assignedCoordinates p b c).1 = A at hval hu hg ⊢
  have h1 : (2 * u + w / 32) % 2 = w / 32 := by omega
  have h2 : (2 * u + w / 32) / 2 = u := by omega
  have hc : biasOrg p ⟨b, (Epilogue.assignedCoordinates p b c).2, 256 * A,
      min ((p.kLength b + 127) / 128) ((256 * A + p.kLength b - p.qLength b + 256 + 127) / 128)⟩
      st (2 * u + w / 32) + ((2 * (w % 32) + z : Nat) : Int) =
      p.biasColumn b (256 * A + 128 * st + ρ) (128 * (min ((p.kLength b + 127) / 128)
        ((256 * A + p.kLength b - p.qLength b + 256 + 127) / 128) - 1 - u) + (2 * w + z)) := by
    unfold biasOrg Tile.short Params.biasColumn
    rw [h1, h2]
    simp only [Params.keyCount] at hg ⊢
    split_ifs with hs <;> (try simp only [decide_eq_true_eq] at hs) <;> push_cast <;> omega
  have hrow : p.qOffset b + (256 * A + (128 * st + ρ)) < p.totalQ + 128 := by
    unfold Params.qLength at hval; omega
  unfold bIn biasRd
  rw [hc]
  simp only [Nat.add_assoc]
  simp only [hrow, and_true]

/-- **The Bias reads of a valid row** (`BiasReads` with the first round's causal-mask guard: a
first-round word whose lower key is masked may hold another key's Bias, for a short stage 0). -/
@[expose] def BiasReadsG (p : Params) (L : Launch) (X : Execution) (t : Tile) (h : Nat) : Prop :=
  ∀ i pc a bs u w, At X h i ⟨pc, .rd a bs⟩ →
    a.loc = biasLoc L (cta L h) (softStage L h) (row L h) w →
    polls L X h i (.sFull ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) = u + 1 →
    (u ≠ 0 ∨ t.key u (2 * w) < p.keyCount t.batch (t.rowOf (softStage L h) (row L h))) →
    bs = ((biasValue (biasRd p t.batch t.head (t.rowOf (softStage L h) (row L h))
        (t.key u (2 * w)))).toBytes ++
      (biasValue (biasRd p t.batch t.head (t.rowOf (softStage L h) (row L h))
        (t.key u (2 * w + 1)))).toBytes).map some

end PTX.Kernels.TmlFa4Fwd.Proof.Values

namespace PTX.Kernels.TmlFa4Fwd.Proof.Orders.Bias
open PTX PTX.V5 Iface AsyncCopy
open PTX.MbarRing

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A softmax lane's Bias read follows as many Bias-full polls as S-full polls (a Bias load site
of the round). -/
theorem bias_polls (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {h i pc : Nat} {a : Acc}
    {bs : List (Option Byte)} (hh : h < L.threads) (hw : warp L h < 8)
    (hr : At X h i ⟨pc, .rd a bs⟩) (hsp : a.loc.space = .shared) :
    polls L X h i (.sFull (TraceSoft.sfOf L h)) =
      polls L X h i (.biasFull (TraceSoft.sfOf L h)) := by
  obtain ⟨d, hσ, b, c, hs⟩ := Fence.read_bld hp hX htr hh hw hr hsp
  have hl := TraceSoft.led_at hp hX hh hw hσ hr
  rw [← TraceSoft.ct_S hw, ← TraceSoft.ct_Bf hw]
  simp only [TraceSoft.Led, hs] at hl
  obtain ⟨u, hR, hK⟩ := hl
  simp only [TraceSoft.Rnd] at hR
  cases b <;> simp only [Softmax.rdOf, TraceSoft.Kd] at hK <;> simp at hK <;> omega

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (hspin : ∀ w pc l q ok acq sc, X.get w = some ⟨pc, .wait l q ok acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit)
include hp hX ht hspin

omit hp hspin in
/-- `bias_rd`'s first case: a copy of the read's use or earlier is before the read. -/
theorem bias_rd_early (hB : BiasBox L X) (hR : BiasReaders L X) {g k pc al x y z h i pc' : Nat}
    {a : Acc} {bs : List (Option Byte)} {l : Loc} {sp : TensorCopy.Spec} {st : Fin 2}
    (hget : At X g k ⟨pc, .tensorIssue al sp⟩) (hw : TensorCopy.writeLoc sp x y z = some l)
    (hm : sp.mbar = (Mb.biasFull st).loc L (cta L g)) (hs : IsSoft L h)
    (hr : At X h i ⟨pc', .rd a bs⟩) (hb : BiasRdAt L h a) (hc : a.Covers l)
    (hlt : issues L X g k (.biasFull st) / 2 < polls L X h i (.biasFull st)) :
    modelCausality L X l (.async (g, k) (.write (.load x y z))) (.thread (h, i)) := by
  have hg := Frame.lt_of_get hX hget
  have hh := Frame.lt_of_get hX hr
  have hcg : cta L g < L.grid := Protocol.RingsTmem.cta_lt hg
  -- the CTA and the stage
  have hlc : l.cta = cta L g := ht.ld.tma_cta hg hget hw
  have hcov := hc
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hb' := hb
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hb
  have hcc : cta L h = cta L g := by rw [← hb3, ← c2, hlc]
  have hbox := hB hg hget hm hw
  have hss := Protocol.softStage_lt hs
  have hst' := st.isLt
  have hm2 := Nat.mod_lt (issues L X g k (.biasFull st)) (show 0 < 2 by decide)
  have hst : softStage L h = st.val := by omega
  have hls : l.space = .shared := c1 ▸ hb2
  -- the read's use
  obtain ⟨st'', hcont, hlt''⟩ := ht.soft.bias_rd hh hs hr rfl hb2
  have hst'' : st'' = st := by
    obtain ⟨-, -, d1, d2⟩ := Protocol.contains_bounds (r := .bias st'') (fun h => by cases h) hcont
    simp only [Sh.base, Sh.size] at d1 d2
    have := st''.isLt
    exact Fin.ext (by omega)
  subst hst''
  have hr1 : 1 ≤ polls L X h i (.biasFull st'') := by omega
  have hmF : sp.mbar = (Mb.biasFull st'').loc L (cta L h) := by rw [hm, hcc]
  have hFle := take_mono (X.tr h) (okPoll ((Mb.biasFull st'').loc L (cta L h)))
    (show i ≤ (X.tr h).length from (List.getElem?_eq_some_iff.mp hr).1.le)
  rw [List.take_length] at hFle
  -- the copy's use is the read's or earlier: the lane's poll of that use observes it
  have hpi : issues L X g k (.biasFull st'') / 2 + 1 ≤
      okPolls ((Mb.biasFull st'').loc L (cta L h)) ((X.tr h).take i) := hlt
  have hn : issues L X g k (.biasFull st'') / 2 <
      okPolls ((Mb.biasFull st'').loc L (cta L h)) (X.tr h) := by
    unfold okPolls at hpi ⊢; omega
  have hU := hR.obs hh hs hst hn hcc.symm hget hmF rfl
  obtain ⟨pcw, par, acq, sc, hwe, -⟩ := Poll.nth_spec hn
  have hacq : acq = true := (ht.ring.wait (b := .biasFull st'') hh hwe rfl).2.1
  subst hacq
  have hAF := load_finished (x := x) (y := y) (z := z) hX hget hmF hwe hU ⟨hg, hh, hcc.symm⟩
  have hlt' := Poll.nth_lt hpi
  exact ⟨Protocol.cover_load hget hw, _, hAF, .inl (.single (.inl
    (po_of_source_not_access rfl hlt' (Protocol.lt_len_of_at hr) (by simp [hwe, Event.acc]))))⟩

/-- `bias_rd`'s second case: a copy of a later use follows the read. -/
theorem bias_rd_late (hB : BiasBox L X) (hR : BiasReaders L X) {g k pc al x y z h i pc' : Nat}
    {a : Acc} {bs : List (Option Byte)} {l : Loc} {sp : TensorCopy.Spec} {st : Fin 2}
    (hget : At X g k ⟨pc, .tensorIssue al sp⟩) (hw : TensorCopy.writeLoc sp x y z = some l)
    (hm : sp.mbar = (Mb.biasFull st).loc L (cta L g)) (hs : IsSoft L h)
    (hr : At X h i ⟨pc', .rd a bs⟩) (hb : BiasRdAt L h a) (hc : a.Covers l)
    (hge : polls L X h i (.biasFull st) ≤ issues L X g k (.biasFull st) / 2) :
    modelCausality L X l (.thread (h, i)) (.async (g, k) (.write (.load x y z))) := by
  have hg := Frame.lt_of_get hX hget
  have hh := Frame.lt_of_get hX hr
  have hcg : cta L g < L.grid := Protocol.RingsTmem.cta_lt hg
  -- the CTA and the stage
  have hlc : l.cta = cta L g := ht.ld.tma_cta hg hget hw
  have hcov := hc
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hb' := hb
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hb
  have hcc : cta L h = cta L g := by rw [← hb3, ← c2, hlc]
  have hbox := hB hg hget hm hw
  have hss := Protocol.softStage_lt hs
  have hst' := st.isLt
  have hm2 := Nat.mod_lt (issues L X g k (.biasFull st)) (show 0 < 2 by decide)
  have hst : softStage L h = st.val := by omega
  have hls : l.space = .shared := c1 ▸ hb2
  -- the read's use
  obtain ⟨st'', hcont, hlt''⟩ := ht.soft.bias_rd hh hs hr rfl hb2
  have hst'' : st'' = st := by
    obtain ⟨-, -, d1, d2⟩ := Protocol.contains_bounds (r := .bias st'') (fun h => by cases h) hcont
    simp only [Sh.base, Sh.size] at d1 d2
    have := st''.isLt
    exact Fin.ext (by omega)
  subst hst''
  have hr1 : 1 ≤ polls L X h i (.biasFull st'') := by omega
  have hmF : sp.mbar = (Mb.biasFull st'').loc L (cta L h) := by rw [hm, hcc]
  have hFle := take_mono (X.tr h) (okPoll ((Mb.biasFull st'').loc L (cta L h)))
    (show i ≤ (X.tr h).length from (List.getElem?_eq_some_iff.mp hr).1.le)
  rw [List.take_length] at hFle
  -- the copy's use is later: the read's fence, lane 0's release, warp 14's poll, the copy
  have hgl : g = Protocol.elLane L X (cta L g) 14 := bias_lane hX ht hg hget hm
  let R := Protocol.biasRing hp hX ht (Protocol.loadExtra ht) hspin st'' (cta L g)
  have hRE : R.E = (Mb.biasEmpty st'').loc L (cta L g) := rfl
  have hRP : R.prod 0 = g := hgl.symm
  let b : Fin 4 := ⟨warp L h % 4, Nat.mod_lt _ (by decide)⟩
  have hEk := empty_before_issue hX ht hget hm
  set r := polls L X h i (.biasFull st'') with hrdef
  have hlenE : r - 1 + 1 < okPolls R.E (X.tr (R.prod 0)) := by
    rw [hRE, hRP]
    have := take_mono (X.tr g) (okPoll ((Mb.biasEmpty st'').loc L (cta L g)))
      (show k ≤ (X.tr g).length from (List.getElem?_eq_some_iff.mp hget).1.le)
    rw [List.take_length] at this
    unfold okPolls at hEk ⊢
    omega
  obtain ⟨hSE, hUE⟩ := R.empty_observes hX (a := 0) hlenE b
  obtain ⟨-, ⟨pcx, scx, hxe⟩, -⟩ := (Protocol.biasEmptyObj hp hX ht st'' (cta L g)).S_rec hSE
  have harr := Protocol.unit_count (Protocol.biasEmptyObj hp hX ht st'' (cta L g)) hSE
  rw [← hcc] at harr
  obtain ⟨f, hif, hfence, hfb⟩ := hR.fence hh hs hst hr hb' (Nat.lt_of_succ_le harr)
  obtain ⟨pcp, parp, acqp, scp, hwp, -⟩ := Poll.nth_spec hlenE
  have hacqp : acqp = true := by
    rw [hRP] at hwp
    exact (ht.ring.wait (b := .biasEmpty st'') hg hwp rfl).2.1
  subst hacqp
  have hlt2 : Poll.nth X R.E (R.prod 0) (r - 1 + 1) < k := by
    rw [hRP]
    exact Poll.nth_lt (by rw [hRE]; omega)
  obtain ⟨hyl, hyc⟩ := biasLane_facts hp hcg hst' b
  have hbase : baseCausality L X (Unit.it X ((Mb.biasEmpty st'').loc L (cta L g))
      (Protocol.biasLane L (cta L g) st''.val) b (r - 1)) (g, k) := by
    have hUE' : MBarrier.UpdateBeforeWait (X.objects R.E)
        (.thread (Unit.it X ((Mb.biasEmpty st'').loc L (cta L g))
          (Protocol.biasLane L (cta L g) st''.val) b (r - 1)))
        (.thread (R.prod 0, Poll.nth X R.E (R.prod 0) (r - 1 + 1))) := hUE
    refine Staging.baseCausality_of_handoff (m := R.E) (rs := scx) (as := scp)
      ⟨0, 1, pcx, hxe⟩ ⟨⟨pcp, parp, hwp⟩, hUE'⟩ ?_ ⟨rfl, le_rfl⟩
      ⟨hRP, hlt2, (List.getElem?_eq_some_iff.mp hget).1⟩
    exact ScopesMeet.of_sameCta ⟨hyl, by rw [hRP]; exact hg, by rw [hRP]; exact hyc⟩
  rw [hcc] at hfb
  have hpo : po X (h, i) (h, f) := po_of_not_access rfl hif
    (Protocol.lt_len_of_at (show X.get (h, f) = _ from hfence.choose_spec))
    (by rw [hfence.choose_spec]; rfl)
  refine ⟨Protocol.cover_load hget hw, .inl ⟨(h, f), _, none, hfence, hh,
    ⟨hls, ?_⟩, ⟨hh, hg, by simp only [cta] at hcc; rw [hcc]⟩, .single (.inl hpo),
    hfb.trans hbase⟩⟩
  rw [hlc]
  exact hcc.symm


omit hp hX ht hspin in
private theorem bb_xor8 : ∀ a < 8, ∀ b < 8, a ^^^ b < 8 := by decide

/-- **The Bias reads of a valid row** (`Values.BiasReadsG`): byte `k` of a softmax lane's Bias
word `w` in round `u` is written by the stage's copy of use `u` and box `w / 32`
(`Obs.bias_copy`; its box `LdValues.bias_box`), before the read (`bias_rd_early`); the other
writes of the byte are an earlier use's copy (`bias_cross`), a later use's copy, after the read
(`bias_rd_late`), or none (the other shared regions); the copy's byte is the Bias element
`Values.bIn`, which is `biasRd` of the word's key (`Values.bIn_rd`). -/
theorem biasReads_of (htr : Frame.Tracked (Thread.ctl p L) X) (hmem : MemEvents p L X)
    (hts : TensorSources L m X) (hld : LdValues p L X (Thread.tileMap p L)) :
    ∀ c t st ρ, Thread.tileMap p L c = some t → st < 2 → ρ < 128 → t.Valid p st ρ →
      Values.BiasReadsG p L X t (Values.softLane L c st ρ) := by
  intro c t st ρ hT hst hρ hval i pc a bs u w hr hloc hpoll hguard
  obtain ⟨hcg, hok⟩ := Thread.tileOk hp hT
  obtain ⟨h1, h2, h3, h4, h5⟩ := Values.softLane_spec hp hcg hst hρ
  set h := Values.softLane L c st ρ with hdef
  rw [h3, h4, h5] at hloc
  rw [h3, h5] at hguard ⊢
  have hw8 : warp L h < 8 := h2
  have hsp : a.loc.space = .shared := by rw [hloc]; rfl
  have hm := Protocol.memFacts ht hmem
  have hb : BiasRdAt L h a := by
    rcases hm.rd_sh h1 hr hsp with ⟨-, hb⟩ | ⟨hc', -⟩ | ⟨hc', -⟩
    · exact hb
    · simp only [IsCorr, IsSoft] at hc' h2; omega
    · simp only [IsMma, IsSoft] at hc' h2; omega
  have hb' := hb
  obtain ⟨hb1, -, hb3, -, hb5⟩ := hb'
  have hX8 : w % 32 / 4 ^^^ ρ % 8 < 8 := bb_xor8 _ (by omega) _ (by omega)
  have haddr : a.loc.addr = L.sharedBase + 166912 + 32768 * st + 16384 * (w / 32) + 128 * ρ +
      16 * (w % 32 / 4 ^^^ ρ % 8) + 4 * (w % 4) := by
    rw [hloc]; simp only [biasLoc, Sh.base, Nat.mod_eq_of_lt hst]; omega
  have hw : w < 64 := by rw [h3] at hb5; omega
  -- the round's Bias-full polls
  let stF : Fin 2 := ⟨st, hst⟩
  have hsf : TraceSoft.sfOf L h = stF := Fin.ext (by simp [h3, Nat.mod_eq_of_lt hst, stF])
  have hbp : polls L X h i (.biasFull stF) = u + 1 := by
    have := bias_polls hp hX htr h1 hw8 hr hsp
    rw [hsf] at this
    rw [← this]
    have e : (⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = stF :=
      Fin.ext (by simp [h3, Nat.mod_eq_of_lt hst, stF])
    rw [e] at hpoll
    exact hpoll
  have hn : u < okPolls ((Mb.biasFull stF).loc L (cta L h)) (X.tr h) := by
    have hFle := take_mono (X.tr h) (okPoll ((Mb.biasFull stF).loc L (cta L h)))
      (show i ≤ (X.tr h).length from (List.getElem?_eq_some_iff.mp hr).1.le)
    rw [List.take_length] at hFle
    unfold polls okPolls pre at hbp
    unfold okPolls
    omega
  -- the copy of box `w / 32` of use `u`
  obtain ⟨y, j, pcj, al, sp, o, hget, hy, hyc, hmb, hcnt, ho, hno⟩ :=
    Obs.bias_copy hp hX ht htr hspin h1 h2 (st := stF) h3 hn ⟨w / 32, by omega⟩
  have hmb' : sp.mbar = (Mb.biasFull stF).loc L (cta L y) := by rw [hyc]; exact hmb
  have hTy : Thread.tileMap p L (cta L y) = some t := by rw [hyc, h4]; exact hT
  obtain ⟨-, hnt, hbox⟩ := hld.bias_box hy hget rfl hmb' t hTy
  rw [hcnt] at hbox hnt
  have hu : u < t.n := by omega
  have hos : o.spec = sp := by
    obtain ⟨⟨addr, pci, hIssue⟩, -, -⟩ := hX.tensor (y, j) o ho
    rw [hget] at hIssue
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hIssue
    exact hIssue.2.2.symm
  rw [← hos] at hbox
  have hsb : L.sharedBase % 1024 = 0 := hp.shared.1
  have hq2 : (2 * u + w / 32) % 2 = w / 32 := by omega
  have hbl : (biasBoxLoc L (cta L y) stF.val ((2 * u + w / 32) % 2)).addr =
      L.sharedBase + 166912 + 32768 * st + 16384 * (w / 32) := by
    simp only [biasBoxLoc, Sh.base, hq2, stF, Nat.mod_eq_of_lt hst]; omega
  have hbase : (biasBoxLoc L (cta L y) stF.val ((2 * u + w / 32) % 2)).addr % 1024 = 0 := by
    rw [hbl]; omega
  have hR : BiasReaders L X := biasReaders hp hX ht hspin htr
  have hB : BiasBox L X := biasBox hp hX htr ht.ring
  have hrd : X.MemReads (.thread (h, i)) a bs := .inl ⟨pc, hr⟩
  have hlen : bs.length = 4 := by rw [← hb1]; exact (hX.rf _ _ bs hrd).1
  -- each byte
  have hbyte : ∀ k < 4, bs[k]? = some ((biasValue (Values.bIn p
      (biasOrg p t st (2 * u + w / 32)) (p.qOffset t.batch + t.row + 128 * st) t.head
      (2 * (w % 32) + k / 2) ρ)).byteAt (k % 2)) := by
    intro k hk
    have hwl := Values.bbox_writeLoc hbox hbase (x := 2 * (w % 32) + k / 2) (y := ρ)
      (z := k % 2) (by omega) hρ (by omega)
    have e1 : (2 * (w % 32) + k / 2) / 8 = w % 32 / 4 := by omega
    rw [e1] at hwl
    have hl : (⟨(biasBoxLoc L (cta L y) stF.val ((2 * u + w / 32) % 2)).space,
        (biasBoxLoc L (cta L y) stF.val ((2 * u + w / 32) % 2)).cta,
        (biasBoxLoc L (cta L y) stF.val ((2 * u + w / 32) % 2)).addr +
          (128 * ρ + 16 * (w % 32 / 4 ^^^ ρ % 8) + 2 * ((2 * (w % 32) + k / 2) % 8) +
            k % 2)⟩ : Loc) = a.loc.at k := by
      rw [hbl]
      simp only [biasBoxLoc, Loc.at, hloc, biasLoc, hyc, h4, Loc.mk.injEq, true_and]
      rw [haddr] at *
      simp only [Sh.base, Nat.mod_eq_of_lt hst]
      omega
    rw [hl] at hwl
    set l := a.loc.at k with hldef
    have hwr := Values.bbox_written hp hX hts ho hno hok.head hbox hwl
    have hwl' : TensorCopy.writeLoc sp (2 * (w % 32) + k / 2) ρ (k % 2) = some l := by
      rw [← hos]; exact hwl
    have hcov : a.Covers l := ⟨rfl, rfl, by simp [l, Loc.at], by simp [l, Loc.at]; omega⟩
    have hmbF : sp.mbar = (Mb.biasFull stF).loc L (cta L y) := hmb'
    have hlt0 : issues L X y j (.biasFull stF) / 2 < polls L X h i (.biasFull stF) := by
      rw [hcnt, hbp]; omega
    have hv := bias_rd_early hX ht hB hR hget hwl' hmbF h2 hr hb hcov hlt0
    have hlA : l.addr = a.loc.addr + k := by simp [l, Loc.at]
    have hlo : L.sharedBase + 166912 + 32768 * st + 16384 * (w / 32) ≤ l.addr ∧
        l.addr < L.sharedBase + 166912 + 32768 * st + 16384 * (w / 32) + 16384 := by
      rw [hlA, haddr]; omega
    have hlsp : l.space = .shared := by simp [l, Loc.at, hsp]
    have horder : ∀ w' fp bytes, X.MemWrites w' fp bytes → fp.Covers l →
        w' = .async (y, j) (.write (.load (2 * (w % 32) + k / 2) ρ (k % 2))) ∨
        modelCausality L X l w' (.async (y, j) (.write (.load (2 * (w % 32) + k / 2) ρ
          (k % 2)))) ∨
        modelCausality L X l (.thread (h, i)) w' := by
      intro w' fp bytes hw' hc'
      have hsp' : fp.loc.space = .shared := hc'.1.symm.trans hlsp
      obtain ⟨c1, c2, c3, c4⟩ := hc'
      cases Protocol.sh_intent hp hX ht hm hw'.intent hsp' with
      | allocWr hw'' h' he =>
        exfalso
        obtain ⟨hz4, hs4⟩ := h'
        rw [hs4] at c3 c4
        rw [hz4] at c4
        simp only at c3 c4
        omega
      | @statWr gg _ _ _ _ hw'' h' he =>
        exfalso
        obtain ⟨hz4, n, hn2, hs4⟩ := h'
        have := Protocol.softStage_lt hw''
        have := Protocol.row_lt (L := L) gg
        rw [hs4] at c3 c4
        rw [hz4] at c4
        simp only [statLoc] at c3 c4
        omega
      | @fstWr h' i' pc' a' bs' hw'' st' hf he =>
        exfalso
        obtain ⟨hz4, q', hq', w2, hw2, hl2⟩ := hf
        rw [hl2] at c3 c4
        rw [hz4] at c4
        simp only at c3 c4
        have := st'.isLt
        have := Protocol.row_lt (L := L) h'
        omega
      | @rowCp g' k' pc' sp' hw'' he =>
        exfalso
        obtain ⟨-, -, h3', h4'⟩ := Protocol.contains_bounds (by nofun)
          (ht.ld.kv_dst (Frame.lt_of_get hX he) hw'' he rfl l ⟨c1, c2, c3, c4⟩)
        simp only [Sh.base, Sh.size] at h3' h4'
        omega
      | @tmaWr g' k' pc' al' sp' x' y' z' a' hw'' he hz1 hl' st' hb' =>
        have hal : fp.loc = l := Protocol.loc_of_one hz1 ⟨c1, c2, c3, c4⟩
        rw [hal] at hl'
        rcases hb' with ⟨-, hq'⟩ | ⟨hm'', hc''⟩
        · exfalso
          rw [hal] at hq'
          obtain ⟨-, -, h3', h4'⟩ := Protocol.contains_bounds (by nofun) hq'
          simp only [Sh.base, Sh.size] at h3' h4'
          have := st'.isLt
          omega
        · rw [hal] at hc''
          obtain ⟨-, -, h3', h4'⟩ := Protocol.contains_bounds (by nofun) hc''
          simp only [Sh.base, Sh.size] at h3' h4'
          have hstF : st' = stF := Fin.ext (by have := st'.isLt; simp only [stF]; omega)
          subst hstF
          have hg' := Frame.lt_of_get hX he
          have hcy : cta L g' = cta L y :=
            (ht.ld.tma_cta hg' he hl').symm.trans (ht.ld.tma_cta hy hget hwl')
          have hgg : g' = y := by
            rw [bias_lane hX ht hg' he hm'', bias_lane hX ht hy hget hmbF, hcy]
          subst hgg
          rcases Nat.lt_trichotomy (issues L X g' k' (.biasFull stF) / 2) u with hlt | heq | hgt
          · right; left
            exact bias_cross hp hX ht hspin he hget hl' hwl' hm'' hmbF (by rw [hcnt]; omega)
          · left
            have hbx := hB hg' he hm'' hl'
            have hnn : issues L X g' k' (.biasFull stF) = issues L X g' j (.biasFull stF) := by
              rw [hcnt]
              have := Nat.mod_lt (issues L X g' k' (.biasFull stF)) (show 0 < 2 by decide)
              have e0 : stF.val = st := rfl
              obtain ⟨x1, x2⟩ := hbx
              obtain ⟨x3, x4⟩ := hlo
              rw [e0] at x1 x2
              simp only at heq ⊢
              omega
            have hkk : k' = j := nthEv_unique
              (p := issuesTo ((Mb.biasFull stF).loc L (cta L g'))) he (by simp [issuesTo, hm''])
              hget (by simp [issuesTo, hmbF]) hnn
            subst hkk
            have hee : (some ⟨pc', .tensorIssue al' sp'⟩ : Option Event) =
                some ⟨pcj, .tensorIssue al sp⟩ := he.symm.trans hget
            simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hee
            obtain ⟨-, -, rfl⟩ := hee
            obtain ⟨rfl, rfl, rfl⟩ := Protocol.writeLoc_inj hl' hwl'
            rfl
          · right; right
            exact bias_rd_late hp hX ht hspin hB hR he hl' hm'' h2 hr hb hcov (by rw [hbp]; omega)
    have hrv := read_byte_of_ordered_reuse hX hrd (k := k) (by omega) hwr
      (by simp [Acc.Covers, Loc.InRange, l, Loc.at]) hv horder
    simp only [wbyte] at hrv
    rw [← hldef, Nat.sub_self] at hrv
    simpa using hrv
  have bvb : ∀ o, (biasValue o).toBytes = [(biasValue o).byteAt 0, (biasValue o).byteAt 1] := by
    intro o; cases o <;> rfl
  apply List.ext_getElem?
  intro k
  by_cases hk : k < 4
  · rw [hbyte k hk, Values.bIn_rd hp hT hst hρ hval hu hw hguard, bvb, bvb]
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl <;> simp
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [bvb]; omega)]

end
end PTX.Kernels.TmlFa4Fwd.Proof.Orders.Bias

-- BEGIN kv2 (area ldmma, sub-agent kv): the loaders' page, row and address words

/-! # The loaders' page, row and address words (area `ldmma`)

The stores of a loader lane write a page word (stack offsets 96, 100), a row word (64, 68) or a
K/V row address (0, 8, 32, 40) (`StoreOk`); its local loads return the word of its last store at
the offset (`kv_load`, `kv_load_last`). So along the lane (`kv_inv`): the page word it holds is a
page (`PageW`), the row word is below 16 (`RowV`), and at the row shuffles and copies its two
address words are the halves of a K/V row address (`Halves`, `RowA`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g w : Nat}

/-! ### Word classes -/

/-- A page word. -/
@[expose] def PageW (p : Params) (x : BitVec 64) : Prop := x.toNat < p.pages ∧ x.toNat < 2 ^ 31

/-- A row word. -/
@[expose] def RowV (x : BitVec 64) : Prop := x.toNat < 16

/-- **The address of a K/V row.** -/
@[expose] def RowA (p : Params) (y : BitVec 64) : Prop :=
  ∃ lay, (lay = p.kLayout ∨ lay = p.vLayout) ∧ ∃ page < p.pages, ∃ h < p.kvHeads, ∃ r < 16,
    y.toNat = lay.base + 2 * (page * lay.pageStride + h * lay.headStride + r * lay.rowStride)

/-- The head bases of the setup words are a head's. -/
@[expose] def HeadOk (p : Params) (v : V) : Prop :=
  ∃ h < p.kvHeads,
    v.su.rd12.toNat = p.kLayout.base + 2 * (h * p.kLayout.headStride) ∧
    v.su.rd13.toNat = p.vLayout.base + 2 * (h * p.vLayout.headStride)

/-- The two words are the halves of a row's address. -/
@[expose] def Halves (p : Params) (x0 x1 : BitVec 64) : Prop :=
  ∃ y, RowA p y ∧ x0.toNat = y.toNat % 2 ^ 32 ∧ x1.toNat = y.toNat / 2 ^ 32

/-- What a store of a loader lane writes. -/
@[expose] def StoreOk (p : Params) (L : Launch) (g : Nat) (a : Acc) (bs : List Byte) : Prop :=
  ∃ o, a.loc = ⟨.local, g, L.localBase + o⟩ ∧
    ((o = 96 ∨ o = 100) ∧ a.size = 4 ∧ (∃ x, PageW p x ∧ bs = (Value.bits 32 x).toBytes) ∨
      (o = 64 ∨ o = 68) ∧ a.size = 4 ∧ (∃ x, RowV x ∧ bs = (Value.bits 32 x).toBytes) ∨
      (o = 0 ∨ o = 8 ∨ o = 32 ∨ o = 40) ∧ a.size = 8 ∧
        ∃ y, RowA p y ∧ bs = (Value.bits 64 y).toBytes)

/-- The lane's last store at offset `o` before position `k` is at `j`. -/
@[expose]
def LastAt (L : Launch) (X : Execution) (g k o j : Nat) (a : Acc) (bs : List Byte) : Prop :=
  j < k ∧ X.Writes (g, j) a bs ∧ a.loc = ⟨.local, g, L.localBase + o⟩ ∧
    ∀ j', j < j' → j' < k → ∀ a' bs', X.Writes (g, j') a' bs' →
      a'.loc ≠ ⟨.local, g, L.localBase + o⟩

/-- A lane with a store at an offset has a last one. -/
theorem kv_exists_last {k o j0 : Nat} {a0 : Acc} {bs0 : List Byte} (hj : j0 < k)
    (hw : X.Writes (g, j0) a0 bs0) (hl : a0.loc = ⟨.local, g, L.localBase + o⟩) :
    ∃ j a bs, LastAt L X g k o j a bs := by
  classical
  let P : Nat → Prop := fun j => j < k ∧ ∃ a bs, X.Writes (g, j) a bs ∧
    a.loc = ⟨.local, g, L.localBase + o⟩
  have hP : P (Nat.findGreatest P k) :=
    Nat.findGreatest_spec (P := P) hj.le ⟨hj, a0, bs0, hw, hl⟩
  obtain ⟨h1, a, bs, h2, h3⟩ := hP
  refine ⟨_, a, bs, h1, h2, h3, fun j' hj' hk a' bs' hw' hl' => ?_⟩
  exact Nat.findGreatest_is_greatest (P := P) hj' hk.le ⟨hk, a', bs', hw', hl'⟩

theorem LastAt.mono {k o j : Nat} {a : Acc} {bs : List Byte} (h : LastAt L X g k o j a bs)
    (hk : ∀ a' bs', ¬ X.Writes (g, k) a' bs') : LastAt L X g (k + 1) o j a bs := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by omega, h2, h3, fun j' hj hk' a' bs' hw => ?_⟩
  rcases Nat.lt_or_ge j' k with h | h
  · exact h4 j' hj h a' bs' hw
  · obtain rfl : j' = k := by omega
    exact (hk _ _ hw).elim

/-- **A local load of the loader returns bytes of the lane's last store at its offset.** -/
theorem kv_load_last (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    (hall : ∀ j < k, ∀ a bs, X.Writes (g, j) a bs → StoreOk p L g a bs)
    (hnr : ∀ j < k, ∀ a o n, ¬ X.Rmw (g, j) a o n)
    {a a' : Acc} {bs : List (Option Byte)} {bs' : List Byte} {o q j : Nat}
    (hr : X.Reads (g, k) a bs) (hl : a.loc = ⟨.local, g, L.localBase + o + q⟩) (hz : a.size = 4)
    (hL : LastAt L X g k o j a' bs')
    (hq : q = 0 ∨ q = 4 ∧ (o = 0 ∨ o = 8 ∨ o = 32 ∨ o = 40)) :
    ∀ i < 4, bs[i]? = some (bs'[q + i]?) := by
  obtain ⟨hjk, hw, hl', hmax⟩ := hL
  obtain ⟨o1, ho1, hsz⟩ := hall j hjk _ _ hw
  have ho : o1 = o := by
    rw [hl'] at ho1
    simp only [Loc.mk.injEq] at ho1
    omega
  subst o1
  intro i hi
  have hcov : a'.Covers (a.loc.at i) := by
    simp only [Acc.Covers, Loc.InRange, Loc.at, hl, hl', true_and]
    omega
  have h := Domain.local_read_byte hX hr hw (k := i) (by omega) hcov (by rw [hl]) hjk ?_
  · rw [h]
    simp only [wbyte, Loc.at, hl, hl']
    congr 2
    omega
  · intro j' d hacc hd
    by_contra hcon
    have hj1 : j < j' := by omega
    have hj2 : j' ≤ k := by omega
    rcases hacc with ⟨_, -, hf⟩ | ⟨bs2, hw2, -⟩ | ⟨_, _, hrm⟩
    · cases hf
    · rcases Nat.lt_or_ge j' k with hlt | hge
      · obtain ⟨o2, ho2, hsz2⟩ := hall j' hlt _ _ hw2
        have hne := hmax j' hj1 hlt _ _ hw2
        refine hne ?_
        rw [ho2]
        simp only [Acc.Covers, Loc.InRange, Loc.at, hl, ho2, true_and] at hd
        simp only [Loc.mk.injEq, true_and]
        omega
      · obtain rfl : j' = k := by omega
        obtain ⟨pc, e⟩ := hr
        obtain ⟨pc', e'⟩ := hw2
        rw [e] at e'
        cases e'
    · rcases Nat.lt_or_ge j' k with hlt | hge
      · exact hnr j' hlt _ _ _ hrm
      · obtain rfl : j' = k := by omega
        obtain ⟨pc, e⟩ := hr
        obtain ⟨pc', e'⟩ := hrm
        rw [e] at e'
        cases e'

/-- Four bytes of a 32-bit or 64-bit integer, in order. -/
theorem kv_rebuild_part {wd q : Nat} {y x : BitVec 64} {bs : List (Option Byte)}
    (hwd : wd = 32 ∧ q = 0 ∧ y.toNat < 2 ^ 32 ∨ wd = 64 ∧ (q = 0 ∨ q = 4))
    (hl : bs.length = 4)
    (hb : ∀ i < 4, bs[i]? = some ((Value.bits wd y).toBytes[q + i]?))
    (hx : rebuild 3 bs = .ok (.bits 32 x)) : x.toNat = y.toNat / 256 ^ q % 2 ^ 32 := by
  have hbs : bs = [some (.bits wd y, q), some (.bits wd y, q + 1), some (.bits wd y, q + 2),
      some (.bits wd y, q + 3)] := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 4
    · rw [hb i hi]
      rcases hwd with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl | rfl⟩ <;>
        rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  subst hbs
  have hle : littleEndianBits [some (.bits wd y, q), some (.bits wd y, q + 1),
      some (.bits wd y, q + 2), some (.bits wd y, q + 3)] =
      some (y.toNat / 256 ^ q % 256 + 256 * (y.toNat / 256 ^ (q + 1) % 256 + 256 *
        (y.toNat / 256 ^ (q + 2) % 256 + 256 * (y.toNat / 256 ^ (q + 3) % 256 + 256 * 0)))) := by
    rcases hwd with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl | rfl⟩ <;> rfl
  have key : ∀ v, rebuild 3 [some (.bits wd y, q), some (.bits wd y, q + 1),
      some (.bits wd y, q + 2), some (.bits wd y, q + 3)] = .ok v →
      v = .bits wd y ∧ wd = 32 ∧ q = 0 ∨
      v = .bits 32 (BitVec.ofNat 64 (y.toNat / 256 ^ q % 256 + 256 *
        (y.toNat / 256 ^ (q + 1) % 256 + 256 * (y.toNat / 256 ^ (q + 2) % 256 + 256 *
          (y.toNat / 256 ^ (q + 3) % 256 + 256 * 0))))) := by
    intro v hv
    unfold rebuild at hv
    split at hv
    · rename_i v0 rest heq
      simp only [List.cons.injEq, Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨⟨rfl, hq0⟩, -⟩ := heq
      split_ifs at hv with hc
      · simp only [pure, Except.pure, Except.ok.injEq] at hv
        subst hv
        rcases hwd with ⟨rfl, rfl, -⟩ | ⟨rfl, -⟩
        · exact .inl ⟨rfl, rfl, rfl⟩
        · exact absurd hc.1 (by simp [Value.bytes])
      · right
        unfold rebuild.halves at hv
        simp only [pure, Except.pure] at hv
        simp [intByte, rebuildBits, hle] at hv
        rw [← hv]; simp
    · right
      unfold rebuild.halves at hv
      simp only [pure, Except.pure] at hv
      simp [intByte, rebuildBits, hle] at hv
      rw [← hv]; simp
  rcases key _ hx with ⟨h1, rfl, rfl⟩ | h1
  · simp only [Value.bits.injEq, true_and] at h1
    subst h1
    rcases hwd with ⟨-, -, hy⟩ | ⟨h, -⟩
    · simp; omega
    · omega
  · simp only [Value.bits.injEq, true_and] at h1
    subst h1
    rw [BitVec.toNat_ofNat]
    rcases hwd with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl | rfl⟩ <;> norm_num <;> omega

/-! ### Row-address arithmetic -/

theorem kv_tb64 (x : BitVec 64) : (truncBits 64 x).toNat = x.toNat := by
  simp [truncBits, x.isLt]

theorem kv_tr64 (x : BitVec 64) : truncBits 64 x = x :=
  BitVec.eq_of_toNat_eq (kv_tb64 x)

theorem kv_heads_small (hp : Pre p L m) : p.heads ≤ 2 ^ 25 := by
  have hO := hp.ranges p.oRegion (by simp)
  change p.oBase + 512 * p.heads * p.totalQ ≤ 2 ^ 64 at hO
  have hr := hp.raggedBase
  rw [← Nat.mul_assoc] at hr
  omega

set_option maxRecDepth 100000 in
/-- The bytes of a row end inside the address space. -/
theorem kv_row_room (hp : Pre p L m) {lay : CacheLayout}
    (hl : lay = p.kLayout ∨ lay = p.vLayout) {page h r : Nat} (hpg : page < p.pages)
    (hh : h < p.kvHeads) (hr : r < 16) :
    lay.base + 2 * (page * lay.pageStride + h * lay.headStride + r * lay.rowStride) + 256 ≤
      2 ^ 64 := by
  have hR : lay.base + 2 * ((p.pages - 1) * lay.pageStride + (p.kvHeads - 1) * lay.headStride +
      15 * lay.rowStride + 128) ≤ 2 ^ 64 := by
    have := hp.ranges (lay.region p.pages p.kvHeads) (by
      rcases hl with rfl | rfl <;> simp [Params.inputRegions])
    exact this
  have h1 : page * lay.pageStride ≤ (p.pages - 1) * lay.pageStride :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : h * lay.headStride ≤ (p.kvHeads - 1) * lay.headStride :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : r * lay.rowStride ≤ 15 * lay.rowStride := Nat.mul_le_mul_right _ (by omega)
  omega

theorem kv_toNat_sx32 {x : BitVec 64} (h : x.toNat < 2 ^ 31) : (sx32 x).toNat = x.toNat := by
  have : toSigned 32 x = (x.toNat : Int) := by
    simp only [toSigned]
    rw [Nat.mod_eq_of_lt (by omega)]
    simp only [show x.toNat < 2 ^ (32 - 1) by omega, ↓reduceIte]
  simp only [sx32, this, kv_tb64, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  omega

/-- A base plus twice an offset, when it fits. -/
theorem kv_add_shl1 {b x : BitVec 64} {B o : Nat} (hb : b.toNat = B) (hx : x.toNat = o % 2 ^ 64)
    (hfit : B + 2 * o < 2 ^ 64) : (add64 b (shl64 x 1)).toNat = B + 2 * o := by
  have h1 : (i32 1).toNat = 1 := by decide
  simp only [add64, shl64, h1, show ¬ (1 ≥ 64) by decide, ↓reduceIte, r64, kv_tb64,
    BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hb, hx]
  omega

theorem kv_toNat_mul64 (s : Nat) (y : BitVec 64) :
    (mul64 (BitVec.ofNat 64 s) y).toNat = s * y.toNat % 2 ^ 64 := by
  simp only [mul64, r64, kv_tb64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem kv_toNat_mad64 (s : Nat) (y z : BitVec 64) :
    (mad64 (BitVec.ofNat 64 s) y z).toNat = (s * y.toNat + z.toNat) % 2 ^ 64 := by
  have h1 := kv_toNat_mul64 s y
  simp only [mul64, r64, kv_tr64] at h1
  simp only [mad64, r64, kv_tr64, BitVec.toNat_add, h1]
  omega

/-- **The address a pointer round stores is a row's.** -/
theorem kv_pt_row (hp : Pre p L m) {per : Per} {half : Bool} {v : V} (hH : HeadOk p v)
    (hpg : PageW p v.lp) (hr : RowV v.lr) :
    RowA p (add64 (if pk per half % 2 = 0 then v.su.rd12 else v.su.rd13)
      (shl64 (mad64 (BitVec.ofNat 64 (if pk per half % 2 = 0 then p.kLayout else
        p.vLayout).rowStride) (sx32 v.lr) (mul64 (BitVec.ofNat 64 (if pk per half % 2 = 0 then
          p.kLayout else p.vLayout).pageStride) (sx32 v.lp))) 1)) := by
  obtain ⟨h, hh, h12, h13⟩ := hH
  have key : ∀ lay base, (lay = p.kLayout ∨ lay = p.vLayout) →
      base.toNat = lay.base + 2 * (h * lay.headStride) →
      RowA p (add64 base (shl64 (mad64 (BitVec.ofNat 64 lay.rowStride) (sx32 v.lr)
        (mul64 (BitVec.ofNat 64 lay.pageStride) (sx32 v.lp))) 1)) := by
    intro lay base hl hbase
    have hroom := kv_row_room hp hl hpg.1 hh hr
    refine ⟨lay, hl, v.lp.toNat, hpg.1, h, hh, v.lr.toNat, hr, ?_⟩
    unfold RowV at hr
    rw [kv_add_shl1 hbase (o := lay.rowStride * v.lr.toNat + lay.pageStride * v.lp.toNat) ?_ ?_]
    · rw [Nat.mul_comm lay.rowStride, Nat.mul_comm lay.pageStride]; omega
    · rw [kv_toNat_mad64, kv_toNat_mul64, kv_toNat_sx32 hpg.2, kv_toNat_sx32 (by omega)]
      omega
    · rw [Nat.mul_comm lay.rowStride, Nat.mul_comm lay.pageStride]; omega
  by_cases hc : pk per half % 2 = 0
  · simp only [hc, ↓reduceIte]; exact key _ _ (.inl rfl) h12
  · simp only [hc, ↓reduceIte]; exact key _ _ (.inr rfl) h13

theorem kv_mulhi6_W {h : Nat} (hh : h < 2 ^ 26) :
    mulhi (W h) 715827883 = W (h / 6) := by
  have h1 : toSigned 32 (r32 (W h)) = h := by rw [r32_W (by omega)]; exact toSigned_W (by omega)
  have h2 : toSigned 32 (i32 715827883) = 715827883 := by decide
  simp only [mulhi, h1, h2, beq_self_eq_true, ↓reduceIte]
  have h3 : (h : Int) * 715827883 / 2 ^ 32 = ((h / 6 : Nat) : Int) := by omega
  rw [h3]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.ofInt_natCast, BitVec.toNat_ofNat, W]
  have h4 : h / 6 < 2 ^ 26 := by omega
  generalize h / 6 = q at h4
  rw [Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega)]

theorem kv_r751_W {h : Nat} (hh : h < 2 ^ 26) {v : V} (hv : v.co.head = W h) :
    (setup p L g v).r751 = W (h / 6) := by
  have hm := kv_mulhi6_W hh
  have hs : shru (W (h / 6)) 31 = W 0 := by
    have h31 : (i32 31).toNat = 31 := by decide
    apply BitVec.eq_of_toNat_eq
    simp only [shru, h31, show ¬ (31 ≥ 32) by decide, ↓reduceIte, BitVec.toNat_ushiftRight,
      r32_W (show h / 6 < 2 ^ 32 by omega), toNat_W (show h / 6 < 2 ^ 64 by omega),
      Nat.shiftRight_eq_div_pow]
    rw [toNat_W (by omega)]
    omega
  have h748 : (setup p L g v).r748 = W (h / 6) := by
    simp only [setup, hv, hm, hs]
    rw [add32_W (by omega)]; rfl
  have hlt : scmpi .lt .s (W h) 0 = false := by
    simp only [scmpi, PTX.compare]
    rw [r32_W (by omega), toSigned_W (by omega),
      show toSigned 32 (i32 0) = 0 by decide]
    simp
  have h109 : (setup p L g v).p109 = false := by
    simp only [setup, hv, hlt, Bool.false_and]
  have e : (setup p L g v).r751 = add32 (setup p L g v).r748
      (sel (setup p L g v).p109 (i32 (-1)) (i32 0)) := by simp only [setup]
  rw [e, h748, h109]
  rw [show sel false (i32 (-1)) (i32 0) = W 0 from rfl, add32_W (by omega)]
  rfl

/-- **The setup's head bases are a head's.** -/
theorem kv_head_setup (hp : Pre p L m) {v : V} {h : Nat} (hh : h < p.heads)
    (hv : v.co.head = W h) {v' : V} (hs : v'.su = setup p L g v) : HeadOk p v' := by
  have hh25 := kv_heads_small hp
  have hk : h / 6 < p.kvHeads := by unfold Params.heads at hh; omega
  have hb := kv_r751_W (p := p) (L := L) (g := g) (show h < 2 ^ 26 by omega) hv
  have h0 : 0 < p.pages := by have := hp.shape; omega
  have key : ∀ lay, lay = p.kLayout ∨ lay = p.vLayout → ∀ b : BitVec 64,
      b.toNat = lay.base → (add64 b (shl64 (mul64 (BitVec.ofNat 64 lay.headStride)
        (sext (W (h / 6)))) 1)).toNat = lay.base + 2 * (h / 6 * lay.headStride) := by
    intro lay hl b hbn
    have hroom := kv_row_room hp hl h0 hk (show 0 < 16 by decide)
    have := kv_add_shl1 (x := mul64 (BitVec.ofNat 64 lay.headStride) (sext (W (h / 6))))
      (o := h / 6 * lay.headStride) hbn (by
        rw [kv_toNat_mul64, sext_W (by omega), toNat_W (by omega), Nat.mul_comm]) (by omega)
    exact this
  have hbase : ∀ lay, lay = p.kLayout ∨ lay = p.vLayout →
      (BitVec.ofNat 64 lay.base).toNat = lay.base := by
    intro lay hl
    have hroom := kv_row_room hp hl h0 hk (show 0 < 16 by decide)
    rw [BitVec.toNat_ofNat]; omega
  refine ⟨h / 6, hk, ?_, ?_⟩
  · rw [hs, show (setup p L g v).rd12 = add64 (BitVec.ofNat 64 p.kLayout.base)
      (shl64 (mul64 (BitVec.ofNat 64 p.kLayout.headStride) (sext (setup p L g v).r751)) 1) by
        simp only [setup], hb]
    exact key _ (.inl rfl) _ (hbase _ (.inl rfl))
  · rw [hs, show (setup p L g v).rd13 = add64 (BitVec.ofNat 64 p.vLayout.base)
      (shl64 (mul64 (BitVec.ofNat 64 p.vLayout.headStride) (sext (setup p L g v).r751)) 1) by
        simp only [setup], hb]
    exact key _ (.inr rfl) _ (hbase _ (.inr rfl))

theorem kv_pgIdx_W {a : Nat} (ha : a < 2 ^ 32) : pgIdx (W a) = W (a / 16) := by
  have hm : mul64 (BitVec.ofNat 64 1) (zext (W a)) = W a := by
    apply BitVec.eq_of_toNat_eq
    simp only [mul64, r64, zext, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_mul]
    simp
    omega
  have hh : hiWord (W a) = W 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [hiWord, truncBits, W, BitVec.toNat_ofNat]
    rw [Nat.div_eq_of_lt (by omega)]
    simp
  have hs : sub32 (W a) (W 0) = W a := by rw [sub32_W (by omega) (by omega)]; rfl
  have h1 := Rd.shrur_W (a := a) (n := 1) (by omega) (by omega)
  have h3 := Rd.shrur_W (a := a / 2) (n := 3) (by omega) (by omega)
  have ha2 : add32 (W (a / 2 ^ 1)) (W 0) = W (a / 2) := by rw [add32_W (by omega)]; rfl
  simp only [pgIdx, hm, hh, hs]
  rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, h1, ha2,
    show (3 : Int) = ((3 : Nat) : Int) from rfl, h3]
  congr 1
  omega

/-- The row word a page round stores is below 16. -/
theorem kv_row_rem (x : BitVec 64) (h : x.toNat < 2 ^ 32) :
    RowV (sub32 x (mul32 (pgIdx x) (i32 16))) := by
  rw [eq_W x, kv_pgIdx_W h]
  have h16 : i32 16 = W 16 := rfl
  rw [h16, mul32_W (by omega) (by omega) (by omega), sub32_W (by omega) h]
  unfold RowV
  rw [toNat_W (by omega)]
  omega

/-! ### What a loader step does to the page, row and address words -/

/-- A site of a packet after its address load. -/
@[expose] def isRow : Site → Bool
  | .xl .. | .xh .. | .cp .. => true
  | _ => false

/-- The stack offset a packet half's address load reads. -/
@[expose] def lwO (per : Per) (b : Bool) (h : Fin 2) : Nat := Rd.pkB per b + 8 * h.val

set_option hygiene false in
/-- Unfold a loader step to its successor states. -/
macro "kv_unfold" : tactic => `(tactic| (
  rcases d with ⟨s, v, kk⟩
  obtain ⟨pc, kind⟩ := e
  cases s
  all_goals simp only [succ, word32, scAt, D.mk', pgEnter, D.iteS, D.ite, pkStart, afterArrive,
    groupEnd, teNext, teElected, afterPrime, afterWarm, afterTail, warmEnd, steadyEnd, passStart,
    toExit, dwNext, scanExit, loopHead, afterTotal, afterTiles, withSetup] at hn
  all_goals (repeat' split at hn)
  all_goals simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn
  all_goals try subst hn))

theorem kv_step_pw {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d')) :
    d'.v.pw = d.v.pw ∨ d'.v.pw = i32 0 ∨ ((∃ per it, d.site = .pgLd per it) ∧
      ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (.bits 32 d'.v.pw)) := by
  kv_unfold
  all_goals first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr ⟨⟨_, _, rfl⟩, _, _, rfl, ‹_›⟩)

theorem kv_step_lp {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d')) :
    d'.v.lp = d.v.lp ∨ ((∃ per hv it, d.site = .ptP per hv it) ∧
      ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (.bits 32 d'.v.lp)) := by
  kv_unfold
  all_goals first
    | exact .inl rfl
    | exact .inr ⟨⟨_, _, _, rfl⟩, _, _, rfl, ‹_›⟩

theorem kv_step_lr {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d')) :
    d'.v.lr = d.v.lr ∨ ((∃ per hv it, d.site = .ptR per hv it) ∧
      ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (.bits 32 d'.v.lr)) := by
  kv_unfold
  all_goals first
    | exact .inl rfl
    | exact .inr ⟨⟨_, _, _, rfl⟩, _, _, rfl, ‹_›⟩

theorem kv_step_mid {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    {per : Per} {b : Bool} {h : Fin 2} (hs : d'.site = .lw per b h) (hk : d'.k.val = 1) :
    d.site = .lw per b h ∧ d.k.val = 0 ∧
      ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (.bits 32 d'.v.l0) := by
  kv_unfold
  all_goals simp only [reduceCtorEq, Site.lw.injEq] at hs
  all_goals first
    | (simp at hk; done)
    | (obtain ⟨rfl, rfl, rfl⟩ := hs; exact ⟨rfl, by omega, _, _, rfl, ‹_›⟩)

theorem kv_step_row {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    (h' : isRow d'.site = true) :
    (isRow d.site = true ∧ d'.v.l0 = d.v.l0 ∧ d'.v.l1 = d.v.l1) ∨
      ((∃ per b h, d.site = .lw per b h) ∧ d.k.val = 1 ∧ d'.v.l0 = d.v.l0 ∧
        ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (.bits 32 d'.v.l1)) := by
  kv_unfold
  all_goals first
    | (simp [isRow] at h'; done)
    | exact .inl ⟨rfl, rfl, rfl⟩
    | exact .inr ⟨⟨_, _, _, rfl⟩, by show kk.val = 1; have := kk.isLt; omega, rfl, _, _, rfl, ‹_›⟩

/-! ### The stores of a loader lane -/

open TraceScan TraceSched in
/-- **The setup's head bases at a tile load are a head's** (the reference setup, the CTA's tile's
head). -/
theorem kv_head_ok (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} {b : Bool} (hS : Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .loader b)
    (hrb : ∀ k, RecvBefore L X S g k) {k : Nat} {d : D} {e : Event}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) (hb : (bc d.site).isSome = true) :
    HeadOk p d.v := by
  have hI := Local.inputWords hp hX
  have hU : UsedK p X := fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he
  obtain ⟨hF, -⟩ := fits_at hp hX hI hU hS hg hr hσ (hrb k) he hub
  obtain ⟨-, hFit, hsu, -⟩ := (lfits_blk hb).mp hF
  have hFit' := hFit
  simp only [Fits, toE, siteE_blk _ hb] at hFit'
  obtain ⟨R, bal, ⟨⟨hPk, -⟩, -, -⟩, -⟩ := hFit'
  have hc : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  obtain ⟨bq, hW, -⟩ := pick_vals hp hc hPk.pre
  have hT := Thread.tileMap_eq (L := L) hc hW
  obtain ⟨-, -, -, -, -, -, hcoF⟩ := (scan_tile hp hc).1 _ hT
  obtain ⟨-, hhead, -, -⟩ := hcoF g rfl
  have hcta : Loader.ctaW L g = Epilogue.ctaW L g := TraceSoft.cta_eq hp hg false
  have hEh : (Loader.coords p L g (schedRef p (g / L.block))).head =
      (Epilogue.coords p L g (chosenD p (g / L.block) (endR p (g / L.block) false)
        (balv p (g / L.block) false (endR p (g / L.block) false)))).head := by
    simp only [Loader.coords, Epilogue.coords, schedRef, chosenD, hcta]
  have hok := (Thread.tileOk hp hT).2.head
  exact kv_head_setup hp hok (hEh.trans hhead) hsu

/-- **A store of a loader state with page, row and head words** writes a word of its class. -/
theorem kv_store_ok (hp : Pre p L m) {d : D} {e : Event} (hev : Ev p L g w d e)
    (hpw : PageW p d.v.pw) (hlp : PageW p d.v.lp) (hlr : RowV d.v.lr)
    (hH : (bc d.site).isSome = true → HeadOk p d.v) {a : Acc} {bs : List Byte}
    (hk : e.kind = .wr a bs) : StoreOk p L g a bs := by
  have hlb := hp.localMemory.2.1
  rcases d with ⟨s, v, kk⟩
  cases s
  case pgSt per it =>
    simp only [Ev] at hev
    rcases hev with ⟨v', hv, he⟩ | ⟨f, he⟩ <;> rw [hk] at he <;> cases he
    rw [storeValue_of_bytes (by simp [Value.bytes])] at hv
    cases hv
    have h4 := Rd.wu4 it
    have hit := it.isLt
    refine ⟨96 + 4 * it.val, ?_, .inl ⟨by omega, rfl, _, hpw, rfl⟩⟩
    simp only [lacc, Loc.at, Nat.mul_zero, Nat.add_zero,
      Rd.addr_lb (c := 96) (S := wideU4 (i32 ((it.val : Nat) : Int))) hlb (by rw [h4]; omega),
      h4, Loc.mk.injEq, true_and]
    omega
  case rwSt per it =>
    simp only [Ev] at hev
    rcases hev with ⟨v', hv, he⟩ | ⟨f, he⟩ <;> rw [hk] at he <;> cases he
    rw [storeValue_of_bytes (by simp [Value.bytes])] at hv
    cases hv
    have h4 := Rd.wu4 it
    have hit := it.isLt
    have hr0 : (row0 p L g v per it).toNat < 2 ^ 32 := by
      cases per <;> simp only [row0, add32, truncBits, BitVec.toNat_ofNat] <;> omega
    refine ⟨64 + 4 * it.val, ?_, .inr (.inl ⟨by omega, rfl, _, kv_row_rem _ hr0, rfl⟩)⟩
    simp only [lacc, Loc.at, Nat.mul_zero, Nat.add_zero,
      Rd.addr_lb (c := 64) (S := wideU4 (i32 ((it.val : Nat) : Int))) hlb (by rw [h4]; omega),
      h4, Loc.mk.injEq, true_and]
    omega
  case ptS per half it =>
    simp only [Ev] at hev
    rcases hev with ⟨v', hv, he⟩ | ⟨f, he⟩ <;> rw [hk] at he <;> cases he
    rw [storeValue_of_bytes (by simp [Value.bytes])] at hv
    cases hv
    have hdst : (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0) =
        lb L (Rd.pkB per half) := by unfold Rd.pkB; split_ifs <;> rfl
    have h8 := Rd.shl3 it
    have hit := it.isLt
    have hB : Rd.pkB per half = 0 ∨ Rd.pkB per half = 32 := by
      unfold Rd.pkB; split_ifs <;> simp
    refine ⟨Rd.pkB per half + 8 * it.val, ?_, .inr (.inr ⟨by omega, rfl, _,
      kv_pt_row hp (hH (by cases per <;> rfl)) hlp hlr, rfl⟩)⟩
    simp only [hdst, lacc, Loc.at, Nat.mul_zero, Nat.add_zero,
      Rd.addr_lb (c := Rd.pkB per half) (S := shl64 (m64 ((it.val : Nat) : Int)) 3) hlb
        (by rw [h8]; omega), h8, Loc.mk.injEq, true_and]
    omega
  case word sk => cases sk <;> simp [Ev, hk] at hev
  all_goals simp [Ev, hk] at hev

/-- **A local load of a loader lane at a slot it stored** reads bytes of its last store there. -/
theorem kv_load (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    (hall : ∀ j < k, ∀ a bs, X.Writes (g, j) a bs → StoreOk p L g a bs)
    (hnr : ∀ j < k, ∀ a o n, ¬ X.Rmw (g, j) a o n) {o q : Nat}
    (ho : o = 96 ∨ o = 100 ∨ o = 64 ∨ o = 68 ∨ o = 0 ∨ o = 8 ∨ o = 32 ∨ o = 40)
    (hN : Rd.Wrote X g k (Rd.lb8 L g o)) {pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hl : a.loc = ⟨.local, g, L.localBase + o + q⟩)
    (hz : a.size = 4) (hq : q = 0 ∨ q = 4 ∧ (o = 0 ∨ o = 8 ∨ o = 32 ∨ o = 40)) :
    ∃ j a' bs', LastAt L X g k o j a' bs' ∧ StoreOk p L g a' bs' ∧ bs.length = 4 ∧
      ∀ i < 4, bs[i]? = some (bs'[q + i]?) := by
  obtain ⟨j0, hj0, dst, written, hw, hcv⟩ := hN
  obtain ⟨o', hl', hcls⟩ := hall j0 hj0 _ _ hw
  have ho' : o' = o := by
    simp only [Acc.Covers, Loc.InRange, hl'] at hcv
    rcases hcls with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> rw [h2] at hcv <;> omega
  subst ho'
  obtain ⟨j, a', bs', hL⟩ := kv_exists_last hj0 hw hl'
  have hr : X.Reads (g, k) a bs := ⟨pc, he⟩
  have hlen := (hX.rf (.thread (g, k)) a bs (Or.inl hr)).1
  exact ⟨j, a', bs', hL, hall j hL.1 _ _ hL.2.1, by omega,
    kv_load_last hX hall hnr hr hl hz hL hq⟩

/-- **The page, row and address words of a loader lane's state before position `k`**, and the
lane's stores before it. -/
structure KvInv (p : Params) (L : Launch) (X : Execution) (g k : Nat) (d : D) : Prop where
  st : ∀ j < k, ∀ a bs, X.Writes (g, j) a bs → StoreOk p L g a bs
  nr : ∀ j < k, ∀ a o n, ¬ X.Rmw (g, j) a o n
  pw : PageW p d.v.pw
  lp : PageW p d.v.lp
  lr : RowV d.v.lr
  mid : ∀ per b h, d.site = .lw per b h → d.k.val = 1 → ∃ j a y, RowA p y ∧
    LastAt L X g k (lwO per b h) j a (Value.bits 64 y).toBytes ∧
      d.v.l0.toNat = y.toNat % 2 ^ 32
  row : isRow d.site = true → Halves p d.v.l0 d.v.l1

/-- Two last stores at an offset are one. -/
theorem LastAt.unique {k o j j' : Nat} {a a' : Acc} {bs bs' : List Byte}
    (h : LastAt L X g k o j a bs) (h' : LastAt L X g k o j' a' bs') : a = a' ∧ bs = bs' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  obtain rfl : j = j' := by
    rcases Nat.lt_trichotomy j j' with hlt | rfl | hlt
    · exact (h4 j' hlt h1' _ _ h2' h3').elim
    · rfl
    · exact (h4' j hlt h1 _ _ h2 h3).elim
  obtain ⟨pc, e⟩ := h2
  obtain ⟨pc', e'⟩ := h2'
  rw [e] at e'
  cases e'
  exact ⟨rfl, rfl⟩

theorem kv_pageW0 (hp : Pre p L m) : PageW p (i32 0) := by
  have := hp.shape
  have h0 : (i32 0).toNat = 0 := rfl
  exact ⟨by rw [h0]; omega, by rw [h0]; omega⟩

open TraceScan TraceSched in
/-- A page-table load of a loader lane returns a page word. -/
theorem kv_pg_page (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} {b : Bool} (hS : Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .loader b)
    (hrb : ∀ k, RecvBefore L X S g k) {k : Nat} {d : D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    {per : Per} {it : Fin 2} (hs : d.site = .pgLd per it) {pc : Nat} {a : Acc}
    {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) {x : BitVec 64}
    (hx : rebuild 3 bs = .ok (.bits 32 x)) : PageW p x := by
  have hI := Local.inputWords hp hX
  have hU : UsedK p X := fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he
  have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨bq, hb, hch, hrd, hu, hr0⟩ := pg_facts hp hX hI hU hS hg hr hσ (hrb k) hlen hs
  have h := Rd.page_read hp hX (Local.pageWords hp hX) hσ he hs hb hch hrd hu hr0 rfl
  rw [h] at hx
  simp only [Except.ok.injEq, Value.bits.injEq, true_and] at hx
  subst hx
  have hkl := (hp.lengths bq hb).2.2
  have hq : (row0 p L g d.v per it).toNat / 16 < (p.kLength bq + 15) / 16 := by
    have hrow := Rd.pg_rowCond k d hlen.le hσ per it hs
    generalize hR : (row0 p L g d.v per it).toNat = r at hr0
    have hrW : row0 p L g d.v per it = W r := by rw [← hR]; exact eq_W _
    have hlt : r < p.kLength bq := by
      unfold rowCond at hrow
      split_ifs at hrow
      · rw [hrW, hu, scmp_ge_W hr0 (by omega)] at hrow; simpa using hrow
      · rw [geW_eq, hrW, hu, scmp_ge_W hr0 (by omega)] at hrow; simpa using hrow
    omega
  obtain ⟨h1, h2⟩ := (hp.pageTable bq hb).2 _ hq
  have : (BitVec.ofNat 64 (p.page bq ((row0 p L g d.v per it).toNat / 16))).toNat =
      p.page bq ((row0 p L g d.v per it).toNat / 16) := by
    rw [BitVec.toNat_ofNat]; omega
  exact ⟨by rw [this]; exact h1, by rw [this]; exact h2⟩

open TraceScan TraceSched in
/-- **A loader lane's page, row and address words** at every followed state. -/
theorem kv_inv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} {b : Bool} (hS : Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .loader b)
    (hrb : ∀ k, RecvBefore L X S g k) :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
      KvInv p L X g k d := by
  have hlb := hp.localMemory.2.1
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b)
    (fun d k => KvInv p L X g k d) ?_ ?_
  · intro k s e hσ he h1
    have hstart : ∀ j < k + 1, ∀ {ev : Event}, X.get (g, j) = some ev →
        (∀ a bs, ev.kind ≠ .wr a bs) ∧ ∀ a o n, ev.kind ≠ .rmw a o n := by
      intro j hj ev hev
      obtain ⟨s', hs'⟩ := Thread.inl_le hσ (show j ≤ k by omega)
      refine ⟨fun a bs hk' => ?_, fun a o n hk' => ?_⟩ <;>
      · have hub : ∀ f, ev.kind ≠ .ub f := by rw [hk']; intro f h; cases h
        rcases TraceStart.start_kind hp hX hg hev hub ⟨s', hs'⟩ with
          ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> rw [hk'] at h <;> cases h
    show KvInv p L X g (k + 1) (D.mk' .setmax {})
    refine ⟨fun j hj a bs ⟨pc, hw⟩ => absurd rfl ((hstart j hj hw).1 a bs),
      fun j hj a o n ⟨pc, hw⟩ => absurd rfl ((hstart j hj hw).2 a o n),
      kv_pageW0 hp, kv_pageW0 hp, (by unfold RowV; decide), (fun _ _ _ h => by cases h),
      (fun h => by simp [isRow] at h)⟩
  · intro k d e d' hσ hP he hn
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hn' : succ p L g (wOf b) d e = some (some d') := hn
    -- the event, when not undefined behaviour
    have hev : ∀ (_ : ∀ f, e.kind ≠ .ub f), Ev p L g (wOf b) d e := fun hub => by
      obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := Thread.fires hp hX he hub hσ
      exact Loader.shape hp hi hat hc hf
    have hN := Rd.need_inv hp hX k d hk.le hσ hk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj a bs hw
      rcases Nat.lt_or_ge j k with hjk | hjk
      · exact hP.st j hjk a bs hw
      · obtain rfl : j = k := by omega
        obtain ⟨pc, hw⟩ := hw
        rw [he] at hw
        cases hw
        have hub : ∀ f, Kind.wr a bs ≠ .ub f := fun f h => by cases h
        have hE := hev hub
        exact kv_store_ok hp hE hP.pw hP.lp hP.lr
          (fun hb => kv_head_ok hp hX hS hg hr hrb hσ he hub hb) rfl
    · intro j hj a o n hrm
      rcases Nat.lt_or_ge j k with hjk | hjk
      · exact hP.nr j hjk a o n hrm
      · obtain rfl : j = k := by omega
        obtain ⟨pc, hw⟩ := hrm
        rw [he] at hw
        cases hw
        exact Rd.ev_no_rmw (hev fun f h => by cases h) rfl
    · rcases kv_step_pw hn' with h | h | ⟨⟨per, it, hs⟩, a, bs, hk', hx⟩
      · rw [h]; exact hP.pw
      · rw [h]; exact kv_pageW0 hp
      · obtain ⟨pc, kd⟩ := e
        simp only at hk'
        subst hk'
        exact kv_pg_page hp hX hS hg hr hrb hσ hs he hx
    · rcases kv_step_lp hn' with h | ⟨⟨per, hv, it, hs⟩, a, bs, hk', hx⟩
      · rw [h]; exact hP.lp
      · obtain ⟨pc, kd⟩ := e
        simp only at hk'
        subst hk'
        have hE := hev fun f h => by cases h
        rcases d with ⟨s, dv, kk⟩
        simp only at hs
        subst hs
        simp only [Ev, Kind.rd.injEq] at hE
        obtain ⟨_, rfl, -⟩ := hE
        have h2 := Rd.shl2 it
        have hit := it.isLt
        obtain ⟨j, a', bs', hL, hO, hl4, hb⟩ := kv_load (p := p) hX hP.st hP.nr
          (o := 96 + 4 * it.val) (q := 0) (by omega) (hN _ (by simp only [Rd.Need]; omega)) he
          (by simp only [lacc, Loc.at, Nat.mul_zero, Nat.add_zero, Rd.addr_lb (c := 96)
                (S := shl64 (m64 ((it.val : Nat) : Int)) 2) hlb (by rw [h2]; omega), h2]
              simp only [Loc.mk.injEq, true_and]; omega)
          rfl (.inl rfl)
        obtain ⟨o', hl', hcls⟩ := hO
        have ho' : o' = 96 + 4 * it.val := by
          rw [hL.2.2.1] at hl'; simp only [Loc.mk.injEq] at hl'; omega
        rcases hcls with ⟨-, -, x, hx', rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
        · have := kv_rebuild_part (.inl ⟨rfl, rfl, by unfold PageW at hx'; omega⟩) hl4 hb hx
          unfold PageW at hx' ⊢
          simp only [Nat.pow_zero, Nat.div_one] at this
          omega
        · omega
        · omega
    · rcases kv_step_lr hn' with h | ⟨⟨per, hv, it, hs⟩, a, bs, hk', hx⟩
      · rw [h]; exact hP.lr
      · obtain ⟨pc, kd⟩ := e
        simp only at hk'
        subst hk'
        have hE := hev fun f h => by cases h
        rcases d with ⟨s, dv, kk⟩
        simp only at hs
        subst hs
        simp only [Ev, Kind.rd.injEq] at hE
        obtain ⟨_, rfl, -⟩ := hE
        have h2 := Rd.shl2 it
        have hit := it.isLt
        obtain ⟨j, a', bs', hL, hO, hl4, hb⟩ := kv_load (p := p) hX hP.st hP.nr
          (o := 64 + 4 * it.val) (q := 0) (by omega) (hN _ (by simp only [Rd.Need]; omega)) he
          (by simp only [lacc, Loc.at, Nat.mul_zero, Nat.add_zero, Rd.addr_lb (c := 64)
                (S := shl64 (m64 ((it.val : Nat) : Int)) 2) hlb (by rw [h2]; omega), h2]
              simp only [Loc.mk.injEq, true_and]; omega)
          rfl (.inl rfl)
        obtain ⟨o', hl', hcls⟩ := hO
        have ho' : o' = 64 + 4 * it.val := by
          rw [hL.2.2.1] at hl'; simp only [Loc.mk.injEq] at hl'; omega
        rcases hcls with ⟨h1, -⟩ | ⟨-, -, x, hx', rfl⟩ | ⟨h1, -⟩
        · omega
        · have := kv_rebuild_part (.inl ⟨rfl, rfl, by unfold RowV at hx'; omega⟩) hl4 hb hx
          unfold RowV at hx' ⊢
          simp only [Nat.pow_zero, Nat.div_one] at this
          omega
        · omega
    · intro per bb h hs' hk1
      obtain ⟨hs, hk0, a, bs, hk', hx⟩ := kv_step_mid hn' hs' hk1
      obtain ⟨pc, kd⟩ := e
      simp only at hk'
      subst hk'
      have hE := hev fun f h => by cases h
      have hnw : ∀ a' bs', ¬ X.Writes (g, k) a' bs' := fun a' bs' ⟨pc', hw⟩ => by
        rw [he] at hw; cases hw
      have hB : Rd.pkB per bb = 0 ∨ Rd.pkB per bb = 32 := by
        unfold Rd.pkB; split_ifs <;> simp
      have hdst : (if pk per bb = 2 ∨ pk per bb = 4 then lb L 32 else lb L 0) =
          lb L (Rd.pkB per bb) := by unfold Rd.pkB; split_ifs <;> rfl
      have hoff : (if h.val = 0 then (0 : Int) else 8) = 0 ∨
          (if h.val = 0 then (0 : Int) else 8) = 8 := by split_ifs <;> simp
      have hO : (if h.val = 0 then (0 : Int) else 8).toNat = 8 * h.val := by
        have := h.isLt
        split_ifs with h0 <;> simp <;> omega
      have hhl := h.isLt
      rcases d with ⟨s, dv, kk⟩
      simp only at hs hk0
      subst hs
      have hkk : kk = 0 := Fin.ext hk0
      subst hkk
      simp only [Ev, Kind.rd.injEq, hdst] at hE
      obtain ⟨_, rfl, -⟩ := hE
      obtain ⟨j, a', bs', hL, hO', hl4, hb⟩ := kv_load (p := p) hX hP.st hP.nr
        (o := lwO per bb h) (q := 0) (by unfold lwO; omega)
        (hN _ (by simp only [Rd.Need, lwO]; omega)) he
        (by simp only [lacc, Loc.at, Nat.mul_zero, Nat.add_zero,
              Rd.addr_off (c := Rd.pkB per bb) hlb hoff (by omega),
              hO, lwO, Loc.mk.injEq, true_and, Fin.val_zero]; omega)
        rfl (.inl rfl)
      obtain ⟨o', hl', hcls⟩ := hO'
      have ho' : o' = lwO per bb h := by
        rw [hL.2.2.1] at hl'; simp only [Loc.mk.injEq] at hl'; omega
      rcases hcls with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, y, hy, rfl⟩
      · unfold lwO at ho'; omega
      · unfold lwO at ho'; omega
      · have := kv_rebuild_part (.inr ⟨rfl, .inl rfl⟩) hl4 hb hx
        refine ⟨j, a', y, hy, hL.mono hnw, ?_⟩
        simp only [Nat.pow_zero, Nat.div_one] at this
        exact this
    · intro h'
      rcases kv_step_row hn' h' with ⟨h1, h2, h3⟩ | ⟨⟨per, bb, h, hs⟩, hk1, hl0, a, bs, hk', hx⟩
      · rw [h2, h3]; exact hP.row h1
      · obtain ⟨j0, a0, y, hy, hL0, hl0'⟩ := hP.mid per bb h hs hk1
        obtain ⟨pc, kd⟩ := e
        simp only at hk'
        subst hk'
        have hE := hev fun f h => by cases h
        have hB : Rd.pkB per bb = 0 ∨ Rd.pkB per bb = 32 := by
          unfold Rd.pkB; split_ifs <;> simp
        have hdst : (if pk per bb = 2 ∨ pk per bb = 4 then lb L 32 else lb L 0) =
            lb L (Rd.pkB per bb) := by unfold Rd.pkB; split_ifs <;> rfl
        have hoff : (if h.val = 0 then (0 : Int) else 8) = 0 ∨
            (if h.val = 0 then (0 : Int) else 8) = 8 := by split_ifs <;> simp
        have hO : (if h.val = 0 then (0 : Int) else 8).toNat = 8 * h.val := by
          have := h.isLt
          split_ifs with h0 <;> simp <;> omega
        have hhl := h.isLt
        rcases d with ⟨s, dv, kk⟩
        simp only at hs hk1
        subst hs
        have hkk : kk = 1 := Fin.ext hk1
        subst hkk
        simp only [Ev, Kind.rd.injEq, hdst] at hE
        obtain ⟨_, rfl, -⟩ := hE
        obtain ⟨j, a', bs', hL, -, hl4, hb⟩ := kv_load (p := p) hX hP.st hP.nr
          (o := lwO per bb h) (q := 4) (by unfold lwO; omega)
          (hN _ (by simp only [Rd.Need, lwO]; omega)) he
          (by simp only [lacc, Loc.at, Rd.addr_off (c := Rd.pkB per bb) hlb hoff (by omega), hO,
                lwO, Loc.mk.injEq,
                true_and, Fin.val_one]; omega)
          rfl (.inr ⟨rfl, by unfold lwO; omega⟩)
        obtain ⟨-, rfl⟩ := hL0.unique hL
        have := kv_rebuild_part (.inr ⟨rfl, .inr rfl⟩) hl4 hb hx
        refine ⟨y, hy, by rw [hl0]; exact hl0', ?_⟩
        rw [this]
        have := y.isLt
        omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

-- END kv2

-- BEGIN kv3 (area ldmma, sub-agent kv): `LdValues.kv_any`

/-! # The loaders' row copies read K/V rows (area `ldmma`)

A loader lane's row shuffle receives (`ShflOk`) the operand of the same packet's row shuffle of
its source lane, at the same position (`kv_recv`, from the shuffle positions `kv_shc_pos`; the
source cannot have exited before it, `kv_exit_pos`); the source's low and high shuffles are
consecutive (`kv_next_xl`), so at a row copy the two received words are the halves of one K/V
row address (`kv_rcv`, with `kv_inv`), and the copy reads 0 or 16 bytes (`kv_cp_size`) of that
row (`kv_any`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g w : Nat}

/-! ### Where a loader lane's shuffles are -/

/-- The shuffles of a loader lane before the tile's loads: the startup's three and the first
pass's (`3 + 7 (R + 1) + selN bal` at the first pass's end `R`, ballot `bal`). -/
@[expose] def kvBase (p : Params) (c : Nat) : Nat :=
  3 + 7 * (TraceScan.endR p c false + 1) +
    TraceScan.selN (TraceScan.balv p c false (TraceScan.endR p c false))

open TraceScan TraceSched in
/-- The shuffles before a scan site's shuffle: in the first pass, before `kvBase`; in the
second, past it. -/
theorem kv_fits_ns (hp : Pre p L m) {e : Epilogue.D} {ns nv : Nat} (hF : Fits p L g e ns nv)
    (hs : (∃ k, e.site = .down k) ∨ (∃ k j, e.site = .up k j) ∨ (∃ k, e.site = .total k) ∨
      (∃ l, e.site = .pre l) ∨ (∃ l, e.site = .tiles l)) :
    (Corr.eLate e.site = false → ns < kvBase p (g / L.block)) ∧
      (Corr.eLate e.site = true → picks p (g / L.block) = true ∧
        kvBase p (g / L.block) ≤ ns) := by
  have hsel := selN_pos (balv p (g / L.block) false (endR p (g / L.block) false))
  have hps2 : ∀ {n0 v0}, PassStart p (g / L.block) true n0 v0 →
      picks p (g / L.block) = true ∧ kvBase p (g / L.block) ≤ n0 := by
    intro n0 v0 h
    simp only [PassStart, ↓reduceIte] at h
    obtain ⟨R, bal, hpk, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl, hp'⟩ := picked_eq hp hpk
    exact ⟨hp', by unfold kvBase; omega⟩
  rcases hs with ⟨k, hs⟩ | ⟨k, j, hs⟩ | ⟨k, hs⟩ | ⟨l, hs⟩ | ⟨l, hs⟩ <;>
    simp only [Fits, hs] at hF <;> simp only [Corr.eLate, hs]
  · obtain ⟨r, n0, v0, hP, hR, hns, -⟩ := hF
    have hle := end_reached hp hR.1
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · rw [hk] at hP hle; obtain ⟨rfl, -⟩ := NextLag.pl_start1 hP; unfold kvBase; omega
    · rw [hk] at hP; obtain ⟨h1, h2⟩ := hps2 hP; exact ⟨h1, by omega⟩
  · obtain ⟨r, n0, v0, hP, hR, hns, -⟩ := hF
    have hle := end_reached hp hR.1
    have := j.isLt
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · rw [hk] at hP hle; obtain ⟨rfl, -⟩ := NextLag.pl_start1 hP; unfold kvBase; omega
    · rw [hk] at hP; obtain ⟨h1, h2⟩ := hps2 hP; exact ⟨h1, by omega⟩
  · obtain ⟨r, n0, v0, hP, hR, hns, -⟩ := hF
    have hle := end_reached hp hR.1
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · rw [hk] at hP hle; obtain ⟨rfl, -⟩ := NextLag.pl_start1 hP; unfold kvBase; omega
    · rw [hk] at hP; obtain ⟨h1, h2⟩ := hps2 hP; exact ⟨h1, by omega⟩
  · obtain ⟨R, n0, v0, hP, hE, hns, -⟩ := hF
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · subst hk; obtain ⟨rfl, -⟩ := NextLag.pl_start1 hP
      obtain rfl := (endR_eq hp hE.1).symm
      unfold kvBase; omega
    · subst hk; obtain ⟨h1, h2⟩ := hps2 hP; exact ⟨h1, by omega⟩
  · obtain ⟨R, n0, v0, hP, hE, hns, -, -, hB, -⟩ := hF
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · subst hk; obtain ⟨rfl, -⟩ := NextLag.pl_start1 hP
      obtain rfl := (endR_eq hp hE.1).symm
      rw [hB.unique (balOf_balv _)] at hns
      unfold kvBase; omega
    · subst hk; obtain ⟨h1, h2⟩ := hps2 hP; exact ⟨h1, by omega⟩

open TraceScan TraceSched in
/-- **The position of a loader lane's shuffle**: at a tile load it is past the first pass and 32
per committed packet; at a scan site it is in the first pass (before `kvBase`) or in the second
(after all the tile's packets). -/
theorem kv_shc_pos (hp : Pre p L m) {d : D} {ns nv nc : Nat} (hF : LFits p L g d ns nv nc)
    {pc : Nat} {md : ShflMode} {a r : Value} {bb cc : Nat} {o : Bool}
    (hev : Ev p L g w d ⟨pc, .shfl md a bb cc r o⟩) :
    ((bc d.site).isSome = true ∧ picks p (g / L.block) = true ∧
        ns = kvBase p (g / L.block) + 32 * nc + pktSh d.site) ∨
      ((bc d.site).isSome = false ∧ (ns < kvBase p (g / L.block) ∨
        (picks p (g / L.block) = true ∧
          kvBase p (g / L.block) + 32 * ldPk p L g ≤ ns))) := by
  rcases ev_shfl_site hev with hsc | hb
  · right
    obtain ⟨h0, hbs, -⟩ := scan_off hsc
    refine ⟨hbs, ?_⟩
    obtain ⟨hle, hFit, hnc, -, -⟩ := (lfits_off h0 hbs).mp hF
    rw [lw_lateS hsc] at hnc
    have hsh : (∃ k, (toE d).site = .down k) ∨ (∃ k j, (toE d).site = .up k j) ∨
        (∃ k, (toE d).site = .total k) ∨ (∃ l, (toE d).site = .pre l) ∨
        (∃ l, (toE d).site = .tiles l) := by
      obtain ⟨c1, -, -⟩ := ev_counts hev
      rcases d with ⟨s, v, kk⟩
      rcases hsc with hsc | hsc | hsc <;> cases s <;>
        simp_all [ScanSite, shAt, sh, Execution.isShfl, toE, siteE]
    obtain ⟨h1, h2⟩ := kv_fits_ns hp hFit hsh
    cases hL : Corr.eLate (toE d).site
    · rw [hL] at hnc; simp only [Bool.false_eq_true, ↓reduceIte] at hnc
      have := h1 hL; left; omega
    · rw [hL] at hnc; simp only [↓reduceIte] at hnc
      obtain ⟨h3, h4⟩ := h2 hL; right; exact ⟨h3, by omega⟩
  · left
    obtain ⟨hpos, hpk⟩ := lw_blk_pos hp hb hF
    obtain ⟨f1, f2, -⟩ := (lfits_blk hb).mp hF
    have hF' := f2
    simp only [Fits, toE, siteE_blk _ hb] at hF'
    obtain ⟨R, bal, ⟨⟨hPk, -⟩, hns, hnv⟩, -⟩ := hF'
    obtain ⟨rfl, rfl, -⟩ := picked_eq hp hPk
    refine ⟨hb, hpk, ?_⟩
    unfold kvBase
    omega

open TraceScan TraceSched in
/-- **A loader lane of a CTA with a tile exits after all its packets' shuffles.** -/
theorem kv_exit_pos (hp : Pre p L m) {d : D} {ns nv nc : Nat} (hF : LFits p L g d ns nv nc)
    (hs : d.site = .exit) (hpk : picks p (g / L.block) = true) :
    kvBase p (g / L.block) + 32 * ldPk p L g ≤ ns := by
  have h0 : d.site ≠ .setmax := by rw [hs]; simp
  have hb : (bc d.site).isSome = false := by rw [hs]; rfl
  obtain ⟨hle, hFit, hnc, -, -⟩ := (lfits_off h0 hb).mp hF
  have hsE : (toE d).site = .exit (decide (d.v.qp = i32 0)) := by simp only [toE, siteE, hs]
  have hl : lateS d = decide (d.v.qp = i32 0) := by
    rcases d with ⟨s, v, kk⟩; simp only at hs; subst hs; rfl
  rw [hl] at hnc
  simp only [Fits, hsE] at hFit
  obtain ⟨n0, v0, hP, R, hE, hcase⟩ := hFit
  have hsel := selN_pos (balv p (g / L.block) false (endR p (g / L.block) false))
  cases hq : decide (d.v.qp = i32 0)
  · exfalso
    rw [hq] at hP hE hcase
    obtain rfl := (endR_eq hp hE).symm
    simp only [picks, votes, Bool.and_eq_true, Bool.not_eq_true'] at hpk
    rcases hcase with ⟨hgx, -⟩ | ⟨bal, hB, hgx, -, -, hnp⟩
    · rw [hgx] at hpk; simp at hpk
    · apply hnp rfl
      rw [hB.unique (balOf_balv _)]
      exact ⟨hE, balOf_balv _, hgx, hpk.2⟩
  · rw [hq] at hP hE hcase hnc
    simp only [↓reduceIte] at hnc
    simp only [PassStart, ↓reduceIte] at hP
    obtain ⟨R0, bal0, hpk0, rfl, rfl⟩ := hP
    obtain ⟨rfl, rfl, -⟩ := picked_eq hp hpk0
    unfold kvBase
    rcases hcase with ⟨-, hns, -⟩ | ⟨bal, -, -, hns, -⟩ <;> omega

/-- A shuffle at a tile load is a row shuffle. -/
theorem kv_blk_shfl {d : D} {e : Event} (hev : Ev p L g w d e) (hb : (bc d.site).isSome = true)
    (hsh : Execution.isShfl e = true) :
    ∃ per hv i, d.site = .xl per hv i ∨ d.site = .xh per hv i := by
  obtain ⟨c1, -, -⟩ := ev_counts hev
  have h1 : TraceScan.sh e = 1 := by simp [TraceScan.sh, hsh]
  rw [h1] at c1
  clear hev h1 hsh
  rcases d with ⟨site, v, kk⟩
  cases site <;> simp only [shAt, bc, Option.isSome, reduceCtorEq] at c1 hb ⊢
  all_goals first | (exact ⟨_, _, _, .inl rfl⟩) | (exact ⟨_, _, _, .inr rfl⟩)


open TraceScan TraceSched in
/-- **The source of a loader lane's row shuffle** (`ShflOk`): the same packet's row shuffle of
the source lane, at the same position, whose operand the lane received (the source cannot have
exited before it: a loader lane of a CTA with a tile exits after all its packets). -/
theorem kv_recv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {b : Bool} (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b) {k : Nat} {d : D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    (hb : (bc d.site).isSome = true)
    {pc : Nat} {md : ShflMode} {a : Value} {bb cc : Nat} {rv : Value} {o : Bool}
    (he : X.get (g, k) = some ⟨pc, .shfl md a bb cc rv o⟩) :
    ∃ h j d1 pc1 b1 c1 r1 o1, h = Thread.shflSrc L g md bb cc ∧ h < L.threads ∧
      Role.ofWarp (Thread.warp L h) = .loader b ∧
      X.get (h, j) = some ⟨pc1, .shfl md rv b1 c1 r1 o1⟩ ∧
      Frame.stateAt (Thread.ctl p L) X h j = some (some (.inr ⟨.loader b, d1⟩)) ∧
      (bc d1.site).isSome = true ∧ pktSh d1.site = pktSh d.site ∧ shc X h j = shc X g k := by
  have hI := Local.inputWords hp hX
  have hU : UsedK p X := fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he
  have hub : ∀ f, Kind.shfl md a bb cc rv o ≠ .ub f := fun f h => by cases h
  obtain ⟨hF, hev⟩ := fits_at hp hX hI hU (hS b) hg hr hσ (hrb g hg k) he hub
  -- the source lane
  have hbl : L.block % 32 = 0 := by rw [hp.block]
  obtain ⟨hwh, -⟩ := Step.sameWarp_lane hbl hg
    (Step.shflSource_lt md (show laneOf L g < 32 from Nat.mod_lt _ (by decide)) bb cc)
  have hwh' : SameWarp L g (Thread.shflSrc L g md bb cc) := hwh
  have hhg : Thread.shflSrc L g md bb cc < L.threads := hwh'.1.2.1
  have hcta : g / L.block = Thread.shflSrc L g md bb cc / L.block := hwh'.1.2.2
  have hrh : Role.ofWarp (Thread.warp L (Thread.shflSrc L g md bb cc)) = .loader b := by
    have hw2 : Thread.warp L (Thread.shflSrc L g md bb cc) = Thread.warp L g := hwh'.2.symm
    rw [hw2]; exact hr
  have hpkh : ldPk p L (Thread.shflSrc L g md bb cc) = ldPk p L g := ldPk_cta hcta.symm
  -- ShflOk
  have hK : X.ShflK (g, k) (shc X g k) := ⟨⟨_, _, _, _, _, _, _, he⟩, rfl⟩
  obtain ⟨-, hsrc⟩ := hX.shfl g k (shc X g k) pc md a bb cc rv o he hK
  have hsrcEq : g - laneOf L g + (shflSource md (laneOf L g) bb cc).1 =
      Thread.shflSrc L g md bb cc := rfl
  rw [hsrcEq] at hsrc
  generalize Thread.shflSrc L g md bb cc = h at hsrc hhg hcta hrh hpkh ⊢
  -- the lane's own position
  have hpos := kv_shc_pos hp hF hev
  obtain ⟨hpk, h1⟩ : picks p (g / L.block) = true ∧
      shc X g k = kvBase p (g / L.block) + 32 * cmc X g k + pktSh d.site := by
    rcases hpos with ⟨-, hpk, h1⟩ | ⟨hb', -⟩
    · exact ⟨hpk, h1⟩
    · rw [hb] at hb'; cases hb'
  obtain ⟨-, -, f3, ⟨-, f4⟩, -, -⟩ := (lfits_blk hb).mp hF
  have hpk' := ldPk_of (p := p) (L := L) f3
  have hsite : ∃ per hv i, (d.site = .xl per hv i ∨ d.site = .xh per hv i) := by
    obtain ⟨c1', -, -⟩ := ev_counts hev
    rcases d with ⟨site, v, kk⟩
    cases site <;> simp_all [shAt, bc, sh, Execution.isShfl]
  obtain ⟨per, hv, i, hsi⟩ := hsite
  have hlt := nc_lt f4 (by rcases hsi with h | h <;> rw [h] <;> cases per <;> simp [bc])
    (by rcases hsi with h | h <;> rw [h] <;> cases hv <;> simp [inBlk])
  rw [hpk'] at hlt
  have hp32 : pktSh d.site < 32 := by
    rcases hsi with h | h <;> rw [h] <;> simp only [pktSh] <;> omega
  have hb3 : 3 ≤ kvBase p (g / L.block) := by unfold kvBase; omega
  rcases hsrc with ⟨j, pc1, b1, c1, r1, o1, ⟨-, hjc⟩, hj⟩ | ⟨ke, pce, hex, hcnt⟩
  · have hub1 : ∀ f, Kind.shfl md rv b1 c1 r1 o1 ≠ .ub f := fun f h => by cases h
    have hjs : shc X h j = shc X g k := hjc
    rcases Thread.role_at hp hX htr hj hub1 hrh with ⟨s1, hs1⟩ | ⟨d1, hd1⟩
    · exfalso
      have := cp_start_colls hp hX hhg (lw_warp_ne0 hrh) hs1 hj
      have hle : shc X h j ≤ colls X h j := by rw [colls_eq]; omega
      omega
    obtain ⟨hF1, hev1⟩ := fits_at hp hX hI hU (hS b) hhg hrh hd1 (hrb h hhg j) hj hub1
    have hpos1 := kv_shc_pos hp hF1 hev1
    rw [← hcta] at hpos1
    rw [hpkh] at hpos1
    refine ⟨h, j, d1, pc1, b1, c1, r1, o1, rfl, hhg, hrh, hj, hd1, ?_⟩
    rcases hpos1 with ⟨hb1, -, h2⟩ | ⟨-, h2 | ⟨-, h2⟩⟩
    · have hsite1 : ∃ per hv i, (d1.site = .xl per hv i ∨ d1.site = .xh per hv i) := by
        obtain ⟨c1', -, -⟩ := ev_counts hev1
        rcases d1 with ⟨site, v, kk⟩
        cases site <;> simp_all [shAt, bc, sh, Execution.isShfl]
      obtain ⟨per1, hv1, i1, hsi1⟩ := hsite1
      have hp32' : pktSh d1.site < 32 := by
        rcases hsi1 with h | h <;> rw [h] <;> simp only [pktSh] <;> omega
      refine ⟨hb1, ?_, hjs⟩
      omega
    · omega
    · omega
  · exfalso
    have hube : ∀ f, Kind.exit ≠ .ub f := fun f h => by cases h
    rcases Thread.role_at hp hX htr hex hube hrh with ⟨s1, hs1⟩ | ⟨d1, hd1⟩
    · have hE := Thread.start_ev hp hX hex hube hs1
      have hK := TraceStart.start_kind hp hX hhg hex hube ⟨s1, hs1⟩
      rcases hK with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
    obtain ⟨hF1, hev1⟩ := fits_at hp hX hI hU (hS b) hhg hrh hd1 (hrb h hhg ke) hex hube
    have hs1 := ev_exit_site hev1
    rw [hcta] at hpk
    have := kv_exit_pos hp hF1 hs1 hpk
    have hc' : shc X h ke ≤ shc X g k := hcnt
    rw [← hcta, hpkh] at this
    omega

theorem kv_step_xh {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    {per : Per} {hv : Bool} {i : Fin 16} (hs : d'.site = .xh per hv i) :
    d.site = .xl per hv i ∧
      ∃ pc md a bb cc o, e = ⟨pc, .shfl md a bb cc (.bits 32 d'.v.x0) o⟩ := by
  kv_unfold
  all_goals simp only [reduceCtorEq, Site.xh.injEq] at hs
  all_goals first
    | (obtain ⟨rfl, rfl, rfl⟩ := hs; exact ⟨rfl, _, _, _, _, _, _, rfl⟩)

theorem kv_step_cp {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    {per : Per} {hv : Bool} {i : Fin 16} {c : Fin 2} (hs : d'.site = .cp per hv i c) :
    (d.site = .xh per hv i ∧ d'.v.x0 = d.v.x0 ∧
      ∃ pc md a bb cc o, e = ⟨pc, .shfl md a bb cc (.bits 32 d'.v.x1) o⟩) ∨
      (d.site = .cp per hv i 0 ∧ d'.v.x0 = d.v.x0 ∧ d'.v.x1 = d.v.x1) := by
  kv_unfold
  all_goals simp only [reduceCtorEq, Site.cp.injEq] at hs
  all_goals first
    | (obtain ⟨rfl, rfl, rfl, -⟩ := hs; exact .inl ⟨rfl, rfl, _, _, _, _, _, _, rfl⟩)
    | (obtain ⟨rfl, rfl, rfl, -⟩ := hs; refine .inr ⟨?_, rfl, rfl⟩
       simp only [Site.cp.injEq, true_and]; exact Fin.ext (by assumption))

/-- The step from a low row shuffle keeps the address words and goes to the high one. -/
theorem kv_succ_xl {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    {per : Per} {hv : Bool} {i : Fin 16} (hs : d.site = .xl per hv i) :
    d'.site = .xh per hv i ∧ d'.v.l0 = d.v.l0 ∧ d'.v.l1 = d.v.l1 := by
  rcases d with ⟨s, v, kk⟩
  simp only at hs
  subst hs
  obtain ⟨pc, kind⟩ := e
  simp only [succ, word32] at hn
  repeat' split at hn
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hn
  all_goals (subst hn; exact ⟨rfl, rfl, rfl⟩)

open TraceScan TraceSched in
/-- **The source lane's next shuffle after a low row shuffle is its high one**, right after it,
with the same address words. -/
theorem kv_next_xl (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {b : Bool}
    (hr : Role.ofWarp (Thread.warp L g) = .loader b) {j : Nat} {d1 : D}
    (hd1 : Frame.stateAt (Thread.ctl p L) X g j = some (some (.inr ⟨.loader b, d1⟩)))
    {per : Per} {hv : Bool} {i : Fin 16} (hs : d1.site = .xl per hv i) {j2 : Nat} {e2 : Event}
    (he2 : X.get (g, j2) = some e2) (hsh2 : Execution.isShfl e2 = true)
    (hjs : shc X g j2 = shc X g j + 1) (hj : j < (X.tr g).length) :
    j2 = j + 1 ∧ ∃ d', Frame.stateAt (Thread.ctl p L) X g (j + 1) =
      some (some (.inr ⟨.loader b, d'⟩)) ∧ d'.site = .xh per hv i ∧ d'.v.l0 = d1.v.l0 ∧
        d'.v.l1 = d1.v.l1 := by
  have hl2 : j2 < (X.tr g).length := (List.getElem?_eq_some_iff.mp he2).1
  obtain ⟨e1, he1⟩ := Thread.get_of_lt hj
  -- `j2` is past `j`
  have hjj : j < j2 := by
    by_contra hc
    have := Thread.countP_mono (X := X) (g := g) Execution.isShfl (show j2 ≤ j by omega)
    simp only [shc] at hjs; omega
  have hub1 := Thread.not_last hX he1 (by omega)
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := Thread.fires hp hX he1 hub1 hd1
  have hev1 := Loader.shape hp hi hat hc hf
  have hsh1 : Execution.isShfl e1 = true := by
    rcases d1 with ⟨s, v, kk⟩
    simp only at hs; subst hs
    simp only [Ev] at hev1
    obtain ⟨_, _, h⟩ := hev1
    obtain ⟨pc, kd⟩ := e1
    simp only at h; subst h; rfl
  have hc1 := Thread.countP_succ (X := X) he1 Execution.isShfl
  rw [hsh1] at hc1
  -- the state after it
  have hst := Thread.step_role (R := Thread.roleCtl p L) hd1 he1
  obtain ⟨e', he'⟩ := Thread.get_of_lt (show j + 1 < (X.tr g).length by omega)
  have hub' : ∀ f, e'.kind ≠ .ub f := by
    by_cases hq : j + 1 < j2
    · exact Thread.not_last hX he' (by omega)
    · obtain rfl : j2 = j + 1 := by omega
      rw [he2] at he'
      cases he'
      intro f h
      obtain ⟨pc, kd⟩ := e2
      simp only at h; subst h; cases hsh2
  rcases Thread.role_at hp hX htr he' hub' hr with ⟨s', hs'⟩ | ⟨d', hd'⟩
  · rw [hs'] at hst
    cases hsc : succ p L g (wOf b) d1 e1 with
    | none => rw [show (Thread.roleCtl p L g (.loader b)).next d1 e1 = succ p L g (wOf b) d1 e1
        from rfl, hsc] at hst; cases hst
    | some o' => rw [show (Thread.roleCtl p L g (.loader b)).next d1 e1 = succ p L g (wOf b) d1 e1
        from rfl, hsc] at hst; cases o' <;> cases hst
  rw [hd'] at hst
  have hsucc : succ p L g (wOf b) d1 e1 = some (some d') := by
    cases hsc : succ p L g (wOf b) d1 e1 with
    | none => rw [show (Thread.roleCtl p L g (.loader b)).next d1 e1 = succ p L g (wOf b) d1 e1
        from rfl, hsc] at hst; cases hst
    | some o' =>
      rw [show (Thread.roleCtl p L g (.loader b)).next d1 e1 = succ p L g (wOf b) d1 e1
        from rfl, hsc] at hst
      cases o' with
      | none => cases hst
      | some d'' =>
        simp only [Option.map_some, Option.some.injEq, Sum.inr.injEq] at hst
        have := (Sigma.mk.inj_iff.mp hst).2
        rw [eq_of_heq this]
  obtain ⟨hs', hl0, hl1⟩ := kv_succ_xl hsucc hs
  refine ⟨?_, d', hd', hs', hl0, hl1⟩
  by_contra hne
  have hlt : j + 1 < j2 := by omega
  obtain ⟨t', ins', o'', hat', hi', hc', hf'⟩ := Thread.fires hp hX he' hub' hd'
  have hev' := Loader.shape hp hi' hat' hc' hf'
  have hsh' : Execution.isShfl e' = true := by
    rcases d' with ⟨s, v, kk⟩
    simp only at hs'; subst hs'
    simp only [Ev] at hev'
    obtain ⟨_, _, h⟩ := hev'
    obtain ⟨pc, kd⟩ := e'
    simp only at h; subst h; rfl
  have hc2 := Thread.countP_succ (X := X) he' Execution.isShfl
  rw [hsh'] at hc2
  have hm := Thread.countP_mono (X := X) (g := g) Execution.isShfl (show j + 1 + 1 ≤ j2 by omega)
  simp only [shc] at hjs
  simp only [↓reduceIte] at hc1 hc2
  omega

/-- The source lane of a row's shuffles. -/
abbrev kvSrc (L : Launch) (g : Nat) (i : Fin 16) : Nat := Thread.shflSrc L g .idx (i.val % 8) 6175

/-- **What a loader lane's row shuffles have received before position `k`**: after the low
shuffle, the source lane's low word at its low shuffle of the same packet; at a row copy, the two
halves of a K/V row address. -/
@[expose] def RcvOk (p : Params) (L : Launch) (X : Execution) (b : Bool) (g k : Nat) (d : D) :
    Prop :=
  (∀ per hv i, d.site = .xh per hv i → ∃ j d1, j < (X.tr (kvSrc L g i)).length ∧
    Frame.stateAt (Thread.ctl p L) X (kvSrc L g i) j = some (some (.inr ⟨.loader b, d1⟩)) ∧
    (∃ per1 hv1, d1.site = .xl per1 hv1 i) ∧
    TraceScan.shc X (kvSrc L g i) j + 1 = TraceScan.shc X g k ∧
    d.v.x0 = d1.v.l0) ∧
  (∀ per hv i c, d.site = .cp per hv i c → Halves p d.v.x0 d.v.x1)

open TraceScan TraceSched in
/-- **A loader lane's two received row words are the halves of a K/V row address** at its row
copies. -/
theorem kv_rcv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {b : Bool} (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b) :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
      RcvOk p L X b g k d := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b)
    (fun d k => RcvOk p L X b g k d) ?_ ?_
  · intro k s e _ _ _
    show RcvOk p L X b g (k + 1) (D.mk' .setmax {})
    exact ⟨fun _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩
  · intro k d e d' hσ hP he hn
    have hn' : succ p L g (wOf b) d e = some (some d') := hn
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hshc : ∀ {pc md a bb cc r o}, e = ⟨pc, .shfl md a bb cc r o⟩ →
        shc X g (k + 1) = shc X g k + 1 := by
      intro pc md a bb cc r o he'
      subst he'
      have := Thread.countP_succ (X := X) he Execution.isShfl
      simp only [shc] at this ⊢
      rw [this]; rfl
    refine ⟨fun per hv i hs' => ?_, fun per hv i c hs' => ?_⟩
    · -- the low shuffle
      obtain ⟨hs, pc, md, a, bb, cc, o, rfl⟩ := kv_step_xh hn' hs'
      have hb : (bc d.site).isSome = true := by rw [hs]; cases per <;> rfl
      obtain ⟨h, j, d1, pc1, b1, c1, r1, o1, rfl, hhg, hrh, hj, hd1, hb1, hpk, hjs⟩ :=
        kv_recv hp hX htr hS hrb hg hr hσ hb he
      have hub : ∀ f, Kind.shfl md a bb cc (.bits 32 d'.v.x0) o ≠ .ub f := fun f h => by cases h
      obtain ⟨t, ins, o', hat, hi, hc, hf⟩ := Thread.fires hp hX he hub hσ
      have hev := Loader.shape hp hi hat hc hf
      rcases d with ⟨s, v, kk⟩
      simp only at hs
      subst hs
      simp only [Ev, Kind.shfl.injEq] at hev
      obtain ⟨_, _, rfl, -, rfl, rfl, -⟩ := hev
      have hub1 : ∀ f, Kind.shfl ShflMode.idx (.bits 32 d'.v.x0) b1 c1 r1 o1 ≠ .ub f :=
        fun f h => by cases h
      obtain ⟨t1, ins1, o1', hat1, hi1, hc1, hf1⟩ := Thread.fires hp hX hj hub1 hd1
      have hev1 := Loader.shape hp hi1 hat1 hc1 hf1
      obtain ⟨per1, hv1, i1, hsi1 | hsi1⟩ := kv_blk_shfl hev1 hb1 rfl
      · rw [hsi1] at hpk
        simp only [pktSh] at hpk
        have hi : i1 = i := Fin.ext (by omega)
        subst hi
        refine ⟨j, d1, (List.getElem?_eq_some_iff.mp hj).1, hd1, ⟨per1, hv1, hsi1⟩, ?_, ?_⟩
        · rw [hshc rfl, hjs]
        · rcases d1 with ⟨s1, v1, kk1⟩
          simp only at hsi1
          subst hsi1
          simp only [Ev, Kind.shfl.injEq] at hev1
          obtain ⟨_, _, -, h2, -⟩ := hev1
          simp only [Value.bits.injEq, true_and] at h2
          exact h2
      · rw [hsi1] at hpk
        simp only [pktSh] at hpk
        omega
    · rcases kv_step_cp hn' hs' with ⟨hs, hx0, pc, md, a, bb, cc, o, rfl⟩ | ⟨hs, hx0, hx1⟩
      · obtain ⟨j, d1, hjl, hd1, ⟨per1, hv1, hs1⟩, hjs, hx⟩ := hP.1 per hv i hs
        have hb : (bc d.site).isSome = true := by rw [hs]; cases per <;> rfl
        have hub : ∀ f, Kind.shfl md a bb cc (.bits 32 d'.v.x1) o ≠ .ub f :=
          fun f h => by cases h
        obtain ⟨t, ins, o', hat, hi, hc, hf⟩ := Thread.fires hp hX he hub hσ
        have hev := Loader.shape hp hi hat hc hf
        have hmd : md = .idx ∧ bb = i.val % 8 ∧ cc = 6175 := by
          rcases d with ⟨s, v, kk⟩
          simp only at hs
          subst hs
          simp only [Ev, Kind.shfl.injEq] at hev
          obtain ⟨_, _, h1, -, h3, h4, -⟩ := hev
          exact ⟨h1, h3, h4⟩
        obtain ⟨rfl, rfl, rfl⟩ := hmd
        obtain ⟨h, j2, d2, pc2, b2, c2, r2, o2, hh, hhg, hrh, hj2, hd2, hb2, hpk2, hjs2⟩ :=
          kv_recv hp hX htr hS hrb hg hr hσ hb he
        have hh' : h = kvSrc L g i := hh
        subst hh'
        obtain ⟨rfl, d3, hd3, hs3, hl0, hl1⟩ := kv_next_xl hp hX htr hrh hd1 hs1 hj2 rfl
          (by omega) hjl
        have hub3 : ∀ f, Kind.shfl ShflMode.idx (.bits 32 d'.v.x1) b2 c2 r2 o2 ≠ .ub f :=
          fun f h => by cases h
        obtain ⟨t3, ins3, o3, hat3, hi3, hc3, hf3⟩ := Thread.fires hp hX hj2 hub3 hd3
        have hev3 := Loader.shape hp hi3 hat3 hc3 hf3
        have hx1 : d'.v.x1 = d3.v.l1 := by
          rcases d3 with ⟨s3, v3, kk3⟩
          simp only at hs3
          subst hs3
          simp only [Ev, Kind.shfl.injEq] at hev3
          obtain ⟨_, _, -, h2, -⟩ := hev3
          simp only [Value.bits.injEq, true_and] at h2
          exact h2
        have hK := kv_inv hp hX (hS b) hhg hrh (hrb _ hhg) (j + 1) d3
          (List.getElem?_eq_some_iff.mp hj2).1.le hd3
        have hrow := hK.row (by rw [hs3]; rfl)
        rw [hx0, hx, hx1, ← hl0]
        exact hrow
      · rw [hx0, hx1]; exact hP.2 per hv i 0 hs

/-- **A row copy reads 0 or 16 source bytes** (its source-size register). -/
theorem kv_cp_size {per : Per} {half : Bool} {i : Fin 16} {c : Fin 2} {v : V} {k : Fin 2}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g w ⟨.cp per half i c, v, k⟩ t)
    (hc : kernel.code[(Site.cp per half i c).pc]? = some ins)
    (hf : Fires (Site.cp per half i c).pc (eventTmpl Assumptions.all L g t ins.op) e o)
    {s : AsyncCopy.Spec} (hk : e.kind = .copy s) : s.src.size = 0 ∨ s.src.size = 16 := by
  have hpk : pk per half < 6 := by cases per <;> cases half <;> decide
  have hok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    ValuesLoader.cp_chk ⟨pk per half, hpk⟩ (List.mem_finRange _)) i (List.mem_finRange _)) c
    (List.mem_finRange _)
  have hP := hat.2.2.2.2.2.1
  have hz := hP.2.1 i (by cases half <;> simp)
  have hsz : (if half = true then pk per half - 1 else pk per half) =
      (if pk per half % 2 = 1 then pk per half - 1 else pk per half) := by
    cases per <;> cases half <;> rfl
  rw [hsz] at hz
  generalize hzv : sel _ (i32 16) (i32 0) = z at hz
  have hz16 : (truncBits 32 z).toNat = 0 ∨ (truncBits 32 z).toNat = 16 := by
    obtain ⟨cb, hcb⟩ : ∃ cb, sel cb (i32 16) (i32 0) = z := ⟨_, hzv⟩
    subst hcb; cases cb <;> decide
  unfold ValuesLoader.cpOk at hok
  split at hok
  · rename_i db doff sb soff r hcode
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨-, -⟩, rfl⟩, -⟩, -⟩ := hok
    have hpc : (Site.cp per half i c).pc = cpPc (pk per half) i + c.val := rfl
    rw [hpc] at hc hf
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    have hrd : readBits L g t 32 (.reg (cpAsyncSzAt (cpPc (if pk per half % 2 = 1 then
        pk per half - 1 else pk per half) i))) = .ok (truncBits 32 z) := by
      simp [readBits, readReg, hz, bind, Except.bind, pure, Except.pure]
    obtain ⟨epc, ek⟩ := e
    simp only at hk
    subst hk
    simp only [eventTmpl, cpAsyncTmpl, cpAsyncSourceSize, hrd, bind, Except.bind, pure,
      Except.pure] at hf
    repeat' split at hf
    all_goals simp only [ofExec, Fires, reduceCtorEq, Event.mk.injEq] at hf
    all_goals first
      | (simp at hf; done)
      | (obtain ⟨⟨-, hk'⟩, -⟩ := hf
         cases hk'
         rename_i hn _ _ _
         have h16 : (truncBits 32 z).toNat ≤ 16 := by omega
         simp only [h16, ↓reduceIte, Except.ok.injEq] at hn
         rw [← hn]
         exact hz16)
  · contradiction


/-- The role of a loader-warp lane. -/
theorem kv_role_ld {y : Nat} (hw : Iface.IsLd L y) :
    ∃ b, Role.ofWarp (Thread.warp L y) = .loader b := by
  unfold Iface.IsLd Iface.warp at hw
  unfold Role.ofWarp Thread.warp
  rcases hw with h | h <;> simp [h]

theorem kv_or_halves {x0 x1 : BitVec 64} {y : Nat} (hy : y < 2 ^ 64)
    (h0 : x0.toNat = y % 2 ^ 32) (h1 : x1.toNat = y / 2 ^ 32) :
    (x0 ||| x1 <<< 32).toNat = y := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h0, h1]
  rw [Nat.mod_eq_of_lt (show y / 2 ^ 32 * 2 ^ 32 < 2 ^ 64 by omega)]
  have := Nat.two_pow_add_eq_or_of_lt (i := 32) (b := y % 2 ^ 32) (Nat.mod_lt _ (by norm_num))
    (y / 2 ^ 32)
  rw [Nat.mul_comm, Nat.or_comm, ← this]
  omega

open TraceScan TraceSched in
/-- **Every row copy of a loader lane reads 0 bytes or 16 bytes of a K/V row**
(`Iface.LdValues.kv_any`). -/
theorem kv_any (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    {y jc pc : Nat} {sp : AsyncCopy.Spec} (hy : y < L.threads) (hw : Iface.IsLd L y)
    (he : Iface.At X y jc ⟨pc, .copy sp⟩) :
    sp.src.size = 0 ∨ (sp.src.size = 16 ∧ ∃ lay : CacheLayout, ∃ page h r d,
      (lay = p.kLayout ∨ lay = p.vLayout) ∧ page < p.pages ∧ h < p.kvHeads ∧ r < 16 ∧
        d < 128 ∧ d % 8 = 0 ∧ sp.src.loc = lay.loc page h r d) := by
  obtain ⟨b, hr⟩ := kv_role_ld hw
  have hub : ∀ f, Kind.copy sp ≠ .ub f := fun f h => by cases h
  have hlen : jc < (X.tr y).length := (List.getElem?_eq_some_iff.mp he).1
  rcases Thread.role_at hp hX htr he hub hr with ⟨s, hs⟩ | ⟨d, hσ⟩
  · rcases TraceStart.start_kind hp hX hy he hub ⟨s, hs⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hev := Loader.shape hp hi hat hc hf
  have hR := kv_rcv hp hX htr hS hrb hy hr jc d hlen.le hσ
  rcases d with ⟨s, v, kk⟩
  cases s
  case cp per half i c =>
    have hsz := kv_cp_size hat hc hf rfl
    rcases hsz with h0 | h16
    · exact .inl h0
    right
    refine ⟨h16, ?_⟩
    obtain ⟨ya, ⟨lay, hl, page, hpg, h, hh, r, hrr, hya⟩, hx0, hx1⟩ := hR.2 per half i c rfl
    simp only [Ev] at hev
    rcases hev with ⟨n, hk⟩ | ⟨f, hk⟩
    swap; · cases hk
    simp only [Kind.copy.injEq] at hk
    subst hk
    have hroom := kv_row_room hp hl hpg hh hrr
    have hpair := kv_or_halves (show ya.toNat < 2 ^ 64 from ya.isLt) hx0 hx1
    generalize hoff : (if per = .warm ∧ half then and64 (zext (shl (tidW L y) 4)) 112
      else wideU2 (andi (shl (tidW L y) 3) 56)) = off
    have hal : Al 4 off := by
      rw [← hoff]
      exact cpCol_al L y per half
    have hle : off.toNat ≤ 112 := by
      rw [← hoff]
      split
      · simp only [and64, r64, m64, BitVec.toNat_and]
        exact (Nat.and_le_right).trans (by decide)
      · unfold wideU2 mulWide
        have h2 : (i32 2).toNat = 2 := by decide
        simp only [show (some IType.u == some IType.s) = false by decide, Bool.false_eq_true,
          ↓reduceIte, BitVec.toNat_ofNat, h2]
        have h1 : (andi (shl (tidW L y) 3) 56).toNat ≤ 56 := by
          unfold andi; rw [BitVec.toNat_and]; exact Nat.and_le_right.trans (by decide)
        have h3 : (r32 (andi (shl (tidW L y) 3) 56)).toNat ≤
            (andi (shl (tidW L y) 3) 56).toNat := by
          simp only [r32, truncBits, BitVec.toNat_ofNat]
          exact (Nat.mod_le _ _).trans (Nat.mod_le _ _)
        omega
    unfold Al at hal
    refine ⟨lay, page, h, r, off.toNat / 2 + 64 * c.val, hl, hpg, hh, hrr, by omega, by omega, ?_⟩
    simp only [CacheLayout.loc, globalLoc]
    have hc2 := c.isLt
    have hco : (BitVec.ofInt 64 (cpOff c)).toNat = 128 * c.val := by
      unfold cpOff
      split
      · rename_i hc0; rw [hc0]; rfl
      · rename_i hc0
        have h1 : c.val = 1 := by omega
        rw [h1]; rfl
    simp only [Loc.mk.injEq, true_and]
    rw [BitVec.toNat_add, hco]
    simp only [add64, r64, kv_tr64, BitVec.toNat_add, hpair]
    rw [hya] at hpair ⊢
    omega
  case word sk => cases sk <;> simp [Ev] at hev
  all_goals simp [Ev] at hev

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

-- END kv3

-- BEGIN kv4 (area ldmma, sub-agent kv): `LdValues.kv_src` (a): the packet bound

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g w : Nat}

set_option maxRecDepth 100000 in
open TraceScan TraceSched in
/-- **The loader's reference blocks are the tile's** (`ldB = t.n`). -/
theorem kv_ldB (hp : Pre p L m) (hg : g < L.threads) {t : Iface.Tile}
    (hT : Thread.tileMap p L (g / L.block) = some t) : ldB p L g = W t.n := by
  have hc : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  obtain ⟨-, hch, hW, ht', -, -, hcoF⟩ := (scan_tile hp hc).1 t hT
  obtain ⟨hrow, -, -, -⟩ := hcoF g rfl
  have hcta : Loader.ctaW L g = Epilogue.ctaW L g := TraceSoft.cta_eq hp hg false
  have hEr : (Epilogue.coords p L g (chosenD p (g / L.block) (endR p (g / L.block) false)
        (balv p (g / L.block) false (endR p (g / L.block) false)))).row =
      addi (shl (Loader.coords p L g (schedRef p (g / L.block))).row 8) 1073741824 := by
    simp only [Loader.coords, Epilogue.coords, schedRef, chosenD, hcta]
  obtain ⟨hb, hlo, hhi⟩ := hW
  obtain ⟨hv1, -⟩ := Epilogue.assignedCoordinates_valid hp hlo hhi
  have hrowt : t.row = 256 * (Epilogue.assignedCoordinates p t.batch (g / L.block)).1 := by
    rw [ht']; rfl
  have hn : t.n = Thread.tileBlocks p t.batch
      (Epilogue.assignedCoordinates p t.batch (g / L.block)).1 := by rw [ht']; rfl
  have hq1 := qOffset_lt hp (show t.batch + 1 ≤ p.batch by omega)
  have hmono := hp.qOffset_mono (show t.batch ≤ t.batch + 1 by omega)
    (show t.batch + 1 ≤ p.batch by omega)
  obtain ⟨-, hqk, hk31⟩ := hp.lengths t.batch hb
  have hql : p.qLength t.batch = p.qOffset (t.batch + 1) - p.qOffset t.batch := rfl
  have hbl := batch_lt hp
  have hsh : shl (Loader.coords p L g (schedRef p (g / L.block))).row 8 = W t.row :=
    Corr.addi30_inv (Corr.shl_lt _ _) (by omega) (by rw [← hEr, hrow])
  have hc1 : chosen1 p (g / L.block) = W t.batch := hch
  have hukw : (vRef p L g).ukw = W (p.kLength t.batch) := by
    simp only [vRef, Mma.ukv, hc1, r32_W (show t.batch < 2 ^ 32 by omega),
      toNat_W (show t.batch < 2 ^ 64 by omega)]
  have hc0 : (vRef p L g).sc.c0 = W (p.qOffset t.batch) := by
    simp only [vRef, schedRef]; rw [hc1, qv_W hp (by omega)]
  have hc1' : (vRef p L g).sc.c1 = W (p.qOffset (t.batch + 1)) := by
    simp only [vRef, schedRef]; rw [hc1, addi1_W (by omega), qv_W hp (by omega)]
  have h741 : (setup p L g (vRef p L g)).r741 = W t.row := hsh
  have h760 : (setup p L g (vRef p L g)).r761 =
      W (t.row + p.kLength t.batch - p.qLength t.batch + 256) := by
    show addi (add32 (add32 (setup p L g (vRef p L g)).r741 (vRef p L g).ukw)
      (sub32 (vRef p L g).sc.c0 (vRef p L g).sc.c1)) 256 = _
    rw [h741, hukw, hc0, hc1']
    apply BitVec.eq_of_toNat_eq
    rw [TraceSoft.t_addi, TraceSoft.t_add32, TraceSoft.t_add32, TraceSoft.t_sub32,
      toNat_W (by omega), toNat_W (by omega), toNat_W (by omega), toNat_W (by omega),
      toNat_W (by omega)]
    have h256 : (i32 256).toNat = 256 := by decide
    rw [h256]
    unfold Params.qLength at hv1 hql hqk ⊢
    omega
  have e1 : (setup p L g (vRef p L g)).r758 = Correction.ceil128 (vRef p L g).ukw := rfl
  have e2 : add32 (setup p L g (vRef p L g)).r765
      (sel (setup p L g (vRef p L g)).p115 (i32 1) (i32 0)) =
      Correction.ceil128 (setup p L g (vRef p L g)).r761 := rfl
  have e3 : ldB p L g = min32 (setup p L g (vRef p L g)).r758
      (add32 (setup p L g (vRef p L g)).r765
        (sel (setup p L g (vRef p L g)).p115 (i32 1) (i32 0))) := rfl
  rw [e3, e1, e2, h760, hukw, Corr.ceil128_W (by omega), Corr.ceil128_W (by omega),
    min32_W (by omega) (by omega), hn]
  congr 1
  simp only [Thread.tileBlocks]
  rw [hrowt]

open TraceScan TraceSched in
/-- **A row copy's packet is one of the tile's** (`LdValues.kv_src`'s first conjunct). -/
theorem kv_pkt_lt (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {k : Nat} {e : Event}
    {s : AsyncCopy.Spec} (hg : g < L.threads) (hw : Iface.IsLd L g) (he : Iface.At X g k e)
    (hk : e.kind = .copy s) {t : Iface.Tile} (hT : Thread.tileMap p L (g / L.block) = some t) :
    Iface.kvPackets L X g k / 2 < t.n := by
  obtain ⟨b, hr⟩ := kv_role_ld hw
  have hI := Local.inputWords hp hX
  have hU : UsedK p X := fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intro f h; cases h
  have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases Thread.role_at hp hX htr he hub hr with ⟨s0, hs0⟩ | ⟨d, hσ⟩
  · rcases TraceStart.start_kind hp hX hg he hub ⟨s0, hs0⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> rw [hk] at h <;> cases h
  obtain ⟨hF, hev⟩ := fits_at hp hX hI hU (hS b) hg hr hσ (hrb g hg k) he hub
  have hnub : ls_NoUb X g k := fun j hj e' he' => Thread.not_last hX he' (by omega)
  have hcp : ∃ per half i c, d.site = .cp per half i c := by
    rcases d with ⟨s', v, kk⟩
    obtain ⟨pc, kd⟩ := e
    simp only at hk; subst hk
    cases s'
    case cp per half i c => exact ⟨per, half, i, c, rfl⟩
    case word sk => cases sk <;> simp [Ev] at hev
    all_goals simp [Ev] at hev
  obtain ⟨per, half, i, c, hs⟩ := hcp
  have hb : (bc d.site).isSome = true := by rw [hs]; cases per <;> rfl
  have hpk := ls_kv_cmc hp hX hg hlen.le hσ hnub (by rw [hs]; rfl)
  rw [hpk]
  obtain ⟨-, -, f3, ⟨-, f4⟩, -, -⟩ := (lfits_blk hb).mp hF
  have hlt := nc_lt f4 (by rw [hs]; cases per <;> simp [bc])
    (by rw [hs]; cases half <;> simp [inBlk])
  rw [ldPk_of (p := p) (L := L) f3] at hlt
  have hn0 := (Thread.tileOk hp hT).2.blocks
  have hn31 : t.n < 2 ^ 31 := by
    obtain ⟨-, b', hW', rfl⟩ := Thread.tileMap_some hT
    have := (hp.lengths b' hW'.1).2.2
    simp only [Thread.workTile, Thread.tileBlocks]
    omega
  have hB := kv_ldB hp hg hT
  unfold ldPk at hlt
  rw [hB, toSigned_W hn31] at hlt
  split_ifs at hlt <;> omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

-- END kv4

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Time

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## The loader warps' warp schedule -/

section LdSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd (lw_G lw_Eb lw_Eb_succ)

/-- The offset of a packet's page-row shuffle `j` in its band (`Ld.pkOff` of `xl`/`xh`). -/
@[expose] def ldXo (j : Nat) : Nat := 16 + 4 * (j / 2) + j % 2 + (if 16 ≤ j then 1 else 0)

/-- The time of packet `q`'s page-row shuffle `j`. -/
@[expose] def ldPkT (p : Params) (q j : Nat) : Nat :=
  if q < 2 then primeBase p + 8 + (if q = 1 then 256 else 0) + ldXo j
  else clk p (Ld.slot p q) (bandL + (if q % 2 = 1 then 512 else 128) + ldXo j)

/-- The time of the `u`-th election after packet `q`: the first block's Bias groups, a warm
round's two groups, the last group. -/
@[expose] def ldElT (p : Params) (L : Launch) (b : Bool) (c q u : Nat) : Nat :=
  if q = 0 then primeBase p + 136 + 16 * (u / 3) + 2 + 3 * (u % 3)
  else if lw_G p L b c q = 6 then
    clk p (Ld.slot p (q + 1)) (bandL + 384 + 16 * (u / 3) + 2 + 3 * (u % 3))
  else clk p (Ld.slot p (q + 1)) (bandL + 2 + 3 * (u % 3))

/-- The times of the tile's packets from packet `q`, `m` packets left: per packet its 32
page-row shuffles, then its elections. -/
@[expose] def ldBody (p : Params) (L : Launch) (b : Bool) (c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | m + 1, q, o =>
    if o < 32 then ldPkT p q o
    else if o - 32 < lw_G p L b c q then ldElT p L b c q (o - 32)
    else ldBody p L b c m (q + 1) (o - 32 - lw_G p L b c q)

/-- The collectives of `m` packets from packet `q`. -/
@[expose] def ldLen (p : Params) (L : Launch) (b : Bool) (c : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, q => 32 + lw_G p L b c q + ldLen p L b c m (q + 1)

/-- The tile's packets, bounded by two per slot. -/
@[expose] def ldM (p : Params) (L : Launch) (c : Nat) : Nat :=
  min (TraceScanLd.ldPk p L (c * L.block)) (2 * bmax p)

/-- The tile's collectives. -/
@[expose] def ldBl (p : Params) (L : Launch) (b : Bool) (c : Nat) : Nat :=
  32 * ldM p L c + lw_Eb p L b c (ldM p L c)

/-- **The loader warp `b`'s warp schedule** (key `(cta, warp)`): the startup's shuffles and the
first pass from `scanBase`; with a tile, the packets' shuffles and elections at their slots, then
the second pass from `endBase`; last the drain's election (warp 14) at `doneBase + 8`. -/
@[expose] def ldS (p : Params) (L : Launch) (b : Bool) (key : Nat × Nat) (n : Nat) : Nat :=
  if n < 3 then NextLag.startS n
  else if n < 3 + TraceScan.passLen p key.1 false then scanBase + 2 * n
  else if TraceScan.picks p key.1 = true ∧
      n < 3 + TraceScan.passLen p key.1 false + ldBl p L b key.1 then
    ldBody p L b key.1 (ldM p L key.1) 0 (n - 3 - TraceScan.passLen p key.1 false)
  else if TraceScan.picks p key.1 = true ∧ n < 3 + TraceScan.passLen p key.1 false +
      ldBl p L b key.1 + TraceScan.passLen p key.1 true then
    endBase p + 2 * (n - 1 - ldBl p L b key.1)
  else doneBase p + (if b then 16 else 8) + 16 * (n - (if TraceScan.picks p key.1 = true then
    3 + TraceScan.passLen p key.1 false + ldBl p L b key.1 + TraceScan.passLen p key.1 true
    else 3 + TraceScan.passLen p key.1 false))

/-! ### Positions in the packets -/

theorem wl_ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem wl_ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem ldBody_skip {b : Bool} {c : Nat} :
    ∀ n m o, ldBody p L b c (n + m) 0 (32 * n + lw_Eb p L b c n + o) = ldBody p L b c m n o
  | 0, m, o => by simp [lw_Eb]
  | n + 1, m, o => by
    have ih := ldBody_skip (b := b) (c := c) n (m + 1)
      (32 + lw_G p L b c n + o)
    rw [show n + (m + 1) = n + 1 + m by omega,
      show 32 * n + lw_Eb p L b c n + (32 + lw_G p L b c n + o) =
        32 * (n + 1) + lw_Eb p L b c (n + 1) + o by rw [lw_Eb_succ]; omega] at ih
    rw [ih]
    simp only [ldBody]
    rw [wl_ite_f (by omega), wl_ite_f (by omega)]
    congr 1
    omega

theorem ldBody_sh {b : Bool} {c n m s : Nat} (hs : s < 32) :
    ldBody p L b c (n + (m + 1)) 0 (32 * n + lw_Eb p L b c n + s) = ldPkT p n s := by
  rw [ldBody_skip]
  simp only [ldBody, hs, ↓reduceIte]

theorem ldBody_el {b : Bool} {c n m u : Nat} (hu : u < lw_G p L b c n) :
    ldBody p L b c (n + (m + 1)) 0 (32 * n + lw_Eb p L b c n + (32 + u)) =
      ldElT p L b c n u := by
  rw [ldBody_skip]
  simp only [ldBody, show ¬ (32 + u < 32) by omega, show 32 + u - 32 = u by omega, hu,
    ↓reduceIte]

theorem ldLen_eq {b : Bool} {c : Nat} :
    ∀ m q, 32 * q + lw_Eb p L b c q + ldLen p L b c m q =
      32 * (q + m) + lw_Eb p L b c (q + m)
  | 0, q => by simp [ldLen]
  | m + 1, q => by
    have ih := ldLen_eq (b := b) (c := c) m (q + 1)
    rw [lw_Eb_succ] at ih
    simp only [ldLen]
    rw [show q + (m + 1) = q + 1 + m by omega]
    omega

theorem ldBl_len {b : Bool} {c : Nat} : ldBl p L b c = ldLen p L b c (ldM p L c) 0 := by
  have := ldLen_eq (p := p) (L := L) (b := b) (c := c) (ldM p L c) 0
  simp only [lw_Eb, Nat.mul_zero, Nat.zero_add] at this
  unfold ldBl; omega

/-! ### The elections after a packet -/

theorem wl_G_cases (b : Bool) (c q : Nat) :
    lw_G p L b c q = 0 ∨ (q = 0 ∧ lw_G p L b c q = 12) ∨
      (2 ≤ q ∧ q % 2 = 0 ∧ lw_G p L b c q = 6) ∨ (q % 2 = 1 ∧ lw_G p L b c q = 3) := by
  unfold lw_G
  split_ifs <;> omega

/-! ### The schedule grows -/

theorem wl_slot {q : Nat} (hq : q ≤ 2 * bmax p) : Ld.slot p q = (q - 2) / 2 := by
  unfold Ld.slot slotOf; omega

theorem wl_xo_lt (j : Nat) (h : j < 32) : ldXo j < 80 := by
  unfold ldXo; split_ifs <;> omega

theorem wl_xo_mono {j : Nat} (h : j + 1 < 32) : ldXo j < ldXo (j + 1) := by
  unfold ldXo; split_ifs <;> omega

theorem wl_pk_mono {q j : Nat} (h : j + 1 < 32) :
    ldPkT p q j < ldPkT p q (j + 1) := by
  have := wl_xo_mono h
  unfold ldPkT
  split_ifs
  · omega
  · omega
  all_goals (apply clk_lt_of_off; omega)

theorem wl_bmax : 1 ≤ bmax p := by unfold bmax; omega

private theorem wl_span : span = 4096 := rfl

theorem wl_el_mono {b : Bool} {c q u : Nat}
    (hu : u + 1 < lw_G p L b c q) : ldElT p L b c q u < ldElT p L b c q (u + 1) := by
  have hg := wl_G_cases (p := p) (L := L) b c q
  have h3 : u % 3 < 2 ∨ (u % 3 = 2 ∧ (u + 1) / 3 = u / 3 + 1 ∧ (u + 1) % 3 = 0) := by omega
  have h4 : u % 3 < 2 → (u + 1) / 3 = u / 3 ∧ (u + 1) % 3 = u % 3 + 1 := by omega
  unfold ldElT
  split_ifs with h0 h6
  · omega
  · apply clk_lt_of_off; omega
  · apply clk_lt_of_off
    rcases hg with hg | ⟨_, hg⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ <;> omega

theorem wl_pk_el {b : Bool} {c q : Nat} (hq : q + 1 ≤ 2 * bmax p) (hG : 0 < lw_G p L b c q) :
    ldPkT p q 31 < ldElT p L b c q 0 := by
  have hg := wl_G_cases (p := p) (L := L) b c q
  have h1 := wl_slot (p := p) (q := q) (by omega)
  have h2 := wl_slot (p := p) (q := q + 1) hq
  unfold ldPkT ldElT ldXo
  rw [h1, h2]
  simp only [clk, span, pipeBase]
  split_ifs <;> omega

theorem wl_el_pk {b : Bool} {c q : Nat} (hq : q + 2 ≤ 2 * bmax p) (hG : 0 < lw_G p L b c q) :
    ldElT p L b c q (lw_G p L b c q - 1) < ldPkT p (q + 1) 0 := by
  have hg := wl_G_cases (p := p) (L := L) b c q
  have h2 := wl_slot (p := p) (q := q + 1) (by omega)
  unfold ldPkT ldElT ldXo
  rw [h2]
  simp only [clk, span, pipeBase]
  split_ifs <;> omega

theorem wl_pk_pk {q : Nat} (hq : q + 2 ≤ 2 * bmax p) :
    ldPkT p q 31 < ldPkT p (q + 1) 0 := by
  have h1 := wl_slot (p := p) (q := q) (by omega)
  have h2 := wl_slot (p := p) (q := q + 1) (by omega)
  unfold ldPkT ldXo
  rw [h1, h2]
  simp only [clk, span, pipeBase]
  split_ifs <;> omega

theorem wl_body_zero {b : Bool} {c m q : Nat} : ldBody p L b c (m + 1) q 0 = ldPkT p q 0 := by
  simp [ldBody]

theorem wl_body_mono {b : Bool} {c : Nat} :
    ∀ m q o, q + m ≤ 2 * bmax p → o + 1 < ldLen p L b c m q →
      ldBody p L b c m q o < ldBody p L b c m q (o + 1)
  | 0, q, o, _, h => by simp [ldLen] at h
  | m + 1, q, o, hq, h => by
    simp only [ldLen] at h
    simp only [ldBody]
    by_cases h1 : o + 1 < 32
    · rw [wl_ite_t (by omega), wl_ite_t h1]
      exact wl_pk_mono h1
    by_cases h2 : o + 1 = 32
    · obtain rfl : o = 31 := by omega
      rw [wl_ite_t (by omega), wl_ite_f (by omega)]
      by_cases hG : 0 < lw_G p L b c q
      · rw [wl_ite_t (by omega)]
        exact wl_pk_el (by omega) hG
      · rw [wl_ite_f (by omega)]
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by
          cases m
          · simp [ldLen] at h; omega
          · rfl⟩
        rw [show 31 + 1 - 32 - lw_G p L b c q = 0 by omega, wl_body_zero]
        exact wl_pk_pk (by omega)
    rw [wl_ite_f (by omega), wl_ite_f h1]
    by_cases h3 : o + 1 - 32 < lw_G p L b c q
    · rw [wl_ite_t (by omega), wl_ite_t h3,
        show o + 1 - 32 = o - 32 + 1 by omega]
      exact wl_el_mono (by omega)
    by_cases h4 : o + 1 - 32 = lw_G p L b c q
    · rw [wl_ite_t (by omega), wl_ite_f h3]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by
        cases m
        · simp [ldLen] at h; omega
        · rfl⟩
      rw [show o + 1 - 32 - lw_G p L b c q = 0 by omega, wl_body_zero,
        show o - 32 = lw_G p L b c q - 1 by omega]
      exact wl_el_pk (by omega) (by omega)
    rw [wl_ite_f (by omega), wl_ite_f h3,
      show o + 1 - 32 - lw_G p L b c q = o - 32 - lw_G p L b c q + 1 by omega]
    exact wl_body_mono m (q + 1) _ (by omega) (by omega)

theorem wl_pk_bd {q j : Nat} (hq : q + 1 ≤ 2 * bmax p) (hj : j < 32) :
    primeBase p + 24 ≤ ldPkT p q j ∧ ldPkT p q j < tailBase p := by
  have h1 := wl_slot (p := p) (q := q) (by omega)
  have := wl_xo_lt j hj
  have : 16 ≤ ldXo j := by unfold ldXo; omega
  have hbL : bandL = 3072 := rfl
  unfold ldPkT tailBase
  rw [h1]
  simp only [clk, span, pipeBase, hbL]
  split_ifs <;> omega

theorem wl_el_bd {b : Bool} {c q u : Nat} (hq : q + 1 ≤ 2 * bmax p) (hu : u < lw_G p L b c q) :
    primeBase p + 24 ≤ ldElT p L b c q u ∧ ldElT p L b c q u < tailBase p := by
  have hg := wl_G_cases (p := p) (L := L) b c q
  have h2 := wl_slot (p := p) (q := q + 1) hq
  have hbL : bandL = 3072 := rfl
  unfold ldElT tailBase
  rw [h2]
  simp only [clk, span, pipeBase, hbL]
  split_ifs <;> omega

theorem wl_body_bd {b : Bool} {c : Nat} :
    ∀ m q o, q + m ≤ 2 * bmax p → o < ldLen p L b c m q →
      primeBase p + 24 ≤ ldBody p L b c m q o ∧ ldBody p L b c m q o < tailBase p
  | 0, q, o, _, h => by simp [ldLen] at h
  | m + 1, q, o, hq, h => by
    simp only [ldLen] at h
    simp only [ldBody]
    split_ifs with h1 h2
    · exact wl_pk_bd (by omega) h1
    · exact wl_el_bd (by omega) h2
    · exact wl_body_bd m (q + 1) _ (by omega) (by omega)

theorem wl_M (c : Nat) : 2 ≤ ldM p L c ∧ ldM p L c ≤ 2 * bmax p := by
  have := TraceScanLd.lw_ldPk_ge (p := p) (L := L) (g := c * L.block)
  have := wl_bmax (p := p)
  unfold ldM; omega

theorem wl_Bl (b : Bool) (c : Nat) : 64 ≤ ldBl p L b c := by
  have := (wl_M (p := p) (L := L) c).1
  unfold ldBl; omega

/-- **The loader schedule grows.** -/
theorem ldS_mono (hp : Pre p L m) (b : Bool) (c : Nat × Nat) (n : Nat) :
    ldS p L b c n < ldS p L b c (n + 1) := by
  have hP := gm_passLen_le hp c.1 false
  have hPl := gm_passLen_le hp c.1 true
  have hP7 := NextLag.pl_reached hp (c := c.1) (late := false) (r := 0)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  have hPl7 := NextLag.pl_reached hp (c := c.1) (late := true) (r := 0)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  have hM := wl_M (p := p) (L := L) c.1
  have hB := wl_Bl (p := p) (L := L) b c.1
  have hBl := ldBl_len (p := p) (L := L) (b := b) (c := c.1)
  have htl : tailBase p + span = endBase p := rfl
  have hdn : endBase p + 4 * cmax p + 8 = doneBase p := rfl
  have hpb : scanBase + 2 * (7 * p.batch + 15) < primeBase p + 24 := by
    unfold primeBase cmax; omega
  have hsp : span = 4096 := rfl
  have hse := scanBase_le_endBase p
  have hpt : primeBase p + 24 ≤ tailBase p := by
    unfold tailBase clk pipeBase; omega
  have hc : cmax p = 7 * (p.batch + 3) + 6 := rfl
  have hbd : ∀ o, o < ldBl p L b c.1 → primeBase p + 24 ≤ ldBody p L b c.1 (ldM p L c.1) 0 o ∧
      ldBody p L b c.1 (ldM p L c.1) 0 o < tailBase p := fun o h =>
    wl_body_bd (p := p) (L := L) (b := b) (c := c.1) (ldM p L c.1) 0 o (by omega) (hBl ▸ h)
  have hmo : ∀ o, o + 1 < ldBl p L b c.1 → ldBody p L b c.1 (ldM p L c.1) 0 o <
      ldBody p L b c.1 (ldM p L c.1) 0 (o + 1) := fun o h =>
    wl_body_mono (p := p) (L := L) (b := b) (c := c.1) (ldM p L c.1) 0 o (by omega) (hBl ▸ h)
  clear hBl
  unfold ldS
  generalize TraceScan.passLen p c.1 false = P at *
  generalize TraceScan.passLen p c.1 true = Pl at *
  generalize ldBl p L b c.1 = B at *
  generalize ldBody p L b c.1 (ldM p L c.1) 0 = F at *
  by_cases h3 : n + 1 < 3
  · simp only [h3, show n < 3 by omega, ↓reduceIte]
    have : n < 2 := by omega
    interval_cases n <;> decide
  by_cases h3' : n + 1 = 3
  · obtain rfl : n = 2 := by omega
    simp only [show (2 : Nat) < 3 from by decide, show ¬ (2 + 1 < 3) from by decide,
      show 2 + 1 < 3 + P from by omega, ↓reduceIte]
    simp [NextLag.startS, scanBase]
  simp only [h3, show ¬ n < 3 by omega, ↓reduceIte]
  by_cases ha : n + 1 < 3 + P
  · simp only [ha, show n < 3 + P by omega, ↓reduceIte]; omega
  simp only [ha, ↓reduceIte]
  by_cases hpk : TraceScan.picks p c.1 = true
  · simp only [hpk, true_and]
    by_cases hb : n + 1 < 3 + P + B
    · simp only [hb, ↓reduceIte]
      by_cases ha' : n < 3 + P
      · simp only [ha', ↓reduceIte]
        have := (hbd (n + 1 - 3 - P) (by omega)).1
        omega
      · simp only [ha', show n < 3 + P + B by omega, ↓reduceIte]
        have := hmo (n - 3 - P) (by omega)
        rw [show n - 3 - P + 1 = n + 1 - 3 - P by omega] at this
        exact this
    · simp only [hb, ↓reduceIte]
      have ha' : ¬ n < 3 + P := by omega
      simp only [ha', ↓reduceIte]
      by_cases hb' : n < 3 + P + B
      · simp only [hb', ↓reduceIte]
        have := (hbd (n - 3 - P) (by omega)).2
        split_ifs <;> omega
      · simp only [hb', ↓reduceIte]
        split_ifs <;> omega
  · rw [Bool.not_eq_true] at hpk
    simp only [hpk, Bool.false_eq_true, false_and, ↓reduceIte]
    split_ifs <;> omega

theorem ldS_pos (b : Bool) (c : Nat × Nat) (n : Nat) : 0 < ldS p L b c n := by
  unfold ldS
  split_ifs with h h1 h2
  · have : n < 3 := h
    interval_cases n <;> decide
  · simp [scanBase]
  · have := (wl_body_bd (p := p) (L := L) (b := b) (c := c.1) (ldM p L c.1) 0
      (n - 3 - TraceScan.passLen p c.1 false) (by have := wl_M (p := p) (L := L) c.1; omega)
      (by rw [← ldBl_len]; omega)).1
    omega
  all_goals
    have h1 : 0 < endBase p := by unfold endBase span; omega
    have h2 : 0 < doneBase p := by unfold doneBase; omega
    omega

/-! ### The collective sites -/

/-- The loader's collective sites: the scan's shuffles and ballot, the page-row shuffles, the
elections. -/
@[expose] def wl_cs : Loader.Site → Bool
  | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _ | .xl .. | .xh .. | .te _ _
  | .de => true
  | _ => false

/-- The loader lane's collective sites: the startup's shuffles and `wl_cs`. -/
@[expose] def ldC (p : Params) (L : Launch) (g : Nat) : (ctl p L g).D → Bool
  | .inl s => match s.site with | .sh _ => true | _ => false
  | .inr ⟨.loader _, d⟩ => wl_cs d.site
  | .inr _ => false

theorem wl_cs_of {s : Loader.Site} (h : TraceScanLd.shAt s + TraceScanLd.vtAt s = 0)
    (hte : ∀ t i, s ≠ .te t i) (hde : s ≠ .de) : wl_cs s = false := by
  cases s <;> simp_all [wl_cs, TraceScanLd.shAt, TraceScanLd.vtAt]

theorem wl_cs_sh {s : Loader.Site} (h : TraceScanLd.shAt s = 1) : wl_cs s = true := by
  cases s <;> simp_all [wl_cs, TraceScanLd.shAt]

theorem wl_cs_vt {s : Loader.Site} (h : TraceScanLd.vtAt s = 1) : wl_cs s = true := by
  cases s <;> simp_all [wl_cs, TraceScanLd.vtAt]

/-- **`WarpSched.ev` of the loader warps.** -/
theorem ld_ev (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {b : Bool} {g k : Nat}
    (hg : g < L.threads) (hw : Role.ofWarp (warp L g) = .loader b)
    {σ : (ctl p L g).D} {e : Event} (hσ : Frame.stateAt (ctl p L) X g k = some (some σ))
    (he : X.get (g, k) = some e) : isWarpColl e = ldC p L g σ := by
  have hnu := Time.noUb_get hub he
  have hw0 := TraceScanLd.lw_warp_ne0 hw
  rcases σ with s | ⟨i, d⟩
  · rw [(start_kind0 hp hX hub hg hw0 hσ he).2.2]
    have hE := start_ev hp hX he hnu hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    have hei := NextLag.no_ei hp hX hg hw0 hσ
    obtain ⟨pc, kd⟩ := e
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl) | omega
    | elect j => cases hei
    | init n => cases hei
    | fence => have h : kd = .fenceMbarInit := hE; subst h; rfl
    | bar => have h : kd = .bar 0 none .sync := hE; subst h; rfl
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := fires hp hX he hnu hσ
    have hev : Loader.Ev p L g (Loader.wOf b) d e := Loader.shape hp hin hat hc hf
    have hok := TraceScanLd.lw_okW_ld hp hX htr hg hw he
    obtain ⟨c1, c2, -⟩ := TraceScanLd.ev_counts hev
    change isWarpColl e = wl_cs d.site
    obtain ⟨pc, kd⟩ := e
    cases kd
    case shfl =>
      simp [TraceScan.sh, Execution.isShfl] at c1
      exact (wl_cs_sh c1.symm).symm
    case vote =>
      simp [TraceScan.vt, TraceScan.isVoteE] at c2
      exact (wl_cs_vt c2.symm).symm
    case elect =>
      rcases TraceScanLd.lw_ev_el hev rfl with ⟨t, i, h⟩ | h <;> rw [h] <;> rfl
    case warpBar => simp [TraceScanLd.lw_okW] at hok
    all_goals
      simp [TraceScan.sh, TraceScan.vt, Execution.isShfl, TraceScan.isVoteE] at c1 c2
      refine (wl_cs_of (by omega) (fun t i h => ?_) (fun h => ?_)).symm <;>
        (rcases d with ⟨site, v, kk⟩; simp only at h; subst h; simp only [Loader.Ev] at hev
         rcases hev with ⟨_, _, _, h'⟩ | ⟨f, h'⟩
         · cases h'
         · exact hnu f h')

/-! ### The drain's last sites -/

section Drn
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
variable {g w : Nat}

/-- The drain's sites after its slot waits. -/
@[expose] def wl_drn : Loader.Site → Bool
  | .dq | .de | .da | .exit => true
  | _ => false

macro "wl_drn_ite" : tactic => `(tactic| (simp only [D.ite, D.iteS]; split_ifs <;> rfl))

theorem wl_drn_scanExit (l : Bool) (d : D) (gx cur : BitVec 64) :
    wl_drn (scanExit p l d gx cur).site = false := by
  unfold scanExit; wl_drn_ite

theorem wl_drn_passStart (l : Bool) (d : D) : wl_drn (passStart p L g l d).site = false := by
  unfold passStart; wl_drn_ite

theorem wl_drn_loopHead (l : Bool) (d : D) (a b : BitVec 64) :
    wl_drn (loopHead p L g l d a b).site = false := by
  unfold loopHead
  simp only [D.ite]
  split_ifs
  · exact wl_drn_scanExit ..
  all_goals rfl

theorem wl_drn_afterTotal (k : Epilogue.Scan) (d : D) (x : BitVec 64) :
    wl_drn (afterTotal p L g k d x).site = false := by
  unfold afterTotal
  cases k <;> simp only [D.ite] <;> split_ifs <;>
    first | exact wl_drn_scanExit .. | exact wl_drn_loopHead ..

theorem wl_drn_afterTiles {d d' : D} {x : BitVec 64} (h : afterTiles p L g d x = some d') :
    wl_drn d'.site = false := by
  unfold afterTiles at h
  dsimp only at h
  split at h
  · split at h
    · simp only [Option.some.injEq, D.ite] at h
      subst h
      split_ifs <;> rfl
    · cases h
  · cases h

theorem wl_drn_pgEnter (d : D) (per : Per) (it : Fin 2) :
    wl_drn (pgEnter p L g d per it).site = false := by
  unfold pgEnter; wl_drn_ite

theorem wl_drn_afterTail (d : D) : wl_drn (afterTail p L g d).site = false := by
  unfold afterTail D.iteS
  split
  · exact wl_drn_passStart ..
  · exact wl_drn_pgEnter ..

theorem wl_drn_afterWarm (d : D) : wl_drn (afterWarm p L g w d).site = false := by
  unfold afterWarm
  dsimp only [D.iteS]
  split
  · exact wl_drn_afterTail ..
  · rfl

theorem wl_drn_afterArrive (d : D) (per : Per) (v : Bool) :
    wl_drn (afterArrive p L g w d per v).site = false := by
  cases per <;> cases v <;> simp only [afterArrive]
  · wl_drn_ite
  · unfold afterPrime D.iteS
    split
    · exact wl_drn_afterWarm ..
    · exact wl_drn_pgEnter ..
  · wl_drn_ite
  · unfold warmEnd D.iteS
    split
    · exact wl_drn_pgEnter ..
    · exact wl_drn_afterWarm ..
  · rfl
  · unfold steadyEnd D.iteS
    split
    · exact wl_drn_pgEnter ..
    · exact wl_drn_passStart ..

theorem wl_drn_groupEnd (d : D) (t : Fin 7) : wl_drn (groupEnd p L g d t).site = false := by
  fin_cases t <;> simp only [groupEnd] <;> first | rfl | exact wl_drn_afterTail ..

theorem wl_drn_teNext (d : D) (t : Fin 7) (i : Fin 3) :
    wl_drn (teNext p L g d t i).site = false := by
  fin_cases i <;> simp only [teNext] <;> first | rfl | exact wl_drn_groupEnd ..

theorem wl_drn_teElected (d : D) (t : Fin 7) (i : Fin 3) :
    wl_drn (teElected d t i).site = false := by
  fin_cases i <;> rfl

theorem wl_drn_pkStart (d : D) (per : Per) (v : Bool) :
    wl_drn (pkStart L g d per v).site = false := by
  unfold pkStart; split_ifs <;> rfl

/-- A step's successor is no drain site. -/
@[expose] def wl_DTgt (p : Params) (L : Launch) (g w : Nat) (s : Site) : Prop :=
  ∀ (v : V) (kk : Fin 2) (e : Event) (d' : D), succ p L g w ⟨s, v, kk⟩ e = some (some d') →
    wl_drn d'.site = false

set_option hygiene false in
macro "wl_dt" : tactic => `(tactic| (
  intro v kk e d' hn
  obtain ⟨pc, kd⟩ := e
  cases kd <;> (try simp only [succ, word32, toExit, reduceCtorEq] at hn) <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hn) <;>
    (try subst hn)
  all_goals first
    | rfl
    | exact wl_drn_passStart ..
    | exact wl_drn_afterTotal ..
    | exact wl_drn_pgEnter ..
    | exact wl_drn_afterArrive ..
    | exact wl_drn_groupEnd ..
    | exact wl_drn_teNext ..
    | exact wl_drn_teElected ..
    | exact wl_drn_pkStart ..
    | (simp only [Option.map_eq_some_iff, Option.some.injEq] at hn
       obtain ⟨a, ha, rfl⟩ := hn
       exact wl_drn_afterTiles ha)
    | wl_drn_ite))

theorem wl_dt_setmax : wl_DTgt p L g w .setmax := by wl_dt
theorem wl_dt_word {k : Epilogue.Scan} : wl_DTgt p L g w (.word k) := by wl_dt
theorem wl_dt_down {k : Epilogue.Scan} : wl_DTgt p L g w (.down k) := by wl_dt
theorem wl_dt_up {k : Epilogue.Scan} {j : Fin 5} : wl_DTgt p L g w (.up k j) := by wl_dt
theorem wl_dt_total {k : Epilogue.Scan} : wl_DTgt p L g w (.total k) := by wl_dt
theorem wl_dt_vote {l : Bool} : wl_DTgt p L g w (.vote l) := by wl_dt
theorem wl_dt_pre {l : Bool} : wl_DTgt p L g w (.pre l) := by wl_dt
theorem wl_dt_tiles {l : Bool} : wl_DTgt p L g w (.tiles l) := by wl_dt
theorem wl_dt_q0 : wl_DTgt p L g w .q0 := by wl_dt
theorem wl_dt_q1 : wl_DTgt p L g w .q1 := by wl_dt
theorem wl_dt_uk : wl_DTgt p L g w .uk := by wl_dt
theorem wl_dt_pgLd {per : Per} {it : Fin 2} : wl_DTgt p L g w (.pgLd per it) := by wl_dt
theorem wl_dt_pgSt {per : Per} {it : Fin 2} : wl_DTgt p L g w (.pgSt per it) := by wl_dt
theorem wl_dt_rwSt {per : Per} {it : Fin 2} : wl_DTgt p L g w (.rwSt per it) := by wl_dt
theorem wl_dt_slot {per : Per} {hv : Bool} : wl_DTgt p L g w (.slot per hv) := by wl_dt
theorem wl_dt_ptP {per : Per} {hv : Bool} {it : Fin 2} : wl_DTgt p L g w (.ptP per hv it) := by
  wl_dt
theorem wl_dt_ptR {per : Per} {hv : Bool} {it : Fin 2} : wl_DTgt p L g w (.ptR per hv it) := by
  wl_dt
theorem wl_dt_ptS {per : Per} {hv : Bool} {it : Fin 2} : wl_DTgt p L g w (.ptS per hv it) := by
  wl_dt
theorem wl_dt_lw {per : Per} {hv : Bool} {h : Fin 2} : wl_DTgt p L g w (.lw per hv h) := by
  wl_dt
theorem wl_dt_xl {per : Per} {hv : Bool} {i : Fin 16} : wl_DTgt p L g w (.xl per hv i) := by
  wl_dt
theorem wl_dt_xh {per : Per} {hv : Bool} {i : Fin 16} : wl_DTgt p L g w (.xh per hv i) := by
  wl_dt
theorem wl_dt_cp {per : Per} {hv : Bool} {i : Fin 16} {c : Fin 2} :
    wl_DTgt p L g w (.cp per hv i c) := by wl_dt
theorem wl_dt_commit {per : Per} {hv : Bool} : wl_DTgt p L g w (.commit per hv) := by wl_dt
theorem wl_dt_arrive {per : Per} {hv : Bool} : wl_DTgt p L g w (.arrive per hv) := by wl_dt
theorem wl_dt_tw {t : Fin 7} : wl_DTgt p L g w (.tw t) := by wl_dt
theorem wl_dt_te {t : Fin 7} {i : Fin 3} : wl_DTgt p L g w (.te t i) := by wl_dt
theorem wl_dt_ta {t : Fin 7} : wl_DTgt p L g w (.ta t) := by wl_dt
theorem wl_dt_tc {t : Fin 7} {c : Fin 2} : wl_DTgt p L g w (.tc t c) := by wl_dt

/-- **A drain site is entered only from a slot wait of the drain or from a drain site.** -/
theorem wl_drn_step {s : Site} {v : V} {kk : Fin 2} {e : Event} {d' : D}
    (hn : succ p L g w ⟨s, v, kk⟩ e = some (some d')) (hd : wl_drn d'.site = true) :
    (∃ j, s = .dw j) ∨ wl_drn s = true := by
  have h : ∀ (s : Site), (∀ j, s ≠ .dw j) → wl_drn s = false → wl_DTgt p L g w s := by
    intro s h1 h2
    cases s
    case dw j => exact absurd rfl (h1 j)
    case dq | de | da | exit => cases h2
    case setmax => exact wl_dt_setmax
    case word => exact wl_dt_word
    case down => exact wl_dt_down
    case up => exact wl_dt_up
    case total => exact wl_dt_total
    case vote => exact wl_dt_vote
    case pre => exact wl_dt_pre
    case tiles => exact wl_dt_tiles
    case q0 => exact wl_dt_q0
    case q1 => exact wl_dt_q1
    case uk => exact wl_dt_uk
    case pgLd => exact wl_dt_pgLd
    case pgSt => exact wl_dt_pgSt
    case rwSt => exact wl_dt_rwSt
    case slot => exact wl_dt_slot
    case ptP => exact wl_dt_ptP
    case ptR => exact wl_dt_ptR
    case ptS => exact wl_dt_ptS
    case lw => exact wl_dt_lw
    case xl => exact wl_dt_xl
    case xh => exact wl_dt_xh
    case cp => exact wl_dt_cp
    case commit => exact wl_dt_commit
    case arrive => exact wl_dt_arrive
    case tw => exact wl_dt_tw
    case te => exact wl_dt_te
    case ta => exact wl_dt_ta
    case tc => exact wl_dt_tc
  by_contra hc
  push Not at hc
  have := h s (fun j hj => hc.1 j hj) (by simpa using hc.2) v kk e d' hn
  rw [this] at hd
  cases hd

end Drn

/-! ### The drain's elections -/

section LdFin
open PTX.Kernels.TmlFa4Fwd.Proof.Loader PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

/-- **The drain's elections**: only warp 14 reaches its drain's last sites; its elected lane
holds one more election at the arrival, and a lane at the return one more on warp 14. -/
@[expose] def wl_Fin (p : Params) (L : Launch) (b : Bool) (c : Nat) (s : Site) (x nc : Nat) :
    Prop :=
  (wl_drn s = true → s ≠ .exit → b = false) ∧
  (s = .da → x = lw_Eb p L b c nc + 1) ∧
  (s = .exit → x = lw_Eb p L b c nc + (if b then 0 else 1))

theorem wl_dw_succ {g w : Nat} {j : Fin 3} {v : V} {kk : Fin 2} {e : Event} {d' : D}
    (hn : succ p L g w ⟨.dw j, v, kk⟩ e = some (some d')) (hd : wl_drn d'.site = true) :
    (d'.site = .exit ∧ not14 w = true) ∨ (d'.site = .dq ∧ not14 w = false) := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [succ, reduceCtorEq] at hn
  split at hn
  · rename_i h
    simp only [toExit] at hn
    split at hn
    · simp only [Option.some.injEq] at hn; subst hn; exact .inl ⟨rfl, h.2.2⟩
    · cases hn
  · simp only [Option.some.injEq] at hn
    subst hn
    split at hd
    · fin_cases j <;> simp only [dwNext, D.ite] at hd ⊢ <;> split_ifs at hd ⊢ <;>
        first | exact .inl ⟨rfl, by assumption⟩ | exact .inr ⟨rfl, by simp_all⟩ |
          (simp [wl_drn] at hd)
    · cases hd

theorem wl_dq_succ {g w : Nat} {v : V} {kk : Fin 2} {e : Event} {d' : D}
    (hn : succ p L g w ⟨.dq, v, kk⟩ e = some (some d')) : d'.site = .de ∨ d'.site = .dq := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [succ, reduceCtorEq, Option.some.injEq] at hn
  subst hn
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

theorem wl_de_succ {g w : Nat} {v : V} {kk : Fin 2} {e : Event} {d' : D}
    (hn : succ p L g w ⟨.de, v, kk⟩ e = some (some d')) :
    lw_isEl e = true ∧ (d'.site = .da ∨ d'.site = .exit) := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [succ, reduceCtorEq] at hn
  refine ⟨rfl, ?_⟩
  split at hn
  · simp only [Option.some.injEq] at hn; subst hn; exact .inl rfl
  · simp only [toExit] at hn
    split at hn
    · simp only [Option.some.injEq] at hn; subst hn; exact .inr rfl
    · cases hn

theorem wl_da_succ {g w : Nat} {v : V} {kk : Fin 2} {e : Event} {d' : D}
    (hn : succ p L g w ⟨.da, v, kk⟩ e = some (some d')) : d'.site = .exit := by
  simp only [succ, toExit] at hn
  split at hn
  · simp only [Option.some.injEq] at hn; subst hn; rfl
  · cases hn

/-- **The loader lane's elections at every state**, its trace's end included. -/
theorem wl_inv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : TraceSched.CollSched L} {b0 : Bool}
    (hS : TraceScan.Follows L S (.loader b0) (ldColl p L X) (ldTotal p L)) {g : Nat}
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .loader b0)
    (hrb : ∀ k, TraceSched.RecvBefore L X S g k) :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b0, d⟩)) →
      lw_Ok p L b0 (g / L.block) d.site (lw_elc X g k) (cmc X g k) ∧
        wl_Fin p L b0 (g / L.block) d.site (lw_elc X g k) (cmc X g k) := by
  have hb0 : 0 < L.block := by rw [hp.block]; omega
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b0)
    (fun d k => lw_Ok p L b0 (g / L.block) d.site (lw_elc X g k) (cmc X g k) ∧
      wl_Fin p L b0 (g / L.block) d.site (lw_elc X g k) (cmc X g k)) ?_ ?_
  · intro k s e hσ he h1
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hF := ls_linv hp hX hS hg hr (k + 1) _ hk h1 (ls_noUb hub g _) (hrb _)
    have hc0 : cmc X g (k + 1) = 0 := by
      have := hF; simp only [LFits, ↓reduceIte] at this; exact this.2.2
    show lw_Ok p L b0 (g / L.block) Site.setmax _ _ ∧ wl_Fin p L b0 (g / L.block) Site.setmax _ _
    refine ⟨lw_ok_pt (s := .setmax) rfl ?_, fun h => by simp [wl_drn] at h,
      fun h => (nomatch h), fun h => (nomatch h)⟩
    rw [lw_start_elc hp hX hg (lw_warp_ne0 hr) hσ, hc0]; rfl
  · intro k d e d' hσ hP he hn
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hnu := Time.noUb_get hub he
    have hF := ls_linv hp hX hS hg hr k d hk.le hσ (ls_noUb hub g k) (hrb k)
    obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he hnu hσ
    have hev : Ev p L g (wOf b0) d e := Loader.shape hp hin hat hc hf
    obtain ⟨hO, hJ⟩ := hP
    obtain ⟨s, v, kk⟩ := d
    have h2 := lw_step_all hb0 s v kk e d' _ _ _ _ hO hF hev hn
    have he1 := Thread.countP_succ (X := X) he lw_isEl
    have hc1 := Thread.countP_succ (X := X) he TraceLoader.isACom
    have hcm := (ev_counts hev).2.2
    simp only [lw_elc, cmc] at h2 hO hJ ⊢
    rw [he1, hc1]
    refine ⟨h2, ?_⟩
    by_cases hd : wl_drn d'.site = true
    · rcases wl_drn_step (p := p) (L := L) (g := g) (e := e) hn hd with ⟨j, rfl⟩ | hs
      · have hel := lw_el_zero hev (by simp) (by simp)
        have hx := hO.1 rfl
        simp only [lw_E] at hx
        simp only [cm, cmAt] at hcm
        rcases wl_dw_succ (p := p) (L := L) (g := g) (e := e) hn hd with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [lw_not14] at h4
          subst h4
          refine ⟨fun _ h => absurd h3 h, fun h => (nomatch h3.symm.trans h), fun _ => ?_⟩
          simp only [lw_el] at hel
          rw [hel, hx]
          split_ifs at hcm; simp_all
        · rw [lw_not14] at h4
          subst h4
          refine ⟨fun _ _ => rfl, fun h => (nomatch h3.symm.trans h),
            fun h => (nomatch h3.symm.trans h)⟩
      · obtain ⟨hb, hJda, -⟩ := hJ
        cases s <;> simp only [wl_drn, Bool.false_eq_true] at hs
        · have hb := hb rfl (by simp)
          rcases wl_dq_succ (p := p) (L := L) (g := g) (w := Loader.wOf b0) (e := e) hn with
            h3 | h3 <;>
            exact ⟨fun _ _ => hb, fun h => (nomatch h3.symm.trans h),
              fun h => (nomatch h3.symm.trans h)⟩
        · have hb := hb rfl (by simp)
          obtain ⟨hel, h3⟩ := wl_de_succ (p := p) (L := L) (g := g) (w := Loader.wOf b0) (e := e) hn
          have hx := hO.1 rfl
          simp only [lw_E] at hx
          simp only [cm, cmAt] at hcm
          have he' : lw_el e = 1 := by simp [lw_el, hel]
          subst hb
          refine ⟨fun _ h => ?_, fun _ => ?_, fun _ => ?_⟩
          · rcases h3 with h3 | h3 <;> simp_all
          all_goals (simp only [hel, ↓reduceIte]; rw [hx]; split_ifs at hcm; simp_all)
        · have hb := hb rfl (by simp)
          have h3 := wl_da_succ (p := p) (L := L) (g := g) (w := Loader.wOf b0) (e := e) hn
          have hx := hJda rfl
          have hel := lw_el_zero hev (by simp) (by simp)
          simp only [cm, cmAt] at hcm
          subst hb
          refine ⟨fun _ h => absurd h3 h, fun h => (nomatch h3.symm.trans h), fun _ => ?_⟩
          simp only [lw_el] at hel
          rw [hel, hx]
          split_ifs at hcm; simp_all
        · simp [succ] at hn
    · refine ⟨fun h => absurd h hd, fun h => ?_, fun h => ?_⟩ <;> rw [h] at hd <;>
        simp [wl_drn] at hd

end LdFin

/-! ### The schedule's regions -/

section Regions
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
variable {b : Bool} {c w n : Nat}

theorem wl_S1 (h3 : 3 ≤ n) (h : n < 3 + TraceScan.passLen p c false) :
    ldS p L b (c, w) n = scanBase + 2 * n := by
  unfold ldS
  dsimp only
  rw [wl_ite_f (by omega), wl_ite_t h]

theorem wl_SB (hpk : TraceScan.picks p c = true)
    (h1 : 3 + TraceScan.passLen p c false ≤ n)
    (h2 : n < 3 + TraceScan.passLen p c false + ldBl p L b c) :
    ldS p L b (c, w) n =
      ldBody p L b c (ldM p L c) 0 (n - 3 - TraceScan.passLen p c false) := by
  unfold ldS
  dsimp only
  rw [wl_ite_f (by omega), wl_ite_f (by omega), wl_ite_t ⟨hpk, h2⟩]

theorem wl_S2 (hpk : TraceScan.picks p c = true)
    (h1 : 3 + TraceScan.passLen p c false + ldBl p L b c ≤ n)
    (h2 : n < 3 + TraceScan.passLen p c false + ldBl p L b c + TraceScan.passLen p c true) :
    ldS p L b (c, w) n = endBase p + 2 * (n - 1 - ldBl p L b c) := by
  have := wl_Bl (p := p) (L := L) b c
  unfold ldS
  dsimp only
  rw [wl_ite_f (by omega), wl_ite_f (by omega), wl_ite_f (by omega), wl_ite_t ⟨hpk, h2⟩]

/-- The collectives before the drain's election. -/
@[expose] def ldEnd (p : Params) (L : Launch) (b : Bool) (c : Nat) : Nat :=
  if TraceScan.picks p c = true then
    3 + TraceScan.passLen p c false + ldBl p L b c + TraceScan.passLen p c true
  else 3 + TraceScan.passLen p c false

theorem wl_SE (h : ldEnd p L b c ≤ n) :
    ldS p L b (c, w) n = doneBase p + (if b then 16 else 8) + 16 * (n - ldEnd p L b c) := by
  have := wl_Bl (p := p) (L := L) b c
  unfold ldS ldEnd at *
  dsimp only
  by_cases hpk : TraceScan.picks p c = true
  · simp only [hpk, ↓reduceIte, true_and] at h ⊢
    rw [wl_ite_f (by omega), wl_ite_f (by omega), wl_ite_f (by omega), wl_ite_f (by omega)]
  · simp only [hpk, Bool.false_eq_true, ↓reduceIte, false_and] at h ⊢
    rw [wl_ite_f (by omega), wl_ite_f (by omega)]

theorem wl_pos_sh {c q r : Nat} (hq : q < ldM p L c) (hr : r < 32) :
    ldBody p L b c (ldM p L c) 0 (32 * q + lw_Eb p L b c q + r) = ldPkT p q r := by
  have := ldBody_sh (p := p) (L := L) (b := b) (c := c) (n := q) (m := ldM p L c - q - 1) hr
  rwa [show q + (ldM p L c - q - 1 + 1) = ldM p L c by omega] at this

theorem wl_pos_el {c q u : Nat} (hq : q < ldM p L c) (hu : u < lw_G p L b c q) :
    ldBody p L b c (ldM p L c) 0 (32 * q + lw_Eb p L b c q + 32 + u) = ldElT p L b c q u := by
  have := ldBody_el (p := p) (L := L) (b := b) (c := c) (n := q) (m := ldM p L c - q - 1) hu
  rwa [show q + (ldM p L c - q - 1 + 1) = ldM p L c by omega, ← Nat.add_assoc] at this

theorem wl_pos_le {c q : Nat} (hq : q ≤ ldM p L c) :
    32 * q + lw_Eb p L b c q ≤ ldBl p L b c := by
  have h := ldLen_eq (p := p) (L := L) (b := b) (c := c) (ldM p L c - q) q
  rw [show q + (ldM p L c - q) = ldM p L c by omega] at h
  unfold ldBl; omega

theorem wl_pos_eq {c : Nat} : 32 * ldM p L c + lw_Eb p L b c (ldM p L c) = ldBl p L b c := rfl

theorem wl_M_pk (hp : Pre p L m) {g : Nat} (hg : g < L.threads)
    (hpk : TraceScan.picks p (g / L.block) = true) :
    ldM p L (g / L.block) = ldPk p L g := by
  have hb0 : 0 < L.block := by rw [hp.block]; omega
  obtain ⟨t, ht⟩ := (Agree.picks_iff hp (TraceCross.cta_lt hg)).1 hpk
  have h1 := Agree.ld_pk hp hg ht
  have h2 := Agree.tile_n_le_bmax ht
  unfold ldM
  rw [lw_ldPk hb0]
  omega

end Regions

/-! ### The packets' sites -/

section Pkt
open PTX.Kernels.TmlFa4Fwd.Proof.Loader PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

/-- The base time of packet `q`. -/
@[expose] def pkB (p : Params) (q : Nat) : Nat :=
  if q < 2 then primeBase p + 8 + (if q = 1 then 256 else 0)
  else clk p (Ld.slot p q) (bandL + (if q % 2 = 1 then 512 else 128))

theorem wl_pkT_eq (q j : Nat) : ldPkT p q j = pkB p q + ldXo j := by
  unfold ldPkT pkB; split_ifs <;> simp only [clk] <;> omega

/-- The packet sites. -/
abbrev wl_isPk (s : Site) : Prop :=
  (bc s = some .prime ∨ bc s = some .warm ∨ bc s = some .steady) ∧ lw_grp s = false

/-- A packet site's position in its packet's collectives (an arrival: after its shuffles). -/
@[expose] def pkJ (s : Site) : Nat := pktSh s + (if TraceLoader.isArr s then 32 else 0)

/-- The packet of a packet site with `nc` commits before it. -/
@[expose] def pkQ (s : Site) (nc : Nat) : Nat := nc - (if TraceLoader.isArr s then 1 else 0)

/-- **The site offsets against the shuffles**: a shuffle at its shuffle's offset, another site
before the next shuffle, or at most 86. -/
theorem wl_pk_site {s : Site} (hs : wl_isPk s) :
    (wl_cs s = true → pkJ s < 32 ∧ Ld.pkOff s = ldXo (pkJ s)) ∧
      (wl_cs s = false → (pkJ s < 32 → Ld.pkOff s < ldXo (pkJ s)) ∧ Ld.pkOff s ≤ 86) := by
  obtain ⟨hs, hg⟩ := hs
  cases s <;> simp only [bc, reduceCtorEq, Option.some.injEq, or_self] at hs <;>
    simp only [lw_grp, Bool.true_eq_false] at hg <;>
    simp only [wl_cs, pkJ, pktSh, Ld.pkOff, ldXo, TraceLoader.isArr, Bool.false_eq_true,
      ↓reduceIte, true_implies, false_implies, true_and, and_true, Nat.add_zero,
      reduceCtorEq] <;>
    first
      | omega
      | (rename_i i; have := i.isLt; constructor <;> omega)
      | (rename_i h; have := h.isLt; constructor <;> omega)
      | (rename_i i c; have := i.isLt; have := c.isLt; split_ifs <;> constructor <;> omega)
      | (rename_i i; have := i.isLt; split_ifs <;> omega)

theorem wl_rb {o : Blk} {ib a nc : Nat} {v : V} (hR : RoundsB (some o) ib v nc)
    (ho : o ≠ .tma6) (ha : a ≤ ib) (ha' : ib - a ≤ 1) :
    nc - a < pkts v.su.r28 ∧ (o = .prime → nc - a = ib - a) ∧
      (o ≠ .prime → 2 ≤ nc - a ∧ (nc - a) % 2 = ib - a) := by
  unfold RoundsB at hR
  unfold pkts
  cases o
  · simp only at hR; refine ⟨by omega, fun _ => by omega, fun h => absurd rfl h⟩
  · obtain ⟨r, -, h2, h3, h4⟩ := hR
    have h5 := w0_of h2
    generalize sv (Arith32.addi v.su.r28 (-1)) = A
    generalize wRn v.su.r28 = W at *
    generalize w0 v.su.r28 = W0 at *
    subst h5
    refine ⟨by omega, fun h => (nomatch h), fun _ => ⟨by omega, by omega⟩⟩
  · obtain ⟨r, -, h2, h3, h4⟩ := hR
    generalize sv (Arith32.addi v.su.r28 (-1)) = A at *
    generalize wRn v.su.r28 = W at *
    generalize w0 v.su.r28 = W0 at *
    refine ⟨by omega, fun h => (nomatch h), fun _ => ⟨by omega, by omega⟩⟩
  · exact absurd rfl ho

/-- A packet site's time is its packet's base and its offset. -/
theorem wl_pk_time {s : Site} {v : V} {kk : Fin 2} {gh : Time.Ghost} {nc : Nat}
    (hs : wl_isPk s) (hgc : gh isCommitGroup = nc)
    (hR : RoundsB (bc s) (inBlk s) v nc) :
    Ld.time p ⟨s, v, kk⟩ gh = pkB p (pkQ s nc) + Ld.pkOff s := by
  obtain ⟨hs, hgr⟩ := hs
  have hsp : ∀ {a b c : Nat}, clk p a (b + c) = clk p a b + c := by
    intro a b c; unfold clk; omega
  cases s <;> simp only [bc, reduceCtorEq, Option.some.injEq, or_self] at hs <;>
    simp only [lw_grp, Bool.true_eq_false] at hgr
  case pgLd per it | pgSt per it | rwSt per it =>
    simp only [bc, inBlk] at hR
    obtain ⟨-, h2, h3⟩ := wl_rb (a := 0) hR (by cases per <;> simp) (Nat.zero_le _) (by omega)
    simp only [Ld.time, Ld.idx, pkQ, pkB, TraceLoader.isArr, hgc, Bool.false_eq_true,
      ↓reduceIte, Nat.sub_zero] at h2 h3 ⊢
    cases per
    · have := h2 rfl; subst this; simp
    · obtain ⟨h4, h5⟩ := h3 (by decide)
      simp only [show ¬ nc < 2 by omega, show ¬ nc % 2 = 1 by omega, ↓reduceIte, hsp]
    · obtain ⟨h4, h5⟩ := h3 (by decide)
      simp only [show ¬ nc < 2 by omega, show ¬ nc % 2 = 1 by omega, ↓reduceIte, hsp]
  case slot per v | ptP per v _ | ptR per v _ | ptS per v _ | lw per v _ | xl per v _ |
      xh per v _ | cp per v _ _ | commit per v =>
    simp only [bc, inBlk] at hR
    obtain ⟨-, h2, h3⟩ := wl_rb (a := 0) hR (by cases per <;> simp) (Nat.zero_le _)
      (by split <;> omega)
    simp only [Ld.time, Ld.idx, pkQ, pkB, TraceLoader.isArr, hgc, Bool.false_eq_true,
      ↓reduceIte, Nat.sub_zero] at h2 h3 ⊢
    cases per <;> cases v
    · have := h2 rfl; subst this; simp
    · have := h2 rfl; subst this; simp
    all_goals
      obtain ⟨h4, h5⟩ := h3 (by decide)
      simp only [Bool.false_eq_true, ↓reduceIte] at h5
      simp only [show ¬ nc < 2 by omega, ↓reduceIte, hsp]
      split_ifs <;> first | omega | contradiction
  case arrive per v =>
    simp only [bc, inBlk] at hR
    obtain ⟨-, h2, h3⟩ := wl_rb (a := 1) hR (by cases per <;> simp) (by split <;> omega)
      (by split <;> omega)
    simp only [Ld.time, Ld.idx, pkQ, pkB, TraceLoader.isArr, hgc, ↓reduceIte] at h2 h3 ⊢
    cases per <;> cases v
    · have := h2 rfl; simp only [Bool.false_eq_true, ↓reduceIte] at this; simp [this]
    · have := h2 rfl; simp only [↓reduceIte] at this; simp [this]
    all_goals
      obtain ⟨h4, h5⟩ := h3 (by decide)
      simp only [Bool.false_eq_true, ↓reduceIte] at h5
      simp only [show ¬ nc - 1 < 2 by omega, ↓reduceIte, hsp]
      split_ifs <;> first | omega | contradiction


/-- **A packet site's position**: its packet below the tile's packets, its collectives before it
the first pass's and 32 per earlier packet and its own shuffles, its elections the earlier
packets'. -/
theorem wl_pk_pos (hp : Pre p L m) {g : Nat} {s : Site} {v : V} {kk : Fin 2} {ns nv nc : Nat}
    {b : Bool} (hF : LFits p L g ⟨s, v, kk⟩ ns nv nc) (hs : wl_isPk s) :
    pkQ s nc < ldPk p L g ∧
      ns + nv = 3 + TraceScan.passLen p (g / L.block) false + 32 * pkQ s nc + pkJ s ∧
      TraceScan.picks p (g / L.block) = true ∧ lw_E (lw_Eb p L b (g / L.block)) s nc =
        lw_Eb p L b (g / L.block) (pkQ s nc) ∧ RoundsB (bc s) (inBlk s) v nc := by
  obtain ⟨hs', hgr⟩ := hs
  have hb : (bc s).isSome = true := by rcases hs' with h | h | h <;> rw [h] <;> rfl
  obtain ⟨hpos, hpk⟩ := lw_blk_pos hp (d := ⟨s, v, kk⟩) hb hF
  obtain ⟨-, -, f3, ⟨-, hR⟩, -, -⟩ := (lfits_blk hb).mp hF
  have hpk' := ldPk_of (p := p) (L := L) f3
  simp only at hpos hR
  have harr : (if TraceLoader.isArr s then 1 else 0) ≤ inBlk s ∧
      inBlk s - (if TraceLoader.isArr s then 1 else 0) ≤ 1 := by
    cases s <;> simp only [bc, reduceCtorEq, Option.some.injEq, or_self] at hs' <;>
      simp only [lw_grp, Bool.true_eq_false] at hgr <;>
      simp only [inBlk, TraceLoader.isArr, Bool.false_eq_true, ↓reduceIte] <;>
      first | omega | (split <;> omega)
  have hbo : ∃ o, bc s = some o ∧ o ≠ .tma6 := by
    rcases hs' with h | h | h <;> exact ⟨_, h, by decide⟩
  obtain ⟨o, ho, ho6⟩ := hbo
  rw [ho] at hR
  have hrb := wl_rb hR ho6 harr.1 harr.2
  have hnc : (if TraceLoader.isArr s then 1 else 0) ≤ nc := by
    unfold RoundsB at hR
    cases o <;> omega
  refine ⟨?_, ?_, hpk, ?_, ho ▸ hR⟩
  · unfold pkQ; rw [← hpk']; exact hrb.1
  · unfold pkQ pkJ
    cases ha : TraceLoader.isArr s
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hnc ⊢; omega
    · simp only [ha, ↓reduceIte] at hnc ⊢
      have : pktSh s = 0 := by cases s <;> simp_all [TraceLoader.isArr, pktSh]
      omega
  · unfold pkQ
    cases s <;> simp only [bc, reduceCtorEq, Option.some.injEq, or_self] at hs' <;>
      simp only [lw_grp, Bool.true_eq_false] at hgr <;> rfl

/-- **After a packet's shuffles** the schedule is past the packet's sites. -/
theorem wl_after (hp : Pre p L m) {b : Bool} {c w q : Nat}
    (hpk : TraceScan.picks p c = true) (hq : q < ldM p L c) :
    pkB p q + 86 < ldS p L b (c, w)
      (3 + TraceScan.passLen p c false + (32 * q + lw_Eb p L b c q + 32)) := by
  have hM := wl_M (p := p) (L := L) c
  have hle := wl_pos_le (p := p) (L := L) (b := b) (c := c) (q := q + 1) (by omega)
  rw [lw_Eb_succ] at hle
  have hpt : primeBase p + 1024 = pipeBase p := rfl
  have hbL : bandL = 3072 := rfl
  have hsl1 := wl_slot (p := p) (q := q) (by omega)
  have hsl2 := wl_slot (p := p) (q := q + 1) (by omega)
  by_cases hG : 0 < lw_G p L b c q
  · rw [wl_SB hpk (by omega) (by omega), show 3 + TraceScan.passLen p c false +
      (32 * q + lw_Eb p L b c q + 32) - 3 - TraceScan.passLen p c false =
      32 * q + lw_Eb p L b c q + 32 + 0 by omega, wl_pos_el hq hG]
    have hg := wl_G_cases (p := p) (L := L) b c q
    unfold ldElT pkB
    rw [hsl1, hsl2]
    simp only [clk, span, hbL]
    split_ifs <;> omega
  by_cases hq1 : q + 1 < ldM p L c
  · have hle2 := wl_pos_le (p := p) (L := L) (b := b) (c := c) (q := q + 2) (by omega)
    rw [lw_Eb_succ, lw_Eb_succ] at hle2
    rw [wl_SB hpk (by omega) (by omega), show 3 + TraceScan.passLen p c false +
      (32 * q + lw_Eb p L b c q + 32) - 3 - TraceScan.passLen p c false =
      32 * (q + 1) + lw_Eb p L b c (q + 1) + 0 by rw [lw_Eb_succ]; omega, wl_pos_sh hq1 (by omega),
      wl_pkT_eq]
    have hsl3 := wl_slot (p := p) (q := q + 1) (by omega)
    unfold pkB ldXo
    rw [hsl1, hsl3]
    simp only [clk, span, hbL]
    split_ifs <;> omega
  · have hP2 := NextLag.pl_reached hp (c := c) (late := true) (r := 0)
      (fun _ h => absurd h (Nat.not_lt_zero _))
    have hBq : 32 * q + lw_Eb p L b c q + 32 = ldBl p L b c := by
      unfold ldBl; rw [show ldM p L c = q + 1 by omega, lw_Eb_succ]; omega
    rw [hBq, wl_S2 hpk (by omega) (by omega)]
    have h1 : pkB p q + 86 < tailBase p := by
      unfold pkB tailBase
      rw [hsl1]
      simp only [clk, span, hbL]
      split_ifs <;> omega
    have : tailBase p + span = endBase p := rfl
    omega

/-! ### The Bias groups' sites -/

/-- The group of a group site. -/
@[expose] def grpT : Site → Fin 7
  | .tw t | .te t _ | .ta t | .tc t _ => t
  | _ => 0

/-- A group site's elections before it within its packet's. -/
@[expose] def grpU : Site → Nat
  | .tw t => 3 * lw_gOff t
  | .te t i => 3 * lw_gOff t + i.val
  | .ta t => 3 * lw_gOff t + 1
  | .tc t c => 3 * lw_gOff t + 2 + c.val
  | _ => 0

/-- The base time of group `t` with `nc` commits. -/
@[expose] def gB (p : Params) (t : Fin 7) (nc : Nat) : Nat :=
  if t.val < 4 then primeBase p + 136 + 16 * t.val
  else if t.val < 6 then clk p (Ld.slot p nc) (bandL + 384 + 16 * (t.val - 4))
  else clk p (Ld.slot p nc) bandL

theorem wl_grp_time {s : Site} {v : V} {kk : Fin 2} {gh : Time.Ghost} {nc : Nat}
    (hs : lw_grp s = true) (hgc : gh isCommitGroup = nc) :
    Ld.time p ⟨s, v, kk⟩ gh = gB p (grpT s) nc + Ld.gOff s := by
  have hsp : ∀ {a b c : Nat}, clk p a (b + c) = clk p a b + c := by
    intro a b c; unfold clk; omega
  cases s <;> simp only [lw_grp, Bool.false_eq_true] at hs
  case tw t | te t _ | ta t | tc t _ =>
    simp only [Ld.time, Ld.idx, gB, grpT, hgc, Nat.sub_zero]
    by_cases h4 : t.val < 4 <;> by_cases h6 : t.val < 6 <;> simp [h4, h6, hsp]

theorem wl_grp_E {s : Site} {b : Bool} {c nc : Nat} (hs : lw_grp s = true) :
    lw_E (lw_Eb p L b c) s nc = lw_Eb p L b c (nc - 1) + grpU s := by
  cases s <;> simp only [lw_grp, Bool.false_eq_true] at hs <;> simp [lw_E, grpU] <;> omega

/-- **A group site's group**: warp 14's, after the first K packet (groups 0 to 3), after a warm
round's K packet (4, 5), or after the warm rounds (6); its elections within the packet's. -/
theorem wl_grp_facts (hp : Pre p L m) {g : Nat} {s : Site} {v : V} {kk : Fin 2}
    {ns nv nc x : Nat} {b : Bool} (hs : lw_grp s = true)
    (hF : LFits p L g ⟨s, v, kk⟩ ns nv nc) (hO : lw_Ok p L b (g / L.block) s x nc) :
    b = false ∧ 1 ≤ nc ∧ nc - 1 < ldPk p L g ∧
      grpU s + (if s = .tc (grpT s) 1 then 0 else 1) ≤ lw_G p L b (g / L.block) (nc - 1) ∧
      3 * lw_gOff (grpT s) + 3 ≤ lw_G p L b (g / L.block) (nc - 1) ∧
      ((grpT s).val < 4 → nc - 1 = 0) ∧
      ((grpT s).val ≥ 4 → nc - 1 ≠ 0 ∧ ((grpT s).val < 6 ↔
        lw_G p L b (g / L.block) (nc - 1) = 6)) ∧
      ns + nv = 3 + TraceScan.passLen p (g / L.block) false + 32 * nc ∧
      TraceScan.picks p (g / L.block) = true ∧
      x = lw_Eb p L b (g / L.block) (nc - 1) + grpU s := by
  have hb0 : 0 < L.block := by rw [hp.block]; omega
  have hb : b = false := hO.2.1 hs
  subst hb
  have hx := hO.1 (by cases s <;> simp_all [lw_grp, lw_fin])
  rw [wl_grp_E hs] at hx
  have hbk : (bc s).isSome = true := by cases s <;> simp_all [lw_grp, bc]
  obtain ⟨hpos, hpk⟩ := lw_blk_pos hp (d := ⟨s, v, kk⟩) hbk hF
  have hps : pktSh s = 0 := by cases s <;> simp_all [lw_grp, pktSh]
  simp only [hps, Nat.add_zero] at hpos
  obtain ⟨h28, -, -, -⟩ := lw_blk hb0 hbk hF
  obtain ⟨-, -, f3, -, -, -⟩ := (lfits_blk hbk).mp hF
  have hpk' := ldPk_of (p := p) (L := L) f3
  rw [h28] at hpk'
  have hsf : s = .tw (grpT s) ∨ (∃ i, s = .te (grpT s) i) ∨ s = .ta (grpT s) ∨
      ∃ c, s = .tc (grpT s) c := by
    cases s <;> simp_all [lw_grp, grpT]
  have hN := lw_grp_nc (t := grpT s) hb0 hsf hF
  have hu : grpU s + (if s = .tc (grpT s) 1 then 0 else 1) ≤ 3 * lw_gOff (grpT s) + 3 := by
    rcases hsf with h | ⟨i, h⟩ | h | ⟨c, h⟩ <;> rw [h] <;>
      simp only [grpU, grpT, reduceCtorEq, ↓reduceIte, Site.tc.injEq, true_and] <;>
      first | omega | (have := c.isLt; split_ifs <;> omega)
  have h2 := lw_ldPk_ge (p := p) (L := L) (g := g)
  have ht7 := (grpT s).isLt
  unfold lw_GN at hN
  have key : 1 ≤ nc ∧ nc - 1 < ldPk p L g ∧
      3 * lw_gOff (grpT s) + 3 ≤ lw_G p L false (g / L.block) (nc - 1) ∧
      ((grpT s).val < 4 → nc - 1 = 0) ∧
      ((grpT s).val ≥ 4 → nc - 1 ≠ 0 ∧ ((grpT s).val < 6 ↔
        lw_G p L false (g / L.block) (nc - 1) = 6)) := by
    by_cases h4 : (grpT s).val < 4
    · simp only [h4, ↓reduceIte] at hN
      have hg : lw_gOff (grpT s) = (grpT s).val := by simp [lw_gOff, h4]
      rw [hN, Nat.sub_self, lw_G_zero]
      exact ⟨by omega, by omega, by omega, fun _ => rfl, fun h => absurd h4 (by omega)⟩
    · by_cases h6 : (grpT s).val < 6
      · simp only [h4, h6, ↓reduceIte] at hN
        obtain ⟨r, h2', hlt, hnc⟩ := hN
        have hw := w0_of h2'
        have hp2 : pkts (lw_su p L (g / L.block)).r28 = ldPk p L g := hpk'
        unfold pkts at hp2
        have hg : lw_gOff (grpT s) = (grpT s).val - 4 := by simp [lw_gOff, h4, h6]
        have hlt' : nc - 1 < ldPk p L g := by
          clear * - hnc hlt hp2 hw h2 h2'
          generalize sv (Arith32.addi (lw_su p L (g / L.block)).r28 (-1)) = A at *
          generalize wRn (lw_su p L (g / L.block)).r28 = W at *
          generalize w0 (lw_su p L (g / L.block)).r28 = W0 at *
          omega
        rw [show nc - 1 = 2 + 2 * r by omega, lw_G_warm h2' hlt] at *
        exact ⟨by omega, hlt', by omega, fun h => absurd h h4, fun _ => ⟨by omega, by simp [h6]⟩⟩
      · simp only [h4, h6, ↓reduceIte] at hN
        obtain ⟨h2', hnc⟩ := hN
        have hw := w0_of h2'
        have hc6 : lw_cond p L false (g / L.block) = true :=
          hO.2.2 (by
            rcases hsf with h | ⟨i, h⟩ | h | ⟨c, h⟩ <;> rw [h] <;> simp [lw_g6] <;> omega)
        have hl := lw_G_last (p := p) (L := L) hc6
        rw [hw] at hl
        have hp2 : pkts (lw_su p L (g / L.block)).r28 = ldPk p L g := hpk'
        unfold pkts at hp2
        have hg : lw_gOff (grpT s) = 0 := by simp [lw_gOff, h4, h6]
        have hlt' : nc - 1 < ldPk p L g := by
          clear * - hnc hp2 hw h2 h2'
          generalize sv (Arith32.addi (lw_su p L (g / L.block)).r28 (-1)) = A at *
          generalize wRn (lw_su p L (g / L.block)).r28 = W at *
          generalize w0 (lw_su p L (g / L.block)).r28 = W0 at *
          omega
        rw [show nc - 1 = 1 + 2 * wRn (lw_su p L (g / L.block)).r28 by omega, hl] at *
        exact ⟨by omega, hlt', by omega, fun h => absurd h h4, fun _ => ⟨by omega, by simp [h6]⟩⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  exact ⟨rfl, k1, k2, by omega, k3, k4, k5, hpos, hpk, hx⟩

/-- **After a packet's elections** the schedule is past the last group's sites. -/
theorem wl_after_el (hp : Pre p L m) {b : Bool} {c w q : Nat}
    (hpk : TraceScan.picks p c = true) (hq : q < ldM p L c) (hG : 0 < lw_G p L b c q) :
    ldElT p L b c q (lw_G p L b c q - 1) + 2 ≤ ldS p L b (c, w)
      (3 + TraceScan.passLen p c false + (32 * (q + 1) + lw_Eb p L b c (q + 1))) := by
  have hM := wl_M (p := p) (L := L) c
  have hbL : bandL = 3072 := rfl
  have hsl2 := wl_slot (p := p) (q := q + 1) (by omega)
  have hg := wl_G_cases (p := p) (L := L) b c q
  by_cases hq1 : q + 1 < ldM p L c
  · have hle2 := wl_pos_le (p := p) (L := L) (b := b) (c := c) (q := q + 2) (by omega)
    rw [lw_Eb_succ] at hle2
    rw [wl_SB hpk (by omega) (by rw [lw_Eb_succ] at *; omega), show 3 +
      TraceScan.passLen p c false + (32 * (q + 1) + lw_Eb p L b c (q + 1)) - 3 -
      TraceScan.passLen p c false = 32 * (q + 1) + lw_Eb p L b c (q + 1) + 0 by omega,
      wl_pos_sh hq1 (by omega), wl_pkT_eq]
    unfold ldElT pkB ldXo
    rw [hsl2]
    simp only [clk, span, hbL]
    split_ifs <;> omega
  · have hP2 := NextLag.pl_reached hp (c := c) (late := true) (r := 0)
      (fun _ h => absurd h (Nat.not_lt_zero _))
    have hBq : 32 * (q + 1) + lw_Eb p L b c (q + 1) = ldBl p L b c := by
      unfold ldBl; rw [show ldM p L c = q + 1 by omega]
    rw [hBq, wl_S2 hpk (by omega) (by omega)]
    have h1 := (wl_el_bd (p := p) (L := L) (b := b) (c := c) (q := q) (u := lw_G p L b c q - 1)
      (by omega) (by omega)).2
    have : tailBase p + span = endBase p := rfl
    unfold span at this
    omega

/-- **A group site's time against the schedule.** -/
theorem wl_grp_site (hp : Pre p L m) {g w : Nat} {s : Site} {v : V} {kk : Fin 2}
    {ns nv nc x : Nat} {b : Bool} (hs : lw_grp s = true)
    (hF : LFits p L g ⟨s, v, kk⟩ ns nv nc) (hO : lw_Ok p L b (g / L.block) s x nc)
    (hg : g < L.threads) {gh : Time.Ghost} (hgc : gh isCommitGroup = nc) :
    (wl_cs s = true → Ld.time p ⟨s, v, kk⟩ gh = ldS p L b (g / L.block, w) (ns + nv + x)) ∧
    (wl_cs s = false → Ld.time p ⟨s, v, kk⟩ gh < ldS p L b (g / L.block, w) (ns + nv + x)) := by
  obtain ⟨hb, h1, hlt, hu, hu3, h4, h46, hpos, hpk, hx⟩ := wl_grp_facts hp hs hF hO
  subst hb
  have hM := wl_M_pk hp hg hpk
  have hMb := wl_M (p := p) (L := L) (g / L.block)
  rw [← hM] at hlt
  have hT := wl_grp_time (p := p) (v := v) (kk := kk) hs hgc
  rw [hT]
  have hbL : bandL = 3072 := rfl
  have hsl := wl_slot (p := p) (q := nc) (by omega)
  have hn : ns + nv + x = 3 + TraceScan.passLen p (g / L.block) false +
      (32 * (nc - 1) + lw_Eb p L false (g / L.block) (nc - 1) + 32 + grpU s) := by omega
  rw [hn]
  have ht7 := (grpT s).isLt
  -- an election of the packet's
  have hel : ∀ u, u < lw_G p L false (g / L.block) (nc - 1) →
      ldS p L false (g / L.block, w) (3 + TraceScan.passLen p (g / L.block) false +
        (32 * (nc - 1) + lw_Eb p L false (g / L.block) (nc - 1) + 32 + u)) =
        ldElT p L false (g / L.block) (nc - 1) u := by
    intro u hu'
    have hle2 := wl_pos_le (p := p) (L := L) (b := false) (c := g / L.block) (q := nc) (by omega)
    rw [show nc = nc - 1 + 1 by omega, lw_Eb_succ] at hle2
    rw [wl_SB hpk (by omega) (by omega), show 3 + TraceScan.passLen p (g / L.block) false +
      (32 * (nc - 1) + lw_Eb p L false (g / L.block) (nc - 1) + 32 + u) - 3 -
      TraceScan.passLen p (g / L.block) false =
      32 * (nc - 1) + lw_Eb p L false (g / L.block) (nc - 1) + 32 + u by omega,
      wl_pos_el hlt hu']
  have hgv : ∀ u, 3 * lw_gOff (grpT s) ≤ u → u < lw_G p L false (g / L.block) (nc - 1) →
      ldElT p L false (g / L.block) (nc - 1) u =
        gB p (grpT s) nc + 16 * (u / 3 - lw_gOff (grpT s)) + 2 + 3 * (u % 3) := by
    intro u hl hr
    unfold ldElT gB
    rw [show nc - 1 + 1 = nc by omega]
    by_cases ht4 : (grpT s).val < 4
    · have hq0 := h4 ht4
      have : lw_gOff (grpT s) = (grpT s).val := by simp [lw_gOff, ht4]
      simp only [hq0, ↓reduceIte, ht4]; omega
    · obtain ⟨hq0, hiff⟩ := h46 (by omega)
      by_cases ht6 : (grpT s).val < 6
      · have hG6 := hiff.1 ht6
        have : lw_gOff (grpT s) = (grpT s).val - 4 := by simp [lw_gOff, ht4, ht6]
        simp only [hq0, hG6, ↓reduceIte, ht4, ht6, clk]; omega
      · have hG6 : ¬ lw_G p L false (g / L.block) (nc - 1) = 6 := fun h => ht6 (hiff.2 h)
        have : lw_gOff (grpT s) = 0 := by simp [lw_gOff, ht4, ht6]
        have hG3 : lw_G p L false (g / L.block) (nc - 1) ≤ 3 := by
          have := wl_G_cases (p := p) (L := L) false (g / L.block) (nc - 1)
          omega
        simp only [hq0, hG6, ↓reduceIte, ht4, ht6, clk]; omega
  -- the sites
  rcases Nat.lt_or_ge (grpU s) (lw_G p L false (g / L.block) (nc - 1)) with hlu | hlu
  · rw [hel _ hlu]
    cases s <;> simp only [lw_grp, Bool.false_eq_true] at hs
    case tw t =>
      refine ⟨fun h => by simp [wl_cs] at h, fun _ => ?_⟩
      simp only [grpU, grpT, Ld.gOff] at *
      have h1 := hgv (3 * lw_gOff t) le_rfl hlu
      omega
    case te t i =>
      refine ⟨fun _ => ?_, fun h => by simp [wl_cs] at h⟩
      have := i.isLt
      simp only [grpU, grpT, Ld.gOff] at *
      have h1 := hgv (3 * lw_gOff t + i.val) (by omega) hlu
      omega
    case ta t =>
      refine ⟨fun h => by simp [wl_cs] at h, fun _ => ?_⟩
      simp only [grpU, grpT, Ld.gOff] at *
      have h1 := hgv (3 * lw_gOff t + 1) (by omega) hlu
      omega
    case tc t c =>
      refine ⟨fun h => by simp [wl_cs] at h, fun _ => ?_⟩
      have := c.isLt
      simp only [grpU, grpT, Ld.gOff] at *
      have h1 := hgv (3 * lw_gOff t + 2 + c.val) (by omega) hlu
      omega
  · -- the packet's last group's last arrival
    have hc1 : s = .tc (grpT s) 1 := by
      by_contra h
      split at hu
      · exact h ‹_›
      · omega
    have hG0 : 0 < lw_G p L false (g / L.block) (nc - 1) := by omega
    have hA := wl_after_el (w := w) hp hpk hlt hG0
    have hGu : grpU s = lw_G p L false (g / L.block) (nc - 1) := by
      split at hu
      · omega
      · omega
    rw [show 3 + TraceScan.passLen p (g / L.block) false +
      (32 * (nc - 1) + lw_Eb p L false (g / L.block) (nc - 1) + 32 + grpU s) =
      3 + TraceScan.passLen p (g / L.block) false + (32 * (nc - 1 + 1) +
        lw_Eb p L false (g / L.block) (nc - 1 + 1)) by rw [lw_Eb_succ]; omega]
    have hcs : wl_cs s = false := by rw [hc1]; rfl
    refine ⟨fun h => absurd (hcs.symm.trans h) (by decide), fun _ => ?_⟩
    have hlast := hgv (lw_G p L false (g / L.block) (nc - 1) - 1) (by omega) (by omega)
    have hgo : 3 * lw_gOff (grpT s) + 3 = lw_G p L false (g / L.block) (nc - 1) := by
      rw [hc1] at hGu; simp only [grpU] at hGu; omega
    have hgt : Ld.gOff s = 9 := by rw [hc1]; rfl
    omega

/-- **A packet site's time against the schedule.** -/
theorem wl_pkt_site (hp : Pre p L m) {g w : Nat} {s : Site} {v : V} {kk : Fin 2}
    {ns nv nc x : Nat} {b : Bool} (hs : wl_isPk s)
    (hF : LFits p L g ⟨s, v, kk⟩ ns nv nc) (hO : lw_Ok p L b (g / L.block) s x nc)
    (hg : g < L.threads) {gh : Time.Ghost} (hgc : gh isCommitGroup = nc) :
    (wl_cs s = true → Ld.time p ⟨s, v, kk⟩ gh = ldS p L b (g / L.block, w) (ns + nv + x)) ∧
    (wl_cs s = false → Ld.time p ⟨s, v, kk⟩ gh < ldS p L b (g / L.block, w) (ns + nv + x)) := by
  obtain ⟨hlt, hpos, hpk, hE, hR⟩ := wl_pk_pos (b := b) hp hF hs
  have hfin : lw_fin s = false := by
    obtain ⟨h1, h2⟩ := hs; cases s <;> simp_all [bc, lw_fin]
  have hx := hO.1 hfin
  rw [hE] at hx
  have hM := wl_M_pk hp hg hpk
  rw [← hM] at hlt
  have hT := wl_pk_time (p := p) (kk := kk) hs hgc hR
  rw [hT]
  have hJ : pkJ s ≤ 32 := by
    obtain ⟨h1, h2⟩ := hs
    cases s <;> simp_all [bc, pkJ, pktSh, TraceLoader.isArr] <;> omega
  have hsite := wl_pk_site hs
  have hn : ns + nv + x = 3 + TraceScan.passLen p (g / L.block) false +
      (32 * pkQ s nc + lw_Eb p L b (g / L.block) (pkQ s nc) + pkJ s) := by omega
  rw [hn]
  rcases Nat.lt_or_ge (pkJ s) 32 with hj | hj
  · have hle := wl_pos_le (p := p) (L := L) (b := b) (c := g / L.block) (q := pkQ s nc + 1)
      (by omega)
    rw [lw_Eb_succ] at hle
    rw [wl_SB hpk (by omega) (by omega), show 3 + TraceScan.passLen p (g / L.block) false +
      (32 * pkQ s nc + lw_Eb p L b (g / L.block) (pkQ s nc) + pkJ s) - 3 -
      TraceScan.passLen p (g / L.block) false =
      32 * pkQ s nc + lw_Eb p L b (g / L.block) (pkQ s nc) + pkJ s by omega,
      wl_pos_sh hlt hj, wl_pkT_eq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [(hsite.1 h).2]
    · have := (hsite.2 h).1 hj; omega
  · have hj32 : pkJ s = 32 := by omega
    have hA := wl_after (b := b) (w := w) hp hpk hlt
    rw [hj32]
    have hcs : wl_cs s = false := by
      cases h : wl_cs s
      · rfl
      · have := (hsite.1 h).1; omega
    refine ⟨fun h => absurd (hcs.symm.trans h) (by decide), fun _ => ?_⟩
    have := (hsite.2 hcs).2
    omega

/-! ### The scan's sites -/

/-- The loader's scan sites (their own collectives and words). -/
@[expose] def wl_scanS : Site → Bool
  | .word _ | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _ => true
  | _ => false

/-- **A scan site's position in its pass**, from the output warp's reference values. -/
theorem wl_scanN (hp : Pre p L m) {g : Nat} {d : D} {ns nv : Nat}
    (hF : TraceScan.Fits p L g (toE d) ns nv) (hs : wl_scanS d.site = true) :
    3 + (if Ld.late d.site then TraceScan.passLen p (g / L.block) false else 0) ≤ ns + nv ∧
      ns + nv < 3 + (if Ld.late d.site then TraceScan.passLen p (g / L.block) false else 0) +
        TraceScan.passLen p (g / L.block) (Ld.late d.site) ∧
      nv = (if Ld.late d.site then 1 else 0) + Ld.ballots d.site ∧
      (Ld.late d.site = true → TraceScan.picks p (g / L.block) = true) := by
  have hv0 : ∀ {l : Bool} {n0 v0 : Nat}, TraceScan.PassStart p (g / L.block) l n0 v0 →
      v0 = if l then 1 else 0 := by
    intro l n0 v0 hP
    cases l <;> simp only [TraceScan.PassStart, ↓reduceIte, Bool.false_eq_true] at hP ⊢
    · exact hP.2
    · obtain ⟨R, bal, -, -, h⟩ := hP; exact h
  rcases d with ⟨site, v, kk⟩
  cases site <;> simp only [wl_scanS, Bool.false_eq_true] at hs <;>
    simp only [TraceScan.Fits, toE, siteE] at hF <;> simp only [Ld.late, Ld.ballots]
  case up k j =>
    obtain ⟨r, n0, v0, hP, hR, hns, hnv, -⟩ := hF
    obtain ⟨h0, h1⟩ := TraceScan.passStart_pos hp hP
    have h2 := NextLag.pl_reached hp hR.1
    have h3 := hv0 hP
    have := j.isLt
    refine ⟨?_, ?_, ?_, h1⟩ <;> rcases Bool.eq_false_or_eq_true k.late with hk | hk <;>
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at h0 h2 h3 ⊢ <;> omega
  case word k | down k | total k =>
    obtain ⟨r, n0, v0, hP, hR, hns, hnv, -⟩ := hF
    obtain ⟨h0, h1⟩ := TraceScan.passStart_pos hp hP
    have h2 := NextLag.pl_reached hp hR.1
    have h3 := hv0 hP
    refine ⟨?_, ?_, ?_, h1⟩ <;> rcases Bool.eq_false_or_eq_true k.late with hk | hk <;>
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at h0 h2 h3 ⊢ <;> omega
  case vote l =>
    obtain ⟨R, n0, v0, hP, hE, hns, hnv, -⟩ := hF
    obtain ⟨h0, h1⟩ := TraceScan.passStart_pos hp hP
    have h2 := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have h3 := hv0 hP
    refine ⟨?_, ?_, ?_, h1⟩ <;> rcases Bool.eq_false_or_eq_true l with hk | hk <;>
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at h0 h2 h3 ⊢ <;> omega
  case pre l =>
    obtain ⟨R, n0, v0, hP, hE, hns, hnv, -, -, -⟩ := hF
    obtain ⟨h0, h1⟩ := TraceScan.passStart_pos hp hP
    have h2 := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have h4 := TraceScan.selN_pos (TraceScan.balv p (g / L.block) l R)
    have h3 := hv0 hP
    refine ⟨?_, ?_, ?_, h1⟩ <;> rcases Bool.eq_false_or_eq_true l with hk | hk <;>
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at h0 h2 h3 h4 ⊢ <;> omega
  case tiles l =>
    obtain ⟨R, n0, v0, hP, hE, hns, hnv, -, hB, -⟩ := hF
    obtain ⟨h0, h1⟩ := TraceScan.passStart_pos hp hP
    have h2 := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have hbq := hB.unique (TraceScan.balOf_balv R)
    rw [← hbq] at h2
    have := TraceScan.selN_pos v.sc.bal
    have h3 := hv0 hP
    refine ⟨?_, ?_, ?_, h1⟩ <;> rcases Bool.eq_false_or_eq_true l with hk | hk <;>
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at h0 h2 h3 ⊢ <;> omega

theorem wl_cs_scan {s : Site} (hs : wl_scanS s = true) : wl_cs s = Ld.coll s := by
  cases s <;> simp_all [wl_scanS, wl_cs, Ld.coll]

/-- **A scan site's time against the schedule.** -/
theorem wl_scan_site (hp : Pre p L m) {g w : Nat} {d : D} {ns nv nc x : Nat} {b : Bool}
    (hs : wl_scanS d.site = true) (hF : LFits p L g d ns nv nc)
    (hO : lw_Ok p L b (g / L.block) d.site x nc) (hg : g < L.threads) {gh : Time.Ghost}
    (hgs : gh Execution.isShfl = ns) (hgc : gh isCommitGroup = nc) :
    (wl_cs d.site = true → Ld.time p d gh = ldS p L b (g / L.block, w) (ns + nv + x)) ∧
    (wl_cs d.site = false → Ld.time p d gh < ldS p L b (g / L.block, w) (ns + nv + x)) := by
  have h0 : d.site ≠ .setmax ∧ (bc d.site).isSome = false ∧ lateS d = Ld.late d.site ∧
      lw_pt d.site = true ∧ lw_fin d.site = false := by
    rcases d with ⟨site, v, kk⟩
    cases site <;> simp_all [wl_scanS, bc, lateS, Ld.late, lw_pt, lw_fin]
  obtain ⟨hns, hFit, hnc, -, -⟩ := (lfits_off h0.1 h0.2.1).mp hF
  have hx := hO.1 h0.2.2.2.2
  rw [lw_E_pt h0.2.2.2.1] at hx
  obtain ⟨n1, n2, n3, n4⟩ := wl_scanN hp hFit hs
  rw [wl_cs_scan hs]
  have htime : Ld.time p d gh = passTime (if Ld.late d.site then endBase p else scanBase)
      (ns - 32 * nc + Ld.ballots d.site) (Ld.coll d.site) := by
    rcases d with ⟨site, v, kk⟩
    cases site <;> simp only [wl_scanS, Bool.false_eq_true] at hs <;>
      simp only [Ld.time, hgs, hgc]
  rw [htime, h0.2.2.1] at *
  have hsb : 1 ≤ scanBase := by simp [scanBase]
  have heb := scanBase_le_endBase p
  cases hl : Ld.late d.site <;> simp only [hl, Bool.false_eq_true, ↓reduceIte] at hnc n1 n2 n3
  · subst hnc
    simp only [lw_Eb, Nat.mul_zero, Nat.sub_zero] at hx ⊢
    rw [wl_S1 (by omega) (by omega)]
    have := NextLag.passTime_eq scanBase (ns + Ld.ballots d.site) hsb
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> omega
  · have hpk := n4 hl
    have hM := wl_M_pk hp hg hpk
    have hnc' : nc = ldM p L (g / L.block) := hnc.trans hM.symm
    have hB := wl_pos_eq (p := p) (L := L) (b := b) (c := g / L.block)
    rw [wl_S2 hpk (by rw [hnc'] at hx n1; omega) (by rw [hnc'] at hx n2; omega)]
    have := NextLag.passTime_eq (endBase p) (ns - 32 * nc + Ld.ballots d.site) (by omega)
    rw [hnc'] at hx n1 n2
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [h, ↓reduceIte] <;> omega

/-! ### The other sites -/

/-- The scan's choice's reads. -/
@[expose] def wl_tailS : Site → Bool
  | .q0 | .q1 | .uk => true
  | _ => false

/-- **The choice's reads' times against the schedule** (before the first packet's first
shuffle). -/
theorem wl_tail_site (hp : Pre p L m) {g w : Nat} {d : D} {ns nv nc x : Nat} {b : Bool}
    (hs : wl_tailS d.site = true) (hF : LFits p L g d ns nv nc)
    (hO : lw_Ok p L b (g / L.block) d.site x nc) {gh : Time.Ghost} :
    (wl_cs d.site = true → Ld.time p d gh = ldS p L b (g / L.block, w) (ns + nv + x)) ∧
    (wl_cs d.site = false → Ld.time p d gh < ldS p L b (g / L.block, w) (ns + nv + x)) := by
  have h0 : d.site ≠ .setmax ∧ (bc d.site).isSome = false ∧ lateS d = false ∧
      lw_pt d.site = true ∧ lw_fin d.site = false ∧ wl_cs d.site = false := by
    rcases d with ⟨site, v, kk⟩
    cases site <;> simp_all [wl_tailS, bc, lateS, lw_pt, lw_fin, wl_cs]
  obtain ⟨-, hFit, hnc, -, -⟩ := (lfits_off h0.1 h0.2.1).mp hF
  rw [h0.2.2.1] at hnc
  simp only [Bool.false_eq_true, ↓reduceIte] at hnc
  subst hnc
  have hx := hO.1 h0.2.2.2.2.1
  rw [lw_E_pt h0.2.2.2.1] at hx
  simp only [lw_Eb] at hx
  -- the choice
  have hC : ∃ R bal, TraceScan.ChosenVals p (g / L.block) R bal (toE d) ns nv := by
    rcases d with ⟨site, v, kk⟩
    cases site <;> simp only [wl_tailS, Bool.false_eq_true] at hs <;>
      simp only [TraceScan.Fits, toE, siteE, Nat.mul_zero, Nat.sub_zero] at hFit
    · exact hFit
    · obtain ⟨R, bal, h, -⟩ := hFit; exact ⟨R, bal, h⟩
    · obtain ⟨R, bal, h, -⟩ := hFit; exact ⟨R, bal, h⟩
  obtain ⟨R, bal, hA, hns, hnv⟩ := hC
  obtain ⟨rfl, rfl, hpk⟩ := TraceScan.picked_eq hp hA.1
  have hl := NextLag.pl_vote hp hA.1.1 hA.1.2.2.1
  have hM := wl_M (p := p) (L := L) (g / L.block)
  have hB := wl_Bl (p := p) (L := L) b (g / L.block)
  rw [show ns + nv + x = 3 + TraceScan.passLen p (g / L.block) false + 0 by omega,
    wl_SB hpk (by omega) (by omega), show 3 + TraceScan.passLen p (g / L.block) false + 0 - 3 -
      TraceScan.passLen p (g / L.block) false = 32 * 0 + lw_Eb p L b (g / L.block) 0 + 0 by
      simp [lw_Eb], wl_pos_sh (by omega) (by omega)]
  refine ⟨fun h => absurd (h0.2.2.2.2.2.symm.trans h) (by decide), fun _ => ?_⟩
  have htime : Ld.time p d gh ≤ primeBase p + 2 := by
    rcases d with ⟨site, v, kk⟩
    cases site <;> simp only [wl_tailS, Bool.false_eq_true] at hs <;> simp [Ld.time]
  unfold ldPkT ldXo
  simp
  omega

/-- The drain's sites. -/
@[expose] def wl_drS : Site → Bool
  | .dw _ | .dq | .de | .da | .exit => true
  | _ => false

/-- **The drain's times against the schedule**: its election at the schedule's drain election
(warp 14), its other sites before. -/
theorem wl_drain_site (hp : Pre p L m) {g w : Nat} {d : D} {ns nv nc x : Nat} {b : Bool}
    (hs : wl_drS d.site = true) (hF : LFits p L g d ns nv nc)
    (hO : lw_Ok p L b (g / L.block) d.site x nc) (hJ : wl_Fin p L b (g / L.block) d.site x nc)
    (hg : g < L.threads) {gh : Time.Ghost} :
    (wl_cs d.site = true → Ld.time p d gh = ldS p L b (g / L.block, w) (ns + nv + x)) ∧
    (wl_cs d.site = false → Ld.time p d gh < ldS p L b (g / L.block, w) (ns + nv + x)) := by
  have h0 : d.site ≠ .setmax ∧ (bc d.site).isSome = false ∧
      (toE d).site = .exit (decide (d.v.qp = Arith32.i32 0)) ∧
      lateS d = decide (d.v.qp = Arith32.i32 0) := by
    rcases d with ⟨site, v, kk⟩
    cases site <;> simp_all [wl_drS, bc, toE, siteE, lateS]
  obtain ⟨hns, hFit, hnc, -, -⟩ := (lfits_off h0.1 h0.2.1).mp hF
  have hpos := lw_exit_pos hp hFit h0.2.2.1
  have hpk := exit_picks hp hFit h0.2.2.1
  rw [h0.2.2.2] at hnc
  generalize decide (d.v.qp = Arith32.i32 0) = l at *
  subst hpk
  -- the elections before the state
  have hxE : x = lw_Eb p L b (g / L.block) nc +
      (if d.site = .da then 1 else if d.site = .exit then (if b then 0 else 1) else 0) := by
    rcases d with ⟨site, v, kk⟩
    cases site <;> simp only [wl_drS, Bool.false_eq_true] at hs <;> simp only [reduceCtorEq,
      ↓reduceIte, Nat.add_zero]
    all_goals first
      | exact hJ.2.1 rfl
      | exact hJ.2.2 rfl
      | (have := hO.1 rfl; simpa [lw_E] using this)
  have hM := wl_M (p := p) (L := L) (g / L.block)
  have hEnd : ns + nv + x = ldEnd p L b (g / L.block) +
      (if d.site = .da then 1 else if d.site = .exit then (if b then 0 else 1) else 0) := by
    unfold ldEnd ldBl
    cases hl : TraceScan.picks p (g / L.block)
    · simp only [hl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hnc hpos ⊢
      subst hnc
      simp only [lw_Eb, Nat.zero_add, Nat.mul_zero, Nat.sub_zero] at hxE hpos ⊢
      omega
    · simp only [hl, ↓reduceIte] at hnc hpos ⊢
      rw [← wl_M_pk hp hg hl] at hnc
      rw [hnc] at hxE
      omega
  rw [hEnd, wl_SE (by omega)]
  have hb := hJ.1
  rcases d with ⟨site, v, kk⟩
  cases site <;> simp only [wl_drS, Bool.false_eq_true] at hs
  case dw j =>
    have := j.isLt
    refine ⟨fun h => by simp [wl_cs] at h, fun _ => ?_⟩
    simp only [Ld.time, reduceCtorEq, ↓reduceIte]
    split <;> omega
  case dq =>
    refine ⟨fun h => by simp [wl_cs] at h, fun _ => ?_⟩
    simp only [Ld.time, reduceCtorEq, ↓reduceIte]
    split <;> omega
  case de =>
    have hb0 := hb rfl (by simp)
    subst hb0
    refine ⟨fun _ => ?_, fun h => by simp [wl_cs] at h⟩
    simp [Ld.time]
  case da =>
    have hb0 := hb rfl (by simp)
    subst hb0
    refine ⟨fun h => by simp [wl_cs] at h, fun _ => ?_⟩
    simp only [Ld.time, ↓reduceIte, Bool.false_eq_true]
    omega
  case exit =>
    refine ⟨fun h => by simp [wl_cs] at h, fun _ => ?_⟩
    simp only [Ld.time, reduceCtorEq, ↓reduceIte]
    cases b <;> simp

theorem wl_site_cases (s : Site) :
    s = .setmax ∨ wl_scanS s = true ∨ wl_tailS s = true ∨ wl_drS s = true ∨
      lw_grp s = true ∨ wl_isPk s := by
  cases s <;> simp only [wl_scanS, wl_tailS, wl_drS, lw_grp, wl_isPk, bc, reduceCtorEq,
    Bool.false_eq_true, or_false, false_or, or_true, and_true, true_or]
  case pgLd per _ | pgSt per _ | rwSt per _ | slot per _ | ptP per _ _ | ptR per _ _ |
      ptS per _ _ | lw per _ _ | xl per _ _ | xh per _ _ | cp per _ _ _ | commit per _ |
      arrive per _ => cases per <;> simp

theorem wl_cg : (isCommitGroup : Event → Bool) = TraceLoader.isACom := by
  funext e; rcases e with ⟨pc, kd⟩; cases kd <;> rfl

/-- **A loader role state's time against the schedule.** -/
theorem wl_role_site (hp : Pre p L m) {g w : Nat} {d : D} {ns nv nc x : Nat} {b : Bool}
    (hF : LFits p L g d ns nv nc) (hO : lw_Ok p L b (g / L.block) d.site x nc)
    (hJ : wl_Fin p L b (g / L.block) d.site x nc) (hg : g < L.threads) {gh : Time.Ghost}
    (hgs : gh Execution.isShfl = ns) (hgc : gh isCommitGroup = nc) :
    (wl_cs d.site = true → Ld.time p d gh = ldS p L b (g / L.block, w) (ns + nv + x)) ∧
    (wl_cs d.site = false → Ld.time p d gh < ldS p L b (g / L.block, w) (ns + nv + x)) := by
  rcases wl_site_cases d.site with h | h | h | h | h | h
  · rcases d with ⟨site, v, kk⟩
    simp only at h
    subst h
    simp only [LFits, ↓reduceIte] at hF
    obtain ⟨rfl, rfl, rfl⟩ := hF
    have hx := hO.1 rfl
    simp only [lw_E, lw_Eb] at hx
    subst hx
    have hP := NextLag.pl_reached hp (c := g / L.block) (late := false) (r := 0)
      (fun _ h => absurd h (Nat.not_lt_zero _))
    rw [wl_S1 (by omega) (by omega)]
    refine ⟨fun h => by simp [wl_cs] at h, fun _ => ?_⟩
    simp [Ld.time]
  · exact wl_scan_site hp h hF hO hg hgs hgc
  · exact wl_tail_site hp h hF hO
  · exact wl_drain_site hp h hF hO hJ hg
  · rcases d with ⟨site, v, kk⟩
    exact wl_grp_site hp h hF hO hg hgc
  · rcases d with ⟨site, v, kk⟩
    exact wl_pkt_site hp h hF hO hg hgc

/-- **`WarpSched.time` of a loader warp.** -/
theorem ld_time (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : TraceSched.CollSched L}
    {b : Bool} (hS : TraceScan.Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) {g k : Nat}
    (hg : g < L.threads) (hw : Role.ofWarp (warp L g) = .loader b) {σ : (ctl p L g).D}
    (hk : k ≤ (X.tr g).length) (hσ : Frame.stateAt (ctl p L) X g k = some (some σ)) :
    (ldC p L g σ = true →
      Time.time p L g (σ, cnt X g k) = ldS p L b (NextLag.wkey L g) (NextLag.ncoll X g k)) ∧
    (ldC p L g σ = false →
      Time.time p L g (σ, cnt X g k) < ldS p L b (NextLag.wkey L g) (NextLag.ncoll X g k)) := by
  have hw0 := lw_warp_ne0 hw
  have hnc := lw_ncoll hp hX htr hg hw k
  change NextLag.ncoll X g k = _ at hnc
  rw [hnc]
  have hP := NextLag.pl_reached hp (c := g / L.block) (late := false) (r := 0)
    (fun _ h => absurd h (Nat.not_lt_zero _))
  rcases σ with s | ⟨i, d⟩
  · have hv0 := NextLag.start_vtc hp hX hg hσ
    have he0 : lw_elc X g k = 0 := by
      have h1 := lw_start_elc hp hX hg hw0 hσ
      have h2 := Thread.countP_mono (X := X) (g := g) lw_isEl (show k ≤ k + 1 by omega)
      simp only [lw_elc] at h1 ⊢; omega
    rw [hv0, he0]
    have hx := inl_exit (R := roleCtl p L) hσ
    have hei := NextLag.no_ei hp hX hg hw0 hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      have hs := (words hp hX hg hσ).2.2.2 j rfl
      refine ⟨fun _ => ?_, fun h => by simp [ldC] at h⟩
      simp only [Time.time, startTime]
      rw [show TraceScan.shc X g k = j.val from hs]
      fin_cases j <;> simp [ldS, NextLag.startS, Startup.Site.pc]
    | elect j => cases hei
    | init n => cases hei
    | fence | bar =>
      have hs := TraceScan.start_shc hp hX hg k _ hσ (fun j h => by cases h)
      refine ⟨fun h => by simp [ldC] at h, fun _ => ?_⟩
      rw [hs, show NextLag.wkey L g = (g / L.block, warp L g) from rfl,
        wl_S1 (by omega) (by omega)]
      simp [Time.time, startTime, Startup.Site.pc, scanBase]
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    have hF := ls_linv hp hX hS hg hw k d hk hσ (ls_noUb hub g k) (hrb g hg k)
    obtain ⟨hO, hJ⟩ := wl_inv hp hX hub hS hg hw (hrb g hg) k d hk hσ
    have hgc : cnt X g k isCommitGroup = cmc X g k := by
      simp only [cnt, cmc, wl_cg]
    exact wl_role_site hp hF hO hJ hg rfl hgc

/-- **The loader warp `b`'s warp schedule** (`ldS`, collective sites `ldC`) from its
schedule-free fields, under the scan premises. -/
theorem ldSched (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : TraceSched.CollSched L}
    {b : Bool} (hS : TraceScan.Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hR : NextLag.WarpSchedRest p L X (NextLag.RoleGrp L (.loader b)) (ldC p L)) :
    NextLag.WarpSched p L X (NextLag.RoleGrp L (.loader b)) (ldC p L) (ldS p L b) where
  mono c n := ldS_mono hp b c n
  ev hg hG hσ he := ld_ev hp hX htr hub hg hG hσ he
  time hg hG hk hσ := ld_time hp hX htr hub hS hrb hg hG hk hσ
  stop := hR.stop
  tmpl := hR.tmpl
  same := hR.same
  rel := hR.rel
  exit := hR.exit

/-- **The loader warps' warp schedules** (`ldGroupLag_all`'s `hcoll`), given their
schedule-free fields. -/
theorem ldWarpSched (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : TraceSched.CollSched L}
    (hS : ∀ b, TraceScan.Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hR : ∀ b, NextLag.WarpSchedRest p L X (NextLag.RoleGrp L (.loader b)) (ldC p L)) :
    ∀ b, ∃ (isC : ∀ g, (ctl p L g).D → Bool) (S' : Nat × Nat → Nat → Nat),
      NextLag.WarpSched p L X (NextLag.RoleGrp L (.loader b)) isC S' ∧ ∀ c n, 0 < S' c n :=
  fun b => ⟨_, _, ldSched hp hX htr hub (hS b) hrb (hR b), ldS_pos b⟩

end Pkt

end LdSched

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

-- BEGIN kv5 (area ldmma, sub-agent kv): `LdValues.kv_src` (b): the shared destination

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g w : Nat}
theorem kv_mul_and (k t m : Nat) : (2 ^ k * t) &&& (2 ^ k * m) = 2 ^ k * (t &&& m) := by
  have h1 : 2 ^ k * t = t <<< k := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  have h2 : 2 ^ k * m = m <<< k := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [h1, h2, ← Nat.shiftLeft_and_distrib, Nat.shiftLeft_eq, Nat.mul_comm]

theorem kv_and_low (t m : Nat) (hm : m < 64) : t &&& m = (t % 64) &&& m := by
  have h1 : t &&& m < 64 := lt_of_le_of_lt Nat.and_le_right hm
  have h2 := Nat.and_mod_two_pow (a := t) (b := m) (n := 6)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show m < 2 ^ 6 by omega)] at h2
  exact h2

theorem kv_and1008 (t : Nat) : (16 * t) &&& 1008 = 16 * (t % 64) := by
  have := kv_mul_and 4 t 63
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
  simpa using this

theorem kv_and56 (t : Nat) : (8 * t) &&& 56 = 8 * (t % 8) := by
  have := kv_mul_and 3 t 7
  rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
  simpa using this

theorem kv_and896 (t : Nat) : (16 * t) &&& 896 = 128 * (t / 8 % 8) := by
  have := kv_mul_and 4 t 56
  have h56 : ∀ w < 64, w &&& 56 = 8 * (w / 8) := by decide
  rw [kv_and_low t 56 (by decide), h56 _ (Nat.mod_lt _ (by decide))] at this
  simp only [Nat.reducePow, Nat.reduceMul] at this
  rw [this]
  omega

theorem kv_shr112 : ∀ R < 8, ∀ C < 8, (16 * R + 2 * C) &&& 112 = 16 * R := by decide
theorem kv_xor16 : ∀ R < 8, ∀ C < 8, (16 * C) ^^^ (16 * R) = 16 * (C ^^^ R) := by decide

/-- The 128-byte swizzle of a row base. -/
theorem kv_swz_nat {Q R C : Nat} (hR : R < 8) (hC : C < 8) :
    (1024 * Q + 128 * R + 16 * C) ^^^ (16 * R) = 1024 * Q + 128 * R + 16 * (C ^^^ R) := by
  have hx : C ^^^ R < 8 := Nat.xor_lt_two_pow (n := 3) hC hR
  have h1 := Nat.xor_div_two_pow (a := 1024 * Q + 128 * R + 16 * C) (b := 16 * R) (n := 7)
  have h2 := Nat.xor_mod_two_pow (a := 1024 * Q + 128 * R + 16 * C) (b := 16 * R) (n := 7)
  have e1 : (1024 * Q + 128 * R + 16 * C) / 2 ^ 7 = 8 * Q + R := by omega
  have e2 : 16 * R / 2 ^ 7 = 0 := by omega
  have e3 : (1024 * Q + 128 * R + 16 * C) % 2 ^ 7 = 16 * C := by omega
  have e4 : 16 * R % 2 ^ 7 = 16 * R := by omega
  rw [e1, e2, Nat.xor_zero] at h1
  rw [e3, e4, kv_xor16 R hR C hC] at h2
  have := Nat.div_add_mod ((1024 * Q + 128 * R + 16 * C) ^^^ (16 * R)) (2 ^ 7)
  rw [h1, h2] at this
  omega


theorem kv_tr32 (x : BitVec 64) : (truncBits 32 x).toNat = x.toNat % 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))

theorem kv_i32 {n : Nat} (h : n < 2 ^ 31) : (i32 (n : Int)).toNat = n := by
  simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

theorem kv_shl_val {x : BitVec 64} {n : Nat} (hn : n < 32) (h : x.toNat * 2 ^ n < 2 ^ 32) :
    (shl x (n : Int)).toNat = x.toNat * 2 ^ n := by
  unfold shl
  simp only [kv_i32 (show n < 2 ^ 31 by omega), show ¬ (n ≥ 32) by omega, ↓reduceIte]
  rw [kv_tr32, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, r32, kv_tr32]
  have hx : x.toNat < 2 ^ 32 := by
    have := Nat.one_le_two_pow (n := n); nlinarith
  rw [Nat.mod_eq_of_lt hx]; omega

theorem kv_andi_val (x : BitVec 64) {n : Nat} (hn : n < 2 ^ 31) :
    (andi x (n : Int)).toNat = (x.toNat % 2 ^ 32) &&& n := by
  simp only [andi, BitVec.toNat_and, r32, kv_tr32, kv_i32 hn]

theorem kv_tid (hp : Pre p L m) : (tidW L g).toNat = g % L.block ∧ g % L.block < 512 := by
  have hb := hp.block
  have ht : g % L.block < 512 := by rw [hb]; exact Nat.mod_lt _ (by decide)
  exact ⟨by simp only [tidW, BitVec.toNat_ofNat]; omega, ht⟩

theorem kv_or_disj (A : Nat) {B : Nat} (hB : B < 128) : (128 * A) ||| B = 128 * A + B := by
  have := Nat.two_pow_add_eq_or_of_lt (i := 7) hB A
  simpa using this.symm

/-- The lanes' row base words (`rowBase`). -/
theorem kv_rowBase (hp : Pre p L m) :
    (rowBase L g).toNat = L.sharedBase + 16 * (g % L.block % 64) := by
  obtain ⟨ht, ht5⟩ := kv_tid (L := L) (g := g) hp
  have hsb := hp.shared.2.1
  have h1 : (shl (tidW L g) ((4 : Nat) : Int)).toNat = 16 * (g % L.block) := by
    rw [kv_shl_val (by decide) (by rw [ht]; omega), ht]; omega
  have h2 : (andi (shl (tidW L g) ((4 : Nat) : Int)) ((1008 : Nat) : Int)).toNat =
      16 * (g % L.block % 64) := by
    rw [kv_andi_val _ (by decide), h1, Nat.mod_eq_of_lt (by omega), kv_and1008]
  show (add32 (sbW L) (andi (shl (tidW L g) ((4 : Nat) : Int)) ((1008 : Nat) : Int))).toNat = _
  rw [TraceSoft.t_add32, h2]
  simp only [sbW, BitVec.toNat_ofNat]
  omega

/-- The lanes' row base words at their columns (`rowsAt`). -/
theorem kv_rowsAt (hp : Pre p L m) :
    (rowsAt L g (andi (shl (tidW L g) 3) 56)).toNat = L.sharedBase + 16 * (g % L.block % 64) := by
  obtain ⟨ht, ht5⟩ := kv_tid (L := L) (g := g) hp
  have hsb := hp.shared.2.1
  have h4 : (shl (tidW L g) ((4 : Nat) : Int)).toNat = 16 * (g % L.block) := by
    rw [kv_shl_val (by decide) (by rw [ht]; omega), ht]; omega
  have h3 : (shl (tidW L g) ((3 : Nat) : Int)).toNat = 8 * (g % L.block) := by
    rw [kv_shl_val (by decide) (by rw [ht]; omega), ht]; omega
  have ha : (andi (shl (tidW L g) ((4 : Nat) : Int)) ((896 : Nat) : Int)).toNat =
      128 * (g % L.block / 8 % 8) := by
    rw [kv_andi_val _ (by decide), h4, Nat.mod_eq_of_lt (by omega), kv_and896]
  have hc : (andi (shl (tidW L g) ((3 : Nat) : Int)) ((56 : Nat) : Int)).toNat =
      8 * (g % L.block % 8) := by
    rw [kv_andi_val _ (by decide), h3, Nat.mod_eq_of_lt (by omega), kv_and56]
  have hc1 : (shl (andi (shl (tidW L g) ((3 : Nat) : Int)) ((56 : Nat) : Int))
      ((1 : Nat) : Int)).toNat = 16 * (g % L.block % 8) := by
    rw [kv_shl_val (by decide) (by rw [hc]; omega), hc]; omega
  have hor : (or32 (andi (shl (tidW L g) ((4 : Nat) : Int)) ((896 : Nat) : Int))
      (shl (andi (shl (tidW L g) ((3 : Nat) : Int)) ((56 : Nat) : Int)) ((1 : Nat) : Int))).toNat
      = 128 * (g % L.block / 8 % 8) + 16 * (g % L.block % 8) := by
    simp only [or32, BitVec.toNat_or, r32, kv_tr32]
    rw [ha, hc1, Nat.mod_eq_of_lt (show 128 * (g % L.block / 8 % 8) < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show 16 * (g % L.block % 8) < 2 ^ 32 by omega)]
    exact kv_or_disj _ (by omega)
  show (add32 (sbW L) (or32 (andi (shl (tidW L g) ((4 : Nat) : Int)) ((896 : Nat) : Int))
      (shl (andi (shl (tidW L g) ((3 : Nat) : Int)) ((56 : Nat) : Int))
        ((1 : Nat) : Int)))).toNat = _
  rw [TraceSoft.t_add32, hor]
  simp only [sbW, BitVec.toNat_ofNat]
  omega

/-- **The 128-byte swizzle** (`swz`) of a 16-byte chunk `C` of row `R` of a 1024-byte group. -/
theorem kv_swz_val {x : BitVec 64} {Q R C : Nat} (hR : R < 8) (hC : C < 8)
    (hx : x.toNat = 1024 * Q + 128 * R + 16 * C) (hlt : 1024 * Q + 128 * R + 16 * C < 2 ^ 32) :
    (swz x).toNat = 1024 * Q + 128 * R + 16 * (C ^^^ R) := by
  have h3 : (shru x ((3 : Nat) : Int)).toNat = 128 * Q + 16 * R + 2 * C := by
    unfold shru
    simp only [kv_i32 (show 3 < 2 ^ 31 by omega), show ¬ (3 ≥ 32) by omega, ↓reduceIte]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, r32, kv_tr32, hx,
      Nat.mod_eq_of_lt hlt]
    omega
  have ha : (andi (shru x ((3 : Nat) : Int)) ((112 : Nat) : Int)).toNat = 16 * R := by
    rw [kv_andi_val _ (by decide), h3, Nat.mod_eq_of_lt (by omega)]
    have h1 : (128 * Q + 16 * R + 2 * C) &&& 112 < 2 ^ 7 :=
      lt_of_le_of_lt Nat.and_le_right (by decide)
    have h2 := Nat.and_mod_two_pow (a := 128 * Q + 16 * R + 2 * C) (b := 112) (n := 7)
    rw [Nat.mod_eq_of_lt h1, show 112 % 2 ^ 7 = 112 by decide,
      show (128 * Q + 16 * R + 2 * C) % 2 ^ 7 = 16 * R + 2 * C by omega] at h2
    rw [h2, kv_shr112 R hR C hC]
  show (xor32 (andi (shru x ((3 : Nat) : Int)) ((112 : Nat) : Int)) x).toNat = _
  simp only [xor32, BitVec.toNat_xor, r32, kv_tr32]
  rw [ha, hx, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt, Nat.xor_comm,
    kv_swz_nat hR hC]

theorem kv_addi_val (x : BitVec 64) {n : Nat} (hn : n < 2 ^ 31) :
    (addi x (n : Int)).toNat = (x.toNat + n) % 2 ^ 32 := by
  rw [TraceSoft.t_addi, kv_i32 hn]

/-- The swizzled row base of a packet's row copy: `sb + 68608 + 1024 (i % 2)` plus the lane's
row `R` and chunk `C`. -/
theorem kv_swz_base (hp : Pre p L m) {B : BitVec 64} (hB : B.toNat =
    L.sharedBase + 16 * (g % L.block % 64)) (odd : Nat) (ho : odd < 2) :
    (swz (addi B ((68608 + 1024 * odd : Nat) : Int))).toNat = L.sharedBase + 68608 +
      1024 * odd + 128 * (g % L.block % 64 / 8) + 16 * (g % L.block % 8 ^^^ g % L.block % 64 / 8)
      := by
  obtain ⟨hsb0, hsb, -⟩ := hp.shared
  have hR : g % L.block % 64 / 8 < 8 := by omega
  have hC : g % L.block % 8 < 8 := Nat.mod_lt _ (by decide)
  have hv := kv_addi_val B (n := 68608 + 1024 * odd) (by omega)
  rw [hB, Nat.mod_eq_of_lt (by omega)] at hv
  rw [kv_swz_val (Q := L.sharedBase / 1024 + 67 + odd) hR hC (by rw [hv]; omega) (by omega)]
  omega

/-- The slot word of a packet half's copies. -/
theorem kv_slot_word {v : V} {j : Nat} (hS : TraceLoader.SlotIs v j) (half : Bool) :
    (shl (if half then nslot v.slot else v.slot) 15).toNat =
      32768 * ((j + if half then 1 else 0) % 3) := by
  have hw : (if half then nslot v.slot else v.slot) =
      BitVec.ofNat 64 ((j + if half then 1 else 0) % 3) := by
    cases half
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hS.1
    · simp only [↓reduceIte]; exact hS.next.1
  rw [hw, show (15 : Int) = ((15 : Nat) : Int) from rfl, kv_shl_val (by decide)]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem kv_wrap32 {dw : BitVec 64} {A : Nat} (hdw : dw.toNat = A) (off : Nat) :
    wrapAddr 32 dw (off : Int) = (A + off) % 2 ^ 32 := by
  simp only [wrapAddr, kv_tr32, BitVec.toNat_add, BitVec.toNat_ofInt, hdw]
  have : ((off : Int) % ((2 ^ 64 : Nat) : Int)).toNat = off % 2 ^ 64 := by omega
  rw [this]
  omega

/-- **A row copy's shared destination is its K/V ring slot's row and column** (`kvSlotLoc` of
the packet's slot). -/
theorem kv_dst_loc (hp : Pre p L m) {v : V} {per : Per} {half : Bool} {i : Fin 16}
    {c : Fin 2} {j : Nat} (hS : per ≠ .prime → TraceLoader.SlotIs v j)
    (hj : per = .prime → j = 0) :
    smLoc L g (if i.val % 2 = 0 then cpDstWord L g v per half else cpDstWordOdd L g v per half)
      (cpDstOff per half i c) =
    Iface.kvSlotLoc L (g / L.block) (TraceLoader.pkt per half j)
      (16 * (i.val / 2) + 8 * (i.val % 2) + g % L.block % 64 / 8)
      (64 * c.val + 8 * (g % L.block % 8)) := by
  obtain ⟨hsb0, hsb, -⟩ := hp.shared
  have hR : g % L.block % 64 / 8 < 8 := by omega
  have hC : g % L.block % 8 < 8 := Nat.mod_lt _ (by decide)
  have hi := i.isLt
  have hc := c.isLt
  have hx : g % L.block % 8 ^^^ g % L.block % 64 / 8 < 8 := Nat.xor_lt_two_pow (n := 3) hC hR
  have hodd : i.val % 2 < 2 := Nat.mod_lt _ (by decide)
  -- the swizzled row base, with the slot word added (warm and steady)
  have hbase : ∀ B : BitVec 64, B.toNat = L.sharedBase + 16 * (g % L.block % 64) →
      (if i.val % 2 = 0 then swz (addi B 68608) else swz (addi B 69632)).toNat =
        L.sharedBase + 68608 + 1024 * (i.val % 2) + 128 * (g % L.block % 64 / 8) +
          16 * (g % L.block % 8 ^^^ g % L.block % 64 / 8) := by
    intro B hB
    have := kv_swz_base (g := g) hp hB (i.val % 2) hodd
    split_ifs with h0
    · rw [h0] at this ⊢; simpa using this
    · rw [show i.val % 2 = 1 by omega] at this ⊢; simpa using this
  have hrb := kv_rowBase (g := g) hp
  have hra := kv_rowsAt (g := g) hp
  -- the destination word
  have hdw : (if i.val % 2 = 0 then cpDstWord L g v per half
      else cpDstWordOdd L g v per half).toNat =
      L.sharedBase + 68608 + 1024 * (i.val % 2) + 128 * (g % L.block % 64 / 8) +
        16 * (g % L.block % 8 ^^^ g % L.block % 64 / 8) +
        (if per = .prime then 0 else 32768 * ((j + if half then 1 else 0) % 3)) := by
    cases per
    · have h := hbase _ hrb
      simp only [↓reduceIte, Nat.add_zero]
      split_ifs at h ⊢ <;> simpa [cpDstWord, cpDstWordOdd] using h
    all_goals cases half
    · have hsl := kv_slot_word (hS (by simp)) false
      have h := hbase _ hra
      simp only [↓reduceIte, reduceCtorEq] at hsl ⊢
      split_ifs at h ⊢ with h0
      all_goals
        simp only [cpDstWord, cpDstWordOdd, ↓reduceIte, TraceSoft.t_add32,
          Bool.false_eq_true] at h ⊢
        rw [h, hsl]
        generalize (g % L.block % 8 ^^^ g % L.block % 64 / 8) = x at *
        omega
    · have hsl := kv_slot_word (hS (by simp)) true
      have h := hbase (add32 (sbW L) (andi (shl (tidW L g) 4) 1008)) hrb
      simp only [↓reduceIte, reduceCtorEq] at hsl ⊢
      split_ifs at h ⊢ with h0
      all_goals
        simp only [cpDstWord, cpDstWordOdd, ↓reduceIte, TraceSoft.t_add32] at h ⊢
        rw [h, hsl]
        generalize (g % L.block % 8 ^^^ g % L.block % 64 / 8) = x at *
        omega
    · have hsl := kv_slot_word (hS (by simp)) false
      have h := hbase _ hra
      simp only [↓reduceIte, reduceCtorEq] at hsl ⊢
      split_ifs at h ⊢ with h0
      all_goals
        simp only [cpDstWord, cpDstWordOdd, ↓reduceIte, TraceSoft.t_add32,
          Bool.false_eq_true] at h ⊢
        rw [h, hsl]
        generalize (g % L.block % 8 ^^^ g % L.block % 64 / 8) = x at *
        omega
    · have hsl := kv_slot_word (hS (by simp)) true
      have h := hbase _ hra
      simp only [↓reduceIte, reduceCtorEq] at hsl ⊢
      split_ifs at h ⊢ with h0
      all_goals
        simp only [cpDstWord, cpDstWordOdd, ↓reduceIte, TraceSoft.t_add32] at h ⊢
        rw [h, hsl]
        generalize (g % L.block % 8 ^^^ g % L.block % 64 / 8) = x at *
        omega
  have hd1 : (64 * c.val + 8 * (g % L.block % 8)) / 64 = c.val := by omega
  have hd2 : (64 * c.val + 8 * (g % L.block % 8)) % 64 / 8 = g % L.block % 8 := by omega
  have hd3 : (64 * c.val + 8 * (g % L.block % 8)) % 8 = 0 := by omega
  have hr1 : (16 * (i.val / 2) + 8 * (i.val % 2) + g % L.block % 64 / 8) / 8 =
      2 * (i.val / 2) + i.val % 2 := by omega
  have hr2 : (16 * (i.val / 2) + 8 * (i.val % 2) + g % L.block % 64 / 8) % 8 =
      g % L.block % 64 / 8 := by omega
  unfold smLoc Iface.kvSlotLoc
  rw [show cpDstOff per half i c = ((2048 * (i.val / 2) + 16384 * c.val +
    (if per = .prime ∧ half then 32768 else 0) : Nat) : Int) by unfold cpDstOff; rfl,
    kv_wrap32 hdw, hd1, hd2, hd3, hr1, hr2]
  simp only [Loc.mk.injEq, true_and, Iface.Sh.base]
  generalize (g % L.block % 8 ^^^ g % L.block % 64 / 8) = x at *
  cases per <;> cases half <;>
    simp only [TraceLoader.pkt, TraceLoader.pbase, reduceCtorEq, ↓reduceIte, and_true,
      and_false, Bool.false_eq_true, forall_const] at hj ⊢
  all_goals omega

open TraceScan TraceSched in
/-- **A row copy's shared destination** (`LdValues.kv_src`'s second conjunct): row `r` and
column `d` of the K/V ring slot of the lane's packet. -/
theorem kv_dst_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {k : Nat} {e : Event} {s : AsyncCopy.Spec}
    (hg : g < L.threads) (hw : Iface.IsLd L g) (he : Iface.At X g k e)
    (hk : e.kind = .copy s) :
    ∃ r d, r < 128 ∧ d < 128 ∧ d % 8 = 0 ∧ s.dst.size = 16 ∧
      s.dst.loc = Iface.kvSlotLoc L (Iface.cta L g) (Iface.kvPackets L X g k % 3) r d := by
  obtain ⟨b, hr⟩ := kv_role_ld hw
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intro f h; cases h
  have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases Thread.role_at hp hX htr he hub hr with ⟨s0, hs0⟩ | ⟨d, hσ⟩
  · rcases TraceStart.start_kind hp hX hg he hub ⟨s0, hs0⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> rw [hk] at h <;> cases h
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hev := Loader.shape hp hi hat hc hf
  have hnub : ls_NoUb X g k := fun j hj e' he' => Thread.not_last hX he' (by omega)
  obtain ⟨j, A, R, t6, hWd, hC, -, -⟩ := TraceLoader.led_le hp hX hg hσ hlen.le hnub
  have hpk : Iface.kvPackets L X g k =
      (TraceLoader.snap b (TraceLoader.Won L X g) d.site j A R t6).np := by
    unfold Iface.kvPackets
    rw [(hC.1 (.kvFull 0)).2.2.2, (hC.1 (.kvFull 1)).2.2.2, (hC.1 (.kvFull 2)).2.2.2]
    simp only [TraceLoader.FO, TraceLoader.cnt, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  rcases d with ⟨site, v, kk⟩
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  cases site
  case cp per half i c =>
    simp only [Ev] at hev
    rcases hev with ⟨n, hk⟩ | ⟨f, hk⟩
    swap; · cases hk
    simp only [Kind.copy.injEq] at hk
    subst hk
    have hpk' : Iface.kvPackets L X g k = TraceLoader.pkt per half j := by
      rw [hpk]; simp [TraceLoader.snap, TraceLoader.kvPos, TraceLoader.isArr]
    have hW := hWd.2.2.1
    have hi := i.isLt
    have hc := c.isLt
    have ht : g % L.block % 64 / 8 < 8 := by omega
    refine ⟨16 * (i.val / 2) + 8 * (i.val % 2) + g % L.block % 64 / 8,
      64 * c.val + 8 * (g % L.block % 8), by omega, by omega, by omega, rfl, ?_⟩
    have hmod : ∀ n r d, Iface.kvSlotLoc L (g / L.block) (n % 3) r d =
        Iface.kvSlotLoc L (g / L.block) n r d := by
      intro n r d; simp only [Iface.kvSlotLoc, Nat.mod_mod]
    show smLoc L g _ (cpDstOff per half i c) = _
    rw [show Iface.cta L g = g / L.block from rfl, hmod, hpk']
    cases per
    · have := kv_dst_loc (g := g) (v := v) (half := half) (i := i) (c := c) (j := 0) hp
        (fun h => absurd rfl h) (fun _ => rfl)
      simpa [TraceLoader.pkt, TraceLoader.pbase] using this
    · simp only [TraceLoader.ph, TraceLoader.blkPh] at hW
      cases half
      · exact kv_dst_loc hp (fun _ => hW.1) (fun h => by cases h)
      · exact kv_dst_loc hp (fun _ => hW.1) (fun h => by cases h)
    · simp only [TraceLoader.ph, TraceLoader.blkPh] at hW
      exact kv_dst_loc hp (fun _ => hW.1) (fun h => by cases h)
  case word sk => cases sk <;> simp [Ev] at hev
  all_goals simp [Ev] at hev

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

-- END kv5

-- BEGIN kv6 (area ldmma, sub-agent kv): `LdValues.kv_src` (c): row words, site order

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g w : Nat}

/-! ### The exact page, row and address words -/

/-- The page word of row `row` of tile `t` (`0` past the used length). -/
abbrev kvPage (p : Params) (t : Iface.Tile) (row : Nat) : Nat :=
  if row < p.kLength t.batch then p.page t.batch (row / 16) else 0

/-- A page-table load step into a page store: the loaded page word, or `0` when the row is past
the used length (`rowCond`). -/
theorem kv_step_pgSt {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    {per : Per} {it : Fin 2} (hs : d'.site = .pgSt per it) :
    (d.site = .pgLd per it ∧ d'.v = { d.v with pw := d'.v.pw } ∧
      ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (.bits 32 d'.v.pw)) ∨
    (d'.v.pw = i32 0 ∧ rowCond p L g d'.v per it = true) := by
  kv_unfold
  all_goals simp only [reduceCtorEq, Site.pgSt.injEq] at hs
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := hs; exact .inl ⟨rfl, rfl, _, _, rfl, ‹_›⟩)
    | (obtain ⟨rfl, rfl⟩ := hs; exact .inr ⟨rfl, ‹_›⟩)

/-- The sites of a period after its page store `it` (until the period's last arrive-on). -/
@[expose] def pgDone (s : Site) (it : Fin 2) : Bool :=
  match s with
  | .pgLd _ it' | .pgSt _ it' => decide (it.val < it'.val)
  | .rwSt _ it' => decide (it.val ≤ it'.val)
  | .slot .. | .ptP .. | .ptR .. | .ptS .. | .lw .. | .xl .. | .xh .. | .cp .. | .commit .. => true
  | .arrive _ v => !v
  | .tw t | .te t _ | .ta t | .tc t _ => decide (t.val < 6)
  | _ => false

/-- The sites of a period after its row store `it`. -/
@[expose] def rwDone (s : Site) (it : Fin 2) : Bool :=
  match s with
  | .pgLd _ it' | .pgSt _ it' | .rwSt _ it' => decide (it.val < it'.val)
  | .slot .. | .ptP .. | .ptR .. | .ptS .. | .lw .. | .xl .. | .xh .. | .cp .. | .commit .. => true
  | .arrive _ v => !v
  | .tw t | .te t _ | .ta t | .tc t _ => decide (t.val < 6)
  | _ => false

/-- The sites of a packet half after its row-address store `it`. -/
@[expose] def ptDone (s : Site) (half : Bool) (it : Fin 2) : Bool :=
  match s with
  | .ptP _ v it' | .ptR _ v it' | .ptS _ v it' => (v == half) && decide (it.val < it'.val)
  | .lw _ v _ | .xl _ v _ | .xh _ v _ | .cp _ v _ _ => v == half
  | _ => false

theorem kv_step_pgDone {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    {it : Fin 2} (h' : pgDone d'.site it = true) :
    pgDone d.site it = true ∨ ∃ per, d.site = .pgSt per it := by
  kv_unfold
  all_goals simp only [pgDone, decide_eq_true_eq, Bool.not_eq_true'] at h' ⊢
  all_goals first
    | (left; omega)
    | (left; trivial)
    | (simp only [Site.pgSt.injEq, Fin.ext_iff, exists_eq_left'] at h' ⊢
       omega)

theorem kv_step_rwDone {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    {it : Fin 2} (h' : rwDone d'.site it = true) :
    rwDone d.site it = true ∨ ∃ per, d.site = .rwSt per it := by
  kv_unfold
  all_goals simp only [rwDone, decide_eq_true_eq, Bool.not_eq_true'] at h' ⊢
  all_goals first
    | (left; omega)
    | (left; trivial)
    | (simp only [Site.rwSt.injEq, Fin.ext_iff, exists_eq_left'] at h' ⊢
       omega)

theorem kv_step_ptDone {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    {half : Bool} {it : Fin 2} (h' : ptDone d'.site half it = true) :
    ptDone d.site half it = true ∨ ∃ per, d.site = .ptS per half it := by
  kv_unfold
  all_goals simp only [ptDone, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h' ⊢
  all_goals first
    | (left; exact h')
    | (simp at h'; done)
    | (right; obtain ⟨rfl, h2⟩ := h'; revert h2
       simp only [Site.ptS.injEq, exists_eq_left', true_and, Fin.ext_iff, Fin.val_one]
       omega)
    | (simp only [Site.ptS.injEq, Fin.ext_iff, exists_eq_left'] at h' ⊢
       exact (Nat.lt_or_ge _ _).imp (⟨h', ·⟩) (fun _ => ⟨h', by omega⟩))

/-- The lane part of a row word: `(tid / 8) % 8 + 8 (tid % 8)`. -/
abbrev kvLane (L : Launch) (g : Nat) : Nat := g % L.block / 8 % 8 + 8 * (g % L.block % 8)

/-- The lane part of the row words. -/
theorem kv_lane (hp : Pre p L m) (g : Nat) :
    add32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56) = W (kvLane L g) ∧
      or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56) = W (kvLane L g) := by
  have ht := TraceLoader.tid_lt hp g
  unfold kvLane
  have h1 : andi (shru (tidW L g) 3) 7 = W (g % L.block / 8 % 8) := by
    show andi (shru (W (g % L.block)) 3) 7 = _
    rw [shru_int (by omega) (by decide) (by decide),
      show (7 : Int) = ((7 : Nat) : Int) from rfl,
      TraceLoader.andi_Wn (by norm_num; omega) (by norm_num)]
    congr 1
    have := Nat.and_two_pow_sub_one_eq_mod (g % L.block / 2 ^ (3 : Int).toNat) 3
    norm_num at this ⊢
    exact this
  have h2 : andi (shl (tidW L g) 3) 56 = W (8 * (g % L.block % 8)) := by
    show andi (shl (W (g % L.block)) ((3 : Nat) : Int)) ((56 : Nat) : Int) = _
    rw [shl_W (k := 3) (by norm_num) (by norm_num; omega), TraceLoader.andi_Wn (by norm_num; omega)
      (by norm_num), show g % L.block * 2 ^ 3 = g % L.block * 8 by norm_num,
      TraceLoader.tab56 _ ht]
  refine ⟨?_, ?_⟩
  · rw [h1, h2, add32_W (by omega)]
  · rw [h1, h2, TraceLoader.or32_Wn (by omega) (by omega)]
    congr 1
    have := Nat.two_pow_add_eq_or_of_lt (i := 3) (b := g % L.block / 8 % 8) (by omega)
      (g % L.block % 8)
    rw [Nat.or_comm]
    norm_num at this ⊢
    omega

theorem kv_two_le {r n : Nat} (h : (r : Int) < n - 1) : 2 ≤ (n : Int) := by omega

theorem kv_steady_aux {r ib nc w n : Nat} (h2 : w ≤ r) (h3 : (r : Int) < n - 1)
    (h4 : nc = 2 + 2 * w + 2 * (r - w) + ib) (hib : ib ≤ 1) : nc / 2 = 1 + r ∧ r + 2 ≤ n := by
  omega

/-- **A packet's row word** at a tile load: the block of the packet (`n - 1 - nc / 2`), the half
`it` and the lane part. -/
theorem kv_row0 (hp : Pre p L m) (hg : g < L.threads) {t : Iface.Tile}
    (hT : Thread.tileMap p L (g / L.block) = some t) {d : D} {ns nv nc : Nat}
    (hF : LFits p L g d ns nv nc) (hb : (bc d.site).isSome = true) {per : Per}
    (hper : perOf d.site = some per) (hib : inBlk d.site ≤ 1) (it : Fin 2) :
    nc / 2 < t.n ∧ (row0 p L g d.v per it).toNat =
      128 * (t.n - 1 - nc / 2) + 64 * it.val + kvLane L g := by
  obtain ⟨-, -, hsu, ⟨h31, hR⟩, h56, -⟩ := (lfits_blk hb).mp hF
  have hB := kv_ldB hp hg hT
  have hn0 := (Thread.tileOk hp hT).2.blocks
  have hn24 : t.n ≤ 16777216 := by
    obtain ⟨-, b', hW', rfl⟩ := Thread.tileMap_some hT
    have := (hp.lengths b' hW'.1).2.2
    simp only [Thread.workTile, Thread.tileBlocks]
    have := Nat.min_le_left ((p.kLength b' + 127) / 128)
      ((256 * (Epilogue.assignedCoordinates p b' (g / L.block)).1 + p.kLength b' - p.qLength b'
        + 256 + 127) / 128)
    omega
  have hn31 : t.n < 2 ^ 31 := by omega
  have h28 : d.v.su.r28 = W t.n := by rw [hsu]; exact hB
  have hs28 : sv d.v.su.r28 = t.n := by rw [h28]; exact sv_W hn31
  obtain ⟨hadd, hor⟩ := kv_lane hp g
  have hl : kvLane L g < 64 := by have := TraceLoader.tid_lt hp g; unfold kvLane; omega
  have hit := it.isLt
  have hbc := (perOf_bc hper).1
  rw [hbc] at hR
  cases per
  · -- the prime block
    simp only [blkOf, RoundsB] at hR
    have hnc : nc / 2 = 0 := by omega
    refine ⟨by omega, ?_⟩
    show (add32 d.v.su.r35 (shl (i32 ((it.val : Nat) : Int)) 6)).toNat = _
    rw [hsu, setup_r35, hadd, it_W, ← hsu, h28, scmpi_gt_s _ (by decide) (by decide),
      sv_W hn31]
    simp only [show (0 : Int) < t.n by omega, decide_true, sel, ↓reduceIte]
    have h1 := sv_addi_neg1 (W t.n) (by rw [sv_W hn31]; omega)
    rw [sv_W hn31] at h1
    rw [word_of_sv (x := addi (W t.n) (-1)) (trunc32_lt (r32 (W t.n) + i32 (-1))) (by omega),
      h1, show (7 : Int) = ((7 : Nat) : Int) from rfl,
      shl_W (by norm_num) (by norm_num; omega), show (2 : Nat) ^ 7 = 128 by norm_num,
      or_lane hl (by omega), add32_W (by omega), toNat_W (by omega), hnc]
    omega
  all_goals
    obtain ⟨r, hr, hnc, hrlt⟩ : ∃ r, d.v.rnd = W r ∧ nc / 2 = 1 + r ∧ r + 2 ≤ t.n := by
      simp only [blkOf, RoundsB] at hR
      first
        | (obtain ⟨r, hr, h2, h3, h4⟩ := hR
           have h1 := sv_addi_neg1 d.v.su.r28 (by omega)
           rw [hs28] at h1
           simp only [wRn, h1] at h3
           exact ⟨r, hr, by omega, by omega⟩)
        | (obtain ⟨r, hr, h2, h3, h4⟩ := hR
           have h1 := sv_addi_neg1 d.v.su.r28 (by omega)
           rw [hs28] at h1
           rw [h1] at h3
           have hw := w0_of (b := d.v.su.r28) (by rw [hs28]; exact kv_two_le h3)
           rw [hw] at h4
           exact ⟨r, hr, kv_steady_aux h2 h3 h4 hib⟩)
    have h56' : d.v.r56 = addi d.v.su.r28 (-2) := h56 (by rw [hbc]; simp [blkOf])
    have hs56 : sv d.v.r56 = t.n - 2 := by
      have h := sv_spec d.v.su.r28
      simp only [sv] at h hs28 ⊢
      rw [h56']; rw [Math.toSigned_addi _ _ (by omega) (by omega)]; omega
    have hsr : sv d.v.rnd = r := by rw [hr]; exact sv_W (by omega)
    have hsub : sv (sub32 d.v.r56 d.v.rnd) = t.n - 2 - r := by
      have h := sv_spec d.v.su.r28
      simp only [sv] at hs56 hsr h ⊢
      rw [Math.toSigned_sub32 _ _ (by omega) (by omega)]
      omega
    have hw : sub32 d.v.r56 d.v.rnd = W (t.n - 2 - r) := by
      rw [word_of_sv (x := sub32 d.v.r56 d.v.rnd) (trunc32_lt (r32 d.v.r56 - r32 d.v.rnd))
        (by omega), hsub]
      exact congrArg W (by omega)
    have hsh : shl (sub32 d.v.r56 d.v.rnd) 7 = W ((t.n - 2 - r) * 128) := by
      rw [hw, show (7 : Int) = ((7 : Nat) : Int) from rfl,
        shl_W (by norm_num) (by norm_num; omega)]
      norm_num
    refine ⟨by omega, ?_⟩
  · show (add32 (add32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
      (shl (sub32 d.v.r56 d.v.rnd) 7)) (shl (i32 ((it.val : Nat) : Int)) 6)).toNat = _
    rw [hor, hsh, it_W, add32_W (by omega), add32_W (by omega), toNat_W (by omega), hnc]
    omega
  · show (add32 (or32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
      (shl (sub32 d.v.r56 d.v.rnd) 7)) (shl (i32 ((it.val : Nat) : Int)) 6)).toNat = _
    rw [hor, hsh, it_W, or_lane hl (by omega), add32_W (by omega), toNat_W (by omega), hnc]
    omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

-- END kv6

-- BEGIN kv7 (area ldmma, sub-agent kv): `LdValues.kv_src` assembly over the row-source premise

/-! # The loaders' row copies: the assembled `kv_src` (area `ldmma`)

`kv_cp_at` locates a loader row copy at its machine state (`cp per half i c`) with its shared
destination (row `kvRow`, column `kvCol`); `KvSrcAt` is the row-source fact at such a state (the
copy reads 16 bytes of K/V row `t.key (np / 2) r` when that row is below the request's length);
`kv_src` assembles `Iface.LdValues.kv_src` from the packet bound (`kv_pkt_lt`), the destination
and `KvSrcAt`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g w : Nat}

/-- The tile row of a loader lane's row copy `i`. -/
abbrev kvRow (L : Launch) (g : Nat) (i : Fin 16) : Nat :=
  16 * (i.val / 2) + 8 * (i.val % 2) + g % L.block % 64 / 8

/-- The head-dimension column of a loader lane's row copy chunk `c`. -/
abbrev kvCol (L : Launch) (g : Nat) (c : Fin 2) : Nat := 64 * c.val + 8 * (g % L.block % 8)

/-- **The row source of a loader row copy** (the open part of `LdValues.kv_src`): at a state
`cp per half i c` of a loader lane whose CTA has tile `t`, a copy whose key row `t.key (np / 2)
(kvRow i)` is below the request's length reads 16 bytes of that K (even `np`) or V row, at the
CTA's KV head and column `kvCol c`. -/
@[expose] def KvSrcAt (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k b} {d : D} {per : Per} {half : Bool} {i : Fin 16} {c : Fin 2} {pc : Nat}
    {s : AsyncCopy.Spec} {t : Iface.Tile}, g < L.threads →
    Role.ofWarp (Thread.warp L g) = .loader b →
    Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
    d.site = .cp per half i c → X.get (g, k) = some ⟨pc, .copy s⟩ →
    Thread.tileMap p L (g / L.block) = some t →
    t.key (Iface.kvPackets L X g k / 2) (kvRow L g i) < p.kLength t.batch →
    s.src.size = 16 ∧
      s.src.loc = (if Iface.kvPackets L X g k % 2 = 0 then p.kLayout else p.vLayout).loc
        (p.page t.batch (t.key (Iface.kvPackets L X g k / 2) (kvRow L g i) / 16)) (t.head / 6)
        (t.key (Iface.kvPackets L X g k / 2) (kvRow L g i) % 16) (kvCol L g c)

/-- **A loader row copy at its machine state**, with its shared destination. -/
theorem kv_cp_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {k : Nat} {e : Event} {s : AsyncCopy.Spec}
    (hg : g < L.threads) (hw : Iface.IsLd L g) (he : Iface.At X g k e)
    (hk : e.kind = .copy s) :
    ∃ b d per half i c, Role.ofWarp (Thread.warp L g) = .loader b ∧
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) ∧
      d.site = .cp per half i c ∧ X.get (g, k) = some ⟨e.pc, .copy s⟩ ∧ s.dst.size = 16 ∧
      s.dst.loc = Iface.kvSlotLoc L (Iface.cta L g) (Iface.kvPackets L X g k % 3)
        (kvRow L g i) (kvCol L g c) := by
  obtain ⟨b, hr⟩ := kv_role_ld hw
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intro f h; cases h
  have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases Thread.role_at hp hX htr he hub hr with ⟨s0, hs0⟩ | ⟨d, hσ⟩
  · rcases TraceStart.start_kind hp hX hg he hub ⟨s0, hs0⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> rw [hk] at h <;> cases h
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hev := Loader.shape hp hi hat hc hf
  have hnub : ls_NoUb X g k := fun j hj e' he' => Thread.not_last hX he' (by omega)
  obtain ⟨j, A, R, t6, hWd, hC, -, -⟩ := TraceLoader.led_le hp hX hg hσ hlen.le hnub
  have hpk : Iface.kvPackets L X g k =
      (TraceLoader.snap b (TraceLoader.Won L X g) d.site j A R t6).np := by
    unfold Iface.kvPackets
    rw [(hC.1 (.kvFull 0)).2.2.2, (hC.1 (.kvFull 1)).2.2.2, (hC.1 (.kvFull 2)).2.2.2]
    simp only [TraceLoader.FO, TraceLoader.cnt, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  rcases d with ⟨site, v, kk⟩
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  cases site
  case cp per half i c =>
    simp only [Ev] at hev
    rcases hev with ⟨n, hk⟩ | ⟨f, hk⟩
    swap; · cases hk
    simp only [Kind.copy.injEq] at hk
    subst hk
    have hpk' : Iface.kvPackets L X g k = TraceLoader.pkt per half j := by
      rw [hpk]; simp [TraceLoader.snap, TraceLoader.kvPos, TraceLoader.isArr]
    have hW := hWd.2.2.1
    refine ⟨b, _, per, half, i, c, hr, hσ, rfl, he, rfl, ?_⟩
    have hmod : ∀ n r d, Iface.kvSlotLoc L (g / L.block) (n % 3) r d =
        Iface.kvSlotLoc L (g / L.block) n r d := by
      intro n r d; simp only [Iface.kvSlotLoc, Nat.mod_mod]
    show smLoc L g _ (cpDstOff per half i c) = _
    rw [show Iface.cta L g = g / L.block from rfl, hmod, hpk']
    cases per
    · have := kv_dst_loc (g := g) (v := v) (half := half) (i := i) (c := c) (j := 0) hp
        (fun h => absurd rfl h) (fun _ => rfl)
      simpa [TraceLoader.pkt, TraceLoader.pbase] using this
    · simp only [TraceLoader.ph, TraceLoader.blkPh] at hW
      cases half
      · exact kv_dst_loc hp (fun _ => hW.1) (fun h => by cases h)
      · exact kv_dst_loc hp (fun _ => hW.1) (fun h => by cases h)
    · simp only [TraceLoader.ph, TraceLoader.blkPh] at hW
      exact kv_dst_loc hp (fun _ => hW.1) (fun h => by cases h)
  case word sk => cases sk <;> simp [Ev] at hev
  all_goals simp [Ev] at hev

open TraceScan TraceSched in
/-- **`Iface.LdValues.kv_src`** for `Thread.tileMap`, over the row-source premise `KvSrcAt`. -/
theorem kv_src (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (hsrc : KvSrcAt p L X)
    {k : Nat} {e : Event} {s : AsyncCopy.Spec} (hg : g < L.threads) (hw : Iface.IsLd L g)
    (he : Iface.At X g k e) (hk : e.kind = .copy s) (t : Iface.Tile)
    (hT : Thread.tileMap p L (Iface.cta L g) = some t) :
    Iface.kvPackets L X g k / 2 < t.n ∧ ∃ r d, r < 128 ∧ d < 128 ∧ d % 8 = 0 ∧
      s.dst.size = 16 ∧
      s.dst.loc = Iface.kvSlotLoc L (Iface.cta L g) (Iface.kvPackets L X g k % 3) r d ∧
      (t.key (Iface.kvPackets L X g k / 2) r < p.kLength t.batch → s.src.size = 16 ∧
        s.src.loc = (if Iface.kvPackets L X g k % 2 = 0 then p.kLayout else p.vLayout).loc
          (p.page t.batch (t.key (Iface.kvPackets L X g k / 2) r / 16)) (t.head / 6)
          (t.key (Iface.kvPackets L X g k / 2) r % 16) d) := by
  refine ⟨kv_pkt_lt hp hX htr hS hrb hg hw he hk hT, ?_⟩
  obtain ⟨b, d, per, half, i, c, hr, hσ, hs, he', hsz, hloc⟩ := kv_cp_at hp hX htr hg hw he hk
  have hi := i.isLt
  have hc := c.isLt
  have ht : g % L.block % 64 / 8 < 8 := by omega
  exact ⟨kvRow L g i, kvCol L g c, by unfold kvRow; omega, by unfold kvCol; omega,
    by unfold kvCol; omega, hsz, hloc,
    fun hkey => hsrc hg hr hσ hs he' hT hkey⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

-- END kv7

-- BEGIN kv8 (area ldmma, sub-agent kv): exact store values, head and address words

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g w : Nat}

/-- The row word a page round stores. -/
abbrev rwV (r : BitVec 64) : BitVec 64 := sub32 r (mul32 (pgIdx r) (i32 16))

/-- The layout of a packet half. -/
abbrev layOf (p : Params) (per : Per) (half : Bool) : CacheLayout :=
  if pk per half % 2 = 0 then p.kLayout else p.vLayout

/-- The row address a packet half's pointer round stores. -/
abbrev adV (p : Params) (v : V) (per : Per) (half : Bool) (lp lr : BitVec 64) : BitVec 64 :=
  add64 (if pk per half % 2 = 0 then v.su.rd12 else v.su.rd13)
    (shl64 (mad64 (BitVec.ofNat 64 (layOf p per half).rowStride) (sx32 lr)
      (mul64 (BitVec.ofNat 64 (layOf p per half).pageStride) (sx32 lp))) 1)

/-- The period a loader site belongs to (the steady rounds past the tile's loads). -/
@[expose] def curPer (s : Site) : Per :=
  match bc s with
  | some .prime => .prime
  | some .warm => .warm
  | _ => .steady

/-- **The exact store of a loader step**: the page word (`pgSt`), the row word (`rwSt`) or the
row address (`ptS`), at its stack offset. -/
theorem kv_store_ex (hp : Pre p L m) {d : D} {e : Event} (hev : Ev p L g w d e) {a : Acc}
    {bs : List Byte} (hk : e.kind = .wr a bs) :
    (∃ per it, d.site = .pgSt per it ∧ a.loc = ⟨.local, g, L.localBase + (96 + 4 * it.val)⟩ ∧
      bs = (Value.bits 32 d.v.pw).toBytes) ∨
    (∃ per it, d.site = .rwSt per it ∧ a.loc = ⟨.local, g, L.localBase + (64 + 4 * it.val)⟩ ∧
      bs = (Value.bits 32 (rwV (row0 p L g d.v per it))).toBytes) ∨
    (∃ per half it, d.site = .ptS per half it ∧
      a.loc = ⟨.local, g, L.localBase + (Rd.pkB per half + 8 * it.val)⟩ ∧
      bs = (Value.bits 64 (adV p d.v per half d.v.lp d.v.lr)).toBytes) := by
  have hlb := hp.localMemory.2.1
  rcases d with ⟨s, v, kk⟩
  cases s
  case pgSt per it =>
    simp only [Ev] at hev
    rcases hev with ⟨v', hv, he⟩ | ⟨f, he⟩ <;> rw [hk] at he <;> cases he
    rw [storeValue_of_bytes (by simp [Value.bytes])] at hv
    cases hv
    have h4 := Rd.wu4 it
    have hit := it.isLt
    refine .inl ⟨per, it, rfl, ?_, rfl⟩
    simp only [lacc, Loc.at, Nat.mul_zero, Nat.add_zero,
      Rd.addr_lb (c := 96) (S := wideU4 (i32 ((it.val : Nat) : Int))) hlb (by rw [h4]; omega),
      h4, Loc.mk.injEq, true_and]
    omega
  case rwSt per it =>
    simp only [Ev] at hev
    rcases hev with ⟨v', hv, he⟩ | ⟨f, he⟩ <;> rw [hk] at he <;> cases he
    rw [storeValue_of_bytes (by simp [Value.bytes])] at hv
    cases hv
    have h4 := Rd.wu4 it
    have hit := it.isLt
    refine .inr (.inl ⟨per, it, rfl, ?_, rfl⟩)
    simp only [lacc, Loc.at, Nat.mul_zero, Nat.add_zero,
      Rd.addr_lb (c := 64) (S := wideU4 (i32 ((it.val : Nat) : Int))) hlb (by rw [h4]; omega),
      h4, Loc.mk.injEq, true_and]
    omega
  case ptS per half it =>
    simp only [Ev] at hev
    rcases hev with ⟨v', hv, he⟩ | ⟨f, he⟩ <;> rw [hk] at he <;> cases he
    rw [storeValue_of_bytes (by simp [Value.bytes])] at hv
    cases hv
    have hdst : (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0) =
        lb L (Rd.pkB per half) := by unfold Rd.pkB; split_ifs <;> rfl
    have h8 := Rd.shl3 it
    have hit := it.isLt
    have hB : Rd.pkB per half = 0 ∨ Rd.pkB per half = 32 := by
      unfold Rd.pkB; split_ifs <;> simp
    refine .inr (.inr ⟨per, half, it, rfl, ?_, rfl⟩)
    simp only [hdst, lacc, Loc.at, Nat.mul_zero, Nat.add_zero,
      Rd.addr_lb (c := Rd.pkB per half) (S := shl64 (m64 ((it.val : Nat) : Int)) 3) hlb
        (by rw [h8]; omega), h8, Loc.mk.injEq, true_and]
    omega
  case word sk => cases sk <;> simp [Ev, hk] at hev
  all_goals simp [Ev, hk] at hev

/-- A last store survives a step that does not store at its offset. -/
theorem LastAt.step {k o j : Nat} {a : Acc} {bs : List Byte} (h : LastAt L X g k o j a bs)
    (hk : ∀ a' bs', X.Writes (g, k) a' bs' → a'.loc ≠ ⟨.local, g, L.localBase + o⟩) :
    LastAt L X g (k + 1) o j a bs := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by omega, h2, h3, fun j' hj hk' a' bs' hw => ?_⟩
  rcases Nat.lt_or_ge j' k with h | h
  · exact h4 j' hj h a' bs' hw
  · obtain rfl : j' = k := by omega
    exact hk _ _ hw

/-- A store is the last one at its offset right after it. -/
theorem LastAt.here {k o : Nat} {a : Acc} {bs : List Byte} (hw : X.Writes (g, k) a bs)
    (hl : a.loc = ⟨.local, g, L.localBase + o⟩) : LastAt L X g (k + 1) o k a bs :=
  ⟨by omega, hw, hl, fun _ h1 h2 => absurd h2 (by omega)⟩

/-- **A loader step into a site past a period's first page store** keeps the setup, round and
block words and the period. -/
theorem kv_step_same {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    (h' : pgDone d'.site 0 = true) :
    d'.v.su = d.v.su ∧ d'.v.r56 = d.v.r56 ∧ d'.v.rnd = d.v.rnd ∧
      curPer d'.site = curPer d.site := by
  kv_unfold
  all_goals first
    | (simp [pgDone] at h'; done)
    | exact ⟨rfl, rfl, rfl, rfl⟩

/-- The head bases of the setup words are head `h`'s. -/
@[expose] def HeadEx (p : Params) (v : V) (h : Nat) : Prop :=
  h < p.kvHeads ∧
    v.su.rd12.toNat = p.kLayout.base + 2 * (h * p.kLayout.headStride) ∧
    v.su.rd13.toNat = p.vLayout.base + 2 * (h * p.vLayout.headStride)

/-- **The setup's head bases are head `h / 6`'s.** -/
theorem kv_head_ex (hp : Pre p L m) {v : V} {h : Nat} (hh : h < p.heads)
    (hv : v.co.head = W h) {v' : V} (hs : v'.su = setup p L g v) : HeadEx p v' (h / 6) := by
  have hh25 := kv_heads_small hp
  have hk : h / 6 < p.kvHeads := by unfold Params.heads at hh; omega
  have hb := kv_r751_W (p := p) (L := L) (g := g) (show h < 2 ^ 26 by omega) hv
  have h0 : 0 < p.pages := by have := hp.shape; omega
  have key : ∀ lay, lay = p.kLayout ∨ lay = p.vLayout → ∀ b : BitVec 64,
      b.toNat = lay.base → (add64 b (shl64 (mul64 (BitVec.ofNat 64 lay.headStride)
        (sext (W (h / 6)))) 1)).toNat = lay.base + 2 * (h / 6 * lay.headStride) := by
    intro lay hl b hbn
    have hroom := kv_row_room hp hl h0 hk (show 0 < 16 by decide)
    have := kv_add_shl1 (x := mul64 (BitVec.ofNat 64 lay.headStride) (sext (W (h / 6))))
      (o := h / 6 * lay.headStride) hbn (by
        rw [kv_toNat_mul64, sext_W (by omega), toNat_W (by omega), Nat.mul_comm]) (by omega)
    exact this
  have hbase : ∀ lay, lay = p.kLayout ∨ lay = p.vLayout →
      (BitVec.ofNat 64 lay.base).toNat = lay.base := by
    intro lay hl
    have hroom := kv_row_room hp hl h0 hk (show 0 < 16 by decide)
    rw [BitVec.toNat_ofNat]; omega
  refine ⟨hk, ?_, ?_⟩
  · rw [hs, show (setup p L g v).rd12 = add64 (BitVec.ofNat 64 p.kLayout.base)
      (shl64 (mul64 (BitVec.ofNat 64 p.kLayout.headStride) (sext (setup p L g v).r751)) 1) by
        simp only [setup], hb]
    exact key _ (.inl rfl) _ (hbase _ (.inl rfl))
  · rw [hs, show (setup p L g v).rd13 = add64 (BitVec.ofNat 64 p.vLayout.base)
      (shl64 (mul64 (BitVec.ofNat 64 p.vLayout.headStride) (sext (setup p L g v).r751)) 1) by
        simp only [setup], hb]
    exact key _ (.inr rfl) _ (hbase _ (.inr rfl))

open TraceScan TraceSched in
/-- **The reference setup's head bases are the CTA's tile's KV head's.** -/
theorem kv_head_tile (hp : Pre p L m) (hg : g < L.threads) {t : Iface.Tile}
    (hT : Thread.tileMap p L (g / L.block) = some t) {v : V}
    (hsu : v.su = setup p L g (vRef p L g)) : HeadEx p v (t.head / 6) := by
  have hc : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  obtain ⟨-, -, -, -, -, -, hcoF⟩ := (scan_tile hp hc).1 _ hT
  obtain ⟨-, hhead, -, -⟩ := hcoF g rfl
  have hcta : Loader.ctaW L g = Epilogue.ctaW L g := TraceSoft.cta_eq hp hg false
  have hEh : (Loader.coords p L g (schedRef p (g / L.block))).head =
      (Epilogue.coords p L g (chosenD p (g / L.block) (endR p (g / L.block) false)
        (balv p (g / L.block) false (endR p (g / L.block) false)))).head := by
    simp only [Loader.coords, Epilogue.coords, schedRef, chosenD, hcta]
  have hok := (Thread.tileOk hp hT).2.head
  exact kv_head_ex hp hok (hEh.trans hhead) hsu

/-- **The value of a stored row address**: the layout's base, page, head and row offsets. -/
theorem kv_ad_val (hp : Pre p L m) {v : V} {h : Nat} (hH : HeadEx p v h) (per : Per)
    (half : Bool) {lp lr : BitVec 64} (hpg : PageW p lp) (hr : RowV lr) :
    (adV p v per half lp lr).toNat = (layOf p per half).base + 2 * (lp.toNat *
      (layOf p per half).pageStride + h * (layOf p per half).headStride +
        lr.toNat * (layOf p per half).rowStride) := by
  obtain ⟨hh, h12, h13⟩ := hH
  have key : ∀ lay base, (lay = p.kLayout ∨ lay = p.vLayout) →
      base.toNat = lay.base + 2 * (h * lay.headStride) →
      (add64 base (shl64 (mad64 (BitVec.ofNat 64 lay.rowStride) (sx32 lr)
        (mul64 (BitVec.ofNat 64 lay.pageStride) (sx32 lp))) 1)).toNat =
        lay.base + 2 * (lp.toNat * lay.pageStride + h * lay.headStride +
          lr.toNat * lay.rowStride) := by
    intro lay base hl hbase
    have hroom := kv_row_room hp hl hpg.1 hh hr
    unfold RowV at hr
    rw [kv_add_shl1 hbase (o := lay.rowStride * lr.toNat + lay.pageStride * lp.toNat) ?_ ?_]
    · rw [Nat.mul_comm lay.rowStride, Nat.mul_comm lay.pageStride]; omega
    · rw [kv_toNat_mad64, kv_toNat_mul64, kv_toNat_sx32 hpg.2, kv_toNat_sx32 (by omega)]
      omega
    · rw [Nat.mul_comm lay.rowStride, Nat.mul_comm lay.pageStride]; omega
  unfold adV layOf
  by_cases hc : pk per half % 2 = 0
  · simp only [hc, ↓reduceIte]; exact key _ _ (.inl rfl) h12
  · simp only [hc, ↓reduceIte]; exact key _ _ (.inr rfl) h13

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

-- END kv8

-- BEGIN kv9 (area ldmma, sub-agent kv): the exact words along a loader lane: step facts

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g w : Nat}

/-- The page word of round `it` of the period at `v` (for a row of the tile's request). -/
abbrev pgW (p : Params) (L : Launch) (g : Nat) (t : Iface.Tile) (v : V) (per : Per)
    (it : Fin 2) : BitVec 64 :=
  BitVec.ofNat 64 (p.page t.batch ((row0 p L g v per it).toNat / 16))

/-- Round `it`'s row is one of the request's. -/
abbrev RIn (p : Params) (L : Launch) (g : Nat) (t : Iface.Tile) (v : V) (per : Per)
    (it : Fin 2) : Prop :=
  (row0 p L g v per it).toNat < p.kLength t.batch

/-- The row address of round `it` of a packet half of the period at `v`. -/
abbrev adW (p : Params) (L : Launch) (g : Nat) (t : Iface.Tile) (v : V) (per : Per)
    (half : Bool) (it : Fin 2) : BitVec 64 :=
  adV p v per half (pgW p L g t v per it) (rwV (row0 p L g v per it))

/-- The period, half and address load of a row shuffle or copy. -/
@[expose] def rowIx : Site → Option (Per × Bool × Nat)
  | .xl per v i | .xh per v i | .cp per v i _ => some (per, v, i.val / 8)
  | _ => none

theorem kv_step_ptR {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    {per : Per} {half : Bool} {it : Fin 2} (hs : d'.site = .ptR per half it) :
    d.site = .ptP per half it ∧
      ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (.bits 32 d'.v.lp) := by
  kv_unfold
  all_goals simp only [reduceCtorEq, Site.ptR.injEq] at hs
  all_goals first
    | (obtain ⟨rfl, rfl, rfl⟩ := hs; exact ⟨rfl, _, _, rfl, ‹_›⟩)

theorem kv_step_ptS {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    {per : Per} {half : Bool} {it : Fin 2} (hs : d'.site = .ptS per half it) :
    d.site = .ptR per half it ∧ d'.v.lp = d.v.lp ∧
      ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (.bits 32 d'.v.lr) := by
  kv_unfold
  all_goals simp only [reduceCtorEq, Site.ptS.injEq] at hs
  all_goals first
    | (obtain ⟨rfl, rfl, rfl⟩ := hs; exact ⟨rfl, rfl, _, _, rfl, ‹_›⟩)

theorem kv_step_rowIx {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    {x : Per × Bool × Nat} (h' : rowIx d'.site = some x) :
    (rowIx d.site = some x ∧ d'.v.l0 = d.v.l0 ∧ d'.v.l1 = d.v.l1) ∨
      (∃ per half h, d.site = .lw per half h ∧ x = (per, half, h.val) ∧ d.k.val = 1 ∧
        d'.v.l0 = d.v.l0 ∧ ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (.bits 32 d'.v.l1)) := by
  kv_unfold
  all_goals simp only [rowIx, reduceCtorEq, Option.some.injEq] at h'
  all_goals subst h'
  all_goals first
    | exact .inl ⟨rfl, rfl, rfl⟩
    | (refine .inl ⟨?_, rfl, rfl⟩
       simp only [rowIx, Option.some.injEq, Prod.mk.injEq, true_and, Fin.val_add]
       omega)
    | (refine .inr ⟨_, _, _, rfl, by simp, by show kk.val = 1; have := kk.isLt; omega, rfl, _, _,
         rfl, ‹_›⟩)

theorem kv_done0 (s : Site) (it : Fin 2) :
    (pgDone s it = true → pgDone s 0 = true) ∧ (rwDone s it = true → pgDone s 0 = true) ∧
      (∀ half, ptDone s half it = true → pgDone s 0 = true) := by
  cases s <;> simp [pgDone, rwDone, ptDone] <;> omega

/-! ### Facts at a tile load -/

theorem kv_tn (hp : Pre p L m) {c : Nat} {t : Iface.Tile} (hT : Thread.tileMap p L c = some t) :
    t.n ≤ 16777216 ∧ t.batch < p.batch := by
  obtain ⟨-, b', hW', rfl⟩ := Thread.tileMap_some hT
  have := (hp.lengths b' hW'.1).2.2
  refine ⟨?_, hW'.1⟩
  simp only [Thread.workTile, Thread.tileBlocks]
  have := Nat.min_le_left ((p.kLength b' + 127) / 128)
    ((256 * (Epilogue.assignedCoordinates p b' c).1 + p.kLength b' - p.qLength b' + 256 + 127) /
      128)
  omega

open TraceScan TraceSched in
/-- **The words of a tile-load state**: the reference setup, the request's used length and the
chosen request. -/
theorem kv_blkF (hp : Pre p L m) (hg : g < L.threads) {t : Iface.Tile}
    (hT : Thread.tileMap p L (g / L.block) = some t) {d : D} {ns nv nc : Nat}
    (hF : LFits p L g d ns nv nc) (hb : (bc d.site).isSome = true) :
    d.v.su = setup p L g (vRef p L g) ∧ d.v.ukw = W (p.kLength t.batch) ∧
      chosen d.v.sc = W t.batch := by
  obtain ⟨-, f2, f3, -, -, f6⟩ := (lfits_blk hb).mp hF
  obtain ⟨hch1, -⟩ := chosen_ref hp f2 (siteE_blk _ hb)
  have hc : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  obtain ⟨-, hch, -⟩ := (scan_tile hp hc).1 t hT
  have hc1 : chosen1 p (g / L.block) = W t.batch := hch
  exact ⟨f3, by rw [f6, hc1, ukv_W hp (kv_tn hp hT).2], hch1.trans hc1⟩

/-- A round's row at a tile-load state is below `2 ^ 31`. -/
theorem kv_row_lt (hp : Pre p L m) (hg : g < L.threads) {t : Iface.Tile}
    (hT : Thread.tileMap p L (g / L.block) = some t) {d : D} {ns nv nc : Nat}
    (hF : LFits p L g d ns nv nc) (hb : (bc d.site).isSome = true) {per : Per}
    (hper : perOf d.site = some per) (hib : inBlk d.site ≤ 1) (it : Fin 2) :
    (row0 p L g d.v per it).toNat < 2 ^ 31 := by
  obtain ⟨h1, h2⟩ := kv_row0 hp hg hT hF hb hper hib it
  have := (kv_tn hp hT).1
  have hl : kvLane L g < 64 := by have := TraceLoader.tid_lt hp g; unfold kvLane; omega
  have := it.isLt
  omega

/-- `rowCond` compares the row with the used length. -/
theorem kv_rowCond {v : V} {K : Nat} (hu : v.ukw = W K) (hK : K < 2 ^ 31) {per : Per}
    {it : Fin 2} (hr : (row0 p L g v per it).toNat < 2 ^ 31) :
    rowCond p L g v per it = decide (K ≤ (row0 p L g v per it).toNat) := by
  generalize hR : (row0 p L g v per it).toNat = r at hr
  have hrW : row0 p L g v per it = W r := by rw [← hR]; exact eq_W _
  unfold rowCond
  split_ifs
  · rw [hrW, hu, scmp_ge_W hr hK]
  · rw [geW_eq, hrW, hu, scmp_ge_W hr hK]

/-- The page word of a row of the request is a page. -/
theorem kv_pgW_ok (hp : Pre p L m) {c : Nat} {t : Iface.Tile}
    (hT : Thread.tileMap p L c = some t) {v : V} {per : Per} {it : Fin 2}
    (hr : RIn p L g t v per it) : PageW p (pgW p L g t v per it) := by
  have hb := (kv_tn hp hT).2
  have hq : (row0 p L g v per it).toNat / 16 < (p.kLength t.batch + 15) / 16 := by
    unfold RIn at hr; omega
  obtain ⟨h1, h2⟩ := (hp.pageTable t.batch hb).2 _ hq
  have : (BitVec.ofNat 64 (p.page t.batch ((row0 p L g v per it).toNat / 16))).toNat =
      p.page t.batch ((row0 p L g v per it).toNat / 16) := by
    rw [BitVec.toNat_ofNat]; omega
  exact ⟨by rw [this]; exact h1, by rw [this]; exact h2⟩

/-- The row word a page round stores is the row modulo 16. -/
theorem kv_rwV_val {r : BitVec 64} (h : r.toNat < 2 ^ 32) : (rwV r).toNat = r.toNat % 16 := by
  unfold rwV
  rw [eq_W r, kv_pgIdx_W h]
  have h16 : i32 16 = W 16 := rfl
  rw [h16, mul32_W (by omega) (by omega) (by omega), sub32_W (by omega) h, toNat_W (by omega),
    toNat_W (by omega)]
  omega

theorem kv_curPer {s : Site} {per : Per} (h : perOf s = some per) : curPer s = per := by
  unfold curPer
  rw [(perOf_bc h).1]
  cases per <;> rfl

theorem kv_same_row {v v' : V} (hsu : v'.su = v.su) (h56 : v'.r56 = v.r56)
    (hrn : v'.rnd = v.rnd) (per : Per) (it : Fin 2) :
    row0 p L g v' per it = row0 p L g v per it := by
  cases per <;> simp only [row0, hsu, h56, hrn]

theorem kv_store_site {d : D} {e : Event} (hev : Ev p L g w d e) (hub : ∀ f, e.kind ≠ .ub f)
    (hs : (∃ per it, d.site = .pgSt per it) ∨ (∃ per it, d.site = .rwSt per it) ∨
      ∃ per half it, d.site = .ptS per half it) : ∃ a bs, e.kind = .wr a bs := by
  rcases d with ⟨s, v, kk⟩
  rcases hs with ⟨per, it, hs⟩ | ⟨per, it, hs⟩ | ⟨per, half, it, hs⟩ <;> simp only at hs <;>
    subst hs <;> simp only [Ev] at hev <;> rcases hev with ⟨v', -, hk⟩ | ⟨f, hk⟩
  all_goals first | exact ⟨_, _, hk⟩ | exact absurd hk (hub f)

theorem kv_writes {k : Nat} {e : Event} (he : X.get (g, k) = some e) {a : Acc} {bs : List Byte}
    (hk : e.kind = .wr a bs) : X.Writes (g, k) a bs := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  exact ⟨pc, he⟩

theorem kv_pkB_le (per : Per) (half : Bool) : Rd.pkB per half = 0 ∨ Rd.pkB per half = 32 := by
  unfold Rd.pkB; split_ifs <;> simp

theorem kv_row32 (v : V) (per : Per) (it : Fin 2) : (row0 p L g v per it).toNat < 2 ^ 32 := by
  cases per <;> simp only [row0, add32, truncBits, BitVec.toNat_ofNat] <;> omega

theorem kv_rowIx_pg {s : Site} {x : Per × Bool × Nat} (h : rowIx s = some x) :
    pgDone s 0 = true := by
  cases s <;> simp [rowIx, pgDone] at h ⊢

/-- **The exact words of a loader lane before position `k`** (the CTA's tile `t`): the last
stores at the page, row and address slots of the current period hold its page word, row word
and row addresses (`pg`, `rw`, `pt`); the loaded page, row and address words are those
(`pw`, `lp`, `lr`, `mid`, `row`). -/
structure KvEx (p : Params) (L : Launch) (X : Execution) (t : Iface.Tile) (g k : Nat) (d : D) :
    Prop where
  pg : ∀ it : Fin 2, pgDone d.site it = true → RIn p L g t d.v (curPer d.site) it →
    ∃ j a, LastAt L X g k (96 + 4 * it.val) j a
      (Value.bits 32 (pgW p L g t d.v (curPer d.site) it)).toBytes
  rw : ∀ it : Fin 2, rwDone d.site it = true → ∃ j a, LastAt L X g k (64 + 4 * it.val) j a
    (Value.bits 32 (rwV (row0 p L g d.v (curPer d.site) it))).toBytes
  pt : ∀ (half : Bool) (it : Fin 2), ptDone d.site half it = true →
    RIn p L g t d.v (curPer d.site) it →
    ∃ j a, LastAt L X g k (Rd.pkB (curPer d.site) half + 8 * it.val) j a
      (Value.bits 64 (adW p L g t d.v (curPer d.site) half it)).toBytes
  pw : ∀ per it, d.site = .pgSt per it → RIn p L g t d.v per it →
    d.v.pw = pgW p L g t d.v per it
  lp : ∀ per half it, (d.site = .ptR per half it ∨ d.site = .ptS per half it) →
    RIn p L g t d.v per it → d.v.lp = pgW p L g t d.v per it
  lr : ∀ per half it, d.site = .ptS per half it → d.v.lr = rwV (row0 p L g d.v per it)
  mid : ∀ per half h, d.site = .lw per half h → d.k.val = 1 → RIn p L g t d.v per h →
    d.v.l0.toNat = (adW p L g t d.v per half h).toNat % 2 ^ 32
  row : ∀ per half (h : Fin 2), rowIx d.site = some (per, half, h.val) →
    RIn p L g t d.v per h →
    d.v.l0.toNat = (adW p L g t d.v per half h).toNat % 2 ^ 32 ∧
      d.v.l1.toNat = (adW p L g t d.v per half h).toNat / 2 ^ 32

open TraceScan TraceSched in
/-- **The exact words of a loader lane** at every followed state with an event. -/
theorem kv_ex (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} {b : Bool} (hS : Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .loader b)
    (hrb : ∀ k, RecvBefore L X S g k) {t : Iface.Tile}
    (hT : Thread.tileMap p L (g / L.block) = some t) :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
      k < (X.tr g).length → KvEx p L X t g k d := by
  have hlb := hp.localMemory.2.1
  have hI := Local.inputWords hp hX
  have hU : UsedK p X := fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b)
    (fun d k => k < (X.tr g).length → KvEx p L X t g k d) ?_ ?_
  · intro k s e _ _ _ _
    show KvEx p L X t g (k + 1) (D.mk' .setmax {})
    refine ⟨fun _ h => (by simp [pgDone] at h), fun _ h => (by simp [rwDone] at h),
      fun _ _ h => (by simp [ptDone] at h), fun _ _ h => (by cases h),
      fun _ _ _ h => (by simp at h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by simp [rowIx] at h)⟩
  · intro k d e d' hσ hP he hn hk1
    have hk : k < (X.tr g).length := by omega
    have hP := hP hk
    have hn' : succ p L g (wOf b) d e = some (some d') := hn
    have hub := Thread.not_last hX he hk1
    have hE : Ev p L g (wOf b) d e := by
      obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := Thread.fires hp hX he hub hσ
      exact Loader.shape hp hi hat hc hf
    have hK := kv_inv hp hX hS hg hr hrb k d hk.le hσ
    have hσ' : Frame.stateAt (Thread.ctl p L) X g (k + 1) =
        some (some (.inr ⟨.loader b, d'⟩)) := by
      rw [Thread.step_role (R := Thread.roleCtl p L) hσ he, hn]; rfl
    have hF : LFits p L g d (shc X g k) (vtc X g k) (cmc X g k) :=
      linv hp hX hI hU hS hg hr k d hk.le hσ hk (hrb k)
    have hF' : LFits p L g d' (shc X g (k + 1)) (vtc X g (k + 1)) (cmc X g (k + 1)) :=
      linv hp hX hI hU hS hg hr (k + 1) d' hk1.le hσ' hk1 (hrb (k + 1))
    -- the frame of a step within a period
    have hfr : pgDone d'.site 0 = true →
        (∀ per it, row0 p L g d'.v per it = row0 p L g d.v per it) ∧
        (∀ per it, pgW p L g t d'.v per it = pgW p L g t d.v per it) ∧
        (∀ per half it, adW p L g t d'.v per half it = adW p L g t d.v per half it) ∧
        curPer d'.site = curPer d.site := by
      intro h0
      obtain ⟨hsu, h56, hrn, hcp⟩ := kv_step_same hn' h0
      have hrow := kv_same_row (p := p) (L := L) (g := g) hsu h56 hrn
      exact ⟨hrow, fun per it => by simp only [pgW, hrow],
        fun per half it => by simp only [adW, adV, pgW, hrow, hsu], hcp⟩
    -- where a store of the step goes
    have hwr : ∀ a bs, X.Writes (g, k) a bs →
        (∃ per it, d.site = .pgSt per it ∧
          a.loc = ⟨.local, g, L.localBase + (96 + 4 * it.val)⟩ ∧
          bs = (Value.bits 32 d.v.pw).toBytes) ∨
        (∃ per it, d.site = .rwSt per it ∧
          a.loc = ⟨.local, g, L.localBase + (64 + 4 * it.val)⟩ ∧
          bs = (Value.bits 32 (rwV (row0 p L g d.v per it))).toBytes) ∨
        (∃ per half it, d.site = .ptS per half it ∧
          a.loc = ⟨.local, g, L.localBase + (Rd.pkB per half + 8 * it.val)⟩ ∧
          bs = (Value.bits 64 (adV p d.v per half d.v.lp d.v.lr)).toBytes) := by
      intro a bs ⟨pc, hw⟩
      rw [he] at hw
      cases hw
      exact kv_store_ex hp hE rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- the page slots
    · intro it hd' hrin'
      obtain ⟨hrow, hpg, -, hcp⟩ := hfr ((kv_done0 _ it).1 hd')
      rw [hcp] at hrin' ⊢
      rw [hpg]
      have hrin : RIn p L g t d.v (curPer d.site) it := by simpa only [RIn, hrow] using hrin'
      rcases kv_step_pgDone hn' hd' with hd | ⟨per, hs⟩
      · obtain ⟨j, a, hL⟩ := hP.pg it hd hrin
        refine ⟨j, a, hL.step fun a' bs' hw hl => ?_⟩
        rcases hwr a' bs' hw with ⟨per', it', hs, hl', -⟩ | ⟨per', it', hs, hl', -⟩ |
            ⟨per', half', it', hs, hl', -⟩ <;> rw [hl'] at hl <;>
          simp only [Loc.mk.injEq, true_and] at hl
        · rw [hs] at hd; simp only [pgDone, decide_eq_true_eq] at hd; omega
        · omega
        · rcases kv_pkB_le per' half' with h | h <;> rw [h] at hl <;> omega
      · have hcur : curPer d.site = per := kv_curPer (by rw [hs]; rfl)
        obtain ⟨a, bs, hk'⟩ := kv_store_site hE hub (.inl ⟨_, _, hs⟩)
        rcases kv_store_ex hp hE hk' with ⟨per', it', hs2, hl, hbs⟩ | ⟨per', it', hs2, -⟩ |
            ⟨per', half', it', hs2, -⟩ <;> rw [hs] at hs2 <;> simp only [Site.pgSt.injEq,
              reduceCtorEq] at hs2
        obtain ⟨rfl, rfl⟩ := hs2
        refine ⟨k, a, ?_⟩
        rw [hcur] at hrin ⊢
        rw [← hP.pw per it hs hrin, ← hbs]
        exact LastAt.here (kv_writes he hk') hl
    -- the row slots
    · intro it hd'
      obtain ⟨hrow, -, -, hcp⟩ := hfr ((kv_done0 _ it).2.1 hd')
      rw [hcp, hrow]
      rcases kv_step_rwDone hn' hd' with hd | ⟨per, hs⟩
      · obtain ⟨j, a, hL⟩ := hP.rw it hd
        refine ⟨j, a, hL.step fun a' bs' hw hl => ?_⟩
        rcases hwr a' bs' hw with ⟨per', it', hs, hl', -⟩ | ⟨per', it', hs, hl', -⟩ |
            ⟨per', half', it', hs, hl', -⟩ <;> rw [hl'] at hl <;>
          simp only [Loc.mk.injEq, true_and] at hl
        · omega
        · rw [hs] at hd; simp only [rwDone, decide_eq_true_eq] at hd; omega
        · rcases kv_pkB_le per' half' with h | h <;> rw [h] at hl <;> omega
      · have hcur : curPer d.site = per := kv_curPer (by rw [hs]; rfl)
        obtain ⟨a, bs, hk'⟩ := kv_store_site hE hub (.inr (.inl ⟨_, _, hs⟩))
        rcases kv_store_ex hp hE hk' with ⟨per', it', hs2, -⟩ | ⟨per', it', hs2, hl, hbs⟩ |
            ⟨per', half', it', hs2, -⟩ <;> rw [hs] at hs2 <;> simp only [Site.rwSt.injEq,
              reduceCtorEq] at hs2
        obtain ⟨rfl, rfl⟩ := hs2
        refine ⟨k, a, ?_⟩
        rw [hcur, ← hbs]
        exact LastAt.here (kv_writes he hk') hl
    -- the address slots
    · intro half it hd' hrin'
      obtain ⟨hrow, -, had, hcp⟩ := hfr ((kv_done0 _ it).2.2 half hd')
      rw [hcp] at hrin' ⊢
      rw [had]
      have hrin : RIn p L g t d.v (curPer d.site) it := by simpa only [RIn, hrow] using hrin'
      rcases kv_step_ptDone hn' hd' with hd | ⟨per, hs⟩
      · obtain ⟨j, a, hL⟩ := hP.pt half it hd hrin
        refine ⟨j, a, hL.step fun a' bs' hw hl => ?_⟩
        rcases hwr a' bs' hw with ⟨per', it', hs, hl', -⟩ | ⟨per', it', hs, hl', -⟩ |
            ⟨per', half', it', hs, hl', -⟩ <;> rw [hl'] at hl <;>
          simp only [Loc.mk.injEq, true_and] at hl
        · rcases kv_pkB_le (curPer d.site) half with h | h <;> rw [h] at hl <;> omega
        · rcases kv_pkB_le (curPer d.site) half with h | h <;> rw [h] at hl <;> omega
        · have hcur : curPer d.site = per' := kv_curPer (by rw [hs]; rfl)
          rw [hs] at hd
          simp only [ptDone, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
          obtain ⟨rfl, hlt⟩ := hd
          rw [hcur] at hl
          omega
      · have hcur : curPer d.site = per := kv_curPer (by rw [hs]; rfl)
        obtain ⟨a, bs, hk'⟩ := kv_store_site hE hub (.inr (.inr ⟨_, _, _, hs⟩))
        rcases kv_store_ex hp hE hk' with ⟨per', it', hs2, -⟩ | ⟨per', it', hs2, -⟩ |
            ⟨per', half', it', hs2, hl, hbs⟩ <;> rw [hs] at hs2 <;> simp only [Site.ptS.injEq,
              reduceCtorEq] at hs2
        obtain ⟨rfl, rfl, rfl⟩ := hs2
        refine ⟨k, a, ?_⟩
        rw [hcur] at hrin ⊢
        have h1 := hP.lp per half it (.inr hs) hrin
        have h2 := hP.lr per half it hs
        rw [show adW p L g t d.v per half it = adV p d.v per half d.v.lp d.v.lr by
          simp only [adW, h1, h2], ← hbs]
        exact LastAt.here (kv_writes he hk') hl
    -- the page word
    · intro per it hs' hrin'
      have hb' : (bc d'.site).isSome = true := by rw [hs']; cases per <;> rfl
      obtain ⟨-, hu', -⟩ := kv_blkF hp hg hT hF' hb'
      have hkl := (hp.lengths t.batch (kv_tn hp hT).2).2.2
      rcases kv_step_pgSt hn' hs' with ⟨hs, hv, a, bs, hk', hx⟩ | ⟨hpw, hrc⟩
      · have hrow : ∀ per it, row0 p L g d'.v per it = row0 p L g d.v per it :=
          kv_same_row (by rw [hv]) (by rw [hv]) (by rw [hv])
        obtain ⟨bq, hbq, hch, hrd, hu, hr0⟩ := pg_facts hp hX hI hU hS hg hr hσ (hrb k) hk hs
        obtain ⟨pc, kd⟩ := e
        simp only at hk'
        subst hk'
        have h := Rd.page_read hp hX (Local.pageWords hp hX) hσ he hs hbq hch hrd hu hr0 rfl
        rw [h] at hx
        simp only [Except.ok.injEq, Value.bits.injEq, true_and] at hx
        have hb : (bc d.site).isSome = true := by rw [hs]; cases per <;> rfl
        obtain ⟨-, -, hch'⟩ := kv_blkF hp hg hT hF hb
        have hbt : bq = t.batch := by
          have := batch_lt hp
          have h1 := congrArg BitVec.toNat (hch.symm.trans hch')
          rw [toNat_W (by omega), toNat_W (by have := (kv_tn hp hT).2; omega)] at h1
          exact h1
        subst hbt
        rw [← hx]
        simp only [pgW, hrow]
      · have hr31 := kv_row_lt hp hg hT hF' hb' (per := per) (by rw [hs']; rfl)
          (by rw [hs']; simp [inBlk]) it
        rw [kv_rowCond hu' (by omega) hr31] at hrc
        simp only [decide_eq_true_eq] at hrc
        unfold RIn at hrin'
        omega
    -- the loaded page word
    · intro per half it hs' hrin'
      rcases hs' with hs' | hs'
      · obtain ⟨hs, a, bs, hk', hx⟩ := kv_step_ptR hn' hs'
        obtain ⟨hrow, hpg, -, -⟩ := hfr (by rw [hs']; rfl)
        have hcur : curPer d.site = per := kv_curPer (by rw [hs]; rfl)
        rw [hpg]
        have hrin : RIn p L g t d.v per it := by simpa only [RIn, hrow] using hrin'
        obtain ⟨j, a0, hL⟩ := hP.pg it (by rw [hs]; rfl) (by rw [hcur]; exact hrin)
        rw [hcur] at hL
        have hok := kv_pgW_ok (g := g) hp hT hrin
        obtain ⟨pc, kd⟩ := e
        simp only at hk'
        subst hk'
        have hE' := hE
        simp only [Ev, hs, Kind.rd.injEq] at hE'
        obtain ⟨_, rfl, -⟩ := hE'
        have h2 := Rd.shl2 it
        have hit := it.isLt
        have hrd : X.Reads (g, k) _ bs := ⟨pc, he⟩
        have hb := kv_load_last (p := p) hX hK.st hK.nr hrd (o := 96 + 4 * it.val) (q := 0)
          (by simp only [lacc, Loc.at, Nat.mul_zero, Nat.add_zero, Rd.addr_lb (c := 96)
                (S := shl64 (m64 ((it.val : Nat) : Int)) 2) hlb (by rw [h2]; omega), h2]
              simp only [Loc.mk.injEq, true_and]; omega) rfl hL (.inl rfl)
        have hlen := (hX.rf (.thread (g, k)) _ bs (Or.inl hrd)).1
        have := kv_rebuild_part (.inl ⟨rfl, rfl, by unfold PageW at hok; omega⟩)
          (by rw [hlen]; rfl) hb hx
        apply BitVec.eq_of_toNat_eq
        simp only [Nat.pow_zero, Nat.div_one] at this
        unfold PageW at hok
        omega
      · obtain ⟨hs, hlp, -⟩ := kv_step_ptS hn' hs'
        obtain ⟨hrow, hpg, -, -⟩ := hfr (by rw [hs']; rfl)
        rw [hpg, hlp]
        exact hP.lp per half it (.inl hs) (by simpa only [RIn, hrow] using hrin')
    -- the loaded row word
    · intro per half it hs'
      obtain ⟨hs, -, a, bs, hk', hx⟩ := kv_step_ptS hn' hs'
      obtain ⟨hrow, -, -, -⟩ := hfr (by rw [hs']; rfl)
      have hcur : curPer d.site = per := kv_curPer (by rw [hs]; rfl)
      rw [hrow]
      obtain ⟨j, a0, hL⟩ := hP.rw it (by rw [hs]; rfl)
      rw [hcur] at hL
      have hok : (rwV (row0 p L g d.v per it)).toNat < 16 :=
        kv_row_rem _ (kv_row32 (p := p) (L := L) (g := g) d.v per it)
      obtain ⟨pc, kd⟩ := e
      simp only at hk'
      subst hk'
      have hE' := hE
      simp only [Ev, hs, Kind.rd.injEq] at hE'
      obtain ⟨_, rfl, -⟩ := hE'
      have h2 := Rd.shl2 it
      have hit := it.isLt
      have hrd : X.Reads (g, k) _ bs := ⟨pc, he⟩
      have hb := kv_load_last (p := p) hX hK.st hK.nr hrd (o := 64 + 4 * it.val) (q := 0)
        (by simp only [lacc, Loc.at, Nat.mul_zero, Nat.add_zero, Rd.addr_lb (c := 64)
              (S := shl64 (m64 ((it.val : Nat) : Int)) 2) hlb (by rw [h2]; omega), h2]
            simp only [Loc.mk.injEq, true_and]; omega) rfl hL (.inl rfl)
      have hlen := (hX.rf (.thread (g, k)) _ bs (Or.inl hrd)).1
      have := kv_rebuild_part (.inl ⟨rfl, rfl, by omega⟩)
        (by rw [hlen]; rfl) hb hx
      apply BitVec.eq_of_toNat_eq
      simp only [Nat.pow_zero, Nat.div_one] at this
      omega
    -- the low address word
    · intro per half h hs' hk1 hrin'
      obtain ⟨hs, hk0, a, bs, hk', hx⟩ := kv_step_mid hn' hs' hk1
      obtain ⟨hrow, -, had, -⟩ := hfr (by rw [hs']; rfl)
      have hcur : curPer d.site = per := kv_curPer (by rw [hs]; rfl)
      rw [had]
      have hrin : RIn p L g t d.v per h := by simpa only [RIn, hrow] using hrin'
      obtain ⟨j, a0, hL⟩ := hP.pt half h (by rw [hs]; simp [ptDone]) (by rw [hcur]; exact hrin)
      rw [hcur] at hL
      obtain ⟨pc, kd⟩ := e
      simp only at hk'
      subst hk'
      have hE' := hE
      have hdst : (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0) =
          lb L (Rd.pkB per half) := by unfold Rd.pkB; split_ifs <;> rfl
      have hoff : (if h.val = 0 then (0 : Int) else 8) = 0 ∨
          (if h.val = 0 then (0 : Int) else 8) = 8 := by split_ifs <;> simp
      have hO : (if h.val = 0 then (0 : Int) else 8).toNat = 8 * h.val := by
        have := h.isLt
        split_ifs with h0 <;> simp <;> omega
      have hhl := h.isLt
      have hB := kv_pkB_le per half
      simp only [Ev, hs, hk0, Kind.rd.injEq, hdst] at hE'
      obtain ⟨_, rfl, -⟩ := hE'
      have hrd : X.Reads (g, k) _ bs := ⟨pc, he⟩
      have hb := kv_load_last (p := p) hX hK.st hK.nr hrd (o := Rd.pkB per half + 8 * h.val)
        (q := 0)
        (by simp only [lacc, Loc.at, Nat.mul_zero, Nat.add_zero,
              Rd.addr_off (c := Rd.pkB per half) hlb hoff (by omega),
              hO, Loc.mk.injEq, true_and]; omega) rfl hL (.inl rfl)
      have hlen := (hX.rf (.thread (g, k)) _ bs (Or.inl hrd)).1
      have := kv_rebuild_part (.inr ⟨rfl, .inl rfl⟩) (by rw [hlen]; rfl) hb hx
      simp only [Nat.pow_zero, Nat.div_one] at this
      exact this
    -- the row words
    · intro per half h hx' hrin'
      obtain ⟨hrow, -, had, -⟩ := hfr (kv_rowIx_pg hx')
      rw [had]
      have hrin : RIn p L g t d.v per h := by simpa only [RIn, hrow] using hrin'
      rcases kv_step_rowIx hn' hx' with ⟨hx, hl0, hl1⟩ |
          ⟨per', half', h', hs, hxe, hk1, hl0, a, bs, hk', hx⟩
      · rw [hl0, hl1]; exact hP.row per half h hx hrin
      · simp only [Prod.mk.injEq] at hxe
        obtain ⟨rfl, rfl, hh⟩ := hxe
        obtain rfl : h = h' := Fin.ext hh
        have hm := hP.mid per half h hs hk1 hrin
        have hcur : curPer d.site = per := kv_curPer (by rw [hs]; rfl)
        obtain ⟨j, a0, hL⟩ := hP.pt half h (by rw [hs]; simp [ptDone]) (by rw [hcur]; exact hrin)
        rw [hcur] at hL
        refine ⟨by rw [hl0]; exact hm, ?_⟩
        obtain ⟨pc, kd⟩ := e
        simp only at hk'
        subst hk'
        have hE' := hE
        have hdst : (if pk per half = 2 ∨ pk per half = 4 then lb L 32 else lb L 0) =
            lb L (Rd.pkB per half) := by unfold Rd.pkB; split_ifs <;> rfl
        have hoff : (if h.val = 0 then (0 : Int) else 8) = 0 ∨
            (if h.val = 0 then (0 : Int) else 8) = 8 := by split_ifs <;> simp
        have hO : (if h.val = 0 then (0 : Int) else 8).toNat = 8 * h.val := by
          have := h.isLt
          split_ifs with h0 <;> simp <;> omega
        have hhl := h.isLt
        have hB := kv_pkB_le per half
        simp only [Ev, hs, hk1, Kind.rd.injEq, hdst] at hE'
        obtain ⟨_, rfl, -⟩ := hE'
        have hrd : X.Reads (g, k) _ bs := ⟨pc, he⟩
        have hb := kv_load_last (p := p) hX hK.st hK.nr hrd (o := Rd.pkB per half + 8 * h.val)
          (q := 4)
          (by simp only [lacc, Loc.at, Rd.addr_off (c := Rd.pkB per half) hlb hoff (by omega),
                hO, Loc.mk.injEq, true_and]; omega) rfl hL
          (.inr ⟨rfl, by omega⟩)
        have hlen := (hX.rf (.thread (g, k)) _ bs (Or.inl hrd)).1
        have := kv_rebuild_part (.inr ⟨rfl, .inr rfl⟩) (by rw [hlen]; rfl) hb hx
        rw [this]
        have := (adW p L g t d.v per half h).isLt
        omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

-- END kv9

-- BEGIN kv10 (area ldmma, sub-agent kv): the row copy's source lane and received words

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g w : Nat}

open TraceScan TraceSched in
/-- **The shuffle position at a tile-load state**: the first pass's shuffles, 32 per packet
before it, and the current packet's. -/
theorem kv_blk_ns (hp : Pre p L m) {d : D} {ns nv nc : Nat} (hF : LFits p L g d ns nv nc)
    (hb : (bc d.site).isSome = true) :
    picks p (g / L.block) = true ∧ ns = kvBase p (g / L.block) + 32 * nc + pktSh d.site := by
  obtain ⟨hpos, hpk⟩ := lw_blk_pos hp hb hF
  obtain ⟨f1, f2, -⟩ := (lfits_blk hb).mp hF
  have hF' := f2
  simp only [Fits, toE, siteE_blk _ hb] at hF'
  obtain ⟨R, bal, ⟨⟨hPk, -⟩, hns, hnv⟩, -⟩ := hF'
  obtain ⟨rfl, rfl, -⟩ := picked_eq hp hPk
  refine ⟨hpk, ?_⟩
  unfold kvBase
  omega

theorem kv_idx_src : ∀ l < 32, ∀ b < 8, (shflSource .idx l b 6175).1 = 8 * (l / 8) + b := by
  decide

/-- **The source lane of a row's shuffles**: a lane of the CTA with the receiver's row group and
column `i % 8`. -/
theorem kv_src_lane (hp : Pre p L m) (hg : g < L.threads) (i : Fin 16) :
    kvSrc L g i < L.threads ∧ kvSrc L g i / L.block = g / L.block ∧
      Thread.warp L (kvSrc L g i) = Thread.warp L g ∧
      kvSrc L g i % L.block % 8 = i.val % 8 ∧
      kvSrc L g i % L.block / 8 % 8 = g % L.block / 8 % 8 := by
  have hbl : L.block % 32 = 0 := by rw [hp.block]
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  have hj := kv_idx_src (laneOf L g) hl (i.val % 8) (Nat.mod_lt _ (by decide))
  obtain ⟨hwh, hlh⟩ := Step.sameWarp_lane hbl hg
    (Step.shflSource_lt .idx hl (i.val % 8) 6175)
  have hs : kvSrc L g i = g - laneOf L g + (shflSource .idx (laneOf L g) (i.val % 8) 6175).1 :=
    rfl
  rw [hs]
  have hwh' : SameWarp L g (g - laneOf L g + (shflSource .idx (laneOf L g) (i.val % 8) 6175).1) :=
    hwh
  refine ⟨hwh'.1.2.1, hwh'.1.2.2.symm, hwh'.2.symm, ?_, ?_⟩ <;>
  · rw [hj]
    unfold laneOf at hj ⊢
    rw [hp.block] at *
    have := g % 512
    omega

/-- The packet parity at a tile-load state is the half. -/
theorem kv_nc_par {d : D} {ns nv nc : Nat} (hF : LFits p L g d ns nv nc)
    (hb : (bc d.site).isSome = true) {per : Per} (hper : perOf d.site = some per)
    (hib : inBlk d.site ≤ 1) : nc % 2 = inBlk d.site := by
  obtain ⟨-, -, -, ⟨-, hR⟩, -, -⟩ := (lfits_blk hb).mp hF
  rw [(perOf_bc hper).1] at hR
  cases per <;> simp only [blkOf, RoundsB] at hR
  · omega
  · obtain ⟨r, -, -, -, h⟩ := hR; omega
  · obtain ⟨r, -, -, -, h⟩ := hR; omega

/-- **What a loader lane's row copy received**: the low and high row words of its source lane's
high shuffle state (of the same position). -/
@[expose] def RcvCp (p : Params) (L : Launch) (X : Execution) (b : Bool) (g k : Nat) (d : D) :
    Prop :=
  ∀ per hv i c, d.site = .cp per hv i c → ∃ j d3, j < (X.tr (kvSrc L g i)).length ∧
    Frame.stateAt (Thread.ctl p L) X (kvSrc L g i) j = some (some (.inr ⟨.loader b, d3⟩)) ∧
    (∃ per3 hv3, d3.site = .xh per3 hv3 i) ∧
    TraceScan.shc X (kvSrc L g i) j + 1 = TraceScan.shc X g k ∧
    d.v.x0 = d3.v.l0 ∧ d.v.x1 = d3.v.l1

open TraceScan TraceSched in
/-- **A loader lane's row copies received its source lane's row words.** -/
theorem kv_rcv_ex (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {b : Bool} (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .loader b) :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
      RcvCp p L X b g k d := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b)
    (fun d k => RcvCp p L X b g k d) ?_ ?_
  · intro k s e _ _ _
    show RcvCp p L X b g (k + 1) (D.mk' .setmax {})
    exact fun _ _ _ _ h => by simp at h
  · intro k d e d' hσ hP he hn per hv i c hs'
    have hn' : succ p L g (wOf b) d e = some (some d') := hn
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hcnt := Thread.countP_succ (X := X) he Execution.isShfl
    rcases kv_step_cp hn' hs' with ⟨hs, hx0, pc, md, a, bb, cc, o, rfl⟩ | ⟨hs, hx0, hx1⟩
    · obtain ⟨j, d1, hjl, hd1, ⟨per1, hv1, hs1⟩, hjs, hx⟩ :=
        (kv_rcv hp hX htr hS hrb hg hr k d hk.le hσ).1 per hv i hs
      have hb : (bc d.site).isSome = true := by rw [hs]; cases per <;> rfl
      have hub : ∀ f, Kind.shfl md a bb cc (.bits 32 d'.v.x1) o ≠ .ub f :=
        fun f h => by cases h
      obtain ⟨t, ins, o', hat, hi, hc, hf⟩ := Thread.fires hp hX he hub hσ
      have hev := Loader.shape hp hi hat hc hf
      have hmd : md = .idx ∧ bb = i.val % 8 ∧ cc = 6175 := by
        rcases d with ⟨s, v, kk⟩
        simp only at hs
        subst hs
        simp only [Ev, Kind.shfl.injEq] at hev
        obtain ⟨_, _, h1, -, h3, h4, -⟩ := hev
        exact ⟨h1, h3, h4⟩
      obtain ⟨rfl, rfl, rfl⟩ := hmd
      obtain ⟨h, j2, d2, pc2, b2, c2, r2, o2, hh, hhg, hrh, hj2, hd2, hb2, hpk2, hjs2⟩ :=
        kv_recv hp hX htr hS hrb hg hr hσ hb he
      have hh' : h = kvSrc L g i := hh
      subst hh'
      obtain ⟨rfl, d3, hd3, hs3, hl0, hl1⟩ := kv_next_xl hp hX htr hrh hd1 hs1 hj2 rfl
        (by omega) hjl
      have hub3 : ∀ f, Kind.shfl ShflMode.idx (.bits 32 d'.v.x1) b2 c2 r2 o2 ≠ .ub f :=
        fun f h => by cases h
      obtain ⟨t3, ins3, o3, hat3, hi3, hc3, hf3⟩ := Thread.fires hp hX hj2 hub3 hd3
      have hev3 := Loader.shape hp hi3 hat3 hc3 hf3
      have hx1 : d'.v.x1 = d3.v.l1 := by
        rcases d3 with ⟨s3, v3, kk3⟩
        simp only at hs3
        subst hs3
        simp only [Ev, Kind.shfl.injEq] at hev3
        obtain ⟨_, _, -, h2, -⟩ := hev3
        simp only [Value.bits.injEq, true_and] at h2
        exact h2
      refine ⟨j + 1, d3, (List.getElem?_eq_some_iff.mp hj2).1, hd3, ⟨per1, hv1, hs3⟩, ?_,
        by rw [hx0, hx, hl0], hx1⟩
      simp only [shc] at hjs2 ⊢
      rw [hcnt, hjs2]
      rfl
    · obtain ⟨j, d3, hjl, hd3, hs3, hjs, hx0', hx1'⟩ := hP per hv i 0 hs
      refine ⟨j, d3, hjl, hd3, hs3, ?_, by rw [hx0, hx0'], by rw [hx1, hx1']⟩
      have hns : Execution.isShfl e = false := by
        by_cases hu : ∀ f, e.kind ≠ .ub f
        · obtain ⟨t, ins, o', hat, hi, hc, hf⟩ := Thread.fires hp hX he hu hσ
          have hev := Loader.shape hp hi hat hc hf
          rcases d with ⟨s, v, kk⟩
          simp only at hs
          subst hs
          simp only [Ev] at hev
          obtain ⟨pc, kd⟩ := e
          rcases hev with ⟨n, hk'⟩ | ⟨f, hk'⟩ <;> simp only at hk' <;> subst hk' <;> rfl
        · push Not at hu
          obtain ⟨f, hf⟩ := hu
          obtain ⟨pc, kd⟩ := e
          simp only at hf
          subst hf
          rfl
      simp only [shc] at hjs ⊢
      rw [hcnt, hns]
      simpa using hjs

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

-- END kv10

-- BEGIN kv11 (area ldmma, sub-agent kv): the row copy's source size

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g w : Nat}

theorem kv_cp_size16 {per : Per} {half : Bool} {i : Fin 16} {c : Fin 2} {v : V} {k : Fin 2}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g w ⟨.cp per half i c, v, k⟩ t)
    (hc : kernel.code[(Site.cp per half i c).pc]? = some ins)
    (hf : Fires (Site.cp per half i c).pc (eventTmpl Assumptions.all L g t ins.op) e o)
    {s : AsyncCopy.Spec} (hk : e.kind = .copy s)
    (hlen : scmpi .gt .s (if per = .prime then lenPrime L g v else v.len)
      (8 * (i.val : Int)) = true) :
    s.src.size = 16 := by
  have hpk : pk per half < 6 := by cases per <;> cases half <;> decide
  have hok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    ValuesLoader.cp_chk ⟨pk per half, hpk⟩ (List.mem_finRange _)) i (List.mem_finRange _)) c
    (List.mem_finRange _)
  have hP := hat.2.2.2.2.2.1
  have hz := hP.2.1 i (by cases half <;> simp)
  have hsz : (if half = true then pk per half - 1 else pk per half) =
      (if pk per half % 2 = 1 then pk per half - 1 else pk per half) := by
    cases per <;> cases half <;> rfl
  rw [hsz] at hz
  rw [hlen] at hz
  unfold ValuesLoader.cpOk at hok
  split at hok
  · rename_i db doff sb soff r hcode
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨-, -⟩, rfl⟩, -⟩, -⟩ := hok
    have hpc : (Site.cp per half i c).pc = cpPc (pk per half) i + c.val := rfl
    rw [hpc] at hc hf
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    have hrd : readBits L g t 32 (.reg (cpAsyncSzAt (cpPc (if pk per half % 2 = 1 then
        pk per half - 1 else pk per half) i))) = .ok (truncBits 32 (i32 16)) := by
      simp [readBits, readReg, hz, sel, bind, Except.bind, pure, Except.pure]
    obtain ⟨epc, ek⟩ := e
    simp only at hk
    subst hk
    simp only [eventTmpl, cpAsyncTmpl, cpAsyncSourceSize, hrd, bind, Except.bind, pure,
      Except.pure] at hf
    repeat' split at hf
    all_goals simp only [ofExec, Fires, reduceCtorEq, Event.mk.injEq] at hf
    all_goals first
      | (simp at hf; done)
      | (obtain ⟨⟨-, hk'⟩, -⟩ := hf
         cases hk'
         rename_i hn _ _ _
         have h16 : (truncBits 32 (i32 16)).toNat = 16 := by decide
         simp only [h16, le_refl, ↓reduceIte, Except.ok.injEq] at hn
         exact hn.symm)
  · contradiction

/-- The sites of a period after its K half's address loads start (where `len` is the K half's). -/
@[expose] def lenOn : Site → Bool
  | .lw .. | .xl .. | .xh .. | .cp .. | .commit .. => true
  | .arrive _ v => !v
  | .slot _ v | .ptP _ v _ | .ptR _ v _ | .ptS _ v _ => v
  | .tw t | .te t _ | .ta t | .tc t _ => decide (t.val < 6)
  | _ => false

/-- The row count word a warm or steady K half's address loads start with. -/
abbrev lenOf (L : Launch) (g : Nat) (v : V) (per : Per) : BitVec 64 :=
  sel (scmpi .lt .s (startWarm v) 0) (i32 0)
    (if per = .warm then lenWarm L g v else lenSteady L g v)

theorem kv_step_lenOn {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    (h' : lenOn d'.site = true) :
    (lenOn d.site = true ∧ d'.v.len = d.v.len) ∨
      ∃ per it, d.site = .ptS per false it ∧ (per ≠ .prime → d'.v.len = lenOf L g d.v per) := by
  kv_unfold
  all_goals first
    | (simp [lenOn] at h'; done)
    | exact .inl ⟨rfl, rfl⟩
    | exact .inl ⟨by simpa [lenOn] using h', rfl⟩
    | (cases ‹Bool› <;> first
        | contradiction
        | exact .inl ⟨rfl, rfl⟩
        | exact .inr ⟨_, _, rfl, fun h => (h (by assumption)).elim⟩
        | exact .inr ⟨_, _, rfl,
            fun _ => by unfold lenOf; split_ifs; rfl⟩)

theorem kv_step_ukw {d d' : D} {e : Event} (hn : succ p L g w d e = some (some d'))
    (h' : pgDone d'.site 0 = true) : d'.v.ukw = d.v.ukw := by
  kv_unfold
  all_goals first
    | (simp [pgDone] at h'; done)
    | rfl

theorem kv_lenOn_pg {s : Site} (h : lenOn s = true) : pgDone s 0 = true := by
  cases s <;> simp_all [lenOn, pgDone]

/-- **A warm or steady half's row count word** after its K half's address loads start. -/
theorem kv_len_inv {b : Bool} :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
      lenOn d.site = true → curPer d.site ≠ .prime →
        d.v.len = lenOf L g d.v (curPer d.site) := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .loader b)
    (fun d k => lenOn d.site = true → curPer d.site ≠ .prime →
      d.v.len = lenOf L g d.v (curPer d.site)) ?_ ?_
  · intro k s e _ _ _ h
    simp [lenOn] at h
  · intro k d e d' hσ hP he hn h' hc'
    have hn' : succ p L g (wOf b) d e = some (some d') := hn
    have h0 := kv_lenOn_pg h'
    obtain ⟨hsu, h56, hrn, hcp⟩ := kv_step_same hn' h0
    have hu := kv_step_ukw hn' h0
    have hlf : ∀ per, lenOf L g d'.v per = lenOf L g d.v per := by
      intro per; simp only [lenOf, lenWarm, lenSteady, startWarm, h56, hrn, hu]
    rw [hcp] at hc' ⊢
    rw [hlf]
    rcases kv_step_lenOn hn' h' with ⟨hl, hlen⟩ | ⟨per, it, hs, hlen⟩
    · rw [hlen]; exact hP hl hc'
    · have hc : curPer d.site = per := kv_curPer (by rw [hs]; rfl)
      rw [hc] at hc' ⊢
      exact hlen hc'

theorem kv_lane3 (hp : Pre p L m) (g : Nat) :
    andi (shru (tidW L g) 3) 7 = W (g % L.block / 8 % 8) := by
  have ht := TraceLoader.tid_lt hp g
  show andi (shru (W (g % L.block)) 3) 7 = _
  rw [shru_int (by omega) (by decide) (by decide),
    show (7 : Int) = ((7 : Nat) : Int) from rfl,
    TraceLoader.andi_Wn (by norm_num; omega) (by norm_num)]
  congr 1
  have := Nat.and_two_pow_sub_one_eq_mod (g % L.block / 2 ^ (3 : Int).toNat) 3
  norm_num at this ⊢
  exact this

theorem kv_gt_sub {K x : Nat} (i : Fin 16) (hK : K < 2 ^ 31) (hx : x + 8 * i.val < K) :
    scmpi .gt .s (sub32 (W K) (W x)) (8 * (i.val : Int)) = true := by
  have := i.isLt
  rw [sub32_W (by omega) (by omega), scmpi_gt_s _ (by omega) (by omega), sv_W (by omega)]
  simp only [decide_eq_true_eq]
  omega

theorem kv_ltz_W {a : Nat} (ha : a < 2 ^ 31) : scmpi .lt .s (W a) 0 = false := by
  simp only [scmpi, PTX.compare]
  rw [r32_W (by omega), toSigned_W (by omega), show toSigned 32 (i32 0) = 0 by decide]
  simp

theorem kv_rnd_of {v : V} {nc ib n : Nat} {per : Per} (hpr : per ≠ .prime)
    (hR : RoundsB (some (blkOf per)) ib v nc) (hs28 : sv v.su.r28 = n) (hib : ib ≤ 1) :
    ∃ r, v.rnd = W r ∧ nc / 2 = 1 + r ∧ r + 2 ≤ n := by
  cases per
  · exact absurd rfl hpr
  · simp only [blkOf, RoundsB] at hR
    obtain ⟨r, hr, h2, h3, h4⟩ := hR
    have h1 := sv_addi_neg1 v.su.r28 (by omega)
    rw [hs28] at h1
    simp only [wRn, h1] at h3
    exact ⟨r, hr, by omega, by omega⟩
  · simp only [blkOf, RoundsB] at hR
    obtain ⟨r, hr, h2, h3, h4⟩ := hR
    have h1 := sv_addi_neg1 v.su.r28 (by omega)
    rw [hs28] at h1
    rw [h1] at h3
    have hw := w0_of (b := v.su.r28) (by rw [hs28]; exact kv_two_le h3)
    rw [hw] at h4
    exact ⟨r, hr, kv_steady_aux h2 h3 h4 hib⟩

theorem kv_setup_p119 (v : V) :
    (setup p L g v).p119 = scmpi .gt .s (setup p L g v).r28 0 := by simp only [setup]

theorem kv_setup_r32 (v : V) :
    (setup p L g v).r32 = shl (addi (setup p L g v).r28 (-1)) 7 := by simp only [setup]

theorem kv_setup_su {v : V} {v0 : V} (hsu : v.su = setup p L g v0) :
    v.su.p119 = scmpi .gt .s v.su.r28 0 ∧ v.su.r32 = shl (addi v.su.r28 (-1)) 7 := by
  rw [hsu]; exact ⟨kv_setup_p119 v0, kv_setup_r32 v0⟩

theorem kv_lenPrime (hp : Pre p L m) {v : V} {n K : Nat} {v0 : V}
    (hsu : v.su = setup p L g v0) (h28 : v.su.r28 = W n) (hn : 0 < n)
    (hn24 : n ≤ 16777216) (hu : v.ukw = W K) :
    lenPrime L g v = sub32 (W K) (W (g % L.block / 8 % 8 + (n - 1) * 128)) := by
  obtain ⟨h119, h32⟩ := kv_setup_su hsu
  have hn31 : n < 2 ^ 31 := by omega
  have hp119 : v.su.p119 = true := by
    rw [h119, h28, scmpi_gt_s _ (by decide) (by decide), sv_W hn31]
    simp only [decide_eq_true_eq]
    omega
  have h1 := sv_addi_neg1 (W n) (by rw [sv_W hn31]; omega)
  rw [sv_W hn31] at h1
  have hr32 : v.su.r32 = W ((n - 1) * 128) := by
    rw [h32, h28, word_of_sv (x := addi (W n) (-1)) (trunc32_lt (r32 (W n) + i32 (-1)))
      (by omega), h1, show (7 : Int) = ((7 : Nat) : Int) from rfl,
      shl_W (by norm_num) (by norm_num; omega)]
    exact congrArg W (by omega)
  have hl8 : g % L.block / 8 % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [lenPrime, hp119, sel, ↓reduceIte, hu, kv_lane3 hp g, hr32]
  rw [add32_W (by omega)]

/-- **A row copy whose key row is the request's has a positive source size.** -/
theorem kv_len_gt (hp : Pre p L m) (hg : g < L.threads) {t : Iface.Tile}
    (hT : Thread.tileMap p L (g / L.block) = some t) {d : D} {ns nv nc : Nat}
    (hF : LFits p L g d ns nv nc) (hb : (bc d.site).isSome = true) {per : Per}
    (hper : perOf d.site = some per) (hib : inBlk d.site ≤ 1)
    (hlen : per ≠ .prime → d.v.len = lenOf L g d.v per) (i : Fin 16)
    (hkey : 128 * (t.n - 1 - nc / 2) + 8 * i.val + g % L.block / 8 % 8 < p.kLength t.batch) :
    scmpi .gt .s (if per = .prime then lenPrime L g d.v else d.v.len) (8 * (i.val : Int)) =
      true := by
  obtain ⟨-, -, hsu, ⟨h31, hR⟩, h56, -⟩ := (lfits_blk hb).mp hF
  obtain ⟨-, hu, -⟩ := kv_blkF hp hg hT hF hb
  have hB := kv_ldB hp hg hT
  have hn0 := (Thread.tileOk hp hT).2.blocks
  obtain ⟨hn24, hbt⟩ := kv_tn hp hT
  have hn31 : t.n < 2 ^ 31 := by omega
  have hkl := (hp.lengths t.batch hbt).2.2
  have h28 : d.v.su.r28 = W t.n := by rw [hsu]; exact hB
  have hs28 : sv d.v.su.r28 = t.n := by rw [h28]; exact sv_W hn31
  have hl3 := kv_lane3 hp g
  have hl8 : g % L.block / 8 % 8 < 8 := Nat.mod_lt _ (by decide)
  have hit := i.isLt
  have hbc := (perOf_bc hper).1
  rw [hbc] at hR
  cases per
  · simp only [blkOf, RoundsB] at hR
    have hnc : nc / 2 = 0 := by omega
    simp only [↓reduceIte]
    rw [kv_lenPrime hp hsu h28 (by omega) hn24 hu]
    exact kv_gt_sub i (by omega) (by rw [hnc] at hkey; omega)
  all_goals
    obtain ⟨r, hr, hnc, hrlt⟩ := kv_rnd_of (by decide) hR hs28 hib
    have h56' : d.v.r56 = addi d.v.su.r28 (-2) := h56 (by rw [hbc]; simp [blkOf])
    have hs56 : sv d.v.r56 = t.n - 2 := by
      have h := sv_spec d.v.su.r28
      simp only [sv] at h hs28 ⊢
      rw [h56']; rw [Math.toSigned_addi _ _ (by omega) (by omega)]; omega
    have hsr : sv d.v.rnd = r := by rw [hr]; exact sv_W (by omega)
    have hsub : sv (sub32 d.v.r56 d.v.rnd) = t.n - 2 - r := by
      have h := sv_spec d.v.su.r28
      simp only [sv] at hs56 hsr h ⊢
      rw [Math.toSigned_sub32 _ _ (by omega) (by omega)]
      omega
    have hw : sub32 d.v.r56 d.v.rnd = W (t.n - 2 - r) := by
      rw [word_of_sv (x := sub32 d.v.r56 d.v.rnd) (trunc32_lt (r32 d.v.r56 - r32 d.v.rnd))
        (by omega), hsub]
      exact congrArg W (by omega)
    have hsh : shl (W (t.n - 2 - r)) 7 = W ((t.n - 2 - r) * 128) := by
      rw [show (7 : Int) = ((7 : Nat) : Int) from rfl,
        shl_W (by norm_num) (by norm_num; omega)]
      norm_num
    simp only [reduceCtorEq, ↓reduceIte]
    rw [hlen (by decide)]
    simp only [reduceCtorEq, ↓reduceIte, lenOf, startWarm, hw,
      kv_ltz_W (show t.n - 2 - r < 2 ^ 31 by omega), sel,
      Bool.false_eq_true, ↓reduceIte, lenWarm, lenSteady, startWarm, hu, hl3, hsh]
  · rw [or_lane (by omega) (by omega)]
    exact kv_gt_sub i (by omega) (by rw [hnc] at hkey; omega)
  · rw [add32_W (by omega)]
    exact kv_gt_sub i (by omega) (by rw [hnc] at hkey; omega)

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

-- END kv11

-- BEGIN kv12 (area ldmma, sub-agent kv): `KvSrcAt`, the row copy's source

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g w : Nat}

theorem kv_and112 {T : Nat} (hT : T < 512) : T * 2 ^ 4 % 2 ^ 32 &&& 112 = 16 * (T % 8) := by
  rw [Nat.mod_eq_of_lt (show T * 2 ^ 4 < 2 ^ 32 by omega), Nat.mul_comm,
    show (112 : Nat) = 2 ^ 4 * 7 from rfl, kv_mul_and, show (7 : Nat) = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  norm_num

theorem kv_and56' {T : Nat} (hT : T < 512) : T * 2 ^ 3 % 2 ^ 32 &&& 56 = 8 * (T % 8) := by
  rw [Nat.mod_eq_of_lt (show T * 2 ^ 3 < 2 ^ 32 by omega), Nat.mul_comm,
    show (2 : Nat) ^ 3 = 8 from rfl, kv_and56]

/-- The column offset of a lane's row copies: `16 (tid % 8)` bytes. -/
theorem kv_off (hp : Pre p L m) (per : Per) (half : Bool) :
    (if per = .warm ∧ half = true then and64 (zext (shl (tidW L g) 4)) 112
      else wideU2 (andi (shl (tidW L g) 3) 56)).toNat = 16 * (g % L.block % 8) := by
  obtain ⟨ht, hlt⟩ := kv_tid (g := g) hp
  have h4 : (shl (tidW L g) 4).toNat = g % L.block * 2 ^ 4 := by
    have := kv_shl_val (x := tidW L g) (n := 4) (by omega) (by rw [ht]; omega)
    rw [ht] at this
    exact this
  have h3 : (shl (tidW L g) 3).toNat = g % L.block * 2 ^ 3 := by
    have := kv_shl_val (x := tidW L g) (n := 3) (by omega) (by rw [ht]; omega)
    rw [ht] at this
    exact this
  have ha : (andi (shl (tidW L g) 3) 56).toNat = (g % L.block * 2 ^ 3 % 2 ^ 32) &&& 56 := by
    have := kv_andi_val (shl (tidW L g) 3) (n := 56) (by norm_num)
    rw [h3] at this
    exact this
  generalize g % L.block = T at hlt h4 ha
  split
  · have hm : (m64 112).toNat = 112 := by decide
    simp only [and64, r64, kv_tb64, BitVec.toNat_and, hm, zext, r32, kv_tr32, h4,
      kv_and112 hlt]
  · have h2 : (i32 2).toNat = 2 := by decide
    simp only [wideU2, mulWide, show (some IType.u == some IType.s) = false by decide,
      Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, h2, r32, kv_tr32, ha, kv_and56' hlt]
    omega

theorem kv_cpOff (c : Fin 2) : (BitVec.ofInt 64 (cpOff c)).toNat = 128 * c.val := by
  have hc2 := c.isLt
  unfold cpOff
  split
  · rename_i hc0; rw [hc0]; rfl
  · rename_i hc0
    have h1 : c.val = 1 := by omega
    rw [h1]; rfl

theorem kv_layOf (p : Params) (per : Per) (half : Bool) :
    layOf p per half = p.kLayout ∨ layOf p per half = p.vLayout := by
  unfold layOf; split <;> simp

open TraceScan TraceSched in
/-- **The row source of every loader row copy** (`KvSrcAt`): a row copy whose key row is the
request's reads 16 bytes of that K or V row at the CTA's KV head and the copy's column. -/
theorem kvSrcAt (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : ∀ b, Follows L S (.loader b) (ldColl p L X) (ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) : KvSrcAt p L X := by
  intro g k b d per half i c pc s t hg hr hσ hs he hT hkey
  have hI := Local.inputWords hp hX
  have hU : UsedK p X := fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hub : ∀ f, Kind.copy s ≠ .ub f := fun f h => by cases h
  have hnub : ls_NoUb X g k := fun j hj e' he' => Thread.not_last hX he' (by omega)
  have hF : LFits p L g d (shc X g k) (vtc X g k) (cmc X g k) :=
    linv hp hX hI hU (hS b) hg hr k d hk.le hσ hk (hrb g hg k)
  have hb : (bc d.site).isSome = true := by rw [hs]; cases per <;> rfl
  have hper : perOf d.site = some per := by rw [hs]; rfl
  have hib : inBlk d.site ≤ 1 := by rw [hs]; cases half <;> simp [inBlk]
  have hpk := ls_kv_cmc hp hX hg hk.le hσ hnub (by rw [hs]; rfl)
  rw [hpk] at hkey ⊢
  obtain ⟨-, hns⟩ := kv_blk_ns hp hF hb
  generalize cmc X g k = nc at hF hkey hns ⊢
  obtain ⟨hn24, hbt⟩ := kv_tn hp hT
  have hkl := (hp.lengths t.batch hbt).2.2
  have hi := i.isLt
  have hc := c.isLt
  have hl8 : g % L.block / 8 % 8 < 8 := Nat.mod_lt _ (by decide)
  have hkey' : 128 * (t.n - 1 - nc / 2) + 8 * i.val + g % L.block / 8 % 8 <
      p.kLength t.batch := by
    unfold Iface.Tile.key kvRow at hkey; omega
  -- the copy's size
  obtain ⟨t0, ins, o, hat, hin, hcd, hf⟩ := Thread.fires hp hX he hub hσ
  have hev := Loader.shape hp hin hat hcd hf
  have hlen := kv_len_inv (X := X) (g := g) (b := b) k d hk.le hσ (by rw [hs]; rfl)
  rw [kv_curPer hper] at hlen
  have hgt := kv_len_gt hp hg hT hF hb hper hib hlen i hkey'
  -- the received words
  obtain ⟨j, d3, hjl, hd3, ⟨per3, hv3, hs3⟩, hjs, hx0, hx1⟩ :=
    kv_rcv_ex hp hX htr hS hrb hg hr k d hk.le hσ per half i c hs
  rcases d with ⟨site, v, kk⟩
  simp only at hs
  subst hs
  have hsz := kv_cp_size16 hat hcd hf rfl hgt
  simp only [Ev] at hev
  rcases hev with ⟨n, hk'⟩ | ⟨f, hk'⟩
  swap; · cases hk'
  simp only [Kind.copy.injEq] at hk'
  subst hk'
  refine ⟨hsz, ?_⟩
  -- the source lane's words
  obtain ⟨hsl, hsc, hsw, hs8, hs3'⟩ := kv_src_lane hp hg i
  have hrh : Role.ofWarp (Thread.warp L (kvSrc L g i)) = .loader b := by rw [hsw]; exact hr
  have hTh : Thread.tileMap p L (kvSrc L g i / L.block) = some t := by rw [hsc]; exact hT
  have hF3 : LFits p L (kvSrc L g i) d3 (shc X (kvSrc L g i) j) (vtc X (kvSrc L g i) j)
      (cmc X (kvSrc L g i) j) :=
    linv hp hX hI hU (hS b) hsl hrh j d3 hjl.le hd3 hjl (hrb _ hsl j)
  have hb3 : (bc d3.site).isSome = true := by rw [hs3]; cases per3 <;> rfl
  have hper3 : perOf d3.site = some per3 := by rw [hs3]; rfl
  have hib3 : inBlk d3.site ≤ 1 := by rw [hs3]; cases hv3 <;> simp [inBlk]
  obtain ⟨-, hns3⟩ := kv_blk_ns hp hF3 hb3
  rw [hsc, hs3] at hns3
  simp only [pktSh] at hns3 hns
  have hnc3 : cmc X (kvSrc L g i) j = nc := by omega
  rw [hnc3] at hF3
  have hE3 := kv_ex hp hX (hS b) hsl hrh (hrb _ hsl) hTh j d3 hjl.le hd3 hjl
  have hh8 : i.val / 8 < 2 := by omega
  obtain ⟨-, hrv⟩ := kv_row0 hp hsl hTh hF3 hb3 hper3 hib3 ⟨i.val / 8, hh8⟩
  have hrow : (row0 p L (kvSrc L g i) d3.v per3 ⟨i.val / 8, hh8⟩).toNat =
      t.key (nc / 2) (kvRow L g i) := by
    rw [hrv]
    unfold kvLane Iface.Tile.key kvRow
    dsimp only
    omega
  have hrin : RIn p L (kvSrc L g i) t d3.v per3 ⟨i.val / 8, hh8⟩ := by
    unfold RIn; rw [hrow]; exact hkey
  obtain ⟨hl0, hl1⟩ := hE3.row per3 hv3 ⟨i.val / 8, hh8⟩ (by rw [hs3]; rfl) hrin
  -- the row address
  obtain ⟨hsu3, -, -⟩ := kv_blkF hp hsl hTh hF3 hb3
  have hH := kv_head_tile hp hsl hTh hsu3
  have hpgok := kv_pgW_ok (g := kvSrc L g i) hp hTh hrin
  have hr32 := kv_row32 (p := p) (L := L) (g := kvSrc L g i) d3.v per3 ⟨i.val / 8, hh8⟩
  have hrwv : RowV (rwV (row0 p L (kvSrc L g i) d3.v per3 ⟨i.val / 8, hh8⟩)) :=
    kv_row_rem _ hr32
  have hA := kv_ad_val hp hH per3 hv3 hpgok hrwv
  have hpar := kv_nc_par hF3 hb3 hper3 hib3
  rw [hs3] at hpar
  have hlay : layOf p per3 hv3 = if nc % 2 = 0 then p.kLayout else p.vLayout := by
    unfold layOf; rw [hpar]; cases per3 <;> cases hv3 <;> simp [pk, inBlk]
  have hpg : (pgW p L (kvSrc L g i) t d3.v per3 ⟨i.val / 8, hh8⟩).toNat =
      p.page t.batch (t.key (nc / 2) (kvRow L g i) / 16) := by
    obtain ⟨-, h2⟩ := (hp.pageTable t.batch hbt).2 (t.key (nc / 2) (kvRow L g i) / 16)
      (by omega)
    unfold pgW
    rw [hrow, BitVec.toNat_ofNat]
    omega
  have hrw : (rwV (row0 p L (kvSrc L g i) d3.v per3 ⟨i.val / 8, hh8⟩)).toNat =
      t.key (nc / 2) (kvRow L g i) % 16 := by
    rw [kv_rwV_val hr32, hrow]
  have hroom := kv_row_room hp (kv_layOf p per3 hv3) hpgok.1 hH.1 hrwv
  have hpair := kv_or_halves (x0 := v.x0) (x1 := v.x1)
    (adW p L (kvSrc L g i) t d3.v per3 hv3 ⟨i.val / 8, hh8⟩).isLt
    ((congrArg BitVec.toNat hx0).trans hl0) ((congrArg BitVec.toNat hx1).trans hl1)
  have hoff := kv_off (g := g) hp per half
  have hco := kv_cpOff c
  rw [hA] at hpair
  rw [hpg, hrw] at hpair hroom
  rw [hlay] at hpair hroom
  simp only [CacheLayout.loc, globalLoc, Loc.mk.injEq, true_and]
  rw [BitVec.toNat_add, hco]
  generalize (if per = Per.warm ∧ half = true then and64 (zext (shl (tidW L g) 4)) 112
    else wideU2 (andi (shl (tidW L g) 3) 56)) = off at hoff ⊢
  simp only [add64, r64, kv_tr64, BitVec.toNat_add, hpair, hoff]
  unfold kvCol
  omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd

-- END kv12

-- BEGIN ldrest: the loader warps' schedule-free fields

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.NextLag PTX.Kernels.TmlFa4Fwd.Proof.Time

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## The loader warps' schedule-free fields (`NextLag.WarpSchedRest`) -/

section RestLd

/-- A loader event that blocks unready is the register request at `setmax`. -/
private theorem lr_blk_setmax {g w : Nat} {d : Loader.D} {e : Event} (hE : Loader.Ev p L g w d e)
    (hb : e.kind.resume = .blocking false) : d.site = .setmax := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp [Kind.resume] at hb
  case setMaxReg inc n t => exact TraceLoader.setmax_site hE rfl
  all_goals
    rcases d with ⟨site, v, kk⟩
    cases site
    case word sk => cases sk <;> simp [Loader.Ev] at hE
    all_goals simp [Loader.Ev] at hE

/-- A loader lane's machine stops only at an event that does not block. -/
private theorem lr_stop_kind (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {b : Bool} {g k : Nat} (hg : g < L.threads) (hG : RoleGrp L (.loader b) g)
    {σ : (ctl p L g).D} {e : Event} (hσ : Frame.stateAt (ctl p L) X g k = some (some σ))
    (he : X.get (g, k) = some e) (hue : ∀ f, e.kind ≠ .ub f)
    (hn : (ctl p L g).next σ e = none) : e.kind.resume ≠ .blocking false := by
  rcases σ with s | ⟨i, d⟩
  · have hE := start_ev hp hX he hue hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    have hn' : Startup.succ L g s e = none :=
      Option.map_eq_none_iff.mp ((br_next_inl (R := roleCtl p L)).mp hn)
    obtain ⟨site, x1, x2, x3⟩ := s
    obtain ⟨pc, kd⟩ := e
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; simp [Kind.resume]) | omega
    | elect j =>
      rcases hE with ⟨inst, ld, -, h⟩ | ⟨x, h⟩
      · simp only at h; subst h; simp [Kind.resume]
      · exact absurd h (hue x)
    | init n => simp [Startup.succ] at hn'; split at hn' <;> simp at hn'
    | fence => simp [Startup.succ] at hn'
    | bar => simp [Startup.succ] at hn'
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hG] at hi
    subst hi
    obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := fires hp hX he hue hσ
    have hE : Loader.Ev p L g (Loader.wOf b) d e := Loader.shape hp hin hat hc hf
    have hn' : Loader.succ p L g (Loader.wOf b) d e = none :=
      Option.map_eq_none_iff.mp ((br_next_inr (R := roleCtl p L)).mp hn)
    intro hb
    have hs := lr_blk_setmax hE hb
    rcases d with ⟨site, v, kk⟩
    simp only at hs
    subst hs
    simp [Loader.succ] at hn'

/-- **`WarpSchedRest.stop` of a loader warp.** -/
theorem lr_stop (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {b : Bool} {g : Nat}
    (hg : g < L.threads) (hG : RoleGrp L (.loader b) g) (hpd : Frame.Pending L X g) :
    Frame.stateAt (ctl p L) X g (X.tr g).length ≠ none := by
  have hX := hmax.1
  intro hσ
  obtain ⟨t, hrun⟩ := Frame.run_some hX hub hpd
  obtain ⟨t1, f, hl, hout⟩ := Frame.end_dead (ctlSound hp) hg hrun hσ
  have hlen : 0 < (X.tr g).length := by
    rcases Nat.eq_zero_or_pos (X.tr g).length with h0 | h0
    · rw [h0, Frame.stateAt_zero] at hσ; cases hσ
    · exact h0
  obtain ⟨e, he⟩ := get_of_lt (X := X) (g := g) (show (X.tr g).length - 1 < (X.tr g).length by
    omega)
  have hue := Time.noUb_get hub he
  obtain ⟨σ, hσ0⟩ := followed hp hX htr he hue
  have hn : (ctl p L g).next σ e = none := by
    have h := Frame.stateAt_succ (C := ctl p L) (X := X) (g := g) he
    rw [show (X.tr g).length - 1 + 1 = (X.tr g).length by omega, hσ, hσ0] at h
    exact h.symm
  have hk := lr_stop_kind hp hX hg hG hσ0 he hue hn
  refine no_ub_reach hmax hg (Step.Released.of_get fun q hq => ?_) hrun hl hout
  rw [he] at hq
  cases hq
  exact hk

/-- A warp-collective template fires a warp collective of its static part. -/
private theorem lr_fire {pc : Nat} {m : Tmpl} {s : CollShape} (h : tmplShape m = some s) :
    ∃ e o, Fires pc m e o ∧ kindShape e.kind = some s ∧ isWarpColl e = true := by
  cases m <;> simp only [tmplShape, reduceCtorEq, Option.some.injEq] at h <;> subst h
  case shfl md a b c k => exact ⟨⟨pc, .shfl md a b c (.pred false) false⟩, _, ⟨_, _, rfl, rfl⟩,
    rfl, rfl⟩
  case elect mask k => exact ⟨⟨pc, .elect mask 0 0⟩, _, ⟨_, _, rfl, rfl⟩, rfl, rfl⟩
  case warpBar mask t => exact ⟨⟨pc, .warpBar mask 0⟩, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩
  case vote mask a k => exact ⟨⟨pc, .vote mask a 0⟩, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩

/-- A loader event that is a warp collective is at a collective site, with a full mask. -/
private theorem lr_ev_coll {g w : Nat} {d : Loader.D} {e : Event} (hev : Loader.Ev p L g w d e)
    (hw : isWarpColl e = true) :
    wl_cs d.site = true ∧ ∀ s, kindShape e.kind = some s → s.Full := by
  obtain ⟨pc, kd⟩ := e
  rcases d with ⟨site, v, kk⟩
  cases site <;> (try cases ‹Epilogue.Scan›) <;> simp only [Loader.Ev] at hev <;>
    cases kd <;> simp_all [isWarpColl, kindShape, CollShape.Full, wl_cs]

/-- **`WarpSchedRest.tmpl` of a loader warp.** -/
theorem lr_tmpl (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {b : Bool}
    {g : Nat} (hg : g < L.threads) (hG : RoleGrp L (.loader b) g) {σ : (ctl p L g).D}
    {t : TState} {ins : Instr}
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hat : (ctl p L g).AtD σ t) (hin : (ctl p L g).inv σ)
    (hc : kernel.code[(ctl p L g).pc σ]? = some ins)
    (hs : (tmplShape (eventTmpl Assumptions.all L g t ins.op)).isSome = true) :
    ldC p L g σ = true ∧
      ∀ s, tmplShape (eventTmpl Assumptions.all L g t ins.op) = some s → s.Full := by
  obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨e, o, hfi, hk, hw⟩ := lr_fire (pc := (ctl p L g).pc σ) hs'
  rw [hs']
  rcases σ with s0 | ⟨i, d⟩
  · have hE : Startup.Ev L g s0 e := Startup.shape hp hat hc hfi
    have hx := inl_exit (R := roleCtl p L) hσ
    have hei := no_ei hp hX hg (TraceScanLd.lw_warp_ne0 hG) hσ
    obtain ⟨site, x1, x2, x3⟩ := s0
    obtain ⟨pc, kd⟩ := e
    cases site with
    | sh j =>
      refine ⟨rfl, fun s' h' => ?_⟩
      cases h'
      rcases j with ⟨_ | _ | _ | j, hj⟩
      all_goals first
        | omega
        | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h
           simp only [kindShape, Option.some.injEq] at hk; subst hk; trivial)
    | elect j => cases hei
    | init n => cases hei
    | fence => have h : kd = .fenceMbarInit := hE; subst h; cases hw
    | bar => have h : kd = .bar 0 none .sync := hE; subst h; cases hw
    | enter r => simp [exit] at hx
  · have hi := no_stub hp hX hg hσ
    rw [hG] at hi
    subst hi
    have hev : Loader.Ev p L g (Loader.wOf b) d e := Loader.shape hp hin hat hc hfi
    obtain ⟨hcoll, hfull⟩ := lr_ev_coll hev hw
    exact ⟨hcoll, fun s' h' => by cases h'; exact hfull _ hk⟩

/-! ### The code at the loader's collective sites -/

/-- A shuffle, a ballot or a full-warp election instruction. -/
@[expose] def lr_collIns (ins : Instr) : Bool := ge_collIns ins || wm_isElect ins

/-- The pcs of a packet's page-row shuffles. -/
@[expose] def lr_xlPcN (k i : Nat) : Nat := Loader.xlPc k ⟨i % 16, Nat.mod_lt _ (by decide)⟩

/-- The pcs of the loader's collective sites (the startup's three shuffles included). -/
@[expose] def lr_pcs : List Nat :=
  [25, 34, 35, 187, 247, 1751, 1807, 206, 210, 214, 218, 222, 268, 271, 274, 277, 280, 1771,
    1774, 1777, 1780, 1783, 1828, 1831, 1834, 1837, 1840, 226, 283, 1786, 1843, 297, 1855, 304,
    1860, 308, 1861, 682, 687, 694, 707, 712, 720, 733, 738, 746, 759, 765, 772, 1149, 1154,
    1164, 1178, 1183, 1192, 1364, 1370, 1377, 1896] ++
  (List.range 6).flatMap fun k => (List.range 16).flatMap fun i => [lr_xlPcN k i, lr_xlPcN k i + 1]

private theorem lr_pcsCode : lr_pcs.all (fun pc => match kernel.code[pc]? with
    | some ins => lr_collIns ins
    | none => false) = true := by kernel_rfl

private theorem lr_code {pc : Nat} (hm : pc ∈ lr_pcs) {ins : Instr}
    (hc : kernel.code[pc]? = some ins) : lr_collIns ins = true := by
  have h := List.all_eq_true.mp lr_pcsCode pc hm
  rw [hc] at h
  exact h

private theorem lr_collIns_tmpl {A : List Assumption} {g : Nat} {t : TState} {ins : Instr}
    (h : lr_collIns ins = true) :
    (∃ s, tmplShape (eventTmpl A L g t ins.op) = some s) ∨
      ∃ f, eventTmpl A L g t ins.op = .ub f := by
  unfold lr_collIns at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨gd, op⟩ := ins
    cases op <;> simp only [ge_collIns, Bool.false_eq_true] at h
    rename_i w
    simp only [eventTmpl, warpTmpl]
    split
    case h_1 =>
      unfold shflTmpl
      split
      · split_ifs <;> simp [tmplShape]
      all_goals simp
    case h_2 =>
      unfold voteTmpl
      split
      · split_ifs <;> simp [tmplShape]
      all_goals simp
    all_goals first | exact .inr ⟨_, rfl⟩ | (exfalso; simp_all)
  · refine .inl ⟨.elect 4294967295, ?_⟩
    have hl : laneOf L g < 32 := by unfold laneOf; omega
    have hm : electMember 4294967295 (laneOf L g) := full_member hl
    unfold wm_isElect at h
    split at h
    · rename_i gd d0 d x
      simp only [beq_iff_eq] at h
      subst h
      simp [eventTmpl, warpTmpl, WarpInstr.rule, electTmpl, readBits, tmplShape]
      have ht : (truncBits 32 (18446744073709551615#64)).toNat = 4294967295 := by decide
      simp only [pure, Except.pure, ht, hm, ↓reduceIte]
    · cases h

/-! ### The pc of a loader lane's `n`-th collective -/

section Pos
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScanLd (lw_G lw_Eb lw_Eb_succ lw_su)

/-- The table index of packet `q`'s period and half. -/
@[expose] def lr_k (p : Params) (L : Launch) (c q : Nat) : Nat :=
  if q < 2 then q
  else if q < 2 + 2 * TraceScanLd.w0 (lw_su p L c).r28 then 2 + q % 2 else 4 + q % 2

/-- The Bias group of the `u`-th election after packet `q`. -/
@[expose] def lr_t (q u : Nat) : Nat :=
  if q = 0 then u / 3 else if q % 2 = 0 then 4 + u / 3 else 6

/-- The pcs of the tile's packets from packet `q`, `m` packets left, then `tail`. -/
@[expose] def lr_body (p : Params) (L : Launch) (b : Bool) (c : Nat) (tail : Nat → Nat) :
    Nat → Nat → Nat → Nat
  | 0, _, o => tail o
  | m + 1, q, o =>
    if o < 32 then lr_xlPcN (lr_k p L c q) (o / 2) + o % 2
    else if o - 32 < lw_G p L b c q then
      Loader.tePc ⟨lr_t q (o - 32) % 7, Nat.mod_lt _ (by decide)⟩
        ⟨(o - 32) % 3, Nat.mod_lt _ (by decide)⟩
    else lr_body p L b c tail m (q + 1) (o - 32 - lw_G p L b c q)

/-- The loader pc of an output-warp scan site. -/
@[expose] def lr_scanPc : Epilogue.Site → Nat
  | .down k => (Loader.Site.down k).pc
  | .up k j => (Loader.Site.up k j).pc
  | .total k => (Loader.Site.total k).pc
  | .vote l => (Loader.Site.vote l).pc
  | .pre l => (Loader.Site.pre l).pc
  | .tiles l => (Loader.Site.tiles l).pc
  | _ => 0

/-- After the packets: the second pass, then the drain's election. -/
@[expose] def lr_tail (p : Params) (c o : Nat) : Nat :=
  if o < TraceScan.passLen p c true then lr_scanPc (ge_scanSite p c true o)
  else Loader.Site.de.pc

/-- **The pc of a loader lane's collective** with `n` collectives before it. -/
@[expose] def lr_pcOf (p : Params) (L : Launch) (b : Bool) (c n : Nat) : Nat :=
  if h : n < 3 then (Startup.Site.sh ⟨n, h⟩).pc
  else if n < 3 + TraceScan.passLen p c false then
    lr_scanPc (ge_scanSite p c false (n - 3))
  else if TraceScan.picks p c = true then
    lr_body p L b c (lr_tail p c) (TraceScanLd.ldPk p L (c * L.block)) 0
      (n - (3 + TraceScan.passLen p c false))
  else Loader.Site.de.pc

/-- **A loader lane's collectives in all.** -/
@[expose] def lr_tot (p : Params) (L : Launch) (b : Bool) (c : Nat) : Nat :=
  (if TraceScan.picks p c = true then
    3 + TraceScan.passLen p c false + 32 * TraceScanLd.ldPk p L (c * L.block) +
      lw_Eb p L b c (TraceScanLd.ldPk p L (c * L.block)) + TraceScan.passLen p c true
  else 3 + TraceScan.passLen p c false) + (if b then 0 else 1)

private theorem lr_ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem lr_ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem lr_body_skip {b : Bool} {c : Nat} {tail : Nat → Nat} :
    ∀ n m o, lr_body p L b c tail (n + m) 0 (32 * n + lw_Eb p L b c n + o) =
      lr_body p L b c tail m n o
  | 0, m, o => by simp [lw_Eb]
  | n + 1, m, o => by
    have ih := lr_body_skip (b := b) (c := c) (tail := tail) n (m + 1)
      (32 + lw_G p L b c n + o)
    rw [show n + (m + 1) = n + 1 + m by omega,
      show 32 * n + lw_Eb p L b c n + (32 + lw_G p L b c n + o) =
        32 * (n + 1) + lw_Eb p L b c (n + 1) + o by rw [lw_Eb_succ]; omega] at ih
    rw [ih]
    simp only [lr_body]
    rw [lr_ite_f (by omega), lr_ite_f (by omega)]
    congr 1
    omega

private theorem lr_body_sh {b : Bool} {c : Nat} {tail : Nat → Nat} {n m s : Nat}
    (hs : s < 32) :
    lr_body p L b c tail (n + (m + 1)) 0 (32 * n + lw_Eb p L b c n + s) =
      lr_xlPcN (lr_k p L c n) (s / 2) + s % 2 := by
  rw [lr_body_skip]
  simp only [lr_body, hs, ↓reduceIte]

private theorem lr_body_el {b : Bool} {c : Nat} {tail : Nat → Nat} {n m u : Nat}
    (hu : u < lw_G p L b c n) :
    lr_body p L b c tail (n + (m + 1)) 0 (32 * n + lw_Eb p L b c n + (32 + u)) =
      Loader.tePc ⟨lr_t n u % 7, Nat.mod_lt _ (by decide)⟩ ⟨u % 3, Nat.mod_lt _ (by decide)⟩ := by
  rw [lr_body_skip]
  simp only [lr_body, show ¬ (32 + u < 32) by omega, show 32 + u - 32 = u by omega, hu,
    ↓reduceIte]

private theorem lr_body_tail {b : Bool} {c : Nat} {tail : Nat → Nat} {n o : Nat} :
    lr_body p L b c tail n 0 (32 * n + lw_Eb p L b c n + o) = tail o := by
  have := lr_body_skip (p := p) (L := L) (b := b) (c := c) (tail := tail) n 0 o
  rw [Nat.add_zero] at this
  rw [this]; rfl

private theorem lr_scan_eq {c : Nat} {k : Epilogue.Scan} {r : Nat}
    (h : TraceScan.ScanRound p c k r) : ge_scanSite.ge_scan k.late r = k := by
  obtain ⟨-, hr⟩ := h
  cases k <;> by_cases h0 : r = 0 <;> simp_all [ge_scanSite.ge_scan, Epilogue.Scan.late]

/-- **The position of a collective site** of a state holding the reference values: in pass
`late`, at offset `o` of the pass, at the site `ge_scanSite`. -/
private theorem lr_coll_pos (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat}
    (hF : TraceScan.Fits p L g d ns nv) (hc : Out.coll d.site = true) :
    ∃ late n0 v0 o, TraceScan.PassStart p (g / L.block) late n0 v0 ∧ ns + nv = n0 + v0 + o ∧
      o < TraceScan.passLen p (g / L.block) late ∧
      d.site = ge_scanSite p (g / L.block) late o := by
  have round : ∀ {k : Epilogue.Scan} {r j : Nat}, TraceScan.ScanRound p (g / L.block) k r →
      j < 7 → 7 * r + j < 7 * (TraceScan.endR p (g / L.block) k.late + 1) ∧
        7 * r + j < TraceScan.passLen p (g / L.block) k.late := by
    intro k r j hR hj
    have h1 := hR.1.le_end (TraceScan.end_endR hp (c := g / L.block) (late := k.late))
    have h2 := NextLag.pl_reached hp hR.1
    omega
  cases hs : d.site <;> simp only [Out.coll, hs, Epilogue.Site.shfl, Epilogue.Site.ballot,
    Bool.false_eq_true, Bool.or_false, Bool.false_or] at hc <;>
    simp only [TraceScan.Fits, hs] at hF
  case down k =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨hlt, hpl⟩ := round (j := 0) hR (by omega)
    refine ⟨k.late, n0, v0, 7 * r + 0, hP, by omega, hpl, ?_⟩
    unfold ge_scanSite
    simp only [hlt, ↓reduceIte, show (7 * r + 0) % 7 = 0 by omega,
      show (7 * r + 0) / 7 = r by omega, lr_scan_eq hR]
  case up k j =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨hlt, hpl⟩ := round (j := 1 + j.val) hR (by omega)
    refine ⟨k.late, n0, v0, 7 * r + (1 + j.val), hP, by omega, hpl, ?_⟩
    unfold ge_scanSite
    have hm : (7 * r + (1 + j.val)) % 7 = 1 + j.val := by omega
    simp only [hlt, ↓reduceIte, hm, show 1 + j.val ≠ 0 by omega, show 1 + j.val < 6 by omega,
      dite_true, show (7 * r + (1 + j.val)) / 7 = r by omega, lr_scan_eq hR,
      Epilogue.Site.up.injEq, true_and]
    ext; simp
  case total k =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨hlt, hpl⟩ := round (j := 6) hR (by omega)
    refine ⟨k.late, n0, v0, 7 * r + 6, hP, by omega, hpl, ?_⟩
    unfold ge_scanSite
    simp only [hlt, ↓reduceIte, show (7 * r + 6) % 7 = 6 by omega, show (6 : Nat) ≠ 0 by omega,
      show ¬ (6 : Nat) < 6 by omega, dite_false, show (7 * r + 6) / 7 = r by omega,
      lr_scan_eq hR]
  case vote late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -⟩ := hF
    obtain rfl := (TraceScan.endR_eq hp hE.1).symm
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    refine ⟨late, n0, v0, 7 * (TraceScan.endR p (g / L.block) late + 1), hP, by omega,
      by omega, ?_⟩
    unfold ge_scanSite
    simp
  case pre late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, hb⟩ := hF
    obtain rfl := (TraceScan.endR_eq hp hE.1).symm
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at hb
    have hs1 := TraceScan.selN_pos (TraceScan.balv p (g / L.block) late
      (TraceScan.endR p (g / L.block) late))
    refine ⟨late, n0, v0, 7 * (TraceScan.endR p (g / L.block) late + 1) + 1, hP, by omega,
      by omega, ?_⟩
    unfold ge_scanSite
    simp [hb]
  case tiles late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, -⟩ := hF
    obtain rfl := (TraceScan.endR_eq hp hE.1).symm
    have hl := NextLag.pl_vote hp hE.1 hE.2.2.2.2
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at h1
    have hs1 := TraceScan.selN_pos (TraceScan.balv p (g / L.block) late
      (TraceScan.endR p (g / L.block) late))
    refine ⟨late, n0, v0, 7 * (TraceScan.endR p (g / L.block) late + 1) +
      TraceScan.selN (TraceScan.balv p (g / L.block) late (TraceScan.endR p (g / L.block) late)),
      hP, by omega, by omega, ?_⟩
    unfold ge_scanSite
    unfold TraceScan.selN at hs1 ⊢
    split_ifs at hs1 ⊢ <;> simp_all

private theorem lr_lateE (c : Nat) (late : Bool) (o : Nat) :
    TraceScanLd.lateE (ge_scanSite p c late o) = late := by
  cases late <;> unfold ge_scanSite ge_scanSite.ge_scan <;> split_ifs <;>
    simp_all [TraceScanLd.lateE, Epilogue.Scan.late]

/-- A loader scan collective site's pc is its output-warp site's. -/
private theorem lr_scan_pc {s : Loader.Site} (hs : wl_scanS s = true) (hC : wl_cs s = true)
    (l : Bool) :
    (TraceScanLd.ScanSite s ∨ s = .tiles false ∨ s = .tiles true) ∧
      Out.coll (TraceScanLd.siteE l s) = true ∧ s.pc = lr_scanPc (TraceScanLd.siteE l s) := by
  cases s <;> simp only [wl_scanS, wl_cs, Bool.false_eq_true] at hs hC <;>
    simp [TraceScanLd.ScanSite, Out.coll, TraceScanLd.siteE, lr_scanPc, Epilogue.Site.shfl,
      Epilogue.Site.ballot]

/-- **The pc and the count at a loader scan collective.** -/
private theorem lr_pos_scan (hp : Pre p L m) {g : Nat} {d : Loader.D} {ns nv nc x : Nat}
    {b : Bool} (hs : wl_scanS d.site = true) (hC : wl_cs d.site = true)
    (hF : TraceScanLd.LFits p L g d ns nv nc)
    (hO : TraceScanLd.lw_Ok p L b (g / L.block) d.site x nc) :
    d.site.pc = lr_pcOf p L b (g / L.block) (ns + nv + x) ∧ 3 ≤ ns + nv + x ∧
      ns + nv + x < lr_tot p L b (g / L.block) := by
  have hb0 : 0 < L.block := by rw [hp.block]; omega
  obtain ⟨hsc, hcoll, hpc⟩ := lr_scan_pc hs hC (decide (d.v.qp = Arith32.i32 0))
  obtain ⟨h0, hbs, hlate⟩ := TraceScanLd.scan_off hsc
  obtain ⟨hle, hFit, hnc, -, -⟩ := (TraceScanLd.lfits_off h0 hbs).mp hF
  obtain ⟨late, n0, v0, o, hP, hn, ho, hsite⟩ := lr_coll_pos hp hFit hcoll
  obtain ⟨hpt, hfin⟩ := TraceScanLd.lw_pt_scan hsc
  have hx := hO.1 hfin
  rw [TraceScanLd.lw_E_pt hpt] at hx
  have hl : TraceScanLd.lateS d = late := by rw [hlate, hsite, lr_lateE]
  rw [hl] at hnc
  have hpc' : d.site.pc = lr_scanPc (ge_scanSite p (g / L.block) late o) := by
    rw [hpc, ← hsite]; rfl
  rw [hpc']
  have htot : 3 + TraceScan.passLen p (g / L.block) false ≤ lr_tot p L b (g / L.block) := by
    unfold lr_tot; split_ifs <;> omega
  cases late
  · obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP
    simp only [Bool.false_eq_true, ↓reduceIte] at hnc ho
    subst hnc
    simp only [lw_Eb] at hx
    subst hx
    refine ⟨?_, by omega, by omega⟩
    unfold lr_pcOf
    rw [dite_eq_right_of_eq_false (eq_false (by omega)), lr_ite_t (by omega)]
    congr 2
    omega
  · simp only [↓reduceIte] at hnc ho
    have hpos2 := NextLag.pl_start2 hp hP
    have hk := (TraceScan.passStart_pos hp hP).2 rfl
    rw [hnc] at hx hle hn
    have hM := TraceScanLd.lw_ldPk (p := p) (L := L) (g := g) hb0
    refine ⟨?_, by omega, ?_⟩
    · unfold lr_pcOf
      rw [dite_eq_right_of_eq_false (eq_false (by omega)), lr_ite_f (by omega), lr_ite_t hk, hM,
        show ns + nv + x - (3 + TraceScan.passLen p (g / L.block) false) =
          32 * TraceScanLd.ldPk p L g + lw_Eb p L b (g / L.block) (TraceScanLd.ldPk p L g) + o
          by omega, lr_body_tail]
      unfold lr_tail
      rw [lr_ite_t ho]
    · unfold lr_tot
      rw [lr_ite_t hk, hM]
      split_ifs <;> omega

private theorem lr_Eb_mono {b : Bool} {c : Nat} :
    ∀ {q q' : Nat}, q ≤ q' → lw_Eb p L b c q ≤ lw_Eb p L b c q'
  | q, 0, h => by rw [show q = 0 by omega]
  | q, q' + 1, h => by
    rcases Nat.lt_or_ge q (q' + 1) with h1 | h1
    · have := lr_Eb_mono (b := b) (c := c) (q := q) (q' := q') (by omega)
      rw [lw_Eb_succ]; omega
    · rw [show q = q' + 1 by omega]

/-- The packet before the tile's last. -/
private theorem lr_Eb_lt {b : Bool} {c q M u : Nat} (hq : q < M) (hu : u ≤ 32 + lw_G p L b c q) :
    32 * q + lw_Eb p L b c q + u ≤ 32 * M + lw_Eb p L b c M := by
  have := lr_Eb_mono (p := p) (L := L) (b := b) (c := c) (show q + 1 ≤ M by omega)
  rw [lw_Eb_succ] at this
  omega

private theorem lr_k_eq {c nc : Nat} {s : Loader.Site} {per : Loader.Per} {vv : Bool}
    {j : Fin 16} {v : Loader.V} (hsj : s = .xl per vv j ∨ s = .xh per vv j)
    (h28 : v.su.r28 = (lw_su p L c).r28)
    (hR : TraceScanLd.RoundsB (TraceScanLd.bc s) (TraceScanLd.inBlk s) v nc) :
    Loader.pk per vv = lr_k p L c nc := by
  have hR' : TraceScanLd.RoundsB (TraceScanLd.bc (.xl per vv j))
      (TraceScanLd.inBlk (.xl per vv j)) v nc := by
    rcases hsj with rfl | rfl <;> exact hR
  clear hR hsj
  unfold lr_k
  rw [← h28]
  cases per <;> cases vv <;>
    simp only [TraceScanLd.bc, TraceScanLd.inBlk, TraceScanLd.RoundsB, Bool.false_eq_true,
      ↓reduceIte] at hR' <;> simp only [Loader.pk]
  · rw [lr_ite_t (by omega)]; omega
  · rw [lr_ite_t (by omega)]; omega
  all_goals first
    | (obtain ⟨r, -, h2, h3, h4⟩ := hR'
       have h5 := TraceScanLd.w0_of (b := v.su.r28) h2
       generalize TraceScanLd.w0 v.su.r28 = W0 at *
       generalize TraceScanLd.wRn v.su.r28 = W at *
       subst h5 h4
       rw [lr_ite_f (by omega), lr_ite_t (by omega)]; omega)
    | (obtain ⟨r, -, h3, h4, h5⟩ := hR'
       generalize TraceScanLd.w0 v.su.r28 = W0 at *
       generalize TraceScanLd.wRn v.su.r28 = W at *
       subst h5
       rw [lr_ite_f (by omega), lr_ite_f (by omega)]; omega)

/-- **The pc and the count at a page-row shuffle.** -/
private theorem lr_pos_xl (hp : Pre p L m) {g : Nat} {d : Loader.D} {ns nv nc x : Nat}
    {b : Bool} {per : Loader.Per} {vv : Bool} {j : Fin 16}
    (hsj : d.site = .xl per vv j ∨ d.site = .xh per vv j)
    (hF : TraceScanLd.LFits p L g d ns nv nc)
    (hO : TraceScanLd.lw_Ok p L b (g / L.block) d.site x nc) :
    d.site.pc = lr_pcOf p L b (g / L.block) (ns + nv + x) ∧ 3 ≤ ns + nv + x ∧
      ns + nv + x < lr_tot p L b (g / L.block) := by
  have hb0 : 0 < L.block := by rw [hp.block]; omega
  have hb : (TraceScanLd.bc d.site).isSome = true := by
    rcases hsj with h | h <;> rw [h] <;> cases per <;> rfl
  obtain ⟨hpos, hpk⟩ := TraceScanLd.lw_blk_pos hp hb hF
  obtain ⟨-, -, f3, ⟨-, f4⟩, -, -⟩ := (TraceScanLd.lfits_blk hb).mp hF
  have hpk' := TraceScanLd.ldPk_of (p := p) (L := L) f3
  have hlt := TraceScanLd.nc_lt f4
    (by rcases hsj with h | h <;> rw [h] <;> cases per <;> simp [TraceScanLd.bc])
    (by rcases hsj with h | h <;> rw [h] <;> cases vv <;> simp [TraceScanLd.inBlk])
  rw [hpk'] at hlt
  have hpt : TraceScanLd.lw_pt d.site = true := by rcases hsj with h | h <;> rw [h] <;> rfl
  have hx := hO.1 (by rcases hsj with h | h <;> rw [h] <;> rfl)
  rw [TraceScanLd.lw_E_pt hpt] at hx
  have h28 : d.v.su.r28 = (lw_su p L (g / L.block)).r28 := by
    rw [f3]; exact (TraceScanLd.lw_su_eq hb0).1.symm
  have hk := lr_k_eq hsj h28 f4
  have hj := j.isLt
  have hsh : TraceScanLd.pktSh d.site < 32 ∧ d.site.pc =
      lr_xlPcN (Loader.pk per vv) (TraceScanLd.pktSh d.site / 2) +
        TraceScanLd.pktSh d.site % 2 := by
    have hfin : (⟨(2 * j.val) / 2 % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = j :=
      Fin.ext (by simp only; omega)
    have hfin' : (⟨(2 * j.val + 1) / 2 % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = j :=
      Fin.ext (by simp only; omega)
    rcases hsj with h | h <;> rw [h] <;> simp only [TraceScanLd.pktSh, Loader.Site.pc, lr_xlPcN]
    · refine ⟨by omega, ?_⟩
      rw [show 2 * j.val % 2 = 0 by omega, Nat.add_zero, hfin]
    · refine ⟨by omega, ?_⟩
      rw [show (2 * j.val + 1) % 2 = 1 by omega, hfin']
  have hM := TraceScanLd.lw_ldPk (p := p) (L := L) (g := g) hb0
  refine ⟨?_, by omega, ?_⟩
  · unfold lr_pcOf
    rw [dite_eq_right_of_eq_false (eq_false (by omega)), lr_ite_f (by omega), lr_ite_t hpk, hM,
      show ns + nv + x - (3 + TraceScan.passLen p (g / L.block) false) =
        32 * nc + lw_Eb p L b (g / L.block) nc + TraceScanLd.pktSh d.site by omega,
      show TraceScanLd.ldPk p L g = nc + (TraceScanLd.ldPk p L g - nc - 1 + 1) by omega,
      lr_body_sh hsh.1, hsh.2, hk]
  · have := lr_Eb_lt (p := p) (L := L) (b := b) (c := g / L.block) (u := 32) hlt (by omega)
    unfold lr_tot
    rw [lr_ite_t hpk, hM]
    split_ifs <;> omega

/-- **The pc and the count at a Bias-group election.** -/
private theorem lr_pos_te (hp : Pre p L m) {g : Nat} {d : Loader.D} {ns nv nc x : Nat}
    {b : Bool} {t : Fin 7} {i : Fin 3} (hs : d.site = .te t i)
    (hF : TraceScanLd.LFits p L g d ns nv nc)
    (hO : TraceScanLd.lw_Ok p L b (g / L.block) d.site x nc) :
    d.site.pc = lr_pcOf p L b (g / L.block) (ns + nv + x) ∧ 3 ≤ ns + nv + x ∧
      ns + nv + x < lr_tot p L b (g / L.block) := by
  have hb0 : 0 < L.block := by rw [hp.block]; omega
  rcases d with ⟨site, v, kk⟩
  simp only at hs
  subst hs
  have hb : b = false := hO.2.1 rfl
  subst hb
  have hx := hO.1 rfl
  simp only [TraceScanLd.lw_E] at hx
  obtain ⟨hpos, hpk⟩ := TraceScanLd.lw_blk_pos hp rfl hF
  simp only [TraceScanLd.pktSh, Nat.add_zero] at hpos
  obtain ⟨h28, -, -, -⟩ := TraceScanLd.lw_blk hb0 rfl hF
  obtain ⟨-, -, f3, -, -, -⟩ :=
    (TraceScanLd.lfits_blk (show (TraceScanLd.bc (Loader.Site.te t i)).isSome = true
      from rfl)).mp hF
  have hpk' := TraceScanLd.ldPk_of (p := p) (L := L) f3
  rw [h28] at hpk'
  have hN := TraceScanLd.lw_grp_nc (t := t) hb0 (.inr (.inl ⟨i, rfl⟩)) hF
  have hi := i.isLt
  have ht7 := t.isLt
  -- the group's elections are within the packet's, and the group is `lr_t`'s
  have key : 1 ≤ nc ∧ nc - 1 < TraceScanLd.ldPk p L g ∧
      3 * TraceScanLd.lw_gOff t + i.val < lw_G p L false (g / L.block) (nc - 1) ∧
      lr_t (nc - 1) (3 * TraceScanLd.lw_gOff t + i.val) = t.val := by
    have h2 := TraceScanLd.lw_ldPk_ge (p := p) (L := L) (g := g)
    unfold TraceScanLd.lw_GN at hN
    unfold lr_t
    by_cases h4 : t.val < 4
    · simp only [h4, ↓reduceIte] at hN
      rw [hN]
      simp only [TraceScanLd.lw_gOff, h4, ↓reduceIte, Nat.sub_self, TraceScanLd.lw_G_zero]
      omega
    · by_cases h6 : t.val < 6
      · simp only [h4, h6, ↓reduceIte] at hN
        obtain ⟨r, h2', hlt, hnc⟩ := hN
        have hw := TraceScanLd.w0_of (b := (lw_su p L (g / L.block)).r28) h2'
        have hp2 : TraceScanLd.pkts (lw_su p L (g / L.block)).r28 = TraceScanLd.ldPk p L g :=
          hpk'
        unfold TraceScanLd.pkts at hp2
        rw [show nc - 1 = 2 + 2 * r by omega, TraceScanLd.lw_G_warm h2' hlt]
        simp only [TraceScanLd.lw_gOff, h4, h6, ↓reduceIte]
        clear * - hnc hlt hp2 hw hi h4 h6 h2 ht7 h2'
        rw [lr_ite_f (by omega), lr_ite_t (by omega)]
        omega
      · simp only [h4, h6, ↓reduceIte] at hN
        obtain ⟨h2', hnc⟩ := hN
        have hw := TraceScanLd.w0_of (b := (lw_su p L (g / L.block)).r28) h2'
        have hc6 : TraceScanLd.lw_cond p L false (g / L.block) = true :=
          hO.2.2 (by simp [TraceScanLd.lw_g6]; omega)
        have := TraceScanLd.lw_G_last (p := p) (L := L) hc6
        rw [hw] at this
        have hp2 : TraceScanLd.pkts (lw_su p L (g / L.block)).r28 = TraceScanLd.ldPk p L g :=
          hpk'
        unfold TraceScanLd.pkts at hp2
        rw [show nc - 1 = 1 + 2 * TraceScanLd.wRn (lw_su p L (g / L.block)).r28 by omega, this]
        simp only [TraceScanLd.lw_gOff, h4, h6, ↓reduceIte]
        clear * - hnc hp2 hw hi h2 h2' ht7 h4 h6
        rw [lr_ite_f (by omega), lr_ite_f (by omega)]
        omega
  obtain ⟨k1, k2, k3, k4⟩ := key
  have hM := TraceScanLd.lw_ldPk (p := p) (L := L) (g := g) hb0
  refine ⟨?_, by omega, ?_⟩
  · unfold lr_pcOf
    rw [dite_eq_right_of_eq_false (eq_false (by omega)), lr_ite_f (by omega), lr_ite_t hpk, hM,
      show ns + nv + x - (3 + TraceScan.passLen p (g / L.block) false) = 32 * (nc - 1) +
        lw_Eb p L false (g / L.block) (nc - 1) + (32 + (3 * TraceScanLd.lw_gOff t + i.val))
        by omega,
      show TraceScanLd.ldPk p L g = nc - 1 + (TraceScanLd.ldPk p L g - nc + 1) by omega,
      lr_body_el k3, k4]
    simp only [Loader.Site.pc]
    exact congrArg₂ Loader.tePc (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))
  · have := lr_Eb_lt (p := p) (L := L) (b := false) (c := g / L.block)
      (u := 32 + (3 * TraceScanLd.lw_gOff t + i.val) + 1) k2 (by omega)
    unfold lr_tot
    rw [lr_ite_t hpk, hM]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- **The pc and the count at the drain's election.** -/
private theorem lr_pos_de (hp : Pre p L m) {g : Nat} {d : Loader.D} {ns nv nc x : Nat}
    {b : Bool} (hs : d.site = .de) (hF : TraceScanLd.LFits p L g d ns nv nc)
    (hO : TraceScanLd.lw_Ok p L b (g / L.block) d.site x nc)
    (hJ : wl_Fin p L b (g / L.block) d.site x nc) :
    d.site.pc = lr_pcOf p L b (g / L.block) (ns + nv + x) ∧ 3 ≤ ns + nv + x ∧
      ns + nv + x < lr_tot p L b (g / L.block) := by
  have hb0 : 0 < L.block := by rw [hp.block]; omega
  rcases d with ⟨site, v, kk⟩
  simp only at hs
  subst hs
  have hb : b = false := hJ.1 rfl (by simp)
  subst hb
  have hx := hO.1 rfl
  simp only [TraceScanLd.lw_E] at hx
  obtain ⟨hle, hFit, hnc, -, -⟩ :=
    (TraceScanLd.lfits_off (by simp) (by simp [TraceScanLd.bc])).mp hF
  have hes : (TraceScanLd.toE ⟨.de, v, kk⟩).site = .exit (decide (v.qp = Arith32.i32 0)) := rfl
  have hpk := TraceScanLd.exit_picks hp hFit hes
  have hpos := TraceScanLd.lw_exit_pos hp hFit hes
  have hl : TraceScanLd.lateS ⟨.de, v, kk⟩ = decide (v.qp = Arith32.i32 0) := rfl
  rw [hl] at hnc
  have hM := TraceScanLd.lw_ldPk (p := p) (L := L) (g := g) hb0
  show Loader.Site.de.pc = _ ∧ _
  cases hq : decide (v.qp = Arith32.i32 0)
  · rw [hq] at hpk hpos hnc
    simp only [Bool.false_eq_true, ↓reduceIte] at hnc hpos
    subst hnc
    simp only [lw_Eb] at hx
    subst hx
    refine ⟨?_, by omega, ?_⟩
    · unfold lr_pcOf
      rw [dite_eq_right_of_eq_false (eq_false (by omega)), lr_ite_f (by omega),
        lr_ite_f (by simp [hpk])]
    · unfold lr_tot
      rw [lr_ite_f (by simp [hpk])]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
  · rw [hq] at hpk hpos hnc
    simp only [↓reduceIte] at hnc hpos
    rw [hnc] at hx hle
    refine ⟨?_, by omega, ?_⟩
    · unfold lr_pcOf
      rw [dite_eq_right_of_eq_false (eq_false (by omega)), lr_ite_f (by omega), lr_ite_t hpk,
        hM, show ns + nv + x - (3 + TraceScan.passLen p (g / L.block) false) =
          32 * TraceScanLd.ldPk p L g + lw_Eb p L false (g / L.block) (TraceScanLd.ldPk p L g) +
            TraceScan.passLen p (g / L.block) true by omega, lr_body_tail]
      unfold lr_tail
      rw [lr_ite_f (by omega)]
    · unfold lr_tot
      rw [lr_ite_t hpk, hM]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

/-- **The pc and the count at a loader collective role state.** -/
private theorem lr_pos (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : TraceSched.CollSched L}
    {b : Bool} (hS : TraceScan.Follows L S (.loader b) (TraceScanLd.ldColl p L X)
      (TraceScanLd.ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) {g k : Nat}
    (hg : g < L.threads) (hw : RoleGrp L (.loader b) g) {d : Loader.D}
    (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)))
    (hC : wl_cs d.site = true) :
    d.site.pc = lr_pcOf p L b (g / L.block) (ncoll X g k) ∧ 3 ≤ ncoll X g k ∧
      ncoll X g k < lr_tot p L b (g / L.block) := by
  have hnc := TraceScanLd.lw_ncoll hp hX htr hg hw k
  change ncoll X g k = _ at hnc
  rw [hnc]
  have hF := TraceScanLd.ls_linv hp hX hS hg hw k d hk hσ (TraceScanLd.ls_noUb hub g k)
    (hrb g hg k)
  obtain ⟨hO, hJ⟩ := wl_inv hp hX hub hS hg hw (hrb g hg) k d hk hσ
  rcases d with ⟨site, v, kk⟩
  cases site <;> simp only [wl_cs, Bool.false_eq_true] at hC
  case xl per vv j => exact lr_pos_xl hp (.inl rfl) hF hO
  case xh per vv j => exact lr_pos_xl hp (.inr rfl) hF hO
  case te t i => exact lr_pos_te hp rfl hF hO
  case de => exact lr_pos_de hp rfl hF hO hJ
  all_goals exact lr_pos_scan hp rfl rfl hF hO

/-- The pcs of the loader's collective sites are in `lr_pcs`. -/
private theorem lr_site_mem {s : Loader.Site} (hC : wl_cs s = true) : s.pc ∈ lr_pcs := by
  cases s <;> simp only [wl_cs, Bool.false_eq_true] at hC
  case xl per vv j | xh per vv j =>
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨Loader.pk per vv,
      List.mem_range.mpr (by cases per <;> cases vv <;> decide),
      List.mem_flatMap.mpr ⟨j.val, List.mem_range.mpr j.isLt, ?_⟩⟩)
    have : lr_xlPcN (Loader.pk per vv) j.val = Loader.xlPc (Loader.pk per vv) j := by
      unfold lr_xlPcN; congr 1; exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
    simp [Loader.Site.pc, this]
  all_goals first
    | decide
    | (rename_i k; cases k <;> decide)
    | (rename_i k j; cases k <;> fin_cases j <;> decide)
    | (rename_i t i; fin_cases t <;> fin_cases i <;> decide)

/-- A collective startup state of a loader lane: a startup shuffle, its count of collectives. -/
private theorem lr_inl (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) {b : Bool} {g k : Nat} (hg : g < L.threads)
    (hw : RoleGrp L (.loader b) g) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s)))
    (hC : ldC p L g (.inl s) = true) : ∃ j : Fin 3, s.site = .sh j ∧ ncoll X g k = j.val := by
  have hw0 := TraceScanLd.lw_warp_ne0 hw
  have hnc := TraceScanLd.lw_ncoll hp hX htr hg hw k
  change ncoll X g k = _ at hnc
  have hv0 := NextLag.start_vtc hp hX hg hσ
  have he0 : TraceScanLd.lw_elc X g k = 0 := by
    have h1 := TraceScanLd.lw_start_elc hp hX hg hw0 hσ
    have h2 := Thread.countP_mono (X := X) (g := g) TraceScanLd.lw_isEl (show k ≤ k + 1 by omega)
    simp only [TraceScanLd.lw_elc] at h1 ⊢; omega
  obtain ⟨site, x1, x2, x3⟩ := s
  cases site <;> simp only [ldC, Bool.false_eq_true] at hC
  rename_i j
  have hs := (words hp hX hg hσ).2.2.2 j rfl
  refine ⟨j, rfl, ?_⟩
  rw [hnc, hv0, he0]
  exact hs

/-- **A loader lane at a collective end state**: its pc is `lr_pcOf` of its count, less than
`lr_tot`. -/
private theorem lr_end (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : TraceSched.CollSched L}
    {b : Bool} (hS : TraceScan.Follows L S (.loader b) (TraceScanLd.ldColl p L X)
      (TraceScanLd.ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) {g : Nat}
    (hg : g < L.threads) (hw : RoleGrp L (.loader b) g) {σ : (ctl p L g).D}
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hC : ldC p L g σ = true) :
    (ctl p L g).pc σ = lr_pcOf p L b (g / L.block) (ncoll X g (X.tr g).length) ∧
      ncoll X g (X.tr g).length < lr_tot p L b (g / L.block) := by
  rcases σ with s | ⟨i, d⟩
  · obtain ⟨j, hs, hn⟩ := lr_inl hp hX htr hg hw hσ hC
    have h3 : 3 ≤ lr_tot p L b (g / L.block) := by unfold lr_tot; split_ifs <;> omega
    rw [hn]
    refine ⟨?_, by omega⟩
    show s.site.pc = _
    rw [hs]
    unfold lr_pcOf
    simp [j.isLt]
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    obtain ⟨h1, -, h2⟩ := lr_pos hp hX htr hub hS hrb hg hw le_rfl hσ hC
    exact ⟨h1, h2⟩

private theorem lr_no_warpBar {g w pc mask t : Nat} {d : Loader.D} :
    ¬ Loader.Ev p L g w d ⟨pc, .warpBar mask t⟩ := by
  intro hev
  rcases d with ⟨site, v', k⟩
  cases site
  case word sk => cases sk <;> simp [Loader.Ev] at hev
  all_goals simp [Loader.Ev] at hev

/-- **The static part at a loader lane's collective end state** is `lw_F` of its count. -/
private theorem lr_shape_end (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : TraceSched.CollSched L}
    {b : Bool} (hS : TraceScan.Follows L S (.loader b) (TraceScanLd.ldColl p L X)
      (TraceScanLd.ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) {g : Nat}
    (hg : g < L.threads) (hw : RoleGrp L (.loader b) g) {σ : (ctl p L g).D} {t : TState}
    {ins : Instr} (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hC : ldC p L g σ = true) (hat : (ctl p L g).AtD σ t) (hin : (ctl p L g).inv σ)
    (hc : kernel.code[(ctl p L g).pc σ]? = some ins)
    (hnu : ∀ f, eventTmpl Assumptions.all L g t ins.op ≠ .ub f) :
    tmplShape (eventTmpl Assumptions.all L g t ins.op) =
      some (TraceScanLd.lw_F p L b (wkey L g) (ncoll X g (X.tr g).length)) := by
  have hm : (ctl p L g).pc σ ∈ lr_pcs := by
    rcases σ with s | ⟨i, d⟩
    · obtain ⟨j, hs, -⟩ := lr_inl hp hX htr hg hw hσ hC
      show s.site.pc ∈ lr_pcs
      rw [hs]; fin_cases j <;> decide
    · have hi := no_stub hp hX hg hσ
      rw [hw] at hi
      subst hi
      exact lr_site_mem hC
  rcases lr_collIns_tmpl (A := Assumptions.all) (L := L) (g := g) (t := t) (lr_code hm hc) with
    ⟨s, hs⟩ | ⟨f, hf⟩
  swap
  · exact absurd hf (hnu f)
  obtain ⟨e, o, hfi, hk, hwc⟩ := lr_fire (pc := (ctl p L g).pc σ) hs
  rw [hs, ← hk]
  rcases σ with s0 | ⟨i, d⟩
  · obtain ⟨j, hs0, hn⟩ := lr_inl hp hX htr hg hw hσ hC
    have hE : Startup.Ev L g s0 e := Startup.shape hp hat hc hfi
    rw [hn]
    obtain ⟨site, x1, x2, x3⟩ := s0
    simp only at hs0
    subst hs0
    have hF : TraceScanLd.lw_F p L b (wkey L g) j.val = .shfl .idx 0 31 := by
      unfold TraceScanLd.lw_F CollPins.passVF
      simp [show j.val < 3 + TraceScan.passLen p (wkey L g).1 false by omega, j.isLt]
    rw [hF]
    obtain ⟨pc, kd⟩ := e
    rcases j with ⟨_ | _ | _ | j, hj⟩
    all_goals first
      | omega
      | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; rfl)
  · have hi := no_stub hp hX hg hσ
    rw [hw] at hi
    subst hi
    have hev : Loader.Ev p L g (Loader.wOf b) d e := Loader.shape hp hin hat hc hfi
    have hnc := TraceScanLd.lw_ncoll hp hX htr hg hw (X.tr g).length
    change ncoll X g (X.tr g).length = _ at hnc
    rw [hnc]
    have hF := TraceScanLd.ls_linv hp hX hS hg hw _ d le_rfl hσ
      (TraceScanLd.ls_noUb hub g _) (hrb g hg _)
    obtain ⟨hO, -⟩ := wl_inv hp hX hub hS hg hw (hrb g hg) _ d le_rfl hσ
    obtain ⟨pc, kd⟩ := e
    cases kd
    case shfl =>
      rcases TraceScanLd.ev_shfl_site hev with hsc | hb
      · exact TraceScanLd.lw_shape_scan hp hg hsc hF hO hev hwc
      · exact TraceScanLd.lw_shape_xl hp hb hF hO hev rfl
    case elect =>
      rcases TraceScanLd.lw_ev_el hev rfl with ⟨t, i, hs⟩ | hs
      · exact TraceScanLd.lw_shape_te hp hs hF hO hev hwc
      · exact TraceScanLd.lw_shape_de hp hs hF hO hev hwc
    case warpBar => exact (lr_no_warpBar hev).elim
    case vote =>
      exact TraceScanLd.lw_shape_scan hp hg (.inl (TraceScanLd.ev_vote_site hev)) hF hO hev hwc
    all_goals simp [isWarpColl] at hwc

/-- **`WarpSchedRest.same` of a loader warp.** -/
theorem lr_same (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : TraceSched.CollSched L}
    {b : Bool} (hS : TraceScan.Follows L S (.loader b) (TraceScanLd.ldColl p L X)
      (TraceScanLd.ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) {g h : Nat}
    {σ : (ctl p L g).D} {τ : (ctl p L h).D} {t t' : TState} {ins : Instr}
    (hw : SameWarp L g h) (hG : RoleGrp L (.loader b) g)
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hτ : Frame.stateAt (ctl p L) X h (X.tr h).length = some (some τ))
    (hCg : ldC p L g σ = true) (hCh : ldC p L h τ = true)
    (hn : ncoll X g (X.tr g).length = ncoll X h (X.tr h).length)
    (hat : (ctl p L g).AtD σ t) (hat' : (ctl p L h).AtD τ t')
    (hc : kernel.code[(ctl p L g).pc σ]? = some ins) (hin : (ctl p L g).inv σ)
    (hin' : (ctl p L h).inv τ) (hnu : ∀ f, eventTmpl Assumptions.all L g t ins.op ≠ .ub f)
    (hnu' : ∀ ins', kernel.code[(ctl p L h).pc τ]? = some ins' →
      ∀ f, eventTmpl Assumptions.all L h t' ins'.op ≠ .ub f) :
    (ctl p L g).pc σ = (ctl p L h).pc τ ∧
      tmplShape (eventTmpl Assumptions.all L h t' ins.op) =
        tmplShape (eventTmpl Assumptions.all L g t ins.op) := by
  have hg : g < L.threads := hw.1.1
  have hh : h < L.threads := hw.1.2.1
  have hGh := roleGrp_closed hw hG
  have hcta : g / L.block = h / L.block := hw.1.2.2
  have hkey : wkey L h = wkey L g := by
    show (h / L.block, warp L h) = (g / L.block, warp L g)
    rw [hcta, show warp L h = warp L g from hw.2.symm]
  have p1 := (lr_end hp hX htr hub hS hrb hg hG hσ hCg).1
  have p2 := (lr_end hp hX htr hub hS hrb hh hGh hτ hCh).1
  have hpc : (ctl p L g).pc σ = (ctl p L h).pc τ := by rw [p1, p2, hcta, hn]
  refine ⟨hpc, ?_⟩
  have hc' : kernel.code[(ctl p L h).pc τ]? = some ins := hpc ▸ hc
  rw [lr_shape_end hp hX htr hub hS hrb hg hG hσ hCg hat hin hc hnu,
    lr_shape_end hp hX htr hub hS hrb hh hGh hτ hCh hat' hin' hc' (hnu' ins hc'), hkey, hn]

/-- **An exited loader lane made all its collectives.** -/
private theorem lr_exit_tot (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : TraceSched.CollSched L}
    {b : Bool} (hS : TraceScan.Follows L S (.loader b) (TraceScanLd.ldColl p L X)
      (TraceScanLd.ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) {h j pc : Nat}
    (hh : h < L.threads) (hGh : RoleGrp L (.loader b) h)
    (hx : X.get (h, j) = some ⟨pc, .exit⟩) :
    ncoll X h (X.tr h).length = lr_tot p L b (h / L.block) := by
  have hb0 : 0 < L.block := by rw [hp.block]; omega
  have hj : j + 1 = (X.tr h).length := by
    obtain ⟨r, hr⟩ := hX.thr h hh
    exact run_end_last hr (j := j) hx (.inr rfl)
  have hue : ∀ f, (Event.mk pc .exit).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨τ, hτ⟩ := followed hp hX htr hx hue
  rcases τ with s | ⟨i, d⟩
  · exact absurd rfl (start_not_exit (start_ev hp hX hx hue hτ)
      (inl_exit (R := roleCtl p L) hτ))
  have hi := no_stub hp hX hh hτ
  rw [hGh] at hi
  subst hi
  obtain ⟨t, ins, o, hat, hin, hc, hfi⟩ := fires hp hX hx hue hτ
  have hE : Loader.Ev p L h (Loader.wOf b) d ⟨pc, .exit⟩ := Loader.shape hp hin hat hc hfi
  have hs := TraceScanLd.ev_exit_site hE
  have hjl : j ≤ (X.tr h).length := by omega
  have hF := TraceScanLd.ls_linv hp hX hS hh hGh j d hjl hτ (TraceScanLd.ls_noUb hub h j)
    (hrb h hh j)
  obtain ⟨-, hJ⟩ := wl_inv hp hX hub hS hh hGh (hrb h hh) j d hjl hτ
  have hxe := hJ.2.2 hs
  have hnc := TraceScanLd.lw_ncoll hp hX htr hh hGh (X.tr h).length
  change ncoll X h _ = _ at hnc
  have h1 := countP_succ (X := X) hx Execution.isShfl
  have h2 := countP_succ (X := X) hx TraceScan.isVoteE
  have h3 := countP_succ (X := X) hx TraceScanLd.lw_isEl
  rw [hnc, ← hj]
  simp only [TraceScan.shc, TraceScan.vtc, TraceScanLd.lw_elc] at hF hxe ⊢
  rw [h1, h2, h3]
  simp only [Execution.isShfl, TraceScan.isVoteE, TraceScanLd.lw_isEl, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero]
  generalize ((X.tr h).take j).countP Execution.isShfl = ns at hF ⊢
  generalize ((X.tr h).take j).countP TraceScan.isVoteE = nv at hF ⊢
  generalize ((X.tr h).take j).countP TraceScanLd.lw_isEl = x at hxe ⊢
  generalize TraceScanLd.cmc X h j = nc at hF hxe
  rcases d with ⟨site, v, kk⟩
  simp only at hs
  subst hs
  obtain ⟨hle, hFit, hnc', -, -⟩ :=
    (TraceScanLd.lfits_off (by simp) (by simp [TraceScanLd.bc])).mp hF
  have hes : (TraceScanLd.toE ⟨.exit, v, kk⟩).site = .exit (decide (v.qp = Arith32.i32 0)) :=
    rfl
  have hpk := TraceScanLd.exit_picks hp hFit hes
  have hpos := TraceScanLd.lw_exit_pos hp hFit hes
  have hl : TraceScanLd.lateS ⟨.exit, v, kk⟩ = decide (v.qp = Arith32.i32 0) := rfl
  rw [hl] at hnc'
  have hM := TraceScanLd.lw_ldPk (p := p) (L := L) (g := h) hb0
  unfold lr_tot
  cases hq : decide (v.qp = Arith32.i32 0)
  · rw [hq] at hpk hpos hnc'
    simp only [Bool.false_eq_true, ↓reduceIte] at hnc' hpos
    subst hnc'
    simp only [TraceScanLd.lw_Eb] at hxe
    rw [lr_ite_f (by simp [hpk])]
    omega
  · rw [hq] at hpk hpos hnc'
    simp only [↓reduceIte] at hnc' hpos
    rw [hnc'] at hle hxe hpos
    rw [lr_ite_t hpk, hM]
    omega

/-- **`WarpSchedRest.exit` of a loader warp.** -/
theorem lr_exit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : TraceSched.CollSched L}
    {b : Bool} (hS : TraceScan.Follows L S (.loader b) (TraceScanLd.ldColl p L X)
      (TraceScanLd.ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) {g h j pc : Nat}
    {σ : (ctl p L g).D} (hw : SameWarp L g h) (hG : RoleGrp L (.loader b) g)
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hC : ldC p L g σ = true) (hx : X.get (h, j) = some ⟨pc, .exit⟩) :
    ncoll X g (X.tr g).length < ncoll X h (X.tr h).length := by
  have hcta : g / L.block = h / L.block := hw.1.2.2
  rw [lr_exit_tot hp hX htr hub hS hrb hw.1.2.1 (roleGrp_closed hw hG) hx, ← hcta]
  exact (lr_end hp hX htr hub hS hrb hw.1.1 hG hσ hC).2

/-- The startup's last state enters a role. -/
private theorem lr_enterOf_site (s : Startup.D) : ∃ r, (Startup.enterOf s).site = .enter r := by
  unfold Startup.enterOf
  split_ifs <;> exact ⟨_, rfl⟩

/-- A role's first state is no collective site of the loader warps. -/
private theorem lr_init_ldC {g : Nat} (i : Role) :
    ldC p L g (.inr ⟨i, (roleCtl p L g i).init⟩) = false := by
  cases i <;> rfl

/-- **A collective end state after a blocking event**: the event is the loader lane's register
request. -/
private theorem lr_last_req (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {b : Bool} {h k : Nat} (hh : h < L.threads) (hG : RoleGrp L (.loader b) h)
    {τ0 τ : (ctl p L h).D} {e : Event} (hτ0 : Frame.stateAt (ctl p L) X h k = some (some τ0))
    (he : X.get (h, k) = some e) (hue : ∀ f, e.kind ≠ .ub f)
    (hn : (ctl p L h).next τ0 e = some (some τ)) (hC : ldC p L h τ = true)
    (hb : e.kind.resume = .blocking false) : ∃ inc n inst, e.kind = .setMaxReg inc n inst := by
  rcases τ0 with s | ⟨i, d0⟩
  · have hE := start_ev hp hX he hue hτ0
    have hei := no_ei hp hX hh (TraceScanLd.lw_warp_ne0 hG) hτ0
    obtain ⟨site, x1, x2, x3⟩ := s
    obtain ⟨pc, kd⟩ := e
    cases site with
    | sh j =>
      exfalso
      rcases j with ⟨_ | _ | _ | j, hj⟩
      all_goals first
        | omega
        | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; simp [Kind.resume] at hb)
    | elect j => cases hei
    | init n => cases hei
    | fence =>
      exfalso
      have h : kd = .fenceMbarInit := hE
      subst h; simp [Kind.resume] at hb
    | bar =>
      exfalso
      rcases τ with s' | ⟨i, d⟩
      · have h1 := (br_next_inl (R := roleCtl p L)).mp hn
        change ((some (some (Startup.enterOf ⟨.bar, x1, x2, x3⟩))).map _) = _ at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        unfold SiteMachine.enter at h1
        obtain ⟨r, hr⟩ := lr_enterOf_site ⟨.bar, x1, x2, x3⟩
        split at h1
        · cases h1
        · rename_i hx
          simp [exit, hr] at hx
      · obtain ⟨-, -, -, hd⟩ := br_next_inl_inr (R := roleCtl p L) hn
        cases eq_of_heq hd
        rw [lr_init_ldC] at hC
        cases hC
    | enter r => exact absurd (inl_exit (R := roleCtl p L) hτ0) (by simp [exit])
  · have hi := no_stub hp hX hh hτ0
    rw [hG] at hi
    subst hi
    obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := fires hp hX he hue hτ0
    have hE : Loader.Ev p L h (Loader.wOf b) d0 e := Loader.shape hp hin hat hc hf
    have hs := lr_blk_setmax hE hb
    rcases d0 with ⟨site, v, kk⟩
    simp only at hs
    subst hs
    obtain ⟨inc, n, inst, hk⟩ := hE
    exact ⟨_, _, _, hk⟩

/-- A request is its thread's first. -/
private theorem lr_ord0 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hf : Iface.ThreadFacts L X) {x i pc n inst : Nat}
    {inc : Bool} (hx : x < L.threads) (he : SetMaxNReg.Request X (x, i) pc inc n inst) :
    SetMaxNReg.ordinal X (x, i) = 0 := by
  obtain ⟨k0, s, hk, h1, -⟩ := req_entry hp hX htr (wl_roleFacts hp hX htr hf) hx he
  change ((X.tr x).take i).countP SetMaxNReg.isRequest = 0
  rw [hk]
  refine TraceStart.start_countP hp hX hx h1 _ (fun j e _ hK => ?_) fun e y hy => ?_
  · rcases hK with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
      simp [SetMaxNReg.isRequest, h]
  · simp [SetMaxNReg.isRequest, hy]

/-- **`WarpSchedRest.rel` of the loader warps**: a lane at a collective end site after a
blocking event made its register request, which the request of a released lane of its warp
at the same collective makes ready. -/
theorem lr_rel (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {S : TraceSched.CollSched L} {b : Bool}
    (hS : TraceScan.Follows L S (.loader b) (TraceScanLd.ldColl p L X)
      (TraceScanLd.ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) {g h : Nat}
    {σ : (ctl p L g).D} {τ : (ctl p L h).D} (hw : SameWarp L g h) (hG : RoleGrp L (.loader b) g)
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ))
    (hτ : Frame.stateAt (ctl p L) X h (X.tr h).length = some (some τ))
    (hCg : ldC p L g σ = true) (hCh : ldC p L h τ = true)
    (hn : ncoll X g (X.tr g).length = ncoll X h (X.tr h).length)
    (hrel : Step.Released L X g) : Step.Released L X h := by
  have hg : g < L.threads := hw.1.1
  have hh : h < L.threads := hw.1.2.1
  have hGh := roleGrp_closed hw hG
  rcases Nat.eq_zero_or_pos (X.tr h).length with h0 | hpos
  · exact released_nil (List.eq_nil_of_length_eq_zero h0)
  obtain ⟨e, he⟩ := get_of_lt (X := X) (g := h) (show (X.tr h).length - 1 < (X.tr h).length by
    omega)
  have hue := Time.noUb_get hub he
  by_cases hb : e.kind.resume = .blocking false
  swap
  · exact Step.Released.of_get fun q hq => by rw [he] at hq; cases hq; exact hb
  obtain ⟨τ0, hτ0⟩ := followed hp hX htr he hue
  have hnx : (ctl p L h).next τ0 e = some (some τ) := by
    have h1 := Frame.stateAt_succ (C := ctl p L) (X := X) (g := h) he
    rw [show (X.tr h).length - 1 + 1 = (X.tr h).length by omega, hτ, hτ0] at h1
    exact h1.symm
  obtain ⟨inc, n, inst, hk⟩ := lr_last_req hp hX hh hGh hτ0 he hue hnx hCh hb
  obtain ⟨pch, kh⟩ := e
  simp only at hk
  subst hk
  have hreqh : SetMaxNReg.Request X (h, (X.tr h).length - 1) pch inc n inst := he
  -- `h` is at a role state, so it made at least three collectives; so did `g`
  have hnh : 3 ≤ ncoll X h (X.tr h).length := by
    rcases τ with s' | ⟨i, d⟩
    · exfalso
      obtain ⟨_, _, -, -, h3⟩ := req_entry hp hX htr (wl_roleFacts hp hX htr hf) hh hreqh
      rw [hτ0] at h3
      simp only [Option.some.injEq] at h3
      subst h3
      exact br_next_inr_inl (R := roleCtl p L) hnx
    · have hi := no_stub hp hX hh hτ
      rw [hGh] at hi
      subst hi
      exact (lr_pos hp hX htr hub hS hrb hh hGh le_rfl hτ hCh).2.1
  rcases σ with s | ⟨i, d⟩
  · obtain ⟨j, -, hj⟩ := lr_inl hp hX htr hg hG hσ hCg; omega
  have hi := no_stub hp hX hg hσ
  rw [hG] at hi
  subst hi
  -- `g`'s request, at its role's first state
  obtain ⟨k0, -, s0, e0, -, -, h3, -⟩ := inr_entry (R := roleCtl p L) hσ
  have hlt : k0 + 1 < (X.tr g).length := by
    by_contra hge
    have hk : k0 + 1 = (X.tr g).length := by
      have := (Frame.stateAt_of_le (C := ctl p L) (X := X) (g := g) (k := k0 + 1)
        (by omega)) ▸ h3
      rcases Nat.lt_or_ge (X.tr g).length (k0 + 1) with hl | hl
      · exfalso
        have h4 := Frame.stateAt_of_le (C := ctl p L) (X := X) (g := g) (k := k0 + 1)
          (by omega)
        rw [h4, hσ] at h3
        simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
          at h3
        subst h3
        rw [lr_init_ldC] at hCg
        cases hCg
      · omega
    rw [hk, hσ] at h3
    simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h3
    subst h3
    rw [lr_init_ldC] at hCg
    cases hCg
  obtain ⟨eg, heg⟩ := get_of_lt (X := X) (g := g) hlt
  have hug := Time.noUb_get hub heg
  obtain ⟨t, ins, o, hat, hin, hc, hfi⟩ := fires hp hX heg hug h3
  have hEg : Loader.Ev p L g (Loader.wOf b) (roleCtl p L g (.loader b)).init eg :=
    Loader.shape hp hin hat hc hfi
  obtain ⟨incg, ng, instg, hkg⟩ := hEg
  obtain ⟨pcg, kg⟩ := eg
  simp only at hkg
  subst hkg
  have hreqg : SetMaxNReg.Request X (g, k0 + 1) pcg incg ng instg := heg
  have ho : SetMaxNReg.ordinal X (g, k0 + 1) = SetMaxNReg.ordinal X (h, (X.tr h).length - 1) := by
    rw [lr_ord0 hp hX htr hf hg hreqg, lr_ord0 hp hX htr hf hh hreqh]
  obtain ⟨rfl, rfl, rfl⟩ := req_uniform hp hX htr hub hf hw hreqg hreqh ho
  have hsame : SetMaxNReg.SameRequest L X (g, k0 + 1) (h, (X.tr h).length - 1) :=
    ⟨hw, ho, pcg, incg, ng, instg, inst, hreqg, hreqh⟩
  have hready : Ready L X (g, k0 + 1) := by
    rcases Nat.lt_or_ge (k0 + 2) (X.tr g).length with hl | hl
    · refine hX.dependency.ready _ ?_
      unfold Returned
      rw [heg]
      simp only [Kind.resume]
      exact hl
    · have hk : k0 + 1 = (X.tr g).length - 1 := by omega
      rw [hk] at heg ⊢
      exact hrel.ready _ _ heg rfl
  have hrh := SetMaxNReg.ready_of_sameRequest hreqg hsame hready
  refine ⟨fun pc' k hq _ => ?_⟩
  exact hrh


end Pos

/-- **The schedule-free fields of the loader warps' warp schedules**
(`NextLag.WarpSchedRest`), with `S := Facts.schedS p L X`: `hS := Facts.follows_ld`, `hrb`
from `Facts.sched_all`. -/
theorem ldSchedRest (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {S : TraceSched.CollSched L}
    (hS : ∀ b, TraceScan.Follows L S (.loader b) (TraceScanLd.ldColl p L X)
      (TraceScanLd.ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) (b : Bool) :
    WarpSchedRest p L X (RoleGrp L (.loader b)) (ldC p L) where
  stop hg hG hpd := lr_stop hp hmax htr hub hg hG hpd
  tmpl hg hG hσ hat hin hc hs := lr_tmpl hp hmax.1 hg hG hσ hat hin hc hs
  same hw hG hσ hτ hCg hCh hn hat hat' hc hin hin' hnu hnu' :=
    lr_same hp hmax.1 htr hub (hS b) hrb hw hG hσ hτ hCg hCh hn hat hat' hc hin hin' hnu hnu'
  rel hw hG hσ hτ hCg hCh hn hrel :=
    lr_rel hp hmax.1 htr hub hf (hS b) hrb hw hG hσ hτ hCg hCh hn hrel
  exit hw hG hσ hC hx := lr_exit hp hmax.1 htr hub (hS b) hrb hw hG hσ hC hx

/-- **The loader warps' group lags** (`leaf_ldGroup`), with `S := Facts.schedS p L X`:
`hS := fun _ => Facts.follows_ld`, `hrb` from `Facts.sched_all`. -/
theorem ldGroupLag_main (hp : Pre p L m) (hmax : Maximal L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (hf : Iface.ThreadFacts L X)
    {S : TraceSched.CollSched L}
    (hS : ∀ b, TraceScan.Follows L S (.loader b) (TraceScanLd.ldColl p L X)
      (TraceScanLd.ldTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) :
    ∀ b, GroupLag p L X (RoleGrp L (.loader b)) :=
  ldGroupLag_all hp hmax.1 htr hub hf
    (ldWarpSched hp hmax.1 htr hub hS hrb (ldSchedRest hp hmax htr hub hf hS hrb))

end RestLd

end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins

/-! ## A word of two Bias elements is accepted -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX

private theorem rb_mask2 : rebuild 2 [some (Value.bits 16 (BitVec.ofNat 64 65408), 0),
    some (Value.bits 16 (BitVec.ofNat 64 65408), 1)] = .ok (.bits 16 (BitVec.ofNat 64 65408)) := by
  unfold rebuild
  simp [Value.bytes, Value.toBytes, Value.byteAt, pure, Except.pure]
  decide

private theorem rb_bf2 (y : ℝ) : rebuild 2 [some (Value.float .bf16 y, 0),
    some (Value.float .bf16 y, 1)] = .ok (.float .bf16 y) := by
  have h2 : List.range 2 = [0, 1] := rfl
  unfold rebuild
  simp [Value.bytes, FloatFmt.bytes, Value.toBytes, Value.byteAt, h2, pure, Except.pure]

private theorem rb_bits4 : rebuildBits [some (Value.bits 16 (BitVec.ofNat 64 65408), 0),
    some (Value.bits 16 (BitVec.ofNat 64 65408), 1),
    some (Value.bits 16 (BitVec.ofNat 64 65408), 0),
    some (Value.bits 16 (BitVec.ofNat 64 65408), 1)] =
      some (.bits 32 (BitVec.ofNat 64 4286644096)) := by
  decide

/-- **A word of two Bias elements** (each `biasValue`: a `bf16` payload or the masked pattern)
is accepted by the softmax lane (`biasOk`). -/
theorem biasOk_two (o1 o2 : Option ℝ) {x : Value}
    (h : rebuild 3 (((biasValue o1).toBytes ++ (biasValue o2).toBytes).map some) = .ok x) :
    biasOk x = true := by
  have h2 : List.range 2 = [0, 1] := rfl
  cases o1 <;> cases o2 <;>
  · simp only [biasValue, Value.toBytes, Value.bytes, FloatFmt.bytes, h2, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append] at h
    unfold rebuild at h
    simp only [Value.byteAt] at h
    unfold rebuild.halves at h
    simp [Value.bytes, FloatFmt.bytes, intByte, Value.toBytes, Value.byteAt, h2] at h
    first
      | (rw [rb_bits4] at h
         simp only [pure, Except.pure, Except.ok.injEq] at h
         subst h
         decide)
      | (simp only [rb_mask2, rb_bf2, bind, Except.bind, Functor.map, Except.map,
           Except.ok.injEq] at h
         subst h
         simp [biasOk, bfMaskedElem])

end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

/-! ## The softmax lanes' Bias words are accepted (`TraceSoft.BiasWords`) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Orders.Bias
open PTX PTX.V5 Iface AsyncCopy
open PTX.MbarRing

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (hspin : ∀ w pc l q ok acq sc, X.get w = some ⟨pc, .wait l q ok acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit)
include hp hX ht hspin

/-- **The bytes of a Bias read** of any softmax lane, any row of the box and any round: those of
two Bias elements (`biasValue`), written by the stage's copy of the read's use. -/
theorem bias_bytes (htr : Frame.Tracked (Thread.ctl p L) X) (hmem : MemEvents p L X)
    (hts : TensorSources L m X) (hld : LdValues p L X (Thread.tileMap p L)) {t : Tile}
    {h i pc st ρ w : Nat} {a : Acc} {bs : List (Option Byte)} (h1 : h < L.threads)
    (h2 : IsSoft L h) (hT : Thread.tileMap p L (cta L h) = some t) (h3 : softStage L h = st)
    (hρ : ρ < 128) (hr : At X h i ⟨pc, .rd a bs⟩)
    (hloc : a.loc = biasLoc L (cta L h) st ρ w) (hw : w < 64) :
    ∃ o1 o2, bs = ((biasValue o1).toBytes ++ (biasValue o2).toBytes).map some := by
  obtain ⟨hcg, hok⟩ := Thread.tileOk hp hT
  have hst : st < 2 := by rw [← h3]; exact Protocol.softStage_lt h2
  have hsp : a.loc.space = .shared := by rw [hloc]; rfl
  have hm := Protocol.memFacts ht hmem
  have hb : BiasRdAt L h a := by
    rcases hm.rd_sh h1 hr hsp with ⟨-, hb⟩ | ⟨hc', -⟩ | ⟨hc', -⟩
    · exact hb
    · simp only [IsCorr, IsSoft] at hc' h2; omega
    · simp only [IsMma, IsSoft] at hc' h2; omega
  have hb' := hb
  obtain ⟨hb1, -, hb3, -, hb5⟩ := hb'
  have hX8 : w % 32 / 4 ^^^ ρ % 8 < 8 := bb_xor8 _ (by omega) _ (by omega)
  have haddr : a.loc.addr = L.sharedBase + 166912 + 32768 * st + 16384 * (w / 32) + 128 * ρ +
      16 * (w % 32 / 4 ^^^ ρ % 8) + 4 * (w % 4) := by
    rw [hloc]; simp only [biasLoc, Sh.base, Nat.mod_eq_of_lt hst]; omega
  -- the round's Bias-full polls
  let stF : Fin 2 := ⟨st, hst⟩
  have hsf : TraceSoft.sfOf L h = stF := Fin.ext (by simp [h3, Nat.mod_eq_of_lt hst, stF])
  obtain ⟨st'', hcont, hlt''⟩ := ht.soft.bias_rd h1 h2 hr rfl hsp
  have hst'' : st'' = stF := by
    obtain ⟨-, -, d1, d2⟩ :=
      Protocol.contains_bounds (r := .bias st'') (fun h => by cases h) hcont
    simp only [Sh.base, Sh.size] at d1 d2
    have := st''.isLt
    exact Fin.ext (by simp only [stF]; omega)
  subst hst''
  set u := polls L X h i (.biasFull stF) - 1 with hudef
  have hbp : polls L X h i (.biasFull stF) = u + 1 := by omega
  have hn : u < okPolls ((Mb.biasFull stF).loc L (cta L h)) (X.tr h) := by
    have hFle := take_mono (X.tr h) (okPoll ((Mb.biasFull stF).loc L (cta L h)))
      (show i ≤ (X.tr h).length from (List.getElem?_eq_some_iff.mp hr).1.le)
    rw [List.take_length] at hFle
    unfold polls okPolls pre at hbp
    unfold okPolls
    omega
  -- the copy of box `w / 32` of use `u`
  obtain ⟨y, j, pcj, al, sp, o, hget, hy, hyc, hmb, hcnt, ho, hno⟩ :=
    Obs.bias_copy hp hX ht htr hspin h1 h2 (st := stF) h3 hn ⟨w / 32, by omega⟩
  have hmb' : sp.mbar = (Mb.biasFull stF).loc L (cta L y) := by rw [hyc]; exact hmb
  have hTy : Thread.tileMap p L (cta L y) = some t := by rw [hyc]; exact hT
  obtain ⟨-, hnt, hbox⟩ := hld.bias_box hy hget rfl hmb' t hTy
  rw [hcnt] at hbox hnt
  have hu : u < t.n := by omega
  have hos : o.spec = sp := by
    obtain ⟨⟨addr, pci, hIssue⟩, -, -⟩ := hX.tensor (y, j) o ho
    rw [hget] at hIssue
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hIssue
    exact hIssue.2.2.symm
  rw [← hos] at hbox
  have hsb : L.sharedBase % 1024 = 0 := hp.shared.1
  have hq2 : (2 * u + w / 32) % 2 = w / 32 := by omega
  have hbl : (biasBoxLoc L (cta L y) stF.val ((2 * u + w / 32) % 2)).addr =
      L.sharedBase + 166912 + 32768 * st + 16384 * (w / 32) := by
    simp only [biasBoxLoc, Sh.base, hq2, stF, Nat.mod_eq_of_lt hst]; omega
  have hbase : (biasBoxLoc L (cta L y) stF.val ((2 * u + w / 32) % 2)).addr % 1024 = 0 := by
    rw [hbl]; omega
  have hR : BiasReaders L X := biasReaders hp hX ht hspin htr
  have hB : BiasBox L X := biasBox hp hX htr ht.ring
  have hrd : X.MemReads (.thread (h, i)) a bs := .inl ⟨pc, hr⟩
  have hlen : bs.length = 4 := by rw [← hb1]; exact (hX.rf _ _ bs hrd).1
  -- each byte
  have hbyte : ∀ k < 4, bs[k]? = some ((biasValue (Values.bIn p
      (biasOrg p t st (2 * u + w / 32)) (p.qOffset t.batch + t.row + 128 * st) t.head
      (2 * (w % 32) + k / 2) ρ)).byteAt (k % 2)) := by
    intro k hk
    have hwl := Values.bbox_writeLoc hbox hbase (x := 2 * (w % 32) + k / 2) (y := ρ)
      (z := k % 2) (by omega) hρ (by omega)
    have e1 : (2 * (w % 32) + k / 2) / 8 = w % 32 / 4 := by omega
    rw [e1] at hwl
    have hl : (⟨(biasBoxLoc L (cta L y) stF.val ((2 * u + w / 32) % 2)).space,
        (biasBoxLoc L (cta L y) stF.val ((2 * u + w / 32) % 2)).cta,
        (biasBoxLoc L (cta L y) stF.val ((2 * u + w / 32) % 2)).addr +
          (128 * ρ + 16 * (w % 32 / 4 ^^^ ρ % 8) + 2 * ((2 * (w % 32) + k / 2) % 8) +
            k % 2)⟩ : Loc) = a.loc.at k := by
      rw [hbl]
      simp only [biasBoxLoc, Loc.at, hloc, biasLoc, hyc, Loc.mk.injEq, true_and]
      rw [haddr] at *
      simp only [Sh.base, Nat.mod_eq_of_lt hst]
      omega
    rw [hl] at hwl
    set l := a.loc.at k with hldef
    have hwr := Values.bbox_written hp hX hts ho hno hok.head hbox hwl
    have hwl' : TensorCopy.writeLoc sp (2 * (w % 32) + k / 2) ρ (k % 2) = some l := by
      rw [← hos]; exact hwl
    have hcov : a.Covers l := ⟨rfl, rfl, by simp [l, Loc.at], by simp [l, Loc.at]; omega⟩
    have hmbF : sp.mbar = (Mb.biasFull stF).loc L (cta L y) := hmb'
    have hlt0 : issues L X y j (.biasFull stF) / 2 < polls L X h i (.biasFull stF) := by
      rw [hcnt, hbp]; omega
    have hv := bias_rd_early hX ht hB hR hget hwl' hmbF h2 hr hb hcov hlt0
    have hlA : l.addr = a.loc.addr + k := by simp [l, Loc.at]
    have hlo : L.sharedBase + 166912 + 32768 * st + 16384 * (w / 32) ≤ l.addr ∧
        l.addr < L.sharedBase + 166912 + 32768 * st + 16384 * (w / 32) + 16384 := by
      rw [hlA, haddr]; omega
    have hlsp : l.space = .shared := by simp [l, Loc.at, hsp]
    have horder : ∀ w' fp bytes, X.MemWrites w' fp bytes → fp.Covers l →
        w' = .async (y, j) (.write (.load (2 * (w % 32) + k / 2) ρ (k % 2))) ∨
        modelCausality L X l w' (.async (y, j) (.write (.load (2 * (w % 32) + k / 2) ρ
          (k % 2)))) ∨
        modelCausality L X l (.thread (h, i)) w' := by
      intro w' fp bytes hw' hc'
      have hsp' : fp.loc.space = .shared := hc'.1.symm.trans hlsp
      obtain ⟨c1, c2, c3, c4⟩ := hc'
      cases Protocol.sh_intent hp hX ht hm hw'.intent hsp' with
      | allocWr hw'' h' he =>
        exfalso
        obtain ⟨hz4, hs4⟩ := h'
        rw [hs4] at c3 c4
        rw [hz4] at c4
        simp only at c3 c4
        omega
      | @statWr gg _ _ _ _ hw'' h' he =>
        exfalso
        obtain ⟨hz4, n, hn2, hs4⟩ := h'
        have := Protocol.softStage_lt hw''
        have := Protocol.row_lt (L := L) gg
        rw [hs4] at c3 c4
        rw [hz4] at c4
        simp only [statLoc] at c3 c4
        omega
      | @fstWr h' i' pc' a' bs' hw'' st' hf he =>
        exfalso
        obtain ⟨hz4, q', hq', w2, hw2, hl2⟩ := hf
        rw [hl2] at c3 c4
        rw [hz4] at c4
        simp only at c3 c4
        have := st'.isLt
        have := Protocol.row_lt (L := L) h'
        omega
      | @rowCp g' k' pc' sp' hw'' he =>
        exfalso
        obtain ⟨-, -, h3', h4'⟩ := Protocol.contains_bounds (by nofun)
          (ht.ld.kv_dst (Frame.lt_of_get hX he) hw'' he rfl l ⟨c1, c2, c3, c4⟩)
        simp only [Sh.base, Sh.size] at h3' h4'
        omega
      | @tmaWr g' k' pc' al' sp' x' y' z' a' hw'' he hz1 hl' st' hb' =>
        have hal : fp.loc = l := Protocol.loc_of_one hz1 ⟨c1, c2, c3, c4⟩
        rw [hal] at hl'
        rcases hb' with ⟨-, hq'⟩ | ⟨hm'', hc''⟩
        · exfalso
          rw [hal] at hq'
          obtain ⟨-, -, h3', h4'⟩ := Protocol.contains_bounds (by nofun) hq'
          simp only [Sh.base, Sh.size] at h3' h4'
          have := st'.isLt
          omega
        · rw [hal] at hc''
          obtain ⟨-, -, h3', h4'⟩ := Protocol.contains_bounds (by nofun) hc''
          simp only [Sh.base, Sh.size] at h3' h4'
          have hstF : st' = stF := Fin.ext (by have := st'.isLt; simp only [stF]; omega)
          subst hstF
          have hg' := Frame.lt_of_get hX he
          have hcy : cta L g' = cta L y :=
            (ht.ld.tma_cta hg' he hl').symm.trans (ht.ld.tma_cta hy hget hwl')
          have hgg : g' = y := by
            rw [bias_lane hX ht hg' he hm'', bias_lane hX ht hy hget hmbF, hcy]
          subst hgg
          rcases Nat.lt_trichotomy (issues L X g' k' (.biasFull stF) / 2) u with hlt | heq | hgt
          · right; left
            exact bias_cross hp hX ht hspin he hget hl' hwl' hm'' hmbF (by rw [hcnt]; omega)
          · left
            have hbx := hB hg' he hm'' hl'
            have hnn : issues L X g' k' (.biasFull stF) = issues L X g' j (.biasFull stF) := by
              rw [hcnt]
              have := Nat.mod_lt (issues L X g' k' (.biasFull stF)) (show 0 < 2 by decide)
              have e0 : stF.val = st := rfl
              obtain ⟨x1, x2⟩ := hbx
              obtain ⟨x3, x4⟩ := hlo
              rw [e0] at x1 x2
              simp only at heq ⊢
              omega
            have hkk : k' = j := nthEv_unique
              (p := issuesTo ((Mb.biasFull stF).loc L (cta L g'))) he (by simp [issuesTo, hm''])
              hget (by simp [issuesTo, hmbF]) hnn
            subst hkk
            have hee : (some ⟨pc', .tensorIssue al' sp'⟩ : Option Event) =
                some ⟨pcj, .tensorIssue al sp⟩ := he.symm.trans hget
            simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hee
            obtain ⟨-, -, rfl⟩ := hee
            obtain ⟨rfl, rfl, rfl⟩ := Protocol.writeLoc_inj hl' hwl'
            rfl
          · right; right
            exact bias_rd_late hp hX ht hspin hB hR he hl' hm'' h2 hr hb hcov (by rw [hbp]; omega)
    have hrv := read_byte_of_ordered_reuse hX hrd (k := k) (by omega) hwr
      (by simp [Acc.Covers, Loc.InRange, l, Loc.at]) hv horder
    simp only [wbyte] at hrv
    rw [← hldef, Nat.sub_self] at hrv
    simpa using hrv
  have bvb : ∀ o, (biasValue o).toBytes = [(biasValue o).byteAt 0, (biasValue o).byteAt 1] := by
    intro o; cases o <;> rfl
  refine ⟨Values.bIn p (biasOrg p t st (2 * u + w / 32)) (p.qOffset t.batch + t.row + 128 * st)
    t.head (2 * (w % 32)) ρ, Values.bIn p (biasOrg p t st (2 * u + w / 32))
    (p.qOffset t.batch + t.row + 128 * st) t.head (2 * (w % 32) + 1) ρ, ?_⟩
  apply List.ext_getElem?
  intro k
  by_cases hk : k < 4
  · rw [hbyte k hk, bvb, bvb]
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl <;> simp
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [bvb]; omega)]


omit hX ht hspin in
/-- A word-aligned location of the Bias buffer of stage `st` is a Bias word of some row of the
box (`biasLoc`). -/
theorem bias_decomp {c : Nat} {st : Fin 2} {l : Loc} (hc : Sh.Contains L c (.bias st) l)
    (hal : l.addr % 4 = 0) : ∃ ρ w, ρ < 128 ∧ w < 64 ∧ l = biasLoc L c st.val ρ w := by
  obtain ⟨h1, h2, h3 | ⟨hm, -⟩⟩ := hc
  · have hsb : L.sharedBase % 1024 = 0 := hp.shared.1
    simp only [Sh.base, Sh.size] at h3
    have hst := st.isLt
    set O := l.addr - (L.sharedBase + 166912 + 32768 * st.val) with hO
    have hx : O % 128 / 16 ^^^ O % 16384 / 128 % 8 < 8 :=
      bb_xor8 _ (by omega) _ (by omega)
    refine ⟨O % 16384 / 128, 32 * (O / 16384) + 4 * (O % 128 / 16 ^^^ O % 16384 / 128 % 8) +
      O % 16 / 4, by omega, by omega, ?_⟩
    have e1 : (32 * (O / 16384) + 4 * (O % 128 / 16 ^^^ O % 16384 / 128 % 8) + O % 16 / 4) % 32
        / 4 = O % 128 / 16 ^^^ O % 16384 / 128 % 8 := by omega
    have e2 : (O % 128 / 16 ^^^ O % 16384 / 128 % 8) ^^^ O % 16384 / 128 % 8 = O % 128 / 16 := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    obtain ⟨sp, cc, ad⟩ := l
    simp only at h1 h2 h3 hal hO
    subst h1 h2
    simp only [biasLoc, Sh.base, Nat.mod_eq_of_lt hst, e1, e2, Loc.mk.injEq, true_and]
    omega
  · cases hm

/-- **The softmax lanes' Bias words are accepted** (`TraceSoft.BiasWords`): a Bias read is
word-aligned in its stage's Bias buffer (`BldA.ev_bldA`), so it reads a word of some row of the
box (`bias_decomp`), whose bytes are those of two Bias elements (`bias_bytes`), which
`Softmax.biasOk` accepts (`Softmax.biasOk_two`). -/
theorem biasWords_of (htr : Frame.Tracked (Thread.ctl p L) X) (hmem : MemEvents p L X)
    (hts : TensorSources L m X) (hld : LdValues p L X (Thread.tileMap p L))
    {S : TraceSched.CollSched L} (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) :
    TraceSoft.BiasWords p L X := by
  intro h hh hs k c b cc pc a bs x hσ hsite he hreb
  have hw : warp L h < 8 := hs
  have hub : ∀ f, (⟨pc, .rd a bs⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨t0, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hub hσ
  obtain ⟨a', bs', hk, -, hcont, hal⟩ := TraceSoft.BldA.ev_bldA hp hw hat hsite hc hf hub
  simp only [Kind.rd.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  have hkl : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨t, hT⟩ :=
    TraceCross.soft_tile hp hX hS (hrb h hh) hh hw hkl hσ (by rw [hsite]; trivial)
  have hst : warp L h / 4 % 2 = softStage L h := by unfold softStage; omega
  obtain ⟨ρ, w, hρ, hw64, hloc⟩ := bias_decomp hp hcont hal
  simp only [hst] at hloc
  obtain ⟨o1, o2, rfl⟩ :=
    bias_bytes hp hX ht hspin htr hmem hts hld hh hs hT rfl hρ he hloc hw64
  exact Softmax.biasOk_two o1 o2 hreb

end
end PTX.Kernels.TmlFa4Fwd.Proof.Orders.Bias


/-! ## The softmax lanes' reads rebuild (`LocalUb.Soft.SoftReads`) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Orders.Bias
open PTX PTX.V5 Iface AsyncCopy

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A word of two Bias elements rebuilds. -/
theorem rebuild_two (o1 o2 : Option ℝ) :
    ∃ v, rebuild 3 (((biasValue o1).toBytes ++ (biasValue o2).toBytes).map some) = .ok v := by
  have h2 : List.range 2 = [0, 1] := rfl
  cases o1 <;> cases o2 <;>
  · simp only [biasValue, Value.toBytes, Value.bytes, FloatFmt.bytes, h2, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append]
    unfold rebuild
    simp only [Value.byteAt]
    unfold rebuild.halves
    simp [Value.bytes, FloatFmt.bytes, intByte, Value.toBytes, Value.byteAt, h2]
    first
      | (rw [Softmax.rb_bits4]; exact ⟨_, rfl⟩)
      | (simp only [Softmax.rb_mask2, Softmax.rb_bf2, bind, Except.bind, Functor.map,
           Except.map]
         exact ⟨_, rfl⟩)

/-- **The softmax lanes' reads rebuild** (`LocalUb.Soft.SoftReads`): the scan's and the request's
reads are input words, and the Bias reads two Bias elements the stage's copies wrote. -/
theorem softReads_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X)
    (hspin : ∀ w pc l q ok acq sc, X.get w = some ⟨pc, .wait l q ok acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit)
    (htr : Frame.Tracked (Thread.ctl p L) X) (hmem : MemEvents p L X)
    (hts : TensorSources L m X) (hld : LdValues p L X (Thread.tileMap p L))
    (hI : TraceScan.InputWords p X) (hK : TraceScan.Corr.InputWordsK p X)
    {S : TraceSched.CollSched L} (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k) :
    LocalUb.Soft.SoftReads p L X := by
  intro h hh hr k d pc a bs he hσ
  have hw : warp L h < 8 := by
    unfold Role.ofWarp at hr
    unfold Iface.warp
    unfold Thread.warp at hr
    split_ifs at hr; omega
  have hub : ∀ f, (⟨pc, .rd a bs⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨hF, hevS, hE⟩ := TraceSoft.fits_at hp hX hI hS hh hr hσ (hrb h hh k) he hub
  rcases TraceSoft.rd_site hevS rfl with ⟨b, c, hs⟩ | ⟨s, hs⟩ | hs | hs | hs
  · obtain ⟨t0, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hub hσ
    obtain ⟨a', bs', hk, -, hcont, hal⟩ := TraceSoft.BldA.ev_bldA hp hw hat hs hc hf hub
    simp only [Kind.rd.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    have hkl : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨t, hT⟩ :=
      TraceCross.soft_tile hp hX hS (hrb h hh) hh hw hkl hσ (by rw [hs]; trivial)
    have hst : warp L h / 4 % 2 = softStage L h := by unfold softStage; omega
    obtain ⟨ρ, w, hρ, hw64, hloc⟩ := bias_decomp hp hcont hal
    simp only [hst] at hloc
    obtain ⟨o1, o2, rfl⟩ :=
      bias_bytes hp hX ht hspin htr hmem hts hld hh hw hT rfl hρ he hloc hw64
    exact rebuild_two o1 o2
  all_goals try
    (have hs' : (TraceSoft.toE d).site = TraceSoft.siteE d.site := rfl
     rw [hs] at hs'
     simp only [TraceSoft.EvE, hs', TraceSoft.siteE] at hE
     exact LocalUb.GReads.wordRd_rebuild hI hK (LocalUb.GReads.epi_wordRd hp hF hE) he)
  obtain ⟨t0, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hσ
  rcases (TraceSoft.rd_ev hat hin.1 hc hf).2 hs with ⟨bs', hk'⟩ | ⟨f, hk'⟩
  · simp only [Kind.rd.injEq] at hk'
    obtain ⟨rfl, -⟩ := hk'
    rcases d with ⟨site, v, k', acc⟩
    simp only at hs
    subst hs
    simp only [TraceScan.Fits, TraceSoft.toE, TraceSoft.siteE] at hF
    obtain ⟨R, bal, hC, -⟩ := hF
    obtain ⟨i, hi, hib⟩ := TraceScan.chosen_W hp hC
    have hidx := TraceSoft.ukAddr_toNat (d := ⟨.uk, v, k', acc⟩) hp (by omega) hi
    exact LocalUb.GReads.wordRd_rebuild hI hK ⟨i, _, by rw [hidx], .inr ⟨by omega, rfl⟩⟩ he
  · cases hk'

end PTX.Kernels.TmlFa4Fwd.Proof.Orders.Bias
