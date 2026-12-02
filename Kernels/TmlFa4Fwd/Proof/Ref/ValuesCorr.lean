-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Trace
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorrSite
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.Tiles
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionDataV5
public import Kernels.TmlFa4Fwd.Proof.Protocol.Values.Stats
import Kernels.TmlFa4Fwd.Proof.Ref.LocalMem
import Lemmas.Exec.Order.ReadSame

public section

/-! # The correction lanes' values (`Ref/ValuesCorr.lean`)

The fields of `Iface.CorrValues` for the tile map `Thread.tileMap`, from the correction data
machine (`Correction.Data`), under the lane-local input premise `CorrIn` (CR-WP5-1: the data
machine stops following a lane on a non-FP32 load, a factor word that is neither FP32 nor the
bits of one, a non-FP32 or negative row sum, or a non-FP32 maximum).

* tracking (`code_of_ctl`): under `CorrIn` the data machine follows the lane wherever the control
  machine does;
* the statistics syncs (`bars_eq`, `post_bars`): the lane's CTA-barrier schedule
  (`TraceScan.Corr.barRow`) counts the syncs of each stage; at a final site they are `t.n + 1`;
* the history of a data state (`Hist`, `hist`): the factor, accumulator chunk, row sum and final
  chunk a state holds were read by earlier events;
* the final reads of both stages and the LSE guards (`Hist2`, `hist2`), the words of a final
  state are its tile's (`post_tile`), the LSE address (`lse_num`) and value (`lseSel_val`);
* the LSE stores before the exit (`Done`, `done`, `exit_late`);
* the fields: `rescale_of`, `rescale_ld_of`, `final_round_of`, `final_of`, `factor_rd_of`,
  `lse_of`, `lse_done_of`, `skip_of` (the ballot of a factor below one is nonzero, so the round
  stores every chunk before its P-full arrival), and `corrValues_of`. The schedule premises are
  bundled as `Sched`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.ValuesCorr
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Correction
open PTX.Kernels.TmlFa4Fwd.Proof.TraceCorr (cnt vec Ob cnt_arrs cnt_polls pArr_eq fin2)

noncomputable section

/-- The event conditions under which the data machine steps where the control machine does. -/
private def Keep (d : Correction.D) (e : Event) : Prop :=
  match d.site with
  | .rld _ _ => ∀ a vals sh, e.kind = .tc (.ld a vals sh) → d.k = 0 ∧ (flN 16 vals).isSome
  | .fld _ _ => ∀ a vals sh, e.kind = .tc (.ld a vals sh) → (flN 8 vals).isSome
  | .rscale _ => ∀ a bs, e.kind = .rd a bs → ∃ s : Sc, rebuild 3 bs = .ok s.val
  | .fsum _ => ∀ a bs, e.kind = .rd a bs → ∃ x, 0 ≤ x ∧ rebuild 3 bs = .ok (fv x)
  | .fmax _ => ∀ a bs, e.kind = .rd a bs → ∃ x : Mx, rebuild 3 bs = .ok (mxVal x)
  | .fdone 1 1 => 0 ≤ d.v.rs0 ∧ 0 ≤ d.v.rs1
  | .lse 0 => 0 ≤ d.v.rs1
  | _ => True

private theorem word32_some {v : Value} {f : BitVec 64 → D} {y : Option D}
    (h : word32 v f = some y) (hy : y.isSome) : ∃ x, v = .bits 32 x := by
  unfold word32 at h; split at h
  · exact ⟨_, rfl⟩
  · cases h; simp at hy

private theorem keep {p : Params} {L : Launch} {g : Nat} {d : Correction.D} {e : Event}
    {c : Control.D} (h : Control.succ p L g (Control.erase d) e = some (some c))
    (hk : Keep d e) : ∃ d', succ p L g d e = some (some d') := by
  rcases d with ⟨s, v, k⟩
  obtain ⟨pc, kd⟩ := e
  cases s
  all_goals
    simp only [Control.succ, Control.erase, Control.D.scheduler, Control.V.scheduler] at h
  all_goals try (simp only [succ]; exact ⟨_, rfl⟩)
  case word | q0 | q1 | uk =>
    simp only [succ] at h ⊢
    cases kd <;> simp at h ⊢
    obtain ⟨a, ha, -⟩ := h
    split at ha
    · obtain ⟨x, rfl⟩ := word32_some ha (by simp)
      simp [word32]
    · cases ha
  case down | up | total | pre =>
    simp only [succ] at h ⊢
    cases kd <;> simp at h ⊢
    obtain ⟨a, ha, -⟩ := h
    obtain ⟨x, rfl⟩ := word32_some ha (by simp)
    simp [word32]
  case vote | rvote | fw | wend =>
    simp only [succ] at h ⊢
    cases kd <;> simp at h ⊢
  case exit => simp [succ] at h
  case arr j | nb j =>
    fin_cases j <;> simp only [succ] <;> exact ⟨_, rfl⟩
  case rarr | fdone | lse =>
    simp only [succ, Keep] at hk ⊢
    split <;> simp_all
  case rldw | rst | fst =>
    simp only [succ] at h ⊢
    split_ifs at h ⊢ <;> simp_all
  case rscale =>
    cases kd <;> simp [succ] at h ⊢
    obtain ⟨s, hs⟩ := hk _ _ rfl
    rw [hs]
    cases s <;> simp [scale32]
  case fsum =>
    cases kd <;> simp [succ] at h ⊢
    obtain ⟨x, -, hs⟩ := hk _ _ rfl
    rw [hs]
    simp [real32]
  case fmax =>
    cases kd <;> simp [succ] at h ⊢
    obtain ⟨x, hs⟩ := hk _ _ rfl
    rw [hs]
    simp only [max32]
    exact ⟨_, dite_eq_left ⟨x, rfl⟩⟩
  case rld =>
    cases kd <;> simp [succ] at h ⊢
    rename_i tk
    cases tk <;> simp at h ⊢
    obtain ⟨hk0, hk1⟩ := hk _ _ _ rfl
    obtain ⟨xs, hx⟩ := Option.isSome_iff_exists.mp hk1
    simp only at hk0
    subst hk0
    simp [hx]
  case fld =>
    cases kd <;> simp [succ] at h ⊢
    rename_i tk
    cases tk <;> simp at h ⊢
    obtain ⟨xs, hx⟩ := Option.isSome_iff_exists.mp (hk _ _ _ rfl)
    simp [hx]
  case tiles late =>
    cases kd <;> simp [succ] at h ⊢
    obtain ⟨a, ha, -⟩ := h
    split at ha
    · rename_i x
      cases late
      · simp only [Bool.false_eq_true, ↓reduceIte, afterTiles, D.mk', D.ite] at ha ⊢
        split_ifs at ha ⊢ <;> simp_all
      · simp
    · cases ha


/-- The row sums of a state. -/
private abbrev rsP (d : Correction.D) : ℝ × ℝ := (d.v.rs0, d.v.rs1)

private theorem word32_inv {v : Value} {f : BitVec 64 → Correction.D} {d' : Correction.D}
    (h : word32 v f = some (some d')) : ∃ x, d' = f x := by
  unfold word32 at h; split at h
  · exact ⟨_, (Option.some.inj (Option.some.inj h)).symm⟩
  · cases h

section rs
variable {p : Params} {L : Launch} {g : Nat}

private theorem scanExit_rs (late : Bool) (d : Correction.D) (gx cur : BitVec 64) :
    rsP (scanExit p late d gx cur) = rsP d := by
  simp only [scanExit, D.ite, scAt, D.mk']; split_ifs <;> rfl
private theorem loopHead_rs (late : Bool) (d : Correction.D) (grp acc : BitVec 64) :
    rsP (loopHead p L g late d grp acc) = rsP d := by
  simp only [loopHead, D.ite, scAt, D.mk']; split_ifs <;> simp [scanExit_rs]
private theorem afterTotal_rs (k : Epilogue.Scan) (d : Correction.D) (x : BitVec 64) :
    rsP (afterTotal p L g k d x) = rsP d := by
  cases k <;> simp only [afterTotal, D.ite] <;> split_ifs <;>
    simp [scanExit_rs, loopHead_rs, scAt, D.mk']
private theorem passStart_rs (late : Bool) (d : Correction.D) :
    rsP (passStart p L g late d) = rsP d := by
  simp only [passStart, D.ite, scAt, D.mk']; split_ifs <;> rfl
private theorem enterRounds_rs (d : Correction.D) : rsP (enterRounds p L g d) = rsP d := by
  simp only [enterRounds, D.ite, D.mk']; split_ifs <;> rfl
private theorem roundEnd_rs (d : Correction.D) : rsP (roundEnd d) = rsP d := by
  simp only [roundEnd, D.ite, D.mk']; split_ifs <;> rfl
private theorem afterVote_rs (st : Fin 2) (d : Correction.D) (b : BitVec 64) :
    rsP (afterVote st d b) = rsP d := by
  fin_cases st <;> simp only [afterVote, D.ite, D.mk', setB] <;> split_ifs <;> rfl
private theorem afterFinal_rs (d : Correction.D) : rsP (afterFinal p L g d) = rsP d := by
  simp only [afterFinal, D.ite, D.mk']; split_ifs <;> simp [passStart_rs]
private theorem afterLse_rs (h : Fin 2) (d : Correction.D) : rsP (afterLse p L g d h) = rsP d := by
  fin_cases h <;> simp only [afterLse, D.ite, D.mk'] <;> (try split_ifs) <;> simp [passStart_rs]
private theorem afterTiles_rs {d d' : Correction.D} {x : BitVec 64}
    (h : afterTiles p L g d x = some d') :
    rsP d' = rsP d := by
  simp only [afterTiles, D.ite, D.mk'] at h
  split_ifs at h <;> cases h <;> rfl
end rs

/-- Only the row-sum reads change the row sums, to nonnegative values. -/
private theorem rs_step {p : Params} {L : Launch} {g : Nat} {d d' : Correction.D} {e : Event}
    (h : succ p L g d e = some (some d')) (hk : Keep d e)
    (h0 : 0 ≤ d.v.rs0 ∧ 0 ≤ d.v.rs1) : 0 ≤ d'.v.rs0 ∧ 0 ≤ d'.v.rs1 := by
  suffices hs : rsP d' = rsP d ∨ 0 ≤ d'.v.rs0 ∧ 0 ≤ d'.v.rs1 by
    rcases hs with hs | hs
    · simp only [rsP, Prod.mk.injEq] at hs; rw [hs.1, hs.2]; exact h0
    · exact hs
  rcases d with ⟨s, v, k⟩
  obtain ⟨pc, kd⟩ := e
  cases s
  all_goals simp only [succ] at h
  all_goals try (cases h; exact .inl rfl)
  case word | q0 | q1 | uk =>
    left
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · obtain ⟨x, rfl⟩ := word32_inv h; rfl
    · cases h
  case down | up | total | pre =>
    left
    cases kd <;> simp only [reduceCtorEq] at h
    obtain ⟨x, rfl⟩ := word32_inv h
    first | rfl | exact afterTotal_rs _ _ _ | (split <;> rfl)
  case exit => cases h
  case arr | nb | rarr | fdone | lse =>
    left
    split at h <;> (try contradiction) <;> (try split_ifs at h) <;>
      (try simp only [Option.some.injEq, reduceCtorEq] at h) <;> (try subst h) <;>
      first | rw [passStart_rs] | rw [enterRounds_rs] | rw [roundEnd_rs] |
        rw [afterFinal_rs] | rw [afterLse_rs] | rfl
  case vote | rvote | fw | wend =>
    left
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    simp only [afterVote_rs, D.ite, scAt, D.mk']
    try (split_ifs <;> rfl)
  case tiles =>
    left
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · split_ifs at h
      · cases h; rfl
      · obtain ⟨d1, hd1, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        exact afterTiles_rs hd1
    · cases h
  case rldw | rst | fst =>
    left
    split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl
  case rscale st =>
    left
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i val _
      unfold scale32 at h
      split at h <;> (try split_ifs at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
        subst h <;> fin_cases st <;> rfl
    · cases h
  case rld | fld =>
    left
    try split_ifs at h
    all_goals try (simp only [Option.some.injEq, reduceCtorEq] at h)
    all_goals (cases kd <;> try simp only [reduceCtorEq] at h)
    all_goals (rename_i tk; cases tk <;> try simp only [reduceCtorEq] at h)
    all_goals (split at h <;> (try simp only [Option.some.injEq, reduceCtorEq] at h))
    all_goals (subst h; rfl)
  case fsum st =>
    right
    cases kd <;> simp only [reduceCtorEq] at h
    obtain ⟨x, hx, hr⟩ := hk _ _ rfl
    rw [hr] at h
    simp only [real32, Option.some.injEq] at h
    subst h
    fin_cases st <;> simp [setRs, hx, h0.1, h0.2]
  case fmax st =>
    left
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · unfold max32 at h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      subst h; fin_cases st <;> rfl
    · cases h

/-! ## The rescale window -/

/-- The stage of a site of a rescale window (after the stage's factor read, through its stores). -/
private def winSt : Site → Option (Fin 2)
  | .rvote st | .rld st _ | .rldw st _ | .rst st _ => some st
  | _ => none

section win
variable {p : Params} {L : Launch} {g : Nat}

private theorem scanExit_win (late : Bool) (d : Correction.D) (gx cur : BitVec 64) :
    winSt (scanExit p late d gx cur).site = none := by
  simp only [scanExit, D.ite, scAt, D.mk']; split_ifs <;> rfl
private theorem loopHead_win (late : Bool) (d : Correction.D) (grp acc : BitVec 64) :
    winSt (loopHead p L g late d grp acc).site = none := by
  simp only [loopHead, D.ite, scAt, D.mk']; split_ifs <;> first | exact scanExit_win _ _ _ _ | rfl
private theorem afterTotal_win (k : Epilogue.Scan) (d : Correction.D) (x : BitVec 64) :
    winSt (afterTotal p L g k d x).site = none := by
  cases k <;> simp only [afterTotal, D.ite] <;> split_ifs <;>
    first | exact scanExit_win _ _ _ _ | exact loopHead_win _ _ _ _
private theorem passStart_win (late : Bool) (d : Correction.D) :
    winSt (passStart p L g late d).site = none := by
  simp only [passStart, D.ite, scAt, D.mk']; split_ifs <;> rfl
private theorem enterRounds_win (d : Correction.D) : winSt (enterRounds p L g d).site = none := by
  simp only [enterRounds, D.ite, D.mk']; split_ifs <;> rfl
private theorem roundEnd_win (d : Correction.D) : winSt (roundEnd d).site = none := by
  simp only [roundEnd, D.ite, D.mk']; split_ifs <;> rfl
private theorem afterFinal_win (d : Correction.D) : winSt (afterFinal p L g d).site = none := by
  simp only [afterFinal, D.ite, D.mk']; split_ifs <;> first | exact passStart_win _ _ | rfl
private theorem afterLse_win (h : Fin 2) (d : Correction.D) :
    winSt (afterLse p L g d h).site = none := by
  fin_cases h <;> simp only [afterLse, D.ite, D.mk'] <;> (try split_ifs) <;>
    first | exact passStart_win _ _ | rfl
private theorem afterTiles_win {d d' : Correction.D} {x : BitVec 64}
    (h : afterTiles p L g d x = some d') :
    winSt d'.site = none := by
  simp only [afterTiles, D.ite, D.mk'] at h
  split_ifs at h <;> cases h <;> rfl
private theorem afterVote_s (st : Fin 2) (d : Correction.D) (b : BitVec 64) :
    sOf (afterVote st d b).v = sOf d.v := by
  funext s'
  fin_cases st <;> simp only [afterVote, D.ite, D.mk', setB] <;> split_ifs <;>
    fin_cases s' <;> rfl
end win

private theorem sOf_xs (v : V) (f : Nat → ℝ) : sOf { v with xs := f } = sOf v := by
  funext s; fin_cases s <;> rfl

/-- **The predecessor of a window state**: the stage's factor read, or a window state of the
same stage with the same factor. -/
private theorem win_pred {p : Params} {L : Launch} {g : Nat} {d d' : Correction.D} {e : Event}
    {st : Fin 2} (h : succ p L g d e = some (some d')) (hw : winSt d'.site = some st) :
    d.site = .rscale st ∨ (winSt d.site = some st ∧ sOf d'.v st = sOf d.v st) := by
  rcases d with ⟨s, v, k⟩
  obtain ⟨pc, kd⟩ := e
  cases s
  all_goals simp only [succ] at h
  all_goals try (cases h; simp [winSt] at hw)
  case word | q0 | q1 | uk =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · obtain ⟨x, rfl⟩ := word32_inv h; simp [winSt] at hw
    · cases h
  case up k0 j =>
    cases kd <;> simp only [reduceCtorEq] at h
    obtain ⟨x, rfl⟩ := word32_inv h
    obtain ⟨_ | _ | _ | _ | _ | n, hn⟩ := j <;> simp [winSt, scAt] at hw
    omega
  case pre late =>
    cases kd <;> simp only [reduceCtorEq] at h
    obtain ⟨x, rfl⟩ := word32_inv h
    cases late <;> simp [winSt, scAt] at hw
  case down | total =>
    cases kd <;> simp only [reduceCtorEq] at h
    obtain ⟨x, rfl⟩ := word32_inv h
    first | (rw [afterTotal_win] at hw; cases hw) | (simp [winSt] at hw)
  case exit => cases h
  case arr | nb | rarr | fdone | lse =>
    split at h <;> (try contradiction) <;> (try split_ifs at h) <;>
      (try simp only [Option.some.injEq, reduceCtorEq] at h) <;> (try subst h) <;>
      first | (rw [passStart_win] at hw; cases hw) | (rw [enterRounds_win] at hw; cases hw) |
        (rw [roundEnd_win] at hw; cases hw) | (rw [afterFinal_win] at hw; cases hw) |
        (rw [afterLse_win] at hw; cases hw) | (simp [winSt] at hw)
  case vote | fw | wend =>
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    simp only [D.ite, scAt, D.mk'] at hw
    split_ifs at hw <;> simp [winSt] at hw
  case rvote st0 =>
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    right
    have : st0 = st := by
      simp only [afterVote, D.ite, D.mk'] at hw
      split_ifs at hw <;> simp [winSt] at hw
      exact hw
    subst this
    exact ⟨rfl, congrFun (afterVote_s _ _ _) _⟩
  case tiles =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · split_ifs at h
      · cases h; simp [winSt] at hw
      · obtain ⟨d1, hd1, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        rw [afterTiles_win hd1] at hw; cases hw
    · cases h
  case rldw | rst | fst =>
    split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp_all [winSt]
  case rscale st0 =>
    left
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · unfold scale32 at h
      split at h <;> (try split_ifs at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
        subst h <;> simp_all [winSt]
    · cases h
  case rld | fld =>
    try split_ifs at h
    all_goals try (simp only [Option.some.injEq, reduceCtorEq] at h)
    all_goals (cases kd <;> try simp only [reduceCtorEq] at h)
    all_goals (rename_i tk; cases tk <;> try simp only [reduceCtorEq] at h)
    all_goals (split at h <;> (try simp only [Option.some.injEq, reduceCtorEq] at h))
    all_goals subst h
    all_goals first
      | (simp only [winSt, Option.some.injEq] at hw; subst hw
         exact .inr ⟨rfl, congrFun (sOf_xs _ _) _⟩)
      | (simp [winSt] at hw)
  case fsum | fmax =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · first | (unfold real32 at h) | (unfold max32 at h)
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      subst h; simp [winSt] at hw
    · cases h

/-- The predecessor of a window state at its own site: the factor read before a ballot, the load
before its wait, the wait before its store. -/
private theorem win_site {p : Params} {L : Launch} {g : Nat} {d d' : Correction.D} {e : Event}
    {st : Fin 2} (h : succ p L g d e = some (some d')) (hw : winSt d'.site = some st) :
    (d'.site = .rvote st → d.site = .rscale st ∧
      ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (sOf d'.v st).val) ∧
    (∀ c, d'.site = .rldw st c → d.site = .rld st c ∧
      ∃ a vals sh, e.kind = .tc (.ld a vals sh) ∧ flN 16 vals = some d'.v.xs) ∧
    (∀ c, d'.site = .rst st c → d.site = .rldw st c ∧ d'.v = d.v) := by
  rcases win_pred h hw with hs | ⟨hs, -⟩
  · rcases d with ⟨s, v, k⟩
    obtain ⟨pc, kd⟩ := e
    simp only at hs
    subst hs
    simp only [succ] at h
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i val hval
      unfold scale32 at h
      split at h <;> (try split_ifs at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
        subst h
      · refine ⟨fun _ => ⟨rfl, _, _, rfl, ?_⟩, fun c hc => ?_, fun c hc => ?_⟩
        · rw [hval]; fin_cases st <;> rfl
        all_goals simp at hc
      · rename_i hx
        refine ⟨fun _ => ⟨rfl, _, _, rfl, ?_⟩, fun c hc => ?_, fun c hc => ?_⟩
        · rw [hval, hx]; fin_cases st <;> rfl
        all_goals simp at hc
    · cases h
  · rcases d with ⟨s, v, k⟩
    obtain ⟨pc, kd⟩ := e
    cases s <;> simp only [winSt, reduceCtorEq] at hs
    all_goals simp only [succ] at h
    case rvote st0 =>
      cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
      subst h
      simp only [afterVote, D.ite, D.mk']
      split_ifs <;> simp
    case rld st0 c0 =>
      split_ifs at h
      · cases kd <;> try simp only [reduceCtorEq] at h
        rename_i tk; cases tk <;> try simp only [reduceCtorEq] at h
        split at h <;> try simp only [Option.some.injEq, reduceCtorEq] at h
        subst h
        simp only [Option.some.injEq] at hs
        subst hs
        refine ⟨fun h => by simp at h, fun c hc => ?_, fun c h => by simp at h⟩
        simp only [Site.rldw.injEq] at hc
        obtain ⟨-, rfl⟩ := hc
        rename_i heq
        exact ⟨rfl, _, _, _, rfl, heq⟩
      · cases h
    case rldw st0 c0 =>
      split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      subst h
      simp only [Option.some.injEq] at hs
      subst hs
      refine ⟨fun h => by simp at h, fun c h => by simp at h, fun c hc => ?_⟩
      simp only [Site.rst.injEq] at hc
      obtain ⟨-, rfl⟩ := hc
      exact ⟨rfl, rfl⟩
    case rst st0 c0 =>
      split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> simp

/-! ## Following the lane on the data machine -/

open Iface in
/-- **The inputs of correction lane `g` before its event `k`** (CR-WP5-1): its accumulator loads
are FP32, its factor reads are FP32 or the bits of one, its final row-sum reads (after `t.n + 1`
statistics syncs) are nonnegative FP32, and its row-maximum reads are an FP32 encoding of an
extended real below `+∞` (`Correction.mxVal`: a padding row may store `-∞`). -/
@[expose] def CorrIn (L : Launch) (X : Execution) (T : TileMap) (g k : Nat) : Prop :=
  (∀ i < k, ∀ pc a vals sh, At X g i ⟨pc, .tc (.ld a vals sh)⟩ →
    ∀ v ∈ vals, ∃ x, v = .float .f32 x) ∧
  (∀ i < k, ∀ ra st bs, st < 2 → At X g i ⟨ra, statRd L g st 0 bs⟩ → ∃ f, ReadsScale bs f) ∧
  (∀ i < k, ∀ ra st bs t, st < 2 → At X g i ⟨ra, statRd L g st 0 bs⟩ → T (cta L g) = some t →
    bars X g i (statId st (warp L g - 8)) = t.n + 1 → ∃ x, 0 ≤ x ∧ ReadsF32 bs x) ∧
  (∀ i < k, ∀ ra st bs, st < 2 → At X g i ⟨ra, statRd L g st 1 bs⟩ →
    ∃ x : Correction.Mx, rebuild 3 bs = .ok (Correction.mxVal x))

open Iface in
/-- The lane's final row-sum reads (`.fsum st`) before event `k` follow `t.n + 1` syncs of the
CTA's tile (the tile link of the scan, `Ref/TraceScanCorr`). -/
private def FinSync (p : Params) (L : Launch) (X : Execution) (T : TileMap) (g k : Nat) :
    Prop :=
  ∀ j < k, ∀ (dc : Correction.Control.D) (st : Fin 2),
    V5.Frame.stateAt (Thread.ctl p L) X g j = some (some (.inr ⟨.correction, dc⟩)) →
    dc.site = .fsum st →
    ∃ t, T (cta L g) = some t ∧ bars X g j (statId st.val (warp L g - 8)) = t.n + 1

/-- The row sums of a correction state of the thread machine are nonnegative. -/
private def RsOk (p : Params) (L : Launch) (g : Nat) : (Thread.code p L g).D → Prop
  | .inr ⟨.correction, d⟩ => 0 ≤ (d : Correction.D).v.rs0 ∧ 0 ≤ (d : Correction.D).v.rs1
  | _ => True

private theorem flN_some {n : Nat} {vals : List Value} (hl : vals.length = n)
    (hf : ∀ v ∈ vals, ∃ x, v = .float .f32 x) : (flN n vals).isSome := by
  have hall : ((List.range n).all fun i => (fl32 (vals.getD i (.pred false))).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro i hi
    have hi' : i < vals.length := by omega
    obtain ⟨x, hx⟩ := hf _ (List.getElem_mem hi')
    simp [List.getD, hi', hx, fl32]
  simp only [flN, hall, ↓reduceIte, Option.isSome_some]

private theorem rebuild_scale {bs : List (Option Byte)} {f : ℝ} (h : Iface.ReadsScale bs f) :
    ∃ s : Sc, rebuild 3 bs = .ok s.val := by
  rcases h with h | ⟨-, h⟩
  · refine ⟨.num f, ?_⟩
    rw [h]; exact PTX.V5.Core.rebuild_scalar (by simp [Value.bytes, FloatFmt.bytes]) rfl
  · refine ⟨.one, ?_⟩
    rw [h]; exact PTX.V5.Core.rebuild_scalar (by simp [Value.bytes]) rfl

private theorem rebuild_f32 {bs : List (Option Byte)} {x : ℝ} (h : Iface.ReadsF32 bs x) :
    rebuild 3 bs = .ok (fv x) := by
  rw [h]; exact PTX.V5.Core.rebuild_scalar (by simp [Value.bytes, FloatFmt.bytes]) rfl

private theorem role_corr {L : Launch} {g : Nat} (hw : Iface.IsCorr L g) :
    Role.ofWarp (Thread.warp L g) = .correction := by
  unfold Iface.IsCorr Iface.warp at hw
  unfold Role.ofWarp Thread.warp
  split_ifs <;> first | rfl | omega

section Track
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {T : Iface.TileMap}
open Iface

/-- The event conditions of `Keep` at a followed correction state, from the inputs. -/
private theorem keep_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k j : Nat}
    (hin : CorrIn L X T g k) (hfin : FinSync p L X T g k) (hj : j < k) {d : Correction.D}
    {e : Event} (hs : V5.Frame.stateAt (Thread.code p L) X g j =
      some (some (.inr ⟨.correction, d⟩)))
    (he : X.get (g, j) = some e) (hok : 0 ≤ d.v.rs0 ∧ 0 ≤ d.v.rs1) : Keep d e := by
  rcases d with ⟨site, v, kk⟩
  obtain ⟨pc, kd⟩ := e
  cases site
  all_goals simp only [Keep]
  case rld st c =>
    intro a vals sh hk
    cases hk
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires_code hp hX he (fun x hx => by cases hx) hs
    obtain ⟨vals', hl, hk⟩ := TraceCorrSite.ev_rld hp hat.1 hinv hc hf (fun x hx => by cases hx)
      (st := st) (c := c) rfl
    simp only [Kind.tc.injEq, TcKind.ld.injEq] at hk
    obtain ⟨-, rfl, -⟩ := hk
    refine ⟨?_, flN_some hl (hin.1 j hj pc _ _ _ he)⟩
    rcases hinv with h | h
    · exact h
    · exact absurd h (by simp [Site.midOk])
  case fld st c =>
    intro a vals sh hk
    cases hk
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires_code hp hX he (fun x hx => by cases hx) hs
    obtain ⟨vals', hl, hk⟩ := TraceCorrSite.ev_fld hp hat.1 hc hf (fun x hx => by cases hx)
      (st := st) (j := c) rfl
    simp only [Kind.tc.injEq, TcKind.ld.injEq] at hk
    obtain ⟨-, rfl, -⟩ := hk
    exact flN_some hl (hin.1 j hj pc _ _ _ he)
  case rscale st =>
    intro a bs hk
    cases hk
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires_code hp hX he (fun x hx => by cases hx) hs
    obtain ⟨bs', hk⟩ := TraceCorrSite.ev_stat hp hat.1 hinv hc hf (fun x hx => by cases hx)
      (st := st) (.inl rfl)
    simp only [Iface.statRd, TraceCorrSite.statN, Kind.rd.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    obtain ⟨f, hf⟩ := hin.2.1 j hj pc st.val bs st.isLt he
    exact rebuild_scale hf
  case fsum st =>
    intro a bs hk
    cases hk
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires_code hp hX he (fun x hx => by cases hx) hs
    obtain ⟨bs', hk⟩ := TraceCorrSite.ev_stat hp hat.1 hinv hc hf (fun x hx => by cases hx)
      (st := st) (.inr (.inl rfl))
    simp only [Iface.statRd, TraceCorrSite.statN, Kind.rd.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    obtain ⟨tl, hT, hb⟩ := hfin j hj _ st (Thread.ctl_of_code_inr hs) rfl
    obtain ⟨x, hx, hr⟩ := hin.2.2.1 j hj pc st.val bs tl st.isLt he hT hb
    exact ⟨x, hx, rebuild_f32 hr⟩
  case fmax st =>
    intro a bs hk
    cases hk
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires_code hp hX he (fun x hx => by cases hx) hs
    obtain ⟨bs', hk⟩ := TraceCorrSite.ev_stat hp hat.1 hinv hc hf (fun x hx => by cases hx)
      (st := st) (.inr (.inr rfl))
    simp only [Iface.statRd, TraceCorrSite.statN, Kind.rd.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact hin.2.2.2 j hj pc st.val bs st.isLt he
  all_goals (split <;> simp_all)

/-- One step of the value machine where the control machine steps. -/
private theorem step_keep (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k j : Nat}
    (hw : IsCorr L g) (hin : CorrIn L X T g k) (hfin : FinSync p L X T g k) (hj : j < k)
    {s : (Thread.code p L g).D}
    (hs : V5.Frame.stateAt (Thread.code p L) X g j = some (some s)) {e : Event}
    (he : X.get (g, j) = some e) (hok : RsOk p L g s) {σ' : (Thread.ctl p L g).D}
    (hn : (Thread.ctl p L g).next (Thread.erase p L g s) e = some (some σ')) :
    ∃ s', (Thread.code p L g).next s e = some (some s') ∧ RsOk p L g s' := by
  cases s with
  | inl s0 =>
    change ((Startup.code p L g).next s0 e).map (Option.map _) = _ at hn
    rcases h0 : (Startup.code p L g).next s0 e with _ | _ | s1 <;> rw [h0] at hn <;>
      simp at hn
    refine ⟨SiteMachine.enter (Startup.code p L g) (Thread.role p L g) (Thread.exit L g) s1,
      ?_, ?_⟩
    · change ((Startup.code p L g).next s0 e).map (Option.map _) = _
      rw [h0]; rfl
    · unfold SiteMachine.enter
      split
      · rename_i i _
        cases i <;> simp [RsOk]
      · trivial
  | inr a =>
    obtain ⟨i, d⟩ := a
    have hi := Thread.no_stub_code hp hX (V5.Frame.lt_of_get hX he) hs
    rw [role_corr hw] at hi
    subst hi
    change (Control.succ p L g (Control.erase d) e).map (Option.map _) = _ at hn
    rcases h0 : Control.succ p L g (Control.erase d) e with _ | _ | c <;> rw [h0] at hn <;>
      simp at hn
    have hok' : 0 ≤ d.v.rs0 ∧ 0 ≤ d.v.rs1 := hok
    have hk := keep_at hp hX hin hfin hj hs he hok'
    obtain ⟨d', hd'⟩ := keep h0 hk
    refine ⟨.inr ⟨.correction, d'⟩, ?_, rs_step hd' hk hok'⟩
    change (succ p L g d e).map (Option.map _) = _
    rw [hd']; rfl

/-- **The data machine keeps a correction lane whose inputs are good**: at every index `j ≤ k`
the value machine follows the lane wherever the control machine does, at a state erasing to the
control state, with nonnegative row sums. -/
private theorem code_of_ctl (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat}
    (hw : IsCorr L g) (hin : CorrIn L X T g k) (hfin : FinSync p L X T g k) :
    ∀ j ≤ k, ∀ σ, V5.Frame.stateAt (Thread.ctl p L) X g j = some (some σ) →
      ∃ s, V5.Frame.stateAt (Thread.code p L) X g j = some (some s) ∧
        Thread.erase p L g s = σ ∧ RsOk p L g s := by
  intro j
  induction j with
  | zero =>
    intro _ σ hσ
    rw [V5.Frame.stateAt_zero] at hσ ⊢
    obtain rfl := Option.some.inj (Option.some.inj hσ)
    exact ⟨_, rfl, rfl, trivial⟩
  | succ j ih =>
    intro hj σ' hσ'
    rcases Thread.step_of hσ' with ⟨hl, h0⟩ | ⟨σ, e, hσ, he, hn⟩
    · obtain ⟨s, hs, hse, hok⟩ := ih (by omega) σ' h0
      refine ⟨s, ?_, hse, hok⟩
      rw [V5.Frame.stateAt_of_le (by omega)] at hs ⊢
      exact hs
    · have hj' : j < k := by omega
      obtain ⟨s, hs, rfl, hok⟩ := ih (by omega) σ hσ
      have hs1 := V5.Frame.stateAt_succ (C := Thread.code p L) (X := X) (g := g) (k := j) he
      rw [hs] at hs1
      obtain ⟨s', hn', hok'⟩ : ∃ s', (Thread.code p L g).next s e = some (some s') ∧
          RsOk p L g s' := step_keep hp hX hw hin hfin hj' hs he hok hn
      have hc : V5.Frame.stateAt (Thread.code p L) X g (j + 1) = some (some s') := by
        rw [hs1]; exact hn'
      refine ⟨s', hc, ?_, hok'⟩
      have := Thread.ctl_of_code hc
      rw [hσ'] at this
      exact (Option.some.inj (Option.some.inj this)).symm
/-- An event that is neither a CTA-barrier arrival nor an mbarrier arrival leaves the counts. -/
private theorem quiet_counts {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hq : (∀ i, Execution.isBarId i e = false) ∧ ∀ ml, V5.arrivesOn ml e = false) :
    (∀ i, bars X g (k + 1) i = bars X g k i) ∧ ∀ b : Mb, arrs L X g (k + 1) b = arrs L X g k b := by
  refine ⟨fun i => ?_, fun b => ?_⟩
  · unfold bars pre; rw [Thread.countP_succ he]; simp [hq.1 i]
  · unfold arrs pre V5.arrivals; rw [Thread.countP_succ he]; simp [hq.2]

/-- The events of a rescale window are neither barrier arrivals nor mbarrier arrivals. -/
private theorem win_quiet (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat}
    {d : Correction.D} {st : Fin 2} (hw : winSt d.site = some st)
    (hs : V5.Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.correction, d⟩)))
    {e : Event} (he : X.get (g, k) = some e) :
    (∀ i, Execution.isBarId i e = false) ∧ ∀ ml, V5.arrivesOn ml e = false := by
  obtain ⟨pc, kd⟩ := e
  by_cases hub : ∀ f, kd ≠ .ub f
  · obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires_code hp hX he hub hs
    have hE := Correction.Data.shape hp hat hinv hc hf hub
    rcases d with ⟨s, v, k'⟩
    cases s <;> simp only [winSt, reduceCtorEq] at hw <;> simp only [Ev] at hE
    all_goals
      refine ⟨fun i => ?_, fun ml => ?_⟩ <;>
      simp only [Execution.isBarId, V5.arrivesOn, sourceArrive] <;> split <;> simp_all
  · simp only [not_forall, not_not] at hub
    obtain ⟨f, rfl⟩ := hub
    exact ⟨fun _ => rfl, fun _ => rfl⟩

end Track


/-! ## The statistics syncs of a correction lane (from its CTA-barrier schedule) -/

section Bars
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : TraceSched.CollSched L}
  {pr : Nat → Nat → Bool}
open Iface

/-- The schedule premises of the correction warps. -/
@[expose] def Sched (p : Params) (L : Launch) (X : Execution) (S : TraceSched.CollSched L)
    (pr : Nat → Nat → Bool) : Prop :=
  TraceScan.InputWords p X ∧ TraceScan.Corr.InputWordsK p X ∧
    TraceScan.Follows L S .correction (TraceScan.Corr.corrColl p L pr)
      (TraceScan.Corr.corrTotal p L) ∧
    ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k

private theorem isBarEv_of {id : Nat} {e : Event} (h : Execution.isBarId id e = true) :
    isBarEv e = true := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp_all [Execution.isBarId, isBarEv]

/-- Every CTA-barrier event of a correction lane is its ordinal's `corrBar`. -/
private theorem bar_key (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hsc : Sched p L X S pr) {g : Nat}
    (hg : g < L.threads) (hw : IsCorr L g) {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hb : isBarEv e = true) :
    e.kind = TraceScan.Corr.corrBar p L (cta L g) (Thread.warp L g)
      ((pre X g k).countP isBarEv) := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by
    obtain ⟨pc, kd⟩ := e; simp only at h; subst h; simp [isBarEv] at hb
  rcases Thread.start_or_role hp hX ht he hub with hs | hq
  · obtain ⟨hk, hc⟩ := TraceStart.start_bar_first hp hX he hb hs
    rw [hk, hc]; rfl
  · rw [TraceCorr.role_corr hw] at hq
    exact TraceScan.Corr.barRow hp hX hsc.1 hsc.2.1 hsc.2.2.1 g k e hg hq (hsc.2.2.2 g hg) he hb

/-- **The barrier counts of a correction lane** by their ordinals. -/
private theorem bars_eq (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hsc : Sched p L X S pr) {g : Nat}
    (hg : g < L.threads) (hw : IsCorr L g) (id : Nat) : ∀ k, bars X g k id =
      (List.range ((pre X g k).countP isBarEv)).countP
        (fun n => Execution.isBarId id ⟨0, TraceScan.Corr.corrBar p L (cta L g)
          (Thread.warp L g) n⟩) := by
  intro k
  induction k with
  | zero => simp [bars, pre]
  | succ k ih =>
    by_cases hk : k < (X.tr g).length
    · obtain ⟨e, he⟩ := Thread.get_of_lt (X := X) hk
      unfold bars pre at ih ⊢
      rw [Thread.countP_succ he, Thread.countP_succ he, ih]
      cases hb : isBarEv e
      · have : Execution.isBarId id e = false := by
          cases h : Execution.isBarId id e
          · rfl
          · rw [isBarEv_of h] at hb; cases hb
        simp [this]
      · simp only [↓reduceIte, List.range_succ, List.countP_append]
        have hk := bar_key hp hX ht hsc hg hw he hb
        obtain ⟨pc, kd⟩ := e
        simp only at hk
        subst hk
        simp [pre, Execution.isBarId]
    · have : (X.tr g).take (k + 1) = (X.tr g).take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      unfold bars pre at ih ⊢
      rw [this, ih]

/-- The closed form of a stage's statistics syncs among the first `N` barrier events. -/
private theorem stat_count {c w st M N : Nat} (hst : st < 2) (hw1 : 8 ≤ w) (hw2 : w < 12)
    (hpk : TraceScan.picks p c = true) (hM : M = 6 + 2 * TraceScan.Corr.nR p L (c * L.block))
    (hN : N ≤ M) :
    (List.range N).countP (fun n => Execution.isBarId (statId st (w - 8))
      ⟨0, TraceScan.Corr.corrBar p L c w n⟩) = (N - 1 - st) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, ih (by omega)]
    simp only [TraceScan.Corr.corrBar, hpk, true_and, ← hM, List.countP_singleton]
    by_cases h1 : N = 0
    · subst h1; simp [Execution.isBarId, statId, barStart]; omega
    by_cases h3 : N = 1
    · subst h3; simp only [Execution.isBarId, statId]; simp; split_ifs <;> omega
    have hNM : N < M := by omega
    simp only [h1, h3, hNM, ↓reduceIte, Execution.isBarId, statId, beq_iff_eq]
    split_ifs <;> omega


/-- **A final state of a correction lane**: its CTA has a tile `t` (`t.n - 1` rescale rounds,
the first pass picked a request), and the lane's barrier count. -/
private theorem post_link (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hsc : Sched p L X S pr) {g i : Nat} (hg : g < L.threads) (hw : IsCorr L g)
    {d : Correction.Control.D} (hi : i < (X.tr g).length)
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.correction, d⟩)))
    (hpost : TraceScan.Corr.IsPost d.site = true) :
    ∃ t, Thread.tileMap p L (cta L g) = some t ∧ 0 < t.n ∧
      TraceScan.Corr.nR p L g = t.n - 1 ∧ TraceScan.picks p (cta L g) = true ∧
      (pre X g i).countP isBarEv =
        TraceScan.Corr.baseB d.site + 2 * TraceScan.Corr.nR p L g := by
  have hr := TraceCorr.role_corr hw
  have hF := (TraceScan.Corr.cinv (pr := pr) hp hX hsc.1 hsc.2.1 hsc.2.2.1 hg hr i d hi.le
    hσ).2 hi (hsc.2.2.2 g hg i)
  obtain ⟨r, nv', hFit, hSide, -, hnb⟩ := hF
  have hround : TraceScan.Corr.IsRound d.site = false := by
    revert hpost
    cases d.site <;> simp [TraceScan.Corr.IsPost, TraceScan.Corr.IsRound]
  simp only [TraceScan.Corr.Side, hround, hpost, ↓reduceIte, Bool.false_eq_true] at hSide
  obtain ⟨-, hr0⟩ := hSide
  rw [hr0] at hnb
  have hs0 : (TraceScan.Corr.toE d).site = .ready 0 := TraceScan.Corr.siteE_post hpost
  have hpk := TraceScan.Corr.mid_picks hp hs0 hFit
  have hc : g / L.block < L.grid := by
    have hth : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
  simp only [TraceScan.Fits, hs0] at hFit
  obtain ⟨R, bal, ⟨⟨hP, -⟩, -⟩, -⟩ := hFit
  obtain ⟨t, htm⟩ := TraceScan.Corr.picked_tile hp hc hP
  obtain ⟨-, hok⟩ := Thread.tileOk hp htm
  exact ⟨t, htm, hok.blocks, TraceScan.Corr.corr_rounds hp hg htm, hpk, hnb⟩

/-- **The statistics syncs at a final state**: the count of stage `st`'s syncs from the
site's barrier base. -/
private theorem post_bars (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hsc : Sched p L X S pr) {g i : Nat}
    (hg : g < L.threads) (hw : IsCorr L g) {d : Correction.Control.D}
    (hi : i < (X.tr g).length)
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.correction, d⟩)))
    (hpost : TraceScan.Corr.IsPost d.site = true) {st : Nat} (hst : st < 2)
    (hb : TraceScan.Corr.baseB d.site ≤ 6) :
    ∃ t, Thread.tileMap p L (cta L g) = some t ∧ 0 < t.n ∧
      TraceScan.Corr.nR p L g = t.n - 1 ∧
      bars X g i (statId st (Iface.warp L g - 8)) =
        (TraceScan.Corr.baseB d.site + 2 * (t.n - 1) - 1 - st) / 2 := by
  obtain ⟨t, htm, hn, hR, hpk, hnb⟩ := post_link hp hX hsc hg hw hi hσ hpost
  refine ⟨t, htm, hn, hR, ?_⟩
  have hw' : Thread.warp L g = Iface.warp L g := rfl
  rw [bars_eq hp hX ht hsc hg hw, hnb, hw']
  have hnr := TraceScan.Corr.nR_block (p := p) (L := L) hp g
  have hc : cta L g = g / L.block := rfl
  rw [stat_count hst hw.1 hw.2 hpk rfl (by rw [hc, ← hnr]; omega), hR]

end Bars


/-! ## The final window: the row sum and the final loads -/

/-- The stage of a final site after the stage's row-sum read (through its staging writes). -/
private def finSt : Site → Option (Fin 2)
  | .fmax st | .farr st | .fw st _ | .fld st _ | .fwl st _ | .fst st _ _ => some st
  | _ => none

section fin
variable {p : Params} {L : Launch} {g : Nat}

private theorem scanExit_fin (late : Bool) (d : Correction.D) (gx cur : BitVec 64) :
    finSt (scanExit p late d gx cur).site = none := by
  simp only [scanExit, D.ite, scAt, D.mk']; split_ifs <;> rfl
private theorem loopHead_fin (late : Bool) (d : Correction.D) (grp acc : BitVec 64) :
    finSt (loopHead p L g late d grp acc).site = none := by
  simp only [loopHead, D.ite, scAt, D.mk']; split_ifs <;> first | exact scanExit_fin _ _ _ _ | rfl
private theorem afterTotal_fin (k : Epilogue.Scan) (d : Correction.D) (x : BitVec 64) :
    finSt (afterTotal p L g k d x).site = none := by
  cases k <;> simp only [afterTotal, D.ite] <;> split_ifs <;>
    first | exact scanExit_fin _ _ _ _ | exact loopHead_fin _ _ _ _
private theorem passStart_fin (late : Bool) (d : Correction.D) :
    finSt (passStart p L g late d).site = none := by
  simp only [passStart, D.ite, scAt, D.mk']; split_ifs <;> rfl
private theorem enterRounds_fin (d : Correction.D) : finSt (enterRounds p L g d).site = none := by
  simp only [enterRounds, D.ite, D.mk']; split_ifs <;> rfl
private theorem roundEnd_fin (d : Correction.D) : finSt (roundEnd d).site = none := by
  simp only [roundEnd, D.ite, D.mk']; split_ifs <;> rfl
private theorem afterFinal_fin (d : Correction.D) : finSt (afterFinal p L g d).site = none := by
  simp only [afterFinal, D.ite, D.mk']; split_ifs <;> first | exact passStart_fin _ _ | rfl
private theorem afterLse_fin (h : Fin 2) (d : Correction.D) :
    finSt (afterLse p L g d h).site = none := by
  fin_cases h <;> simp only [afterLse, D.ite, D.mk'] <;> (try split_ifs) <;>
    first | exact passStart_fin _ _ | rfl
private theorem afterTiles_fin {d d' : Correction.D} {x : BitVec 64}
    (h : afterTiles p L g d x = some d') :
    finSt d'.site = none := by
  simp only [afterTiles, D.ite, D.mk'] at h
  split_ifs at h <;> cases h <;> rfl
private theorem afterVote_fin (st : Fin 2) (d : Correction.D) (b : BitVec 64) :
    finSt (afterVote st d b).site = none := by
  fin_cases st <;> simp only [afterVote, D.ite, D.mk', setB] <;> split_ifs <;> rfl
end fin

private theorem rsOf_ys (v : V) (f : Nat → ℝ) : rsOf { v with ys := f } = rsOf v := by
  funext s; fin_cases s <;> rfl
private theorem rsOf_rm (v : V) (x : Mx) (st : Fin 2) : rsOf (setRm v x st) = rsOf v := by
  funext s; fin_cases st <;> fin_cases s <;> rfl

/-- **The predecessor of a final-window state**: the stage's row-sum read, or a final-window
state of the stage with the same row sum (and the loaded chunk: the chunk's load before its wait,
the wait or an element store before an element store). -/
private theorem fin_pred {p : Params} {L : Launch} {g : Nat} {d d' : Correction.D} {e : Event}
    {st : Fin 2} (h : succ p L g d e = some (some d')) (hw : finSt d'.site = some st) :
    (d.site = .fsum st ∧ ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (fv (rsOf d'.v st))) ∨
    (finSt d.site = some st ∧ rsOf d'.v st = rsOf d.v st ∧
      (∀ jj, d'.site = .fwl st jj → d.site = .fld st jj ∧
        ∃ a vals sh, e.kind = .tc (.ld a vals sh) ∧ flN 8 vals = some d'.v.ys) ∧
      (∀ jj hh, d'.site = .fst st jj hh →
        (d.site = .fwl st jj ∨ ∃ h', d.site = .fst st jj h') ∧ d'.v.ys = d.v.ys)) := by
  rcases d with ⟨s, v, k⟩
  obtain ⟨pc, kd⟩ := e
  cases s
  all_goals simp only [succ] at h
  all_goals try (cases h; simp [finSt] at hw; done)
  case word | q0 | q1 | uk =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · obtain ⟨x, rfl⟩ := word32_inv h; simp [finSt] at hw
    · cases h
  case up k0 j =>
    cases kd <;> simp only [reduceCtorEq] at h
    obtain ⟨x, rfl⟩ := word32_inv h
    obtain ⟨_ | _ | _ | _ | _ | n, hn⟩ := j <;> simp [finSt, scAt] at hw
    omega
  case pre late =>
    cases kd <;> simp only [reduceCtorEq] at h
    obtain ⟨x, rfl⟩ := word32_inv h
    cases late <;> simp [finSt, scAt] at hw
  case down | total =>
    cases kd <;> simp only [reduceCtorEq] at h
    obtain ⟨x, rfl⟩ := word32_inv h
    first | (rw [afterTotal_fin] at hw; cases hw) | (simp [finSt] at hw)
  case exit => cases h
  case arr | nb | rarr | fdone | lse =>
    split at h <;> (try contradiction) <;> (try split_ifs at h) <;>
      (try simp only [Option.some.injEq, reduceCtorEq] at h) <;> (try subst h) <;>
      first | (rw [passStart_fin] at hw; cases hw) | (rw [enterRounds_fin] at hw; cases hw) |
        (rw [roundEnd_fin] at hw; cases hw) | (rw [afterFinal_fin] at hw; cases hw) |
        (rw [afterLse_fin] at hw; cases hw) | (simp [finSt] at hw)
  case vote =>
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    simp only [D.ite, scAt, D.mk'] at hw
    split_ifs at hw <;> simp [finSt] at hw
  case rvote st0 =>
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [afterVote_fin] at hw; cases hw
  case wend =>
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    split_ifs at hw <;> simp [finSt] at hw
  case tiles =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · split_ifs at h
      · cases h; simp [finSt] at hw
      · obtain ⟨d1, hd1, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        rw [afterTiles_fin hd1] at hw; cases hw
    · cases h
  case rldw | rst =>
    split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp_all [finSt]
  case rscale st0 =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · unfold scale32 at h
      split at h <;> (try split_ifs at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
        subst h <;> simp_all [finSt]
    · cases h
  case rld =>
    split_ifs at h
    all_goals try (simp only [Option.some.injEq, reduceCtorEq] at h)
    all_goals (cases kd <;> try simp only [reduceCtorEq] at h)
    all_goals (rename_i tk; cases tk <;> try simp only [reduceCtorEq] at h)
    all_goals (split at h <;> (try simp only [Option.some.injEq, reduceCtorEq] at h))
    all_goals subst h
    all_goals simp [finSt] at hw
  case fsum st0 =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i val hval
      unfold real32 at h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      subst h
      simp only [finSt, Option.some.injEq] at hw
      subst hw
      left
      refine ⟨rfl, _, _, rfl, ?_⟩
      rw [hval]
      fin_cases st0 <;> rfl
    · cases h
  case fmax st0 =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · unfold max32 at h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      subst h
      simp only [finSt, Option.some.injEq] at hw
      subst hw
      right
      refine ⟨rfl, by rw [rsOf_rm], fun jj h => by simp at h, fun jj hh h => by simp at h⟩
    · cases h
  case farr st0 =>
    cases h
    simp only [finSt, Option.some.injEq] at hw
    subst hw
    right
    exact ⟨rfl, rfl, fun jj h => by simp at h, fun jj hh h => by simp at h⟩
  case fw st0 k0 =>
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    right
    split_ifs at hw ⊢ <;> simp only [finSt, Option.some.injEq] at hw <;> subst hw <;>
      exact ⟨rfl, rfl, fun jj h => by simp at h, fun jj hh h => by simp at h⟩
  case fld st0 j0 =>
    cases kd <;> (try simp only [reduceCtorEq] at h)
    rename_i tk; cases tk <;> (try simp only [reduceCtorEq] at h)
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    rename_i heq
    simp only [finSt, Option.some.injEq] at hw
    subst hw
    right
    refine ⟨rfl, by rw [rsOf_ys], fun jj hj => ?_, fun jj hh h => by simp at h⟩
    simp only [Site.fwl.injEq] at hj
    obtain ⟨-, rfl⟩ := hj
    exact ⟨rfl, _, _, _, rfl, heq⟩
  case fwl st0 j0 =>
    cases h
    simp only [finSt, Option.some.injEq] at hw
    subst hw
    right
    refine ⟨rfl, rfl, fun jj h => by simp at h, fun jj hh hj => ?_⟩
    simp only [Site.fst.injEq] at hj
    obtain ⟨-, rfl, -⟩ := hj
    exact ⟨.inl rfl, rfl⟩
  case fst st0 j0 h0 =>
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;>
      (try (simp [finSt] at hw; done))
    all_goals (simp only [finSt, Option.some.injEq] at hw; subst hw; right)
    all_goals refine ⟨rfl, rfl, fun jj h => by simp at h, fun jj hh hj => ?_⟩
    all_goals (simp only [Site.fst.injEq, reduceCtorEq] at hj)
    all_goals (obtain ⟨-, rfl, -⟩ := hj; exact ⟨.inr ⟨_, rfl⟩, rfl⟩)


/-! ## The history of a correction data state -/

/-- The successor of a factor read is the ballot. -/
private theorem rscale_next {p : Params} {L : Launch} {g : Nat} {d d' : Correction.D} {e : Event}
    {st : Fin 2} (h : succ p L g d e = some (some d')) (hs : d.site = .rscale st) :
    d'.site = .rvote st := by
  rcases d with ⟨s, v, k⟩
  obtain ⟨pc, kd⟩ := e
  simp only at hs
  subst hs
  simp only [succ] at h
  cases kd <;> simp only [reduceCtorEq] at h
  split at h
  · unfold scale32 at h
    split at h <;> (try split_ifs at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> rfl
  · cases h

private theorem bars_succ {X : Execution} {g k id : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hq : Execution.isBarId id e = false) : Iface.bars X g (k + 1) id = Iface.bars X g k id := by
  unfold Iface.bars Iface.pre; rw [Thread.countP_succ he]; simp [hq]

section Hist
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}
open Iface

/-- A stage's statistics-barrier id of a correction lane. -/
private abbrev sid (L : Launch) (g : Nat) (st : Fin 2) : Nat := statId st.val (Iface.warp L g - 8)

/-- **What a correction data state's values were read from**: the factor of a rescale window
(its read, at the same statistics-sync count), the loaded accumulator chunk of a rescale wait or
store (its load), the row sum of a final window (its read) and the loaded final chunk (its
load). -/
private def Hist (p : Params) (L : Launch) (X : Execution) (g j : Nat) (d : Correction.D) :
    Prop :=
  (∀ st, winSt d.site = some st → ∃ i < j, (∃ ra bs, At X g i ⟨ra, statRd L g st.val 0 bs⟩ ∧
      rebuild 3 bs = .ok (sOf d.v st).val) ∧ bars X g i (sid L g st) = bars X g j (sid L g st)) ∧
  (∀ st c, (d.site = .rldw st c ∨ d.site = .rst st c) → ∃ i < j, ∃ (d0 : Correction.D)
      (pc a : Nat) (vals : List Value) (sh : TcShape),
      V5.Frame.stateAt (Thread.code p L) X g i = some (some (.inr ⟨.correction, d0⟩)) ∧
      d0.site = .rld st c ∧ At X g i ⟨pc, .tc (.ld a vals sh)⟩ ∧ flN 16 vals = some d.v.xs ∧
      bars X g i (sid L g st) = bars X g j (sid L g st)) ∧
  (∀ st, finSt d.site = some st → ∃ i < j, ∃ (d0 : Correction.D) (ra : Nat) (a : Acc)
      (bs : List (Option Byte)),
      V5.Frame.stateAt (Thread.code p L) X g i = some (some (.inr ⟨.correction, d0⟩)) ∧
      d0.site = .fsum st ∧ At X g i ⟨ra, .rd a bs⟩ ∧ rebuild 3 bs = .ok (fv (rsOf d.v st))) ∧
  (∀ st jj, (d.site = .fwl st jj ∨ ∃ h, d.site = .fst st jj h) → ∃ i < j,
      ∃ (d0 : Correction.D) (pc a : Nat) (vals : List Value) (sh : TcShape),
      V5.Frame.stateAt (Thread.code p L) X g i = some (some (.inr ⟨.correction, d0⟩)) ∧
      d0.site = .fld st jj ∧ At X g i ⟨pc, .tc (.ld a vals sh)⟩ ∧ flN 8 vals = some d.v.ys)

/-- **Every followed correction data state has its history.** -/
private theorem hist (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat} :
    ∀ k (d : Correction.D), k ≤ (X.tr g).length →
      V5.Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
      Hist p L X g k d := by
  refine Thread.lift (R := Thread.role p L) (i := .correction)
    (fun d k => Hist p L X g k d) ?_ ?_
  · intro k s e _ _ _
    show Hist p L X g (k + 1) (D.mk' .setmax {})
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [winSt, finSt]
  · intro k d e d' hσ hP he hn
    change succ p L g d e = some (some d') at hn
    have hσ' : V5.Frame.stateAt (Thread.code p L) X g k =
        some (some (.inr ⟨.correction, d⟩)) := hσ
    obtain ⟨h1, h2, h3, h4⟩ := hP
    have hq : ∀ st, winSt d.site = some st → ∀ id, bars X g (k + 1) id = bars X g k id :=
      fun st hw id => bars_succ he ((win_quiet hp hX hw hσ' he).1 id)
    obtain ⟨pc, kd⟩ := e
    refine ⟨fun st hw => ?_, fun st c hc => ?_, fun st hw => ?_, fun st jj hj => ?_⟩
    · rcases win_pred hn hw with hs | ⟨hs, hsc⟩
      · obtain ⟨-, a, bs, hk, hr⟩ := (win_site hn hw).1 (rscale_next hn hs)
        simp only at hk
        subst hk
        obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ :=
          Thread.fires_code hp hX he (fun x hx => by cases hx) hσ'
        obtain ⟨bs', hk⟩ := TraceCorrSite.ev_stat hp hat.1 hinv hc hf (fun x hx => by cases hx)
          (st := st) (.inl hs)
        rw [show (Control.erase d).site = d.site from rfl, hs] at hk
        simp only [Iface.statRd, TraceCorrSite.statN, Kind.rd.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact ⟨k, by omega, ⟨pc, bs, he, hr⟩, (bars_succ he rfl).symm⟩
      · obtain ⟨i, hi, hrd, hb⟩ := h1 st hs
        refine ⟨i, by omega, ?_, by rw [hb, hq st hs]⟩
        rw [hsc]; exact hrd
    · have hw : winSt d'.site = some st := by rcases hc with h | h <;> rw [h] <;> rfl
      rcases hc with hc | hc
      · obtain ⟨hs, a, vals, sh, hk, hfl⟩ := (win_site hn hw).2.1 c hc
        simp only at hk
        subst hk
        exact ⟨k, by omega, d, pc, a, vals, sh, hσ', hs, he, hfl, (bars_succ he rfl).symm⟩
      · obtain ⟨hs, hv⟩ := (win_site hn hw).2.2 c hc
        obtain ⟨i, hi, d0, pc0, a, vals, sh, h0, hs0, hl, hfl, hb⟩ := h2 st c (.inl hs)
        have hwd : winSt d.site = some st := by rw [hs]; rfl
        exact ⟨i, by omega, d0, pc0, a, vals, sh, h0, hs0, hl, by rw [hv]; exact hfl,
          by rw [hb, hq st hwd]⟩
    · rcases fin_pred hn hw with ⟨hs, a, bs, hk, hr⟩ | ⟨hs, hrs, -, -⟩
      · simp only at hk
        subst hk
        exact ⟨k, by omega, d, pc, a, bs, hσ', hs, he, hr⟩
      · obtain ⟨i, hi, rest⟩ := h3 st hs
        rw [hrs]
        exact ⟨i, by omega, rest⟩
    · have hw : finSt d'.site = some st := by
        rcases hj with h | ⟨_, h⟩ <;> rw [h] <;> rfl
      rcases fin_pred hn hw with ⟨hs, -⟩ | ⟨-, -, hfwl, hfst⟩
      · exfalso
        rcases d with ⟨s0, v0, k0⟩
        simp only at hs
        subst hs
        simp only [succ] at hn
        cases kd <;> simp only [reduceCtorEq] at hn
        split at hn
        · unfold real32 at hn
          split at hn <;> simp only [Option.some.injEq, reduceCtorEq] at hn
          subst hn
          rcases hj with h | ⟨_, h⟩ <;> simp at h
        · cases hn
      · rcases hj with hj | ⟨hh, hj⟩
        · obtain ⟨hs, a, vals, sh, hk, hfl⟩ := hfwl jj hj
          simp only at hk
          subst hk
          exact ⟨k, by omega, d, pc, a, vals, sh, hσ', hs, he, hfl⟩
        · obtain ⟨hs, hys⟩ := hfst jj hh hj
          obtain ⟨i, hi, rest⟩ := h4 st jj (by rcases hs with h | ⟨h', h⟩ <;> simp [h])
          rw [hys]
          exact ⟨i, by omega, rest⟩

end Hist


/-! ## The rescale stores -/

private theorem flN_get {n : Nat} {vals : List Value} {xs : Nat → ℝ} (h : flN n vals = some xs)
    (hf : ∀ v ∈ vals, ∃ x, v = .float .f32 x) {j : Nat} (hj : j < vals.length) :
    vals[j]? = some (fv (xs j)) := by
  unfold flN at h
  split at h
  · cases h
    obtain ⟨x, hx⟩ := hf _ (List.getElem_mem hj)
    simp [List.getD, hj, hx, fl32]
  · cases h

private theorem scale_reads {bs : List (Option Byte)} {f : ℝ} {s : Sc} (h : Iface.ReadsScale bs f)
    (hr : rebuild 3 bs = .ok s.val) : Iface.ReadsScale bs s.real := by
  rcases h with h | ⟨-, h⟩
  · have h1 := rebuild_f32 h
    rw [hr] at h1
    cases s with
    | num x =>
      simp only [Sc.val, Except.ok.injEq, Value.float.injEq, true_and] at h1
      subst h1
      exact .inl h
    | one => simp at h1
  · have h1 : rebuild 3 bs = .ok Sc.one.val := by
      rw [h]; exact PTX.V5.Core.rebuild_scalar (by simp [Value.bytes]) rfl
    rw [hr] at h1
    cases s with
    | num x => simp at h1
    | one => exact .inr ⟨rfl, h⟩

section Fields
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : TraceSched.CollSched L}
  {pr : Nat → Nat → Bool}
open Iface

/-- The final row-sum reads follow `t.n + 1` statistics syncs. -/
private theorem finSync (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hsc : Sched p L X S pr) {g k : Nat}
    (hg : g < L.threads) (hw : IsCorr L g) (hk : k ≤ (X.tr g).length) :
    FinSync p L X (Thread.tileMap p L) g k := by
  intro j hj dc st hσ hs
  obtain ⟨t, htm, hn, -, hb⟩ := post_bars hp hX ht hsc hg hw (by omega) hσ (by rw [hs]; rfl)
    st.isLt (by rw [hs]; simp only [TraceScan.Corr.baseB]; omega)
  refine ⟨t, htm, ?_⟩
  rw [hb, hs]
  simp only [TraceScan.Corr.baseB]
  omega

/-- The value state at a followed correction control state. -/
private theorem code_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hsc : Sched p L X S pr) {g k : Nat}
    (hg : g < L.threads) (hw : IsCorr L g) (hk : k ≤ (X.tr g).length)
    (hin : CorrIn L X (Thread.tileMap p L) g k) {dc : Correction.Control.D}
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, dc⟩))) :
    ∃ d : Correction.D,
      V5.Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.correction, d⟩)) ∧
      Control.erase d = dc := by
  obtain ⟨s, hs, hse, -⟩ := code_of_ctl hp hX hw hin (finSync hp hX ht hsc hg hw hk) k le_rfl _ hσ
  cases s with
  | inl s0 => cases hse
  | inr a =>
    obtain ⟨i, d⟩ := a
    have hi := Thread.no_stub_code hp hX hg hs
    rw [role_corr hw] at hi
    subst hi
    refine ⟨d, hs, ?_⟩
    have h2 : Thread.erase p L g (.inr ⟨.correction, d⟩) = .inr ⟨.correction, Control.erase d⟩ :=
      rfl
    rw [h2] at hse
    simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hse
    exact hse

/-- **A rescale store, its load and its factor read** (the common part of `rescale` and
`rescale_ld`), in the ledger's round `r`. -/
private theorem rescale_core (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hsc : Sched p L X S pr) {g k a j : Nat}
    {vals : List Value} (hg : g < L.threads) (hw : IsCorr L g)
    (hin : CorrIn L X (Thread.tileMap p L) g k) (hst : X.TSt (g, k) a vals .s32x32b)
    (hj : j < vals.length) :
    ∃ k' a' vals' x i ra bs f st r, k' < k ∧ X.TLd (g, k') a' vals' .s32x32b ∧
      tcDataCell32 L g a' j = tcDataCell32 L g a j ∧ vals'[j]? = some (.float .f32 x) ∧
      i < k ∧ At X g i ⟨ra, statRd L g st 0 bs⟩ ∧ ReadsScale bs f ∧
      vals[j]? = some (.float .f32 (x * f)) ∧ st < 2 ∧ Tm.InO st (tcDataCell32 L g a j) ∧
      bars X g i (statId st (warp L g - 8)) = r + 2 ∧
      arrs L X g k (.pFull ⟨st % 2, Nat.mod_lt _ (by decide)⟩) = r + 1 ∧
      Tm.pArr L X g st k = r + 1 ∧ Tm.pArr L X g st k' = r + 1 := by
  obtain ⟨pc, he⟩ := hst
  have hq := TraceCorr.inrole_tc hp hX ht hw he
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨dc, hσc, ⟨-, r, hcnt⟩, -, st, c, hs, rfl, hlen⟩ := TraceCorr.tst_info hp hX hq he
  obtain ⟨d, hσ, rfl⟩ := code_at hp hX ht hsc hg hw hk.le hin hσc
  have hs' : d.site = .rst st c := hs
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires_code hp hX he (fun x hx => by cases hx) hσ
  have hv := TraceCorrSite.ev_rst_data hp hat hc hf (fun x hx => by cases hx) hs'
  simp only [Kind.tc.injEq, TcKind.st.injEq] at hv
  obtain ⟨-, rfl, -⟩ := hv
  obtain ⟨h1, h2, -, -⟩ := hist hp hX k d hk.le hσ
  obtain ⟨i, hi, ⟨ra, bs, hrd, hreb⟩, hbi⟩ := h1 st (by rw [hs']; rfl)
  obtain ⟨k', hk', d0, pc0, a', vals', sh', h0, hs0, hl, hfl, hbk'⟩ := h2 st c (.inr hs')
  have hq' := TraceCorr.inrole_tc hp hX ht hw hl
  obtain ⟨dc', hσc', ⟨-, r', hcnt'⟩, rfl, hcase⟩ := TraceCorr.tld_info hp hX hq' hl
  have hσ0 := Thread.ctl_of_code_inr h0
  rw [hσc'] at hσ0
  simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hσ0
  subst hσ0
  have hs0' : (Thread.roleErase p L g .correction d0).site = .rld st c := hs0
  obtain ⟨st', c', hs1, rfl, hlen'⟩ : ∃ st' c',
      (Thread.roleErase p L g .correction d0).site = .rld st' c' ∧
      a' = TraceCorrSite.rldAddr g st' c' ∧ vals'.length = 16 := by
    rcases hcase with h | ⟨st', jj, h, -⟩
    · exact h
    · rw [hs0'] at h; cases h
  rw [hs0'] at hs1
  simp only [Site.rld.injEq] at hs1
  obtain ⟨rfl, rfl⟩ := hs1
  have hj16 : j < 16 := by simpa using hj
  have hfv := (hin.1 k' hk' pc0 _ _ _ hl)
  obtain ⟨f0, hf0⟩ := hin.2.1 i hi ra st.val bs st.isLt hrd
  have hsc' := scale_reads hf0 hreb
  have hx := flN_get hfl hfv (j := j) (by omega)
  have hst2 : (⟨st.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = st :=
    Fin.ext (Nat.mod_eq_of_lt st.isLt)
  have e1 := hcnt (.sb st)
  have e2 := hcnt (.pF st)
  have e3 := hcnt' (.pF st)
  have e4 := hcnt' (.sb st)
  rw [hs] at e1 e2
  rw [hs0'] at e3 e4
  have hbk : bars X g k (statId st (warp L g - 8)) = (pre X g k).countP ((Ob.sb st).f L g) := rfl
  have hbk2 : bars X g k' (statId st (warp L g - 8)) = (pre X g k').countP ((Ob.sb st).f L g) :=
    rfl
  refine ⟨k', _, vals', d.v.xs j, i, ra, bs, (sOf d.v st).real, st.val, r, hk', ⟨pc0, hl⟩,
    rfl, hx, hi, hrd, hsc', ?_, st.isLt, ?_, ?_, ?_, ?_, ?_⟩
  · simp [List.getElem?_map, List.getElem?_range hj16, Sc.mul_eq]
  · rw [TraceCorrSite.cell_rld hp]; unfold Tm.InO; simp only; omega
  · have := hbi.trans hbk; rw [this, e1]
    rcases fin2 st with rfl | rfl <;> simp [cnt, vec] <;> omega
  · rw [hst2, cnt_arrs _ (.pF st) rfl, e2]
    rcases fin2 st with rfl | rfl <;> simp [cnt, vec] <;> omega
  · rw [pArr_eq, e2]
    rcases fin2 st with rfl | rfl <;> simp [cnt, vec] <;> omega
  · have hb2 : (pre X g k').countP ((Ob.sb st).f L g) = (pre X g k).countP ((Ob.sb st).f L g) :=
      hbk'
    rw [e1, e4] at hb2
    rw [pArr_eq, e3]
    rcases fin2 st with rfl | rfl <;> simp [cnt, vec] at hb2 ⊢ <;> omega

/-- **A correction store is a list of numbers**, given the lane's inputs before it. -/
theorem store_f32 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hsc : Sched p L X S pr) {g k a : Nat}
    {vals : List Value} (hg : g < L.threads) (hw : IsCorr L g)
    (hin : CorrIn L X (Thread.tileMap p L) g k) (hst : X.TSt (g, k) a vals .s32x32b) :
    ∀ v ∈ vals, ∃ y : ℝ, v = .float .f32 y := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨-, -, -, _x, -, -, -, _f, -, -, -, -, -, -, -, -, -, hval, -⟩ :=
    rescale_core hp hX ht hsc hg hw hin hst hj
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hval
  exact ⟨_, hval⟩

/-- **The value machine follows every correction lane** wherever the control machine does, under
the lane's inputs (`CorrIn` at every index). -/
theorem code_follows (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hsc : Sched p L X S pr) {g : Nat}
    (hg : g < L.threads) (hw : IsCorr L g)
    (hin : ∀ k, CorrIn L X (Thread.tileMap p L) g k) :
    ∀ k c, V5.Frame.stateAt (Thread.ctl p L) X g k = some (some c) →
      ∃ s, V5.Frame.stateAt (Thread.code p L) X g k = some (some s) ∧
        Thread.erase p L g s = c := by
  intro k c hc
  by_cases hk : k ≤ (X.tr g).length
  · obtain ⟨s, hs, hse, -⟩ := code_of_ctl hp hX hw (hin k) (finSync hp hX ht hsc hg hw hk) k
      le_rfl c hc
    exact ⟨s, hs, hse⟩
  · have hle : (X.tr g).length ≤ k := by omega
    rw [V5.Frame.stateAt_of_le hle] at hc ⊢
    obtain ⟨s, hs, hse, -⟩ := code_of_ctl hp hX hw (hin _) (finSync hp hX ht hsc hg hw le_rfl)
      _ le_rfl c hc
    exact ⟨s, hs, hse⟩

end Fields



/-! ## The final reads of both stages and the LSE guards -/

/-- The number of stages whose final maximum read is done at a site. -/
private def pst : Site → Nat
  | .farr 0 | .fw 0 _ | .fld 0 _ | .fwl 0 _ | .fst 0 _ _ | .fence 0 | .fdone 0 _ | .fbar 1
  | .fsum 1 | .fmax 1 => 1
  | .farr 1 | .fw 1 _ | .fld 1 _ | .fwl 1 _ | .fst 1 _ _ | .fence 1 | .fdone 1 _ | .lse _ => 2
  | _ => 0

/-- The row bound of the lane's tile (`qLength - row`, as the code computes it). -/
private def limOf (p : Params) (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  Arith32.sub32 (Arith32.sub32 v.sc.c1 v.sc.c0) (Arith32.shl (rowOff p L g v.sc) 8)

/-- The guard of stage `h`'s LSE store: the lane's row is below the bound. -/
private def Guard (p : Params) (L : Launch) (g : Nat) (h : Fin 2) (v : V) : Prop :=
  Arith32.scmp .ge .s (rowW L g)
    (if h = 0 then limOf p L g v else Arith32.addi (limOf p L g v) (-128)) = false

section pst
variable {p : Params} {L : Launch} {g : Nat}

private theorem scanExit_pst (late : Bool) (d : Correction.D) (gx cur : BitVec 64) :
    pst (scanExit p late d gx cur).site = 0 := by
  simp only [scanExit, D.ite, scAt, D.mk']; split_ifs <;> rfl
private theorem loopHead_pst (late : Bool) (d : Correction.D) (grp acc : BitVec 64) :
    pst (loopHead p L g late d grp acc).site = 0 := by
  simp only [loopHead, D.ite, scAt, D.mk']; split_ifs <;> first | exact scanExit_pst _ _ _ _ | rfl
private theorem afterTotal_pst (k : Epilogue.Scan) (d : Correction.D) (x : BitVec 64) :
    pst (afterTotal p L g k d x).site = 0 := by
  cases k <;> simp only [afterTotal, D.ite] <;> split_ifs <;>
    first | exact scanExit_pst _ _ _ _ | exact loopHead_pst _ _ _ _
private theorem passStart_pst (late : Bool) (d : Correction.D) :
    pst (passStart p L g late d).site = 0 := by
  simp only [passStart, D.ite, scAt, D.mk']; split_ifs <;> rfl
private theorem enterRounds_pst (d : Correction.D) : pst (enterRounds p L g d).site = 0 := by
  simp only [enterRounds, D.ite, D.mk']; split_ifs <;> rfl
private theorem roundEnd_pst (d : Correction.D) : pst (roundEnd d).site = 0 := by
  simp only [roundEnd, D.ite, D.mk']; split_ifs <;> rfl
private theorem afterTiles_pst {d d' : Correction.D} {x : BitVec 64}
    (h : afterTiles p L g d x = some d') : pst d'.site = 0 := by
  simp only [afterTiles, D.ite, D.mk'] at h
  split_ifs at h <;> cases h <;> rfl
private theorem afterVote_pst (st : Fin 2) (d : Correction.D) (b : BitVec 64) :
    pst (afterVote st d b).site = 0 := by
  fin_cases st <;> simp only [afterVote, D.ite, D.mk', setB] <;> split_ifs <;> rfl
end pst

private theorem rsOf_rs (v : V) (x : ℝ) (st s : Fin 2) (h : s ≠ st) :
    rsOf (setRs v x st) s = rsOf v s := by
  fin_cases st <;> fin_cases s <;> simp_all <;> rfl
private theorem rmOf_rs (v : V) (x : ℝ) (st : Fin 2) : rmOf (setRs v x st) = rmOf v := by
  funext s; fin_cases st <;> fin_cases s <;> rfl
private theorem rmOf_rm (v : V) (x : Mx) (st s : Fin 2) (h : s ≠ st) :
    rmOf (setRm v x st) s = rmOf v s := by
  fin_cases st <;> fin_cases s <;> simp_all <;> rfl
private theorem rmOf_rm_self (v : V) (x : Mx) (st : Fin 2) : rmOf (setRm v x st) st = x := by
  fin_cases st <;> rfl
private theorem rmOf_ys (v : V) (f : Nat → ℝ) : rmOf { v with ys := f } = rmOf v := by
  funext s; fin_cases s <;> rfl

/-- **The predecessor of a state past a stage's final maximum read**: the read itself, or a state
past it with the same row sums and maxima of the stages read. -/
private theorem post_pred {p : Params} {L : Launch} {g : Nat} {d d' : Correction.D} {e : Event}
    (h : succ p L g d e = some (some d')) (hw : 0 < pst d'.site) :
    (∃ st : Fin 2, d.site = .fmax st ∧ pst d'.site = st.val + 1 ∧
      (∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (mxVal (rmOf d'.v st))) ∧
      rsOf d'.v = rsOf d.v ∧ ∀ s, s ≠ st → rmOf d'.v s = rmOf d.v s) ∨
    (pst d'.site ≤ pst d.site ∧ d'.v.sc = d.v.sc ∧ ∀ s : Fin 2, s.val < pst d'.site →
      rsOf d'.v s = rsOf d.v s ∧ rmOf d'.v s = rmOf d.v s) := by
  rcases d with ⟨s, v, k⟩
  obtain ⟨pc, kd⟩ := e
  cases s
  all_goals simp only [succ] at h
  all_goals try (cases h; simp [pst] at hw; done)
  case word | q0 | q1 | uk =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · obtain ⟨x, rfl⟩ := word32_inv h; simp [pst] at hw
    · cases h
  case up k0 j =>
    cases kd <;> simp only [reduceCtorEq] at h
    obtain ⟨x, rfl⟩ := word32_inv h
    obtain ⟨_ | _ | _ | _ | _ | n, hn⟩ := j <;> simp [pst] at hw
    omega
  case pre late =>
    cases kd <;> simp only [reduceCtorEq] at h
    obtain ⟨x, rfl⟩ := word32_inv h
    cases late <;> simp [pst] at hw
  case down | total =>
    cases kd <;> simp only [reduceCtorEq] at h
    obtain ⟨x, rfl⟩ := word32_inv h
    first | (rw [afterTotal_pst] at hw; cases hw) | (simp [pst] at hw)
  case exit => cases h
  case arr | nb | rarr =>
    split at h <;> (try contradiction) <;>
      (try simp only [Option.some.injEq] at h) <;> (try subst h) <;>
      first | (rw [passStart_pst] at hw; cases hw) | (rw [enterRounds_pst] at hw; cases hw) |
        (rw [roundEnd_pst] at hw; cases hw) | (simp [pst] at hw)
  case vote =>
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    simp only [D.ite, scAt, D.mk'] at hw
    split_ifs at hw <;> simp [pst] at hw
  case rvote st0 =>
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [afterVote_pst] at hw; cases hw
  case wend =>
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    split_ifs at hw <;> simp [pst] at hw
  case tiles =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · split_ifs at h
      · cases h; simp [pst] at hw
      · obtain ⟨d1, hd1, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        rw [afterTiles_pst hd1] at hw; cases hw
    · cases h
  case rldw | rst =>
    split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp_all [pst]
  case rscale st0 =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · unfold scale32 at h
      split at h <;> (try split_ifs at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
        subst h <;> simp_all [pst]
    · cases h
  case rld =>
    split_ifs at h
    all_goals try (simp only [Option.some.injEq, reduceCtorEq] at h)
    all_goals (cases kd <;> try simp only [reduceCtorEq] at h)
    all_goals (rename_i tk; cases tk <;> try simp only [reduceCtorEq] at h)
    all_goals (split at h <;> (try simp only [Option.some.injEq, reduceCtorEq] at h))
    all_goals subst h
    all_goals simp [pst] at hw
  case fbar st0 | farr st0 | fence st0 =>
    cases h
    right
    refine ⟨?_, rfl, fun s _ => ⟨rfl, rfl⟩⟩
    fin_cases st0 <;> simp [pst] at hw ⊢
  case fwl st0 j0 =>
    cases h
    right
    refine ⟨?_, rfl, fun s _ => ⟨rfl, rfl⟩⟩
    fin_cases st0 <;> simp [pst] at hw ⊢
  case fsum st0 =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · unfold real32 at h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      subst h
      right
      fin_cases st0
      · simp [pst] at hw
      · refine ⟨by simp [pst], rfl, fun s hs => ⟨?_, by rw [rmOf_rs]⟩⟩
        have hs0 : s = 0 := Fin.ext (by simp [pst] at hs; omega)
        subst hs0
        rfl
    · cases h
  case fmax st0 =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i val hval
      unfold max32 at h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      rename_i hex
      subst h
      left
      refine ⟨st0, rfl, by fin_cases st0 <;> rfl, ⟨_, _, rfl, ?_⟩, by rw [rsOf_rm],
        fun s hs => rmOf_rm _ _ _ _ hs⟩
      rw [hval, rmOf_rm_self]
      exact congrArg Except.ok hex.choose_spec
    · cases h
  case fw st0 k0 =>
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    right
    split_ifs <;> refine ⟨?_, rfl, fun s _ => ⟨rfl, rfl⟩⟩ <;> fin_cases st0 <;> simp [pst]
  case fld st0 j0 =>
    cases kd <;> (try simp only [reduceCtorEq] at h)
    rename_i tk; cases tk <;> (try simp only [reduceCtorEq] at h)
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    right
    refine ⟨?_, rfl, fun s _ => ⟨by rw [rsOf_ys], by rw [rmOf_ys]⟩⟩
    fin_cases st0 <;> simp [pst]
  case fst st0 j0 h0 =>
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> right <;>
      refine ⟨?_, rfl, fun s _ => ⟨rfl, rfl⟩⟩ <;> fin_cases st0 <;> simp [pst]
  case fdone st0 k0 =>
    fin_cases st0 <;> fin_cases k0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h
    all_goals (try split_ifs at h)
    all_goals (simp only [Option.some.injEq, reduceCtorEq] at h)
    all_goals subst h
    all_goals (try simp only [afterFinal, D.ite] at hw ⊢)
    all_goals (try split_ifs at hw ⊢)
    all_goals first
      | (rw [passStart_pst] at hw; cases hw)
      | (right; refine ⟨by simp [pst], ?_⟩; simp)
  case lse h0 =>
    fin_cases h0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h
    all_goals (try split_ifs at h)
    all_goals (simp only [Option.some.injEq, reduceCtorEq] at h)
    all_goals subst h
    all_goals (try simp only [afterLse, D.ite] at hw ⊢)
    all_goals (try split_ifs at hw ⊢)
    all_goals first
      | (rw [passStart_pst] at hw; cases hw)
      | (right; refine ⟨by simp [pst], ?_⟩; simp)


/-- **The predecessor of an LSE state**: the end of the final stages or stage 0's LSE store, with
the same values; the state's guard holds, and stage 1's follows stage 0's unless stage 0's
guard fails. -/
private theorem lse_pred {p : Params} {L : Launch} {g : Nat} {d d' : Correction.D} {e : Event}
    (h : succ p L g d e = some (some d')) {hh : Fin 2} (hs : d'.site = .lse hh) :
    Guard p L g hh d'.v ∧ d'.v = d.v ∧
      (d.site = .fdone 1 1 ∨ (hh = 1 ∧ d.site = .lse 0)) ∧
      (d.site = .fdone 1 1 → hh = 1 → ¬ Guard p L g 0 d'.v) := by
  have hw : 0 < pst d'.site := by rw [hs]; simp [pst]
  rcases d with ⟨s, v, k⟩
  obtain ⟨pc, kd⟩ := e
  cases s
  all_goals simp only [succ] at h
  all_goals try (cases h; simp [pst] at hw; done)
  case word | q0 | q1 | uk =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · obtain ⟨x, rfl⟩ := word32_inv h; simp [pst] at hw
    · cases h
  case up k0 j =>
    cases kd <;> simp only [reduceCtorEq] at h
    obtain ⟨x, rfl⟩ := word32_inv h
    obtain ⟨_ | _ | _ | _ | _ | n, hn⟩ := j <;> simp [pst] at hw
    omega
  case pre late =>
    cases kd <;> simp only [reduceCtorEq] at h
    obtain ⟨x, rfl⟩ := word32_inv h
    cases late <;> simp [pst] at hw
  case down | total =>
    cases kd <;> simp only [reduceCtorEq] at h
    obtain ⟨x, rfl⟩ := word32_inv h
    first | (rw [afterTotal_pst] at hw; cases hw) | (simp [pst] at hw)
  case exit => cases h
  case arr | nb | rarr =>
    split at h <;> (try contradiction) <;>
      (try simp only [Option.some.injEq] at h) <;> (try subst h) <;>
      first | (rw [passStart_pst] at hw; cases hw) | (rw [enterRounds_pst] at hw; cases hw) |
        (rw [roundEnd_pst] at hw; cases hw) | (simp [pst] at hw)
  case vote =>
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    simp only [D.ite, scAt, D.mk'] at hw
    split_ifs at hw <;> simp [pst] at hw
  case rvote st0 =>
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [afterVote_pst] at hw; cases hw
  case wend =>
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    split_ifs at hw <;> simp [pst] at hw
  case tiles =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · split_ifs at h
      · cases h; simp [pst] at hw
      · obtain ⟨d1, hd1, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        rw [afterTiles_pst hd1] at hw; cases hw
    · cases h
  case rldw | rst =>
    split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp_all
  case rscale st0 =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · unfold scale32 at h
      split at h <;> (try split_ifs at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
        subst h <;> simp_all
    · cases h
  case rld =>
    split_ifs at h
    all_goals try (simp only [Option.some.injEq, reduceCtorEq] at h)
    all_goals (cases kd <;> try simp only [reduceCtorEq] at h)
    all_goals (rename_i tk; cases tk <;> try simp only [reduceCtorEq] at h)
    all_goals (split at h <;> (try simp only [Option.some.injEq, reduceCtorEq] at h))
    all_goals subst h
    all_goals simp [pst] at hw
  case fbar | farr | fence | fwl | fsum | fmax | fw | fld | fst =>
    first
      | (cases h; simp at hs)
      | (cases kd <;> (try simp only [reduceCtorEq] at h) <;> (try split at h) <;>
          (try unfold real32 at h) <;> (try unfold max32 at h) <;> (try split at h) <;>
          (try simp only [Option.some.injEq, reduceCtorEq] at h) <;> (try subst h) <;>
          simp at hs)
      | (split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> simp at hs)
  case fdone st0 k0 =>
    fin_cases st0 <;> fin_cases k0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h
    all_goals (try split_ifs at h)
    all_goals (simp only [Option.some.injEq, reduceCtorEq] at h)
    all_goals subst h
    all_goals (try simp at hs)
    simp only [afterFinal, D.ite] at hs ⊢
    split_ifs at hs ⊢ with h1 h2
    · have := congrArg pst hs; rw [passStart_pst] at this; simp [pst] at this
    · simp only [Site.lse.injEq] at hs
      subst hs
      simp only [Bool.not_eq_true] at h2
      refine ⟨by simpa [Guard, limOf] using h2, rfl, .inl rfl, fun _ _ => ?_⟩
      simpa [Guard, limOf] using h1
    · simp only [Site.lse.injEq] at hs
      subst hs
      simp only [Bool.not_eq_true] at h1
      exact ⟨by simpa [Guard, limOf] using h1, rfl, .inl rfl, fun _ h => by cases h⟩
  case lse h0 =>
    fin_cases h0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h
    all_goals (try split_ifs at h)
    all_goals (simp only [Option.some.injEq, reduceCtorEq] at h)
    all_goals subst h
    all_goals simp only [afterLse, D.ite] at hs ⊢
    · split_ifs at hs ⊢ with h1
      · have := congrArg pst hs; rw [passStart_pst] at this; simp [pst] at this
      · simp only [Site.lse.injEq] at hs
        subst hs
        simp only [Bool.not_eq_true] at h1
        exact ⟨by simpa [Guard, limOf] using h1, rfl, .inr ⟨rfl, rfl⟩, fun h => by cases h⟩
    · have := congrArg pst hs; rw [passStart_pst] at this; simp [pst] at this


/-! ## The LSE guards of the control machine -/

section CtlLse
variable {p : Params} {L : Launch} {g : Nat}

private theorem guard_sc' {v v' : V} (h : v.sc = v'.sc) (hh : Fin 2) :
    Guard p L g hh v ↔ Guard p L g hh v' := by
  unfold Guard limOf; rw [h]

/-- A control step into an LSE site satisfies the site's guard. -/
private theorem ctl_lse_guard {d d' : Control.D} {e : Event}
    (h : Control.succ p L g d e = some (some d')) {hh : Fin 2} (hs : d'.site = .lse hh) :
    Guard p L g hh d'.v.scheduler := by
  suffices hx : ∃ d'' : Correction.D, succ p L g d.scheduler e = some (some d'') ∧
      d''.site = .lse hh ∧ d''.v.sc = d'.v.sc by
    obtain ⟨d'', h1, h2, h3⟩ := hx
    exact (guard_sc' h3 hh).mp (lse_pred h1 h2).1
  have hgen : (succ p L g d.scheduler e).map (Option.map Control.erase) = some (some d') →
      ∃ d'' : Correction.D, succ p L g d.scheduler e = some (some d'') ∧
        d''.site = .lse hh ∧ d''.v.sc = d'.v.sc := by
    intro h'
    rcases hq : succ p L g d.scheduler e with _ | _ | d'' <;> rw [hq] at h' <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h'
    subst h'
    exact ⟨d'', rfl, hs, rfl⟩
  rcases d with ⟨s, v, k⟩
  cases s
  case fdone st0 k0 =>
    fin_cases st0 <;> fin_cases k0 <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h ⊢
    all_goals first
      | exact hgen h
      | (simp only [Control.succ, Option.some.injEq] at h
         subst h
         exact ⟨_, by simp [succ, Control.D.scheduler, Control.V.scheduler], hs, rfl⟩)
  case lse h0 =>
    fin_cases h0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h ⊢
    all_goals first
      | exact hgen h
      | (simp only [Control.succ, Option.some.injEq] at h
         subst h
         exact ⟨_, by simp [succ, Control.D.scheduler, Control.V.scheduler], hs, rfl⟩)
  all_goals first
    | exact hgen h
    | (simp only [Control.succ] at h
       split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
       subst h
       simp at hs)

end CtlLse

section CtlGuard
variable {p : Params} {L : Launch} {X : Execution}

/-- **Every followed correction control state at an LSE site satisfies its guard.** -/
private theorem ctl_guard {g : Nat} :
    ∀ k (d : Control.D), k ≤ (X.tr g).length →
      V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
      ∀ hh, d.site = .lse hh → Guard p L g hh d.v.scheduler := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .correction)
    (fun d _ => ∀ hh, (d : Control.D).site = .lse hh → Guard p L g hh d.v.scheduler) ?_ ?_
  · intro k s e _ _ _ hh h
    cases h
  · intro k d e d' _ _ _ hn hh hs
    change Control.succ p L g d e = some (some d') at hn
    exact ctl_lse_guard hn hs

end CtlGuard

section Hist2
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}
open Iface

/-- **The final reads and the LSE guards of a correction data state**: the row sum and maximum
of each stage whose final maximum read is done were read by earlier events; an LSE state's guard
holds. -/
private def Hist2 (p : Params) (L : Launch) (X : Execution) (g j : Nat) (d : Correction.D) :
    Prop :=
  (∀ st : Fin 2, st.val < pst d.site →
    (∃ i < j, ∃ (d0 : Correction.D) (ra : Nat) (a : Acc) (bs : List (Option Byte)),
      V5.Frame.stateAt (Thread.code p L) X g i = some (some (.inr ⟨.correction, d0⟩)) ∧
      d0.site = .fsum st ∧ At X g i ⟨ra, .rd a bs⟩ ∧ rebuild 3 bs = .ok (fv (rsOf d.v st))) ∧
    (∃ i < j, ∃ (d0 : Correction.D) (ra : Nat) (a : Acc) (bs : List (Option Byte)),
      V5.Frame.stateAt (Thread.code p L) X g i = some (some (.inr ⟨.correction, d0⟩)) ∧
      d0.site = .fmax st ∧ At X g i ⟨ra, .rd a bs⟩ ∧
      rebuild 3 bs = .ok (mxVal (rmOf d.v st)))) ∧
  (∀ hh, d.site = .lse hh → Guard p L g hh d.v)

/-- **Every followed correction data state has its final reads and guards.** -/
private theorem hist2 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat} :
    ∀ k (d : Correction.D), k ≤ (X.tr g).length →
      V5.Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
      Hist2 p L X g k d := by
  refine Thread.lift (R := Thread.role p L) (i := .correction)
    (fun d k => Hist2 p L X g k d) ?_ ?_
  · intro k s e _ _ _
    show Hist2 p L X g (k + 1) (D.mk' .setmax {})
    refine ⟨fun st h => ?_, fun hh h => ?_⟩ <;> simp [pst] at h
  · intro k d e d' hσ hP he hn
    change succ p L g d e = some (some d') at hn
    have hσ' : V5.Frame.stateAt (Thread.code p L) X g k =
        some (some (.inr ⟨.correction, d⟩)) := hσ
    have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨h1, -⟩ := hP
    obtain ⟨pc, kd⟩ := e
    refine ⟨fun s hs => ?_, fun hh hl => (lse_pred hn hl).1⟩
    rcases post_pred hn (by omega) with ⟨st, hst, hpd, ⟨a, bs, hk, hr⟩, hrs, hrm⟩ |
      ⟨hle, -, heq⟩
    · simp only at hk
      subst hk
      by_cases hss : s = st
      · subst hss
        obtain ⟨-, -, h3, -⟩ := hist hp hX k d hkl.le hσ'
        obtain ⟨i, hi, d0, ra, a0, bs0, h0, hs0, hrd, hreb⟩ := h3 s (by rw [hst]; rfl)
        refine ⟨⟨i, by omega, d0, ra, a0, bs0, h0, hs0, hrd, by rw [hrs]; exact hreb⟩,
          ⟨k, by omega, d, pc, a, bs, hσ', hst, he, hr⟩⟩
      · have hlt : s.val < pst d.site := by
          have h5 : pst d.site = st.val := by
            rw [hst]; rcases fin2 st with rfl | rfl <;> rfl
          have : s.val ≠ st.val := fun h => hss (Fin.ext h)
          omega
        obtain ⟨⟨i, hi, r1⟩, ⟨i', hi', d0, ra, a0, bs0, h0, hs0, hrd, hreb⟩⟩ := h1 s hlt
        refine ⟨⟨i, by omega, ?_⟩, ⟨i', by omega, d0, ra, a0, bs0, h0, hs0, hrd, ?_⟩⟩
        · rw [hrs]; exact r1
        · rw [hrm s hss]; exact hreb
    · obtain ⟨hr1, hr2⟩ := heq s hs
      obtain ⟨⟨i, hi, r1⟩, ⟨i', hi', r2⟩⟩ := h1 s (by omega)
      refine ⟨⟨i, by omega, ?_⟩, ⟨i', by omega, ?_⟩⟩
      · rw [hr1]; exact r1
      · rw [hr2]; exact r2

end Hist2


section Tile
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : TraceSched.CollSched L}
  {pr : Nat → Nat → Bool}
open Iface PTX.Kernels.TmlFa4Fwd.Proof.Arith32

/-- **The words of a final state are its CTA's tile's**: the batch's first query row and the
next, the head and the tile's first row. -/
private theorem post_tile (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hsc : Sched p L X S pr) {g i : Nat} (hg : g < L.threads) (hw : IsCorr L g)
    {d : Correction.Control.D} (hi : i < (X.tr g).length)
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.correction, d⟩)))
    (hpost : TraceScan.Corr.IsPost d.site = true) :
    ∃ t, Thread.tileMap p L (cta L g) = some t ∧ t.batch < p.batch ∧
      t.row < p.qLength t.batch ∧ t.row % 256 = 0 ∧ t.head < p.heads ∧
      d.v.sc.c0 = W (p.qOffset t.batch) ∧ d.v.sc.c1 = W (p.qOffset (t.batch + 1)) ∧
      (Correction.coords p L g d.v.sc).head = W t.head ∧
      Arith32.shl (rowOff p L g d.v.sc) 8 = W t.row := by
  have hr := TraceCorr.role_corr hw
  have hF := (TraceScan.Corr.cinv (pr := pr) hp hX hsc.1 hsc.2.1 hsc.2.2.1 hg hr i d hi.le
    hσ).2 hi (hsc.2.2.2 g hg i)
  obtain ⟨r, nv', hFit, -, -, -⟩ := hF
  have hs0 : (TraceScan.Corr.toE d).site = .ready 0 := TraceScan.Corr.siteE_post hpost
  have hc : g / L.block < L.grid := by
    have hth : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
  simp only [TraceScan.Fits, hs0] at hFit
  obtain ⟨R, bal, ⟨hC, -⟩, hc0, hc1⟩ := hFit
  obtain ⟨b, hW, hch, hrow, hhead, -, -⟩ := TraceScan.chosen_spec hp hc rfl hC
  have htm := Thread.tileMap_eq (L := L) hc hW
  obtain ⟨hb, hlo, hhi⟩ := hW
  obtain ⟨hv1, -⟩ := Epilogue.assignedCoordinates_valid hp hlo hhi
  have hbb := TraceScan.batch_lt hp
  have hq1 := TraceScan.qOffset_lt hp (show b + 1 ≤ p.batch by omega)
  have hceh : (Correction.coords p L g d.v.sc).head =
      (Epilogue.coords p L g (TraceScan.Corr.toE d)).head := by
    simp only [Correction.coords, Epilogue.coords, TraceScan.Corr.toE, TraceScan.Corr.cta_eq hp hg]
  have hcer : (Correction.coords p L g d.v.sc).row =
      (Epilogue.coords p L g (TraceScan.Corr.toE d)).row := by
    simp only [Correction.coords, Epilogue.coords, TraceScan.Corr.toE, TraceScan.Corr.cta_eq hp hg]
  refine ⟨Thread.workTile p (g / L.block) b, htm, hb, hv1, by simp [Thread.workTile],
    Epilogue.assignedCoordinates_valid hp hlo hhi |>.2, ?_, ?_, ?_, ?_⟩
  · have : d.v.sc.c0 = (TraceScan.Corr.toE d).c0 := rfl
    rw [this, hc0, hch, TraceScan.qv_W hp (by omega)]; rfl
  · have : d.v.sc.c1 = (TraceScan.Corr.toE d).c1 := rfl
    rw [this, hc1, hch, Arith32.addi1_W (by omega), TraceScan.qv_W hp (by omega)]; rfl
  · rw [hceh, hhead]; rfl
  · apply TraceScan.Corr.addi30_inv (TraceScan.Corr.shl_lt _ _)
      (by unfold Params.qLength at hv1; simp only [Thread.workTile]; omega)
    rw [hrow] at hcer
    simp only [Thread.workTile]
    rw [← hcer]
    rfl


/-- A row below a limit. -/
private theorem ge_row {a b : Nat} (ha : a < 2 ^ 31)
    (hb : b < 2 ^ 31) : scmp .ge .s (W a) (W b) = false ↔ a < b := by
  simp only [scmp, PTX.compare]
  rw [r32_W (by omega), r32_W (by omega), toSigned_W ha, toSigned_W hb]
  simp

/-- A row below a limit less 128. -/
private theorem ge_row128 {a b : Nat} (ha : a < 2 ^ 31)
    (hb : b < 2 ^ 31) : scmp .ge .s (W a) (addi (W b) (-128)) = false ↔ a + 128 < b := by
  have hn : (addi (W b) (-128)).toNat = (b + 4294967168) % 4294967296 := by
    have hi : (i32 (-128)).toNat = 4294967168 := by decide
    show (r32 (r32 (W b) + i32 (-128))).toNat = _
    rw [toNat_r32, BitVec.toNat_add, hi, r32_W (by omega), toNat_W (by omega)]
    omega
  have hr : r32 (addi (W b) (-128)) = addi (W b) (-128) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_r32, hn]
    omega
  simp only [scmp, PTX.compare]
  rw [r32_W (by omega), toSigned_W ha, hr]
  have hs : toSigned 32 (addi (W b) (-128)) = (b : Int) - 128 := by
    simp only [toSigned, hn]
    split <;> omega
  rw [hs]
  simp only [decide_eq_false_iff_not, not_le, ge_iff_le]
  omega

/-- The row word of a lane. -/
private theorem row_W (hp : Pre p L m) (g : Nat) : rowW L g = W (row L g) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : row L g < 128 := Nat.mod_lt _ (by omega)
  rw [TraceCorrSite.row_toNat hp, toNat_W (by omega)]
  simp only [row, hp.block]


/-- **The guard of stage `hh`'s LSE store** is the validity of the stage's row of the tile. -/
private theorem guard_valid (hp : Pre p L m) {g : Nat} {t : Tile} (hb : t.batch < p.batch)
    (hrl : t.row < p.qLength t.batch) {v : V}
    (hc0 : v.sc.c0 = W (p.qOffset t.batch)) (hc1 : v.sc.c1 = W (p.qOffset (t.batch + 1)))
    (hr : shl (rowOff p L g v.sc) 8 = W t.row) (hh : Fin 2) :
    Guard p L g hh v ↔ t.Valid p hh (row L g) := by
  have hl := (hp.lengths t.batch hb).1
  have hq1 := TraceScan.qOffset_lt hp (show t.batch + 1 ≤ p.batch by omega)
  have hql : p.qLength t.batch = p.qOffset (t.batch + 1) - p.qOffset t.batch := rfl
  have hρ : row L g < 128 := Nat.mod_lt _ (by omega)
  have hlim : limOf p L g v = W (p.qLength t.batch - t.row) := by
    unfold limOf
    rw [hc0, hc1, hr, sub32_W hl (by omega), ← hql, sub32_W (by omega) (by omega)]
  unfold Guard Tile.Valid Tile.rowOf
  rw [hlim, row_W hp]
  fin_cases hh
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    rw [ge_row (by omega) (by omega)]
    omega
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [ge_row128 (by omega) (by omega)]
    omega


private theorem or_row {r ρ : Nat} (hr : r % 256 = 0) (hρ : ρ < 128) (h : r < 2 ^ 63) :
    (W r ||| W ρ) = W (r + ρ) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, toNat_W (by omega), toNat_W (by omega), toNat_W (by omega)]
  have := Nat.two_pow_add_eq_or_of_lt (i := 8) (show ρ < 2 ^ 8 by omega) (r / 256)
  rw [show 2 ^ 8 * (r / 256) = r by omega] at this
  exact this.symm

/-- The log-sum-exp address in numbers. -/
private theorem lse_num {g : Nat} {v : V} {h c0 r ρ : Nat} (hc : v.sc.c0 = W c0)
    (hc' : c0 < 2 ^ 31) (hh : (Correction.coords p L g v.sc).head = W h) (hh' : h < 2 ^ 31)
    (hr : shl (rowOff p L g v.sc) 8 = W r) (hr0 : r % 256 = 0) (ht : r < 2 ^ 31) (hρ : ρ < 128)
    (hw : rowW L g = W ρ)
    (hfit : p.lseBase + 4 * (h * p.lseStride + (c0 + r + ρ)) < 2 ^ 64) :
    (lseAddr p L g v).toNat = p.lseBase + 4 * (h * p.lseStride + (c0 + r + ρ)) := by
  have s1 : headW p L g v.sc = W h := by
    show sext (Correction.coords p L g v.sc).head = _
    rw [hh]; exact sext_W hh'
  have s2 : truncBits 64 (cvtIntBits false IType.s 64 IType.s 32 (truncBits 32 (W c0))) = W c0 :=
    sext_W hc'
  have s3 : truncBits 64 (cvtIntBits false IType.s 64 IType.s 32 (truncBits 32 (W r))) =
      W r := sext_W ht
  have s4 : truncBits 32 (W ρ) = W ρ := r32_W (by omega)
  have t64 : ∀ x : BitVec 64, truncBits 64 x = x := fun x => by
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofNat, Nat.mod_mod]
    exact Nat.mod_eq_of_lt x.isLt
  unfold lseAddr
  rw [s1, hc, hr, hw]
  simp only [s2, s3, s4, t64, show ¬ (2 ≥ 64) by decide, ↓reduceIte, or_row hr0 hρ (show r <
    2 ^ 63 by omega)]
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, W,
    Nat.shiftLeft_eq]
  have e1 : h % 2 ^ 64 = h := by omega
  have e2 : c0 % 2 ^ 64 = c0 := by omega
  have e3 : (r + ρ) % 2 ^ 64 = r + ρ := by omega
  rw [e1, e2, e3]
  have e4 : (h * (p.lseStride % 2 ^ 64)) % 2 ^ 64 = h * p.lseStride % 2 ^ 64 := by
    rw [Nat.mul_mod_mod]
  rw [e4]
  generalize h * p.lseStride = z at hfit ⊢
  omega


/-- A final statistics read of stage `st` (`n = 0`: the row sum, `n = 1`: the maximum) at a
value state: its event and its `t.n + 1` statistics syncs. -/
private theorem stat_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hsc : Sched p L X S pr) {g i : Nat}
    (hg : g < L.threads) (hw : IsCorr L g) {d0 : Correction.D} {st : Fin 2} {ra : Nat} {a : Acc}
    {bs : List (Option Byte)}
    (h0 : V5.Frame.stateAt (Thread.code p L) X g i = some (some (.inr ⟨.correction, d0⟩)))
    (hs : d0.site = .fsum st ∨ d0.site = .fmax st) (hrd : At X g i ⟨ra, .rd a bs⟩) :
    ∃ t, Thread.tileMap p L (cta L g) = some t ∧
      At X g i ⟨ra, statRd L g st (if d0.site = .fsum st then 0 else 1) bs⟩ ∧
      bars X g i (statId st (warp L g - 8)) = t.n + 1 := by
  have hil : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hrd).1
  obtain ⟨t2, ins2, o2, hat2, hinv2, hc2, hf2⟩ :=
    Thread.fires_code hp hX hrd (fun x hx => by cases hx) h0
  have hs' : (Control.erase d0).site = .fsum st ∨ (Control.erase d0).site = .fmax st := hs
  obtain ⟨bs', hk2⟩ := TraceCorrSite.ev_stat hp hat2.1 hinv2 hc2 hf2 (fun x hx => by cases hx)
    (st := st) (.inr hs')
  have hσc := Thread.ctl_of_code_inr h0
  have hsc' : (Thread.roleErase p L g .correction d0).site = d0.site := rfl
  obtain ⟨tt, htt, hn, -, hb⟩ := post_bars hp hX ht hsc hg hw hil hσc
    (by rw [hsc']; rcases hs with h | h <;> rw [h] <;> rfl) st.isLt
    (by rw [hsc']; rcases hs with h | h <;> rw [h] <;> simp only [TraceScan.Corr.baseB] <;> omega)
  refine ⟨tt, htt, ?_, ?_⟩
  · rw [show (Control.erase d0).site = d0.site from rfl] at hk2
    rcases hs with h | h <;> rw [h] at hk2 ⊢ <;>
      simp only [Iface.statRd, TraceCorrSite.statN, Kind.rd.injEq] at hk2 <;>
      obtain ⟨rfl, rfl⟩ := hk2 <;> simpa using hrd
  · rw [hb, hsc']
    rcases hs with h | h <;> rw [h] <;> simp only [TraceScan.Corr.baseB] <;> omega


/-- **The LSE address of stage `hh`'s valid row** is the row's LSE location. -/
private theorem lse_addr (hp : Pre p L m) {g : Nat} {t : Tile} {v : V} (hb : t.batch < p.batch)
    (hhd : t.head < p.heads) (hr0 : t.row % 256 = 0) (hc0 : v.sc.c0 = W (p.qOffset t.batch))
    (hhead : (Correction.coords p L g v.sc).head = W t.head)
    (hrow : shl (rowOff p L g v.sc) 8 = W t.row) {hh : Fin 2} (hval : t.Valid p hh (row L g)) :
    (⟨.global, 0, (lseAddr p L g v + BitVec.ofInt 64 ((512 * hh.val : Nat) : Int)).toNat⟩ :
      Loc) = p.lseLoc (p.qOffset t.batch + t.rowOf hh (row L g)) t.head := by
  have hρ : row L g < 128 := Nat.mod_lt _ (by omega)
  have hhs := TraceScan.heads_small hp
  have hq1 := TraceScan.qOffset_lt hp (show t.batch + 1 ≤ p.batch by omega)
  have hl := (hp.lengths t.batch hb).1
  have hql : p.qLength t.batch = p.qOffset (t.batch + 1) - p.qOffset t.batch := rfl
  have htot := hp.qOffset_le_total (show t.batch + 1 ≤ p.batch by omega)
  have hrange := hp.ranges p.lseRegion (by simp)
  have hlseS := hp.lseStride
  have hhh := hh.isLt
  unfold Tile.Valid Tile.rowOf at hval
  simp only [Params.lseRegion] at hrange
  have hmul := Nat.mul_le_mul_right p.lseStride (show t.head ≤ p.heads - 1 by omega)
  have hfit : p.lseBase + 4 * (t.head * p.lseStride + (p.qOffset t.batch + t.row + row L g)) +
      512 * hh.val < 2 ^ 64 := by
    unfold Params.totalQ at hrange htot
    omega
  have hN := lse_num (v := v) (h := t.head) (c0 := p.qOffset t.batch) (r := t.row)
    (ρ := row L g) hc0 (by omega) hhead (by omega) hrow hr0 (by omega) hρ (row_W hp g)
    (by omega)
  simp only [Params.lseLoc, globalLoc, Loc.mk.injEq, true_and, BitVec.toNat_add, hN]
  rw [BitVec.toNat_ofInt]
  unfold Tile.rowOf
  omega


/-- **A correction lane of a CTA with a tile exits after the second pass.** -/
private theorem exit_late (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hsc : Sched p L X S pr) {g k : Nat} (hg : g < L.threads) (hw : IsCorr L g)
    {dc : Correction.Control.D} (hk : k < (X.tr g).length)
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, dc⟩)))
    {l : Bool} (hs : dc.site = .exit l) {t : Tile}
    (htm : Thread.tileMap p L (cta L g) = some t) : l = true := by
  have hr := TraceCorr.role_corr hw
  have hF := (TraceScan.Corr.cinv (pr := pr) hp hX hsc.1 hsc.2.1 hsc.2.2.1 hg hr k dc hk.le
    hσ).2 hk (hsc.2.2.2 g hg k)
  obtain ⟨r, nv', hFit, -, -, -⟩ := hF
  have hs0 : (TraceScan.Corr.toE dc).site = .exit l := by
    simp only [TraceScan.Corr.toE, TraceScan.Corr.siteE, hs]
  simp only [TraceScan.Fits, hs0, TraceScan.Fits.ExitAt] at hFit
  cases l
  · exfalso
    obtain ⟨n0, v0, -, R, hE, hcase⟩ := hFit
    have hc : g / L.block < L.grid := by
      have hth : g < L.grid * L.block := hg
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
    obtain ⟨hP, -⟩ := (TraceScan.scan_tile hp hc).1 t htm
    obtain rfl := TraceScan.endR_eq hp hE
    rcases hcase with ⟨hge, -⟩ | ⟨bal, hbal, -, -, -, hnp⟩
    · rw [hP.2.2.1] at hge; cases hge
    · obtain rfl := hbal.unique (TraceScan.balOf_balv _)
      exact hnp rfl hP
  · rfl


/-- **The location of a correction lane's global write** (the LSE word of a valid row of its
tile), from the control machine alone (no `CorrIn`). -/
theorem lse_loc (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hp : Pre p L m)
    (hX : Consistent L kernel Assumptions.all m X) (hsc : Sched p L X S pr) {g k : Nat}
    {e : Event} {a : Acc} {bs : List Byte} (hg : g < L.threads) (hw : IsCorr L g)
    (he : At X g k e) (hk : e.kind = .wr a bs) (hsp : a.loc.space = .global) (t : Tile)
    (htm : Thread.tileMap p L (cta L g) = some t) :
    ∃ st < 2, t.Valid p st (row L g) ∧
      a.loc = p.lseLoc (p.qOffset t.batch + t.rowOf st (row L g)) t.head ∧ a.size = 4 := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨dc, t0, ins, o, hσc, -, hev, hat, hinv, hc, hf⟩ :=
    TraceCorr.mem_fires hp hX ht hw he (.inr ⟨_, _, rfl⟩)
  rcases TraceCorr.wr_site hev with ⟨st, jj, hh, hs⟩ | ⟨hh, hs⟩
  · exfalso
    obtain ⟨bs', hk⟩ := TraceCorrSite.ev_fst hp hat hc hf (by simp) hs
    simp only [Kind.wr.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    simp [stageLoc] at hsp
  obtain ⟨bs', hk⟩ := TraceCorrSite.ev_lse hat hinv hc hf (by simp) hs
  simp only [Kind.wr.injEq] at hk
  obtain ⟨rfl, -⟩ := hk
  obtain ⟨t', htm', hb, hrl, hr0, hhd, hc0, hc1', hhead, hrow⟩ :=
    post_tile hp hX hsc hg hw hkl hσc (by rw [hs]; rfl)
  rw [htm] at htm'
  cases htm'
  have hg0 := ctl_guard k dc hkl.le hσc hh hs
  generalize hvs : dc.v.scheduler = vs at hg0
  have hsc' : vs.sc = dc.v.sc := by rw [← hvs]; rfl
  rw [← hsc'] at hc0 hc1' hhead hrow
  have hval := (guard_valid hp hb hrl hc0 hc1' hrow hh).mp hg0
  refine ⟨hh.val, hh.isLt, hval, ?_, rfl⟩
  have := lse_addr hp hb hhd hr0 hc0 hhead hrow hval
  rw [← this, ← hvs]

end Tile


private theorem readEReal_ev (e : EReal) :
    Assumption.readEReal .f32 (Assumption.erealValue .f32 e) = some (.ok e) := by
  unfold Assumption.erealValue
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · simp only [Assumption.readEReal, ite_true, pure, Except.pure, EReal.coe_toReal h1 h2]

private theorem ev_coe (x : ℝ) : Assumption.erealValue .f32 (x : EReal) = fv x := by
  simp [Assumption.erealValue, EReal.coe_ne_top, EReal.coe_ne_bot]

/-- **The LSE word of a row** with a nonzero FP32 row sum and an FP32 maximum. -/
private theorem lseSel_val (p : Params) {rs rm : ℝ} {x : Mx} (hx : x.1 = (rm : EReal))
    (hrs : rs ≠ 0) :
    lseSel p rs x = fv ((abiFloat p.scaleLog2Bits * rm + Real.logb 2 rs) * Math.ln2F) := by
  have hc : Assumption.erealCompare .ne (rs : EReal) ((0 : ℝ) : EReal) = true := by
    simp [Assumption.erealCompare, hrs]
  rw [lseSel, ite_eq_left hc, lseOf, hx, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ev_coe]
  rfl


/-! ## The second pass: the LSE stores before the exit -/

section late
variable {p : Params} {L : Launch} {g : Nat}
open TraceScan.Corr (lateOf)

private theorem lateOf_scan {s : Site} {l : Bool} (h : TraceCorr.scanCls s = some l) :
    lateOf s = l := by
  cases s <;> simp_all [TraceCorr.scanCls, lateOf]

private theorem passStart_late (late : Bool) (d : Correction.D) :
    lateOf (passStart p L g late d).site = late :=
  lateOf_scan (TraceCorr.passStart_cls late d)
private theorem afterTotal_late (k : Epilogue.Scan) (d : Correction.D) (x : BitVec 64) :
    lateOf (afterTotal p L g k d x).site = scanLate k :=
  lateOf_scan (TraceCorr.afterTotal_cls k d x)
private theorem enterRounds_late (d : Correction.D) :
    lateOf (enterRounds p L g d).site = false := by
  simp only [enterRounds, D.ite, D.mk']; split_ifs <;> rfl
private theorem roundEnd_late (d : Correction.D) : lateOf (roundEnd d).site = false := by
  simp only [roundEnd, D.ite, D.mk']; split_ifs <;> rfl
private theorem afterTiles_late {d d' : Correction.D} {x : BitVec 64}
    (h : afterTiles p L g d x = some d') : lateOf d'.site = false := by
  simp only [afterTiles, D.ite, D.mk'] at h
  split_ifs at h <;> cases h <;> rfl
private theorem afterVote_late (st : Fin 2) (d : Correction.D) (b : BitVec 64) :
    lateOf (afterVote st d b).site = false := by
  fin_cases st <;> simp only [afterVote, D.ite, D.mk', setB] <;> split_ifs <;> rfl
end late

/-- **The predecessor of a second-pass state**: a second-pass state, the end of the final stages,
or an LSE state. -/
private theorem late_back {p : Params} {L : Launch} {g : Nat} {d d' : Correction.D} {e : Event}
    (h : succ p L g d e = some (some d')) (hw : TraceScan.Corr.lateOf d'.site = true) :
    TraceScan.Corr.lateOf d.site = true ∨ d.site = .fdone 1 1 ∨ d.site = .lse 0 ∨
      d.site = .lse 1 := by
  rcases d with ⟨s, v, k⟩
  obtain ⟨pc, kd⟩ := e
  cases s
  all_goals simp only [succ] at h
  all_goals try (cases h; simp [TraceScan.Corr.lateOf] at hw ⊢; done)
  case word | q0 | q1 | uk =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · obtain ⟨x, rfl⟩ := word32_inv h; simp_all [TraceScan.Corr.lateOf, scAt]
    · cases h
  case down | up | total | pre =>
    cases kd <;> simp only [reduceCtorEq] at h
    obtain ⟨x, rfl⟩ := word32_inv h
    first
      | (rw [afterTotal_late] at hw; left; simpa [TraceScan.Corr.lateOf] using hw)
      | (simp_all [TraceScan.Corr.lateOf, scAt]; done)
      | (split at hw <;> simp_all [TraceScan.Corr.lateOf, scAt])
  case vote | rvote | wend =>
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    first
      | (rw [afterVote_late] at hw; cases hw)
      | (simp only [D.ite, scAt, D.mk'] at hw; split_ifs at hw <;>
          simp_all [TraceScan.Corr.lateOf])
  case tiles l =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · split_ifs at h with hl
      · cases h; left; simp [TraceScan.Corr.lateOf, hl]
      · obtain ⟨d1, hd1, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        rw [afterTiles_late hd1] at hw; cases hw
    · cases h
  case arr | nb | rarr =>
    split at h <;> (try contradiction) <;>
      (try simp only [Option.some.injEq] at h) <;> (try subst h) <;>
      first | (rw [passStart_late] at hw; cases hw) | (rw [enterRounds_late] at hw; cases hw) |
        (rw [roundEnd_late] at hw; cases hw) | (simp [TraceScan.Corr.lateOf] at hw)
  case fdone st0 k0 =>
    fin_cases st0 <;> fin_cases k0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h
    all_goals (try split_ifs at h)
    all_goals (simp only [Option.some.injEq, reduceCtorEq] at h)
    all_goals subst h
    all_goals first | (simp [TraceScan.Corr.lateOf] at hw; done) | (right; left; rfl)
  case lse h0 =>
    fin_cases h0
    · right; right; left; rfl
    · right; right; right; rfl
  case barEnd => cases h; left; simpa [TraceScan.Corr.lateOf] using hw
  case exit => cases h
  case rscale | fsum | fmax =>
    cases kd <;> simp only [reduceCtorEq] at h
    split at h
    · first | unfold scale32 at h | unfold real32 at h | unfold max32 at h
      split at h <;> (try split_ifs at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
        subst h <;> simp [TraceScan.Corr.lateOf] at hw
    · cases h
  case rld =>
    split_ifs at h
    all_goals try (simp only [Option.some.injEq, reduceCtorEq] at h)
    all_goals (cases kd <;> try simp only [reduceCtorEq] at h)
    all_goals (rename_i tk; cases tk <;> try simp only [reduceCtorEq] at h)
    all_goals (split at h <;> (try simp only [Option.some.injEq, reduceCtorEq] at h))
    all_goals subst h
    all_goals simp [TraceScan.Corr.lateOf] at hw
  case rldw | rst | fst =>
    split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp [TraceScan.Corr.lateOf] at hw
  case fw =>
    cases kd <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    split_ifs at hw <;> simp [TraceScan.Corr.lateOf] at hw
  case fld =>
    cases kd <;> (try simp only [reduceCtorEq] at h)
    rename_i tk; cases tk <;> (try simp only [reduceCtorEq] at h)
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [TraceScan.Corr.lateOf] at hw


private theorem guard_sc {p : Params} {L : Launch} {g : Nat} {v v' : V} (h : v.sc = v'.sc)
    (hh : Fin 2) : Guard p L g hh v ↔ Guard p L g hh v' := by
  unfold Guard limOf; rw [h]

/-- The end of the final stages starts the second pass only when both guards fail. -/
private theorem fdone_next {p : Params} {L : Launch} {g : Nat} {d d' : Correction.D} {e : Event}
    (h : succ p L g d e = some (some d')) (hs : d.site = .fdone 1 1)
    (hl : TraceScan.Corr.lateOf d'.site = true) :
    ¬ Guard p L g 0 d.v ∧ ¬ Guard p L g 1 d.v := by
  rcases d with ⟨s, v, k⟩
  simp only at hs
  subst hs
  simp only [succ] at h
  split_ifs at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [afterFinal, D.ite] at hl
    split_ifs at hl with h1 h2
    · exact ⟨by simpa [Guard, limOf] using h1, by simpa [Guard, limOf] using h2⟩
    · simp [TraceScan.Corr.lateOf] at hl
    · simp [TraceScan.Corr.lateOf] at hl
  · cases h

/-- Stage 0's LSE store starts the second pass only when stage 1's guard fails. -/
private theorem lse0_next {p : Params} {L : Launch} {g : Nat} {d d' : Correction.D} {e : Event}
    (h : succ p L g d e = some (some d')) (hs : d.site = .lse 0)
    (hl : TraceScan.Corr.lateOf d'.site = true) : ¬ Guard p L g 1 d.v := by
  rcases d with ⟨s, v, k⟩
  simp only at hs
  subst hs
  simp only [succ] at h
  split_ifs at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [afterLse, D.ite] at hl
    split_ifs at hl with h1
    · simpa [Guard, limOf] using h1
    · simp [TraceScan.Corr.lateOf] at hl
  · cases h

section Done
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}
open Iface

/-- An LSE state of stage `h` at index `i` holding the scheduler words `sc`, with an event. -/
private def LseAt (p : Params) (L : Launch) (X : Execution) (g i : Nat) (h : Fin 2)
    (sc : SchedD) : Prop :=
  ∃ (d1 : Correction.D) (e : Event),
    V5.Frame.stateAt (Thread.code p L) X g i = some (some (.inr ⟨.correction, d1⟩)) ∧
    d1.site = .lse h ∧ d1.v.sc = sc ∧ X.get (g, i) = some e

/-- **The LSE stores of a state**: an LSE state follows the end of the final stages (with the same
words), stage 1's follows stage 0's when stage 0's guard holds, and a second-pass state follows
the end of the final stages and the LSE stores of the stages whose guards hold. -/
private def Done (p : Params) (L : Launch) (X : Execution) (g j : Nat) (d : Correction.D) :
    Prop :=
  ((∃ h, d.site = .lse h) → ∃ i0 < j, ∃ d0 : Correction.D,
    V5.Frame.stateAt (Thread.code p L) X g i0 = some (some (.inr ⟨.correction, d0⟩)) ∧
    d0.site = .fdone 1 1 ∧ d0.v.sc = d.v.sc) ∧
  (d.site = .lse 1 → Guard p L g 0 d.v → ∃ i < j, LseAt p L X g i 0 d.v.sc) ∧
  (TraceScan.Corr.lateOf d.site = true → ∃ i0 < j, ∃ d0 : Correction.D,
    V5.Frame.stateAt (Thread.code p L) X g i0 = some (some (.inr ⟨.correction, d0⟩)) ∧
    d0.site = .fdone 1 1 ∧ ∀ h, Guard p L g h d0.v → ∃ i < j, LseAt p L X g i h d0.v.sc)

/-- **Every followed correction data state has its LSE stores.** -/
private theorem done (_hp : Pre p L m) {g : Nat} :
    ∀ k (d : Correction.D), k ≤ (X.tr g).length →
      V5.Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
      Done p L X g k d := by
  refine Thread.lift (R := Thread.role p L) (i := .correction)
    (fun d k => Done p L X g k d) ?_ ?_
  · intro k s e _ _ _
    show Done p L X g (k + 1) (D.mk' .setmax {})
    refine ⟨?_, ?_, ?_⟩ <;> simp [TraceScan.Corr.lateOf]
  · intro k d e d' hσ hP he hn
    change succ p L g d e = some (some d') at hn
    have hσ' : V5.Frame.stateAt (Thread.code p L) X g k =
        some (some (.inr ⟨.correction, d⟩)) := hσ
    obtain ⟨P1, P2, P3⟩ := hP
    refine ⟨fun ⟨hh, hs⟩ => ?_, fun hs hg0 => ?_, fun hl => ?_⟩
    · obtain ⟨-, hv, hpre, -⟩ := lse_pred hn hs
      rcases hpre with hpre | ⟨-, hpre⟩
      · exact ⟨k, by omega, d, hσ', hpre, by rw [hv]⟩
      · obtain ⟨i0, hi0, d0, h0, hs0, hsc0⟩ := P1 ⟨0, hpre⟩
        exact ⟨i0, by omega, d0, h0, hs0, by rw [hv, hsc0]⟩
    · obtain ⟨-, hv, hpre, hng⟩ := lse_pred hn hs
      rcases hpre with hpre | ⟨-, hpre⟩
      · exact absurd hg0 (hng hpre rfl)
      · exact ⟨k, by omega, d, e, hσ', hpre, by rw [hv], he⟩
    · rcases late_back hn hl with hl0 | hs | hs | hs
      · obtain ⟨i0, hi0, d0, h0, hs0, hall⟩ := P3 hl0
        refine ⟨i0, by omega, d0, h0, hs0, fun h hg => ?_⟩
        obtain ⟨i, hi, hat⟩ := hall h hg
        exact ⟨i, by omega, hat⟩
      · obtain ⟨hn0, hn1⟩ := fdone_next hn hs hl
        refine ⟨k, by omega, d, hσ', hs, fun h hg => ?_⟩
        fin_cases h
        · exact absurd hg hn0
        · exact absurd hg hn1
      · have hn1 := lse0_next hn hs hl
        obtain ⟨i0, hi0, d0, h0, hs0, hsc0⟩ := P1 ⟨0, hs⟩
        refine ⟨i0, by omega, d0, h0, hs0, fun h hg => ?_⟩
        have hg' := (guard_sc hsc0 h).mp hg
        fin_cases h
        · exact ⟨k, by omega, d, e, hσ', hs, hsc0.symm, he⟩
        · exact absurd hg' hn1
      · obtain ⟨i0, hi0, d0, h0, hs0, hsc0⟩ := P1 ⟨1, hs⟩
        refine ⟨i0, by omega, d0, h0, hs0, fun h hg => ?_⟩
        have hg' := (guard_sc hsc0 h).mp hg
        fin_cases h
        · obtain ⟨i, hi, d1, e1, h1, hs1, hsc1, he1⟩ := P2 hs hg'
          exact ⟨i, by omega, d1, e1, h1, hs1, by rw [hsc1, hsc0], he1⟩
        · exact ⟨k, by omega, d, e, hσ', hs, hsc0.symm, he⟩

end Done


/-! ## The ballot of a rescale round -/

/-- The factor read of a stage gives the ballot its factor. -/
private theorem rscale_val {p : Params} {L : Launch} {g : Nat} {d d' : Correction.D} {e : Event}
    {st : Fin 2} {a : Acc} {bs : List (Option Byte)} {f : ℝ} (hs : d.site = .rscale st)
    (hk : e.kind = .rd a bs) (hr : rebuild 3 bs = .ok (fv f))
    (h : succ p L g d e = some (some d')) : d'.site = .rvote st ∧ sOf d'.v st = .num f := by
  rcases d with ⟨s, v, k⟩
  obtain ⟨pc, kd⟩ := e
  simp only at hs hk
  subst hs hk
  simp only [succ, hr, scale32, Option.some.injEq] at h
  subst h
  refine ⟨rfl, ?_⟩
  fin_cases st <;> rfl

private theorem win_rst {st : Fin 2} {s : Site} {c : Nat} (hc : c < 8)
    (h : TraceCorr.win st s = some (5 + 3 * c)) : s = .rst st ⟨c, hc⟩ := by
  cases s <;> simp only [TraceCorr.win] at h <;> (try split_ifs at h with h1) <;>
    simp only [Option.some.injEq, reduceCtorEq] at h <;> (try omega)
  all_goals (subst h1; congr 1; apply Fin.ext; dsimp only; omega)

private theorem bal_ne {bal : BitVec 32} {l : Nat} (h : bal.getLsbD l = true) :
    Arith32.scmpi .eq .b (BitVec.ofNat 64 bal.toNat) 0 = false := by
  have hpos : bal.toNat ≠ 0 := by
    intro h0
    have : bal = 0 := BitVec.eq_of_toNat_eq (by simpa using h0)
    subst this
    simp at h
  have hlt := bal.isLt
  simp only [Arith32.scmpi, PTX.compare, Arith32.r32, Arith32.i32, truncBits]
  simp only [BitVec.toNat_ofNat]
  rw [decide_eq_false_iff_not]
  intro he
  apply hpos
  have h1 : (BitVec.ofInt 64 0).toNat = 0 := by decide
  rw [h1] at he
  simp at he
  omega

/-! ## The fields of `CorrValues` -/

section Exports
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : TraceSched.CollSched L}
  {pr : Nat → Nat → Bool}
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hsc : Sched p L X S pr)
  (hin : ∀ g < L.threads, Iface.IsCorr L g → ∀ k, CorrIn L X (Thread.tileMap p L) g k)
include hp hX ht hsc hin
open Iface

/-- `CorrValues.rescale`. -/
theorem rescale_of : ∀ {g k a vals j}, g < L.threads → IsCorr L g →
    X.TSt (g, k) a vals .s32x32b →
    j < vals.length → ∃ k' a' vals' x i ra bs f st u, k' < k ∧ X.TLd (g, k') a' vals' .s32x32b ∧
      tcDataCell32 L g a' j = tcDataCell32 L g a j ∧ vals'[j]? = some (.float .f32 x) ∧
      i < k ∧ At X g i ⟨ra, statRd L g st 0 bs⟩ ∧ ReadsScale bs f ∧
      vals[j]? = some (.float .f32 (x * f)) ∧ st < 2 ∧ Tm.InO st (tcDataCell32 L g a j) ∧
      bars X g i (statId st (warp L g - 8)) = u + 1 ∧
      arrs L X g k (.pFull ⟨st % 2, Nat.mod_lt _ (by decide)⟩) = u := by
  intro g k a vals j hg hw hst hj
  obtain ⟨k', a', vals', x, i, ra, bs, f, st, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, -, -⟩ := rescale_core hp hX ht hsc hg hw (hin g hg hw k) hst hj
  exact ⟨k', a', vals', x, i, ra, bs, f, st, r + 1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12⟩

/-- `CorrValues.rescale_ld`. -/
theorem rescale_ld_of : ∀ {g k a vals j}, g < L.threads → IsCorr L g →
    X.TSt (g, k) a vals .s32x32b →
    j < vals.length → ∃ k' a' vals' x i ra bs f st, k' < k ∧ X.TLd (g, k') a' vals' .s32x32b ∧
      tcDataCell32 L g a' j = tcDataCell32 L g a j ∧ vals'[j]? = some (.float .f32 x) ∧
      i < k ∧ At X g i ⟨ra, statRd L g st 0 bs⟩ ∧ ReadsScale bs f ∧
      vals[j]? = some (.float .f32 (x * f)) ∧ st < 2 ∧ Tm.InO st (tcDataCell32 L g a j) ∧
      bars X g i (statId st (warp L g - 8)) = Tm.pArr L X g st k + 1 ∧
      Tm.pArr L X g st k' = Tm.pArr L X g st k := by
  intro g k a vals j hg hw hst hj
  obtain ⟨k', a', vals', x, i, ra, bs, f, st, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    -, h13, h14⟩ := rescale_core hp hX ht hsc hg hw (hin g hg hw k) hst hj
  exact ⟨k', a', vals', x, i, ra, bs, f, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    by rw [h11, h13], by rw [h13, h14]⟩

omit hin in
/-- `CorrValues.final_round`. -/
theorem final_round_of : ∀ {g i a vals st t}, g < L.threads → IsCorr L g →
    X.TLd (g, i) a vals .s32x32b →
    (∀ j < vals.length, Tm.InO st (tcDataCell32 L g a j)) →
    polls L X g i (.oFull ⟨st % 2, Nat.mod_lt _ (by decide)⟩) = 1 →
    Thread.tileMap p L (cta L g) = some t →
    Tm.pArr L X g st i = t.n := by
  intro g i a vals st t hg hw hl hin' hpo htm
  obtain ⟨pc, he⟩ := hl
  have hq := TraceCorr.inrole_tc hp hX ht hw he
  have hi : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨dc, hσ, ⟨-, r, hcnt⟩, -, hcase⟩ := TraceCorr.tld_info hp hX hq he
  rcases hcase with ⟨st', c, hs, rfl, hlen⟩ | ⟨st', jj, hs, rfl, hlen⟩
  · exfalso
    have h0 := hin' 0 (by omega)
    rw [TraceCorrSite.cell_rld hp] at h0
    unfold Tm.InO at h0
    simp only at h0
    have hst : st = st'.val := by have := c.isLt; omega
    subst hst
    have hst2 : (⟨st'.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = st' :=
      Fin.ext (Nat.mod_eq_of_lt st'.isLt)
    rw [hst2, cnt_polls _ (.oF st') rfl, hcnt, hs] at hpo
    rcases fin2 st' with rfl | rfl <;> simp [cnt, vec] at hpo
  · have h0 := hin' 0 (by omega)
    rw [TraceCorrSite.cell_fld hp] at h0
    unfold Tm.InO at h0
    simp only at h0
    have hst : st = st'.val := by have := jj.isLt; omega
    subst hst
    obtain ⟨t', htm', hn, -, hb⟩ := post_bars hp hX ht hsc hg hw hi hσ (by rw [hs]; rfl)
      st'.isLt (by rw [hs]; simp only [TraceScan.Corr.baseB]; omega)
    rw [htm] at htm'
    cases htm'
    have e1 := hcnt (.sb st')
    have hb' : bars X g i (statId st' (warp L g - 8)) = (pre X g i).countP ((Ob.sb st').f L g) :=
      rfl
    rw [hb', e1, hs] at hb
    rw [pArr_eq, hcnt, hs]
    rcases fin2 st' with rfl | rfl <;> simp [cnt, vec, TraceScan.Corr.baseB] at hb ⊢ <;> omega


/-- `CorrValues.final`. -/
theorem final_of : ∀ {g k e} {a : Acc} {bs : List Byte}, g < L.threads → IsCorr L g →
    At X g k e → e.kind = .wr a bs → a.loc.space = .shared → ∃ st d, st < 2 ∧ d < 128 ∧
      a.loc = stageLoc L (cta L g) st (row L g) d 0 ∧ a.size = 4 ∧
      ∃ i a' vals j x, i < k ∧ X.TLd (g, i) a' vals .s32x32b ∧ j < vals.length ∧
        tcDataCell32 L g a' j = ⟨cta L g, row L g, 256 + 128 * st + d⟩ ∧
        polls L X g i (.oFull ⟨st % 2, Nat.mod_lt _ (by decide)⟩) = 1 ∧
        vals[j]? = some (.float .f32 x) ∧
      ∃ i2 ra bs2 rs, i2 < k ∧ At X g i2 ⟨ra, statRd L g st 0 bs2⟩ ∧
        (∀ t, Thread.tileMap p L (cta L g) = some t →
          bars X g i2 (statId st (warp L g - 8)) = t.n + 1) ∧
        ReadsF32 bs2 rs ∧ bs = (Value.float .f32 (x * (if rs ≠ 0 then rs⁻¹ else 1))).toBytes := by
  intro g k e a bs hg hw he hk hsp
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨dc, t, ins, o, hσc, -, hev, hat, hinv, hc, hf⟩ :=
    TraceCorr.mem_fires hp hX ht hw he (.inr ⟨_, _, rfl⟩)
  rcases TraceCorr.wr_site hev with ⟨st, jj, hh, hs⟩ | ⟨h, hs⟩
  swap
  · exfalso
    obtain ⟨bs', hk⟩ := TraceCorrSite.ev_lse hat hinv hc hf (by simp) hs
    simp only [Kind.wr.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    cases hsp
  obtain ⟨d, hσ, rfl⟩ := code_at hp hX ht hsc hg hw hkl.le (hin g hg hw k) hσc
  have hs' : d.site = .fst st jj hh := hs
  obtain ⟨t1, ins1, o1, hat1, -, hc1, hf1⟩ :=
    Thread.fires_code hp hX he (fun x hx => by cases hx) hσ
  have hv := TraceCorrSite.ev_fst_data hp hat1 hc1 hf1 (fun x hx => by cases hx) hs'
  simp only [Kind.wr.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨-, -, h3, h4⟩ := hist hp hX k d hkl.le hσ
  obtain ⟨i, hi, d0, pc0, a', vals, sh, h0, hs0, hl, hfl⟩ := h4 st jj (.inr ⟨hh, hs'⟩)
  have hq' := TraceCorr.inrole_tc hp hX ht hw hl
  obtain ⟨dc', hσc', ⟨-, r', hcnt'⟩, rfl, hcase⟩ := TraceCorr.tld_info hp hX hq' hl
  have hσ0 := Thread.ctl_of_code_inr h0
  rw [hσc'] at hσ0
  simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hσ0
  subst hσ0
  have hs0' : (Thread.roleErase p L g .correction d0).site = .fld st jj := hs0
  obtain ⟨rfl, hlen⟩ : a' = TraceCorrSite.fldAddr g st jj ∧ vals.length = 8 := by
    rcases hcase with ⟨st', c', h, -⟩ | ⟨st', j', h, h1, h2⟩
    · rw [hs0'] at h; cases h
    · rw [hs0'] at h
      simp only [Site.fld.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨h1, h2⟩
  obtain ⟨i2, hi2, d2, ra, a2, bs2, h2σ, hs2, hrd2, hreb⟩ := h3 st (by rw [hs']; rfl)
  obtain ⟨t2, ins2, o2, hat2, hinv2, hc2, hf2⟩ :=
    Thread.fires_code hp hX hrd2 (fun x hx => by cases hx) h2σ
  obtain ⟨bs', hk2⟩ := TraceCorrSite.ev_stat hp hat2.1 hinv2 hc2 hf2 (fun x hx => by cases hx)
    (st := st) (.inr (.inl (show (Control.erase d2).site = .fsum st from hs2)))
  rw [show (Control.erase d2).site = d2.site from rfl, hs2] at hk2
  simp only [Iface.statRd, TraceCorrSite.statN, Kind.rd.injEq] at hk2
  obtain ⟨rfl, rfl⟩ := hk2
  have hσ2c := Thread.ctl_of_code_inr h2σ
  have hs2' : (Thread.roleErase p L g .correction d2).site = .fsum st := hs2
  obtain ⟨tt, htt, hn, -, hb⟩ := post_bars hp hX ht hsc hg hw (by omega) hσ2c
    (by rw [hs2']; rfl) st.isLt (by rw [hs2']; simp only [TraceScan.Corr.baseB]; omega)
  have hbars : bars X g i2 (statId st (warp L g - 8)) = tt.n + 1 := by
    rw [hb, hs2']; simp only [TraceScan.Corr.baseB]; omega
  obtain ⟨x0, -, hx0⟩ := (hin g hg hw k).2.2.1 i2 hi2 ra st.val _ tt st.isLt hrd2 htt hbars
  have hxe := rebuild_f32 hx0
  rw [hreb] at hxe
  simp only [Except.ok.injEq, Value.float.injEq, true_and] at hxe
  have hj8 : 4 * hh.val + d.k.val < 8 := by have := hh.isLt; have := d.k.isLt; omega
  have hst2 : (⟨st.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = st :=
    Fin.ext (Nat.mod_eq_of_lt st.isLt)
  refine ⟨st.val, 8 * jj.val + 4 * hh.val + d.k.val, st.isLt,
    by have := jj.isLt; omega, rfl, rfl, i, _, vals, 4 * hh.val + d.k.val,
    d.v.ys (4 * hh.val + d.k.val), hi, ⟨pc0, hl⟩, by omega, ?_, ?_,
    flN_get hfl ((hin g hg hw k).1 i hi pc0 _ _ _ hl) (by omega), i2, ra, _, rsOf d.v st, hi2, hrd2,
    fun t' ht' => by rw [htt] at ht'; cases ht'; exact hbars,
    by rw [← hxe] at hx0; exact hx0, ?_⟩
  · rw [TraceCorrSite.cell_fld hp]; congr 1; omega
  · rw [hst2, cnt_polls _ (.oF st) rfl, hcnt', hs0']
    rcases fin2 st with rfl | rfl <;> simp [cnt, vec]
  · simp only [fRecip]

omit hin in
/-- `CorrValues.factor_rd`. -/
theorem factor_rd_of : ∀ {g k e st ρ d t} {a : Acc} {bs : List Byte}, g < L.threads →
    IsCorr L g → At X g k e → e.kind = .wr a bs → a.loc = stageLoc L (cta L g) st ρ d 0 →
    Thread.tileMap p L (cta L g) = some t → st < 2 → ∀ u, 1 ≤ u → u < t.n → ∃ i < k, ∃ ra bs',
      At X g i ⟨ra, statRd L g st 0 bs'⟩ ∧ bars X g i (statId st (warp L g - 8)) = u + 1 := by
  intro g k e st ρ d t a bs hg hw he hk hloc htm hst u hu1 hu2
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨dc, t0, ins, o, hσc, -, hev, hat, hinv, hc, hf⟩ :=
    TraceCorr.mem_fires hp hX ht hw he (.inr ⟨_, _, rfl⟩)
  rcases TraceCorr.wr_site hev with ⟨st', jj, hh, hs⟩ | ⟨h, hs⟩
  swap
  · exfalso
    obtain ⟨bs', hk⟩ := TraceCorrSite.ev_lse hat hinv hc hf (by simp) hs
    simp only [Kind.wr.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    simp [stageLoc] at hloc
  set stF : Fin 2 := ⟨st, hst⟩ with hstF
  have hsid : ∀ j, bars X g j (statId st (warp L g - 8)) =
      (pre X g j).countP ((Ob.sb stF).f L g) := fun j => rfl
  obtain ⟨t', htm', hn, -, hb⟩ := post_bars hp hX ht hsc hg hw hkl hσc (by rw [hs]; rfl) hst
    (by rw [hs]; simp only [TraceScan.Corr.baseB]; omega)
  rw [htm] at htm'
  cases htm'
  rw [hs] at hb
  simp only [TraceScan.Corr.baseB] at hb
  have hlt : u < (pre X g k).countP ((Ob.sb stF).f L g) := by rw [← hsid, hb]; omega
  obtain ⟨j, hjk, hcj, ej, hej, hfj⟩ := TraceCorr.nth_event _ hlt
  obtain ⟨pcj, kdj⟩ := ej
  obtain ⟨id, cnt', md, rfl⟩ : ∃ id cnt' md, kdj = .bar id cnt' md := by
    cases kdj <;> simp [Ob.f, Execution.isBarId] at hfj
    exact ⟨_, _, _, rfl⟩
  have hid : id = statId st (warp L g - 8) := by
    simpa [Ob.f, Execution.isBarId] using hfj
  have hq := TraceCorr.inrole_bar hp hX ht hw hej (by rw [hid]; simp [statId, barStart])
  obtain ⟨dj, hσj, hevj, -, -, rj, hcntj⟩ := TraceCorr.at_role hp hX hq hej (by simp)
  have hjl : j < (X.tr g).length := by omega
  rcases TraceCorr.bar_site hevj with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨hsj, hidj, -⟩
  · exfalso; rw [hid] at h2; simp only [statId] at h2; omega
  · exfalso; rw [hid] at h2; simp only [statId] at h2; omega
  rw [TraceCorr.nbW_toNat hw.1 hw.2, hid] at hidj
  have hK' : (Correction.barK dj.site).val = st := by
    have h1 := hidj; unfold statId at h1; omega
  have hK : Correction.barK dj.site = stF := Fin.ext hK'
  rcases hsj with ⟨kk, hsj⟩ | ⟨kk, hsj⟩ | ⟨kk, hsj⟩
  · exfalso
    rw [hsj] at hK
    simp only [Correction.barK] at hK
    subst hK
    have e1 := hcntj (.sb stF)
    rw [hsj] at e1
    rw [e1] at hcj
    have h01 : stF = 0 ∨ stF = 1 := fin2 stF
    rcases h01 with h | h <;> simp only [h] at hcj <;>
      simp [cnt, vec, TraceCorr.first1] at hcj <;> omega
  · rw [hsj] at hK
    simp only [Correction.barK] at hK
    subst hK
    obtain ⟨sj, vj, kj⟩ := dj
    simp only at hsj
    subst hsj
    have hσ1 : V5.Frame.stateAt (Thread.ctl p L) X g (j + 1) =
        some (some (.inr ⟨.correction, ⟨.rscale stF, vj, 0⟩⟩)) := by
      rw [Thread.step_role (R := Thread.roleCtl p L) hσj hej]; rfl
    have hj1 : j + 1 < k := by
      by_contra hcon
      have : j + 1 = k := by omega
      subst this
      rw [hσc] at hσ1
      simp only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hσ1
      rw [hσ1] at hs; cases hs
    obtain ⟨e1, he1⟩ := Thread.get_of_lt (X := X) (show j + 1 < (X.tr g).length by omega)
    have hub1 := Thread.not_last hX he1 (by omega)
    obtain ⟨t1, ins1, o1, hat1, hinv1, hc1, hf1⟩ := Thread.fires hp hX he1 hub1 hσ1
    obtain ⟨bs', hk1⟩ := TraceCorrSite.ev_stat hp hat1 hinv1 hc1 hf1 hub1 (st := stF) (.inl rfl)
    obtain ⟨pc1, kd1⟩ := e1
    simp only [TraceCorrSite.statN] at hk1
    subst hk1
    refine ⟨j + 1, hj1, pc1, bs', he1, ?_⟩
    rw [hsid]
    show ((X.tr g).take (j + 1)).countP _ = _
    rw [Thread.countP_succ hej]
    have hcj' : ((X.tr g).take j).countP ((Ob.sb stF).f L g) = u := hcj
    rw [hcj', hfj]
    rfl
  · exfalso
    rw [hsj] at hK
    simp only [Correction.barK] at hK
    subst hK
    obtain ⟨t'', htm'', -, -, hb'⟩ := post_bars hp hX ht hsc hg hw hjl hσj (by rw [hsj]; rfl) hst
      (by rw [hsj]; simp only [TraceScan.Corr.baseB]; omega)
    rw [htm] at htm''
    cases htm''
    rw [hsj] at hb'
    simp only [TraceScan.Corr.baseB] at hb'
    rw [hsid, hcj] at hb'
    omega


/-- `CorrValues.lse`. -/
theorem lse_of : ∀ {g k e} {a : Acc} {bs : List Byte}, g < L.threads → IsCorr L g →
    At X g k e → e.kind = .wr a bs → a.loc.space = .global → ∀ t,
    Thread.tileMap p L (cta L g) = some t →
    ∃ st < 2, t.Valid p st (row L g) ∧
      a.loc = p.lseLoc (p.qOffset t.batch + t.rowOf st (row L g)) t.head ∧ a.size = 4 ∧
      ∃ i1 i2 ra1 ra2 bs1 bs2 rs, i1 < k ∧ i2 < k ∧ At X g i1 ⟨ra1, statRd L g st 0 bs1⟩ ∧
        At X g i2 ⟨ra2, statRd L g st 1 bs2⟩ ∧
        bars X g i1 (statId st (warp L g - 8)) = t.n + 1 ∧
        bars X g i2 (statId st (warp L g - 8)) = t.n + 1 ∧ ReadsF32 bs1 rs ∧
        ∀ rm, ReadsF32 bs2 rm → rs ≠ 0 → bs = (Value.float .f32
          ((abiFloat p.scaleLog2Bits * rm + Real.logb 2 rs) * Math.ln2F)).toBytes := by
  intro g k e a bs hg hw he hk hsp t htm
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨dc, t0, ins, o, hσc, -, hev, hat, -, hc, hf⟩ :=
    TraceCorr.mem_fires hp hX ht hw he (.inr ⟨_, _, rfl⟩)
  rcases TraceCorr.wr_site hev with ⟨st, jj, hh, hs⟩ | ⟨hh, hs⟩
  · exfalso
    obtain ⟨bs', hk⟩ := TraceCorrSite.ev_fst hp hat hc hf (by simp) hs
    simp only [Kind.wr.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    simp [stageLoc] at hsp
  obtain ⟨d, hσ, rfl⟩ := code_at hp hX ht hsc hg hw hkl.le (hin g hg hw k) hσc
  have hs' : d.site = .lse hh := hs
  obtain ⟨t1, ins1, o1, hat1, hinv1, hc1, hf1⟩ :=
    Thread.fires_code hp hX he (fun x hx => by cases hx) hσ
  have hv := TraceCorrSite.ev_lse_data hat1 hinv1 hc1 hf1 (fun x hx => by cases hx) hs'
  simp only [Kind.wr.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨t', htm', hb, hrl, hr0, hhd, hc0, hc1', hhead, hrow⟩ :=
    post_tile hp hX hsc hg hw hkl hσc (by rw [hs]; rfl)
  rw [htm] at htm'
  cases htm'
  obtain ⟨h5, h6⟩ := hist2 hp hX k d hkl.le hσ
  have hval := (guard_valid hp hb hrl hc0 hc1' hrow hh).mp (h6 hh hs')
  obtain ⟨⟨i1, hi1, d1, ra1, a1, bs1, h1σ, hs1, hrd1, hreb1⟩,
    ⟨i2, hi2, d2, ra2, a2, bs2, h2σ, hs2, hrd2, hreb2⟩⟩ :=
    h5 hh (by rw [hs']; simp only [pst]; omega)
  obtain ⟨t1', ht1', hrd1', hb1⟩ := stat_at hp hX ht hsc hg hw h1σ (.inl hs1) hrd1
  obtain ⟨t2', ht2', hrd2', hb2⟩ := stat_at hp hX ht hsc hg hw h2σ (.inr hs2) hrd2
  rw [htm] at ht1' ht2'
  cases ht1'
  cases ht2'
  rw [hs1, ite_eq_left rfl] at hrd1'
  rw [hs2, ite_eq_right (by simp)] at hrd2'
  obtain ⟨x0, -, hx0⟩ := (hin g hg hw k).2.2.1 i1 hi1 ra1 hh.val bs1 t hh.isLt hrd1' htm hb1
  have hxe := rebuild_f32 hx0
  rw [hreb1] at hxe
  simp only [Except.ok.injEq, Value.float.injEq, true_and] at hxe
  refine ⟨hh.val, hh.isLt, hval, lse_addr hp hb hhd hr0 hc0 hhead hrow hval, rfl, i1, i2, ra1,
    ra2, bs1, bs2, rsOf d.v hh, hi1, hi2, hrd1', hrd2', hb1, hb2,
    by rw [← hxe] at hx0; exact hx0, fun rm hrm hrs => ?_⟩
  · have h1 := rebuild_f32 hrm
    rw [hreb2] at h1
    have h2 := congrArg (Assumption.readEReal .f32) (Except.ok.inj h1)
    rw [readEReal_ev] at h2
    simp only [Assumption.readEReal, ite_true, pure, Except.pure, Option.some.injEq,
      Except.ok.injEq] at h2
    rw [lseSel_val p h2 hrs]


/-- `CorrValues.lse_done`. -/
theorem lse_done_of : ∀ {g k pc} t st, g < L.threads → IsCorr L g → At X g k ⟨pc, .exit⟩ →
    Thread.tileMap p L (cta L g) = some t → st < 2 → t.Valid p st (row L g) →
    ∃ i a bs pc', i < k ∧ At X g i ⟨pc', .wr a bs⟩ ∧
      a.loc = p.lseLoc (p.qOffset t.batch + t.rowOf st (row L g)) t.head ∧ a.size = 4 := by
  intro g k pc t st hg hw he htm hst hval
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases Thread.start_or_role hp hX ht he (by simp) with hs | hq
  · exfalso
    rcases TraceStart.start_kind hp hX hg he (by simp) hs with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
  rw [TraceCorr.role_corr hw] at hq
  obtain ⟨dc, hσc, hev, -, -⟩ := TraceCorr.at_role hp hX hq he (by simp)
  obtain ⟨l, hs⟩ := TraceCorr.exit_site hev
  have hl := exit_late hp hX hsc hg hw hkl hσc hs htm
  subst hl
  obtain ⟨d, hσ, rfl⟩ := code_at hp hX ht hsc hg hw hkl.le (hin g hg hw k) hσc
  obtain ⟨-, -, P3⟩ := done hp k d hkl.le hσ
  obtain ⟨i0, hi0, d0, h0, hs0, hall⟩ := P3 (by
    rw [show d.site = .exit true from hs]; rfl)
  have hσ0c := Thread.ctl_of_code_inr h0
  have hs0' : (Thread.roleErase p L g .correction d0).site = .fdone 1 1 := hs0
  obtain ⟨t', htm', hb, hrl, hr0, hhd, hc0, hc1, hhead, hrow⟩ :=
    post_tile hp hX hsc hg hw (by omega) hσ0c (by rw [hs0']; rfl)
  rw [htm] at htm'
  cases htm'
  have hgd := (guard_valid hp hb hrl hc0 hc1 hrow ⟨st, hst⟩).mpr hval
  obtain ⟨i, hi, d1, e1, h1, hs1, hsc1, he1⟩ := hall ⟨st, hst⟩ hgd
  have hub := Thread.not_last hX he1 (by omega)
  obtain ⟨t1, ins1, o1, hat1, hinv1, hc1', hf1⟩ := Thread.fires_code hp hX he1 hub h1
  have hv := TraceCorrSite.ev_lse_data hat1 hinv1 hc1' hf1 hub hs1
  obtain ⟨pc1, kd1⟩ := e1
  simp only at hv
  subst hv
  refine ⟨i, _, _, pc1, hi, he1, ?_, rfl⟩
  have := lse_addr hp hb hhd hr0 (v := d1.v) (g := g) (by rw [hsc1]; exact hc0)
    (by rw [hsc1]; exact hhead) (by rw [hsc1]; exact hrow) (hh := ⟨st, hst⟩) hval
  exact this


/-- `CorrValues.skip`, for ballot predicates `pr` that are the lanes' own (`votePredX`). -/
theorem skip_of
    (hpr : ∀ {g i pc mask a bal}, X.get (g, i) = some ⟨pc, .vote mask a bal⟩ →
      pr g (TraceSched.colls X g i) = a) :
    ∀ {g st u i d ra bs f}, g < L.threads → IsCorr L g → st < 2 → d < 128 →
    At X g i ⟨ra, statRd L g st 0 bs⟩ → ReadsScale bs f →
    bars X g i (statId st (warp L g - 8)) = u + 1 → 1 ≤ u →
    (∀ t, Thread.tileMap p L (cta L g) = some t → u < t.n) →
    (∃ k', u + 1 ≤ Tm.pArr L X g st k') →
    (¬ ∃ k a vals j, X.TSt (g, k) a vals .s32x32b ∧ j < vals.length ∧
      tcDataCell32 L g a j = ⟨cta L g, row L g, 256 + 128 * st + d⟩ ∧
      arrs L X g k (.pFull ⟨st % 2, Nat.mod_lt _ (by decide)⟩) = u) →
    1 ≤ f := by
  intro g st u i d ra bs f hg hw hst hd hrd hf hb hu hut ⟨k', hk'⟩ hno
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨stF, rfl⟩ : ∃ s : Fin 2, s.val = st := ⟨⟨st, hst⟩, rfl⟩
  have hil : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hrd).1
  have hr := TraceCorr.role_corr hw
  have hrow : row L g < 128 := Nat.mod_lt _ (by omega)
  -- the read is stage `st`'s factor read
  obtain ⟨dc, t0, ins, o, hσc, ⟨-, r, hcnt⟩, hev, hat, hinv, hc, hf0⟩ :=
    TraceCorr.mem_fires hp hX ht hw hrd (.inl ⟨_, _, rfl⟩)
  have hsr : dc.site = .rscale stF := by
    rcases TraceCorr.rd_site hev with hs | ⟨st', hs⟩
    · obtain ⟨bs', h⟩ := TraceCorrSite.ev_scan hat hinv hc hf0 (by simp) hs
      simp only [statRd, Kind.rd.injEq] at h
      have h1 := congrArg (fun a : Acc => a.loc.space) h.1
      simp [statLoc] at h1
    · obtain ⟨bs', h⟩ := TraceCorrSite.ev_stat hp hat hinv hc hf0 (by simp) hs
      have hn : TraceCorrSite.statN dc.site ≤ 1 := by
        rcases hs with h | h | h <;> rw [h] <;> simp [TraceCorrSite.statN]
      simp only [statRd, Kind.rd.injEq] at h
      have h1 := congrArg (fun a : Acc => a.loc.addr) h.1
      simp only [statLoc] at h1
      have h2 := st'.isLt
      have h3 := stF.isLt
      have hst' : st' = stF := Fin.ext (by omega)
      have hn0 : TraceCorrSite.statN dc.site = 0 := by omega
      subst hst'
      rcases hs with h | h | h
      · exact h
      · exfalso
        obtain ⟨t, htm, -, -, hbt⟩ := post_bars hp hX ht hsc hg hw hil hσc (by rw [h]; rfl)
          hst (by rw [h]; simp only [TraceScan.Corr.baseB]; omega)
        rw [h] at hbt
        simp only [TraceScan.Corr.baseB] at hbt
        have := hut t htm
        omega
      · rw [h] at hn0; simp [TraceCorrSite.statN] at hn0
  have e1 := hcnt (.sb stF)
  have e2 := hcnt (.pF stF)
  rw [hsr] at e1 e2
  have hbi : bars X g i (statId stF (warp L g - 8)) =
      (pre X g i).countP ((Ob.sb stF).f L g) := rfl
  rw [hbi, e1] at hb
  have hpi : (pre X g i).countP ((Ob.pF stF).f L g) = u := by
    rw [e2]; rcases fin2 stF with h | h <;> subst h <;> simp [cnt, vec] at hb ⊢ <;> omega
  -- the factor
  have hrf : ReadsF32 bs f := by
    rcases hf with h | ⟨h1, -⟩
    · exact h
    · exact absurd h1 (by linarith)
  -- the P-full arrival of round `u`
  have hk'' : u < (pre X g k').countP ((Ob.pF stF).f L g) := by
    rw [← TraceCorr.pArr_eq]; omega
  obtain ⟨ja, hja, hcja, ea, hea, hfa⟩ := TraceCorr.nth_event _ hk''
  have hjal : ja < (X.tr g).length := (List.getElem?_eq_some_iff.mp hea).1
  have hija : i < ja := by
    by_contra hcon
    rcases Nat.lt_or_ge ja i with h | h
    · have h1 := Thread.countP_mono (X := X) (g := g) ((Ob.pF stF).f L g)
        (show ja + 1 ≤ i by omega)
      have h2 := Thread.countP_succ hea ((Ob.pF stF).f L g)
      unfold pre at hcja hpi
      rw [hfa] at h2
      simp only [↓reduceIte] at h2
      omega
    · have : ja = i := by omega
      subst this
      rw [hrd] at hea
      cases hea
      simp [Ob.f, arrivesOn, sourceArrive] at hfa
  have hne : ∀ x, x ≤ ja → i ≤ x → (pre X g x).countP ((Ob.pF stF).f L g) = u := by
    intro x hx hx'
    have h1 := Thread.countP_mono (X := X) (g := g) ((Ob.pF stF).f L g) hx'
    have h2 := Thread.countP_mono (X := X) (g := g) ((Ob.pF stF).f L g) hx
    unfold pre at hcja hpi ⊢
    omega
  -- the value states at the read and at the ballot
  have hσ1c : V5.Frame.stateAt (Thread.ctl p L) X g (i + 1) =
      some (some (.inr ⟨.correction, ⟨.rvote stF, dc.v, 0⟩⟩)) := by
    have hstep := Thread.step_role (R := Thread.roleCtl p L) hσc hrd
    rcases dc with ⟨s', v', k''⟩
    simp only at hsr
    subst hsr
    rw [hstep]; rfl
  obtain ⟨d0, hσ0, rfl⟩ := code_at hp hX ht hsc hg hw hil.le (hin g hg hw i) hσc
  have hs0 : d0.site = .rscale stF := hsr
  obtain ⟨d1, hσ1, hd1e⟩ := code_at hp hX ht hsc hg hw (k := i + 1) (by omega) (hin g hg hw (i + 1))
    hσ1c
  have hs01 : succ p L g d0 ⟨ra, statRd L g stF 0 bs⟩ = some (some d1) := by
    have h := hσ1
    rw [Thread.step_role (R := Thread.role p L) hσ0 hrd] at h
    have hn : (Thread.role p L g .correction).next d0 ⟨ra, statRd L g stF 0 bs⟩ =
      succ p L g d0 ⟨ra, statRd L g stF 0 bs⟩ := rfl
    rw [hn] at h
    rcases hs : succ p L g d0 ⟨ra, statRd L g stF 0 bs⟩ with _ | _ | d2 <;> rw [hs] at h <;>
      simp at h
    rw [h]
  obtain ⟨hs1, hsc1⟩ := rscale_val hs0 rfl (rebuild_f32 hrf) hs01
  obtain ⟨e1, he1⟩ := Thread.get_of_lt (X := X) (show i + 1 < (X.tr g).length by omega)
  have hnarr : (Ob.pF stF).f L g e1 = true → ja = i + 1 → False := by
    intro hfe hj
    obtain ⟨pc1, kd1⟩ := e1
    obtain ⟨t1, ins1, o1, hat1, hinv1, hc1, hf1⟩ := Thread.fires_code hp hX he1
      (fun x hx => by simp only at hx; subst hx; simp [Ob.f, arrivesOn, sourceArrive] at hfe)
      hσ1
    have hev1 := Correction.Data.shape hp hat1 hinv1 hc1 hf1
      (fun x hx => by simp only at hx; subst hx; simp [Ob.f, arrivesOn, sourceArrive] at hfe)
    simp only [Correction.Ev, hs1] at hev1
    obtain ⟨b, hb'⟩ := hev1
    subst hb'
    simp [Ob.f, arrivesOn, sourceArrive] at hfe
  have hi1 : i + 1 < ja := by
    by_contra hcon
    have hj : ja = i + 1 := by omega
    subst hj
    rw [he1] at hea
    cases hea
    exact hnarr hfa rfl
  have hub1 : ∀ x, e1.kind ≠ .ub x := Thread.not_last hX he1 (by omega)
  obtain ⟨t1, ins1, o1, hat1, hinv1, hc1, hf1⟩ := Thread.fires_code hp hX he1 hub1 hσ1
  have hev1 := Correction.Data.shape hp hat1 hinv1 hc1 hf1 hub1
  simp only [Correction.Ev, hs1, hsc1] at hev1
  obtain ⟨bal, hbal⟩ := hev1
  have hpred : Assumption.erealCompare .lt ((Sc.num f).real : EReal) ((1 : ℝ) : EReal) = true := by
    simp only [Assumption.erealCompare, Sc.real, EReal.coe_lt_coe_iff, decide_eq_true_eq]
    exact hlt
  rw [hpred] at hbal
  obtain ⟨pc1, kd1⟩ := e1
  simp only at hbal
  subst hbal
  have hrl := TraceScan.Corr.roleLedger hp hX hsc.1 hsc.2.1 hsc.2.2.1 (fun he => hpr he) hg hr
  obtain ⟨-, -, hpa, -⟩ := hrl.vote (Thread.ctl_of_code_inr hσ1) (hsc.2.2.2 g hg (i + 1)) he1
  have hrecv := (hsc.2.2.2 g hg (i + 2) (i + 1) (by omega)).2 _ _ _ _ he1
  have hlane : laneOf L g < 32 := Nat.mod_lt _ (by omega)
  have hlg : laneOf L g ≤ g := (Nat.mod_le _ _).trans (Nat.mod_le _ _)
  have hbit : bal.getLsbD (laneOf L g) = true := by
    rw [hrecv, S.getLsbD_ballot g _ hlane, Nat.sub_add_cancel hlg, ← hpa]
  have hσ2 : ∃ dc2 : Correction.Control.D, V5.Frame.stateAt (Thread.ctl p L) X g (i + 2) =
      some (some (.inr ⟨.correction, dc2⟩)) ∧ dc2.site = .rld stF 0 := by
    have hstep := Thread.step_role (R := Thread.roleCtl p L) (Thread.ctl_of_code_inr hσ1) he1
    rcases d1 with ⟨s1', v1, k1⟩
    simp only at hs1
    subst hs1
    refine ⟨_, hstep.trans rfl, ?_⟩
    show (afterVote stF _ (BitVec.ofNat 64 bal.toNat)).site = .rld stF 0
    simp only [afterVote, D.ite, bal_ne hbit]
    rfl
  -- the rescale window up to the round's P-full arrival
  obtain ⟨dc2, hσ2', hs2⟩ := hσ2
  have hw2 : TraceCorr.win stF dc2.site = some 3 := by rw [hs2]; simp [TraceCorr.win]
  have hcnt2 : ∀ n, i + 2 + n ≤ ja → (pre X g (i + 2 + n)).countP ((Ob.pF stF).f L g) =
      (pre X g (i + 2)).countP ((Ob.pF stF).f L g) := fun n hn => by
    rw [hne _ hn (by omega), hne _ (by omega) (by omega)]
  have hlt23 : ∀ n, n ≤ 23 → i + 2 + n < ja := by
    intro n hn
    by_contra hcon
    obtain ⟨dj, bj, hσj, hbj, -, hab3⟩ := TraceCorr.window hp hX hg hw hσ2' hw2 (ja - (i + 2))
      (by omega) (hcnt2 _ (by omega))
    have hbj' : bj = 3 + (ja - (i + 2)) := hab3 (le_refl 3)
    rw [show i + 2 + (ja - (i + 2)) = ja by omega] at hσj
    have hubj : ∀ x, ea.kind ≠ .ub x := fun x hx => by
      obtain ⟨pca, kda⟩ := ea
      simp only at hx
      subst hx
      simp [Ob.f, arrivesOn, sourceArrive] at hfa
    obtain ⟨tj, insj, oj, hatj, hinvj, hcj, hfj⟩ := Thread.fires hp hX hea hubj hσj
    have hevj := Correction.Control.shape hp hatj hinvj hcj hfj hubj
    obtain ⟨⟨tk, htk⟩, -⟩ := TraceCorr.win_tc hevj hubj hbj (by omega) (by omega)
    obtain ⟨pca, kda⟩ := ea
    simp only at htk
    subst htk
    simp [Ob.f, arrivesOn, sourceArrive] at hfa
  -- the store of the cell's chunk
  have hc8 : d / 16 < 8 := by omega
  have hkj := hlt23 (2 + 3 * (d / 16)) (by omega)
  obtain ⟨dk, bk, hσk, hbk, -, hab3⟩ := TraceCorr.window hp hX hg hw hσ2' hw2 (2 + 3 * (d / 16))
    (by omega) (hcnt2 _ (by omega))
  have hbk' : bk = 5 + 3 * (d / 16) := by have := hab3 (le_refl 3); omega
  rw [hbk'] at hbk
  have hsk := win_rst hc8 hbk
  obtain ⟨ek, hek⟩ := Thread.get_of_lt (X := X)
    (show i + 2 + (2 + 3 * (d / 16)) < (X.tr g).length by omega)
  have hubk := Thread.not_last hX hek (by omega)
  obtain ⟨tk, insk, ok, hatk, -, hck, hfk⟩ := Thread.fires hp hX hek hubk hσk
  obtain ⟨vals, -, hlen, hkk⟩ := TraceCorrSite.ev_rst hp hatk hck hfk hubk hsk
  obtain ⟨pck, kdk⟩ := ek
  simp only at hkk
  subst hkk
  have hst2 : (⟨stF.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = stF :=
    Fin.ext (Nat.mod_eq_of_lt stF.isLt)
  apply hno
  refine ⟨i + 2 + (2 + 3 * (d / 16)), _, vals, d % 16, ⟨pck, hek⟩, by omega, ?_, ?_⟩
  · rw [TraceCorrSite.cell_rld hp]
    congr 1
    dsimp only
    omega
  · rw [hst2, cnt_arrs _ (.pF stF) rfl, hne _ hkj.le (by omega)]

end Exports

/-- **The correction lanes' values** (`Iface.CorrValues`), for the correction warps' schedule with
their own ballot predicates (`votePredX`). -/
theorem corrValues_of {p : Params} {L : Launch} {m : Mem0} {X : Execution}
    {S : TraceSched.CollSched L} (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hsc : Sched p L X S (TraceScan.Corr.votePredX X))
    (hin : ∀ g < L.threads, Iface.IsCorr L g → ∀ k, CorrIn L X (Thread.tileMap p L) g k) :
    Iface.CorrValues p L X (Thread.tileMap p L) where
  rescale := rescale_of hp hX ht hsc hin
  skip := skip_of hp hX ht hsc hin (fun he => TraceScan.Corr.votePredX_spec he)
  final := final_of hp hX ht hsc hin
  rescale_ld := rescale_ld_of hp hX ht hsc hin
  final_round := final_round_of hp hX ht hsc
  factor_rd := factor_rd_of hp hX ht hsc
  lse := lse_of hp hX ht hsc hin
  lse_done := lse_done_of hp hX ht hsc hin

/-! ## The inputs of the correction lanes (`corrIn_of`)

The statistics clauses of `CorrIn` from the softmax lanes' stores (`Iface.SoftStats`, and
`MaxWords` for the maximum words of every row) through the statistics hand-off
(`Values.read_last`): a word-0 read is a rescale read after `u + 1` syncs, `1 ≤ u < t.n`, or the
final row-sum read after `t.n + 1` syncs (`stat_site`, `round_bars`, `post_bars`); a word-1 read is
the final maximum read. The loads are the premise `CorrLoads`. -/

section CorrIn
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : TraceSched.CollSched L}
  {pr : Nat → Nat → Bool}
open Iface
open Values (softLane statRounds rendezvous after_read po_before partner)

/-- **The correction lanes' accumulator loads return FP32 numbers** (the TMEM accumulator chain,
`Protocol/Values/PvChain` in the old tree). -/
@[expose] def CorrLoads (L : Launch) (X : Execution) : Prop :=
  ∀ g < L.threads, IsCorr L g → ∀ i pc a vals sh, At X g i ⟨pc, .tc (.ld a vals sh)⟩ →
    ∀ v ∈ vals, ∃ x, v = .float .f32 x

/-- **The softmax lanes' maximum words are encodings of extended reals below `+∞`** (for every
row; `SoftStats.rowMax` states the value for the valid rows). -/
@[expose] def MaxWords (L : Launch) (X : Execution) : Prop :=
  ∀ {h k e} {a : Acc} {bs : List Byte}, h < L.threads → IsSoft L h → At X h k e →
    e.kind = .wr a bs → a.loc = statLoc L (cta L h) (softStage L h) (row L h) 1 →
    ∃ x : Correction.Mx, bs = (Correction.mxVal x).toBytes

private theorem mx_cases (x : Correction.Mx) :
    Correction.mxVal x = .bits 32 (BitVec.ofNat 64 (FloatFmt.f32.layout.infPattern true)) ∨
      ∃ y : ℝ, Correction.mxVal x = .float .f32 y := by
  obtain ⟨x, hx⟩ := x
  unfold Correction.mxVal Assumption.erealValue
  simp only [hx, ↓reduceIte]
  split
  · left; rfl
  · right; exact ⟨_, rfl⟩

private theorem rebuild_mx (x : Correction.Mx) :
    rebuild 3 ((Correction.mxVal x).toBytes.map some) = .ok (Correction.mxVal x) := by
  rcases mx_cases x with h | ⟨y, h⟩ <;> rw [h] <;>
    exact PTX.V5.Core.rebuild_scalar (by simp [Value.bytes, FloatFmt.bytes]) rfl

private theorem mx_len (x : Correction.Mx) : (Correction.mxVal x).toBytes.length = 4 := by
  rcases mx_cases x with h | ⟨y, h⟩ <;> rw [h] <;>
    simp [Value.toBytes, Value.bytes, FloatFmt.bytes]

/-- A statistics read of a correction lane is at a statistics site of its stage. -/
private theorem stat_site (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) {g i ra st n : Nat} {bs : List (Option Byte)}
    (hw : IsCorr L g) (hst : st < 2) (hn : n < 2) (he : At X g i ⟨ra, statRd L g st n bs⟩) :
    ∃ d : Correction.Control.D,
      V5.Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.correction, d⟩)) ∧
      ((d.site = .rscale ⟨st, hst⟩ ∧ n = 0) ∨ (d.site = .fsum ⟨st, hst⟩ ∧ n = 0) ∨
        (d.site = .fmax ⟨st, hst⟩ ∧ n = 1)) := by
  obtain ⟨d, t, ins, o, hσ, -, hev, hat, hinv, hc, hf⟩ :=
    TraceCorr.mem_fires hp hX ht hw he (.inl ⟨_, _, rfl⟩)
  refine ⟨d, hσ, ?_⟩
  rcases TraceCorr.rd_site hev with hs | ⟨st', hs⟩
  · obtain ⟨bs', h⟩ := TraceCorrSite.ev_scan hat hinv hc hf (by simp) hs
    simp only [statRd, Kind.rd.injEq] at h
    obtain ⟨h1, -⟩ := h
    have := congrArg (fun a : Acc => a.loc.space) h1
    simp [statLoc] at this
  · obtain ⟨bs', h⟩ := TraceCorrSite.ev_stat hp hat hinv hc hf (by simp) hs
    simp only [statRd, Kind.rd.injEq, Acc.mk.injEq] at h
    obtain ⟨⟨hl, -⟩, -⟩ := h
    have hr : row L g < 128 := Nat.mod_lt _ (by decide)
    have hN : TraceCorrSite.statN d.site < 2 := by
      rcases hs with h | h | h <;> rw [h] <;> simp [TraceCorrSite.statN]
    simp only [statLoc, Loc.mk.injEq, true_and] at hl
    have h2 := st'.isLt
    have hst' : st = st'.val ∧ n = TraceCorrSite.statN d.site := by omega
    obtain ⟨rfl, rfl⟩ := hst'
    rcases hs with h | h | h <;> rw [h] <;> simp [TraceCorrSite.statN]

/-- **A rescale round's state**: the CTA has a tile, and the round index `r` has `r + 2 ≤ t.n`. -/
private theorem round_link (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hsc : Sched p L X S pr) {g i : Nat} (hg : g < L.threads) (hw : IsCorr L g)
    {d : Correction.Control.D} (hi : i < (X.tr g).length)
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.correction, d⟩)))
    (hround : TraceScan.Corr.IsRound d.site = true) :
    ∃ t r, Thread.tileMap p L (cta L g) = some t ∧ r + 2 ≤ t.n ∧
      TraceScan.Corr.nR p L g = t.n - 1 ∧ TraceScan.picks p (cta L g) = true ∧
      (pre X g i).countP isBarEv = TraceScan.Corr.baseB d.site + 2 * r := by
  have hr := TraceCorr.role_corr hw
  have hF := (TraceScan.Corr.cinv (pr := pr) hp hX hsc.1 hsc.2.1 hsc.2.2.1 hg hr i d hi.le
    hσ).2 hi (hsc.2.2.2 g hg i)
  obtain ⟨r, nv', hFit, hSide, -, hnb⟩ := hF
  simp only [TraceScan.Corr.Side, hround, ↓reduceIte] at hSide
  obtain ⟨-, hlt, hr2, -⟩ := hSide
  have hs0 : (TraceScan.Corr.toE d).site = .ready 0 := by
    revert hround
    unfold TraceScan.Corr.toE
    cases d.site <;> simp [TraceScan.Corr.IsRound, TraceScan.Corr.siteE]
  have hpk := TraceScan.Corr.mid_picks hp hs0 hFit
  have hc : g / L.block < L.grid := by
    have hth : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
  simp only [TraceScan.Fits, hs0] at hFit
  obtain ⟨R, bal, ⟨⟨hP, -⟩, -⟩, -⟩ := hFit
  obtain ⟨t, htm⟩ := TraceScan.Corr.picked_tile hp hc hP
  have hR := TraceScan.Corr.corr_rounds hp hg htm
  have hn : TraceScan.Corr.nR p L g = (TraceScan.Corr.refBlocks p L g).toNat - 1 := by
    simp only [TraceScan.Corr.nR, hlt, Bool.false_eq_true, ↓reduceIte]
  exact ⟨t, r, htm, by omega, hR, hpk, hnb⟩

/-- **The syncs before a rescale read**: one more than the round `u`, `1 ≤ u < t.n`. -/
private theorem round_bars (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hsc : Sched p L X S pr) {g i : Nat}
    (hg : g < L.threads) (hw : IsCorr L g) {d : Correction.Control.D} {st : Fin 2}
    (hi : i < (X.tr g).length)
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.correction, d⟩)))
    (hs : d.site = .rscale st) :
    ∃ t u, Thread.tileMap p L (cta L g) = some t ∧
      bars X g i (statId st.val (warp L g - 8)) = u + 1 ∧ 1 ≤ u ∧ u < t.n := by
  obtain ⟨t, r, htm, hr2, hR, hpk, hnb⟩ := round_link hp hX hsc hg hw hi hσ (by rw [hs]; rfl)
  refine ⟨t, r + 1, htm, ?_, by omega, by omega⟩
  have hw' : Thread.warp L g = warp L g := rfl
  rw [bars_eq hp hX ht hsc hg hw, hnb, hw']
  have hnr := TraceScan.Corr.nR_block (p := p) (L := L) hp g
  have hc : cta L g = g / L.block := rfl
  rw [hs, stat_count st.isLt hw.1 hw.2 hpk rfl (by
    rw [hc, ← hnr, hR]; simp only [TraceScan.Corr.baseB]; omega)]
  simp only [TraceScan.Corr.baseB]
  omega

/-- **The syncs before a final read**: `t.n + 1`. -/
private theorem final_bars (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hsc : Sched p L X S pr) {g i : Nat}
    (hg : g < L.threads) (hw : IsCorr L g) {d : Correction.Control.D} {st : Fin 2}
    (hi : i < (X.tr g).length)
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.correction, d⟩)))
    (hs : d.site = .fsum st ∨ d.site = .fmax st) :
    ∃ t, Thread.tileMap p L (cta L g) = some t ∧
      bars X g i (statId st.val (warp L g - 8)) = t.n + 1 := by
  obtain ⟨t, htm, hn, -, hb⟩ := post_bars hp hX ht hsc hg hw hi hσ
    (by rcases hs with h | h <;> rw [h] <;> rfl) st.isLt
    (by rcases hs with h | h <;> rw [h] <;> simp only [TraceScan.Corr.baseB] <;> omega)
  refine ⟨t, htm, ?_⟩
  rw [hb]
  rcases hs with h | h <;> rw [h] <;> simp only [TraceScan.Corr.baseB] <;> omega

/-- The softmax lane's statistics barrier and word, in the correction lane's terms. -/
private theorem partner_eqs (hp : Pre p L m) {g st : Nat} (hg : g < L.threads) (hc : IsCorr L g)
    (hst : st < 2) :
    statId (softStage L (softLane L (cta L g) st (row L g)))
        (warp L (softLane L (cta L g) st (row L g)) % 4) = statId st (warp L g - 8) ∧
    (∀ n, statLoc L (cta L (softLane L (cta L g) st (row L g)))
      (softStage L (softLane L (cta L g) st (row L g)))
      (row L (softLane L (cta L g) st (row L g))) n = statLoc L (cta L g) st (row L g) n) := by
  obtain ⟨-, -, hss, hcta, hrow, -, hwk⟩ := Values.partner hp hg hc hst
  exact ⟨by rw [hss, hwk], fun n => by rw [hcta, hss, hrow]⟩

/-! ### The statistics hand-off without the memory bundle

Copies of `Protocol.sh_intent` (writes only), `Values.writer` and `Values.read_last` that take the
value-free memory facts of `Ref/LocalMem.lean` instead of `Protocol.MemFacts` (whose
`wr_global` field needs the value facts), and the canonical spins of `Lib/PollSpin.lean`. -/

section Hand
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (htr : V5.Frame.Tracked (Thread.ctl p L) X) (htf : ThreadFacts L X)
open Protocol (ShAcc contains_bounds loc_of_one countP_take_succ countP_take_le)

include hp hX htr htf in
/-- Every write of shared memory is in the map (`Protocol.sh_intent`, writes). -/
private theorem sh_write {r : AsyncCopy.Ref} {a : Acc} (hi : X.Intent r a true)
    (hs : a.loc.space = .shared) : ShAcc L X r a true := by
  rcases r with ⟨g, k⟩ | ⟨⟨g, k⟩, part⟩
  · rcases hi with ⟨bs, ⟨pc, he⟩, h⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | hr
    · cases h
    · have hg := V5.Frame.lt_of_get hX he
      rcases LocalMem.Sh.wr_sh hp hX htr hg he hs with ⟨h1, h2⟩ | ⟨h1, st, h2⟩ | ⟨h1, h2⟩
      · exact .statWr h1 h2 he
      · exact .fstWr h1 st h2 he
      · exact .allocWr h1 h2 he
    · obtain ⟨o, n, hr⟩ := hr
      exact (noActualRmw hX hr).elim
  · obtain ⟨hw, hfp⟩ := hi
    cases part with
    | writeCopy =>
      obtain ⟨sp, ⟨pc, he⟩, -, rfl⟩ := hfp
      exact .rowCp (LocalMem.Kinds.copy_ld hp hX htr (V5.Frame.lt_of_get hX he) he) he
    | writeElem j =>
      obtain ⟨sp, ⟨pc, he⟩, hj⟩ := hfp
      simp [AsyncCopy.Spec.elems, AsyncCopy.Spec.elemOffsets,
        (actualCopyShape hX ⟨pc, he⟩).whole] at hj
    | writeLoad x y z =>
      obtain ⟨sp, al, ⟨pc, he⟩, hl, hz⟩ := hfp
      obtain ⟨hw, st, hb⟩ := LocalMem.Kinds.tma_box hp hX htf htr (V5.Frame.lt_of_get hX he) he hl
      exact .tmaWr hw he hz hl st hb
    | writeStore x y z =>
      obtain ⟨sp, al, -, hl, -⟩ := hfp
      rw [Execution.store_writeLoc_global hl] at hs; cases hs
    | writeCta c =>
      obtain ⟨_, _, hi, -⟩ := hfp
      exact (noClcIssue hX hi).elim
    | oldElem j =>
      obtain ⟨sp, r, ⟨pc, he⟩, hr, -⟩ := hfp
      rw [(actualCopyShape hX ⟨pc, he⟩).whole] at hr; cases hr
    | oldStore x y z =>
      obtain ⟨sp, al, hi, hr, -⟩ := hfp
      rw [(actualTensorStoreForm hX hi).2.2] at hr; cases hr
    | _ => first | exact hfp.elim | (simp [AsyncCopy.Part.writes] at hw)

include hp hX htr htf in
/-- **The writers of a statistics word** (`Values.writer`). -/
private theorem writer' {g st n q : Nat} (hg : g < L.threads) (hc : IsCorr L g)
    (hst : st < 2) (hn : n < 2) (hq : q < 4) {w : AsyncCopy.Ref} {dst : Acc} {ws : List Byte}
    (hw : X.MemWrites w dst ws) (hcov : dst.Covers ((statLoc L (cta L g) st (row L g) n).at q)) :
    ∃ k pc, w = .thread (softLane L (cta L g) st (row L g), k) ∧
      At X (softLane L (cta L g) st (row L g)) k ⟨pc, .wr dst ws⟩ ∧
      Protocol.StatWrAt L (softLane L (cta L g) st (row L g)) dst ∧
      dst.loc = statLoc L (cta L g) st (row L g) n := by
  obtain ⟨hh, hs, hss, hcta, hrow, -, -⟩ := partner hp hg hc hst
  have hb := hp.block
  have hsp : dst.loc.space = .shared := hcov.1.symm
  obtain ⟨-, h2, h3, h4⟩ := id hcov
  have hrl : row L g < 128 := by unfold row; omega
  cases sh_write hp hX htr htf hw.intent hsp with
  | @statWr g' k pc a bs hw' h he =>
    obtain ⟨hz, n', hn', hloc⟩ := h
    have hsl : softStage L g' < 2 := by simp only [IsSoft, softStage] at hw' ⊢; omega
    rw [hloc] at h2 h3 h4
    rw [hz] at h4
    simp only [statLoc, Loc.at] at h2 h3 h4
    have hrl' : row L g' < 128 := by unfold row; omega
    have hnn : n' = n ∧ softStage L g' = st ∧ row L g' = row L g := by omega
    obtain ⟨rfl, hs1, hr1⟩ := hnn
    have hgg : g' = softLane L (cta L g) st (row L g) := by
      simp only [IsSoft, softStage, row, cta, softLane, warp, hb] at hw' hs1 hr1 h2 ⊢
      have := Nat.div_add_mod' g' 512
      omega
    subst hgg
    have hws : ws = bs := by
      rcases hw with hw | ⟨old, hrmw⟩
      · obtain ⟨pc', he'⟩ := hw
        rw [he] at he'
        cases he'
        rfl
      · obtain ⟨pc', he'⟩ := hrmw
        rw [he] at he'
        cases he'
    subst hws
    refine ⟨k, pc, rfl, he, ⟨hz, n', hn', hloc⟩, ?_⟩
    rw [hloc, hs1, hr1, hcta]
  | allocWr _ h _ =>
    exfalso
    obtain ⟨hz, hloc⟩ := h; rw [hloc] at h3 h4; rw [hz] at h4
    simp only [statLoc, Loc.at] at h3 h4; omega
  | fstWr _ st' h _ =>
    exfalso
    obtain ⟨-, q', -, w', -, hloc⟩ := h; rw [hloc] at h3; simp only [statLoc, Loc.at] at h3
    omega
  | @rowCp g' k pc sp hw' he =>
    exfalso
    obtain ⟨-, -, c3', -⟩ := contains_bounds (by nofun)
      (htf.ld.kv_dst (V5.Frame.lt_of_get hX he) hw' he rfl _ hcov)
    simp only [Sh.base, statLoc, Loc.at] at c3'; omega
  | tmaWr _ _ hz _ st' hbx =>
    exfalso
    obtain h0 := loc_of_one hz hcov
    rcases hbx with ⟨-, hq'⟩ | ⟨-, hq'⟩ <;>
      · rw [h0] at hq'
        obtain ⟨-, -, c3', -⟩ := contains_bounds (by nofun) hq'
        simp only [Sh.base, statLoc, Loc.at] at c3'; omega

include hp hX htr htf in
/-- **A correction read returns the last store of its window** (`Values.read_last`). -/
private theorem read_last' (hR : Protocol.StatRounds L X)
    {g j st u n ra bs} (hg : g < L.threads) (hc : IsCorr L g) (hst : st < 2) (hn : n < 2)
    (hr : At X g j ⟨ra, statRd L g st n bs⟩) (hb : bars X g j (statId st (warp L g - 8)) = u + 1)
    {G0 : Nat}
    (h0 : ∀ i pc, At X (softLane L (cta L g) st (row L g)) i
        ⟨pc, .bar (statId st (warp L g - 8)) (some 64) .arrive⟩ →
      bars X (softLane L (cta L g) st (row L g)) i (statId st (warp L g - 8)) = u →
      ∃ k < i, ∃ pc' a ws, At X (softLane L (cta L g) st (row L g)) k ⟨pc', .wr a ws⟩ ∧
        a.loc = statLoc L (cta L g) st (row L g) n ∧
        G0 ≤ bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)))
    (hlen : ∀ k pc a ws, At X (softLane L (cta L g) st (row L g)) k ⟨pc, .wr a ws⟩ →
      a.loc = statLoc L (cta L g) st (row L g) n →
      G0 ≤ bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)) →
      bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)) ≤ u →
      ws.length = 4) :
    ∃ k pc a ws, At X (softLane L (cta L g) st (row L g)) k ⟨pc, .wr a ws⟩ ∧
      a.loc = statLoc L (cta L g) st (row L g) n ∧
      G0 ≤ bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)) ∧
      bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)) ≤ u ∧
      bs = ws.map some := by
  classical
  set h := softLane L (cta L g) st (row L g)
  set id := statId st (warp L g - 8)
  set l := statLoc L (cta L g) st (row L g) n
  obtain ⟨hh, hs, hss, hcta, hrow, -, hwk⟩ := partner hp hg hc hst
  obtain ⟨i, pci, hi, hiu, hbef⟩ := rendezvous hp hX htf hg hc hst hr hb
  obtain ⟨k0, hk0, pc0, a0, ws0, hw0, hl0, hg0⟩ := h0 i pci hi hiu
  let P : Nat → Prop := fun k => ∃ pc a ws, At X h k ⟨pc, .wr a ws⟩ ∧ a.loc = l ∧
    G0 ≤ bars X h k id ∧ bars X h k id ≤ u
  have hbk : ∀ k, k ≤ i → bars X h k id ≤ u := fun k hk => by
    have h1 : bars X h k id ≤ bars X h i id := countP_take_le _ (X.tr h) hk
    have h2 : bars X h i id = u := hiu
    omega
  have hP0 : P k0 := ⟨pc0, a0, ws0, hw0, hl0, hg0, hbk k0 hk0.le⟩
  set ks := Nat.findGreatest P i with hks
  have hPk : P ks := Nat.findGreatest_spec (P := P) hk0.le hP0
  have hk0s : k0 ≤ ks := Nat.le_findGreatest hk0.le hP0
  have hksi : ks ≤ i := Nat.findGreatest_le i
  obtain ⟨pcs, as, wss, hws, hls, hgs, hus⟩ := hPk
  have hksl : ks < i := by
    rcases Nat.lt_or_eq_of_le hksi with h1 | h1
    · exact h1
    · exfalso
      rw [h1] at hws
      have := hws.symm.trans hi
      cases this
  -- every window store is at or before `ks`
  have hmax : ∀ k, P k → k ≤ ks := by
    intro k hk
    by_contra hgt
    by_cases hki : k ≤ i
    · exact Nat.findGreatest_is_greatest (P := P) (by omega) hki hk
    · obtain ⟨-, -, -, -, -, -, hku⟩ := hk
      have h1 : bars X h (i + 1) id = bars X h i id + 1 :=
        countP_take_succ (P := Execution.isBarId id) hi (by simp [Execution.isBarId]; rfl)
      have h2 : bars X h (i + 1) id ≤ bars X h k id :=
        countP_take_le (Execution.isBarId id) (X.tr h) (show i + 1 ≤ k by omega)
      have h3 : bars X h i id = u := hiu
      omega
  have hvis : baseCausality L X (h, ks) (g, j) := hbef ks hksl
  have hrd : X.MemReads (.thread (g, j))
      ⟨l, 4, false, false, .cta, 0, false⟩ bs := .inl ⟨ra, hr⟩
  have hbl : bs.length = 4 := (hX.rf _ _ bs hrd).1
  have hwas : Protocol.StatWrAt L h as := by
    rcases LocalMem.Sh.wr_sh hp hX htr hh hws (by rw [hls]; rfl) with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h2
    · simp only [IsCorr, IsSoft] at h1 hs; omega
    · simp only [IsMma, IsSoft] at h1 hs; omega
  have hzs : as.size = 4 := hwas.1
  refine ⟨ks, pcs, as, wss, hws, hls, hgs, hus, ?_⟩
  have hwl : wss.length = 4 := hlen ks pcs as wss hws hls hgs hus
  apply List.ext_getElem?
  intro q
  by_cases hq : q < 4
  · have hcq : as.Covers (l.at q) := by
      rw [show as = { as with loc := l, size := 4 } by cases as; simp_all]
      exact Acc.covers_at hq
    have hws' : X.MemWrites (.thread (h, ks)) as wss := .inl ⟨pcs, hws⟩
    have hres := read_byte_of_writers_hidden hX hrd (k := q) hq
      (fun w => w = .thread (h, ks)) wss[q]? hws' hcq (.direct (.of_base L hvis)) ?_ ?_
    · rw [hres, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by omega)]
      rfl
    · rintro w dst written rfl hw' hcov
      obtain ⟨k', pc', hkk, hw'', -, -⟩ := writer' hp hX htr htf hg hc hst hn hq hw' hcov
      cases hkk
      have he2 : X.get (h, ks) = _ := hw''
      rw [hws] at he2
      cases he2
      simp only [wbyte, hls, Loc.at, Nat.add_sub_cancel_left]
    · intro w' dst' bytes hw' hcov
      obtain ⟨k', pc', rfl, hw'', hwa', hl'⟩ := writer' hp hX htr htf hg hc hst hn hq hw' hcov
      by_cases hgt : u < bars X h k' id
      · exact .inr (.inr (.direct (.of_base L
          (after_read hp hX htf (fun _ _ _ _ _ _ _ he => poll_canonical hX he) hR hg hc hst hr
            hb hw'' hwa' hgt))))
      by_cases heq : k' = ks
      · exact .inl (by rw [heq])
      right; left
      have hkk : k' < ks := by
        by_cases hG : G0 ≤ bars X h k' id
        · have := hmax k' ⟨pc', dst', bytes, hw'', hl', hG, by omega⟩
          omega
        · have hlt : k' < k0 := by
            by_contra hge
            have := countP_take_le (Execution.isBarId id) (X.tr h) (show k0 ≤ k' by omega)
            rw [Protocol.bars_eq] at hG hg0
            omega
          omega
      exact .direct (.of_base L (po_before hw'' hws rfl rfl hcov hcq hkk))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
end Hand

section Reads
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (htr : V5.Frame.Tracked (Thread.ctl p L) X) (htf : ThreadFacts L X)
  {D : Nat → RowData} (hss : SoftStats p L X (Thread.tileMap p L) D)
include hp hX htr htf hss

/-- **A word-0 read after `u + 1` syncs, `1 ≤ u ≤ t.n`**, returns a store of round `u`: the factor
of the round (`u < t.n`) or the row sum (`u = t.n`). -/
private theorem word0_read {g i ra st u : Nat} {bs : List (Option Byte)} {t : Tile}
    (hg : g < L.threads) (hc : IsCorr L g) (hst : st < 2)
    (hTc : Thread.tileMap p L (cta L g) = some t) (hr : At X g i ⟨ra, statRd L g st 0 bs⟩)
    (hb : bars X g i (statId st (warp L g - 8)) = u + 1) (hu1 : 1 ≤ u) (hut : u ≤ t.n) :
    (u < t.n → ReadsScale bs ((D (softLane L (cta L g) st (row L g))).f u)) ∧
      (u = t.n → ReadsF32 bs (D (softLane L (cta L g) st (row L g))).rs) := by
  obtain ⟨hh, hs, -, hcta, -, -, -⟩ := Values.partner hp hg hc hst
  obtain ⟨hid, hloc⟩ := partner_eqs hp hg hc hst
  have hTc' : Thread.tileMap p L (cta L (softLane L (cta L g) st (row L g))) = some t := by
    rw [hcta]; exact hTc
  have hst' : ∀ k pc a ws, At X (softLane L (cta L g) st (row L g)) k ⟨pc, .wr a ws⟩ →
      a.loc = statLoc L (cta L g) st (row L g) 0 →
      u ≤ bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)) →
      bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)) ≤ u →
      (u < t.n → ws = (Value.float .f32 ((D (softLane L (cta L g) st (row L g))).f u)).toBytes ∨
        ((D (softLane L (cta L g) st (row L g))).f u = 1 ∧
          ws = (Value.bits 32 (BitVec.ofNat 64 1065353216)).toBytes)) ∧
      (u = t.n → ws = (Value.float .f32 ((D (softLane L (cta L g) st (row L g))).rs)).toBytes) := by
    intro k pc a ws hw hla hG hu
    rw [← hloc] at hla
    obtain ⟨-, -, h1, h2⟩ := hss.factor hh hs hw rfl hla t hTc' _ rfl
    have hbu : bars X (softLane L (cta L g) st (row L g)) k
        (statId (softStage L (softLane L (cta L g) st (row L g)))
          (warp L (softLane L (cta L g) st (row L g)) % 4)) = u := by
      rw [hid]; omega
    rw [hbu] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨k, pc, a, ws, hw, hla, hG, hu, rfl⟩ := read_last' hp hX htr htf
    (statRounds htf) hg hc hst (by decide) hr hb (G0 := u) (fun i' pc hi hiu => by
      rw [← hid] at hi hiu
      obtain ⟨k, hk, pc', a, ws, hw, hla, hkb⟩ := htf.soft.stat_stored hh hs hi (by omega)
      rw [hid] at hkb
      rw [hloc] at hla
      exact ⟨k, hk, pc', a, ws, hw, hla, le_of_eq (by rw [hkb, ← hiu, hid])⟩)
    (fun k pc a ws hw hla hG hu => by
      obtain ⟨h1, h2⟩ := hst' k pc a ws hw hla hG hu
      rcases Nat.lt_or_eq_of_le hut with hlt | heq
      · rcases h1 hlt with h | ⟨-, h⟩ <;> rw [h] <;> rfl
      · rw [h2 heq]; rfl)
  obtain ⟨h1, h2⟩ := hst' k pc a ws hw hla hG hu
  refine ⟨fun hlt => ?_, fun heq => ?_⟩
  · rcases h1 hlt with h | ⟨h3, h⟩
    · exact .inl (by rw [h]; rfl)
    · exact .inr ⟨h3, by rw [h]⟩
  · rw [h2 heq]; rfl

/-- **A word-1 read after `t.n + 1` syncs** returns a maximum word of the row's softmax lane. -/
private theorem word1_read (hmw : MaxWords L X) {g i ra st : Nat} {bs : List (Option Byte)}
    {t : Tile} (hg : g < L.threads) (hc : IsCorr L g) (hst : st < 2)
    (hTc : Thread.tileMap p L (cta L g) = some t) (hr : At X g i ⟨ra, statRd L g st 1 bs⟩)
    (hb : bars X g i (statId st (warp L g - 8)) = t.n + 1) :
    ∃ x : Correction.Mx, bs = ((Correction.mxVal x).toBytes).map some := by
  obtain ⟨hh, hs, -, hcta, -, -, -⟩ := Values.partner hp hg hc hst
  obtain ⟨hid, hloc⟩ := partner_eqs hp hg hc hst
  have hTc' : Thread.tileMap p L (cta L (softLane L (cta L g) st (row L g))) = some t := by
    rw [hcta]; exact hTc
  have hmx : ∀ k pc a ws, At X (softLane L (cta L g) st (row L g)) k ⟨pc, .wr a ws⟩ →
      a.loc = statLoc L (cta L g) st (row L g) 1 →
      ∃ x : Correction.Mx, ws = (Correction.mxVal x).toBytes := by
    intro k pc a ws hw hla
    rw [← hloc] at hla
    exact hmw hh hs hw rfl hla
  obtain ⟨k, pc, a, ws, hw, hla, -, -, rfl⟩ := read_last' hp hX htr htf
    (statRounds htf) hg hc hst (by decide) hr hb (G0 := 0) (fun i' pc hi hiu => by
      rw [← hid] at hi hiu
      obtain ⟨k, hk, pc', a, ws, hw, hla⟩ := hss.max_stored hh hs hi hTc' hiu
      rw [hloc] at hla
      exact ⟨k, hk, pc', a, ws, hw, hla, Nat.zero_le _⟩)
    (fun k pc a ws hw hla _ _ => by
      obtain ⟨x, rfl⟩ := hmx k pc a ws hw hla
      exact mx_len x)
  obtain ⟨x, hx⟩ := hmx k pc a ws hw hla
  exact ⟨x, by rw [hx]⟩

end Reads

/-- **The inputs of the correction lanes** (`CorrIn`), from the loads' premise, the softmax lanes'
statistics stores (`SoftStats`, nonnegative row sums, `MaxWords`) and the hand-off (value-free:
`read_last'`). -/
theorem corrIn_le (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hsc : Sched p L X S pr) (htf : ThreadFacts L X)
    {D : Nat → RowData} (hss : SoftStats p L X (Thread.tileMap p L) D)
    (hrs : ∀ h, IsSoft L h → 0 ≤ (D h).rs) (hmw : MaxWords L X) :
    ∀ g < L.threads, IsCorr L g → ∀ k, (∀ i < k, ∀ pc a vals sh,
      At X g i ⟨pc, .tc (.ld a vals sh)⟩ → ∀ v ∈ vals, ∃ x, v = .float .f32 x) →
      CorrIn L X (Thread.tileMap p L) g k := by
  intro g hg hw k hld
  have hrs' : 0 ≤ (D (softLane L (cta L g) 0 (row L g))).rs ∧
      0 ≤ (D (softLane L (cta L g) 1 (row L g))).rs :=
    ⟨hrs _ (Values.partner hp hg hw (by decide)).2.1,
      hrs _ (Values.partner hp hg hw (by decide)).2.1⟩
  refine ⟨hld, ?_, ?_, ?_⟩
  · intro i _ ra st bs hst he
    have hi : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨d, hσ, hs⟩ := stat_site hp hX ht hw hst (by decide) he
    rcases hs with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨-, h⟩
    · obtain ⟨t, u, htm, hb, hu1, hut⟩ := round_bars hp hX ht hsc hg hw hi hσ hs
      exact ⟨_, (word0_read hp hX ht htf hss hg hw hst htm he hb hu1 hut.le).1 hut⟩
    · obtain ⟨t, htm, hb⟩ := final_bars hp hX ht hsc hg hw hi hσ (.inl hs)
      have hn := ((Thread.tileCover hp).ok _ _ htm).2.blocks
      exact ⟨_, .inl ((word0_read hp hX ht htf hss hg hw hst htm he hb hn le_rfl).2 rfl)⟩
    · cases h
  · intro i _ ra st bs t hst he htm hb
    have hn := ((Thread.tileCover hp).ok _ _ htm).2.blocks
    refine ⟨_, ?_, (word0_read hp hX ht htf hss hg hw hst htm he hb hn le_rfl).2 rfl⟩
    obtain rfl | rfl : st = 0 ∨ st = 1 := by omega
    · exact hrs'.1
    · exact hrs'.2
  · intro i _ ra st bs hst he
    have hi : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨d, hσ, hs⟩ := stat_site hp hX ht hw hst (by decide) he
    rcases hs with ⟨-, h⟩ | ⟨-, h⟩ | ⟨hs, -⟩
    · cases h
    · cases h
    obtain ⟨t, htm, hb⟩ := final_bars hp hX ht hsc hg hw hi hσ (.inr hs)
    obtain ⟨x, hx⟩ := word1_read hp hX ht htf hss hmw hg hw hst htm he hb
    exact ⟨x, by rw [hx]; exact rebuild_mx x⟩

/-- **The correction lanes' inputs** (`CorrIn`), from the softmax lanes' statistics stores and
the accumulator loads. -/
theorem corrIn_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hsc : Sched p L X S pr) (htf : ThreadFacts L X)
    {D : Nat → RowData} (hss : SoftStats p L X (Thread.tileMap p L) D)
    (hrs : ∀ h, IsSoft L h → 0 ≤ (D h).rs) (hmw : MaxWords L X) (hld : CorrLoads L X) :
    ∀ g < L.threads, IsCorr L g → ∀ k, CorrIn L X (Thread.tileMap p L) g k :=
  fun g hg hw k => corrIn_le hp hX ht hsc htf hss hrs hmw g hg hw k
    (fun i _ pc a vals sh he => hld g hg hw i pc a vals sh he)

end CorrIn

end
end PTX.Kernels.TmlFa4Fwd.Proof.ValuesCorr
