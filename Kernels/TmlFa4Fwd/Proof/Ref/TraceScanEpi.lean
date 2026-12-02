-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScan
public import Kernels.TmlFa4Fwd.Proof.Ref.Facts
import Lemmas.Hw.Step.WarpShfl
import Lemmas.Hw.Step.WarpLanes
import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
import Kernels.TmlFa4Fwd.Proof.Ref.EpilogueV5
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop

public section

/-! # The output warp along the scheduler's closed forms (`Ref/TraceScanEpi.lean`)

The output warp (warp 13) end to end against the collective interface of `Ref/TraceSched.lean`:

* `epiColl p L g n` / `epiTotal p L g`: its **collective schedule** — the startup's three
  shuffles, the first pass of the scan (`passColl … false`), and the second pass if the first
  picks a tile (`picks`); `EpiSched p L S` (`Follows … .epilogue`): `S` schedules the output
  warp so (`schedOf` builds such an `S` from closed forms: `follows_schedOf`, `epiColl_warp`);
* `Fits`: the reference values of a state at the thread's shuffle and ballot counts (ported from
  the old `Epilogue/Ideal.lean`), kept by every step (`fits_next`, old `Epilogue/Next.lean`) when
  the events return what the reference says (`Expect`), which `expect` derives from
  `RecvBefore` (shuffles and ballots) and `InputWords` (the cu_q words read);
* `inv` (by `Thread.lift`), and from it **`roleLedger`** (`TraceSched.RoleLedger … .epilogue`),
  `keepsAtR` (`TraceSched.KeepsAtR`), `shflOperand`, `barRow`, `pollRow` and `pollOrd`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScan
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section

section
variable (p : Params) (late : Bool)

/-- Pass `late` starts after `n0` shuffles and `v0` ballots: after the startup's three
shuffles, or after the first pass picked a tile. -/
@[expose] def PassStart (c : Nat) (late : Bool) (n0 v0 : Nat) : Prop :=
  if late then ∃ R bal, Picked p c R bal ∧ n0 = 3 + 7 * (R + 1) + selN bal ∧ v0 = 1
  else n0 = 3 ∧ v0 = 0

/-- Round `r` of scan `k` is reached: the first round is round 0 of its pass. -/
@[expose] def ScanRound (c : Nat) (k : Scan) (r : Nat) : Prop :=
  Reached p c k.late r ∧ (r = 0 ↔ (k = .first ∨ k = .second))

/-- The shuffles of a scan site past its round's first. -/
@[expose] def scanOff : Site → Nat
  | .up _ j => 1 + j.val
  | .total _ => 6
  | _ => 0

/-- The `up` shuffle `i`'s received value as the state holds it. -/
@[expose] def uAt (d : D) : Nat → BitVec 64
  | 0 => d.u1
  | 1 => d.u2
  | 2 => d.u4
  | 3 => d.u8
  | _ => d.u16

/-- The state holds round `r`'s tile count and the `up` values received before `up` step `j`. -/
@[expose] def RoundVals (ℓ r : Nat) (j : Nat) (d : D) : Prop :=
  d.tl = tlv p late r ℓ ∧ ∀ i < j, uAt d i = psum p late r i (upSrc i ℓ)

/-- The scan state of round `r` (its group and work, for a loop round). -/
@[expose] def LoopVals (r : Nat) (d : D) : Prop := r ≠ 0 → d.grp = G p late r ∧ d.acc = A p late r

/-- The state after the scan of pass `late` ended at round `R`. -/
@[expose] def EndVals (c R : Nat) (d : D) : Prop :=
  End p c late R ∧ d.tot = T p late R ∧ d.gx = gxv p c late R ∧ d.cur = curv p c late R ∧
    scmp .ge .s (gxv p c late R) (batchOf p late) = false

/-- The state holds the first pass's choice. -/
@[expose] def ChosenVals (c R : Nat) (bal : BitVec 64) (d : D) (ns nv : Nat) : Prop :=
  ChosenAt p c R bal d ∧ ns = 3 + 7 * (R + 1) + selN bal ∧ nv = 1

/-- **The reference values at a state of lane `g`.** -/
@[expose] def Fits (L : Launch) (g : Nat) (d : D) (ns nv : Nat) : Prop :=
  let ℓ := laneOf L g
  let c := g / L.block
  match d.site with
  | .start => ns = 3 ∧ nv = 0
  | .word k => ∃ r n0 v0, PassStart p c k.late n0 v0 ∧ ScanRound p c k r ∧ ns = n0 + 7 * r ∧
      nv = v0 ∧ LoopVals p k.late r d ∧ reads p k.late r ℓ = true
  | .down k => ∃ r n0 v0, PassStart p c k.late n0 v0 ∧ ScanRound p c k r ∧
      ns = n0 + 7 * r ∧ nv = v0 ∧ LoopVals p k.late r d ∧ d.w = wv p k.late r ℓ
  | .up k j => ∃ r n0 v0, PassStart p c k.late n0 v0 ∧ ScanRound p c k r ∧
      ns = n0 + 7 * r + 1 + j.val ∧ nv = v0 ∧ LoopVals p k.late r d ∧
      RoundVals p k.late ℓ r j.val d
  | .total k => ∃ r n0 v0, PassStart p c k.late n0 v0 ∧ ScanRound p c k r ∧
      ns = n0 + 7 * r + 6 ∧ nv = v0 ∧ LoopVals p k.late r d ∧ RoundVals p k.late ℓ r 5 d
  | .vote late => ∃ R n0 v0, PassStart p c late n0 v0 ∧ EndVals p late c R d ∧
      ns = n0 + 7 * (R + 1) ∧ nv = v0 ∧ RoundVals p late ℓ R 5 d
  | .pre late => ∃ R n0 v0, PassStart p c late n0 v0 ∧ EndVals p late c R d ∧
      ns = n0 + 7 * (R + 1) ∧ nv = v0 + 1 ∧ RoundVals p late ℓ R 5 d ∧
      BalOf p c late R d.bal ∧ scmpi .eq .b d.bal 0 = false
  | .tiles late => ∃ R n0 v0, PassStart p c late n0 v0 ∧ EndVals p late c R d ∧
      ns = n0 + 7 * (R + 1) + (selN d.bal - 1) ∧ nv = v0 + 1 ∧ RoundVals p late ℓ R 5 d ∧
      BalOf p c late R d.bal ∧ (late = false → d.pv = pvv p false R d.bal)
  | .q0 => ∃ R bal, ChosenVals p c R bal d ns nv
  | .q1 => ∃ R bal, ChosenVals p c R bal d ns nv ∧ d.c0 = qv p (chosen d)
  | .exit late => ExitAt L g late ns nv
  | _ => ∃ R bal, ChosenVals p c R bal d ns nv ∧ d.c0 = qv p (chosen d) ∧
      d.c1 = qv p (addi (chosen d) 1)
where
  /-- The return: of the first pass without a tile, or of the second pass. -/
  ExitAt (L : Launch) (g : Nat) (late : Bool) (ns nv : Nat) : Prop :=
    ∃ n0 v0, PassStart p (g / L.block) late n0 v0 ∧ ∃ R, End p (g / L.block) late R ∧
      ((scmp .ge .s (gxv p (g / L.block) late R) (batchOf p late) = true ∧
          ns = n0 + 7 * (R + 1) ∧ nv = v0) ∨
        (∃ bal, BalOf p (g / L.block) late R bal ∧
          scmp .ge .s (gxv p (g / L.block) late R) (batchOf p late) = false ∧
          ns = n0 + 7 * (R + 1) + selN bal ∧ nv = v0 + 1 ∧
          (late = false → ¬ Picked p (g / L.block) R bal)))


end

variable {p : Params} {L : Launch} {g : Nat} {ns nv : Nat}

theorem PassStart.unique {c : Nat} {late : Bool} {n0 v0 n0' v0' : Nat}
    (h : PassStart p c late n0 v0) (h' : PassStart p c late n0' v0') :
    n0 = n0' ∧ v0 = v0' := by
  cases late
  · simp only [PassStart, Bool.false_eq_true, ↓reduceIte] at h h'
    omega
  · simp only [PassStart, ↓reduceIte] at h h'
    obtain ⟨R, b, hP, rfl, rfl⟩ := h
    obtain ⟨R', b', hP', rfl, rfl⟩ := h'
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    exact ⟨rfl, rfl⟩

/-- What the reference says an event at state `d` of lane `g` returns. -/
@[expose] def Expect (p : Params) (L : Launch) (g : Nat) (d : D) (ns : Nat) (e : Event) : Prop :=
  let ℓ := laneOf L g
  let c := g / L.block
  match d.site, e.kind with
  | .word k, .rd _ bs => ∀ r n0 v0, PassStart p c k.late n0 v0 → ScanRound p c k r →
      ns = n0 + 7 * r → rebuild 3 bs = .ok (.bits 32 (qv p (req p k.late r ℓ)))
  | .q0, .rd _ bs => rebuild 3 bs = .ok (.bits 32 (qv p (chosen d)))
  | .q1, .rd _ bs => rebuild 3 bs = .ok (.bits 32 (qv p (addi (chosen d) 1)))
  | .down k, .shfl _ _ _ _ v _ => ∀ r n0 v0, PassStart p c k.late n0 v0 → ScanRound p c k r →
      ns = n0 + 7 * r → v = .bits 32 (dnv p k.late r ℓ)
  | .up k j, .shfl _ _ _ _ v _ => ∀ r n0 v0, PassStart p c k.late n0 v0 →
      ScanRound p c k r → ns = n0 + 7 * r + 1 + j.val →
      v = .bits 32 (psum p k.late r j.val (upSrc j.val ℓ))
  | .total k, .shfl _ _ _ _ v _ => ∀ r n0 v0, PassStart p c k.late n0 v0 →
      ScanRound p c k r → ns = n0 + 7 * r + 6 → v = .bits 32 (T p k.late r)
  | .vote late, .vote _ _ b => ∀ R n0 v0, PassStart p c late n0 v0 → End p c late R →
      ns = n0 + 7 * (R + 1) → ∀ i < 32, b.getLsbD i = predv p c late R i
  | .pre late, .shfl _ _ _ _ v _ => ∀ R n0 v0, PassStart p c late n0 v0 → End p c late R →
      ns = n0 + 7 * (R + 1) →
      v = .bits 32 (psum p late R 5 ((addi (popc d.bal) (-1)).toNat % 32))
  | .tiles late, .shfl _ _ _ _ v _ => ∀ R n0 v0, PassStart p c late n0 v0 →
      End p c late R → v = .bits 32 (tlv p late R ((popc d.bal).toNat % 32))
  | _, _ => True

variable {p : Params} {L : Launch} {g : Nat} {ns nv : Nat}

theorem scanRound_first {c r : Nat} (h : ScanRound p c .first r) : r = 0 := by
  have := h.2; simp_all
theorem scanRound_second {c r : Nat} (h : ScanRound p c .second r) : r = 0 := by
  have := h.2; simp_all
theorem scanRound_loop {c r : Nat} (h : ScanRound p c .loop r) : r ≠ 0 := by
  have := h.2; simp_all
theorem scanRound_loop2 {c r : Nat} (h : ScanRound p c .loop2 r) : r ≠ 0 := by
  have := h.2; simp_all

theorem passStart_false {n0 v0 : Nat} :
    PassStart p (g / L.block) false n0 v0 ↔ n0 = 3 ∧ v0 = 0 := by
  simp [PassStart]

/-- The prefix a state holds is the reference prefix of its round. -/
theorem prefixD_eq {late : Bool} {r : Nat} {d : D} (h : RoundVals p late (laneOf L g) r 5 d) :
    prefixD L g d = psum p late r 5 (laneOf L g) := by
  obtain ⟨htl, hu⟩ := h
  have h0 := hu 0 (by omega)
  have h1 := hu 1 (by omega)
  have h2 := hu 2 (by omega)
  have h3 := hu 3 (by omega)
  have h4 := hu 4 (by omega)
  simp only [uAt] at h0 h1 h2 h3 h4
  simp only [prefixD, prefixOf, psum, upd, htl, h0, h1, h2, h3, h4]
  norm_num

theorem fits_next_start {d d' : D} {e : Event} (hs : d.site = .start) (hF : Fits p L g d ns nv)
    (hn : (Epilogue.code p L g).next d e = some (some d')) : Fits p L g d' ns nv := by
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  subst hs
  simp only [Fits] at hF
  obtain ⟨rfl, rfl⟩ := hF
  simp only [code, succ, Option.some.injEq] at hn
  subst hn
  split <;> rename_i hb
  · refine ⟨0, 3, 0, by simp [PassStart, Scan.late], ⟨fun _ h => absurd h (Nat.not_lt_zero _),
      by simp⟩, rfl, rfl, fun h => absurd rfl h, ?_⟩
    simp [wv, reads, req, batchOf, Scan.late, hb]
  · refine ⟨0, 3, 0, by simp [PassStart, Scan.late], ⟨fun _ h => absurd h (Nat.not_lt_zero _),
      by simp⟩, rfl, rfl, fun h => absurd rfl h, ?_⟩
    simp_all [reads, req, batchOf, Scan.late]

theorem fits_next_word {d d' : D} {e : Event} {k : Scan} (hs : d.site = .word k)
    (hF : Fits p L g d ns nv) (hE : Expect p L g d ns e)
    (hn : (Epilogue.code p L g).next d e = some (some d')) : Fits p L g d' ns nv := by
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  subst hs
  obtain ⟨r, n0, v0, hP, hR, hns, hnv, hL, hrd⟩ := hF
  obtain ⟨pc, kind⟩ := e
  cases kind <;> simp only [code, succ, reduceCtorEq] at hn
  rename_i a bs
  simp only [Expect] at hE
  rw [hE r n0 v0 hP hR hns] at hn
  simp only [word32, Option.some.injEq] at hn
  subst hn
  exact ⟨r, n0, v0, hP, hR, hns, hnv, hL, by simp [wv, hrd]⟩

theorem fits_next_down {d d' : D} {e : Event} {k : Scan} (hs : d.site = .down k)
    (hF : Fits p L g d ns nv) (hE : Expect p L g d ns e)
    (hn : (Epilogue.code p L g).next d e = some (some d')) : Fits p L g d' (ns + 1) nv := by
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  subst hs
  obtain ⟨r, n0, v0, hP, hR, hns, hnv, hL, hw⟩ := hF
  obtain ⟨pc, kind⟩ := e
  cases kind <;> simp only [code, succ, reduceCtorEq] at hn
  rename_i mode a b c v ok
  simp only [Expect] at hE
  rw [hE r n0 v0 hP hR hns] at hn
  simp only [word32, Option.some.injEq] at hn
  subst hn
  refine ⟨r, n0, v0, hP, hR, by omega, hnv, hL, ?_, fun i hi => by omega⟩
  simp only at hw ⊢
  cases k
  · obtain rfl := scanRound_first hR
    simp [tlOf, tlv, skipv, skipFirst, hw, Scan.late]
  · have h0 := scanRound_loop hR
    obtain ⟨hg, -⟩ := hL h0
    simp only at hg
    subst hg
    simp [tlOf, tlv, skipv, skipLoop, hw, h0, req, reqOf, Scan.late]
  · obtain rfl := scanRound_second hR
    simp [tlOf, tlv, skipv, skipFirst, hw, Scan.late]
  · have h0 := scanRound_loop2 hR
    obtain ⟨hg, -⟩ := hL h0
    simp only at hg
    subst hg
    simp [tlOf, tlv, skipv, skipLoop, hw, h0, req, reqOf, Scan.late]

theorem fits_next_up {d d' : D} {e : Event} {k : Scan} {j : Fin 5} (hs : d.site = .up k j)
    (hF : Fits p L g d ns nv) (hE : Expect p L g d ns e)
    (hn : (Epilogue.code p L g).next d e = some (some d')) : Fits p L g d' (ns + 1) nv := by
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  subst hs
  obtain ⟨r, n0, v0, hP, hR, hns, hnv, hL, htl, hu⟩ := hF
  obtain ⟨pc, kind⟩ := e
  cases kind <;> simp only [code, succ, reduceCtorEq] at hn
  rename_i mode a b c v ok
  simp only [Expect] at hE
  rw [hE r n0 v0 hP hR hns] at hn
  fin_cases j <;> simp only [word32, Option.some.injEq, Fin.isValue] at hn <;> subst hn <;>
    simp only [Fin.isValue] at hns hu ⊢
  · exact ⟨r, n0, v0, hP, hR, by omega, hnv, hL, htl, fun i hi => by
      obtain rfl : i = 0 := by omega
      rfl⟩
  · exact ⟨r, n0, v0, hP, hR, by omega, hnv, hL, htl, fun i hi => by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact hu 0 (by omega)
      · rfl⟩
  · exact ⟨r, n0, v0, hP, hR, by omega, hnv, hL, htl, fun i hi => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact hu 0 (by omega)
      · exact hu 1 (by omega)
      · rfl⟩
  · exact ⟨r, n0, v0, hP, hR, by omega, hnv, hL, htl, fun i hi => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
      · exact hu 0 (by omega)
      · exact hu 1 (by omega)
      · exact hu 2 (by omega)
      · rfl⟩
  · exact ⟨r, n0, v0, hP, hR, by omega, hnv, hL, htl, fun i hi => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact hu 0 (by omega)
      · exact hu 1 (by omega)
      · exact hu 2 (by omega)
      · exact hu 3 (by omega)
      · rfl⟩

theorem fits_ite {c : Prop} [Decidable c] {a b : D} (ha : c → Fits p L g a ns nv)
    (hb : ¬ c → Fits p L g b ns nv) : Fits p L g (if c then a else b) ns nv := by
  by_cases h : c
  · simpa only [h, ↓reduceIte] using ha h
  · simpa only [h, ↓reduceIte] using hb h

/-- A scan round's total leads to the next round, the ballot or the return. -/
theorem fits_afterTotal {d : D} {k : Scan} {r n0 v0 : Nat}
    (hP : PassStart p (g / L.block) k.late n0 v0) (hR : ScanRound p (g / L.block) k r)
    (hns : ns = n0 + 7 * r + 6) (hnv : nv = v0) (hL : LoopVals p k.late r d)
    (hRV : RoundVals p k.late (laneOf L g) r 5 d) :
    Fits p L g (afterTotal p L g k d (T p k.late r)) (ns + 1) nv := by
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  obtain ⟨htl, hu⟩ := hRV
  cases k with
  | first | second =>
    have hr := hR.2
    simp only [or_true, iff_true, reduceCtorEq, or_false] at hr
    subst hr
    simp only [afterTotal, scanExit, loopHead, Scan.late]
    refine fits_ite (fun h1 => fits_ite (fun h2 => ?_) (fun h2 => ?_))
      (fun h1 => fits_ite (fun h3 => fits_ite (fun h4 => ?_) (fun h4 => ?_))
        (fun h3 => fits_ite (fun h4 => ?_) (fun h4 => ?_)))
    · exact ⟨n0, v0, hP, 0, ⟨hR.1, by simp [cont, h1]⟩, .inl ⟨by simp [gxv, atTotal, h1, h2],
        by omega, hnv⟩⟩
    · exact ⟨0, n0, v0, hP, ⟨⟨hR.1, by simp [cont, h1]⟩, rfl, by simp [gxv, atTotal, h1],
        by simp [curv, atTotal, h1], by simp [gxv, atTotal, h1]; simpa using h2⟩,
        by omega, hnv, htl, hu⟩
    · exact ⟨n0, v0, hP, 0, ⟨hR.1, by simp [cont, G, h3]⟩,
        .inl ⟨by simp [gxv, atTotal, h1, G, h4], by omega, hnv⟩⟩
    · exact ⟨0, n0, v0, hP, ⟨⟨hR.1, by simp [cont, G, h3]⟩, rfl, by simp [gxv, atTotal, h1, G],
        by simp [curv, atTotal, h1], by simp [gxv, atTotal, h1, G]; simpa using h4⟩,
        by omega, hnv, htl, hu⟩
    all_goals
      refine ⟨1, n0, v0, hP, ⟨fun r' hr' => ?_, by simp [loopOf]⟩,
        by omega, hnv, fun _ => ⟨rfl, rfl⟩, ?_⟩
      · obtain rfl : r' = 0 := by omega
        simp_all [cont, G, loopOf, Scan.late]
      · simp_all [wv, reads, req, G, reqOf, loopOf, Scan.late]
  | loop | loop2 =>
    have hr := hR.2
    simp only [or_self, iff_false, reduceCtorEq] at hr
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨hg, ha⟩ := hL (by omega)
    simp only at hg ha
    subst hg ha
    simp only [afterTotal, scanExit, loopHead, Scan.late]
    refine fits_ite (fun h1 => fits_ite (fun h2 => fits_ite (fun h3 => ?_) (fun h3 => ?_))
        (fun h2 => fits_ite (fun h4 => ?_) (fun h4 => ?_)))
      (fun h1 => fits_ite (fun h3 => ?_) (fun h3 => ?_))
    · exact ⟨n0, v0, hP, r' + 1, ⟨hR.1, by simp [cont, h1, G, h2]⟩,
        .inl ⟨by simp [gxv, atTotal, h1, G, h3], by omega, hnv⟩⟩
    · exact ⟨r' + 1, n0, v0, hP, ⟨⟨hR.1, by simp [cont, h1, G, h2]⟩, rfl,
        by simp [gxv, atTotal, h1, G], by simp [curv, atTotal, h1],
        by simp [gxv, atTotal, h1, G]; simpa using h3⟩, by omega, hnv, htl, hu⟩
    · refine ⟨r' + 2, n0, v0, hP, ⟨fun r'' hr'' => ?_, by simp [loopOf]⟩,
        by omega,
        hnv, fun _ => ⟨by simp [G, loopOf, Scan.late], by simp [A, loopOf, Scan.late]⟩,
        by simp [wv, reads, req, G, h4, loopOf, Scan.late]⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr'' with h | rfl
      · exact hR.1 r'' h
      · simp_all [cont, G, loopOf, Scan.late]
    · refine ⟨r' + 2, n0, v0, hP, ⟨fun r'' hr'' => ?_, by simp [loopOf]⟩,
        by omega,
        hnv, fun _ => ⟨by simp [G, loopOf, Scan.late], by simp [A, loopOf, Scan.late]⟩,
        by simp_all [reads, req, G, reqOf, loopOf, Scan.late]⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr'' with h | rfl
      · exact hR.1 r'' h
      · simp_all [cont, G, loopOf, Scan.late]
    · exact ⟨n0, v0, hP, r' + 1, ⟨hR.1, by simp [cont, h1]⟩,
        .inl ⟨by simp [gxv, atTotal, h1, h3], by omega, hnv⟩⟩
    · exact ⟨r' + 1, n0, v0, hP, ⟨⟨hR.1, by simp [cont, h1]⟩, rfl, by simp [gxv, atTotal, h1],
        by simp [curv, atTotal, h1], by simp [gxv, atTotal, h1]; simpa using h3⟩,
        by omega, hnv, htl, hu⟩

theorem fits_next_total {d d' : D} {e : Event} {k : Scan} (hs : d.site = .total k)
    (hF : Fits p L g d ns nv) (hE : Expect p L g d ns e)
    (hn : (Epilogue.code p L g).next d e = some (some d')) : Fits p L g d' (ns + 1) nv := by
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  subst hs
  obtain ⟨r, n0, v0, hP, hR, hns, hnv, hL, hRV⟩ := hF
  obtain ⟨pc, kind⟩ := e
  cases kind <;> simp only [code, succ, reduceCtorEq] at hn
  rename_i mode a b c v ok
  simp only [Expect] at hE
  rw [hE r n0 v0 hP hR hns] at hn
  simp only [word32, Option.some.injEq] at hn
  subst hn
  exact fits_afterTotal hP hR hns hnv hL hRV

theorem fits_next_vote {d d' : D} {e : Event} {late : Bool} (hs : d.site = .vote late)
    (hF : Fits p L g d ns nv) (hE : Expect p L g d ns e)
    (hn : (Epilogue.code p L g).next d e = some (some d')) : Fits p L g d' ns (nv + 1) := by
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  subst hs
  obtain ⟨R, n0, v0, hP, hEV, hns, hnv, hRV⟩ := hF
  obtain ⟨pc, kind⟩ := e
  cases kind <;> simp only [code, succ, reduceCtorEq] at hn
  rename_i mask a b
  simp only [Expect] at hE
  have hB : BalOf p (g / L.block) late R (BitVec.ofNat 64 b.toNat) :=
    ⟨b, hE R n0 v0 hP hEV.1 hns, rfl⟩
  simp only [Option.some.injEq] at hn
  subst hn
  refine fits_ite (fun h0 => ?_) (fun h0 => ?_)
  · have h1 : selN (BitVec.ofNat 64 b.toNat) = 1 := by simp only [selN, h0, ↓reduceIte]
    exact ⟨R, n0, v0, hP, hEV, by (try simp only); omega, by omega, hRV, hB,
      fun _ => by simp only [pvv, h0, ↓reduceIte]⟩
  · exact ⟨R, n0, v0, hP, hEV, hns, by omega, hRV, hB, by simpa using h0⟩

theorem fits_next_pre {d d' : D} {e : Event} {late : Bool} (hs : d.site = .pre late)
    (hF : Fits p L g d ns nv) (hE : Expect p L g d ns e)
    (hn : (Epilogue.code p L g).next d e = some (some d')) : Fits p L g d' (ns + 1) nv := by
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  subst hs
  obtain ⟨R, n0, v0, hP, hEV, hns, hnv, hRV, hB, h0⟩ := hF
  obtain ⟨pc, kind⟩ := e
  cases kind <;> simp only [code, succ, reduceCtorEq] at hn
  rename_i mode a b c v ok
  simp only [Expect] at hE
  rw [hE R n0 v0 hP hEV.1 hns] at hn
  simp only [word32, Option.some.injEq] at hn
  subst hn
  simp only at h0
  have h2 : selN bal = 2 := by simp [selN, h0]
  refine fits_ite (fun hl => ?_) (fun hl => ?_)
  · subst hl
    exact ⟨R, n0, v0, hP, hEV, by (try simp only); omega, hnv, hRV, hB,
      fun h => absurd h (by decide)⟩
  · simp only [Bool.not_eq_true] at hl
    subst hl
    exact ⟨R, n0, v0, hP, hEV, by (try simp only); omega, hnv, hRV, hB,
      fun _ => by simp only [pvv, h0, Bool.false_eq_true, ↓reduceIte]⟩

theorem coords_congr {d d' : D} (hc : d.cur = d'.cur) (ht : d.tot = d'.tot) (hp : d.pv = d'.pv)
    (hn : d.nt = d'.nt) : coords p L g d = coords p L g d' := by
  simp only [coords, hc, ht, hp, hn]

/-- The state after the first pass's tile count `x`: the request's first read if the chosen
request is one, else the return. -/
@[expose] def tilesD (p : Params) (d : D) (x : BitVec 64) : D :=
  let c : D := { d with nt := x }
  if scmp .lt .s (chosen c) (paramW p.batch) then { c with site := .q0 }
  else { c with site := .exit false }

/-- **The first pass's choice**: after the reference tile count, the state holds the choice. -/
theorem fits_tilesD {d : D} (hs : d.site = .tiles false) (hF : Fits p L g d ns nv)
    (hx : ∀ R n0 v0, PassStart p (g / L.block) false n0 v0 → End p (g / L.block) false R →
      x = ntv p false R d.bal) : Fits p L g (tilesD p d x) (ns + 1) nv := by
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  subst hs
  obtain ⟨R, n0, v0, hP, hEV, hns, hnv, hRV, hB, hpv⟩ := hF
  obtain rfl := hx R n0 v0 hP hEV.1
  simp only at hns hpv hEV hB
  obtain ⟨hEnd, htot, hgx, hcur, hgxB⟩ := hEV
  have hs := selN_pos bal
  obtain ⟨rfl, rfl⟩ := passStart_false.mp hP
  have hpv' := hpv trivial
  simp only at htot hgx hcur
  subst htot hgx hcur hpv'
  simp only [tilesD]
  refine fits_ite (fun h3 => ?_) (fun h3 => ?_)
  · refine ⟨R, bal, ⟨⟨hEnd, hB, hgxB, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · simpa only [chosen, chosenD, Bool.not_eq_true] using h3
    · omega
    · omega
  · refine ⟨3, 0, by simp [PassStart], R, hEnd, .inr ⟨bal, hB, hgxB, by omega,
      by omega, fun _ hPk => h3 ?_⟩⟩
    simpa only [chosen, chosenD] using hPk.2.2.2

theorem fits_next_tiles {d d' : D} {e : Event} {late : Bool} (hs : d.site = .tiles late)
    (hF : Fits p L g d ns nv) (hE : Expect p L g d ns e)
    (hn : (Epilogue.code p L g).next d e = some (some d')) : Fits p L g d' (ns + 1) nv := by
  cases late with
  | true =>
    obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
    subst hs
    obtain ⟨R, n0, v0, hP, hEV, hns, hnv, hRV, hB, hpv⟩ := hF
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [code, succ, reduceCtorEq] at hn
    simp only [Expect] at hE
    rw [hE R n0 v0 hP hEV.1] at hn
    simp only [↓reduceIte, Option.some.injEq] at hn
    subst hn
    have hs := selN_pos bal
    exact ⟨n0, v0, hP, R, hEV.1, .inr ⟨bal, hB, hEV.2.2.2.2, by simp only at hns; omega,
      by omega, fun h => absurd h (by decide)⟩⟩
  | false =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [code, succ, hs, reduceCtorEq] at hn
    simp only [Expect, hs] at hE
    obtain ⟨R, n0, v0, hP, hEV, -⟩ := (by simpa only [Fits, hs] using hF : ∃ R n0 v0, _)
    rename_i mode a b c v ok
    rw [hE R n0 v0 hP hEV.1] at hn
    simp only [↓reduceIte, Option.map_eq_some_iff, Option.some.injEq, exists_eq_right,
      afterTiles] at hn
    split at hn
    · split at hn
      · simp only [Option.some.injEq] at hn
        subst hn
        exact fits_tilesD hs hF fun R' n0' v0' hP' hE' => by
          rw [hE'.unique hEV.1]; rfl
      · simp at hn
    · simp at hn

/-- **The second pass's start** after the first pass's choice. -/
theorem fits_pass2 {R : Nat} {bal : BitVec 64} {d : D}
    (hC : ChosenVals p (g / L.block) R bal d ns nv) :
    Fits p L g (if scmp .gt .s (laneW L g) (paramW p.batch) = true then
      { d with site := .down .second, w := i32 0 } else { d with site := .word .second })
      ns nv := by
  obtain ⟨⟨hPk, -, -, -, -, -, -⟩, hns, hnv⟩ := hC
  have hP : PassStart p (g / L.block) true ns nv :=
    ⟨R, bal, hPk, by simpa using hns, by simpa using hnv⟩
  refine fits_ite (fun hb => ?_) (fun hb => ?_)
  · exact ⟨0, ns, nv, hP, ⟨fun _ h => absurd h (Nat.not_lt_zero _), by simp⟩, rfl, rfl,
      fun h => absurd rfl h, by simp [wv, reads, req, batchOf, Scan.late, hb]⟩
  · exact ⟨0, ns, nv, hP, ⟨fun _ h => absurd h (Nat.not_lt_zero _), by simp⟩, rfl, rfl,
      fun h => absurd rfl h, by simpa [reads, req, batchOf, Scan.late] using hb⟩

/-- The writeback's steps keep the first pass's choice; the last frees lead to the second pass. -/
theorem fits_next_write {d d' : D} {e : Event}
    (hs : ∃ R bal, ChosenVals p (g / L.block) R bal d ns nv)
    (hsite : d.site ≠ .start ∧ (∀ k, d.site ≠ .word k) ∧ (∀ k, d.site ≠ .down k) ∧
      (∀ k j, d.site ≠ .up k j) ∧ (∀ k, d.site ≠ .total k) ∧ (∀ l, d.site ≠ .vote l) ∧
      (∀ l, d.site ≠ .pre l) ∧ (∀ l, d.site ≠ .tiles l) ∧ (∀ l, d.site ≠ .exit l))
    (hF : Fits p L g d ns nv) (hE : Expect p L g d ns e)
    (hn : (Epilogue.code p L g).next d e = some (some d')) : Fits p L g d' ns nv := by
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal', pv, nt, c0, c1⟩ := d
  obtain ⟨R, bal, hC⟩ := hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hsite
  obtain ⟨pc, kind⟩ := e
  cases s with
  | start => exact absurd rfl h1
  | word k => exact absurd rfl (h2 k)
  | down k => exact absurd rfl (h3 k)
  | up k j => exact absurd rfl (h4 k j)
  | total k => exact absurd rfl (h5 k)
  | vote l => exact absurd rfl (h6 l)
  | pre l => exact absurd rfl (h7 l)
  | tiles l => exact absurd rfl (h8 l)
  | exit l => exact absurd rfl (h9 l)
  | q0 =>
    cases kind <;> simp only [code, succ, reduceCtorEq] at hn
    rename_i a bs
    simp only [Expect] at hE
    rw [hE] at hn
    simp only [word32, Option.some.injEq] at hn
    subst hn
    exact ⟨R, bal, hC, rfl⟩
  | q1 =>
    obtain ⟨_, _, _, hc0⟩ := hF
    cases kind <;> simp only [code, succ, reduceCtorEq] at hn
    rename_i a bs
    simp only [Expect] at hE
    rw [hE] at hn
    simp only [word32, Option.some.injEq] at hn
    subst hn
    exact ⟨R, bal, hC, hc0, rfl⟩
  | ready st =>
    obtain ⟨_, _, _, hc0, hc1⟩ := hF
    cases kind <;> simp only [code, succ, reduceCtorEq, Option.some.injEq] at hn
    subst hn
    rename_i ok _ _
    cases ok
    · exact ⟨R, bal, hC, hc0, hc1⟩
    · exact ⟨R, bal, hC, hc0, hc1⟩
  | store st b =>
    obtain ⟨_, _, _, hc0, hc1⟩ := hF
    simp only [code, succ, Option.some.injEq] at hn
    subst hn
    fin_cases b <;> exact ⟨R, bal, hC, hc0, hc1⟩
  | commit st =>
    obtain ⟨_, _, _, hc0, hc1⟩ := hF
    fin_cases st <;> simp only [code, succ, Option.some.injEq] at hn <;> subst hn <;>
      exact ⟨R, bal, hC, hc0, hc1⟩
  | drain st =>
    obtain ⟨_, _, _, hc0, hc1⟩ := hF
    simp only [code, succ, Option.some.injEq] at hn
    subst hn
    exact ⟨R, bal, hC, hc0, hc1⟩
  | free st =>
    obtain ⟨_, _, _, hc0, hc1⟩ := hF
    fin_cases st
    · simp only [code, succ, Option.some.injEq] at hn
      subst hn
      exact ⟨R, bal, hC, hc0, hc1⟩
    · simp only [code, succ, Option.some.injEq] at hn
      subst hn
      exact fits_pass2 hC

/-- **The machine never gives up on a state that holds the reference values** when the event
returns what the reference says. -/
theorem next_ne {d : D} {e : Event} (hF : Fits p L g d ns nv) (hE : Expect p L g d ns e) :
    (Epilogue.code p L g).next d e ≠ some none := by
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  obtain ⟨pc, kind⟩ := e
  intro hn
  cases s with
  | word k | down k | up k _ | total k =>
    obtain ⟨r, n0, v0, hP, hR, hns, -⟩ := hF
    cases kind <;> simp only [code, succ, reduceCtorEq] at hn
    simp only [Expect] at hE
    rw [hE r n0 v0 hP hR hns] at hn
    simp [word32] at hn
  | pre l | tiles l =>
    obtain ⟨R, n0, v0, hP, hEV, hns, -⟩ := hF
    cases kind <;> simp only [code, succ, reduceCtorEq] at hn
    simp only [Expect] at hE
    first
      | (rw [hE R n0 v0 hP hEV.1 hns] at hn; simp [word32] at hn)
      | (rw [hE R n0 v0 hP hEV.1] at hn; cases l <;> simp at hn)
  | q0 | q1 =>
    cases kind <;> simp only [code, succ, reduceCtorEq] at hn
    simp only [Expect] at hE
    rw [hE] at hn
    simp [word32] at hn
  | ready st => cases kind <;> simp [code, succ] at hn
  | vote l => cases kind <;> simp [code, succ] at hn
  | store st b => simp [code, succ] at hn
  | commit st => fin_cases st <;> simp [code, succ] at hn
  | free st => fin_cases st <;> simp [code, succ] at hn
  | _ => simp [code, succ] at hn


/-- **The output warp's collective schedule**: the startup's three shuffles, the first pass, and
the second pass if the first picks a tile. -/
@[expose] def epiColl (p : Params) (L : Launch) (g n : Nat) : Coll :=
  if n < 3 then .shfl (Thread.vOf L g n)
  else if n - 3 < passLen p (g / L.block) false then
    passColl p (g / L.block) false (laneOf L g) (n - 3)
  else passColl p (g / L.block) true (laneOf L g) (n - 3 - passLen p (g / L.block) false)

/-- The output warp's collectives before its exit. -/
@[expose] def epiTotal (p : Params) (L : Launch) (g : Nat) : Nat :=
  3 + passLen p (g / L.block) false +
    if picks p (g / L.block) then passLen p (g / L.block) true else 0

/-- A schedule's collective of thread `g` of ordinal `n`. -/
@[expose] def col {L : Launch} (S : CollSched L) (g n : Nat) : Coll :=
  if S.shfl g n then .shfl (S.op g n) else .vote (S.pred g n)

/-- **`S` schedules the threads of role `r` as `cl` / `tot`.** -/
@[expose] def Follows (L : Launch) (S : CollSched L) (r : Role) (cl : Nat → Nat → Coll)
    (tot : Nat → Nat) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = r →
    S.total g = tot g ∧ ∀ n < tot g, col S g n = cl g n

/-- **`S` schedules the output warp as `epiColl`.** -/
abbrev EpiSched (p : Params) (L : Launch) (S : CollSched L) : Prop :=
  Follows L S .epilogue (epiColl p L) (epiTotal p L)

/-- **The cu_q words read are the launch words** (requested from WP6: reads of input words are
protected reads of the initial memory, `Pre.cuQ`). -/
@[expose] def InputWords (p : Params) (X : Execution) : Prop :=
  ∀ g k pc b bs, b ≤ p.batch →
    X.get (g, k) = some ⟨pc, .rd (wordAcc (p.cuQBase + 4 * b)) bs⟩ →
    rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 (p.qOffset b)))

/-! ## Positions -/

section Pos
variable {m : Mem0} {c : Nat} {late : Bool}


theorem passStart_pos (hp : Pre p L m) {n0 v0 : Nat} (hP : PassStart p c late n0 v0) :
    n0 + v0 = 3 + (if late then passLen p c false else 0) ∧ (late = true → picks p c = true) := by
  cases late
  · simp only [PassStart, Bool.false_eq_true, ↓reduceIte] at hP
    exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; omega, fun h => by cases h⟩
  · simp only [PassStart, ↓reduceIte] at hP
    obtain ⟨R, bal, hPk, rfl, rfl⟩ := hP
    obtain ⟨rfl, rfl, hk⟩ := picked_eq hp hPk
    have hv : votes p c false = true := by
      simp only [picks, Bool.and_eq_true] at hk; exact hk.1
    refine ⟨?_, fun _ => hk⟩
    simp only [↓reduceIte, passLen, hv]
    omega

/-- **The collective at a pass position** of a lane of CTA `c`. -/
theorem epiColl_pass (hp : Pre p L m) {n0 v0 h o : Nat} (hP : PassStart p c late n0 v0)
    (hc : h / L.block = c) (ho : o < passLen p c late) :
    n0 + v0 + o < epiTotal p L h ∧
      epiColl p L h (n0 + v0 + o) = passColl p c late (laneOf L h) o := by
  obtain ⟨h1, h2⟩ := passStart_pos hp hP
  subst hc
  cases late
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
    refine ⟨by unfold epiTotal; omega, ?_⟩
    unfold epiColl
    split_ifs <;> first | omega | (congr 1; omega)
  · simp only [↓reduceIte] at h1
    have hk := h2 rfl
    refine ⟨by unfold epiTotal; simp only [hk, ↓reduceIte]; omega, ?_⟩
    unfold epiColl
    split_ifs <;> first | omega | (congr 1; omega)






end Pos

/-! ## Received values from the schedule -/

section Recv
variable {m : Mem0} {X : Execution} {S : CollSched L}

theorem shflSource_up {lane offset : Nat} (hoff : offset < 32) :
    shflSource .up lane offset 0 =
      if offset ≤ lane then (lane - offset, true) else (lane, false) := by
  simp [shflSource, Nat.mod_eq_of_lt hoff]

theorem shflSource_down_one (lane : Nat) :
    shflSource .down lane 1 31 =
      if lane + 1 < 32 then (lane + 1, true) else (lane, false) := by
  simp [shflSource, Nat.lt_succ_iff]

theorem shflSource_idx31 (lane b : Nat) : (shflSource .idx lane b 31).1 = b % 32 := by
  have hoff : b % 32 < 32 := Nat.mod_lt _ (by decide)
  have hb : b % 32 &&& 31 = b % 32 := by
    have hb := Nat.and_two_pow_sub_one_eq_mod (x := b % 32) 5
    simpa [Nat.mod_eq_of_lt hoff] using hb
  simp [shflSource, hb, show b % 32 ≤ 31 by omega]

theorem truncBits_addi (x : BitVec 64) (n : Int) : truncBits 32 (addi x n) = addi x n := by
  apply BitVec.eq_of_toNat_eq
  simp only [addi, truncBits, BitVec.toNat_ofNat]; omega

theorem truncBits_popc (x : BitVec 64) : truncBits 32 (popc x) = popc x := by
  obtain ⟨n, hn, h⟩ := popc_W x
  rw [h]; exact r32_W (by omega)

/-- The lanes of `g`'s warp are threads of its CTA and role. -/
theorem lane_facts (hp : Pre p L m) (hg : g < L.threads)
    {r0 : Role} (hepi : Role.ofWarp (Thread.warp L g) = r0) {l : Nat} (hl : l < 32) :
    g - laneOf L g + l < L.threads ∧ (g - laneOf L g + l) / L.block = g / L.block ∧
      laneOf L (g - laneOf L g + l) = l ∧
      Role.ofWarp (Thread.warp L (g - laneOf L g + l)) = r0 := by
  have hb : L.block % 32 = 0 := by rw [hp.block]
  obtain ⟨⟨⟨-, h1, h2⟩, h3⟩, h4⟩ := Step.sameWarp_lane hb hg hl
  refine ⟨h1, h2.symm, h4, ?_⟩
  rw [← hepi]
  unfold Thread.warp
  rw [h3]

/-- The collective of a lane of role `r0` is the schedule's. -/
theorem col_of {r0 : Role} {cl : Nat → Nat → Coll} {tot : Nat → Nat}
    (hS : Follows L S r0 cl tot) {h n : Nat} (hh : h < L.threads)
    (he : Role.ofWarp (Thread.warp L h) = r0) (hn : n < tot h) : col S h n = cl h n :=
  (hS h hh he).2 n hn

/-- **A shuffle receives its source lane's scheduled operand.** -/
theorem recv_shfl (hp : Pre p L m) {r0 : Role} {cl : Nat → Nat → Coll} {tot : Nat → Nat}
    (hS : Follows L S r0 cl tot) (hg : g < L.threads)
    (hepi : Role.ofWarp (Thread.warp L g) = r0) {k pc : Nat} {md : ShflMode}
    {a r : Value} {b c : Nat} {o : Bool} (hrb : RecvBefore L X S g (k + 1))
    (he : X.get (g, k) = some ⟨pc, .shfl md a b c r o⟩) {f : Nat → Value}
    (hcol : ∀ h, h / L.block = g / L.block →
      colls X g k < tot h ∧ cl h (colls X g k) = .shfl (f (laneOf L h))) :
    r = f (shflSource md (laneOf L g) b c).1 := by
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  have hsl := Step.shflSource_lt md hl b c
  obtain ⟨h1, h2, h3, h4⟩ := lane_facts hp hg hepi hsl
  have hr := (hrb k (Nat.lt_succ_self k)).1 pc md a b c r o he
  obtain ⟨hlt, hc⟩ := hcol _ h2
  have := col_of hS h1 h4 hlt
  rw [hc, h3] at this
  unfold col at this
  unfold Thread.shflSrc at hr
  split at this
  · injection this with h5; rw [hr, h5]
  · cases this

/-- **A ballot receives the lanes' scheduled predicates.** -/
theorem recv_vote (hp : Pre p L m) {r0 : Role} {cl : Nat → Nat → Coll} {tot : Nat → Nat}
    (hS : Follows L S r0 cl tot) (hg : g < L.threads)
    (hepi : Role.ofWarp (Thread.warp L g) = r0) {k pc mask : Nat} {a : Bool}
    {bal : BitVec 32} (hrb : RecvBefore L X S g (k + 1))
    (he : X.get (g, k) = some ⟨pc, .vote mask a bal⟩) {f : Nat → Bool}
    (hcol : ∀ h, h / L.block = g / L.block →
      colls X g k < tot h ∧ cl h (colls X g k) = .vote (f (laneOf L h))) :
    ∀ i < 32, bal.getLsbD i = f i := by
  intro i hi
  have hr := (hrb k (Nat.lt_succ_self k)).2 pc mask a bal he
  obtain ⟨h1, h2, h3, h4⟩ := lane_facts hp hg hepi hi
  obtain ⟨hlt, hc⟩ := hcol _ h2
  have := col_of hS h1 h4 hlt
  rw [hc, h3] at this
  unfold col at this
  rw [hr, S.getLsbD_ballot _ _ hi]
  split at this
  · cases this
  · injection this with h5

end Recv

/-! ## What the events return -/

section Expect
variable {m : Mem0} {X : Execution} {S : CollSched L}

theorem cuQ_room (hp : Pre p L m) : p.cuQBase + 4 * (p.batch + 1) ≤ 2 ^ 64 :=
  hp.ranges ⟨p.cuQBase, 4 * (p.batch + 1)⟩ (by simp [Params.inputRegions])

theorem addrU_toNat (hp : Pre p L m) {i : Nat} (hi : i ≤ p.batch) :
    (truncBits 64 (vbits (addrU p.cuQBase (W i))) + BitVec.ofInt 64 0).toNat =
      p.cuQBase + 4 * i := by
  have h := cuQ_room hp
  have hb := batch_lt hp
  have h4 : (i32 4).toNat = 4 := by decide
  simp only [vbits, r32_W (show i < 2 ^ 32 by omega), h4]
  simp only [truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
    Nat.reducePow]
  omega

theorem addrS_toNat (hp : Pre p L m) {i off : Nat} (hi : i + off / 4 ≤ p.batch) (ho : off ≤ 4) :
    (truncBits 64 (vbits (addrS p.cuQBase (W i))) + BitVec.ofInt 64 off).toNat =
      p.cuQBase + 4 * i + off := by
  have h := cuQ_room hp
  have hb := batch_lt hp
  have hs : toSigned 32 (r32 (W i)) = i := by
    rw [r32_W (by omega)]; exact toSigned_W (by omega)
  have h4 : toSigned 32 (i32 4) = 4 := by decide
  simp only [vbits, hs, h4]
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
    Nat.reducePow]
  omega

theorem addrS_toNat0 (hp : Pre p L m) {i : Nat} (hi : i ≤ p.batch) :
    (truncBits 64 (vbits (addrS p.cuQBase (W i))) + BitVec.ofInt 64 0).toNat =
      p.cuQBase + 4 * i := by
  have := addrS_toNat hp (off := 0) (by simpa using hi) (by omega)
  simpa using this

theorem addrS_toNat4 (hp : Pre p L m) {i : Nat} (hi : i + 1 ≤ p.batch) :
    (truncBits 64 (vbits (addrS p.cuQBase (W i))) + BitVec.ofInt 64 4).toNat =
      p.cuQBase + 4 * (i + 1) := by
  have := addrS_toNat hp (off := 4) (by simpa using hi) (by omega)
  simp only [Nat.cast_ofNat] at this
  omega

theorem reqOf_G {late : Bool} {r : Nat} (h0 : r ≠ 0) :
    reqOf L g (G p late r) = req p late r (laneOf L g) := by
  simp [req, h0, reqOf, laneW, lw]

/-- A read of the word of cumulative query offset `i` returns its launch word. -/
theorem read_word (hp : Pre p L m) (hI : InputWords p X) {k i : Nat}
    {bs : List (Option Byte)} {pc : Nat} (hi : i ≤ p.batch)
    (he : X.get (g, k) = some ⟨pc, .rd (wordAcc (p.cuQBase + 4 * i)) bs⟩) :
    rebuild 3 bs = .ok (.bits 32 (qv p (W i))) := by
  have hb : i < 2 ^ 32 := by have := batch_lt hp; omega
  rw [hI g k pc i bs hi he]
  simp only [qv, r32_W hb, toNat_W (show i < 2 ^ 64 by omega)]

/-- **The read address of request `r`** of a scan state is the batch's word `r`. -/
theorem rdAddr_eq (hp : Pre p L m) {k' : Scan} {d : D} {r : Nat} (hs : d.site = .word k')
    (hR : ScanRound p (g / L.block) k' r) (hL : LoopVals p k'.late r d)
    (hrd : reads p k'.late r (laneOf L g) = true) :
    (rdAddr p L g d).toNat = p.cuQBase + 4 * reqN p r (laneOf L g) := by
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  have hidx := reqN_le hp hl hrd
  cases k' with
  | first | second =>
    have h0 : r = 0 := by have := hR.2; simp_all
    subst h0
    simp only [rdAddr, hs, laneW_W]
    rw [addrU_toNat hp (by simpa [reqN] using hidx)]
    simp [reqN]
  | loop | loop2 =>
    have h0 : r ≠ 0 := by have := hR.2; simp_all
    obtain ⟨hg, -⟩ := hL h0
    have hq : reqOf L g d.grp = W (reqN p r (laneOf L g)) := by
      rw [hg, reqOf_G h0, req_W hp _ r hl]
    simp only [rdAddr, hs, hq]
    exact addrS_toNat0 hp hidx

/-- The chosen request and the next are requests of the batch. -/
theorem chosen_W (hp : Pre p L m) {c R : Nat} {bal : BitVec 64} {d : D}
    (hC : ChosenVals p c R bal d ns nv) : ∃ i, chosen d = W i ∧ i + 1 ≤ p.batch := by
  have hb := batch_lt hp
  obtain ⟨⟨hPk, -, hgx, -, hbal, -⟩, -⟩ := hC
  obtain ⟨x, hx, hxe⟩ := gxv_W hp c false R
  obtain ⟨n, hn, hne⟩ := popc_W bal
  have hch : chosen d = W (n + x) := by
    simp only [chosen, hgx, hbal, hxe, hne]
    exact add32_W (by omega)
  refine ⟨n + x, hch, ?_⟩
  have hlt := hPk.2.2.2
  simp only [chosen, chosenD, hxe, hne, add32_W (show n + x < 2 ^ 32 by omega)] at hlt
  rw [show paramW p.batch = W p.batch from r32_W (by omega), scmp_lt_W (by omega) (by omega)]
    at hlt
  simpa using hlt

/-- The collectives of a scan round's steps. -/
theorem colls_round (hp : Pre p L m) {c n0 v0 r j : Nat} {late : Bool}
    (hP : PassStart p c late n0 v0) (hR : Reached p c late r) (hj : j < 7) :
    ∀ h, h / L.block = c → n0 + v0 + (7 * r + j) < epiTotal p L h ∧
      epiColl p L h (n0 + v0 + (7 * r + j)) = roundColl p late r j (laneOf L h) := by
  intro h hc
  obtain ⟨h1, h2⟩ := passColl_round (l := laneOf L h) hp hR hj
  obtain ⟨h3, h4⟩ := epiColl_pass hp hP hc h1
  exact ⟨h3, h4.trans h2⟩

end Expect

section Expect2
variable {m : Mem0} {X : Execution} {S : CollSched L}

/-- The partial sum an `up` site sends is the reference partial sum of its round. -/
theorem partialAt_eq {late : Bool} {r : Nat} {j : Fin 5} {d : D}
    (h : RoundVals p late (laneOf L g) r j.val d) :
    partialAt L g d j.val = psum p late r j.val (laneOf L g) := by
  obtain ⟨htl, hu⟩ := h
  fin_cases j
  · simp [partialAt, psum, htl]
  · have h0 := hu 0 (by decide)
    simp only [uAt] at h0
    simp [partialAt, psum, upd, htl, h0]
  · have h0 := hu 0 (by decide)
    have h1 := hu 1 (by decide)
    simp only [uAt] at h0 h1
    simp [partialAt, psum, upd, htl, h0, h1]
  · have h0 := hu 0 (by decide)
    have h1 := hu 1 (by decide)
    have h2 := hu 2 (by decide)
    simp only [uAt] at h0 h1 h2
    simp [partialAt, psum, upd, htl, h0, h1, h2]
  · have h0 := hu 0 (by decide)
    have h1 := hu 1 (by decide)
    have h2 := hu 2 (by decide)
    have h3 := hu 3 (by decide)
    simp only [uAt] at h0 h1 h2 h3
    simp [partialAt, psum, upd, htl, h0, h1, h2, h3]

/-- **What every event of a lane that holds the reference values returns is what the reference
says**, from the schedule (`RecvBefore`) and the launch words (`InputWords`). -/
theorem expect (hp : Pre p L m) (hI : InputWords p X) (hS : EpiSched p L S)
    (hg : g < L.threads) (hepi : Role.ofWarp (Thread.warp L g) = .epilogue) {k : Nat} {d : D}
    {e : Event} (he : X.get (g, k) = some e) (hF : Fits p L g d ns nv)
    (hn : colls X g k = ns + nv) (hev : Ev p L g d e)
    (hrb : isColl e = true → RecvBefore L X S g (k + 1)) :
    Expect p L g d ns e := by
  have hb := batch_lt hp
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨pc, kind⟩ := e
  cases hs : d.site with
  | word k' =>
    simp only [Ev, hs] at hev
    rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩ <;> subst hk <;> simp only [Expect, hs]
    intro r n0 v0 hP hR hns
    simp only [Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', -, hL, hrd⟩ := hF
    obtain ⟨rfl, -⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    have hidx := reqN_le hp hl hrd
    rw [rdAddr_eq hp hs hR hL hrd] at he
    rw [req_W hp _ r hl]
    exact read_word hp hI hidx he
  | q0 | q1 =>
    obtain ⟨R, bal, hC⟩ : ∃ R bal, ChosenVals p (g / L.block) R bal d ns nv := by
      simp only [Fits, hs] at hF
      first | exact hF | (obtain ⟨R, bal, h, -⟩ := hF; exact ⟨R, bal, h⟩)
    obtain ⟨i, hi, hib⟩ := chosen_W hp hC
    simp only [Ev, hs] at hev
    rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩ <;> subst hk <;> simp only [Expect, hs]
    · first
        | (have haddr : (rdAddr p L g d).toNat = p.cuQBase + 4 * i := by
            simp only [rdAddr, hs, hi]
            exact addrS_toNat0 hp (by omega)
           rw [haddr] at he
           rw [hi]
           exact read_word hp hI (by omega) he)
        | (have haddr : (rdAddr p L g d).toNat = p.cuQBase + 4 * (i + 1) := by
            simp only [rdAddr, hs, hi]
            exact addrS_toNat4 hp hib
           rw [haddr] at he
           rw [hi, addi1_W (by omega)]
           exact read_word hp hI hib he)
  | down k' =>
    simp only [Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro r n0 v0 hP hR hns
    simp only [Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', hnv', -, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    have hpos : colls X g k = n0 + v0 + (7 * r + 0) := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (wv p k'.late r l))
      (fun h hc => by
        rw [hpos]
        have := colls_round hp hP hR.1 (j := 0) (by decide) h hc
        simpa [roundColl] using this)
    rw [this, shflSource_down_one]
    simp only [dnv]
    split <;> split <;> first | rfl | omega
  | up k' j =>
    simp only [Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro r n0 v0 hP hR hns
    simp only [Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', hnv', -, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    have hpos : colls X g k = n0 + v0 + (7 * r + (j.val + 1)) := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (psum p k'.late r j.val l))
      (fun h hc => by
        rw [hpos]
        have := colls_round hp hP hR.1 (j := j.val + 1) (by omega) h hc
        simpa [roundColl] using this)
    rw [this]
    have hj : 2 ^ j.val < 32 := by have := j.isLt; interval_cases (j.val) <;> decide
    rw [shflSource_up hj]
    simp only [upSrc]
    split <;> rfl
  | total k' =>
    simp only [Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro r n0 v0 hP hR hns
    simp only [Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', hnv', -, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    have hpos : colls X g k = n0 + v0 + (7 * r + 6) := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (psum p k'.late r 5 l))
      (fun h hc => by
        rw [hpos]
        have := colls_round hp hP hR.1 (j := 6) (by omega) h hc
        simpa [roundColl] using this)
    rw [this, shflSource_idx31]
    rfl
  | vote late =>
    simp only [Ev, hs] at hev
    obtain ⟨bv, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro R n0 v0 hP hE hns
    simp only [Fits, hs] at hF
    obtain ⟨R', n0', v0', hP', hEV, hns', hnv', -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl := hE.unique hEV.1
    have hpos : colls X g k = n0 + v0 + 7 * (R + 1) := by omega
    exact recv_vote hp hS hg hepi (hrb rfl) he (f := predv p (g / L.block) late R) (fun h hc => by
      rw [hpos]
      obtain ⟨h1, h2⟩ := passColl_vote (l := laneOf L h) hp hE hEV.2.2.2.2
      obtain ⟨h3, h4⟩ := epiColl_pass hp hP hc h1
      exact ⟨h3, h4.trans h2⟩)
  | pre late =>
    simp only [Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro R n0 v0 hP hE hns
    simp only [Fits, hs] at hF
    obtain ⟨R', n0', v0', hP', hEV, hns', hnv', -, hB, h0⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl := hE.unique hEV.1
    have hbal := hB.unique (balOf_balv _)
    rw [hbal] at h0
    have hpos : colls X g k = n0 + v0 + (7 * (R + 1) + 1) := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (psum p late R 5 l))
      (fun h hc => by
        rw [hpos]
        obtain ⟨h1, h2⟩ := passColl_pre (l := laneOf L h) hp hE hEV.2.2.2.2 h0
        obtain ⟨h3, h4⟩ := epiColl_pass hp hP hc h1
        exact ⟨h3, h4.trans h2⟩)
    rw [this, shflSource_idx31, truncBits_addi]
  | tiles late =>
    simp only [Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro R n0 v0 hP hE
    simp only [Fits, hs] at hF
    obtain ⟨R', n0', v0', hP', hEV, hns', hnv', -, hB, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl := hE.unique hEV.1
    have hbal := hB.unique (balOf_balv _)
    rw [hbal] at hns'
    have hsel := selN_pos (balv p (g / L.block) late R)
    have hpos : colls X g k = n0 + v0 + (7 * (R + 1) + selN (balv p (g / L.block) late R)) := by
      omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (tlv p late R l))
      (fun h hc => by
        rw [hpos]
        obtain ⟨h1, h2⟩ := passColl_tiles (l := laneOf L h) hp hE hEV.2.2.2.2
        obtain ⟨h3, h4⟩ := epiColl_pass hp hP hc h1
        exact ⟨h3, h4.trans h2⟩)
    rw [this, shflSource_idx31, truncBits_popc]
  | _ => simp only [Expect, hs]

end Expect2

/-! ## Counting collectives -/

/-- A ballot event. -/
@[expose] def isVoteE (e : Event) : Bool := match e.kind with | .vote .. => true | _ => false

/-- The shuffles and the ballots of thread `g` before its event `k`. -/
abbrev shc (X : Execution) (g k : Nat) : Nat := ((X.tr g).take k).countP Execution.isShfl
abbrev vtc (X : Execution) (g k : Nat) : Nat := ((X.tr g).take k).countP isVoteE

theorem countP_coll (l : List Event) :
    l.countP isColl = l.countP Execution.isShfl + l.countP isVoteE := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.countP_cons, ih]
    obtain ⟨pc, k⟩ := e
    cases k <;> simp [isColl, Execution.isShfl, isVoteE] <;> omega

theorem colls_eq (X : Execution) (g k : Nat) : colls X g k = shc X g k + vtc X g k :=
  countP_coll _

section Start
variable {m : Mem0} {X : Execution}

/-- **Past the startup's shuffles**: a followed startup state off the shuffle sites is after
exactly the startup's three shuffles. -/
theorem start_shc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) :
    ∀ k s, Frame.stateAt (Thread.ctl p L) X g k = some (some (.inl s)) →
      (∀ j, s.site ≠ .sh j) → shc X g k = 3 := by
  intro k
  induction k with
  | zero =>
    intro s h hs
    rw [Thread.stateAt_zero_br] at h
    simp only [Option.some.injEq, Sum.inl.injEq] at h
    subst h
    exact absurd rfl (hs 0)
  | succ k ih =>
    intro s h hs
    rcases Thread.step_of h with ⟨hl, h'⟩ | ⟨σ, e, hσ, he, hn⟩
    · have := ih s h' hs
      simp only [shc] at this ⊢
      rw [List.take_of_length_le (by omega), ← this, List.take_of_length_le (by omega)]
    cases σ with
    | inr a => exact (Thread.br_next_inr_inl (d := a.2) hn).elim
    | inl s0 =>
    have hst := (Thread.br_next_inl_inl hn).1
    have hc := Thread.countP_succ (X := X) he Execution.isShfl
    simp only [shc] at hc ⊢
    rw [hc]
    by_cases h0 : ∃ j, s0.site = .sh j
    · obtain ⟨j, hj⟩ := h0
      have hw := (Thread.words hp hX hg hσ).2.2.2 j hj
      change Startup.succ L g s0 e = some (some s) at hst
      unfold Startup.succ at hst
      rw [hj] at hst
      obtain ⟨pc, kd⟩ := e
      cases kd <;> simp only [reduceCtorEq] at hst
      rename_i md a b c v o
      unfold Startup.word32 at hst
      split at hst
      · simp only [Option.some.injEq] at hst
        subst hst
        rw [hw]
        rcases j with ⟨_ | _ | _ | j, hj'⟩
        · exact absurd rfl (hs 1)
        · exact absurd rfl (hs 2)
        · simp [Execution.isShfl]
        · omega
      · cases hst
    · push Not at h0
      have := ih s0 hσ h0
      simp only [shc] at this
      rw [this]
      by_cases hu : ∃ f, e.kind = .ub f
      · obtain ⟨f, hf⟩ := hu
        obtain ⟨pc, kd⟩ := e
        simp only at hf; subst hf; simp [Execution.isShfl]
      · push Not at hu
        have hE := Thread.start_ev hp hX he hu hσ
        have hx := Thread.inl_exit (R := Thread.roleCtl p L) hσ
        obtain ⟨pc, kd⟩ := e
        unfold Startup.Ev at hE
        cases hs0 : s0.site with
        | sh j => exact absurd hs0 (h0 j)
        | elect j =>
          rw [hs0] at hE
          rcases hE with ⟨_, _, -, h⟩ | ⟨_, h⟩ <;> simp only at h <;> subst h <;>
            simp [Execution.isShfl]
        | init n =>
          rw [hs0] at hE
          rcases hE with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp only at h <;> subst h <;>
            simp [Execution.isShfl]
        | fence => rw [hs0] at hE; simp only at hE; subst hE; simp [Execution.isShfl]
        | bar => rw [hs0] at hE; simp only at hE; subst hE; simp [Execution.isShfl]
        | enter r => unfold Thread.exit at hx; rw [hs0] at hx; cases hx

/-- **The counts at a role's entry**: the startup's three shuffles and no ballot. -/
theorem entry_counts (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) {k : Nat} {s : Startup.D} {e : Event} {i : Role}
    {d : (Thread.roleCtl p L g i).D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inl s)))
    (he : X.get (g, k) = some e)
    (h1 : Frame.stateAt (Thread.ctl p L) X g (k + 1) = some (some (.inr ⟨i, d⟩))) :
    shc X g (k + 1) = 3 ∧ vtc X g (k + 1) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Frame.stateAt_succ he, hσ] at h1
    simp only [Option.bind_some] at h1
    obtain ⟨s', hs', hx, -⟩ := Thread.br_next_inl_inr (R := Thread.roleCtl p L) h1
    have hc := Thread.countP_succ (X := X) he Execution.isShfl
    simp only [shc] at hc ⊢
    rw [hc]
    change Startup.succ L g s e = some (some s') at hs'
    have hns : ∀ j, s.site ≠ .sh j := by
      intro j hj
      unfold Startup.succ at hs'
      rw [hj] at hs'
      obtain ⟨pc, kd⟩ := e
      cases kd <;> simp only [reduceCtorEq] at hs'
      unfold Startup.word32 at hs'
      split at hs'
      · simp only [Option.some.injEq] at hs'
        subst hs'
        rcases j with ⟨_ | _ | _ | j, hj'⟩
        · simp [Thread.exit] at hx
        · simp [Thread.exit] at hx
        · simp only at hx; split_ifs at hx <;> simp [Thread.exit] at hx
        · omega
      · cases hs'
    have := start_shc hp hX hg k s hσ hns
    simp only [shc] at this
    rw [this]
    by_cases hu : ∃ f, e.kind = .ub f
    · obtain ⟨f, hf⟩ := hu
      obtain ⟨pc, kd⟩ := e
      simp only at hf; subst hf; simp [Execution.isShfl]
    · push Not at hu
      have hE := Thread.start_ev hp hX he hu hσ
      have hxs := Thread.inl_exit (R := Thread.roleCtl p L) hσ
      obtain ⟨pc, kd⟩ := e
      unfold Startup.Ev at hE
      cases hs0 : s.site with
      | sh j => exact absurd hs0 (hns j)
      | elect j =>
        rw [hs0] at hE
        rcases hE with ⟨_, _, -, h⟩ | ⟨_, h⟩ <;> simp only at h <;> subst h <;>
          simp [Execution.isShfl]
      | init n =>
        rw [hs0] at hE
        rcases hE with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp only at h <;> subst h <;>
          simp [Execution.isShfl]
      | fence => rw [hs0] at hE; simp only at hE; subst hE; simp [Execution.isShfl]
      | bar => rw [hs0] at hE; simp only at hE; subst hE; simp [Execution.isShfl]
      | enter r => unfold Thread.exit at hxs; rw [hs0] at hxs; cases hxs
  · exact TraceStart.start_countP hp hX hg hσ isVoteE
      (fun j e _ hk => by
        rcases hk with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
          obtain ⟨pc, kd⟩ := e <;> simp only at h <;> subst h <;> rfl)
      (fun e x h => by obtain ⟨pc, kd⟩ := e; simp only at h; subst h; rfl)

end Start

/-! ## The output warp along its trace -/

/-- The shuffle and the ballot an event adds to the counts. -/
abbrev sh (e : Event) : Nat := if Execution.isShfl e then 1 else 0
abbrev vt (e : Event) : Nat := if isVoteE e then 1 else 0

/-- An event is a shuffle at a shuffle site and a ballot at a ballot site. -/
theorem ev_counts {d : D} {e : Event} (hev : Ev p L g d e) :
    sh e = (if d.site.shfl then 1 else 0) ∧ vt e = (if d.site.ballot then 1 else 0) := by
  obtain ⟨pc, kind⟩ := e
  cases hs : d.site <;> simp only [Ev, hs] at hev
  case store => cases kind <;> first | exact ⟨rfl, rfl⟩ | exact absurd hev Bool.false_ne_true
  case word | q0 | q1 => rcases hev with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
  case start => obtain ⟨_, _, _, rfl⟩ := hev; exact ⟨rfl, rfl⟩
  case down | up | total | pre | tiles => obtain ⟨_, _, rfl⟩ := hev; exact ⟨rfl, rfl⟩
  case vote => obtain ⟨_, rfl⟩ := hev; exact ⟨rfl, rfl⟩
  case ready => obtain ⟨_, rfl⟩ := hev; exact ⟨rfl, rfl⟩
  all_goals subst hev; exact ⟨rfl, rfl⟩

/-- **A state that holds the reference values steps to one** when the event returns what the
reference says, with the counts its event adds. -/
theorem fits_next {d d' : D} {e : Event} (hF : Fits p L g d ns nv) (hE : Expect p L g d ns e)
    (hev : Ev p L g d e) (hn : (Epilogue.code p L g).next d e = some (some d')) :
    Fits p L g d' (ns + sh e) (nv + vt e) := by
  obtain ⟨h1, h2⟩ := ev_counts hev
  rw [h1, h2]
  cases hs : d.site <;> simp only [Site.shfl, Site.ballot, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero]
  case start => exact fits_next_start hs hF hn
  case word k => exact fits_next_word hs hF hE hn
  case down k => exact fits_next_down hs hF hE hn
  case up k j => exact fits_next_up hs hF hE hn
  case total k => exact fits_next_total hs hF hE hn
  case vote l => exact fits_next_vote hs hF hE hn
  case pre l => exact fits_next_pre hs hF hE hn
  case tiles l => exact fits_next_tiles hs hF hE hn
  case exit l =>
    obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
    subst hs
    simp [Epilogue.code, succ] at hn
  all_goals
    refine fits_next_write ?_ (by simp [hs]) hF hE hn
    simp only [Fits, hs] at hF
    first
      | exact hF
      | (obtain ⟨R, bal, h, -⟩ := hF; exact ⟨R, bal, h⟩)

section Trace
variable {m : Mem0} {X : Execution} {S : CollSched L}

/-- **The output warp's invariant**: at a followed state before an event, if the lane's earlier
collectives received the scheduled values, the state holds the reference values. -/
@[expose] def Inv (p : Params) (L : Launch) (X : Execution) (S : CollSched L) (g : Nat) (d : D)
    (k : Nat) : Prop :=
  k < (X.tr g).length → RecvBefore L X S g k → Fits p L g d (shc X g k) (vtc X g k)

theorem inv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hS : EpiSched p L S) (hg : g < L.threads)
    (hepi : Role.ofWarp (Thread.warp L g) = .epilogue) :
    ∀ k (d : D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)) →
      Inv p L X S g d k := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .epilogue) (fun d k => Inv p L X S g d k)
    ?_ ?_
  · intro k s e hσ he h1 _ _
    obtain ⟨h3, h0⟩ := entry_counts hp hX hg hσ he h1
    rw [h3, h0]
    exact ⟨rfl, rfl⟩
  · intro k d e d' hσ hP he hn hlt hrb
    have hk : k < (X.tr g).length := by omega
    have hF := hP hk fun i hi => hrb i (by omega)
    have hub := Thread.not_last hX he hlt
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hev : Ev p L g d e := Epilogue.shape hp hat hc hf
    have hE := expect hp hI hS hg hepi he hF (colls_eq X g k) hev (fun _ => hrb)
    have h2 := fits_next hF hE hev hn
    have hs := Thread.countP_succ (X := X) he Execution.isShfl
    have hv := Thread.countP_succ (X := X) he isVoteE
    simp only [shc, vtc] at h2 ⊢
    rw [hs, hv]
    exact h2

end Trace

/-! ## The output warp's ledger -/

section Ledger
variable {m : Mem0} {X : Execution} {S : CollSched L}

/-- **A shuffle of a state that holds the reference values is the scheduled one.** -/
theorem fits_shfl (hp : Pre p L m) {d : D} {pc : Nat} {md : ShflMode} {a r : Value} {b c : Nat}
    {o : Bool} (hF : Fits p L g d ns nv) (hev : Ev p L g d ⟨pc, .shfl md a b c r o⟩) :
    ns + nv < epiTotal p L g ∧ epiColl p L g (ns + nv) = .shfl a ∧ ∃ x, a = .bits 32 x := by
  cases hs : d.site <;> simp only [Ev, hs] at hev
  case start => obtain ⟨_, _, _, h⟩ := hev; cases h
  case word | q0 | q1 => rcases hev with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  case vote | ready => obtain ⟨_, h⟩ := hev; cases h
  case store => exact absurd hev Bool.false_ne_true
  case commit | drain | free | exit => cases hev
  case down k =>
    obtain ⟨_, _, h⟩ := hev
    simp only [Kind.shfl.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨r, n0, v0, hP, hR, hns, hnv, -, hw⟩ := hF
    obtain ⟨h1, h2⟩ := colls_round hp hP hR.1 (j := 0) (by decide) g rfl
    refine ⟨by omega, ?_, _, rfl⟩
    rw [show ns + nv = n0 + v0 + (7 * r + 0) by omega, h2, hw]
    simp [roundColl]
  case up k j =>
    obtain ⟨_, _, h⟩ := hev
    simp only [Kind.shfl.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨r, n0, v0, hP, hR, hns, hnv, -, hRV⟩ := hF
    obtain ⟨h1, h2⟩ := colls_round hp hP hR.1 (j := j.val + 1) (by omega) g rfl
    refine ⟨by omega, ?_, _, rfl⟩
    rw [show ns + nv = n0 + v0 + (7 * r + (j.val + 1)) by omega, h2, partialAt_eq hRV]
    simp [roundColl]
  case total k =>
    obtain ⟨_, _, h⟩ := hev
    simp only [Kind.shfl.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨r, n0, v0, hP, hR, hns, hnv, -, hRV⟩ := hF
    obtain ⟨h1, h2⟩ := colls_round hp hP hR.1 (j := 6) (by omega) g rfl
    refine ⟨by omega, ?_, _, rfl⟩
    rw [show ns + nv = n0 + v0 + (7 * r + 6) by omega, h2, prefixD_eq hRV]
    simp [roundColl]
  case pre l =>
    obtain ⟨_, _, h⟩ := hev
    simp only [Kind.shfl.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨R, n0, v0, hP, hEV, hns, hnv, hRV, hB, h0⟩ := hF
    rw [hB.unique (balOf_balv _)] at h0
    obtain ⟨h1, h2⟩ := passColl_pre (l := laneOf L g) hp hEV.1 hEV.2.2.2.2 h0
    obtain ⟨h3, h4⟩ := epiColl_pass hp hP rfl h1
    refine ⟨by omega, ?_, _, rfl⟩
    rw [show ns + nv = n0 + v0 + (7 * (R + 1) + 1) by omega, h4, h2, prefixD_eq hRV]
  case tiles l =>
    obtain ⟨_, _, h⟩ := hev
    simp only [Kind.shfl.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨R, n0, v0, hP, hEV, hns, hnv, hRV, hB, -⟩ := hF
    rw [hB.unique (balOf_balv _)] at hns
    have hsel := selN_pos (balv p (g / L.block) l R)
    obtain ⟨h1, h2⟩ := passColl_tiles (l := laneOf L g) hp hEV.1 hEV.2.2.2.2
    obtain ⟨h3, h4⟩ := epiColl_pass hp hP rfl h1
    refine ⟨by omega, ?_, _, rfl⟩
    rw [show ns + nv = n0 + v0 + (7 * (R + 1) + selN (balv p (g / L.block) l R)) by omega, h4,
      h2, hRV.1]

/-- **A ballot of a state that holds the reference values is the scheduled one.** -/
theorem fits_vote (hp : Pre p L m) {d : D} {pc mask : Nat} {a : Bool} {bal : BitVec 32}
    (hF : Fits p L g d ns nv) (hev : Ev p L g d ⟨pc, .vote mask a bal⟩) :
    ns + nv < epiTotal p L g ∧ epiColl p L g (ns + nv) = .vote a ∧ mask = 2 ^ 32 - 1 := by
  cases hs : d.site <;> simp only [Ev, hs] at hev
  case start => obtain ⟨_, _, _, h⟩ := hev; cases h
  case word | q0 | q1 => rcases hev with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  case down | up | total | pre | tiles => obtain ⟨_, _, h⟩ := hev; cases h
  case ready => obtain ⟨_, h⟩ := hev; cases h
  case store => exact absurd hev Bool.false_ne_true
  case commit | drain | free | exit => cases hev
  case vote l =>
    obtain ⟨_, h⟩ := hev
    simp only [Kind.vote.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨R, n0, v0, hP, hEV, hns, hnv, hRV⟩ := hF
    obtain ⟨h1, h2⟩ := passColl_vote (l := laneOf L g) hp hEV.1 hEV.2.2.2.2
    obtain ⟨h3, h4⟩ := epiColl_pass hp hP rfl h1
    refine ⟨by omega, ?_, rfl⟩
    rw [show ns + nv = n0 + v0 + 7 * (R + 1) by omega, h4, h2, votePred, prefixD_eq hRV,
      hEV.2.2.2.1, hEV.2.1]
    rfl

/-- **The return of a state that holds the reference values is after all its collectives.** -/
theorem fits_exit (hp : Pre p L m) {d : D} {l : Bool} (hF : Fits p L g d ns nv)
    (hs : d.site = .exit l) : epiTotal p L g ≤ ns + nv := by
  simp only [Fits, hs] at hF
  obtain ⟨n0, v0, hP, R, hE, h⟩ := hF
  obtain ⟨h1, h2⟩ := passStart_pos hp hP
  obtain rfl := endR_eq hp hE
  rcases h with ⟨hgx, hns, hnv⟩ | ⟨bal, hB, hgx, hns, hnv, hnp⟩
  · have hv : votes p (g / L.block) l = false := by simp [votes, hgx]
    cases l
    · have hk : picks p (g / L.block) = false := by simp [picks, hv]
      simp only [epiTotal, passLen, hk, hv, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      omega
    · simp only [epiTotal, passLen, h2 rfl, hv, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      omega
  · have hv : votes p (g / L.block) l = true := by simp [votes, hgx]
    obtain rfl := hB.unique (balOf_balv _)
    cases l
    · have hk : picks p (g / L.block) = false := by
        cases hk : picks p (g / L.block)
        · rfl
        · exfalso
          apply hnp rfl
          simp only [picks, Bool.and_eq_true] at hk
          exact ⟨end_endR hp, balOf_balv _, hgx, hk.2⟩
      simp only [epiTotal, passLen, hk, hv, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      omega
    · simp only [epiTotal, passLen, h2 rfl, hv, ↓reduceIte] at h1 ⊢
      omega

end Ledger

section Ledger2
variable {m : Mem0} {X : Execution} {S : CollSched L}

theorem ev_mode {d : D} {pc : Nat} {md : VoteMode} {mask : Nat} {a v : Bool} :
    ¬ Ev p L g d ⟨pc, .voteMode md mask a v⟩ := by
  intro hev
  cases hs : d.site <;> simp only [Ev, hs] at hev
  case start => obtain ⟨_, _, _, h⟩ := hev; cases h
  case word | q0 | q1 => rcases hev with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  case down | up | total | pre | tiles => obtain ⟨_, _, h⟩ := hev; cases h
  case vote | ready => obtain ⟨_, h⟩ := hev; cases h
  case store => exact absurd hev Bool.false_ne_true
  case commit | drain | free | exit => cases hev

theorem ev_exit {d : D} {pc : Nat} (hev : Ev p L g d ⟨pc, .exit⟩) : ∃ l, d.site = .exit l := by
  cases hs : d.site <;> simp only [Ev, hs] at hev
  case start => obtain ⟨_, _, _, h⟩ := hev; cases h
  case word | q0 | q1 => rcases hev with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  case down | up | total | pre | tiles => obtain ⟨_, _, h⟩ := hev; cases h
  case vote | ready => obtain ⟨_, h⟩ := hev; cases h
  case store => exact absurd hev Bool.false_ne_true
  case commit | drain | free => cases hev
  case exit l => exact ⟨l, rfl⟩

theorem col_shfl {h n : Nat} {a : Value} (hc : col S h n = .shfl a) :
    S.shfl h n = true ∧ S.op h n = a := by
  unfold col at hc
  split at hc
  · injection hc with h1; exact ⟨by assumption, h1⟩
  · cases hc

theorem col_vote {h n : Nat} {a : Bool} (hc : col S h n = .vote a) :
    S.shfl h n = false ∧ S.pred h n = a := by
  unfold col at hc
  split at hc
  · cases hc
  · injection hc with h1; exact ⟨by simpa using ‹¬S.shfl h n = true›, h1⟩

/-- **The output warp's share of the collective ledger** (`TraceSched.RoleLedger`), for a
schedule that schedules the output warp as `epiColl` and the launch's cu_q words. -/
theorem roleLedger (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hS : EpiSched p L S) (hg : g < L.threads)
    (hepi : Role.ofWarp (Thread.warp L g) = .epilogue) : RoleLedger p L X S g .epilogue where
  shfl := by
    intro i d pc md a b c rr o hσ hrb he
    have hi := (List.getElem?_eq_some_iff.mp he).1
    have hF := inv hp hX hI hS hg hepi i d hi.le hσ hi hrb
    obtain ⟨t, ins, o', hat, -, hc, hf⟩ := Thread.fires hp hX he (fun f h => by cases h) hσ
    have hev : Ev p L g d _ := Epilogue.shape hp hat hc hf
    obtain ⟨h1, h2, h3⟩ := fits_shfl hp hF hev
    rw [← colls_eq] at h1 h2
    obtain ⟨h4, h5⟩ := col_shfl ((col_of hS hg hepi h1).trans h2)
    exact ⟨h4, h5.symm, (hS g hg hepi).1 ▸ h1, h3⟩
  vote := by
    intro i d pc mask a bal hσ hrb he
    have hi := (List.getElem?_eq_some_iff.mp he).1
    have hF := inv hp hX hI hS hg hepi i d hi.le hσ hi hrb
    obtain ⟨t, ins, o', hat, -, hc, hf⟩ := Thread.fires hp hX he (fun f h => by cases h) hσ
    have hev : Ev p L g d _ := Epilogue.shape hp hat hc hf
    obtain ⟨h1, h2, h3⟩ := fits_vote hp hF hev
    rw [← colls_eq] at h1 h2
    obtain ⟨h4, h5⟩ := col_vote ((col_of hS hg hepi h1).trans h2)
    exact ⟨h4, h3, h5.symm, (hS g hg hepi).1 ▸ h1⟩
  mode := by
    intro i d pc md mask a v hσ hrb he
    obtain ⟨t, ins, o', hat, -, hc, hf⟩ := Thread.fires hp hX he (fun f h => by cases h) hσ
    exact ev_mode (Epilogue.shape hp hat hc hf)
  exit := by
    intro k d pc hσ hrb he
    have hk := (List.getElem?_eq_some_iff.mp he).1
    have hF := inv hp hX hI hS hg hepi k d hk.le hσ hk hrb
    obtain ⟨t, ins, o', hat, -, hc, hf⟩ := Thread.fires hp hX he (fun f h => by cases h) hσ
    obtain ⟨l, hs⟩ := ev_exit (Epilogue.shape hp hat hc hf)
    rw [(hS g hg hepi).1, colls_eq]
    exact fits_exit hp hF hs

end Ledger2

/-! ## Tracking, barriers and polls of the output warp -/

section Rows
variable {m : Mem0} {X : Execution} {S : CollSched L}

/-- **The output warp keeps its lanes** (given the schedule and the launch words). -/
theorem keepsAtR (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hS : EpiSched p L S) (hg : g < L.threads)
    (hepi : Role.ofWarp (Thread.warp L g) = .epilogue) :
    TraceSched.KeepsAtR p L X S g .epilogue := by
  intro k d e hσ hrb he hw hn
  have hk := (List.getElem?_eq_some_iff.mp he).1
  have hF := inv hp hX hI hS hg hepi k d hk.le hσ hk hrb
  by_cases hu : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hu
    obtain ⟨pc, kd⟩ := e
    simp only at hf
    subst hf
    simp only [Thread.roleCtl, Epilogue.code] at hn
    unfold succ at hn
    cases hs : d.site <;> rw [hs] at hn <;> simp at hn
    all_goals (rename_i st; fin_cases st <;> simp at hn)
  · push Not at hu
    obtain ⟨t, ins, o', hat, -, hc, hf⟩ := Thread.fires hp hX he hu hσ
    have hev : Ev p L g d e := Epilogue.shape hp hat hc hf
    by_cases hsh : ∃ pc md a b c recv ok, e = ⟨pc, .shfl md a b c recv ok⟩
    · obtain ⟨pc, md, a, b, c, recv, ok, rfl⟩ := hsh
      obtain ⟨x, rfl⟩ := hw pc md a b c recv ok rfl
      have h1 := (stop_iff d hev).mp hn
      apply h1
      cases hs : d.site <;> simp only [ret, RetKind.accepts, hs]
    · push Not at hsh
      refine next_ne hF (expect hp hI hS hg hepi he hF (colls_eq X g k) hev fun hc' => ?_) hn
      exfalso
      obtain ⟨pc, kd⟩ := e
      cases kd <;> simp [isColl] at hc'
      · exact hsh pc _ _ _ _ _ _ rfl
      · cases hs : d.site <;> simp only [Ev, hs] at hev
        case vote => simp [Thread.roleCtl, Epilogue.code, succ, hs] at hn
        case start => obtain ⟨_, _, _, h⟩ := hev; cases h
        case word | q0 | q1 => rcases hev with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        case down | up | total | pre | tiles => obtain ⟨_, _, h⟩ := hev; cases h
        case ready => obtain ⟨_, h⟩ := hev; cases h
        case store => exact absurd hev Bool.false_ne_true
        case commit | drain | free | exit => cases hev

end Rows

section Rows2
variable {m : Mem0} {X : Execution} {S : CollSched L}

/-- The operand of a shuffle site is a 32-bit word. -/
theorem ev_shfl_word {d : D} {pc : Nat} {md : ShflMode} {a r : Value} {b c : Nat} {o : Bool}
    (hev : Ev p L g d ⟨pc, .shfl md a b c r o⟩) : ∃ x, a = .bits 32 x := by
  cases hs : d.site <;> simp only [Ev, hs] at hev
  case start => obtain ⟨_, _, _, h⟩ := hev; cases h
  case word | q0 | q1 => rcases hev with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  case down | up | total | pre | tiles =>
    obtain ⟨_, _, h⟩ := hev
    simp only [Kind.shfl.injEq] at h
    exact ⟨_, h.2.1⟩
  case vote | ready => obtain ⟨_, h⟩ := hev; cases h
  case store => exact absurd hev Bool.false_ne_true
  case commit | drain | free | exit => cases hev

/-- **The output warp shuffles 32-bit words** (`Thread.ShflOperand`). -/
theorem shflOperand (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    Thread.ShflOperand p L X g .epilogue := by
  intro k d pc md a b c recv ok hσ he
  obtain ⟨t, ins, o', hat, -, hc, hf⟩ := Thread.fires hp hX he (fun f h => by cases h) hσ
  exact ev_shfl_word (Epilogue.shape hp hat hc hf)

/-- The output warp is warp 13. -/
theorem warp_epi {w : Nat} (h : Role.ofWarp w = .epilogue) : w = 13 := by
  unfold Role.ofWarp at h
  split_ifs at h with h1 h2 h3 h4
  · exact h4

/-- The output warp's events at its followed states, from its shape table. -/
theorem epi_ev (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hq : Thread.InRole p L X g k .epilogue) : ∃ d : D, Ev p L g d e ∧ e.pc = d.site.pc := by
  obtain ⟨-, d, hσ⟩ := hq
  obtain ⟨t, ins, o', hat, -, hc, hf⟩ := Thread.fires hp hX he hub hσ
  exact ⟨d, Epilogue.shape hp hat hc hf, PTX.Proof.fires_event_pc hf⟩

/-- **The output warp makes no CTA-barrier event after the startup** (`Facts.BarRow`). -/
theorem barRow (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (B : Nat → Nat → Nat → Kind) : Facts.BarRow p L X S B .epilogue := by
  intro g k e hg hq _ he hb
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp [Iface.isBarEv] at hb
  obtain ⟨d, hev, -⟩ := epi_ev hp hX he (fun f h => by cases h) hq
  cases hs : d.site <;> simp only [Ev, hs] at hev
  case start => obtain ⟨_, _, _, h⟩ := hev; cases h
  case word | q0 | q1 => rcases hev with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  case down | up | total | pre | tiles => obtain ⟨_, _, h⟩ := hev; cases h
  case vote | ready => obtain ⟨_, h⟩ := hev; cases h
  case store => exact absurd hev Bool.false_ne_true
  case commit | drain | free | exit => cases hev

/-- A poll of the output warp is of its stage's ready barrier, at the stage's poll site. -/
theorem epi_poll (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {k pc : Nat}
    {ml : Loc} {par : Nat} {ok acq : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .wait ml par ok acq sc⟩)
    (hq : Thread.InRole p L X g k .epilogue) :
    ∃ st : Fin 2, pc = (if st = 0 then 2958 else 2972) ∧ ml = readyLoc L g st ∧ par = 0 := by
  obtain ⟨d, hev, hpc⟩ := epi_ev hp hX he (fun f h => by cases h) hq
  cases hs : d.site <;> simp only [Ev, hs] at hev
  case start => obtain ⟨_, _, _, h⟩ := hev; cases h
  case word | q0 | q1 => rcases hev with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  case down | up | total | pre | tiles => obtain ⟨_, _, h⟩ := hev; cases h
  case vote => obtain ⟨_, h⟩ := hev; cases h
  case store => exact absurd hev Bool.false_ne_true
  case commit | drain | free | exit => cases hev
  case ready st =>
    obtain ⟨_, h⟩ := hev
    simp only [Kind.wait.injEq] at h
    refine ⟨st, ?_, h.1, h.2.1⟩
    simp only [hs, Site.pc] at hpc
    exact hpc

/-- **The output warp's poll schedule** (`Facts.PollRow`): its poll at site `2958 + 14 st` is of
stage `st`'s ready barrier with parity 0 in every round. -/
theorem pollRow (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {R : Nat × Nat → Nat → Nat → Loc × Nat}
    (hR : ∀ c n, R (c, 13) 2958 n = (⟨.shared, c, L.sharedBase + 208⟩, 0) ∧
      R (c, 13) 2972 n = (⟨.shared, c, L.sharedBase + 216⟩, 0)) :
    Facts.PollRow p L X S R .epilogue := by
  intro g k pc ml par ok acq sc hg hq _ he
  obtain ⟨st, rfl, rfl, rfl⟩ := epi_poll hp hX he hq
  have hw : Thread.warp L g = 13 := warp_epi hq.1
  rw [hw]
  fin_cases st
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, (hR _ _).1, readyLoc]
    rfl
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, (hR _ _).2, readyLoc]
    rfl

/-- **The output warp's polls at one site are of one object** (`Facts.PollOrd`, vacuously). -/
theorem pollOrd (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    Facts.PollOrd p L X .epilogue := by
  intro g h k k' pc ml ml' par par' ok ok' acq acq' sc sc' hg hh _ hw hq hq' he he' hne _
  exfalso
  obtain ⟨st, h1, rfl, -⟩ := epi_poll hp hX he hq
  obtain ⟨st', h2, rfl, -⟩ := epi_poll hp hX he' hq'
  apply hne
  have hc : g / L.block = h / L.block := hw.1.2.2
  have : st = st' := by
    rw [h1] at h2
    fin_cases st <;> fin_cases st' <;> simp_all
  subst this
  simp only [readyLoc, hc]

end Rows2

/-! ## A schedule from closed forms -/

/-- Whether a scheduled collective is a shuffle. -/
@[expose] def Coll.isShfl : Coll → Bool
  | .shfl _ => true
  | .vote _ => false

/-- **The collective schedule of closed forms `cl`/`tot`**, uniform on each warp (the coordinator
assembles `cl g` by the role of `g`'s warp: `epiColl` for the output warp). -/
@[expose] def schedOf (L : Launch) (cl : Nat → Nat → Coll) (tot : Nat → Nat)
    (hw : ∀ {g h}, SameWarp L g h → tot g = tot h ∧ ∀ n, (cl g n).isShfl = (cl h n).isShfl) :
    CollSched L where
  shfl g n := (cl g n).isShfl
  op g n := match cl g n with
    | .shfl a => a
    | .vote _ => .bits 32 0
  pred g n := match cl g n with
    | .shfl _ => false
    | .vote b => b
  total := tot
  warp h := ⟨(hw h).1, funext (hw h).2⟩

theorem col_schedOf {cl : Nat → Nat → Coll} {tot : Nat → Nat} {hw} (g n : Nat) :
    col (schedOf L cl tot hw) g n = cl g n := by
  unfold col schedOf
  simp only
  cases cl g n <;> simp [Coll.isShfl]

/-- `schedOf` schedules role `r0` as `cl0` / `tot0` when its closed forms are. -/
theorem follows_schedOf {cl : Nat → Nat → Coll} {tot : Nat → Nat} {hw} {r0 : Role}
    {cl0 : Nat → Nat → Coll} {tot0 : Nat → Nat}
    (h : ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = r0 → tot g = tot0 g ∧ cl g = cl0 g) :
    Follows L (schedOf L cl tot hw) r0 cl0 tot0 := by
  intro g hg he
  obtain ⟨h1, h2⟩ := h g hg he
  exact ⟨h1, fun n _ => by rw [col_schedOf, h2]⟩

theorem roundColl_isShfl (r j l l' : Nat) {late : Bool} :
    (roundColl p late r j l).isShfl = (roundColl p late r j l').isShfl := by
  unfold roundColl; split_ifs <;> simp only [Coll.isShfl]

theorem passColl_isShfl (c l l' o : Nat) {late : Bool} :
    (passColl p c late l o).isShfl = (passColl p c late l' o).isShfl := by
  unfold passColl
  split_ifs
  · exact roundColl_isShfl _ _ _ _
  all_goals simp only [Coll.isShfl]

/-- **The output warp's schedule is uniform on a warp.** -/
theorem epiColl_warp {g h : Nat} (hw : SameWarp L g h) :
    epiTotal p L g = epiTotal p L h ∧
      ∀ n, (epiColl p L g n).isShfl = (epiColl p L h n).isShfl := by
  have hc : g / L.block = h / L.block := hw.1.2.2
  refine ⟨by simp only [epiTotal, hc], fun n => ?_⟩
  unfold epiColl
  rw [hc]
  split_ifs
  · simp only [Coll.isShfl]
  · exact passColl_isShfl _ _ _ _
  · exact passColl_isShfl _ _ _ _

/-- The output warp's first three collectives are the startup's shuffles. -/
theorem epiColl_start {j : Nat} (hj : j < 3) : epiColl p L g j = .shfl (Thread.vOf L g j) := by
  simp [epiColl, hj]

theorem three_le_epiTotal : 3 ≤ epiTotal p L g := by unfold epiTotal; omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScan
