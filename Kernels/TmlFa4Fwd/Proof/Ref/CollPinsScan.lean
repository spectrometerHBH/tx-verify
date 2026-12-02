-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMmaIssue
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceLoader
public import Kernels.TmlFa4Fwd.Proof.Ref.NextLag
public import Kernels.TmlFa4Fwd.Proof.Protocol.Tmem
import Kernels.TmlFa4Fwd.Proof.Ref.MmaV5
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanCorr
import Kernels.TmlFa4Fwd.Proof.Ref.EpilogueV5
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorrSite
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tc
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Kernels.TmlFa4Fwd.Proof.Ref.StartupV5
import Tactics.KernelRfl
import Lemmas.Kernel.Progress.WarpReady

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Thread
noncomputable section
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}
theorem noUb_ev (hub : ¬ HasUb X) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) : ∀ f, e.kind ≠ .ub f := by
  intro f hf
  obtain ⟨pc, kd⟩ := e
  simp only at hf
  subst hf
  exact hub ⟨(g, k), pc, f, he⟩
/-- The startup makes no warp-collective `tcgen05` event. -/
theorem noTc_start (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hs : InStart p L X g k) : isTcColl e = false := by
  obtain ⟨pc, kd⟩ := e
  rcases TraceStart.start_kind hp hX hg he hub hs with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, h, -⟩ | h | h <;> simp only at h <;> subst h <;> rfl
/-- **A loader lane makes no warp-collective `tcgen05` event.** -/
theorem noTc_ld (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g k : Nat} (hg : g < L.threads)
    {b : Bool} (hw : Role.ofWarp (Thread.warp L g) = .loader b) {e : Event}
    (he : X.get (g, k) = some e) : isTcColl e = false := by
  have hue := noUb_ev hub he
  rcases Thread.role_at hp hX htr he hue hw with ⟨s, hσ⟩ | ⟨d, hσ⟩
  · exact noTc_start hp hX hg he hue ⟨s, hσ⟩
  · cases hc : isTcColl e
    · rfl
    exfalso
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp only [isTcColl, reduceCtorEq] at hc
    rename_i tk
    exact TraceLoader.not_kind hp hX ⟨hw, d, hσ⟩ he rfl
      (by cases tk <;> simp [TraceLoader.QuietK]) (by intros; simp) (by intros; simp)
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins
namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
noncomputable section
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}
/-- Every static part of `F` has the full mask. -/
@[expose] def FullF (F : Nat × Nat → Nat → CollShape) : Prop := ∀ c n, (F c n).Full
/-- **Role `r`'s share of `WarpRec`**: a lane of a warp of role `r`, at a followed state, makes
its `n`-th warp collective with static part `F (cta, warp) n`. -/
@[expose] def WarpRole (p : Params) (L : Launch) (X : Execution) (r : Role)
    (F : Nat × Nat → Nat → CollShape) : Prop :=
  ∀ {g k : Nat} {e : Event} {d : (ctl p L g).D}, g < L.threads →
    Role.ofWarp (warp L g) = r → Frame.stateAt (ctl p L) X g k = some (some d) →
    X.get (g, k) = some e → isWarpColl e = true →
    kindShape e.kind = some (F (NextLag.wkey L g) (((X.tr g).take k).countP isWarpColl))
/-- **Collective `o` of pass `late` of CTA `c`'s scheduler scan**: per round the `down`, the five
`up` and the `total` shuffle, then the ballot and one or two shuffles from the chosen lane. -/
@[expose] def scanShape (p : Params) (c : Nat) (late : Bool) (o : Nat) : CollShape :=
  if o < 7 * (TraceScan.endR p c late + 1) then
    if o % 7 = 0 then .shfl .down 1 31
    else if o % 7 < 6 then .shfl .up (2 ^ (o % 7 - 1)) 0
    else .shfl .idx 31 31
  else if o = 7 * (TraceScan.endR p c late + 1) then .vote 4294967295
  else if o = 7 * (TraceScan.endR p c late + 1) + 1 ∧
      scmpi .eq .b (TraceScan.balv p c late (TraceScan.endR p c late)) 0 = false then
    .shfl .idx (truncBits 32 (addi (popc
      (TraceScan.balv p c late (TraceScan.endR p c late))) (-1))).toNat 31
  else .shfl .idx (truncBits 32 (popc
    (TraceScan.balv p c late (TraceScan.endR p c late)))).toNat 31
theorem scanShape_full (p : Params) (c : Nat) (late : Bool) (o : Nat) :
    (scanShape p c late o).Full := by
  unfold scanShape; split_ifs <;> trivial
/-- The startup's three shuffles, the scheduler's first pass, `x` ballots, then the second
pass. -/
@[expose] def passVF (p : Params) (c x n : Nat) : CollShape :=
  if n < 3 then .shfl .idx 0 31
  else if n - 3 < TraceScan.passLen p c false then scanShape p c false (n - 3)
  else if n - 3 - TraceScan.passLen p c false < x then .vote 4294967295
  else scanShape p c true (n - 3 - TraceScan.passLen p c false - x)
theorem passVF_full (p : Params) (c x n : Nat) : (passVF p c x n).Full := by
  unfold passVF; split_ifs
  · trivial
  · exact scanShape_full ..
  · rfl
  · exact scanShape_full ..
/-- A collective at offset `o` of a pass that starts after `n0` shuffles and `v0` ballots (and
the `x` ballots before the second pass). -/
theorem passVF_at (hp : Pre p L m) {c x : Nat} {late : Bool} {n0 v0 o : Nat}
    (hP : TraceScan.PassStart p c late n0 v0)
    (ho : late = false → o < TraceScan.passLen p c false) :
    passVF p c x (n0 + v0 + cond late x 0 + o) = scanShape p c late o := by
  cases late
  · obtain ⟨rfl, rfl⟩ := NextLag.pl_start1 hP
    have := ho rfl
    rw [Bool.cond_false, show 3 + 0 + 0 + o = o + 3 by omega]
    unfold passVF
    simp only [show ¬ o + 3 < 3 by omega, Nat.add_sub_cancel, this, ↓reduceIte]
  · have h2 := NextLag.pl_start2 hp hP
    rw [Bool.cond_true]
    unfold passVF
    simp only [show ¬ n0 + v0 + x + o < 3 by omega,
      show ¬ n0 + v0 + x + o - 3 < TraceScan.passLen p c false by omega,
      show ¬ n0 + v0 + x + o - 3 - TraceScan.passLen p c false < x by omega,
      show n0 + v0 + x + o - 3 - TraceScan.passLen p c false - x = o by omega, ↓reduceIte]
/-- A round's collective `j < 7`. -/
theorem scanShape_round (hp : Pre p L m) {c : Nat} {late : Bool} {r j : Nat}
    (hR : TraceScan.Reached p c late r) (hj : j < 7) :
    scanShape p c late (7 * r + j) =
      if j = 0 then .shfl .down 1 31 else if j < 6 then .shfl .up (2 ^ (j - 1)) 0
      else .shfl .idx 31 31 := by
  have hle := hR.le_end (TraceScan.end_endR hp (c := c) (late := late))
  unfold scanShape
  simp only [show 7 * r + j < 7 * (TraceScan.endR p c late + 1) by omega,
    show (7 * r + j) % 7 = j by omega, ↓reduceIte]
/-- A round's collective at its offset from the pass's start. -/
theorem passVF_round (hp : Pre p L m) {c x : Nat} {late : Bool} {n0 v0 r j : Nat}
    (hP : TraceScan.PassStart p c late n0 v0) (hR : TraceScan.Reached p c late r) (hj : j < 7) :
    passVF p c x (n0 + v0 + cond late x 0 + (7 * r + j)) =
      if j = 0 then .shfl .down 1 31 else if j < 6 then .shfl .up (2 ^ (j - 1)) 0
      else .shfl .idx 31 31 := by
  rw [passVF_at hp hP (fun h => by subst h; have := NextLag.pl_reached hp hR; omega),
    scanShape_round hp hR hj]
/-- A collective after a pass's rounds, when the pass votes. -/
theorem passVF_end (hp : Pre p L m) {c x : Nat} {late : Bool} {n0 v0 R i : Nat}
    (hP : TraceScan.PassStart p c late n0 v0) (hE : TraceScan.End p c late R)
    (hv : scmp .ge .s (TraceScan.gxv p c late R) (Epilogue.batchOf p late) = false)
    (hi : i ≤ TraceScan.selN (TraceScan.balv p c late R)) :
    passVF p c x (n0 + v0 + cond late x 0 + (7 * (R + 1) + i)) =
      scanShape p c late (7 * (R + 1) + i) := by
  refine passVF_at hp hP fun h => ?_
  subst h
  rw [NextLag.pl_vote hp hE hv]
  omega
theorem scanShape_vote (hp : Pre p L m) {c : Nat} {late : Bool} {R : Nat}
    (hE : TraceScan.End p c late R) : scanShape p c late (7 * (R + 1) + 0) = .vote 4294967295 := by
  obtain rfl := (TraceScan.endR_eq hp hE).symm
  unfold scanShape
  simp
theorem scanShape_pre (hp : Pre p L m) {c : Nat} {late : Bool} {R : Nat}
    (hE : TraceScan.End p c late R)
    (hb : scmpi .eq .b (TraceScan.balv p c late R) 0 = false) :
    scanShape p c late (7 * (R + 1) + 1) = .shfl .idx (truncBits 32 (addi (popc
      (TraceScan.balv p c late R)) (-1))).toNat 31 := by
  obtain rfl := (TraceScan.endR_eq hp hE).symm
  unfold scanShape
  simp [hb]
theorem scanShape_tiles (hp : Pre p L m) {c : Nat} {late : Bool} {R : Nat}
    (hE : TraceScan.End p c late R) :
    scanShape p c late (7 * (R + 1) + TraceScan.selN (TraceScan.balv p c late R)) =
      .shfl .idx (truncBits 32 (popc (TraceScan.balv p c late R))).toNat 31 := by
  obtain rfl := (TraceScan.endR_eq hp hE).symm
  unfold scanShape
  generalize TraceScan.balv p c late (TraceScan.endR p c late) = b
  generalize TraceScan.endR p c late = R
  have h1 := (TraceScan.selN_pos b).1
  unfold TraceScan.selN
  by_cases hb : scmpi .eq .b b 0 = true
  · simp [hb]
  · simp [hb]
/-- **A warp collective of a scan site** of a state holding the reference values (`Fits`, the
scheduler scan of every role) has the static part `passVF` of its counts, `x` ballots between
the passes. -/
theorem scan_site (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv x : Nat} {e : Event}
    (hF : TraceScan.Fits p L g d ns nv) (hev : Epilogue.Ev p L g d e)
    (hc : isWarpColl e = true) :
    kindShape e.kind = some (passVF p (g / L.block) x
      (ns + nv + cond (TraceScan.Corr.eLate d.site) x 0)) := by
  obtain ⟨pc, kd⟩ := e
  cases hs : d.site <;> simp only [Epilogue.Ev, hs] at hev <;>
    simp only [TraceScan.Fits, hs] at hF <;> simp only [TraceScan.Corr.eLate]
  case down k' =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨recv, ok, rfl⟩ := hev
    rw [h1, h2, show n0 + 7 * r + v0 + cond k'.late x 0 =
      n0 + v0 + cond k'.late x 0 + (7 * r + 0) by omega,
      passVF_round hp hP hR.1 (by omega)]
    rfl
  case up k' j =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨recv, ok, rfl⟩ := hev
    rw [h1, h2, show n0 + 7 * r + 1 + j.val + v0 + cond k'.late x 0 =
      n0 + v0 + cond k'.late x 0 + (7 * r + (1 + j.val)) by omega,
      passVF_round hp hP hR.1 (by omega)]
    simp only [show 1 + j.val ≠ 0 by omega, show 1 + j.val < 6 by omega, ↓reduceIte,
      show 1 + j.val - 1 = j.val by omega]
    rfl
  case total k' =>
    obtain ⟨r, n0, v0, hP, hR, h1, h2, -⟩ := hF
    obtain ⟨recv, ok, rfl⟩ := hev
    rw [h1, h2, show n0 + 7 * r + 6 + v0 + cond k'.late x 0 =
      n0 + v0 + cond k'.late x 0 + (7 * r + 6) by omega,
      passVF_round hp hP hR.1 (by omega)]
    rfl
  case vote late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -⟩ := hF
    obtain ⟨b, rfl⟩ := hev
    rw [h1, h2, show n0 + 7 * (R + 1) + v0 + cond late x 0 =
      n0 + v0 + cond late x 0 + (7 * (R + 1) + 0) by omega,
      passVF_end hp hP hE.1 hE.2.2.2.2 (by omega), scanShape_vote hp hE.1]
    rfl
  case pre late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, hb⟩ := hF
    obtain ⟨recv, ok, rfl⟩ := hev
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at hb ⊢
    have hs1 := (TraceScan.selN_pos (TraceScan.balv p (g / L.block) late R)).1
    rw [h1, h2, show n0 + 7 * (R + 1) + (v0 + 1) + cond late x 0 =
      n0 + v0 + cond late x 0 + (7 * (R + 1) + 1) by omega,
      passVF_end hp hP hE.1 hE.2.2.2.2 hs1, scanShape_pre hp hE.1 hb]
    rfl
  case tiles late =>
    obtain ⟨R, n0, v0, hP, hE, h1, h2, -, hB, -⟩ := hF
    obtain ⟨recv, ok, rfl⟩ := hev
    have hbal := hB.unique (TraceScan.balOf_balv _)
    rw [hbal] at h1 ⊢
    have hs1 := (TraceScan.selN_pos (TraceScan.balv p (g / L.block) late R)).1
    rw [h1, h2, show n0 + 7 * (R + 1) + (TraceScan.selN (TraceScan.balv p (g / L.block) late R)
      - 1) + (v0 + 1) + cond late x 0 = n0 + v0 + cond late x 0 +
        (7 * (R + 1) + TraceScan.selN (TraceScan.balv p (g / L.block) late R)) by omega,
      passVF_end hp hP hE.1 hE.2.2.2.2 le_rfl, scanShape_tiles hp hE.1]
    rfl
  all_goals (exfalso; cases kd <;> simp_all [isWarpColl, Epilogue.isStore])
end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins
namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
noncomputable section
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}
/-- A full-mask election. -/
@[expose] def isElF (e : Event) : Bool :=
  match e.kind with
  | .elect m _ _ => m == 2 ^ 32 - 1
  | _ => false
/-- An event that is no warp barrier and, if an election, a full-mask one. -/
@[expose] def okM (e : Event) : Bool :=
  match e.kind with
  | .elect m _ _ => m == 2 ^ 32 - 1
  | .warpBar .. => false
  | _ => true
/-- An event at a startup state of a warp other than warp 0 is a shuffle, the barrier fence or
the barrier. -/
theorem start_kind0 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g k : Nat} (hg : g < L.threads) (hw0 : warp L g ≠ 0) {s : Startup.D}
    {e : Event} (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s)))
    (he : X.get (g, k) = some e) :
    okM e = true ∧ isElF e = false ∧ isWarpColl e = Execution.isShfl e := by
  have hnu := Time.noUb_get hub he
  have hE := start_ev hp hX he hnu hσ
  have hx := inl_exit (R := roleCtl p L) hσ
  have hei := NextLag.no_ei hp hX hg hw0 hσ
  obtain ⟨pc, kd⟩ := e
  obtain ⟨site, x1, x2, x3⟩ := s
  cases site with
  | sh j =>
    rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
      first | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; exact ⟨rfl, rfl, rfl⟩) | omega
  | elect j => cases hei
  | init n => cases hei
  | fence => have h : kd = .fenceMbarInit := hE; subst h; exact ⟨rfl, rfl, rfl⟩
  | bar => have h : kd = .bar 0 none .sync := hE; subst h; exact ⟨rfl, rfl, rfl⟩
  | enter r => simp [exit] at hx
end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins
namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.NextLag PTX.Kernels.TmlFa4Fwd.Proof.Time
noncomputable section
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}
section GroupEpi
/-- The site of collective `o` of pass `late` of CTA `c`'s scheduler scan. -/
@[expose] def ge_scanSite (p : Params) (c : Nat) (late : Bool) (o : Nat) : Epilogue.Site :=
  if o < 7 * (TraceScan.endR p c late + 1) then
    if o % 7 = 0 then .down (ge_scan late (o / 7))
    else if h : o % 7 < 6 then .up (ge_scan late (o / 7)) ⟨o % 7 - 1, by omega⟩
    else .total (ge_scan late (o / 7))
  else if o = 7 * (TraceScan.endR p c late + 1) then .vote late
  else if o = 7 * (TraceScan.endR p c late + 1) + 1 ∧
      Arith32.scmpi .eq .b (TraceScan.balv p c late (TraceScan.endR p c late)) 0 = false then
    .pre late
  else .tiles late
where
  /-- The scan of round `r` of pass `late`. -/
  ge_scan (late : Bool) (r : Nat) : Epilogue.Scan :=
    if r = 0 then (if late then .second else .first) else (if late then .loop2 else .loop)
/-- A shuffle or ballot instruction whose template is a warp collective or undefined
behaviour. -/
@[expose] def ge_collIns (ins : Instr) : Bool :=
  match ins.op with
  | .warp w => match w.rule, w.kind, w.dsts, w.srcs, w.mask with
    | some .threadShfl, .shfl _, some _ :: _, [_, _, _], some _ => true
    | some .threadVote, .vote .ballot _, [some _], [.reg _], some _ => true
    | _, _, _, _, _ => false
  | _ => false
end GroupEpi
end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins
namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Time
noncomputable section
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}
theorem gm_passLen_le (hp : Pre p L m) (c : Nat) (late : Bool) :
    TraceScan.passLen p c late ≤ 7 * p.batch + 10 := by
  have hE := TraceScan.end_endFrom (c := c) (late := late) hp (p.batch + 1) 0
    (fun _ h => absurd h (Nat.not_lt_zero _)) (by omega)
  have h1 := TraceScan.reached_le hp hE.1
  have h2 := TraceScan.selN_pos (TraceScan.balv p c late (TraceScan.endR p c late))
  unfold TraceScan.passLen TraceScan.endR at *
  split <;> omega
end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins
namespace PTX.Kernels.TmlFa4Fwd.Proof.CollPins
open PTX PTX.V5 PTX.V5.Core PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.NextLag PTX.Kernels.TmlFa4Fwd.Proof.Time
noncomputable section
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}
section GroupMmaRest
/-- An `elect.sync` over the full warp into a predicate. -/
@[expose] def wm_isElect : Instr → Bool
  | ⟨_, .warp ⟨.elect, none, [_, some _], [], some (.imm x)⟩⟩ => x == -1
  | _ => false
end GroupMmaRest
end
end PTX.Kernels.TmlFa4Fwd.Proof.CollPins
