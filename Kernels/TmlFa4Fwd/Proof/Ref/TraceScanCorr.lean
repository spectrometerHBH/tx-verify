-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.Correction
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorrSite
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5
import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart

public section

/-! # The correction warps along the scheduler's closed forms (`Ref/TraceScanCorr.lean`)

The correction warps (8-11) run the output warp's scheduler scan (`Correction.SchedD` mirrors
`Epilogue.D`). `Corr.toE` reads a correction control state as the output warp's (`siteE`: the
tile's rounds play the output warp's writeback), so `TraceScan.Fits`/`Expect` and the output
warp's steps apply (`succ_commD`). On top, `CFits` counts the rescale rounds' ballots (two per
round, data predicates) and the CTA-barrier events:

* `corrColl` / `corrTotal`: the startup's three shuffles, the first pass, `2 * nR` ballots
  (`nR`: the rescale rounds, from the reference blocks `refBlocks`), the second pass if the first
  picks; `corrColl_warp`, `corrColl_start`, `three_le_corrTotal`;
* `cinv` (by `Thread.lift`), and **`roleLedger`**, **`keepsAtR`** (with `InputWordsK`),
  `shflOperand`, **`barRow`** (`corrBar`), **`pollRow`** (`corrPar`), **`pollOrd`**;
* the tile link: **`corr_blocks`** (`refBlocks = W t.n`), `corr_rounds` (`nR = t.n - 1`) and
  **`wr_tile`** (a correction lane that writes has a tile). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScan
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section

namespace Corr

/-! ## The correction scan as the output warp's -/

/-- The output-warp site a correction site plays in the scan. -/
@[expose] def siteE : Correction.Site → Epilogue.Site
  | .setmax | .bar1 | .arr _ => .start
  | .word k => .word k
  | .down k => .down k
  | .up k j => .up k j
  | .total k => .total k
  | .vote l => .vote l
  | .pre l => .pre l
  | .tiles l => .tiles l
  | .q0 => .q0
  | .q1 => .q1
  | .wend l | .barEnd l | .exit l => .exit l
  | _ => .ready 0

/-- The output-warp state of a correction data state: its scan words. -/
@[expose] def toEd (d : Correction.D) : Epilogue.D :=
  { site := siteE d.site, w := d.v.sc.w, dn := d.v.sc.dn, tl := d.v.sc.tl, u1 := d.v.sc.u1,
    u2 := d.v.sc.u2, u4 := d.v.sc.u4, u8 := d.v.sc.u8, u16 := d.v.sc.u16, tot := d.v.sc.tot,
    grp := d.v.sc.grp, acc := d.v.sc.acc, gx := d.v.sc.gx, cur := d.v.sc.cur,
    bal := d.v.sc.bal, pv := d.v.sc.pv, nt := d.v.sc.nt, c0 := d.v.sc.c0, c1 := d.v.sc.c1 }

/-- The output-warp state of a correction control state. -/
@[expose] def toE (d : Correction.Control.D) : Epilogue.D :=
  { site := siteE d.site, w := d.v.sc.w, dn := d.v.sc.dn, tl := d.v.sc.tl, u1 := d.v.sc.u1,
    u2 := d.v.sc.u2, u4 := d.v.sc.u4, u8 := d.v.sc.u8, u16 := d.v.sc.u16, tot := d.v.sc.tot,
    grp := d.v.sc.grp, acc := d.v.sc.acc, gx := d.v.sc.gx, cur := d.v.sc.cur,
    bal := d.v.sc.bal, pv := d.v.sc.pv, nt := d.v.sc.nt, c0 := d.v.sc.c0, c1 := d.v.sc.c1 }

theorem toE_erase (d : Correction.D) : toE (Correction.Control.erase d) = toEd d := rfl

theorem toE_scheduler (d : Correction.Control.D) : toEd d.scheduler = toE d := rfl

@[simp] theorem erase_site (d : Correction.D) : (Correction.Control.erase d).site = d.site := rfl

@[simp] theorem scheduler_site (d : Correction.Control.D) : d.scheduler.site = d.site := rfl

variable {p : Params} {L : Launch} {g : Nat}

theorem toEd_ite {c : Bool} {a b : Correction.D} :
    toEd (Correction.D.ite c a b) = if c = true then toEd a else toEd b := by
  cases c <;> rfl

theorem toEd_scanExit (late : Bool) (d : Correction.D) (gx cur : BitVec 64) :
    toEd (Correction.scanExit p late d gx cur) = Epilogue.scanExit p late (toEd d) gx cur := by
  unfold Correction.scanExit Epilogue.scanExit
  rw [toEd_ite]
  cases late <;> rfl

theorem toEd_loopHead (hcta : Correction.ctaW L g = Epilogue.ctaW L g) (late : Bool)
    (d : Correction.D) (grp acc : BitVec 64) :
    toEd (Correction.loopHead p L g late d grp acc) =
      Epilogue.loopHead p L g late (toEd d) grp acc := by
  unfold Correction.loopHead Epilogue.loopHead
  rw [toEd_ite, toEd_ite, toEd_scanExit, hcta]
  cases late <;> rfl

theorem toEd_afterTotal (hcta : Correction.ctaW L g = Epilogue.ctaW L g) (k : Epilogue.Scan)
    (d : Correction.D) (x : BitVec 64) :
    toEd (Correction.afterTotal p L g k d x) = Epilogue.afterTotal p L g k (toEd d) x := by
  unfold Correction.afterTotal Epilogue.afterTotal
  cases k <;> simp only [toEd_ite, toEd_scanExit, toEd_loopHead hcta, hcta] <;> rfl

theorem word32_map (v : Value) (f : BitVec 64 → Correction.D) :
    (Correction.word32 v f).map (Option.map toEd) = Epilogue.word32 v (fun x => toEd (f x)) := by
  by_cases h : ∃ x, v = .bits 32 x
  · obtain ⟨x, rfl⟩ := h; rfl
  · have h1 : Correction.word32 v f = some none := by
      unfold Correction.word32; split
      · exact absurd ⟨_, rfl⟩ h
      · rfl
    have h2 : Epilogue.word32 v (fun x => toEd (f x)) = some none := by
      unfold Epilogue.word32; split
      · exact absurd ⟨_, rfl⟩ h
      · rfl
    rw [h1, h2]; rfl

/-- The scan sites, where the correction lane steps as the output warp. -/
@[expose] def ScanSite : Correction.Site → Prop
  | .arr 1 | .word _ | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .q0 | .q1 => True
  | .tiles l => l = true
  | _ => False

theorem succ_map {d : Correction.Control.D} {e : Event}
    (h : ∀ st, d.site ≠ .rscale st) (h2 : ∀ st, d.site ≠ .fsum st)
    (h3 : ∀ st, d.site ≠ .fmax st) (h4 : ∀ st c, d.site ≠ .rld st c)
    (h5 : ∀ st j, d.site ≠ .fld st j) (h6 : d.site ≠ .fdone 1 1) (h7 : d.site ≠ .lse 0) :
    Correction.Control.succ p L g d e =
      (Correction.succ p L g d.scheduler e).map (Option.map Correction.Control.erase) := by
  rcases d with ⟨site, v, k⟩
  simp only at h h2 h3 h4 h5 h6 h7
  cases site <;> simp only [Correction.Control.succ]
  all_goals first
    | exact absurd rfl (h _)
    | exact absurd rfl (h2 _)
    | exact absurd rfl (h3 _)
    | exact absurd rfl (h4 _ _)
    | exact absurd rfl (h5 _ _)

theorem cta_eq {m : Mem0} (hp : Pre p L m) (hg : g < L.threads) :
    Correction.ctaW L g = Epilogue.ctaW L g := by
  have := hp.cluster.2.2
  simp only [Correction.ctaW, Epilogue.ctaW, Launch.oneDim_ctaidOf this, Dim3.get]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  have hdiv : g / L.block < 2 ^ 32 := by
    have hgr := hp.grid
    have hbl := hp.block
    have hth : g < L.grid * L.block := hg
    have : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
    omega
  simp only [Nat.mod_eq_of_lt (by omega : g / L.block < 2 ^ 64), Nat.mod_eq_of_lt hdiv]

/-- **At a scan site the correction lane steps as the output warp.** -/
theorem succ_commD (hcta : Correction.ctaW L g = Epilogue.ctaW L g)
    {d : Correction.D} {e : Event} (hs : ScanSite d.site) :
    Epilogue.succ p L g (toEd d) e = (Correction.succ p L g d e).map (Option.map toEd) := by
  rcases d with ⟨site, v, k⟩
  obtain ⟨pc, kd⟩ := e
  cases site <;> simp only [ScanSite] at hs
  case arr j =>
    fin_cases j
    · exact hs.elim
    simp only [Correction.succ, Epilogue.succ, Option.map]
    unfold Correction.passStart
    rw [toEd_ite]
    rfl
  all_goals (cases kd <;> simp only [Correction.succ, Epilogue.succ, toEd, siteE,
    Option.map_none, Option.map_some])
  all_goals (try (rename_i bs; cases rebuild 3 bs <;> simp only [Option.map_none]))
  all_goals first
    | (rw [word32_map]; rfl)
    | (rw [word32_map]; congr 1; funext x; rename_i j _ _ _ _ _ _; fin_cases j <;> rfl)
    | (rw [word32_map]; congr 1; funext x; rw [toEd_afterTotal hcta]; rfl)
    | (simp only [Correction.D.ite, Correction.scAt]; split <;> rfl)
    | (subst hs; rename_i rv _; by_cases h : ∃ x, rv = .bits 32 x
       · obtain ⟨x, rfl⟩ := h; rfl
       · split
         · exact absurd ⟨_, rfl⟩ h
         · split
           · exact absurd ⟨_, rfl⟩ h
           · rfl)


/-! ## The closed-form schedule -/

section Defs
variable (p : Params) (L : Launch)

/-- The first pass's reference choice of CTA `c`. -/
abbrev endR1 (c : Nat) : Nat := endR p c false
abbrev bal1 (c : Nat) : BitVec 64 := balv p c false (endR1 p c)
abbrev chosen1 (c : Nat) : BitVec 64 := chosenV p c false (endR1 p c) (bal1 p c)

/-- The correction warp's scheduler words at the chosen request. -/
@[expose] def schedRef (c : Nat) : Correction.SchedD :=
  { tot := T p false (endR1 p c), gx := gxv p c false (endR1 p c),
    cur := curv p c false (endR1 p c), bal := bal1 p c, pv := pvv p false (endR1 p c) (bal1 p c),
    nt := ntv p false (endR1 p c) (bal1 p c), c0 := qv p (chosen1 p c),
    c1 := qv p (addi (chosen1 p c) 1) }

/-- The used-K length word of request `i`. -/
@[expose] def ukv (i : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (p.kLength (r32 i).toNat)

/-- The correction warp's words at the chosen tile. -/
@[expose] def vRef (c : Nat) : Correction.V := { sc := schedRef p c, ukw := ukv p (chosen1 p c) }

/-- **The tile's K/V blocks** as the correction warp computes them (a 32-bit word). -/
@[expose] def refBlocks (g : Nat) : BitVec 64 := Correction.blocks p L g (vRef p (g / L.block))

/-- **The rescale rounds**: all blocks but the last, none with fewer than two blocks. -/
@[expose] def nR (g : Nat) : Nat :=
  if scmpi .lt .s (refBlocks p L g) 2 then 0 else (refBlocks p L g).toNat - 1

/-- The ballots before pass `late`'s collectives. -/
@[expose] def vo (g : Nat) (late : Bool) : Nat := if late then 2 * nR p L g else 0

/-- **The correction warps' collective schedule**: the startup's three shuffles, the first pass,
the rescale rounds' two ballots each (predicates `pr`: data), and the second pass. -/
@[expose] def corrColl (pr : Nat → Nat → Bool) (g n : Nat) : Coll :=
  let c := g / L.block
  let n1 := 3 + passLen p c false
  if n < 3 then .shfl (Thread.vOf L g n)
  else if n < n1 then passColl p c false (laneOf L g) (n - 3)
  else if n - n1 < 2 * nR p L g then .vote (pr g n)
  else passColl p c true (laneOf L g) (n - n1 - 2 * nR p L g)

/-- The correction lane's collectives before its exit. -/
@[expose] def corrTotal (g : Nat) : Nat :=
  3 + passLen p (g / L.block) false +
    if picks p (g / L.block) then 2 * nR p L g + passLen p (g / L.block) true else 0

end Defs

theorem refBlocks_cta {g h : Nat} (hc : g / L.block = h / L.block) :
    refBlocks p L g = refBlocks p L h := by
  simp only [refBlocks, Correction.blocks, Correction.rowOff, Correction.coords,
    Correction.ctaW, hc]

theorem nR_cta {g h : Nat} (hc : g / L.block = h / L.block) : nR p L g = nR p L h := by
  simp only [nR, refBlocks_cta hc]

theorem corrColl_warp {pr : Nat → Nat → Bool} {g h : Nat} (hw : SameWarp L g h) :
    corrTotal p L g = corrTotal p L h ∧
      ∀ n, (corrColl p L pr g n).isShfl = (corrColl p L pr h n).isShfl := by
  have hc : g / L.block = h / L.block := hw.1.2.2
  refine ⟨by simp only [corrTotal, hc, nR_cta hc], fun n => ?_⟩
  unfold corrColl
  dsimp only
  rw [hc, nR_cta hc]
  split_ifs
  · simp only [Coll.isShfl]
  · exact passColl_isShfl _ _ _ _
  · simp only [Coll.isShfl]
  · exact passColl_isShfl _ _ _ _

theorem corrColl_start {pr : Nat → Nat → Bool} {j : Nat} (hj : j < 3) :
    corrColl p L pr g j = .shfl (Thread.vOf L g j) := by
  simp [corrColl, hj]

theorem three_le_corrTotal : 3 ≤ corrTotal p L g := by unfold corrTotal; omega

/-- **The collective at a pass position** of a correction lane of CTA `c`. -/
theorem corrColl_pass {m : Mem0} {c : Nat} {late : Bool} {pr : Nat → Nat → Bool}
    (hp : Pre p L m) {n0 v0 h o : Nat} (hP : PassStart p c late n0 v0)
    (hc : h / L.block = c) (ho : o < passLen p c late) :
    n0 + v0 + vo p L h late + o < corrTotal p L h ∧
      corrColl p L pr h (n0 + v0 + vo p L h late + o) = passColl p c late (laneOf L h) o := by
  obtain ⟨h1, h2⟩ := passStart_pos hp hP
  subst hc
  cases late
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
    simp only [vo, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    refine ⟨by unfold corrTotal; omega, ?_⟩
    unfold corrColl
    dsimp only
    split_ifs <;> first | omega | (congr 1; omega)
  · simp only [↓reduceIte] at h1
    simp only [vo, ↓reduceIte]
    have hk := h2 rfl
    refine ⟨by unfold corrTotal; simp only [hk, ↓reduceIte]; omega, ?_⟩
    have e1 : n0 + v0 + 2 * nR p L h + o - (3 + passLen p (h / L.block) false) -
        2 * nR p L h = o := by omega
    have e2 : ¬ n0 + v0 + 2 * nR p L h + o < 3 := by omega
    have e3 : ¬ n0 + v0 + 2 * nR p L h + o < 3 + passLen p (h / L.block) false := by omega
    have e4 : ¬ n0 + v0 + 2 * nR p L h + o - (3 + passLen p (h / L.block) false) <
        2 * nR p L h := by omega
    unfold corrColl
    dsimp only
    simp only [e2, e3, e4, ↓reduceIte, e1]

/-- The ballot of rescale round `r`'s stage `st` (after the first pass). -/
theorem corrColl_rvote {pr : Nat → Nat → Bool} {i : Nat} (hi : i < 2 * nR p L g) :
    3 + passLen p (g / L.block) false + i < 3 + passLen p (g / L.block) false + 2 * nR p L g ∧
      corrColl p L pr g (3 + passLen p (g / L.block) false + i) =
        .vote (pr g (3 + passLen p (g / L.block) false + i)) := by
  refine ⟨by omega, ?_⟩
  unfold corrColl
  dsimp only
  split_ifs <;> first | omega | rfl


/-! ## The reference values of a correction state -/

/-- The pass a scan or end site belongs to. -/
@[expose] def lateOf : Correction.Site → Bool
  | .word k | .down k | .up k _ | .total k => Correction.scanLate k
  | .vote l | .pre l | .tiles l | .wend l | .barEnd l | .exit l => l
  | _ => false

/-- The rescale-round sites. -/
@[expose] def IsRound : Correction.Site → Bool
  | .rbar _ | .rscale _ | .rvote _ | .rld _ _ | .rldw _ _ | .rst _ _ | .rwait _ | .rarr _ _ =>
    true
  | _ => false

/-- The final sites (after the rescale rounds, before the second pass). -/
@[expose] def IsPost : Correction.Site → Bool
  | .farr0 | .fbar _ | .fsum _ | .fmax _ | .farr _ | .fw _ _ | .fld _ _ | .fwl _ _
  | .fst _ _ _ | .fence _ | .fdone _ _ | .lse _ => true
  | _ => false

/-- The sites between the tile's reads and the rounds. -/
@[expose] def IsPre : Correction.Site → Bool
  | .nb _ | .free => true
  | _ => false

/-- The ballots of a rescale round before a site's event. -/
@[expose] def phV : Correction.Site → Nat
  | .rbar st | .rscale st | .rvote st => st.val
  | .rld st _ | .rldw st _ | .rst st _ | .rwait st | .rarr st _ => st.val + 1
  | _ => 0

/-- The CTA-barrier events before a site's event, past the rounds' and the base. -/
@[expose] def baseB : Correction.Site → Nat
  | .setmax | .bar1 => 1
  | .arr _ | .q0 | .q1 | .uk => 2
  | .word k | .down k | .up k _ | .total k => if Correction.scanLate k then 6 else 2
  | .vote l | .pre l | .tiles l | .wend l | .barEnd l => if l then 6 else 2
  | .exit l => if l then 7 else 3
  | .nb k => 2 + k.val
  | .free => 3
  | .rbar st => 4 + st.val
  | .rscale st | .rvote st | .rld st _ | .rldw st _ | .rst st _ | .rwait st | .rarr st _ =>
    5 + st.val
  | .farr0 => 4
  | .fbar st => 4 + st.val
  | .fsum st | .fmax st | .farr st | .fw st _ | .fld st _ | .fwl st _ | .fst st _ _
  | .fence st | .fdone st _ => 5 + st.val
  | .lse _ => 6

section
variable (p : Params) (L : Launch) (g : Nat)

/-- The state's blocks are the reference blocks. -/
@[expose] def Blk (d : Correction.Control.D) : Prop :=
  Correction.blocks p L g d.v.scheduler = refBlocks p L g

/-- Round `r` of the rescale loop: its trip counter. -/
@[expose] def RoundAt (r : Nat) (d : Correction.Control.D) : Prop :=
  scmpi .lt .s (refBlocks p L g) 2 = false ∧ r + 2 ≤ (refBlocks p L g).toNat ∧
    d.v.trip = W (2 ^ 32 - (refBlocks p L g).toNat + r)

/-- What a site knows of its round `r` and the tile's blocks. -/
@[expose] def Side (d : Correction.Control.D) (r : Nat) : Prop :=
  if IsRound d.site then Blk p L g d ∧ RoundAt p L g r d
  else if IsPost d.site then Blk p L g d ∧ r = nR p L g
  else if IsPre d.site then Blk p L g d ∧ r = 0
  else r = if lateOf d.site then nR p L g else 0

/-- **The reference values at a correction state**: the output warp's (`Fits`) at `toE d`,
with the rescale rounds' ballots `2 r` and barrier events on top. -/
@[expose] def CFits (d : Correction.Control.D) (ns nv nb : Nat) : Prop :=
  ∃ r nv', Fits p L g (toE d) ns nv' ∧ Side p L g d r ∧ nv = nv' + 2 * r + phV d.site ∧
    nb = baseB d.site + 2 * r

end


/-- The shuffle sites, ballot sites and CTA-barrier sites of the correction machine. -/
@[expose] def cshfl : Correction.Site → Bool
  | .down _ | .up _ _ | .total _ | .pre _ | .tiles _ => true
  | _ => false
@[expose] def cvt : Correction.Site → Bool
  | .vote _ | .rvote _ => true
  | _ => false
@[expose] def cbr : Correction.Site → Bool
  | .bar1 | .nb _ | .rbar _ | .fbar _ | .barEnd _ => true
  | _ => false

/-- The barrier event an event adds. -/
abbrev bb (e : Event) : Nat := if Iface.isBarEv e then 1 else 0

variable {p : Params} {L : Launch} {g : Nat}

/-- A correction event is a shuffle, ballot or CTA-barrier event at the sites of each. -/
theorem cev_counts {d : Correction.Control.D} {e : Event} (hev : Correction.Control.Ev p L g d e)
    (hub : ∀ f, e.kind ≠ .ub f) :
    sh e = (if cshfl d.site then 1 else 0) ∧ vt e = (if cvt d.site then 1 else 0) ∧
      bb e = (if cbr d.site then 1 else 0) := by
  obtain ⟨pc, kind⟩ := e
  rcases d with ⟨site, v, k⟩
  cases site <;> simp only [Correction.Control.Ev, Correction.Control.D.scheduler,
    Correction.Ev, Correction.rdOrUb] at hev <;>
    simp only [cshfl, cvt, cbr, Bool.false_eq_true, ↓reduceIte]
  all_goals (try casesm* _ ∨ _, Exists _); all_goals (try subst_vars)
  all_goals first
    | exact absurd rfl (hub _)
    | exact ⟨rfl, rfl, rfl⟩


/-- The class of a site off the rounds and the final stage, of pass `l` and barrier base `b`. -/
@[expose] def ScanCls (l : Bool) (b : Nat) (s : Correction.Site) : Prop :=
  lateOf s = l ∧ baseB s = b ∧ IsRound s = false ∧ IsPost s = false ∧ IsPre s = false ∧
    phV s = 0

theorem scanCls_ite {c : Bool} {a b : Correction.D} {l : Bool} {n : Nat}
    (ha : ScanCls l n a.site) (hb : ScanCls l n b.site) :
    ScanCls l n (Correction.D.ite c a b).site := by
  cases c <;> assumption

theorem scanCls_scanExit {late : Bool} {d : Correction.D} {gx cur : BitVec 64}
    (h : ScanCls late (if late then 6 else 2) (.wend late)) :
    ScanCls late (if late then 6 else 2) (Correction.scanExit p late d gx cur).site := by
  unfold Correction.scanExit
  refine scanCls_ite h ?_
  cases late <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem scanCls_wend (late : Bool) : ScanCls late (if late then 6 else 2) (.wend late) := by
  cases late <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem scanCls_loopHead {late : Bool} {d : Correction.D} {grp acc : BitVec 64} :
    ScanCls late (if late then 6 else 2) (Correction.loopHead p L g late d grp acc).site := by
  unfold Correction.loopHead
  refine scanCls_ite (scanCls_scanExit (scanCls_wend late)) (scanCls_ite ?_ ?_) <;>
    cases late <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem scanCls_afterTotal {k : Epilogue.Scan} {d : Correction.D} {x : BitVec 64} :
    ScanCls (Correction.scanLate k) (if Correction.scanLate k then 6 else 2)
      (Correction.afterTotal p L g k d x).site := by
  unfold Correction.afterTotal
  cases k
  · exact scanCls_ite (scanCls_scanExit (scanCls_wend _)) scanCls_loopHead
  · exact scanCls_ite scanCls_loopHead (scanCls_scanExit (scanCls_wend _))
  · exact scanCls_ite (scanCls_scanExit (scanCls_wend _)) scanCls_loopHead
  · exact scanCls_ite scanCls_loopHead (scanCls_scanExit (scanCls_wend _))

theorem scanCls_passStart {late : Bool} {d : Correction.D} :
    ScanCls late (if late then 6 else 2) (Correction.passStart p L g late d).site := by
  unfold Correction.passStart
  refine scanCls_ite ?_ ?_ <;> cases late <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A scan step stays in its pass** (with its barrier base, off the rounds). -/
theorem scan_next {d x : Correction.D} {e : Event} (hs : ScanSite d.site)
    (h : Correction.succ p L g d e = some (some x)) :
    ScanCls (lateOf d.site) (baseB d.site) x.site := by
  rcases d with ⟨site, v, k⟩
  obtain ⟨pc, kd⟩ := e
  cases site <;> simp only [ScanSite] at hs
  case arr j =>
    fin_cases j
    · exact hs.elim
    simp only [Correction.succ, Option.some.injEq] at h
    subst h
    exact scanCls_passStart (late := false)
  all_goals (try (cases ‹Bool›))
  all_goals (try (exfalso; simp only [reduceCtorEq] at hs; done))
  all_goals (cases kd <;> simp only [Correction.succ, reduceCtorEq] at h)
  all_goals (repeat' (first | (split at h) | (unfold Correction.word32 at h)))
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals (try subst h)
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | exact scanCls_afterTotal
    | (refine scanCls_ite ?_ ?_ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | (exfalso; simp_all)


/-! ## What the scan's events return -/

/-- The output-warp event table at the scan's sites. -/
@[expose] def EvE (p : Params) (L : Launch) (g : Nat) (d : Epilogue.D) (e : Event) : Prop :=
  match d.site with
  | .word _ | .q0 | .q1 | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _ =>
    Epilogue.Ev p L g d e
  | _ => True

/-- The pass of an output-warp scan site. -/
@[expose] def eLate : Epilogue.Site → Bool
  | .word k | .down k | .up k _ | .total k => k.late
  | .vote l | .pre l | .tiles l => l
  | _ => false

section Expect
variable {m : Mem0} {X : Execution} {S : CollSched L} {ns nv : Nat} {pr : Nat → Nat → Bool}

theorem vo_cta {h : Nat} (hc : h / L.block = g / L.block) (late : Bool) :
    vo p L h late = vo p L g late := by
  simp only [vo, nR_cta hc]

/-- The collectives of a scan round's steps (pass `late`, after its ballots). -/
theorem ccolls_round (hp : Pre p L m) {n0 v0 r j : Nat} {late : Bool}
    (hP : PassStart p (g / L.block) late n0 v0) (hR : Reached p (g / L.block) late r)
    (hj : j < 7) :
    ∀ h, h / L.block = g / L.block → n0 + v0 + vo p L g late + (7 * r + j) < corrTotal p L h ∧
      corrColl p L pr h (n0 + v0 + vo p L g late + (7 * r + j)) =
        roundColl p late r j (laneOf L h) := by
  intro h hc
  obtain ⟨h1, h2⟩ := passColl_round (l := laneOf L h) hp hR hj
  obtain ⟨h3, h4⟩ := corrColl_pass (pr := pr) hp hP hc h1
  rw [vo_cta hc] at h3 h4
  exact ⟨h3, h4.trans h2⟩

/-- The collective at a pass position, for the lanes of `g`'s CTA. -/
theorem ccoll_pass (hp : Pre p L m) {n0 v0 o : Nat} {late : Bool}
    (hP : PassStart p (g / L.block) late n0 v0) (ho : o < passLen p (g / L.block) late) :
    ∀ h, h / L.block = g / L.block → n0 + v0 + vo p L g late + o < corrTotal p L h ∧
      corrColl p L pr h (n0 + v0 + vo p L g late + o) =
        passColl p (g / L.block) late (laneOf L h) o := by
  intro h hc
  obtain ⟨h3, h4⟩ := corrColl_pass (pr := pr) hp hP hc ho
  rw [vo_cta hc] at h3 h4
  exact ⟨h3, h4⟩

/-- **What a correction lane's scan event returns is what the reference says**, from the
schedule and the launch words. -/
theorem cexpect (hp : Pre p L m) (hI : InputWords p X)
    (hS : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hg : g < L.threads) (hepi : Role.ofWarp (Thread.warp L g) = .correction) {k : Nat}
    {d : Epilogue.D}
    {e : Event} (he : X.get (g, k) = some e) (hF : Fits p L g d ns nv)
    (hn : colls X g k = ns + nv + vo p L g (eLate d.site)) (hev : EvE p L g d e)
    (hrb : isColl e = true → RecvBefore L X S g (k + 1)) :
    Expect p L g d ns e := by
  have hb := batch_lt hp
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨pc, kind⟩ := e
  cases hs : d.site with
  | word k' =>
    simp only [EvE, Epilogue.Ev, hs] at hev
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
    simp only [EvE, Epilogue.Ev, hs] at hev
    rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩ <;> subst hk <;> simp only [Expect, hs]
    · first
        | (have haddr : (Epilogue.rdAddr p L g d).toNat = p.cuQBase + 4 * i := by
            simp only [Epilogue.rdAddr, hs, hi]
            exact addrS_toNat0 hp (by omega)
           rw [haddr] at he
           rw [hi]
           exact read_word hp hI (by omega) he)
        | (have haddr : (Epilogue.rdAddr p L g d).toNat = p.cuQBase + 4 * (i + 1) := by
            simp only [Epilogue.rdAddr, hs, hi]
            exact addrS_toNat4 hp hib
           rw [haddr] at he
           rw [hi, addi1_W (by omega)]
           exact read_word hp hI hib he)
  | down k' =>
    simp only [EvE, Epilogue.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro r n0 v0 hP hR hns
    simp only [Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', hnv', -, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    simp only [hs, eLate] at hn
    have hpos : colls X g k = n0 + v0 + vo p L g k'.late + (7 * r + 0) := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (wv p k'.late r l))
      (fun h hc => by
        rw [hpos]
        have := ccolls_round (pr := pr) hp hP hR.1 (j := 0) (by decide) h hc
        simpa [roundColl] using this)
    rw [this, shflSource_down_one]
    simp only [dnv]
    split <;> split <;> first | rfl | omega
  | up k' j =>
    simp only [EvE, Epilogue.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro r n0 v0 hP hR hns
    simp only [Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', hnv', -, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    simp only [hs, eLate] at hn
    have hpos : colls X g k = n0 + v0 + vo p L g k'.late + (7 * r + (j.val + 1)) := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (psum p k'.late r j.val l))
      (fun h hc => by
        rw [hpos]
        have := ccolls_round (pr := pr) hp hP hR.1 (j := j.val + 1) (by omega) h hc
        simpa [roundColl] using this)
    rw [this]
    have hj : 2 ^ j.val < 32 := by have := j.isLt; interval_cases (j.val) <;> decide
    rw [shflSource_up hj]
    simp only [upSrc]
    split <;> rfl
  | total k' =>
    simp only [EvE, Epilogue.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro r n0 v0 hP hR hns
    simp only [Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', hnv', -, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    simp only [hs, eLate] at hn
    have hpos : colls X g k = n0 + v0 + vo p L g k'.late + (7 * r + 6) := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (psum p k'.late r 5 l))
      (fun h hc => by
        rw [hpos]
        have := ccolls_round (pr := pr) hp hP hR.1 (j := 6) (by omega) h hc
        simpa [roundColl] using this)
    rw [this, shflSource_idx31]
    rfl
  | vote late =>
    simp only [EvE, Epilogue.Ev, hs] at hev
    obtain ⟨bv, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro R n0 v0 hP hE hns
    simp only [Fits, hs] at hF
    obtain ⟨R', n0', v0', hP', hEV, hns', hnv', -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl := hE.unique hEV.1
    simp only [hs, eLate] at hn
    have hpos : colls X g k = n0 + v0 + vo p L g late + 7 * (R + 1) := by omega
    exact recv_vote hp hS hg hepi (hrb rfl) he (f := predv p (g / L.block) late R) (fun h hc => by
      rw [hpos]
      obtain ⟨h1, h2⟩ := passColl_vote (l := laneOf L h) hp hE hEV.2.2.2.2
      obtain ⟨h3, h4⟩ := ccoll_pass (pr := pr) hp hP h1 h hc
      exact ⟨h3, h4.trans h2⟩)
  | pre late =>
    simp only [EvE, Epilogue.Ev, hs] at hev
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
    simp only [hs, eLate] at hn
    have hpos : colls X g k = n0 + v0 + vo p L g late + (7 * (R + 1) + 1) := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (psum p late R 5 l))
      (fun h hc => by
        rw [hpos]
        obtain ⟨h1, h2⟩ := passColl_pre (l := laneOf L h) hp hE hEV.2.2.2.2 h0
        obtain ⟨h3, h4⟩ := ccoll_pass (pr := pr) hp hP h1 h hc
        exact ⟨h3, h4.trans h2⟩)
    rw [this, shflSource_idx31, truncBits_addi]
  | tiles late =>
    simp only [EvE, Epilogue.Ev, hs] at hev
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
    simp only [hs, eLate] at hn
    have hpos : colls X g k =
        n0 + v0 + vo p L g late + (7 * (R + 1) + selN (balv p (g / L.block) late R)) := by
      omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (tlv p late R l))
      (fun h hc => by
        rw [hpos]
        obtain ⟨h1, h2⟩ := passColl_tiles (l := laneOf L h) hp hE hEV.2.2.2.2
        obtain ⟨h3, h4⟩ := ccoll_pass (pr := pr) hp hP h1 h hc
        exact ⟨h3, h4.trans h2⟩)
    rw [this, shflSource_idx31, truncBits_popc]
  | _ => simp only [Expect, hs]

end Expect


section Reads
variable {m : Mem0}

/-- The scan's read address of a correction state is the output warp's. -/
theorem scanAddr_eq {d : Correction.Control.D}
    (hs : (∃ k, d.site = .word k) ∨ d.site = .q0 ∨ d.site = .q1) :
    TraceCorrSite.scanAddr p L g d = (Epilogue.rdAddr p L g (toE d)).toNat := by
  rcases d with ⟨site, v, k⟩
  rcases hs with ⟨k', hk⟩ | hk | hk <;> simp only at hk <;> subst hk
  · cases k' <;> simp [TraceCorrSite.scanAddr, Epilogue.rdAddr, toE, siteE,
      TraceCorrSite.vb64,
      Epilogue.vbits, truncBits]
  · simp [TraceCorrSite.scanAddr, Epilogue.rdAddr, toE, siteE,
      TraceCorrSite.vb64,
      Epilogue.vbits, truncBits, Correction.chosen, Epilogue.chosen, BitVec.add_comm]
  · simp [TraceCorrSite.scanAddr, Epilogue.rdAddr, toE, siteE,
      TraceCorrSite.vb64,
      Epilogue.vbits, truncBits, Correction.chosen, Epilogue.chosen, BitVec.add_comm]

/-- **The output-warp event table holds at the correction lane's scan sites.** -/
theorem evE_of (hcta : Correction.ctaW L g = Epilogue.ctaW L g) {d : Correction.Control.D}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Correction.Control.AtD p L g d t) (hinv : (Correction.Control.code p L g).inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hev : Correction.Control.Ev p L g d e) : EvE p L g (toE d) e := by
  have hrd : ((∃ k, d.site = .word k) ∨ d.site = .q0 ∨ d.site = .q1) →
      Epilogue.Ev p L g (toE d) e := fun hs => by
    have hsE : (toE d).site = .q0 ∨ (toE d).site = .q1 ∨ ∃ k, (toE d).site = .word k := by
      rcases d with ⟨site, v, k⟩
      rcases hs with ⟨k', hk⟩ | hk | hk <;> simp only at hk <;> subst hk
      · exact .inr (.inr ⟨k', rfl⟩)
      · exact .inl rfl
      · exact .inr (.inl rfl)
    have hEv : Epilogue.Ev p L g (toE d) e ↔
        (∃ bs, e.kind = .rd (Epilogue.wordAcc (Epilogue.rdAddr p L g (toE d)).toNat) bs) ∨
          ∃ f, e.kind = .ub f := by
      rcases hsE with h | h | ⟨k', h⟩ <;> simp only [Epilogue.Ev, h]
    rw [hEv]
    by_cases hub : ∃ f, e.kind = .ub f
    · exact .inr hub
    · push Not at hub
      obtain ⟨bs, hk⟩ := TraceCorrSite.ev_scan hat hinv hc hf hub
        (by rcases hs with h | h | h <;> simp only [h, true_or, or_true])
      refine .inl ⟨bs, ?_⟩
      rw [hk, scanAddr_eq hs]
      rfl
  rcases d with ⟨site, v, k⟩
  cases site <;> simp only [EvE, toE, siteE]
  case word k' => exact hrd (.inl ⟨k', rfl⟩)
  case q0 => exact hrd (.inr (.inl rfl))
  case q1 => exact hrd (.inr (.inr rfl))
  all_goals simp only [Correction.Control.Ev, Correction.Control.D.scheduler,
    Correction.Ev] at hev
  all_goals simp only [Epilogue.Ev]
  case vote l =>
    obtain ⟨b, hb⟩ := hev
    refine ⟨b, ?_⟩
    rw [hb]
    simp only [Correction.votePredR, Epilogue.votePred, hcta]
    rfl
  case up k' j =>
    obtain ⟨r, ok, h⟩ := hev
    refine ⟨r, ok, ?_⟩
    rw [h]
    fin_cases j <;> rfl
  all_goals trivial

end Reads


/-! ## Steps of a correction lane against the reference -/

section Step

theorem side_scan {d : Correction.Control.D} {r : Nat} {l : Bool} {b : Nat}
    (h : ScanCls l b d.site) : Side p L g d r ↔ r = if l then nR p L g else 0 := by
  obtain ⟨h1, -, h3, h4, h5, -⟩ := h
  simp only [Side, h3, h4, h5, Bool.false_eq_true, ↓reduceIte, h1]

theorem scanCls_self {s : Correction.Site} (hs : ScanSite s) : ScanCls (lateOf s) (baseB s) s := by
  cases s <;> simp only [ScanSite] at hs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A scan step of the control machine is the scheduler step of its data state. -/
theorem ctl_scan {d d' : Correction.Control.D} {e : Event} (hs : ScanSite d.site)
    (hn : Correction.Control.succ p L g d e = some (some d')) :
    ∃ x, Correction.succ p L g d.scheduler e = some (some x) ∧
      d' = Correction.Control.erase x := by
  have hm : Correction.Control.succ p L g d e =
      (Correction.succ p L g d.scheduler e).map (Option.map Correction.Control.erase) := by
    rcases d with ⟨site, v, k⟩
    apply succ_map <;> intros <;> intro h <;> simp only at h <;> subst h <;>
      simp only [ScanSite] at hs
  rw [hm] at hn
  rcases hx : Correction.succ p L g d.scheduler e with _ | _ | x <;> rw [hx] at hn <;>
    simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hn
  exact ⟨x, rfl, hn.symm⟩


/-- A step that keeps the output-warp state and the round, with the counts it adds. -/
theorem cfits_same {d d' : Correction.Control.D} {ns nv nb δv δb : Nat}
    (hF : CFits p L g d ns nv nb) (hs : toE d' = toE d)
    (hside : ∀ r, Side p L g d r → Side p L g d' r)
    (hph : phV d'.site = phV d.site + δv) (hb : baseB d'.site = baseB d.site + δb) :
    CFits p L g d' (ns + 0) (nv + δv) (nb + δb) := by
  obtain ⟨r, nv', hFit, hSide, hnv, hnb⟩ := hF
  exact ⟨r, nv', hs ▸ hFit, hside r hSide, by omega, by omega⟩

/-- The blocks of two states that agree on the words the blocks read. -/
theorem blocks_congr {v v' : Correction.V} (h1 : v.sc.cur = v'.sc.cur) (h2 : v.sc.tot = v'.sc.tot)
    (h3 : v.sc.pv = v'.sc.pv) (h4 : v.sc.nt = v'.sc.nt) (h5 : v.sc.c0 = v'.sc.c0)
    (h6 : v.sc.c1 = v'.sc.c1) (h7 : v.ukw = v'.ukw) :
    Correction.blocks p L g v = Correction.blocks p L g v' := by
  simp only [Correction.blocks, Correction.rowOff, Correction.coords, h1, h2, h3, h4, h5, h6, h7]

/-- A middle state's scan words are the reference choice's. -/
theorem mid_words {m : Mem0} (hp : Pre p L m) {d : Correction.Control.D} {ns nv : Nat}
    (hs : (toE d).site = .ready 0) (hF : Fits p L g (toE d) ns nv) :
    d.v.sc.cur = (schedRef p (g / L.block)).cur ∧ d.v.sc.tot = (schedRef p (g / L.block)).tot ∧
      d.v.sc.pv = (schedRef p (g / L.block)).pv ∧ d.v.sc.nt = (schedRef p (g / L.block)).nt ∧
      d.v.sc.c0 = (schedRef p (g / L.block)).c0 ∧ d.v.sc.c1 = (schedRef p (g / L.block)).c1 ∧
      Correction.chosen d.v.sc = chosen1 p (g / L.block) ∧
      ∃ i, chosen1 p (g / L.block) = W i ∧ i + 1 ≤ p.batch := by
  simp only [Fits, hs] at hF
  obtain ⟨R, bal, hCV, hc0, hc1⟩ := hF
  obtain ⟨i, hi, hib⟩ := chosen_W hp hCV
  obtain ⟨⟨hP, htot, hgx, hcur, hbal, hpv, hnt⟩, -⟩ := hCV
  obtain ⟨rfl, rfl, -⟩ := picked_eq hp hP
  have hch : Epilogue.chosen (toE d) = chosen1 p (g / L.block) := by
    simp only [Epilogue.chosen, hbal, hgx, chosen1, chosenV]
  have hch' : Correction.chosen d.v.sc = chosen1 p (g / L.block) := by
    rw [← hch]
    simp only [Correction.chosen, Epilogue.chosen, toE, add32, BitVec.add_comm]
  rw [hch] at hc0 hc1
  simp only [toE] at htot hcur hpv hnt hc0 hc1
  exact ⟨hcur, htot, hpv, hnt, hc0, hc1, hch', i, hch.symm.trans hi, hib⟩


theorem toEd_tiles (_hcta : Correction.ctaW L g = Epilogue.ctaW L g) {d d' : Correction.D}
    {x : BitVec 64} (h : Correction.afterTiles p L g d x = some d') :
    toEd d' = tilesD p (toEd d) x := by
  unfold Correction.afterTiles at h
  dsimp only at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      unfold tilesD
      rw [toEd_ite]
      have hc : Correction.chosen ({ d.v.sc with nt := x }) =
          Epilogue.chosen { toEd d with nt := x } := by
        simp only [Correction.chosen, Epilogue.chosen, toEd, add32, BitVec.add_comm]
      simp only [Correction.D.mk'] at hc ⊢
      rw [hc]
      rfl
    · cases h
  · cases h

/-- Scan sites have no CTA-barrier, ballot of a round, or final events. -/
theorem scan_cbr {s : Correction.Site} (hs : ScanSite s) : cbr s = false := by
  cases s <;> simp only [ScanSite] at hs <;> rfl

theorem phV_scan {s : Correction.Site} (hs : ScanSite s) : phV s = 0 := by
  cases s <;> simp only [ScanSite] at hs <;> rfl


/-- `Side` reads only the site's class, the scan words, the used-K word and the trip counter. -/
theorem side_congr {d d' : Correction.Control.D} {r : Nat} (hsc : d'.v.sc = d.v.sc)
    (huk : d'.v.ukw = d.v.ukw) (htr : d'.v.trip = d.v.trip)
    (h1 : IsRound d'.site = IsRound d.site) (h2 : IsPost d'.site = IsPost d.site)
    (h3 : IsPre d'.site = IsPre d.site) (h4 : lateOf d'.site = lateOf d.site) :
    Side p L g d' r ↔ Side p L g d r := by
  have hb : Correction.blocks p L g d'.v.scheduler = Correction.blocks p L g d.v.scheduler := by
    apply blocks_congr <;> simp only [Correction.Control.V.scheduler, hsc, huk]
  simp only [Side, Blk, RoundAt, h1, h2, h3, h4, hb, htr]

theorem setB_sc (v : Correction.V) (x : BitVec 64) (st : Fin 2) :
    (Correction.setB v x st).sc = v.sc := by fin_cases st <;> rfl
theorem setB_ukw (v : Correction.V) (x : BitVec 64) (st : Fin 2) :
    (Correction.setB v x st).ukw = v.ukw := by fin_cases st <;> rfl
theorem setB_trip (v : Correction.V) (x : BitVec 64) (st : Fin 2) :
    (Correction.setB v x st).trip = v.trip := by fin_cases st <;> rfl

theorem toE_congr' {d d' : Correction.Control.D} (hs : siteE d'.site = siteE d.site)
    (hsc : d'.v.sc = d.v.sc) : toE d' = toE d := by
  simp only [toE, hs, hsc]

theorem trunc_lt (x : BitVec 64) : (truncBits 32 x).toNat < 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

theorem blocks_lt (v : Correction.V) : (Correction.blocks p L g v).toNat < 2 ^ 32 := by
  unfold Correction.blocks min32
  split <;> exact trunc_lt _

theorem refBlocks_lt : (refBlocks p L g).toNat < 2 ^ 32 := blocks_lt _

/-- A word that is not below 2 as a signed number is in `[2, 2 ^ 31)`. -/
theorem lt2_false {x : BitVec 64} (hx : x.toNat < 2 ^ 32) (h : scmpi .lt .s x 2 = false) :
    2 ≤ x.toNat ∧ x.toNat < 2 ^ 31 := by
  have e : x = W x.toNat := eq_W x
  rw [e, scmpi_s_W .lt (by norm_num) (by norm_num)] at h
  by_cases ha : x.toNat < 2 ^ 31
  · rw [scmp_lt_W ha (by norm_num)] at h
    simp only [decide_eq_false_iff_not, not_lt] at h
    omega
  · exfalso
    simp only [scmp, PTX.compare, r32_W hx, r32_W (show (2 : Int).toNat < 2 ^ 32 by norm_num),
      toSigned, W, BitVec.toNat_ofNat] at h
    split_ifs at h <;> simp at h <;> omega

/-- A word below 2 as a signed number leaves no rescale round. -/
theorem nR_of_lt (h : scmpi .lt .s (refBlocks p L g) 2 = true) : nR p L g = 0 := by
  simp only [nR, h, ↓reduceIte]

theorem nR_of_ge (h : scmpi .lt .s (refBlocks p L g) 2 = false) :
    nR p L g = (refBlocks p L g).toNat - 1 := by
  simp only [nR, h, Bool.false_eq_true, ↓reduceIte]

theorem blk_of {d d' : Correction.Control.D} (hsc : d'.v.sc = d.v.sc) (hu : d'.v.ukw = d.v.ukw)
    (h : Blk p L g d) : Blk p L g d' := by
  unfold Blk at h ⊢
  rw [← h]
  apply blocks_congr <;> simp only [Correction.Control.V.scheduler, hsc, hu]

theorem scmpi_ne_m1 {t : Nat} (ht : t < 2 ^ 32) :
    scmpi .ne .b (W t) (-1) = decide (t ≠ 2 ^ 32 - 1) := by
  have h1 : i32 (-1) = W (2 ^ 32 - 1) := by decide
  simp only [scmpi, h1, PTX.compare, r32_W ht,
    toNat_W (show t < 2 ^ 64 by omega), toNat_W (show 2 ^ 32 - 1 < 2 ^ 64 by norm_num)]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, ne_eq]
  omega

theorem siteE_post {s : Correction.Site} (h : IsPost s = true) : siteE s = .ready 0 := by
  cases s <;> simp only [IsPost, reduceCtorEq] at h <;> rfl

/-- **The second pass's start** from a final state. -/
theorem cfits_pass2c {d : Correction.Control.D} {ns nv nb : Nat} (hF : CFits p L g d ns nv nb)
    (hpost : IsPost d.site = true) (hb6 : baseB d.site = 6) (hph : phV d.site = 0) :
    CFits p L g (Correction.Control.erase (Correction.passStart p L g true d.scheduler))
      ns nv nb := by
  obtain ⟨r, nv', hFit, hSide, hnv, hnb⟩ := hF
  simp only [Side, hpost, ↓reduceIte] at hSide
  have hR : IsRound d.site = false := by
    rcases d with ⟨site, v, k⟩; cases site <;> simp_all [IsRound, IsPost]
  simp only [hR, Bool.false_eq_true, ↓reduceIte] at hSide
  obtain ⟨-, hr⟩ := hSide
  have hs : (toE d).site = .ready 0 := siteE_post hpost
  have hC : ∃ R bal, ChosenVals p (g / L.block) R bal (toE d) ns nv' := by
    simp only [Fits, hs] at hFit
    obtain ⟨R, bal, h, -⟩ := hFit
    exact ⟨R, bal, h⟩
  obtain ⟨R, bal, hC⟩ := hC
  have h1 := fits_pass2 (p := p) (L := L) (g := g) hC
  have h2 : toE (Correction.Control.erase (Correction.passStart p L g true d.scheduler)) =
      if scmp .gt .s (Epilogue.laneW L g) (Epilogue.paramW p.batch) = true then
        { toE d with site := .down .second, w := i32 0 }
      else { toE d with site := .word .second } := by
    unfold Correction.passStart
    rw [toE_erase, toEd_ite]
    rfl
  refine ⟨r, nv', h2 ▸ h1, ?_, ?_, ?_⟩
  · have hcls : ScanCls true 6
        (Correction.Control.erase (Correction.passStart p L g true d.scheduler)).site := by
      rw [erase_site]
      exact scanCls_passStart (late := true)
    exact (side_scan hcls).2 (by simp only [↓reduceIte]; exact hr)
  · have : phV (Correction.passStart p L g true d.scheduler).site = 0 :=
      (scanCls_passStart (p := p) (L := L) (g := g) (late := true) (d := d.scheduler)).2.2.2.2.2
    rw [erase_site, this]
    omega
  · have : baseB (Correction.passStart p L g true d.scheduler).site = 6 :=
      (scanCls_passStart (p := p) (L := L) (g := g) (late := true) (d := d.scheduler)).2.1
    rw [erase_site, this]
    omega

/-- A state at `rldw` holds the sub-step 1. -/
@[expose] def RldwOk (d : Correction.Control.D) : Prop := ∀ st c, d.site = .rldw st c → d.k = 1

end Step


section Next
variable {m : Mem0}

/-- **A correction state that holds the reference values steps to one** (scan sites). -/
theorem cfits_scan (hcta : Correction.ctaW L g = Epilogue.ctaW L g) {d d' : Correction.Control.D}
    {e : Event} {ns nv nb : Nat} (hs : ScanSite d.site) (hF : CFits p L g d ns nv nb)
    (hE : Expect p L g (toE d) ns e) (hEv : EvE p L g (toE d) e) (hb : bb e = 0)
    (hcnt : sh e = (if cshfl d.site then 1 else 0) ∧ vt e = (if cvt d.site then 1 else 0))
    (hn : Correction.Control.succ p L g d e = some (some d')) :
    CFits p L g d' (ns + sh e) (nv + vt e) (nb + bb e) := by
  obtain ⟨x, hx, rfl⟩ := ctl_scan hs hn
  have hcomm : Epilogue.succ p L g (toE d) e = some (some (toEd x)) := by
    have := succ_commD (p := p) hcta (d := d.scheduler) (e := e) hs
    rw [hx] at this
    exact this
  have hcls := scan_next hs hx
  obtain ⟨r, nv', hFit, hSide, hnv, hnb⟩ := hF
  have hr := (side_scan (scanCls_self hs)).1 hSide
  have hFit' : Fits p L g (toEd x) (ns + sh e) (nv' + vt e) := by
    obtain ⟨c1, c2⟩ := hcnt
    rw [c1, c2]
    rcases d with ⟨site, v, k⟩
    cases site <;> simp only [ScanSite] at hs <;>
      simp only [cshfl, cvt, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
    case arr j =>
      fin_cases j
      · exact hs.elim
      · exact fits_next_start (e := e) rfl hFit hcomm
    case word k' => exact fits_next_word rfl hFit hE hcomm
    case down k' => exact fits_next_down rfl hFit hE hcomm
    case up k' j => exact fits_next_up rfl hFit hE hcomm
    case total k' => exact fits_next_total rfl hFit hE hcomm
    case vote l => exact fits_next_vote rfl hFit hE hcomm
    case pre l => exact fits_next_pre rfl hFit hE hcomm
    case tiles l => subst hs; exact fits_next_tiles rfl hFit hE hcomm
    case q0 =>
      refine fits_next_write ?_ (by simp [toE, siteE]) hFit hE hcomm
      simp only [Fits, toE, siteE] at hFit
      exact hFit
    case q1 =>
      refine fits_next_write ?_ (by simp [toE, siteE]) hFit hE hcomm
      simp only [Fits, toE, siteE] at hFit
      obtain ⟨R, bal, h, -⟩ := hFit
      exact ⟨R, bal, h⟩
  refine ⟨r, nv' + vt e, hFit', (side_scan hcls).2 hr, ?_, ?_⟩
  · have h6 : phV x.site = 0 := hcls.2.2.2.2.2
    have h7 := phV_scan hs
    simp only [erase_site]
    omega
  · have h2 : baseB x.site = baseB d.site := hcls.2.1
    simp only [erase_site]
    omega


/-- A tile-count step of the first pass: the request's reads or the return. -/
theorem cfits_tiles (hcta : Correction.ctaW L g = Epilogue.ctaW L g) {d d' : Correction.Control.D}
    {e : Event} {ns nv nb : Nat} (hs : d.site = .tiles false) (hF : CFits p L g d ns nv nb)
    (hE : Expect p L g (toE d) ns e) (hcnt : sh e = 1 ∧ vt e = 0 ∧ bb e = 0)
    (hn : Correction.Control.succ p L g d e = some (some d')) :
    CFits p L g d' (ns + sh e) (nv + vt e) (nb + bb e) := by
  obtain ⟨r, nv', hFit, hSide, hnv, hnb⟩ := hF
  have hr := (side_scan (b := 2) (l := false)
    (by rw [hs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)).1
    hSide
  simp only [Bool.false_eq_true, ↓reduceIte] at hr
  subst hr
  rw [hcnt.1, hcnt.2.1, hcnt.2.2]
  rcases d with ⟨site, v, k⟩
  simp only at hs
  subst hs
  obtain ⟨pc, kind⟩ := e
  cases kind <;> simp only [Correction.Control.succ, Correction.succ, reduceCtorEq,
    Correction.Control.D.scheduler, Option.map_none] at hn
  simp only [Expect, toE, siteE] at hE
  obtain ⟨R, n0, v0, hP, hEV, -⟩ := (by simpa only [Fits, toE, siteE] using hFit :
    ∃ R n0 v0, PassStart p (g / L.block) false n0 v0 ∧
      EndVals p false (g / L.block) R _ ∧ _)
  rw [hE R n0 v0 hP hEV.1] at hn
  simp only [↓reduceIte, Option.map_map, Option.map_eq_some_iff,
    Function.comp_apply, Option.some.injEq] at hn
  obtain ⟨d0, hd0, a, rfl, rfl⟩ := hn
  have ht := toEd_tiles hcta hd0
  have hsite : d0.site = .q0 ∨ d0.site = .wend false := by
    unfold Correction.afterTiles at hd0
    dsimp only at hd0
    split at hd0
    · split at hd0
      · simp only [Option.some.injEq] at hd0
        subst hd0
        unfold Correction.D.ite
        split <;> simp
      · cases hd0
    · cases hd0
  have hcls : ScanCls false 2 d0.site := by
    rcases hsite with h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨0, nv', ?_, (side_scan hcls).2 (by simp), ?_, ?_⟩
  · show Fits p L g (toEd d0) (ns + 1) nv'
    rw [ht]
    refine fits_tilesD rfl hFit fun R' n0' v0' hP' hE' => ?_
    rw [hE'.unique hEV.1]; rfl
  · have h6 : phV d0.site = 0 := hcls.2.2.2.2.2
    have h0 : nv = nv' := by simpa [phV] using hnv
    rw [erase_site, h6]
    omega
  · have h2 : baseB d0.site = 2 := hcls.2.1
    have h0 : nb = 2 := by simpa [baseB] using hnb
    rw [erase_site, h2]
    omega

set_option hygiene false in
/-- Closes a step that keeps the words, the round and the class of the site. -/
macro "same_step" : tactic => `(tactic| (
  simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
    Option.map_some, Option.some.injEq, ↓reduceIte] at hn
  subst hn
  first
    | exact cfits_same hF rfl (fun r h => (side_congr rfl rfl rfl rfl rfl rfl rfl).2 h)
        (by simp only [erase_site, Correction.D.mk', phV] <;> omega)
        (by simp only [erase_site, Correction.D.mk', baseB] <;> (try split_ifs) <;> omega)
    | exact cfits_same hF rfl (fun r h => (side_congr rfl rfl rfl rfl rfl rfl rfl).2 h)
        (by rfl) (by rfl)))

set_option hygiene false in
/-- Refutes `hs : d'.site = .rldw _ _` after a step `h`. -/
macro "no_rldw" : tactic => `(tactic| (
  simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Correction.Control.succ, Correction.succ,
    Correction.Control.D.scheduler, Option.map_some, Option.map_none, Option.some.injEq,
    reduceCtorEq, ↓reduceIte] at h
  all_goals (try simp only [apply_ite (Option.map (Option.map Correction.Control.erase))] at h)
  all_goals (try split_ifs at h)
  all_goals (try simp only [Option.some.injEq, Option.map_some, reduceCtorEq, ↓reduceIte] at h)
  all_goals (try unfold Correction.afterVote at h)
  all_goals (try unfold Correction.enterRounds at h)
  all_goals (try unfold Correction.roundEnd at h)
  all_goals (try unfold Correction.afterFinal at h)
  all_goals (try unfold Correction.afterLse at h)
  all_goals (try unfold Correction.passStart at h)
  all_goals (try unfold Correction.D.ite at h)
  all_goals (try unfold Correction.word32 at h)
  all_goals (try unfold Correction.scale32 at h)
  all_goals (try dsimp only at h)
  all_goals (repeat' (split at h))
  all_goals (try simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq,
    ↓reduceIte] at h)
  all_goals (subst h; simp at hs)))

set_option hygiene false in
/-- Refutes `h : succ _ _ = some none` off the scan's reads. -/
macro "no_stop" : tactic => `(tactic| (
  simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Correction.Control.succ, Correction.succ,
    Correction.Control.D.scheduler, Option.map_some, Option.map_none, Option.some.injEq,
    reduceCtorEq, ↓reduceIte] at h
  all_goals (try unfold Correction.afterVote at h)
  all_goals (try unfold Correction.word32 at h)
  all_goals (try dsimp only at h)
  all_goals (repeat' (split at h))
  all_goals (try simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq,
    ↓reduceIte] at h)))

set_option hygiene false in
/-- Closes a step `hn : erase _ = d'` that keeps the words, the round and the site class. -/
macro "close_step" : tactic => `(tactic| (
  subst hn
  first
    | exact cfits_same hF rfl (fun r h => (side_congr rfl rfl rfl rfl rfl rfl rfl).2 h)
        (by simp only [erase_site, Correction.D.mk', phV] <;> omega)
        (by simp only [erase_site, Correction.D.mk', baseB] <;> (try split_ifs) <;> omega)
    | exact cfits_same hF rfl (fun r h => (side_congr rfl rfl rfl rfl rfl rfl rfl).2 h)
        (by rfl) (by rfl)))

set_option hygiene false in
/-- A step through the event's kind and the transition's conditions. -/
macro "split_step" : tactic => `(tactic| (
  simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
    Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq, ↓reduceIte] at hn
  all_goals (try split_ifs at hn)
  all_goals (repeat' (split at hn))
  all_goals (try simp only [Option.some.injEq, Option.map_some, reduceCtorEq] at hn)
  all_goals close_step))

set_option hygiene false in
/-- `split_step` after splitting on the event's kind. -/
macro "kind_split_step" : tactic => `(tactic| (
  obtain ⟨pc, kind⟩ := e
  cases kind <;>
    simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
      Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq, ↓reduceIte] at hn
  all_goals (try split_ifs at hn)
  all_goals (repeat' (split at hn))
  all_goals (try simp only [Option.some.injEq, Option.map_some, reduceCtorEq] at hn)
  all_goals close_step))

set_option hygiene false in
/-- `same_step` after splitting on the event's kind. -/
macro "kind_step" : tactic => `(tactic| (
  obtain ⟨pc, kind⟩ := e
  cases kind <;> (try cases ‹TcKind›) <;>
    simp only [Correction.Control.succ, Option.some.injEq, reduceCtorEq] at hn
  subst hn
  first
    | exact cfits_same hF rfl (fun r h => (side_congr rfl rfl rfl rfl rfl rfl rfl).2 h)
        (by simp only [erase_site, Correction.D.mk', phV] <;> omega)
        (by simp only [erase_site, Correction.D.mk', baseB] <;> (try split_ifs) <;> omega)
    | exact cfits_same hF rfl (fun r h => (side_congr rfl rfl rfl rfl rfl rfl rfl).2 h)
        (by rfl) (by rfl)))

/-- **A correction state that holds the reference values steps to one** (off the scan). -/
theorem cfits_mid (hp : Pre p L m) {d d' : Correction.Control.D} {e : Event} {ns nv nb : Nat}
    (hs : ¬ ScanSite d.site) (ht : d.site ≠ .tiles false) (hF : CFits p L g d ns nv nb)
    (hU : d.site = .uk → ∀ a bs, e.kind = .rd a bs →
      rebuild 3 bs = .ok (.bits 32 (ukv p (chosen1 p (g / L.block)))))
    (hok : RldwOk d)
    (hcnt : sh e = (if cshfl d.site then 1 else 0) ∧ vt e = (if cvt d.site then 1 else 0) ∧
      bb e = (if cbr d.site then 1 else 0))
    (hn : Correction.Control.succ p L g d e = some (some d')) :
    CFits p L g d' (ns + sh e) (nv + vt e) (nb + bb e) := by
  obtain ⟨h1, h2, h3⟩ := hcnt
  rw [h1, h2, h3]
  rcases d with ⟨site, v, k⟩
  cases site <;> simp only [ScanSite, not_true_eq_false, not_false_eq_true] at hs <;>
    simp only [cshfl, cvt, cbr, ↓reduceIte, Bool.false_eq_true]
  case setmax => same_step
  case bar1 => same_step
  case arr j =>
    fin_cases j
    · same_step
    · exact absurd trivial hs
  case nb j =>
    fin_cases j
    · same_step
    · simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
        Option.map_some, Option.some.injEq] at hn
      obtain ⟨r, nv', hFit, hSide, hnv, hnb⟩ := hF
      simp only [Side, IsRound, IsPost, IsPre, Bool.false_eq_true, ↓reduceIte] at hSide
      obtain ⟨hblk, rfl⟩ := hSide
      have hB : Correction.blocks p L g v.scheduler = refBlocks p L g := hblk
      have hlt := refBlocks_lt (p := p) (L := L) (g := g)
      unfold Correction.enterRounds Correction.D.ite at hn
      simp only [hB] at hn
      split at hn
      · rename_i h0
        subst hn
        refine ⟨0, nv', hFit, ?_, ?_, ?_⟩
        · simp only [Side, IsRound, IsPost, Bool.false_eq_true, ↓reduceIte, erase_site,
            Correction.D.mk']
          exact ⟨hblk, (nR_of_lt h0).symm⟩
        · simp only [phV, erase_site, Correction.D.mk'] at hnv ⊢
          omega
        · simp only [baseB, erase_site, Correction.D.mk'] at hnb ⊢
          omega
      · rename_i h0
        simp only [Bool.not_eq_true] at h0
        obtain ⟨h2, h31⟩ := lt2_false hlt h0
        subst hn
        refine ⟨0, nv', hFit, ?_, ?_, ?_⟩
        · simp only [Side, IsRound, ↓reduceIte, erase_site, Correction.D.mk']
          refine ⟨blk_of (d := ⟨.nb 1, v, k⟩)
            (by simp only [Correction.Control.erase, Correction.Control.V.scheduler])
            (by simp only [Correction.Control.erase, Correction.Control.V.scheduler]) hblk, ?_⟩
          unfold RoundAt
          refine ⟨h0, by omega, ?_⟩
          show neg32 (refBlocks p L g) = W (2 ^ 32 - (refBlocks p L g).toNat + 0)
          generalize hbv : refBlocks p L g = bv at hlt h2 ⊢
          conv_lhs => rw [eq_W bv]
          rw [neg32_W hlt]
          exact congrArg W (by omega)
        · simp only [phV, erase_site, Correction.D.mk'] at hnv ⊢
          omega
        · simp only [baseB, erase_site, Correction.D.mk'] at hnb ⊢
          omega
  case free => same_step
  case rbar st => same_step
  case rscale st => kind_step
  case rld st c => kind_step
  case rldw st c =>
    have hk : k = 1 := by simpa using hok st c rfl
    subst hk
    same_step
  case rwait st => same_step
  case farr0 => same_step
  case fbar st => same_step
  case fsum st => kind_step
  case fmax st => kind_step
  case farr st => same_step
  case fld st j => kind_step
  case fwl st j => same_step
  case fence st => same_step
  case barEnd l => same_step
  case exit l => simp [Correction.Control.succ, Correction.succ] at hn
  case rst st c => split_step
  case fw st j => kind_split_step
  case fst st j h =>
    simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler] at hn
    by_cases hk3 : (k : Nat) < 3
    · simp only [hk3, ↓reduceIte, Option.map_some, Option.some.injEq] at hn
      close_step
    by_cases hh : (h : Nat) = 0
    · simp only [hk3, hh, ↓reduceIte, Option.map_some, Option.some.injEq] at hn
      close_step
    by_cases hj : (j : Nat) = 15
    · simp only [hk3, hh, hj, ↓reduceIte, Option.map_some, Option.some.injEq] at hn
      close_step
    · simp only [hk3, hh, hj, ↓reduceIte, Option.map_some, Option.some.injEq] at hn
      close_step
  case wend l => kind_split_step
  case rvote st =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;>
      simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
        Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hn
    unfold Correction.afterVote Correction.D.ite at hn
    split at hn <;> subst hn <;> refine cfits_same hF ?_ ?_
      (by simp only [erase_site, Correction.D.mk', phV])
      (by simp only [erase_site, Correction.D.mk', baseB, Nat.add_zero])
    all_goals first
      | (simp only [toE, Correction.Control.erase, setB_sc, Correction.Control.V.scheduler,
          siteE]; done)
      | (intro r h
         refine (side_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 h <;>
           simp only [Correction.Control.erase, setB_sc, setB_ukw, setB_trip,
             Correction.Control.V.scheduler, IsRound, IsPost, IsPre, lateOf])
  case rarr st j =>
    fin_cases st <;> fin_cases j
    · same_step
    · same_step
    · same_step
    · simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
        Option.map_some, Option.some.injEq] at hn
      obtain ⟨r, nv', hFit, hSide, hnv, hnb⟩ := hF
      simp only [Side, IsRound, ↓reduceIte] at hSide
      obtain ⟨hblk, hR0, hR1, hR2⟩ := hSide
      have hlt := refBlocks_lt (p := p) (L := L) (g := g)
      obtain ⟨h2, h31⟩ := lt2_false hlt hR0
      have ht1 : addi v.trip 1 = W (2 ^ 32 - (refBlocks p L g).toNat + r + 1) := by
        rw [hR2]
        exact addi1_W (by omega)
      have hne := scmpi_ne_m1 (t := 2 ^ 32 - (refBlocks p L g).toNat + r + 1) (by omega)
      unfold Correction.roundEnd Correction.D.ite at hn
      simp only [Correction.Control.V.scheduler, ht1, hne] at hn
      by_cases hc : r + 2 = (refBlocks p L g).toNat
      · have hd : decide (2 ^ 32 - (refBlocks p L g).toNat + r + 1 ≠ 2 ^ 32 - 1) = false := by
          simp only [decide_eq_false_iff_not, not_not]; omega
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at hn
        subst hn
        refine ⟨r + 1, nv', hFit, ?_, ?_, ?_⟩
        · simp only [Side, IsRound, IsPost, Bool.false_eq_true, ↓reduceIte, erase_site,
            Correction.D.mk']
          refine ⟨blk_of (d := ⟨.rarr 1 1, v, k⟩)
            (by simp only [Correction.Control.erase])
            (by simp only [Correction.Control.erase]) hblk, ?_⟩
          rw [nR_of_ge hR0]
          omega
        · simp only [phV, erase_site, Correction.D.mk'] at hnv ⊢
          omega
        · simp only [baseB, erase_site, Correction.D.mk'] at hnb ⊢
          omega
      · have hd : decide (2 ^ 32 - (refBlocks p L g).toNat + r + 1 ≠ 2 ^ 32 - 1) = true := by
          simp only [decide_eq_true_eq]; omega
        simp only [hd, ↓reduceIte] at hn
        subst hn
        refine ⟨r + 1, nv', hFit, ?_, ?_, ?_⟩
        · simp only [Side, IsRound, ↓reduceIte, erase_site, Correction.D.mk']
          refine ⟨blk_of (d := ⟨.rarr 1 1, v, k⟩)
            (by simp only [Correction.Control.erase])
            (by simp only [Correction.Control.erase]) hblk, ?_⟩
          unfold RoundAt
          refine ⟨hR0, by omega, ?_⟩
          show W (2 ^ 32 - (refBlocks p L g).toNat + r + 1) = _
          exact congrArg W (by omega)
        · simp only [phV, erase_site, Correction.D.mk'] at hnv ⊢
          omega
        · simp only [baseB, erase_site, Correction.D.mk'] at hnb ⊢
          omega
  case fdone st j =>
    fin_cases st <;> fin_cases j
    · same_step
    · same_step
    · same_step
    · simp only [Fin.isValue, Fin.mk_one, Correction.Control.succ,
        Option.some.injEq] at hn
      unfold Correction.afterFinal Correction.D.ite at hn
      dsimp only at hn
      split at hn
      · split at hn
        · subst hn
          exact cfits_pass2c hF rfl rfl rfl
        · close_step
      · close_step
  case lse j =>
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Correction.Control.succ, Option.some.injEq] at hn
      unfold Correction.afterLse Correction.D.ite at hn
      dsimp only at hn
      split at hn
      · subst hn
        exact cfits_pass2c hF rfl rfl rfl
      · close_step
    · simp only [Fin.isValue, Fin.mk_one, Correction.Control.succ, Correction.succ,
        Correction.Control.D.scheduler, Option.map_some, Option.some.injEq] at hn
      unfold Correction.afterLse at hn
      subst hn
      exact cfits_pass2c hF rfl rfl rfl
  case tiles l => cases l <;> simp_all
  case uk =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [Correction.Control.succ, Correction.succ,
      Correction.Control.D.scheduler, Option.map_none, reduceCtorEq] at hn
    rename_i a bs
    have hrb := hU rfl a bs rfl
    simp only [hrb, Correction.word32, Option.map_some, Option.some.injEq] at hn
    subst hn
    obtain ⟨r, nv', hFit, hSide, hnv, hnb⟩ := hF
    simp only [Side, IsRound, IsPost, IsPre, lateOf, Bool.false_eq_true, ↓reduceIte] at hSide
    subst hSide
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := mid_words hp (d := ⟨.uk, v, k⟩) rfl hFit
    simp only at h1 h2 h3 h4 h5 h6
    refine ⟨0, nv', hFit, ?_, ?_, ?_⟩
    · simp only [Side, IsRound, IsPost, IsPre, Bool.false_eq_true, ↓reduceIte, erase_site,
        Correction.D.mk', and_true]
      unfold Blk refBlocks
      apply blocks_congr <;> simp only [Correction.Control.erase, Correction.Control.V.scheduler,
        vRef, h1, h2, h3, h4, h5, h6]
    · simp only [phV, erase_site, Correction.D.mk'] at hnv ⊢
      omega
    · simp only [baseB, erase_site, Correction.D.mk'] at hnb ⊢
      omega


theorem isRound_rldw {s : Correction.Site} (h : IsRound s = false) (st : Fin 2) (c : Fin 8) :
    s ≠ .rldw st c := by
  intro hs; subst hs; simp [IsRound] at h

/-- **Only a load leads to `rldw`, with sub-step 1.** -/
theorem succ_rldwOk {d d' : Correction.Control.D} {e : Event}
    (h : Correction.Control.succ p L g d e = some (some d')) : RldwOk d' := by
  intro st c hs
  by_cases hsc : ScanSite d.site
  · obtain ⟨x, hx, rfl⟩ := ctl_scan hsc h
    exact absurd hs (isRound_rldw (scan_next hsc hx).2.2.1 st c)
  rcases d with ⟨site, v, k⟩
  simp only at hsc
  have hgo : ∀ {s' : Correction.Site} {v' : Correction.V},
      Correction.Control.erase (Correction.D.mk' s' v') = d' → (∀ st c, s' ≠ .rldw st c) →
      False := by
    intro s' v' h1 h2
    subst h1
    exact h2 st c hs
  cases site <;> simp only [ScanSite, not_true_eq_false] at hsc
  case rld st' c' =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> (try cases ‹TcKind›) <;>
      simp only [Correction.Control.succ, Option.some.injEq, reduceCtorEq] at h
    subst h
    rfl
  all_goals exfalso
  case tiles l =>
    cases l
    · obtain ⟨pc, kind⟩ := e
      cases kind <;> simp only [Correction.Control.succ, Correction.succ, reduceCtorEq,
        Correction.Control.D.scheduler, Option.map_none] at h
      split at h
      · simp only [↓reduceIte, Option.map_map, Option.map_eq_some_iff,
          Function.comp_apply, Option.some.injEq] at h
        obtain ⟨d0, hd0, a, rfl, rfl⟩ := h
        unfold Correction.afterTiles at hd0
        dsimp only at hd0
        split at hd0
        · split at hd0
          · simp only [Option.some.injEq] at hd0
            subst hd0
            unfold Correction.D.ite at hs
            split at hs <;> simp at hs
          · cases hd0
        · cases hd0
      · simp at h
    · exact hsc rfl
  case rscale | fsum | fmax | fld | fw | wend | uk | rvote =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> (try cases ‹TcKind›) <;> no_rldw
  case arr j =>
    fin_cases j
    · no_rldw
    · exact hsc trivial
  case nb j => fin_cases j <;> no_rldw
  case lse j => fin_cases j <;> no_rldw
  case rarr st j => fin_cases st <;> fin_cases j <;> no_rldw
  case fdone st j => fin_cases st <;> fin_cases j <;> no_rldw
  case rldw st' c' =>
    by_cases hk : k = 1 <;> simp only [Correction.Control.succ, Correction.succ, hk,
      Correction.Control.D.scheduler, ↓reduceIte, Option.map_some, Option.map_none,
      Option.some.injEq, reduceCtorEq] at h
    subst h
    simp at hs
  case fst st' j' h' =>
    simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler] at h
    by_cases h1 : (k : Nat) < 3
    · simp only [h1, ↓reduceIte, Option.map_some, Option.some.injEq] at h
      subst h; simp at hs
    by_cases h2 : (h' : Nat) = 0
    · simp only [h1, h2, ↓reduceIte, Option.map_some, Option.some.injEq] at h
      subst h; simp at hs
    by_cases h3 : (j' : Nat) = 15
    · simp only [h1, h2, h3, ↓reduceIte, Option.map_some, Option.some.injEq] at h
      subst h; simp at hs
    · simp only [h1, h2, h3, ↓reduceIte, Option.map_some, Option.some.injEq] at h
      subst h; simp at hs
  all_goals no_rldw

end Next


/-! ## The correction lane along its trace -/

/-- The CTA-barrier events of thread `g` before its event `k`. -/
abbrev bcnt (X : Execution) (g k : Nat) : Nat := ((X.tr g).take k).countP Iface.isBarEv

/-- **The used-K words read are the launch words** (`Pre.usedK`; as `InputWords` for cu_q). -/
@[expose] def InputWordsK (p : Params) (X : Execution) : Prop :=
  ∀ g k pc b bs, b < p.batch →
    X.get (g, k) = some ⟨pc, .rd (Epilogue.wordAcc (p.usedKBase + 4 * b)) bs⟩ →
    rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 (p.kLength b)))

section Trace
variable {m : Mem0} {X : Execution} {S : CollSched L}

/-- **At a role's entry the thread has made one CTA-barrier event** (the startup's). -/
theorem entry_bars (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (_hg : g < L.threads) {k : Nat} {s : Startup.D} {i : Role}
    {d : (Thread.roleCtl p L g i).D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inl s)))
    (h1 : Frame.stateAt (Thread.ctl p L) X g (k + 1) = some (some (.inr ⟨i, d⟩)))
    (hlt : k + 1 < (X.tr g).length) : bcnt X g (k + 1) = 1 := by
  have hle : ∀ n ≤ k + 1, bcnt X g n ≤ 1 := by
    intro n
    induction n with
    | zero => intro _; simp [bcnt]
    | succ n ih =>
      intro hn
      obtain ⟨e, he⟩ := Thread.get_of_lt (X := X) (g := g) (k := n) (by omega)
      have hc := Thread.countP_succ (X := X) he Iface.isBarEv
      simp only [bcnt] at hc ⊢
      rw [hc]
      by_cases hb : Iface.isBarEv e = true
      · obtain ⟨s', hs'⟩ := Thread.inl_le (R := Thread.roleCtl p L) hσ (show n ≤ k by omega)
        have := (TraceStart.start_bar_first hp hX he hb ⟨s', hs'⟩).2
        simp only [Iface.pre] at this
        rw [this]; simp [hb]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih (by omega)
  obtain ⟨e', he'⟩ := Thread.get_of_lt (X := X) (g := g) hlt
  obtain ⟨j, hj, pc, hjb⟩ := Thread.bar0_before hp hX he' h1
  have hc := Thread.countP_succ (X := X) hjb Iface.isBarEv
  have hm := Thread.countP_mono (X := X) (g := g) Iface.isBarEv (show j + 1 ≤ k + 1 by omega)
  have h3 := hle (k + 1) le_rfl
  simp only [bcnt] at h3 ⊢
  simp only [Iface.isBarEv] at hc
  have : 1 ≤ ((X.tr g).take (j + 1)).countP Iface.isBarEv := by
    rw [hc]; simp
  omega


/-- Off the scan sites, the reference says nothing of the event. -/
theorem expect_triv {d : Correction.Control.D} {ns : Nat} {e : Event}
    (hs : ¬ (ScanSite d.site ∨ d.site = .tiles false)) : Expect p L g (toE d) ns e := by
  rcases d with ⟨site, v, k⟩
  obtain ⟨pc, kind⟩ := e
  simp only [not_or] at hs
  obtain ⟨hs1, hs2⟩ := hs
  cases site <;> simp only [ScanSite, not_true_eq_false] at hs1 <;>
    simp only [Expect, toE, siteE]
  case tiles l => cases l <;> simp_all

/-- The pass of a scan site is its output-warp site's. -/
theorem lateOf_eLate {s : Correction.Site} (hs : ScanSite s ∨ s = .tiles false) :
    eLate (siteE s) = lateOf s := by
  rcases hs with hs | rfl
  · cases s <;> simp only [ScanSite] at hs <;> rfl
  · rfl

/-- The used-K word of the chosen request `i`. -/
theorem ukAddr_eq (hp : Pre p L m) {d : Correction.Control.D} {i : Nat} (hi : i < p.batch)
    (hs : d.site = .uk) (hc : Correction.chosen d.v.sc = W i) :
    TraceCorrSite.scanAddr p L g d = p.usedKBase + 4 * i := by
  have h : p.usedKBase + 4 * p.batch ≤ 2 ^ 64 :=
    hp.ranges ⟨p.usedKBase, 4 * p.batch⟩ (by simp [Params.inputRegions])
  have hb := batch_lt hp
  have hs' : toSigned 32 (r32 (W i)) = i := by
    rw [r32_W (by omega)]; exact toSigned_W (by omega)
  have h4 : toSigned 32 (i32 4) = 4 := by decide
  rcases d with ⟨site, v, k⟩
  simp only at hs hc
  subst hs
  simp only [TraceCorrSite.scanAddr, hc, TraceCorrSite.vb64, hs', h4]
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
    Nat.reducePow]
  omega


/-- **The correction lane's invariant**: at a followed state before an event, `rldw`'s sub-step
is 1, and if the lane's earlier collectives received the scheduled values the state holds the
reference values at the lane's shuffle, ballot and CTA-barrier counts. -/
@[expose] def CInv (p : Params) (L : Launch) (X : Execution) (S : CollSched L) (g : Nat)
    (d : Correction.Control.D) (k : Nat) : Prop :=
  RldwOk d ∧ (k < (X.tr g).length → RecvBefore L X S g k →
    CFits p L g d (shc X g k) (vtc X g k) (bcnt X g k))

theorem cinv {pr : Nat → Nat → Bool} (hp : Pre p L m)
    (hX : Consistent L kernel Assumptions.all m X) (hI : InputWords p X) (hK : InputWordsK p X)
    (hS : Follows L S .correction (corrColl p L pr) (corrTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .correction) :
    ∀ k (d : Correction.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
      CInv p L X S g d k := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .correction)
    (fun d k => CInv p L X S g d k) ?_ ?_
  · intro k s e hσ he h1
    refine ⟨fun st c h => (by cases h), fun hlt _ => ?_⟩
    obtain ⟨h3, h0⟩ := entry_counts hp hX hg hσ he h1
    have hb := entry_bars hp hX hg hσ h1 hlt
    rw [h3, h0, hb]
    exact ⟨0, 0, ⟨rfl, rfl⟩, by simp [Side, IsRound, IsPost, IsPre, lateOf], rfl, rfl⟩
  · intro k d e d' hσ hP he hn
    refine ⟨succ_rldwOk hn, fun hlt hrb => ?_⟩
    have hk : k < (X.tr g).length := by omega
    have hF := hP.2 hk fun i hi => hrb i (by omega)
    have hub := Thread.not_last hX he hlt
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hev := Correction.Control.shape hp hat hinv hc hf hub
    have hcta := cta_eq hp hg
    have hEvE := evE_of hcta hat hinv hc hf hev
    have hcnt := cev_counts hev hub
    have hE : Expect p L g (toE d) (shc X g k) e := by
      by_cases hsc : ScanSite d.site ∨ d.site = .tiles false
      · obtain ⟨r, nv', hFit, hSide, hnv, hnb⟩ := hF
        have hph : phV d.site = 0 := by
          rcases hsc with h | h
          · exact phV_scan h
          · rw [h]; rfl
        have hr' : r = if lateOf d.site then nR p L g else 0 := by
          rcases hsc with h | h
          · exact (side_scan (scanCls_self h)).1 hSide
          · have hcl : ScanCls false 2 d.site := by
              rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            have := (side_scan hcl).1 hSide
            rw [h]
            simpa [lateOf] using this
        refine cexpect hp hI hS hg hr he hFit ?_ hEvE (fun _ => hrb)
        have hl := lateOf_eLate hsc
        rw [colls_eq, hnv, hph]
        show _ = _ + _ + vo p L g (eLate (siteE d.site))
        rw [hl]
        simp only [vo, hr']
        split <;> omega
      · exact expect_triv hsc
    have hs1 := Thread.countP_succ (X := X) he Execution.isShfl
    have hs2 := Thread.countP_succ (X := X) he isVoteE
    have hs3 := Thread.countP_succ (X := X) he Iface.isBarEv
    simp only [shc, vtc, bcnt] at hs1 hs2 hs3 ⊢
    rw [hs1, hs2, hs3]
    change CFits p L g d' (shc X g k + sh e) (vtc X g k + vt e) (bcnt X g k + bb e)
    by_cases hsc : ScanSite d.site
    · have hb0 : bb e = 0 := by rw [hcnt.2.2, scan_cbr hsc]; rfl
      exact cfits_scan hcta hsc hF hE hEvE hb0 ⟨hcnt.1, hcnt.2.1⟩ hn
    by_cases ht : d.site = .tiles false
    · have h3 : sh e = 1 ∧ vt e = 0 ∧ bb e = 0 := by
        rw [hcnt.1, hcnt.2.1, hcnt.2.2, ht]; exact ⟨rfl, rfl, rfl⟩
      exact cfits_tiles hcta ht hF hE h3 hn
    refine cfits_mid hp hsc ht hF ?_ hP.1 hcnt hn
    intro hsu a bs hka
    obtain ⟨bs', hk'⟩ := TraceCorrSite.ev_scan hat hinv hc hf hub (.inr (.inr (.inr hsu)))
    obtain ⟨r, nv', hFit, -⟩ := hF
    have hs0 : (toE d).site = .ready 0 := by
      rcases d with ⟨site, v, kk⟩; simp only at hsu; subst hsu; rfl
    obtain ⟨-, -, -, -, -, -, hch, i, hi, hib⟩ := mid_words hp hs0 hFit
    have ha := ukAddr_eq (g := g) hp (by omega) hsu (hch.trans hi)
    rw [hka] at hk'
    simp only [Kind.rd.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    obtain ⟨pc, kd⟩ := e
    simp only at hka
    subst hka
    rw [ha] at he
    rw [hK g k pc i bs (by omega) he, hi]
    simp only [ukv, r32_W (show i < 2 ^ 32 by have := batch_lt hp; omega),
      toNat_W (show i < 2 ^ 64 by have := batch_lt hp; omega)]


end Trace

/-! ## The correction warps' share of the collective ledger -/

section Ledger
variable {m : Mem0} {X : Execution} {S : CollSched L} {ns nv : Nat} {pr : Nat → Nat → Bool}

/-- **A scan shuffle of a state that holds the reference values is the scheduled one.** -/
theorem cfits_shfl (hp : Pre p L m) {d : Epilogue.D} {pc : Nat} {md : ShflMode} {a r : Value}
    {b c : Nat} {o : Bool} (hF : Fits p L g d ns nv)
    (hev : Epilogue.Ev p L g d ⟨pc, .shfl md a b c r o⟩) :
    ns + nv + vo p L g (eLate d.site) < corrTotal p L g ∧
      corrColl p L pr g (ns + nv + vo p L g (eLate d.site)) = .shfl a ∧
        ∃ x, a = .bits 32 x := by
  cases hs : d.site <;> simp only [Epilogue.Ev, hs] at hev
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
    obtain ⟨h1, h2⟩ := ccolls_round (pr := pr) hp hP hR.1 (j := 0) (by decide) g rfl
    simp only [eLate]
    refine ⟨by omega, ?_, _, rfl⟩
    rw [show ns + nv + vo p L g k.late = n0 + v0 + vo p L g k.late + (7 * r + 0) by omega, h2,
      hw]
    simp [roundColl]
  case up k j =>
    obtain ⟨_, _, h⟩ := hev
    simp only [Kind.shfl.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨r, n0, v0, hP, hR, hns, hnv, -, hRV⟩ := hF
    obtain ⟨h1, h2⟩ := ccolls_round (pr := pr) hp hP hR.1 (j := j.val + 1) (by omega) g rfl
    simp only [eLate]
    refine ⟨by omega, ?_, _, rfl⟩
    rw [show ns + nv + vo p L g k.late = n0 + v0 + vo p L g k.late + (7 * r + (j.val + 1)) by
      omega, h2, partialAt_eq hRV]
    simp [roundColl]
  case total k =>
    obtain ⟨_, _, h⟩ := hev
    simp only [Kind.shfl.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨r, n0, v0, hP, hR, hns, hnv, -, hRV⟩ := hF
    obtain ⟨h1, h2⟩ := ccolls_round (pr := pr) hp hP hR.1 (j := 6) (by omega) g rfl
    simp only [eLate]
    refine ⟨by omega, ?_, _, rfl⟩
    rw [show ns + nv + vo p L g k.late = n0 + v0 + vo p L g k.late + (7 * r + 6) by omega, h2,
      prefixD_eq hRV]
    simp [roundColl]
  case pre l =>
    obtain ⟨_, _, h⟩ := hev
    simp only [Kind.shfl.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨R, n0, v0, hP, hEV, hns, hnv, hRV, hB, h0⟩ := hF
    rw [hB.unique (balOf_balv _)] at h0
    obtain ⟨h1, h2⟩ := passColl_pre (l := laneOf L g) hp hEV.1 hEV.2.2.2.2 h0
    obtain ⟨h3, h4⟩ := ccoll_pass (pr := pr) hp hP h1 g rfl
    simp only [eLate]
    refine ⟨by omega, ?_, _, rfl⟩
    rw [show ns + nv + vo p L g l = n0 + v0 + vo p L g l + (7 * (R + 1) + 1) by omega, h4, h2,
      prefixD_eq hRV]
  case tiles l =>
    obtain ⟨_, _, h⟩ := hev
    simp only [Kind.shfl.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp only [Fits, hs] at hF
    obtain ⟨R, n0, v0, hP, hEV, hns, hnv, hRV, hB, -⟩ := hF
    rw [hB.unique (balOf_balv _)] at hns
    have hsel := selN_pos (balv p (g / L.block) l R)
    obtain ⟨h1, h2⟩ := passColl_tiles (l := laneOf L g) hp hEV.1 hEV.2.2.2.2
    obtain ⟨h3, h4⟩ := ccoll_pass (pr := pr) hp hP h1 g rfl
    simp only [eLate]
    refine ⟨by omega, ?_, _, rfl⟩
    rw [show ns + nv + vo p L g l =
      n0 + v0 + vo p L g l + (7 * (R + 1) + selN (balv p (g / L.block) l R)) by omega, h4,
      h2, hRV.1]

/-- **A scan ballot of a state that holds the reference values is the scheduled one.** -/
theorem cfits_vote (hp : Pre p L m) {d : Epilogue.D} {pc mask : Nat} {a : Bool}
    {bal : BitVec 32} (hF : Fits p L g d ns nv)
    (hev : Epilogue.Ev p L g d ⟨pc, .vote mask a bal⟩) :
    ns + nv + vo p L g (eLate d.site) < corrTotal p L g ∧
      corrColl p L pr g (ns + nv + vo p L g (eLate d.site)) = .vote a ∧ mask = 2 ^ 32 - 1 := by
  cases hs : d.site <;> simp only [Epilogue.Ev, hs] at hev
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
    obtain ⟨h3, h4⟩ := ccoll_pass (pr := pr) hp hP h1 g rfl
    simp only [eLate]
    refine ⟨by omega, ?_, by simp⟩
    rw [show ns + nv + vo p L g l = n0 + v0 + vo p L g l + 7 * (R + 1) by omega, h4, h2,
      Epilogue.votePred, prefixD_eq hRV, hEV.2.2.2.1, hEV.2.1]
    rfl


/-- **The return of a state that holds the reference values is after all its collectives**, and
its pass is whether the first pass picks a tile. -/
theorem cfits_exit (hp : Pre p L m) {d : Epilogue.D} {l : Bool} (hF : Fits p L g d ns nv)
    (hs : d.site = .exit l) :
    corrTotal p L g ≤ ns + nv + vo p L g l ∧ picks p (g / L.block) = l := by
  simp only [Fits, hs] at hF
  obtain ⟨n0, v0, hP, R, hE, h⟩ := hF
  obtain ⟨h1, h2⟩ := passStart_pos hp hP
  obtain rfl := endR_eq hp hE
  rcases h with ⟨hgx, hns, hnv⟩ | ⟨bal, hB, hgx, hns, hnv, hnp⟩
  · have hv : votes p (g / L.block) l = false := by simp [votes, hgx]
    cases l
    · have hk : picks p (g / L.block) = false := by simp [picks, hv]
      simp only [corrTotal, vo, passLen, hk, hv, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      exact ⟨by omega, trivial⟩
    · simp only [corrTotal, vo, passLen, h2 rfl, hv, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      exact ⟨by omega, trivial⟩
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
      simp only [corrTotal, vo, passLen, hk, hv, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      exact ⟨by omega, trivial⟩
    · simp only [corrTotal, vo, passLen, h2 rfl, hv, ↓reduceIte] at h1 ⊢
      exact ⟨by omega, trivial⟩


/-- **A rescale ballot is scheduled**: its ordinal is in the rounds' ballots. -/
theorem cfits_rvote (hp : Pre p L m) {d : Correction.Control.D} {st : Fin 2} {nb : Nat}
    (hs : d.site = .rvote st) (hF : CFits p L g d ns nv nb) :
    ns + nv < corrTotal p L g ∧ corrColl p L pr g (ns + nv) = .vote (pr g (ns + nv)) := by
  obtain ⟨r, nv', hFit, hSide, hnv, hnb⟩ := hF
  have hs0 : (toE d).site = .ready 0 := by
    rcases d with ⟨site, v, k⟩; simp only at hs; subst hs; rfl
  have hR : IsRound d.site = true := by rw [hs]; rfl
  simp only [Side, hR, ↓reduceIte] at hSide
  obtain ⟨-, hR0, hR1, -⟩ := hSide
  simp only [Fits, hs0] at hFit
  obtain ⟨R, bal, ⟨hC, hns, hnv'⟩, -, -⟩ := hFit
  obtain ⟨rfl, rfl, hk⟩ := picked_eq hp hC.1
  have hv : votes p (g / L.block) false = true := by
    simp only [picks, Bool.and_eq_true] at hk; exact hk.1
  have hn := nR_of_ge (p := p) (L := L) (g := g) hR0
  have hph : phV d.site = st.val := by rw [hs]; rfl
  have hst := st.isLt
  have hpos : ns + nv = 3 + passLen p (g / L.block) false + (2 * r + st.val) := by
    simp only [passLen, hv, ↓reduceIte]
    omega
  obtain ⟨h1, h2⟩ := corrColl_rvote (p := p) (L := L) (g := g) (pr := pr)
    (i := 2 * r + st.val) (by omega)
  rw [hpos]
  refine ⟨?_, h2⟩
  simp only [corrTotal, hk, ↓reduceIte]
  omega

/-- The ballot predicate of lane `g`'s collective of ordinal `n` in `X` (`false` if none): the
rescale ballots' data predicates, for `corrColl`. -/
@[expose] noncomputable def votePredX (X : Execution) (g n : Nat) : Bool := by
  classical
  exact decide (∃ i pc mask bal, X.get (g, i) = some ⟨pc, .vote mask true bal⟩ ∧
    colls X g i = n)

/-- Two collectives of a lane at one ordinal are one event. -/
theorem colls_inj {i j : Nat} {e f : Event} (he : X.get (g, i) = some e)
    (hf : X.get (g, j) = some f) (hce : isColl e = true) (hcf : isColl f = true)
    (h : colls X g i = colls X g j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := Thread.countP_succ (X := X) he isColl
    have h2 := Thread.countP_mono (X := X) (g := g) isColl (show i + 1 ≤ j by omega)
    simp only [colls, hce, ↓reduceIte] at h1 h
    omega
  · have h1 := Thread.countP_succ (X := X) hf isColl
    have h2 := Thread.countP_mono (X := X) (g := g) isColl (show j + 1 ≤ i by omega)
    simp only [colls, hcf, ↓reduceIte] at h1 h
    omega

/-- **`votePredX` is the lane's own ballot predicate.** -/
theorem votePredX_spec {i pc mask : Nat} {a : Bool} {bal : BitVec 32}
    (he : X.get (g, i) = some ⟨pc, .vote mask a bal⟩) : votePredX X g (colls X g i) = a := by
  classical
  unfold votePredX
  cases a
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro i' pc' mask' bal' he' hc
    have := colls_inj he' he rfl rfl hc
    subst this
    rw [he] at he'
    simp at he'
  · simp only [decide_eq_true_eq]
    exact ⟨i, pc, mask, bal, he, rfl⟩


/-- At a site off the rounds and the final stage, the ballots are the passes' only. -/
theorem pass_pos {d : Correction.Control.D} {nb : Nat} (hF : CFits p L g d ns nv nb)
    (h1 : IsRound d.site = false) (h2 : IsPost d.site = false) (h3 : IsPre d.site = false) :
    ∃ nv', Fits p L g (toE d) ns nv' ∧ nv = nv' + vo p L g (lateOf d.site) := by
  obtain ⟨r, nv', hFit, hSide, hnv, -⟩ := hF
  simp only [Side, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hSide
  have hph : phV d.site = 0 := by
    rcases d with ⟨site, v, k⟩; cases site <;> simp_all [IsRound, phV]
  refine ⟨nv', hFit, ?_⟩
  simp only [vo]
  split <;> simp_all

theorem cshfl_scan {s : Correction.Site} (h : cshfl s = true) :
    IsRound s = false ∧ IsPost s = false ∧ IsPre s = false ∧ eLate (siteE s) = lateOf s := by
  cases s <;> simp only [cshfl, reduceCtorEq] at h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem evE_shfl {d : Correction.Control.D} {e : Event} (h : cshfl d.site = true)
    (hE : EvE p L g (toE d) e) : Epilogue.Ev p L g (toE d) e := by
  rcases d with ⟨site, v, k⟩
  cases site <;> simp only [cshfl, reduceCtorEq] at h <;> exact hE

theorem cev_mode {d : Correction.Control.D} {pc : Nat} {md : VoteMode} {mask : Nat}
    {a v : Bool} : ¬ Correction.Control.Ev p L g d ⟨pc, .voteMode md mask a v⟩ := by
  intro hev
  rcases d with ⟨site, v', k⟩
  cases site <;> simp [Correction.Control.Ev, Correction.Control.D.scheduler, Correction.Ev,
    Correction.rdOrUb] at hev

/-- The reference values, the event table and the counts at an event of a correction state. -/
theorem cfits_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hK : InputWordsK p X)
    (hS : Follows L S .correction (corrColl p L pr) (corrTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .correction) {i : Nat} {d : Correction.Control.D}
    {e : Event}
    (hσ : Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.correction, d⟩)))
    (hrb : RecvBefore L X S g i) (he : X.get (g, i) = some e) (hub : ∀ f, e.kind ≠ .ub f) :
    CFits p L g d (shc X g i) (vtc X g i) (bcnt X g i) ∧ Correction.Control.Ev p L g d e ∧
      EvE p L g (toE d) e ∧
      sh e = (if cshfl d.site then 1 else 0) ∧ vt e = (if cvt d.site then 1 else 0) ∧
      bb e = (if cbr d.site then 1 else 0) := by
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have hF := (cinv (pr := pr) hp hX hI hK hS hg hr i d hi.le hσ).2 hi hrb
  obtain ⟨t, ins, o', hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hev := Correction.Control.shape hp hat hin hc hf hub
  exact ⟨hF, hev, evE_of (cta_eq hp hg) hat hin hc hf hev, cev_counts hev hub⟩

/-- **The correction warps' share of the collective ledger** (`TraceSched.RoleLedger`), for a
schedule that schedules them as `corrColl` with their own ballot predicates (`votePredX`). -/
theorem roleLedger (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hK : InputWordsK p X)
    (hS : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hpr : ∀ {i pc mask a bal}, X.get (g, i) = some ⟨pc, .vote mask a bal⟩ →
      pr g (colls X g i) = a)
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .correction) :
    RoleLedger p L X S g .correction where
  shfl := by
    intro i d pc md a b c rr o hσ hrb he
    obtain ⟨hF, -, hEvE, hc1, -, -⟩ :=
      cfits_at (pr := pr) hp hX hI hK hS hg hr hσ hrb he (fun f h => by cases h)
    have hsh : cshfl d.site = true := by
      by_contra h; simp [h, sh, Execution.isShfl] at hc1
    obtain ⟨h1, h2, h3, h4⟩ := cshfl_scan hsh
    obtain ⟨nv', hFit, hnv⟩ := pass_pos hF h1 h2 h3
    obtain ⟨k1, k2, k3⟩ := cfits_shfl (pr := pr) hp hFit (evE_shfl hsh hEvE)
    have hpos : colls X g i = shc X g i + nv' + vo p L g (eLate (toE d).site) := by
      rw [colls_eq, hnv]; show _ = _ + _ + vo p L g (eLate (siteE d.site)); rw [h4]; omega
    rw [← hpos] at k1 k2
    obtain ⟨h5, h6⟩ := col_shfl ((col_of hS hg hr k1).trans k2)
    exact ⟨h5, h6.symm, (hS g hg hr).1 ▸ k1, k3⟩
  vote := by
    intro i d pc mask a bal hσ hrb he
    obtain ⟨hF, hev, hEvE, -, hc2, -⟩ :=
      cfits_at (pr := pr) hp hX hI hK hS hg hr hσ hrb he (fun f h => by cases h)
    have hvt : cvt d.site = true := by
      by_contra h; simp [h, vt, isVoteE] at hc2
    rcases d with ⟨site, v, k⟩
    cases site <;> simp only [cvt, reduceCtorEq] at hvt
    case vote l =>
      obtain ⟨nv', hFit, hnv⟩ := pass_pos hF rfl rfl rfl
      obtain ⟨k1, k2, k3⟩ := cfits_vote (pr := pr) hp hFit hEvE
      have hpos : colls X g i =
          shc X g i + nv' + vo p L g (eLate (toE ⟨.vote l, v, k⟩).site) := by
        rw [colls_eq, hnv]; simp only [toE, siteE, eLate, lateOf]; omega
      rw [← hpos] at k1 k2
      obtain ⟨h5, h6⟩ := col_vote ((col_of hS hg hr k1).trans k2)
      exact ⟨h5, k3, h6.symm, (hS g hg hr).1 ▸ k1⟩
    case rvote st =>
      obtain ⟨k1, k2⟩ := cfits_rvote (pr := pr) hp rfl hF
      rw [← colls_eq] at k1 k2
      obtain ⟨h5, h6⟩ := col_vote ((col_of hS hg hr k1).trans k2)
      simp only [Correction.Control.Ev] at hev
      obtain ⟨_, _, hk⟩ := hev
      simp only [Kind.vote.injEq] at hk
      exact ⟨h5, hk.1, (hpr he).symm.trans h6.symm, (hS g hg hr).1 ▸ k1⟩
  mode := by
    intro i d pc md mask a v hσ hrb he
    obtain ⟨t, ins, o', hat, hin, hc, hf⟩ := Thread.fires hp hX he (fun f h => by cases h) hσ
    exact cev_mode (Correction.Control.shape hp hat hin hc hf (fun f h => by cases h))
  exit := by
    intro k d pc hσ hrb he
    obtain ⟨hF, hev, -, -, -, -⟩ :=
      cfits_at (pr := pr) hp hX hI hK hS hg hr hσ hrb he (fun f h => by cases h)
    rcases d with ⟨site, v, kk⟩
    cases site <;> simp [Correction.Control.Ev, Correction.Control.D.scheduler, Correction.Ev,
      Correction.rdOrUb] at hev
    case exit l =>
      obtain ⟨nv', hFit, hnv⟩ := pass_pos hF rfl rfl rfl
      obtain ⟨h1, -⟩ := cfits_exit hp hFit rfl
      rw [(hS g hg hr).1, colls_eq, hnv]
      simp only [lateOf] at h1 ⊢
      omega


/-- **Off the scan, the correction control machine gives up no state** (with `rldw`'s sub-step
and the used-K word read as 32 bits). -/
theorem csucc_keep {d : Correction.Control.D} {e : Event} (hsc : ¬ ScanSite d.site)
    (ht : d.site ≠ .tiles false) (hok : RldwOk d)
    (huk : d.site = .uk → ∀ a bs, e.kind = .rd a bs →
      ∃ x, rebuild 3 bs = .ok (.bits 32 x)) :
    Correction.Control.succ p L g d e ≠ some none := by
  intro h
  rcases d with ⟨site, v, k⟩
  simp only at hsc ht
  cases site <;> simp only [ScanSite, not_true_eq_false] at hsc
  case tiles l => cases l <;> simp_all
  case uk =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [Correction.Control.succ, Correction.succ,
      Correction.Control.D.scheduler, Option.map_none, reduceCtorEq] at h
    rename_i a bs
    obtain ⟨x, hx⟩ := huk rfl a bs rfl
    simp [hx, Correction.word32] at h
  case rldw st c =>
    have hk : k = 1 := by simpa using hok st c rfl
    subst hk
    simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler] at h
  case fst st j hh =>
    simp only [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler] at h
    by_cases h1 : (k : Nat) < 3
    · simp [h1] at h
    by_cases h2 : hh = 0
    · simp [h1, h2] at h
    by_cases h3 : (j : Nat) = 15
    · simp [h1, h2, h3] at h
    · simp [h1, h2, h3] at h
  case rscale | fsum | fmax | fld | fw | wend | rvote | rld =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> (try cases ‹TcKind›) <;> no_stop
  case arr j => fin_cases j <;> no_stop
  case nb j => fin_cases j <;> no_stop
  case lse j => fin_cases j <;> no_stop
  case rarr st j => fin_cases st <;> fin_cases j <;> no_stop
  case fdone st j => fin_cases st <;> fin_cases j <;> no_stop
  all_goals no_stop


/-- The used-K word a `uk` state reads is the chosen request's. -/
theorem uk_read (hp : Pre p L m) (hK : InputWordsK p X) {d : Correction.Control.D} {ns nv' k : Nat}
    (hsu : d.site = .uk) (hFit : Fits p L g (toE d) ns nv') {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : Correction.Control.AtD p L g d t)
    (hinv : (Correction.Control.code p L g).inv d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) (he : X.get (g, k) = some e) :
    ∀ a bs, e.kind = .rd a bs →
      rebuild 3 bs = .ok (.bits 32 (ukv p (chosen1 p (g / L.block)))) := by
  intro a bs hka
  obtain ⟨bs', hk'⟩ := TraceCorrSite.ev_scan hat hinv hc hf hub (.inr (.inr (.inr hsu)))
  have hs0 : (toE d).site = .ready 0 := by
    rcases d with ⟨site, v, kk⟩; simp only at hsu; subst hsu; rfl
  obtain ⟨-, -, -, -, -, -, hch, i, hi, hib⟩ := mid_words hp hs0 hFit
  have ha := ukAddr_eq (g := g) hp (by omega) hsu (hch.trans hi)
  rw [hka] at hk'
  simp only [Kind.rd.injEq] at hk'
  obtain ⟨rfl, rfl⟩ := hk'
  obtain ⟨pc, kd⟩ := e
  simp only at hka
  subst hka
  rw [ha] at he
  rw [hK g k pc i bs (by omega) he, hi]
  simp only [ukv, r32_W (show i < 2 ^ 32 by have := batch_lt hp; omega),
    toNat_W (show i < 2 ^ 64 by have := batch_lt hp; omega)]

theorem scan_noCls {s : Correction.Site} (h : ScanSite s) :
    IsRound s = false ∧ IsPost s = false ∧ IsPre s = false :=
  ⟨(scanCls_self h).2.2.1, (scanCls_self h).2.2.2.1, (scanCls_self h).2.2.2.2.1⟩

/-- **The correction warps keep their lanes** (given the schedule and the launch words). -/
theorem keepsAtR (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hK : InputWordsK p X)
    (hS : Follows L S .correction (corrColl p L pr) (corrTotal p L)) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .correction) : KeepsAtR p L X S g .correction := by
  intro k d e hσ hrb he hw hn
  change Correction.Control.succ p L g d e = some none at hn
  have hk := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hok, hF'⟩ := cinv (pr := pr) hp hX hI hK hS hg hr k d hk.le hσ
  have hF := hF' hk hrb
  have hcta := cta_eq hp hg
  by_cases hu : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hu
    obtain ⟨pc, kd⟩ := e
    simp only at hf
    subst hf
    by_cases hsc : ScanSite d.site
    · obtain ⟨site, v, kk⟩ := d
      simp only at hsc
      cases site <;> simp only [ScanSite] at hsc
      all_goals (try (rename_i j; fin_cases j))
      all_goals simp [Correction.Control.succ, Correction.succ, Correction.passStart,
        Correction.D.ite] at hn
    by_cases ht : d.site = .tiles false
    · obtain ⟨site, v, kk⟩ := d
      simp only at ht
      subst ht
      simp [Correction.Control.succ, Correction.succ] at hn
    exact csucc_keep hsc ht hok (fun _ a bs h => by cases h) hn
  push Not at hu
  obtain ⟨t, ins, o', hat, hin, hc, hf⟩ := Thread.fires hp hX he hu hσ
  have hev := Correction.Control.shape hp hat hin hc hf hu
  have hEvE := evE_of hcta hat hin hc hf hev
  by_cases hsh : ∃ pc md a b c recv ok, e = ⟨pc, .shfl md a b c recv ok⟩
  · obtain ⟨pc, md, a, b, c, recv, ok, rfl⟩ := hsh
    obtain ⟨x, rfl⟩ := hw pc md a b c recv ok rfl
    by_cases hsc : ScanSite d.site
    · obtain ⟨site, v, kk⟩ := d
      simp only at hsc
      cases site <;> simp only [ScanSite] at hsc
      case up k' j =>
        fin_cases j <;> simp [Correction.Control.succ, Correction.succ, Correction.word32,
          Correction.Control.D.scheduler] at hn
      case tiles l =>
        subst hsc
        simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler] at hn
      case arr j =>
        fin_cases j
        · exact hsc.elim
        · simp [Correction.Control.succ, Correction.succ, Correction.passStart,
            Correction.D.ite] at hn
      all_goals simp [Correction.Control.succ, Correction.succ, Correction.word32,
        Correction.Control.D.scheduler] at hn
    by_cases ht : d.site = .tiles false
    · obtain ⟨site, v, kk⟩ := d
      simp only at ht
      subst ht
      simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler,
        Option.map_eq_some_iff] at hn
    exact csucc_keep hsc ht hok (fun _ a bs h => by cases h) hn
  push Not at hsh
  by_cases hsc : ScanSite d.site
  · have hm : Correction.Control.succ p L g d e =
        (Correction.succ p L g d.scheduler e).map (Option.map Correction.Control.erase) := by
      rcases d with ⟨site, v, kk⟩
      apply succ_map <;> intros <;> intro h <;> simp only at h <;> subst h <;>
        simp only [ScanSite] at hsc
    rw [hm] at hn
    have hn2 : Correction.succ p L g d.scheduler e = some none := by
      rcases hx : Correction.succ p L g d.scheduler e with _ | _ | x <;> rw [hx] at hn <;>
        simp at hn
    have hcomm := succ_commD (p := p) hcta (d := d.scheduler) (e := e) hsc
    rw [hn2, toE_scheduler] at hcomm
    obtain ⟨h1, h2, h3⟩ := scan_noCls hsc
    obtain ⟨nv', hFit, hnv⟩ := pass_pos hF h1 h2 h3
    have hE : Expect p L g (toE d) (shc X g k) e := by
      refine cexpect (pr := pr) hp hI hS hg hr he hFit ?_ hEvE fun hcl => ?_
      · rw [colls_eq, hnv]
        show _ = _ + _ + vo p L g (eLate (siteE d.site))
        rw [lateOf_eLate (.inl hsc)]
        omega
      · exfalso
        obtain ⟨pc, kd⟩ := e
        cases kd <;> simp [isColl] at hcl
        · exact hsh pc _ _ _ _ _ _ rfl
        · obtain ⟨site, v, kk⟩ := d
          cases site <;> simp only [ScanSite] at hsc <;>
            simp [Correction.succ, Correction.passStart, Correction.D.ite] at hn2
          all_goals (try (rename_i j; fin_cases j))
          all_goals simp_all [Correction.succ, Correction.passStart, Correction.D.ite]
    exact next_ne hFit hE (by simpa using hcomm)
  by_cases ht : d.site = .tiles false
  · obtain ⟨site, v, kk⟩ := d
    simp only at ht
    subst ht
    obtain ⟨pc, kd⟩ := e
    simp only [Correction.Control.Ev, Correction.Control.D.scheduler, Correction.Ev] at hev
    obtain ⟨r, ok, hk'⟩ := hev
    subst hk'
    exact hsh pc _ _ _ _ _ _ rfl
  refine csucc_keep hsc ht hok (fun hsu a bs hka => ?_) hn
  obtain ⟨r, nv', hFit, -⟩ := hF
  exact ⟨_, uk_read hp hK hsu hFit hat hin hc hf hu he a bs hka⟩


/-- **The correction warps shuffle 32-bit words** (`Thread.ShflOperand`). -/
theorem shflOperand (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    Thread.ShflOperand p L X g .correction := by
  intro k d pc md a b c recv ok hσ he
  obtain ⟨t, ins, o', hat, hin, hc, hf⟩ := Thread.fires hp hX he (fun f h => by cases h) hσ
  have hev := Correction.Control.shape hp hat hin hc hf (fun f h => by cases h)
  rcases d with ⟨site, v, k'⟩
  cases site <;> simp [Correction.Control.Ev, Correction.Control.D.scheduler, Correction.Ev,
    Correction.rdOrUb] at hev
  all_goals first
    | exact ⟨_, hev.2.1⟩

end Ledger

section Poll
variable {m : Mem0} {X : Execution} {S : CollSched L} {pr : Nat → Nat → Bool}

/-- The poll sites of the correction control machine. -/
@[expose] def PollSite : Correction.Site → Prop
  | .fw _ _ | .wend _ => True
  | _ => False

/-- The parity of a poll site of CTA `c`'s correction lanes: the stage's O-full poll 0, its
free poll 1, the end's free poll 0 after a tile (the stage-1 free object's second phase) and 1
without. -/
@[expose] def corrPar (p : Params) (c : Nat) : Correction.Site → Nat
  | .fw _ k => k.val
  | .wend _ => if picks p c then 0 else 1
  | _ => 0

theorem cev_poll {d : Correction.Control.D} {e : Event} (hev : Correction.Control.Ev p L g d e)
    {ml : Loc} {par : Nat} {ok acq : Bool} {sc : MbarScope}
    (hk : e.kind = .wait ml par ok acq sc) :
    PollSite d.site ∧ ml = Correction.bl L g (Correction.pollOff d.site) ∧
      par = Correction.pollPar d.site := by
  rcases d with ⟨site, v, k⟩
  cases site <;> simp [Correction.Control.Ev, Correction.Control.D.scheduler, Correction.Ev,
    Correction.rdOrUb, hk] at hev
  all_goals exact ⟨trivial, hev.1, hev.2.1⟩

/-- Poll sites at one program counter are one site's polls. -/
theorem pollOff_pc {s s' : Correction.Site} (hs : PollSite s) (hs' : PollSite s')
    (h : s.pc = s'.pc) : Correction.pollOff s = Correction.pollOff s' := by
  cases s <;> simp only [PollSite] at hs <;> cases s' <;> simp only [PollSite] at hs' <;>
    simp only [Correction.Site.pc] at h
  case fw.fw st k st' k' =>
    have h1 := st.isLt; have h2 := k.isLt; have h3 := st'.isLt; have h4 := k'.isLt
    obtain rfl : st = st' := Fin.ext (by omega)
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  case fw.wend st k l =>
    have h1 := st.isLt; have h2 := k.isLt
    omega
  case wend.fw l st k =>
    have h1 := st.isLt; have h2 := k.isLt
    omega
  case wend.wend l l' => rfl

/-- **The correction warps' polls at one position are of one object** (`Facts.PollOrd`,
vacuously). -/
theorem pollOrd (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    Facts.PollOrd p L X .correction := by
  intro g h k k' pc ml ml' par par' ok ok' acq acq' sc sc' hg hh _ hw hq hq' he he' hne _
  exfalso
  apply hne
  obtain ⟨-, d, hσ⟩ := hq
  obtain ⟨-, d', hσ'⟩ := hq'
  obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he (fun f h => by cases h) hσ
  obtain ⟨t', ins', o', hat', hin', hc', hf'⟩ :=
    Thread.fires hp hX he' (fun f h => by cases h) hσ'
  have hpc := PTX.Proof.fires_event_pc hf
  have hpc' := PTX.Proof.fires_event_pc hf'
  obtain ⟨hs, h1, -⟩ :=
    cev_poll (Correction.Control.shape hp hat hin hc hf (fun f h => by cases h))
    rfl
  obtain ⟨hs', h2, -⟩ :=
    cev_poll (Correction.Control.shape hp hat' hin' hc' hf' (fun f h => by cases h)) rfl
  have hoff := pollOff_pc hs hs' (by simp only at hpc hpc'; rw [← hpc, ← hpc'])
  rw [h1, h2, hoff]
  have hc0 : g / L.block = h / L.block := hw.1.2.2
  simp only [Correction.bl, hc0]

/-- **The correction warps' poll schedule** (`Facts.PollRow`): the poll at a site's program
counter is of the site's object with `corrPar`. -/
theorem pollRow (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hK : InputWordsK p X)
    (hS : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    {R : Nat × Nat → Nat → Nat → Loc × Nat}
    (hR : ∀ c w n s, 8 ≤ w → w < 12 → PollSite s →
      R (c, w) s.pc n = (⟨.shared, c, L.sharedBase + Correction.pollOff s⟩, corrPar p c s)) :
    Facts.PollRow p L X S R .correction := by
  intro g k pc ml par ok acq sc hg hq hrb he
  obtain ⟨hr, d, hσ⟩ := hq
  have hw : 8 ≤ Thread.warp L g ∧ Thread.warp L g < 12 := by
    unfold Role.ofWarp at hr; split_ifs at hr; omega
  obtain ⟨hF, hev, -⟩ :=
    cfits_at (pr := pr) hp hX hI hK hS hg hr hσ (hrb k) he (fun f h => by cases h)
  obtain ⟨hs, rfl, rfl⟩ := cev_poll hev rfl
  have hpc := PTX.Proof.fires_event_pc
    (Thread.fires hp hX he (fun f h => by cases h) hσ).choose_spec.choose_spec.choose_spec.2.2.2
  simp only at hpc
  rw [hpc, hR _ _ _ _ hw.1 hw.2 hs]
  simp only [Correction.bl, Iface.cta, Prod.mk.injEq, true_and]
  rcases d with ⟨site, v, kk⟩
  cases site <;> simp only [PollSite] at hs
  case fw st j => simp [corrPar, Correction.pollPar]; omega
  case wend l =>
    obtain ⟨nv', hFit, -⟩ := pass_pos hF rfl rfl rfl
    obtain ⟨-, hpk⟩ := cfits_exit hp hFit rfl
    simp only [corrPar, Correction.pollPar, hpk]
    cases l <;> rfl

end Poll

section Bar
variable {m : Mem0} {X : Execution} {S : CollSched L} {pr : Nat → Nat → Bool}

/-- **The correction warps' CTA-barrier schedule**: the startup's `bar.sync 0`, barrier 2, and
with a tile the two named barriers with the softmax warp before the rounds, one pair per round
and one final pair, then the `bar.arrive 2`. -/
@[expose] def corrBar (p : Params) (L : Launch) (c w n : Nat) : Kind :=
  if n = 0 then .bar Iface.barStart none .sync
  else if n = 1 then .bar 2 (some 416) .sync
  else if picks p c = true ∧ n < 6 + 2 * nR p L (c * L.block) then
    .bar (Iface.statId ((n - 2) % 2) (w % 4)) (some 64) .sync
  else .bar 2 (some 416) .arrive

theorem nR_block (hp : Pre p L m) (g : Nat) : nR p L g = nR p L (g / L.block * L.block) := by
  apply nR_cta
  have : 0 < L.block := by rw [hp.block]; norm_num
  rw [Nat.mul_div_cancel _ this]

theorem nbW_toNat (hp : Pre p L m) (k : Fin 2) :
    (Correction.nbW L g k).toNat = Iface.statId k.val (g % L.block / 32 % 4) := by
  have hb : g % L.block < 512 := by rw [hp.block]; exact Nat.mod_lt _ (by norm_num)
  have ha : g % L.block / 32 < 2 ^ 32 := by omega
  have h3 : andi (W (g % L.block / 32)) 3 = W (g % L.block / 32 % 4) :=
    andi_W_low (k := 2) ha (by norm_num)
  have hm : g % L.block / 32 % 4 < 4 := Nat.mod_lt _ (by norm_num)
  fin_cases k
  · simp only [Correction.nbW, Correction.nb0W, W] at h3 ⊢
    rw [h3, show (3 : Int) = ((3 : Nat) : Int) by rfl, addi_W (by norm_num) (by omega),
      toNat_W (by omega)]
    simp [Iface.statId]
    omega
  · simp only [Correction.nbW, Correction.nb1W, W] at h3 ⊢
    rw [h3, show (7 : Int) = ((7 : Nat) : Int) by rfl, addi_W (by norm_num) (by omega),
      toNat_W (by omega)]
    simp [Iface.statId]
    omega


theorem mid_picks (hp : Pre p L m) {d : Correction.Control.D} {ns nv : Nat}
    (hs : (toE d).site = .ready 0) (hF : Fits p L g (toE d) ns nv) :
    picks p (g / L.block) = true := by
  simp only [Fits, hs] at hF
  obtain ⟨R, bal, ⟨⟨hP, -⟩, -⟩, -⟩ := hF
  exact (picked_eq hp hP).2.2

/-- **The correction warps' CTA-barrier schedule** (`Facts.BarRow`) is `corrBar`. -/
theorem barRow (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hK : InputWordsK p X)
    (hS : Follows L S .correction (corrColl p L pr) (corrTotal p L)) :
    Facts.BarRow p L X S (corrBar p L) .correction := by
  intro g k e hg hq hrb he hb
  obtain ⟨hr, d, hσ⟩ := hq
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by
    obtain ⟨pc, kd⟩ := e; simp only at h; subst h; simp [Iface.isBarEv] at hb
  obtain ⟨hF, hev, -, -, -, hb3⟩ := cfits_at (pr := pr) hp hX hI hK hS hg hr hσ (hrb k) he hub
  have hcb : cbr d.site = true := by
    by_contra h; simp [h, bb, hb] at hb3
  have hnbk := hF
  obtain ⟨r, nv', hFit, hSide, hnv, hnb⟩ := hnbk
  have hbc : (Iface.pre X g k).countP Iface.isBarEv = baseB d.site + 2 * r := hnb
  rw [hbc]
  have hnR := nR_block (p := p) (L := L) hp g
  have hcta : Iface.cta L g = g / L.block := rfl
  rw [hcta]
  unfold corrBar
  rw [← hnR]
  rcases d with ⟨site, v, kk⟩
  cases site <;> simp only [cbr, reduceCtorEq] at hcb <;>
    simp only [Correction.Control.Ev, Correction.Control.D.scheduler, Correction.Ev] at hev
  case bar1 =>
    simp only [Side, IsRound, IsPost, IsPre, lateOf, Bool.false_eq_true, ↓reduceIte] at hSide
    subst hSide
    rw [hev]; simp [baseB]
  case nb j =>
    simp only [Side, IsRound, IsPost, IsPre, Bool.false_eq_true, ↓reduceIte] at hSide
    obtain ⟨-, rfl⟩ := hSide
    have hpk := mid_picks hp rfl hFit
    rw [hev, nbW_toNat hp]
    have := j.isLt
    simp only [baseB, hpk, Correction.barK, Thread.warp]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · simp only [Kind.bar.injEq, Iface.statId, and_true]
      omega
    · exfalso
      apply h3
      exact ⟨trivial, by omega⟩
  case rbar st =>
    simp only [Side, IsRound, ↓reduceIte] at hSide
    obtain ⟨-, hR0, hR1, -⟩ := hSide
    have hpk := mid_picks hp rfl hFit
    have hn := nR_of_ge (p := p) (L := L) (g := g) hR0
    rw [hev, nbW_toNat hp]
    have := st.isLt
    simp only [baseB, hpk, Correction.barK, Thread.warp]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · simp only [Kind.bar.injEq, Iface.statId, and_true]
      omega
    · exfalso
      apply h3
      exact ⟨trivial, by omega⟩
  case fbar st =>
    simp only [Side, IsRound, IsPost, Bool.false_eq_true, ↓reduceIte] at hSide
    obtain ⟨-, hr⟩ := hSide
    have hpk := mid_picks hp rfl hFit
    rw [hev, nbW_toNat hp]
    have := st.isLt
    simp only [baseB, hpk, Correction.barK, Thread.warp]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · simp only [Kind.bar.injEq, Iface.statId, and_true]
      omega
    · exfalso
      apply h3
      exact ⟨trivial, by omega⟩
  case barEnd l =>
    obtain ⟨nv'', hFit', -⟩ := pass_pos (⟨r, nv', hFit, hSide, hnv, hnb⟩ :
      CFits p L g ⟨.barEnd l, v, kk⟩ _ _ _) rfl rfl rfl
    obtain ⟨-, hpk⟩ := cfits_exit hp hFit' rfl
    simp only [Side, IsRound, IsPost, IsPre, lateOf, Bool.false_eq_true, ↓reduceIte] at hSide
    rcases hev with hev | ⟨f, hf⟩
    · rw [hev]
      subst hSide
      cases l
      · simp [baseB, hpk]
      · simp [baseB, hpk]; omega
    · exact absurd hf (hub f)

end Bar

/-! ## The rounds of the CTA's tile -/

section Tile
variable {m : Mem0}

theorem ceil128_W {a : Nat} (ha : a < 2 ^ 31) : Correction.ceil128 (W a) = W ((a + 127) / 128) := by
  have h2 : shrs (W a) 31 = W 0 := by
    rw [show (31 : Int) = ((31 : Nat) : Int) from rfl, toNat_shrs_W ha (by omega),
      Nat.div_eq_of_lt ha]
  have h3 : shru (W 0) 25 = W 0 := by decide
  have h4 : add32 (W a) (W 0) = W a := by rw [add32_W (by omega)]; rfl
  have h5 : shrs (W a) 7 = W (a / 128) := by
    rw [show (7 : Int) = ((7 : Nat) : Int) from rfl, toNat_shrs_W ha (by omega)]; rfl
  have h6 : andi (W a) (-128) = W (a - a % 128) := andi_W_neg (k := 7) (by omega) (by omega)
  simp only [Correction.ceil128, h2, h3, h4, h5, h6, scmpi_gt_neg1_W ha,
    scmp_ne_b_W (show a < 2 ^ 32 by omega) (show a - a % 128 < 2 ^ 32 by omega),
    Bool.true_and, sel]
  split
  · rw [show i32 1 = W 1 from rfl, add32_W (by omega)]
    congr 1
    rename_i h
    simp only [decide_eq_true_eq] at h
    omega
  · rw [i32_zero, add32_W (by omega)]
    congr 1
    rename_i h
    simp only [decide_eq_true_eq, not_not] at h
    omega

/-- A word whose `+ 2 ^ 30` is `2 ^ 30 + n` (`n < 2 ^ 30`) is `n`. -/
theorem addi30_inv {x : BitVec 64} {n : Nat} (hx : x.toNat < 2 ^ 32) (hn : n < 2 ^ 30)
    (h : addi x 1073741824 = W (2 ^ 30 + n)) : x = W n := by
  have hx' : x = W x.toNat := eq_W x
  rw [hx', addi_Wm (by norm_num) (by norm_num)] at h
  have h1 := congrArg BitVec.toNat h
  have h2 : ((1073741824 : Int)).toNat = 2 ^ 30 := by norm_num
  rw [h2, toNat_W (by omega), toNat_W (by omega)] at h1
  apply BitVec.eq_of_toNat_eq
  rw [toNat_W (by omega)]
  omega

theorem shl_lt (x : BitVec 64) (n : Int) : (shl x n).toNat < 2 ^ 32 := by
  unfold shl
  split
  · simp
  · exact trunc_lt _

/-- **The rescale loop's blocks are the tile's K/V blocks**: for a CTA with tile `t`, the
correction warps' reference blocks are `t.n` (`tileBlocks` of the tile). -/
theorem corr_blocks (hp : Pre p L m) (hg : g < L.threads) {t : Iface.Tile}
    (ht : Thread.tileMap p L (g / L.block) = some t) : refBlocks p L g = W t.n := by
  have hc : g / L.block < L.grid := by
    have hbl := hp.block
    have hth : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
  obtain ⟨hPk, hch, hW, ht', -, -, hco⟩ := (scan_tile hp hc).1 t ht
  obtain ⟨hrow, -, -, -⟩ := hco g rfl
  obtain ⟨hb, hlo, hhi⟩ := hW
  obtain ⟨hv1, -⟩ := Epilogue.assignedCoordinates_valid hp hlo hhi
  obtain ⟨hq01, hqk, hk31⟩ := hp.lengths t.batch hb
  have hbb := batch_lt hp
  have hq1 := qOffset_lt hp (show t.batch + 1 ≤ p.batch by omega)
  have hrowt : t.row = 256 * (Epilogue.assignedCoordinates p t.batch (g / L.block)).1 := by
    rw [ht']; rfl
  have hn : t.n = Thread.tileBlocks p t.batch
      (Epilogue.assignedCoordinates p t.batch (g / L.block)).1 := by rw [ht']; rfl
  set tile := (Epilogue.assignedCoordinates p t.batch (g / L.block)).1 with htile
  have hcoE : (Correction.coords p L g (schedRef p (g / L.block))).row =
      (Epilogue.coords p L g (chosenD p (g / L.block) (endR p (g / L.block) false)
        (balv p (g / L.block) false (endR p (g / L.block) false)))).row := by
    simp only [Correction.coords, Epilogue.coords, schedRef, chosenD, cta_eq hp hg]
  have hX : shl (Correction.rowOff p L g (schedRef p (g / L.block))) 8 = W t.row := by
    apply addi30_inv (shl_lt _ _) (by unfold Params.qLength at hv1; omega)
    rw [← hrow, ← hcoE]
    rfl
  have hc1 : chosen1 p (g / L.block) = W t.batch := hch
  have hukw : ukv p (chosen1 p (g / L.block)) = W (p.kLength t.batch) := by
    simp only [ukv, hc1, r32_W (show t.batch < 2 ^ 32 by omega),
      toNat_W (show t.batch < 2 ^ 64 by omega)]
  have hc0 : (schedRef p (g / L.block)).c0 = W (p.qOffset t.batch) := by
    simp only [schedRef]; rw [hc1, qv_W hp (by omega)]
  have hc1' : (schedRef p (g / L.block)).c1 = W (p.qOffset (t.batch + 1)) := by
    simp only [schedRef]; rw [hc1, addi1_W (by omega), qv_W hp (by omega)]
  have hql : p.qLength t.batch = p.qOffset (t.batch + 1) - p.qOffset t.batch := rfl
  unfold refBlocks Correction.blocks
  simp only [vRef] at *
  rw [hX, hukw, hc0, hc1', sub32_W (by omega) (by omega), add32_W (by omega),
    sub32_W (by omega) (by omega),
    show (256 : Int) = ((256 : Nat) : Int) from rfl, addi_W (by norm_num) (by omega),
    ceil128_W (by omega), ceil128_W (by omega), min32_W (by omega) (by omega), hn]
  congr 1
  simp only [Thread.tileBlocks]
  rw [hrowt]
  omega


/-- **The rescale rounds of a CTA with tile `t` are `t.n - 1`.** -/
theorem corr_rounds (hp : Pre p L m) (hg : g < L.threads) {t : Iface.Tile}
    (ht : Thread.tileMap p L (g / L.block) = some t) : nR p L g = t.n - 1 := by
  have hb := corr_blocks hp hg ht
  have hc : g / L.block < L.grid := by
    have hth : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
  obtain ⟨-, hok⟩ := Thread.tileOk hp ht
  have hpos := hok.blocks
  obtain ⟨-, b, hW, rfl⟩ := Thread.tileMap_some ht
  have hkl := (hp.lengths b hW.1).2.2
  have hn : (Thread.workTile p (g / L.block) b).n < 2 ^ 31 := by
    simp only [Thread.workTile, Thread.tileBlocks]; omega
  unfold nR
  rw [hb]
  rw [scmpi_s_W .lt (by norm_num) (by norm_num), scmp_lt_W hn (by norm_num)]
  rw [toNat_W (by omega)]
  split <;> simp_all

/-- A CTA whose first pass picks a request has a tile. -/
theorem picked_tile (hp : Pre p L m) {c R : Nat} {bal : BitVec 64} (hc : c < L.grid)
    (hP : Picked p c R bal) : ∃ t, Thread.tileMap p L c = some t := by
  cases h : Thread.tileMap p L c with
  | some t => exact ⟨t, rfl⟩
  | none =>
    exfalso
    have h1 := (scan_tile hp hc).2 h
    obtain ⟨rfl, -, -⟩ := picked_eq hp hP
    rw [hP.2.2.1] at h1
    cases h1

/-- **Every ordinary write of a correction lane is by a lane of a CTA with a tile**
(`TileFacts.wr_tile` for the correction warps): its writes are the final staging and LSE stores,
which follow the first pass's pick. -/
theorem wr_tile (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} {pr : Nat → Nat → Bool} (hI : InputWords p X) (hK : InputWordsK p X)
    (hS : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .correction) (hrb : ∀ k', RecvBefore L X S g k')
    {k pc : Nat} {a : Acc} {bs : List Byte} (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) :
    ∃ t, Thread.tileMap p L (g / L.block) = some t := by
  have hub : ∀ f, (Event.mk pc (.wr a bs)).kind ≠ .ub f := fun f h => by cases h
  have hc : g / L.block < L.grid := by
    have hth : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
  rcases Thread.role_at hp hX ht he hub hr with ⟨s, hs⟩ | ⟨d, hσ⟩
  · rcases TraceStart.start_kind hp hX hg he hub ⟨s, hs⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
  obtain ⟨hF, hev, -⟩ := cfits_at (pr := pr) hp hX hI hK hS hg hr hσ (hrb k) he hub
  obtain ⟨r, nv', hFit, -⟩ := hF
  have hs0 : (toE d).site = .ready 0 := by
    rcases d with ⟨site, v, kk⟩
    cases site <;> simp [Correction.Control.Ev, Correction.Control.D.scheduler, Correction.Ev,
      Correction.rdOrUb] at hev <;> rfl
  simp only [Fits, hs0] at hFit
  obtain ⟨R, bal, ⟨⟨hP, -⟩, -⟩, -⟩ := hFit
  exact picked_tile hp hc hP

end Tile

end Corr
end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScan
