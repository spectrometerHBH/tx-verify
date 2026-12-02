-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Ref.Trace
import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5

public section

/-! # The correction warps' count ledger (`Ref/TraceCorrLedger.lean`)

The count ledger of the correction role on its control machine `Correction.Control.code`: at
every correction state the lane's arrivals on the P-full, credit and ready objects, its
successful polls of the O-full and free objects, its statistics-barrier and barrier-2 arrivals
and its `setmaxnreg` count are closed functions (`cnt`) of the site and the number `r` of
completed rescale rounds (`ledgerU`, `ledger`); and the role's event kinds by site. The trace
facts built on it are in `Ref/TraceCorr.lean`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceCorr
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Thread PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Correction (Site)

noncomputable section
section Ledger

theorem nbW_toNat {L : Launch} {g : Nat} (h1 : 8 ≤ Iface.warp L g) (h2 : Iface.warp L g < 12)
    (k : Fin 2) : (Correction.nbW L g k).toNat = statId k.val (Iface.warp L g - 8) := by
  unfold Iface.warp at h1 h2
  unfold statId Iface.warp
  fin_cases k <;>
  · simp only [Correction.nbW, Correction.nb0W, Correction.nb1W]
    generalize g % L.block / 32 = w at h1 h2 ⊢
    interval_cases w <;> decide

open PTX.Kernels.TmlFa4Fwd.Proof.Correction (Site)

/-- The objects the correction ledger counts. -/
inductive Ob where
  | pF (st : Fin 2) | cr (st : Fin 2) | rd (st : Fin 2) | oF (st : Fin 2) | fr (st : Fin 2)
  | sb (st : Fin 2) | b2 | sm | fence

/-- The event class each object counts. -/
@[expose] def Ob.f (L : Launch) (g : Nat) : Ob → Event → Bool
  | .pF st => arrivesOn ((Mb.pFull st).loc L (cta L g))
  | .cr st => arrivesOn ((Mb.credit st).loc L (cta L g))
  | .rd st => arrivesOn ((Mb.ready st).loc L (cta L g))
  | .oF st => okPoll ((Mb.oFull st).loc L (cta L g))
  | .fr st => okPoll ((Mb.free st).loc L (cta L g))
  | .sb st => Execution.isBarId (statId st.val (Iface.warp L g - 8))
  | .b2 => Execution.isBarId barTmem
  | .sm => fun e => match e.kind with | .setMaxReg .. => true | _ => false
  | .fence => fun e => match e.kind with | .fenceProxy .. => true | _ => false

/-- A count vector. -/
@[expose] def vec (a0 a1 c0 c1 r0 r1 o0 o1 f0 f1 b0 b1 t : Nat)
    (nFence : Nat := r0 + r1) : Ob → Nat
  | .pF 0 => a0 | .pF 1 => a1 | .cr 0 => c0 | .cr 1 => c1 | .rd 0 => r0 | .rd 1 => r1
  | .oF 0 => o0 | .oF 1 => o1 | .fr 0 => f0 | .fr 1 => f1 | .sb 0 => b0 | .sb 1 => b1
  | .b2 => t | .sm => 1 | .fence => nFence

@[expose] def first1 : Ob → Nat := vec 1 1 0 0 0 0 0 0 0 0 0 0 1
@[expose] def final1 (R : Nat) : Ob → Nat := vec (2+R) (2+R) (2+R) (2+R) 1 1 1 1 1 1 (2+R) (2+R) 1

/-- The counts at each site, after `r` completed rescale rounds. -/
@[expose] def cnt : Site → Nat → Ob → Nat
  | .setmax, _ => fun _ => 0
  | .bar1, _ => vec 0 0 0 0 0 0 0 0 0 0 0 0 0
  | .arr 0, _ => vec 0 0 0 0 0 0 0 0 0 0 0 0 1
  | .arr 1, _ => vec 1 0 0 0 0 0 0 0 0 0 0 0 1
  | .word k, R | .down k, R | .up k _, R | .total k, R =>
    if Correction.scanLate k then final1 R else first1
  | .vote l, R | .pre l, R | .tiles l, R | .wend l, R => if l then final1 R else first1
  | .barEnd l, R => if l then vec (2+R) (2+R) (2+R) (2+R) 1 1 1 1 1 2 (2+R) (2+R) 1
    else vec 1 1 0 0 0 0 0 0 0 1 0 0 1
  | .exit l, R => if l then vec (2+R) (2+R) (2+R) (2+R) 1 1 1 1 1 2 (2+R) (2+R) 2
    else vec 1 1 0 0 0 0 0 0 0 1 0 0 2
  | .q0, _ | .q1, _ | .uk, _ | .nb 0, _ => first1
  | .free, _ => vec 1 1 0 0 0 0 0 0 0 0 1 0 1
  | .nb 1, _ => vec 1 1 1 0 0 0 0 0 0 0 1 0 1
  | .rbar 0, r => vec (1+r) (1+r) (1+r) r 0 0 0 0 0 0 (1+r) (1+r) 1
  | .rscale 0, r | .rvote 0, r | .rld 0 _, r | .rldw 0 _, r | .rst 0 _, r | .rwait 0, r
  | .rarr 0 0, r => vec (1+r) (1+r) (1+r) r 0 0 0 0 0 0 (2+r) (1+r) 1
  | .rarr 0 1, r => vec (2+r) (1+r) (1+r) r 0 0 0 0 0 0 (2+r) (1+r) 1
  | .rbar 1, r => vec (2+r) (1+r) (1+r) (1+r) 0 0 0 0 0 0 (2+r) (1+r) 1
  | .rscale 1, r | .rvote 1, r | .rld 1 _, r | .rldw 1 _, r | .rst 1 _, r | .rwait 1, r
  | .rarr 1 0, r => vec (2+r) (1+r) (1+r) (1+r) 0 0 0 0 0 0 (2+r) (2+r) 1
  | .rarr 1 1, r => vec (2+r) (2+r) (1+r) (1+r) 0 0 0 0 0 0 (2+r) (2+r) 1
  | .farr0, R => vec (1+R) (1+R) (1+R) R 0 0 0 0 0 0 (1+R) (1+R) 1
  | .fbar 0, R => vec (1+R) (1+R) (1+R) (1+R) 0 0 0 0 0 0 (1+R) (1+R) 1
  | .fsum 0, R | .fmax 0, R | .farr 0, R =>
    vec (1+R) (1+R) (1+R) (1+R) 0 0 0 0 0 0 (2+R) (1+R) 1
  | .fw 0 0, R => vec (1+R) (1+R) (2+R) (1+R) 0 0 0 0 0 0 (2+R) (1+R) 1
  | .fw 0 1, R => vec (1+R) (1+R) (2+R) (1+R) 0 0 1 0 0 0 (2+R) (1+R) 1
  | .fld 0 _, R | .fwl 0 _, R | .fst 0 _ _, R | .fence 0, R =>
    vec (1+R) (1+R) (2+R) (1+R) 0 0 1 0 1 0 (2+R) (1+R) 1
  | .fdone 0 0, R => vec (1+R) (1+R) (2+R) (1+R) 0 0 1 0 1 0 (2+R) (1+R) 1 1
  | .fdone 0 1, R => vec (2+R) (1+R) (2+R) (1+R) 0 0 1 0 1 0 (2+R) (1+R) 1 1
  | .fbar 1, R => vec (2+R) (1+R) (2+R) (1+R) 1 0 1 0 1 0 (2+R) (1+R) 1
  | .fsum 1, R | .fmax 1, R | .farr 1, R =>
    vec (2+R) (1+R) (2+R) (1+R) 1 0 1 0 1 0 (2+R) (2+R) 1
  | .fw 1 0, R => vec (2+R) (1+R) (2+R) (2+R) 1 0 1 0 1 0 (2+R) (2+R) 1
  | .fw 1 1, R => vec (2+R) (1+R) (2+R) (2+R) 1 0 1 1 1 0 (2+R) (2+R) 1
  | .fld 1 _, R | .fwl 1 _, R | .fst 1 _ _, R | .fence 1, R =>
    vec (2+R) (1+R) (2+R) (2+R) 1 0 1 1 1 1 (2+R) (2+R) 1
  | .fdone 1 0, R => vec (2+R) (1+R) (2+R) (2+R) 1 0 1 1 1 1 (2+R) (2+R) 1 2
  | .fdone 1 1, R => vec (2+R) (2+R) (2+R) (2+R) 1 0 1 1 1 1 (2+R) (2+R) 1 2
  | .lse _, R => final1 R

/-- The sub-step invariant. -/
@[expose] def KOk (d : Correction.Control.D) : Prop := ∀ st c, d.site = .rldw st c → d.k = 1

@[expose] def phase (l : Bool) (R : Nat) : Ob → Nat := if l then final1 R else first1

/-- The scheduler-scan sites and the pass they belong to. -/
@[expose] def scanCls : Site → Option Bool
  | .word k | .down k | .up k _ | .total k => some (Correction.scanLate k)
  | .vote l | .pre l | .tiles l | .wend l => some l
  | _ => none

theorem cnt_scan {s : Site} {l : Bool} (h : scanCls s = some l) (R : Nat) :
    cnt s R = phase l R := by
  cases s <;> simp_all [scanCls, cnt, phase]

theorem kok_of_scan {d : Correction.Control.D} {l : Bool} (h : scanCls d.site = some l) :
    KOk d := by
  intro st c hs; rw [hs] at h; simp [scanCls] at h

@[simp] theorem erase_site (d : Correction.D) : (Correction.Control.erase d).site = d.site := rfl
@[simp] theorem erase_k (d : Correction.D) : (Correction.Control.erase d).k = d.k := rfl
@[simp] theorem erase_scheduler (d : Correction.Control.D) :
    Correction.Control.erase d.scheduler = d := rfl

theorem passStart_cls (late : Bool) (d : Correction.D) :
    scanCls (Correction.passStart p L g late d).site = some late := by
  unfold Correction.passStart Correction.D.ite
  cases late <;> split_ifs <;> simp_all [scanCls, Correction.scanLate]

theorem scanExit_cls (late : Bool) (d : Correction.D) (gx cur : BitVec 64) :
    scanCls (Correction.scanExit p late d gx cur).site = some late := by
  unfold Correction.scanExit Correction.D.ite
  split_ifs <;> simp [scanCls]

theorem loopHead_cls (late : Bool) (d : Correction.D) (grp acc : BitVec 64) :
    scanCls (Correction.loopHead p L g late d grp acc).site = some late := by
  unfold Correction.loopHead Correction.D.ite
  split_ifs
  · exact scanExit_cls late d _ _
  all_goals cases late <;> simp [scanCls, Correction.loopOf, Correction.scanLate]

theorem afterTotal_cls (k : Epilogue.Scan) (d : Correction.D) (x : BitVec 64) :
    scanCls (Correction.afterTotal p L g k d x).site = some (Correction.scanLate k) := by
  unfold Correction.afterTotal Correction.D.ite
  cases k <;> simp only <;> split_ifs <;>
    first | exact scanExit_cls _ _ _ _ | exact loopHead_cls _ _ _ _

variable {p : Params} {L : Launch} {g : Nat}

attribute [local simp] arrivesOn sourceArrive okPoll sourceWaitSuccess Execution.isBarId Tm.bar
  Correction.bl Mb.loc Mb.off cta barTmem statId

theorem afterTiles_site {d d' : Correction.D} {x : BitVec 64}
    (h : Correction.afterTiles p L g d x = some d') :
    (d'.site = .q0 ∨ d'.site = .wend false) ∧ d'.k = 0 := by
  unfold Correction.afterTiles Correction.D.ite at h
  simp only at h
  split_ifs at h <;> (cases h; simp)

theorem enterRounds_site (d : Correction.D) :
    ((Correction.enterRounds p L g d).site = .farr0 ∨
      (Correction.enterRounds p L g d).site = .rbar 0) ∧
      (Correction.enterRounds p L g d).k = 0 := by
  unfold Correction.enterRounds Correction.D.ite
  split_ifs <;> simp

theorem roundEnd_site (d : Correction.D) :
    ((Correction.roundEnd d).site = .farr0 ∨ (Correction.roundEnd d).site = .rbar 0) ∧
      (Correction.roundEnd d).k = 0 := by
  unfold Correction.roundEnd Correction.D.ite
  split_ifs <;> simp

theorem afterVote_site (st : Fin 2) (d : Correction.D) (b : BitVec 64) :
    ((Correction.afterVote st d b).site = .rarr st 0 ∨
      (Correction.afterVote st d b).site = .rld st 0) ∧ (Correction.afterVote st d b).k = 0 := by
  unfold Correction.afterVote Correction.D.ite
  split_ifs <;> simp

theorem passStart_k (late : Bool) (d : Correction.D) :
    (Correction.passStart p L g late d).k = 0 := by
  unfold Correction.passStart Correction.D.ite; split_ifs <;> simp

theorem afterLse0_site (d : Correction.D) :
    (scanCls (Correction.afterLse p L g d 0).site = some true ∨
      (Correction.afterLse p L g d 0).site = .lse 1) ∧ (Correction.afterLse p L g d 0).k = 0 := by
  simp only [Correction.afterLse, Correction.D.ite]
  split_ifs
  · exact ⟨.inl (passStart_cls true d), passStart_k true d⟩
  · simp

theorem afterLse1_site (d : Correction.D) :
    scanCls (Correction.afterLse p L g d 1).site = some true ∧
      (Correction.afterLse p L g d 1).k = 0 := by
  simp only [Correction.afterLse]
  exact ⟨passStart_cls true d, passStart_k true d⟩

theorem afterFinal_site (d : Correction.D) :
    (scanCls (Correction.afterFinal p L g d).site = some true ∨
      (Correction.afterFinal p L g d).site = .lse 0 ∨
      (Correction.afterFinal p L g d).site = .lse 1) ∧ (Correction.afterFinal p L g d).k = 0 := by
  unfold Correction.afterFinal Correction.D.ite
  simp only
  split_ifs
  · exact ⟨.inl (passStart_cls true d), passStart_k true d⟩
  · simp
  · simp

theorem afterTotal_k (k : Epilogue.Scan) (d : Correction.D) (x : BitVec 64) :
    (Correction.afterTotal p L g k d x).k = 0 := by
  unfold Correction.afterTotal Correction.loopHead Correction.scanExit Correction.D.ite
  cases k <;> simp only <;> split_ifs <;> simp

theorem fin2 (st : Fin 2) : st = 0 ∨ st = 1 := by omega

theorem kok_site {d0 : Correction.D} {s : Site} (h : d0.site = s)
    (hs : ∀ st c, s ≠ .rldw st c := by intros; simp) : KOk (Correction.Control.erase d0) :=
  fun st c h' => absurd (h.symm.trans h') (hs st c)

theorem kok_scan {d0 : Correction.D} {l : Bool} (h : scanCls d0.site = some l) :
    KOk (Correction.Control.erase d0) := kok_of_scan h

theorem D.ite_cases (c : Bool) (a b : Correction.D) :
    Correction.D.ite c a b = a ∨ Correction.D.ite c a b = b := by
  unfold Correction.D.ite; split_ifs <;> simp

theorem fin5 (j : Fin 5) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega

theorem tiles_succ {l : Bool} {v : Correction.V} {k : Fin 4} {e : Event} {d0 : Correction.D}
    (h : Correction.succ p L g ⟨.tiles l, v, k⟩ e = some (some d0)) :
    ((l = true ∧ d0.site = .wend true) ∨ (l = false ∧ (d0.site = .q0 ∨ d0.site = .wend false))) ∧
      d0.k = 0 := by
  obtain ⟨pc, kd⟩ := e
  simp only [Correction.succ] at h
  split at h
  · split at h
    · cases l
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨d1, h1, h2⟩ := h
        cases h2
        obtain ⟨h2, h3⟩ := afterTiles_site h1
        exact ⟨.inr ⟨rfl, h2⟩, h3⟩
      · simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨.inl ⟨rfl, rfl⟩, rfl⟩
    · cases h
  · cases h

/-- Closes a count goal `∀ o, cnt s r o + [e counts o] = cnt s' r' o` by cases on `o`. -/
macro "close_cnt" : tactic =>
  `(tactic| (intro o; rcases o with st | st | st | st | st | st | _ | _ | _ <;>
    (try fin_cases st) <;>
    simp [cnt, vec, first1, final1, phase, Ob.f, Correction.Control.erase] <;> omega))

theorem map_erase {o : Option (Option Correction.D)} {d' : Correction.Control.D}
    (h : o.map (Option.map Correction.Control.erase) = some (some d')) :
    ∃ d0, o = some (some d0) ∧ d' = Correction.Control.erase d0 := by
  rcases o with _ | _ | d0
  · cases h
  · cases h
  · simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨d0, rfl, h.symm⟩

theorem word32_eq {v : Value} {f : BitVec 64 → Correction.D} {d : Correction.D}
    (h : Correction.word32 v f = some (some d)) : ∃ x, d = f x := by
  unfold Correction.word32 at h
  split at h
  · exact ⟨_, (Option.some.inj (Option.some.inj h)).symm⟩
  · cases h

/-- Closes a count goal between two scan sites of one pass, for an event that counts nothing. -/
theorem scan_same {s s' : Site} {l : Bool} (h : scanCls s = some l) (h' : scanCls s' = some l)
    {e : Event} (he : ∀ o, Ob.f L g o e = false) (r : Nat) :
    ∀ o, cnt s r o + (if o.f L g e then 1 else 0) = cnt s' r o := by
  intro o; rw [cnt_scan h, cnt_scan h', he o]; rfl

/-- An event outside the correction ledger’s counted classes contributes zero. -/
theorem f_none {e : Event} (h1 : ∀ m tx c rel sc, e.kind ≠ .arrive m tx c rel sc)
    (h2 : ∀ m par ok acq sc, e.kind ≠ .wait m par ok acq sc)
    (h3 : ∀ id cnt md, e.kind ≠ .bar id cnt md)
    (h4 : ∀ inc n t, e.kind ≠ .setMaxReg inc n t)
    (h5 : ∀ k sc, e.kind ≠ .fenceProxy k sc) : ∀ o, Ob.f L g o e = false := by
  obtain ⟨pc, kd⟩ := e
  intro o
  cases kd <;> first
    | (exfalso; exact h1 _ _ _ _ _ rfl) | (exfalso; exact h2 _ _ _ _ _ rfl)
    | (exfalso; exact h3 _ _ _ rfl) | (exfalso; exact h4 _ _ _ rfl)
    | (exfalso; exact h5 _ _ rfl) | (cases o <;> simp [Ob.f])

theorem step_setmax {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.setmax, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.setmax, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (_hk : KOk ⟨.setmax, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt .setmax r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler] at hn
  subst hn
  refine ⟨by simp [KOk, Correction.Control.erase], r, ?_⟩
  obtain ⟨_, _, _, rfl⟩ := hev
  close_cnt

theorem step_bar1 {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.bar1, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.bar1, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (_hk : KOk ⟨.bar1, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt .bar1 r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  simp [Correction.Control.succ, Correction.succ, Correction.Control.D.scheduler] at hn
  subst hn
  refine ⟨by simp [KOk, Correction.Control.erase], r, ?_⟩
  subst hev
  close_cnt

theorem step_word {k : Epilogue.Scan} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.word k, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.word k, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (_hk : KOk ⟨.word k, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.word k) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  rcases hev with ⟨a, bs, rfl⟩ | ⟨f, rfl⟩
  · simp only [Correction.succ, Correction.Control.D.scheduler] at hs
    split at hs
    · obtain ⟨x, rfl⟩ := word32_eq hs
      have hc : scanCls (Site.down k) = some (Correction.scanLate k) := rfl
      exact ⟨kok_of_scan hc, r, scan_same rfl hc (by apply f_none <;> simp) r⟩
    · cases hs
  · simp [Correction.succ, Correction.Control.D.scheduler] at hs

theorem step_arr {k : Fin 2} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.arr k, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.arr k, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.arr k, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.arr k) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
    Correction.arrOff] at hev
  subst hev
  fin_cases k
  · unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    subst hs
    exact ⟨fun _ _ h => by simp at h, r, by close_cnt⟩
  · unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    have hc : scanCls d0.site = some false := hs ▸ passStart_cls false _
    refine ⟨kok_scan hc, r, fun o => ?_⟩
    rw [erase_site, cnt_scan hc]
    revert o
    close_cnt

theorem step_nb {k : Fin 2} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.nb k, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.nb k, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.nb k, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.nb k) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
    Correction.barK] at hev
  rw [nbW_toNat hw.1 hw.2] at hev
  subst hev
  fin_cases k
  · unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    subst hs
    exact ⟨fun _ _ h => by simp at h, r, by close_cnt⟩
  · unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    obtain ⟨hs' | hs', -⟩ := hs ▸ enterRounds_site (p := p) (L := L) (g := g) _
    all_goals
      refine ⟨kok_site hs', 0, ?_⟩
      rw [erase_site, hs']
      close_cnt

theorem step_free {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.free, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.free, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (_hk : KOk ⟨.free, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt .free r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
    Correction.arrOff] at hev
  subst hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
  subst hs
  exact ⟨fun _ _ h => by simp at h, r, by close_cnt⟩

theorem step_rbar {st : Fin 2} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.rbar st, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.rbar st, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.rbar st, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.rbar st) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
    Correction.barK] at hev
  rw [nbW_toNat hw.1 hw.2] at hev
  subst hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
  subst hs
  refine ⟨fun _ _ h => by simp at h, r, ?_⟩
  fin_cases st <;> close_cnt

theorem step_rscale {st : Fin 2} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.rscale st, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.rscale st, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.rscale st, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.rscale st) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  rcases hev with ⟨a, bs, rfl⟩ | ⟨f, rfl⟩
  · simp only [Correction.Control.succ, Option.some.injEq] at hn
    subst hn
    refine ⟨fun _ _ h => by simp at h, r, ?_⟩
    fin_cases st <;> close_cnt
  · simp [Correction.Control.succ] at hn

theorem step_fsum {st : Fin 2} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.fsum st, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.fsum st, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.fsum st, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.fsum st) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  rcases hev with ⟨a, bs, rfl⟩ | ⟨f, rfl⟩
  · simp only [Correction.Control.succ, Option.some.injEq] at hn
    subst hn
    refine ⟨fun _ _ h => by simp at h, r, ?_⟩
    fin_cases st <;> close_cnt
  · simp [Correction.Control.succ] at hn

theorem step_fmax {st : Fin 2} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.fmax st, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.fmax st, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.fmax st, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.fmax st) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  rcases hev with ⟨a, bs, rfl⟩ | ⟨f, rfl⟩
  · simp only [Correction.Control.succ, Option.some.injEq] at hn
    subst hn
    refine ⟨fun _ _ h => by simp at h, r, ?_⟩
    fin_cases st <;> close_cnt
  · simp [Correction.Control.succ] at hn

theorem step_rld {st : Fin 2} {c : Fin 8} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.rld st c, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.rld st c, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.rld st c, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.rld st c) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  rcases hev with ⟨a, vals, sh, rfl⟩ | ⟨f, rfl⟩
  · simp only [Correction.Control.succ, Option.some.injEq] at hn
    subst hn
    refine ⟨fun _ _ _ => rfl, r, ?_⟩
    fin_cases st <;> close_cnt
  · simp [Correction.Control.succ] at hn

theorem step_fld {st : Fin 2} {c : Fin 16} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.fld st c, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.fld st c, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.fld st c, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.fld st c) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  rcases hev with ⟨a, vals, sh, rfl⟩ | ⟨f, rfl⟩
  · simp only [Correction.Control.succ, Option.some.injEq] at hn
    subst hn
    refine ⟨fun _ _ h => by simp at h, r, ?_⟩
    fin_cases st <;> close_cnt
  · simp [Correction.Control.succ] at hn

theorem step_rvote {st : Fin 2} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.rvote st, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.rvote st, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.rvote st, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.rvote st) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev] at hev
  obtain ⟨pred, b, rfl⟩ := hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
  obtain ⟨hs' | hs', -⟩ := hs ▸ afterVote_site st _ (BitVec.ofNat 64 b.toNat)
  all_goals
    refine ⟨kok_site hs', r, ?_⟩
    rw [erase_site, hs']
    fin_cases st <;> close_cnt

theorem step_rldw {st : Fin 2} {c : Fin 8} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.rldw st c, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.rldw st c, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.rldw st c, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.rldw st c) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  have hk1 : kk = 1 := hk st c rfl
  subst hk1
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq, ↓reduceIte] at hs
  subst hs
  refine ⟨fun _ _ h => by simp at h, r, ?_⟩
  rcases hev with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> fin_cases st <;> close_cnt

theorem step_rst {st : Fin 2} {c : Fin 8} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.rst st c, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.rst st c, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.rst st c, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.rst st c) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler] at hs
  split_ifs at hs <;> (try simp only [Option.some.injEq] at hs) <;> subst hs <;>
    refine ⟨fun _ _ h => by simp at h, r, ?_⟩ <;>
    rcases hev with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> fin_cases st <;> close_cnt

theorem step_rwait {st : Fin 2} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.rwait st, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.rwait st, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.rwait st, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.rwait st) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
  subst hs
  refine ⟨fun _ _ h => by simp at h, r, ?_⟩
  rcases hev with rfl | ⟨_, rfl⟩ <;> fin_cases st <;> close_cnt

theorem step_rarr {st : Fin 2} {k : Fin 2} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.rarr st k, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.rarr st k, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.rarr st k, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.rarr st k) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
    Correction.arrOff] at hev
  subst hev
  fin_cases st <;> fin_cases k
  · unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    subst hs
    exact ⟨fun _ _ h => by simp at h, r, by close_cnt⟩
  · unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    subst hs
    exact ⟨fun _ _ h => by simp at h, r, by close_cnt⟩
  · unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    subst hs
    exact ⟨fun _ _ h => by simp at h, r, by close_cnt⟩
  · unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    obtain ⟨hs' | hs', -⟩ := hs ▸ roundEnd_site _
    all_goals
      refine ⟨kok_site hs', r + 1, ?_⟩
      rw [erase_site, hs']
      close_cnt

theorem step_farr0 {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.farr0, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.farr0, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (_hk : KOk ⟨.farr0, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt .farr0 r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
    Correction.arrOff] at hev
  subst hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
  subst hs
  exact ⟨fun _ _ h => by simp at h, r, by close_cnt⟩

theorem step_fbar {st : Fin 2} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.fbar st, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.fbar st, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.fbar st, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.fbar st) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
    Correction.barK] at hev
  rw [nbW_toNat hw.1 hw.2] at hev
  subst hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
  subst hs
  refine ⟨fun _ _ h => by simp at h, r, ?_⟩
  fin_cases st <;> close_cnt

theorem step_farr {st : Fin 2} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.farr st, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.farr st, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.farr st, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.farr st) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
    Correction.arrOff] at hev
  subst hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
  subst hs
  refine ⟨fun _ _ h => by simp at h, r, ?_⟩
  fin_cases st <;> close_cnt

theorem step_fw {st : Fin 2} {k : Fin 2} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.fw st k, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.fw st k, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.fw st k, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.fw st k) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
    Correction.pollOff, Correction.pollPar] at hev
  obtain ⟨ok, rfl⟩ := hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs
    subst hs
    exact ⟨hk, r, by fin_cases st <;> fin_cases k <;> close_cnt⟩
  · subst hs
    refine ⟨fun _ _ h => by split_ifs at h <;> simp at h, r, ?_⟩
    fin_cases st <;> fin_cases k <;> close_cnt

theorem step_fwl {st : Fin 2} {j : Fin 16} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.fwl st j, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.fwl st j, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.fwl st j, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.fwl st j) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  subst hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
  subst hs
  refine ⟨fun _ _ h => by simp at h, r, ?_⟩
  fin_cases st <;> close_cnt

theorem step_fst {st : Fin 2} {j : Fin 16} {h : Fin 2} {v : Correction.Control.V}
    {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.fst st j h, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.fst st j h, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.fst st j h, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.fst st j h) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler] at hs
  have key : ∃ s', d0 = ⟨s', v.scheduler, if kk.val < 3 then kk + 1 else 0⟩ ∧
      (s' = .fst st j h ∨ s' = .fst st j 1 ∨ s' = .fence st ∨ s' = .fld st (j + 1)) := by
    by_cases h1 : kk.val < 3
    · simp only [h1, ↓reduceIte] at hs; cases hs; exact ⟨_, by simp [h1], .inl rfl⟩
    · simp only [h1, ↓reduceIte] at hs
      by_cases h2 : h.val = 0
      · simp only [h2, ↓reduceIte] at hs; cases hs; exact ⟨_, by simp [h1], .inr (.inl rfl)⟩
      · simp only [h2, ↓reduceIte] at hs
        by_cases h3 : j.val = 15
        · simp only [h3, ↓reduceIte] at hs; cases hs
          exact ⟨_, by simp [h1], .inr (.inr (.inl rfl))⟩
        · simp only [h3, ↓reduceIte] at hs; cases hs
          exact ⟨_, by simp [h1], .inr (.inr (.inr rfl))⟩
  obtain ⟨s', rfl, hs'⟩ := key
  rcases hs' with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨fun _ _ h => by simp at h, r, ?_⟩
    rcases hev with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> fin_cases st <;> close_cnt

theorem step_fence {st : Fin 2} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.fence st, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.fence st, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.fence st, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.fence st) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  obtain ⟨_, _, rfl⟩ := hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
  subst hs
  refine ⟨fun _ _ h => by simp at h, r, ?_⟩
  fin_cases st <;> close_cnt

theorem step_fdone {st : Fin 2} {k : Fin 2} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.fdone st k, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.fdone st k, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.fdone st k, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.fdone st k) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
    Correction.arrOff] at hev
  subst hev
  rcases fin2 st with rfl | rfl <;> rcases fin2 k with rfl | rfl
  · unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    subst hs
    exact ⟨fun _ _ h => by simp at h, r, by close_cnt⟩
  · unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    subst hs
    exact ⟨fun _ _ h => by simp at h, r, by close_cnt⟩
  · unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    subst hs
    exact ⟨fun _ _ h => by simp at h, r, by close_cnt⟩
  · simp only [Correction.Control.succ, Option.some.injEq] at hn
    subst hn
    obtain ⟨hs | hs | hs, -⟩ := afterFinal_site (p := p) (L := L) (g := g)
      (Correction.Control.D.scheduler ⟨_, v, kk⟩)
    · refine ⟨kok_scan hs, r, fun o => ?_⟩
      rw [erase_site, cnt_scan hs]
      revert o
      close_cnt
    all_goals
      refine ⟨kok_site hs, r, ?_⟩
      rw [erase_site, hs]
      close_cnt

theorem step_down {k : Epilogue.Scan} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.down k, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.down k, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (_hk : KOk ⟨.down k, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.down k) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler] at hs
  obtain ⟨recv, ok, rfl⟩ := hev
  obtain ⟨x, rfl⟩ := word32_eq hs
  have hc : scanCls (Site.up k 0) = some (Correction.scanLate k) := rfl
  exact ⟨kok_of_scan hc, r, scan_same rfl hc (by apply f_none <;> simp) r⟩

theorem step_up {k : Epilogue.Scan} {j : Fin 5} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.up k j, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.up k j, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.up k j, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.up k j) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler] at hs
  obtain ⟨recv, ok, rfl⟩ := hev
  obtain ⟨x, rfl⟩ := word32_eq hs
  have hc : scanCls (Site.up k j) = some (Correction.scanLate k) := rfl
  rcases fin5 j with rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨kok_of_scan (l := Correction.scanLate k) ?_, r,
      scan_same hc ?_ (by apply f_none <;> simp) r⟩ <;> rfl

theorem step_total {k : Epilogue.Scan} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.total k, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.total k, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (_hk : KOk ⟨.total k, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.total k) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler] at hs
  obtain ⟨recv, ok, rfl⟩ := hev
  obtain ⟨x, rfl⟩ := word32_eq hs
  have hc : scanCls (Site.total k) = some (Correction.scanLate k) := rfl
  exact ⟨kok_scan (afterTotal_cls k _ x), r,
    scan_same hc (afterTotal_cls k _ x) (by apply f_none <;> simp) r⟩

theorem step_vote {l : Bool} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.vote l, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.vote l, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (_hk : KOk ⟨.vote l, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.vote l) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler] at hs
  obtain ⟨b, rfl⟩ := hev
  simp only [Option.some.injEq] at hs
  have hc : scanCls (Site.vote l) = some l := rfl
  rcases D.ite_cases _ _ _ with h | h <;> rw [h] at hs <;> subst hs
  all_goals
    refine ⟨kok_of_scan (l := l) ?_, r,
      scan_same hc ?_ (by apply f_none <;> simp) r⟩ <;> rfl

theorem step_pre {l : Bool} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.pre l, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.pre l, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.pre l, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.pre l) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler] at hs
  obtain ⟨recv, ok, rfl⟩ := hev
  obtain ⟨x, rfl⟩ := word32_eq hs
  have hc : scanCls (Site.pre l) = some l := rfl
  cases l
  · refine ⟨kok_of_scan (l := false) ?_, r,
      scan_same hc ?_ (by apply f_none <;> simp) r⟩ <;> rfl
  · refine ⟨kok_of_scan (l := true) ?_, r,
      scan_same hc ?_ (by apply f_none <;> simp) r⟩ <;> rfl

theorem step_tiles {l : Bool} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.tiles l, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.tiles l, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.tiles l, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.tiles l) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  obtain ⟨recv, ok, rfl⟩ := hev
  obtain ⟨h1 | h1, -⟩ := tiles_succ hs
  · obtain ⟨rfl, h2⟩ := h1
    have hc : scanCls d0.site = some true := by rw [h2]; rfl
    exact ⟨kok_scan hc, r, scan_same rfl hc (by apply f_none <;> simp) r⟩
  · obtain ⟨rfl, h2 | h2⟩ := h1
    · refine ⟨kok_site h2, r, ?_⟩
      rw [erase_site, h2]
      close_cnt
    · have hc : scanCls d0.site = some false := by rw [h2]; rfl
      exact ⟨kok_scan hc, r, scan_same rfl hc (by apply f_none <;> simp) r⟩

theorem step_q0 {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.q0, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.q0, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (_hk : KOk ⟨.q0, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt .q0 r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler] at hs
  rcases hev with ⟨a, bs, rfl⟩ | ⟨f, rfl⟩
  · cases hr : rebuild 3 bs <;> simp only [hr] at hs
    · cases hs
    · obtain ⟨x, rfl⟩ := word32_eq hs
      exact ⟨fun _ _ h => by simp at h, r, by close_cnt⟩
  · cases hs

theorem step_q1 {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.q1, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.q1, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (_hk : KOk ⟨.q1, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt .q1 r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler] at hs
  rcases hev with ⟨a, bs, rfl⟩ | ⟨f, rfl⟩
  · cases hr : rebuild 3 bs <;> simp only [hr] at hs
    · cases hs
    · obtain ⟨x, rfl⟩ := word32_eq hs
      exact ⟨fun _ _ h => by simp at h, r, by close_cnt⟩
  · cases hs

theorem step_uk {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.uk, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.uk, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (_hk : KOk ⟨.uk, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt .uk r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler] at hs
  rcases hev with ⟨a, bs, rfl⟩ | ⟨f, rfl⟩
  · cases hr : rebuild 3 bs <;> simp only [hr] at hs
    · cases hs
    · obtain ⟨x, rfl⟩ := word32_eq hs
      exact ⟨fun _ _ h => by simp at h, r, by close_cnt⟩
  · cases hs

theorem step_lse {h : Fin 2} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.lse h, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.lse h, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.lse h, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.lse h) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  rcases fin2 h with rfl | rfl
  · simp only [Correction.Control.succ, Option.some.injEq] at hn
    subst hn
    obtain ⟨hs | hs, -⟩ := afterLse0_site (p := p) (L := L) (g := g)
      (Correction.Control.D.scheduler ⟨_, v, kk⟩)
    · refine ⟨kok_scan hs, r, fun o => ?_⟩
      rw [erase_site, cnt_scan hs]
      revert o
      rcases hev with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> close_cnt
    · refine ⟨kok_site hs, r, ?_⟩
      rw [erase_site, hs]
      rcases hev with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> close_cnt
  · unfold Correction.Control.succ at hn; simp only at hn
    obtain ⟨d0, hs, rfl⟩ := map_erase hn
    simp only [Correction.succ, Correction.Control.D.scheduler, Option.some.injEq] at hs
    obtain ⟨hc, -⟩ := afterLse1_site (p := p) (L := L) (g := g)
      ⟨.lse 1, v.scheduler, kk⟩
    rw [hs] at hc
    refine ⟨kok_scan hc, r, fun o => ?_⟩
    rw [erase_site, cnt_scan hc]
    revert o
    rcases hev with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> close_cnt

theorem step_wend {l : Bool} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (hev : Correction.Control.Ev p L g ⟨.wend l, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.wend l, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.wend l, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.wend l) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
    Correction.pollOff, Correction.pollPar] at hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler] at hs
  obtain ⟨ok, rfl⟩ := hev
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
    subst hs
    exact ⟨hk, r, by cases l <;> close_cnt⟩
  · simp only [↓reduceIte, Option.some.injEq] at hs
    subst hs
    exact ⟨fun _ _ h => by simp at h, r, by cases l <;> close_cnt⟩

theorem step_barEnd {l : Bool} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g) (hub : ∀ f, kd ≠ .ub f)
    (hev : Correction.Control.Ev p L g ⟨.barEnd l, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.barEnd l, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (hk : KOk ⟨.barEnd l, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.barEnd l) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev
  unfold Correction.Control.succ at hn; simp only at hn
  obtain ⟨d0, hs, rfl⟩ := map_erase hn
  simp only [Correction.succ, Correction.Control.D.scheduler] at hs
  simp only [Option.some.injEq] at hs
  subst hs
  rcases hev with rfl | ⟨f, rfl⟩
  · exact ⟨fun _ _ h => by simp at h, r, by cases l <;> close_cnt⟩
  · exact absurd rfl (hub f)

theorem step_exit {l : Bool} {v : Correction.Control.V} {kk : Fin 4} {pc : Nat}
    {kd : Kind} {d' : Correction.Control.D} (_hw : IsCorr L g)
    (_hev : Correction.Control.Ev p L g ⟨.exit l, v, kk⟩ ⟨pc, kd⟩)
    (hn : Correction.Control.succ p L g ⟨.exit l, v, kk⟩ ⟨pc, kd⟩ = some (some d'))
    (_hk : KOk ⟨.exit l, v, kk⟩) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt (.exit l) r o + (if o.f L g ⟨pc, kd⟩ then 1 else 0) =
      cnt d'.site r' o := by
  unfold Correction.Control.succ at hn
  simp [Correction.succ, Correction.Control.D.scheduler] at hn

/-- **One step of the correction ledger**: an event that is not undefined behaviour moves the
counts of a site with `r` completed rounds to those of the successor site. -/
theorem step {d d' : Correction.Control.D} {e : Event} (hw : IsCorr L g)
    (hub : ∀ f, e.kind ≠ .ub f) (hev : Correction.Control.Ev p L g d e)
    (hn : Correction.Control.succ p L g d e = some (some d')) (hk : KOk d) (r : Nat) :
    KOk d' ∧ ∃ r', ∀ o, cnt d.site r o + (if o.f L g e then 1 else 0) = cnt d'.site r' o := by
  obtain ⟨s, v, kk⟩ := d
  obtain ⟨pc, kd⟩ := e
  cases s with
  | setmax => exact step_setmax hw hev hn hk r
  | bar1 => exact step_bar1 hw hev hn hk r
  | arr k => exact step_arr hw hev hn hk r
  | word k => exact step_word hw hev hn hk r
  | down k => exact step_down hw hev hn hk r
  | up k j => exact step_up hw hev hn hk r
  | total k => exact step_total hw hev hn hk r
  | vote l => exact step_vote hw hev hn hk r
  | pre l => exact step_pre hw hev hn hk r
  | tiles l => exact step_tiles hw hev hn hk r
  | q0 => exact step_q0 hw hev hn hk r
  | q1 => exact step_q1 hw hev hn hk r
  | uk => exact step_uk hw hev hn hk r
  | nb k => exact step_nb hw hev hn hk r
  | free => exact step_free hw hev hn hk r
  | rbar st => exact step_rbar hw hev hn hk r
  | rscale st => exact step_rscale hw hev hn hk r
  | rvote st => exact step_rvote hw hev hn hk r
  | rld st c => exact step_rld hw hev hn hk r
  | rldw st c => exact step_rldw hw hev hn hk r
  | rst st c => exact step_rst hw hev hn hk r
  | rwait st => exact step_rwait hw hev hn hk r
  | rarr st k => exact step_rarr hw hev hn hk r
  | farr0 => exact step_farr0 hw hev hn hk r
  | fbar st => exact step_fbar hw hev hn hk r
  | fsum st => exact step_fsum hw hev hn hk r
  | fmax st => exact step_fmax hw hev hn hk r
  | farr st => exact step_farr hw hev hn hk r
  | fw st k => exact step_fw hw hev hn hk r
  | fld st j => exact step_fld hw hev hn hk r
  | fwl st j => exact step_fwl hw hev hn hk r
  | fst st j h => exact step_fst hw hev hn hk r
  | fence st => exact step_fence hw hev hn hk r
  | fdone st k => exact step_fdone hw hev hn hk r
  | lse h => exact step_lse hw hev hn hk r
  | wend l => exact step_wend hw hev hn hk r
  | barEnd l => exact step_barEnd hw hub hev hn hk r
  | exit l => exact step_exit hw hev hn hk r

/-- **The correction ledger** at a control state `d` before event `k`: the sub-step invariant
and, for some number `r` of completed rescale rounds, every counted object's count is the
site's (`cnt`). -/
@[expose] def Ledger (L : Launch) (X : Execution) (g : Nat) (d : Correction.Control.D)
    (k : Nat) : Prop :=
  KOk d ∧ ∃ r, ∀ o, (pre X g k).countP (o.f L g) = cnt d.site r o

variable {m : Mem0} {X : Execution}

private theorem zero_ne_three (x y : Nat) : ¬ 0 = 3 + x + y := by omega

/-- No undefined behaviour among the lane's first `k` events. -/
@[expose] def NoUb (X : Execution) (g k : Nat) : Prop :=
  ∀ j < k, ∀ e, X.get (g, j) = some e → ∀ f, e.kind ≠ .ub f

/-- **The correction ledger** in counting form (for the time table): the sub-step invariant and,
for some number `r` of completed rescale rounds, the count `cnt' (o.f L g)` of every counted
object is the site's (`cnt`). -/
@[expose] def CorrLedger (L : Launch) (g : Nat) (d : Correction.Control.D)
    (cnt' : (Event → Bool) → Nat) : Prop :=
  KOk d ∧ ∃ r, ∀ o, cnt' (o.f L g) = cnt d.site r o

/-- **The correction ledger holds at every correction state reached without undefined
behaviour.** -/
theorem ledgerU (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hw : IsCorr L g) :
    ∀ k d, k ≤ (X.tr g).length →
      V5.Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
      NoUb X g k → Ledger L X g d k := by
  have key := Thread.lift (p := p) (L := L) (X := X) (R := roleCtl p L) (g := g)
    (i := .correction) (fun d k => NoUb X g k → Ledger L X g d k)
    (fun k s e hσ _ _ _ => by
      refine ⟨(fun _ _ h => by cases h), 0, fun o => ?_⟩
      unfold pre
      rw [TraceStart.start_countP hp hX hg hσ (o.f L g) ?_ ?_]
      · rcases o with st | st | st | st | st | st | _ | _ | _ <;> (try fin_cases st) <;> rfl
      · intro j e' _ hs
        obtain ⟨pc, kd⟩ := e'
        rcases hs with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
          simp only at h <;> subst h <;>
          rcases o with st | st | st | st | st | st | _ | _ | _ <;>
            simp [Ob.f, barStart, statId, zero_ne_three]
      · intro e' x h
        obtain ⟨pc, kd⟩ := e'
        simp only at h; subst h
        rcases o with st | st | st | st | st | st | _ | _ | _ <;> simp [Ob.f])
    (fun k d e d' hσ hP he hn hno => by
      obtain ⟨hK, r, hc⟩ := hP (fun j hj => hno j (by omega))
      have hub := hno k (by omega) e he
      obtain ⟨t, ins, o, hat, hinv, hc', hf⟩ := fires hp hX he hub hσ
      have hev := Correction.Control.shape hp hat hinv hc' hf hub
      obtain ⟨hK', r', hr'⟩ := step hw hub hev hn hK r
      refine ⟨hK', r', fun o => ?_⟩
      rw [← hr' o, ← hc o]
      exact Thread.countP_succ he (o.f L g))
  intro k d hk h hno
  exact key k d hk h hno

/-- No undefined behaviour before an event. -/
theorem noUb_of_lt (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    (hk : k < (X.tr g).length) : NoUb X g k := fun j hj e he =>
  not_last hX he (by omega)

/-- **The correction ledger holds at every correction state before an event.** -/
theorem ledger (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hw : IsCorr L g) :
    ∀ k d, k < (X.tr g).length →
      V5.Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
      Ledger L X g d k := fun k d hk h =>
  ledgerU hp hX hg hw k d hk.le h (noUb_of_lt hX hk)

/-! ## Event kinds by site -/

section Kinds

variable {d : Correction.Control.D} {pc : Nat}

/-- The arrivals of the correction role. -/
theorem arrive_site {m : Loc} {tx c : Nat} {rel : Bool} {sc : MbarScope}
    (hev : Correction.Control.Ev p L g d ⟨pc, .arrive m tx c rel sc⟩) :
    tx = 0 ∧ c = 1 ∧ rel = true ∧ sc = .cta ∧ m = Correction.bl L g (Correction.arrOff d.site) ∧
      ((∃ k, d.site = .arr k) ∨ d.site = .free ∨ (∃ st k, d.site = .rarr st k) ∨
        d.site = .farr0 ∨ (∃ st, d.site = .farr st) ∨ ∃ st k, d.site = .fdone st k) := by
  obtain ⟨s, v, kk⟩ := d
  cases s <;>
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hev <;>
    simp_all

/-- The polls of the correction role. -/
theorem wait_site {m : Loc} {par : Nat} {ok acq : Bool} {sc : MbarScope}
    (hev : Correction.Control.Ev p L g d ⟨pc, .wait m par ok acq sc⟩) :
    acq = true ∧ sc = .cta ∧ m = Correction.bl L g (Correction.pollOff d.site) ∧
      par = Correction.pollPar d.site ∧ ((∃ st k, d.site = .fw st k) ∨ ∃ l, d.site = .wend l) := by
  obtain ⟨s, v, kk⟩ := d
  cases s <;>
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hev <;>
    simp_all

/-- The CTA-barrier events of the correction role. -/
theorem bar_site {id : Nat} {cnt : Option Nat} {md : BarMode}
    (hev : Correction.Control.Ev p L g d ⟨pc, .bar id cnt md⟩) :
    (d.site = .bar1 ∧ id = 2 ∧ cnt = some 416 ∧ md = .sync) ∨
      ((∃ l, d.site = .barEnd l) ∧ id = 2 ∧ cnt = some 416 ∧ md = .arrive) ∨
      (((∃ k, d.site = .nb k) ∨ (∃ k, d.site = .rbar k) ∨ ∃ k, d.site = .fbar k) ∧
        id = (Correction.nbW L g (Correction.barK d.site)).toNat ∧ cnt = some 64 ∧ md = .sync) := by
  obtain ⟨s, v, kk⟩ := d
  cases s <;>
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hev <;>
    simp_all

/-- The kinds the correction role never makes. -/
theorem no_kind {e : Event} (hev : Correction.Control.Ev p L g d e)
    (hk : (∃ m c, e.kind = .mbInit m c) ∨ (∃ m, e.kind = .mbInval m) ∨
      (∃ sp, e.kind = .tc (.commit sp)) ∨ (∃ a sp, e.kind = .tensorIssue a sp) ∨
      (∃ m n, e.kind = .asyncArrive m n) ∨ (∃ sp, e.kind = .copy sp) ∨
      (∃ sp tg, e.kind = .clcIssue sp tg) ∨ (∃ c, e.kind = .tc (.cp c)) ∨
      (∃ s, e.kind = .tc (.shift s)) ∨ (∃ grp dst r, e.kind = .tc (.resource grp dst r))) :
    False := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  rcases hk with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
  · obtain ⟨s, v, kk⟩ := d
    cases s <;>
      simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
        Correction.rdOrUb] at hev <;>
      simp_all

/-- The `setmaxnreg` of the correction role is at its first site. -/
theorem reg_site {inc : Bool} {n : Nat} {t : Nat}
    (hev : Correction.Control.Ev p L g d ⟨pc, .setMaxReg inc n t⟩) : d.site = .setmax := by
  obtain ⟨s, v, kk⟩ := d
  cases s <;>
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hev <;>
    simp_all

/-- The Tensor Memory loads and stores of the correction role. -/
theorem ldst_site {a : Nat} {vals : List Value} {sh : TcShape}
    (hev : Correction.Control.Ev p L g d ⟨pc, .tc (.ld a vals sh)⟩ ∨
      Correction.Control.Ev p L g d ⟨pc, .tc (.st a vals sh)⟩) :
    (∃ st c, d.site = .rld st c) ∨ (∃ st c, d.site = .rldw st c) ∨ (∃ st c, d.site = .rst st c) ∨
      ∃ st j, d.site = .fld st j := by
  rcases hev with hev | hev
  all_goals
    obtain ⟨s, v, kk⟩ := d
    cases s <;>
      simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
        Correction.rdOrUb] at hev <;>
      simp_all

/-- The exit of the correction role. -/
theorem exit_site (hev : Correction.Control.Ev p L g d ⟨pc, .exit⟩) : ∃ l, d.site = .exit l := by
  obtain ⟨s, v, kk⟩ := d
  cases s <;>
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
      Correction.rdOrUb] at hev <;>
    simp_all

end Kinds

end Ledger

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceCorr
