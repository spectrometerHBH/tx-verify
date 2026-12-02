-- SPDX-License-Identifier: Apache-2.0
module
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoftLedger
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoftSite
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
public section

/-! # The softmax warps' trace facts (`Ref/TraceSoft.lean`)

The thread-layer facts of the softmax lanes (warps 0-7), read off the control machine
`Softmax.Control.warpCode` through the lifting API of `Ref/Trace.lean`:

* the event kinds of a softmax state (`SoftKind`) and the role rows `rows` (`Thread.RoleRows`);
* path facts by forward induction (`lift_from`, `wait_before`) and one-step-back chains (`back`
  with the successor inversions `succ_to_*`): the `wait::st`/`wait::ld` placement, the P stores
  before the round's P-full arrival and warp barrier;
* the count facts from the ledger of `Ref/TraceSoftLedger.lean` and the addresses of
  `Ref/TraceSoftSite.lean`, assembled into `softFacts_of` (`Iface.SoftFacts`), given the three
  cross-lane facts that need other lanes' round counts;
* `shflOperand`, and for the time table `ledger` and `pollAt`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## 1. The stage's words -/

theorem stS_eq {g : Nat} (hw : warp L g < 8) : Softmax.stS L g = 8 * (warp L g / 4) := by
  unfold Softmax.stS; rw [stg_eq hw]
  generalize warp L g = w at *
  interval_cases w <;> decide

/-- The stage object `sf` of a softmax lane. -/
abbrev sf (L : Launch) (g : Nat) : Fin 2 := ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩

theorem bl_tm {g : Nat} (hw : warp L g < 8) (o : Nat) :
    Softmax.bl L g o = Tm.bar L (cta L g) (8 * (softStage L g % 2) + o) := by
  have : softStage L g % 2 = warp L g / 4 := by unfold softStage; omega
  unfold Softmax.bl; rw [stS_eq hw, this]; rfl

/-! ## 2. The kinds of a softmax lane's events -/

/-- Every kind a softmax lane's event can have (the union of `Softmax.Control.Ev`). -/
@[expose] def SoftKind (L : Launch) (g : Nat) (k : Kind) : Prop :=
  (∃ inc n inst, k = .setMaxReg inc n inst) ∨
  (∃ md, k = .bar 2 (some 416) md) ∨
  k = .bar (if Softmax.stg L g then 12 else 11) (some 128) .sync ∨
  k = .bar (Softmax.nbW L g).toNat (some 64) .arrive ∨
  (∃ o par ok, (o = 192 ∨ o = 80 ∨ o = 320) ∧ k = .wait (Softmax.bl L g o) par ok true .cta) ∨
  (∃ o, (o = 336 ∨ o = 96 ∨ o = 112) ∧ k = .arrive (Softmax.bl L g o) 0 1 true .cta) ∨
  (∃ a bs, k = .rd a bs) ∨ (∃ a bs, k = .wr a bs) ∨
  (∃ msk pr b, k = .vote msk pr b) ∨ (∃ md a b c r ok, k = .shfl md a b c r ok) ∨
  (∃ a vals sh, k = .tc (.ld a vals sh)) ∨ (∃ a vals sh, k = .tc (.st a vals sh)) ∨
  k = .tc .waitLd ∨ k = .tc .waitSt ∨ (∃ kk sc, k = .fenceProxy kk sc) ∨
  (∃ inst, k = .warpBar 4294967295 inst) ∨ (∃ inst ld, k = .elect (2 ^ 32 - 1) inst ld) ∨
  k = .exit

theorem softKind {g : Nat} {d : Softmax.Control.D} {e : Event} (hE : Softmax.Control.Ev p L g d e)
    (hub : ∀ f, e.kind ≠ .ub f) : SoftKind L g e.kind := by
  have nu : ∀ {P : Prop}, (∃ f, e.kind = .ub f) → P := fun ⟨f, h⟩ => absurd h (hub f)
  rcases d with ⟨site, v, k, acc⟩
  unfold SoftKind
  cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff] at hE
  case setmax => exact .inl hE
  case bar1 => exact .inr (.inl ⟨_, hE⟩)
  case barEnd =>
    rcases hE with h | h
    · exact .inr (.inl ⟨_, h⟩)
    · exact nu h
  case bsync => exact .inr (.inr (.inl hE))
  case narr => exact .inr (.inr (.inr (.inl hE)))
  case finarr => exact .inr (.inr (.inr (.inl hE)))
  case wq => obtain ⟨ok, h⟩ := hE; exact .inr (.inr (.inr (.inr (.inl ⟨_, _, ok, by simp, h⟩))))
  case ws => obtain ⟨ok, h⟩ := hE; exact .inr (.inr (.inr (.inr (.inl ⟨_, _, ok, by simp, h⟩))))
  case wb => obtain ⟨ok, h⟩ := hE; exact .inr (.inr (.inr (.inr (.inl ⟨_, _, ok, by simp, h⟩))))
  case pwend => obtain ⟨ok, h⟩ := hE; exact .inr (.inr (.inr (.inr (.inl ⟨_, _, ok, by simp, h⟩))))
  case wend => obtain ⟨ok, h⟩ := hE; exact .inr (.inr (.inr (.inr (.inl ⟨_, _, ok, by simp, h⟩))))
  case barr => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, by simp, hE⟩)))))
  case parr => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, by simp, hE⟩)))))
  case parr2 => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, by simp, hE⟩)))))
  case word =>
    rcases hE with ⟨a, bs, h⟩ | h
    · iterate 6 refine .inr ?_
      exact .inl ⟨a, bs, h⟩
    · exact nu h
  case q0 =>
    rcases hE with ⟨a, bs, h⟩ | h
    · iterate 6 refine .inr ?_
      exact .inl ⟨a, bs, h⟩
    · exact nu h
  case q1 =>
    rcases hE with ⟨a, bs, h⟩ | h
    · iterate 6 refine .inr ?_
      exact .inl ⟨a, bs, h⟩
    · exact nu h
  case uk =>
    rcases hE with ⟨a, bs, h⟩ | h
    · iterate 6 refine .inr ?_
      exact .inl ⟨a, bs, h⟩
    · exact nu h
  case bld =>
    rcases hE with ⟨a, bs, h⟩ | h
    · iterate 6 refine .inr ?_
      exact .inl ⟨a, bs, h⟩
    · exact nu h
  case stat =>
    rcases hE with ⟨a, bs, h⟩ | h
    · iterate 7 refine .inr ?_
      exact .inl ⟨a, bs, h⟩
    · exact nu h
  case fin =>
    rcases hE with ⟨a, bs, h⟩ | h
    · iterate 7 refine .inr ?_
      exact .inl ⟨a, bs, h⟩
    · exact nu h
  case vote =>
    obtain ⟨b, h⟩ := hE; iterate 8 refine .inr ?_
    exact .inl ⟨_, _, b, h⟩
  case down =>
    obtain ⟨r, ok, h⟩ := hE; iterate 9 refine .inr ?_
    exact .inl ⟨_, _, _, _, r, ok, h⟩
  case up =>
    obtain ⟨r, ok, h⟩ := hE; iterate 9 refine .inr ?_
    exact .inl ⟨_, _, _, _, r, ok, h⟩
  case total =>
    obtain ⟨r, ok, h⟩ := hE; iterate 9 refine .inr ?_
    exact .inl ⟨_, _, _, _, r, ok, h⟩
  case pre =>
    obtain ⟨r, ok, h⟩ := hE; iterate 9 refine .inr ?_
    exact .inl ⟨_, _, _, _, r, ok, h⟩
  case tiles =>
    obtain ⟨r, ok, h⟩ := hE; iterate 9 refine .inr ?_
    exact .inl ⟨_, _, _, _, r, ok, h⟩
  case sld =>
    rcases hE with ⟨a, vs, sh, h⟩ | h
    · iterate 10 refine .inr ?_
      exact .inl ⟨a, vs, sh, h⟩
    · exact nu h
  case sldw =>
    split at hE
    · rcases hE with h | h
      · iterate 12 refine .inr ?_
        exact .inl h
      · exact nu h
    · rcases hE with ⟨a, vs, sh, h⟩ | h
      · iterate 10 refine .inr ?_
        exact .inl ⟨a, vs, sh, h⟩
      · exact nu h
  case pst =>
    split at hE
    · iterate 12 refine .inr ?_
      exact .inl hE
    · rcases hE with ⟨a, vs, sh, h⟩ | h
      · iterate 11 refine .inr ?_
        exact .inl ⟨a, vs, sh, h⟩
      · exact nu h
  case pwst =>
    rcases hE with h | h
    · iterate 13 refine .inr ?_
      exact .inl h
    · exact nu h
  case fence =>
    obtain ⟨kk, sc, h⟩ := hE; iterate 14 refine .inr ?_
    exact .inl ⟨kk, sc, h⟩
  case pws =>
    rcases hE with ⟨i, h⟩ | h
    · iterate 15 refine .inr ?_
      exact .inl ⟨i, h⟩
    · exact nu h
  case pel =>
    rcases hE with ⟨i, ld, -, h⟩ | h
    · iterate 16 refine .inr ?_
      exact .inl ⟨i, ld, h⟩
    · exact nu h
  case exit =>
    iterate 17 refine .inr ?_
    exact hE

open Softmax Softmax.Control in
theorem succ_ne_setmax {p L g} {d d' : Control.D} {e : Event}
    (h : Control.succ p L g d e = some (some d')) : d'.site ≠ .setmax := by
  intro hs
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Control.succ] at h
  all_goals (repeat' split at h) <;>
    simp_all [Control.D.ite, Control.D.mk', Control.scAt, Control.passStart, Control.scanExit,
      Control.loopHead, Control.afterTotal, Control.afterTiles, Control.plainEntry,
      Control.afterFirst, Control.afterBias, Control.afterPlain, Control.afterRound,
      Control.word32, Softmax.afterLoads, Softmax.pstNext]
  all_goals (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> (repeat' split at hs) <;> (try simp_all)
  all_goals (rcases h with ⟨-, -, rfl⟩; simp at hs)

/-! ## 3. Events of a softmax role state -/

theorem ofWarp_soft {w : Nat} (h : Role.ofWarp w = .softmax) : w < 8 := by
  unfold Role.ofWarp at h; split_ifs at h; omega

theorem in_role {g k : Nat} (hq : Thread.InRole p L X g k .softmax) :
    warp L g < 8 ∧ ∃ d : Softmax.Control.D,
      V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) :=
  ⟨ofWarp_soft hq.1, hq.2⟩

/-- The event-shape table at an event of a softmax state. -/
theorem ev_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    {d : Softmax.Control.D}
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))) :
    Softmax.Control.Ev p L g d e ∧ Softmax.Control.Inv d := by
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := Thread.fires hp hX he hub hσ
  exact ⟨Softmax.Control.shape hp hg hat hi.1 hc hf, hi.1⟩

theorem kind_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) (hq : Thread.InRole p L X g k .softmax) {e : Event}
    (he : At X g k e) (hub : ∀ f, e.kind ≠ .ub f) : SoftKind L g e.kind := by
  obtain ⟨-, d, hσ⟩ := in_role hq
  exact softKind (ev_at hp hX hg he hub hσ).1 hub

/-! ## 4. The static rows -/

theorem off_inj {b b' : Mb} (h : b.off = b'.off) : b = b' := by
  cases b <;> cases b' <;> rename_i x y <;> simp only [Mb.off, Mb.qFull.injEq, Mb.qEmpty.injEq,
    Mb.kvFull.injEq, Mb.kvEmpty.injEq, Mb.sFull.injEq, Mb.pFull.injEq, Mb.p2Full.injEq,
    Mb.oFull.injEq, Mb.credit.injEq, Mb.ready.injEq, Mb.free.injEq, Mb.biasFull.injEq,
    Mb.biasEmpty.injEq, Mb.unused.injEq, reduceCtorEq] at h ⊢ <;>
    have := x.isLt <;> have := y.isLt <;> (try split_ifs at h) <;> omega

/-- The object at a softmax lane's barrier offset. -/
@[expose] def objOf (s : Fin 2) : Nat → Mb
  | 192 => .credit s | 80 => .sFull s | 320 => .biasFull s | 336 => .biasEmpty s
  | 96 => .pFull s | _ => .p2Full s

theorem bl_obj {g : Nat} (hw : warp L g < 8) {o : Nat}
    (ho : o = 192 ∨ o = 80 ∨ o = 320 ∨ o = 336 ∨ o = 96 ∨ o = 112) :
    Softmax.bl L g o = (objOf (sf L g) o).loc L (cta L g) := by
  rw [bl_tm hw]
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [objOf, Mb.loc, Mb.off] <;> (congr 1; omega)

theorem bl_named {g : Nat} (hw : warp L g < 8) {o : Nat} {b : Mb}
    (ho : o = 192 ∨ o = 80 ∨ o = 320 ∨ o = 336 ∨ o = 96 ∨ o = 112)
    (h : Softmax.bl L g o = b.loc L (cta L g)) : b = objOf (sf L g) o := by
  rw [bl_obj hw ho] at h
  simp only [Mb.loc, Tm.bar, Loc.mk.injEq] at h
  exact off_inj (by omega) |>.symm

variable (p) in
theorem own (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ {g k e m}, g < L.threads → Thread.InRole p L X g k .softmax → At X g k e →
      namedMbar e.kind = some m → ∃ b : Mb, m = b.loc L (cta L g) := by
  intro g k e mm hg hq he hn
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [h] at hn; cases hn
  have hk := kind_at hp hX hg hq he hub
  have hw := (in_role hq).1
  rcases hk with ⟨_, _, _, h⟩ | ⟨_, h⟩ | h | h | ⟨o, par, ok, ho, h⟩ | ⟨o, ho, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h | h |
    ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h <;>
    rw [h] at hn <;> simp only [namedMbar, reduceCtorEq, Option.some.injEq] at hn
  · exact ⟨_, hn ▸ bl_obj hw (by omega)⟩
  · exact ⟨_, hn ▸ bl_obj hw (by omega)⟩

variable (p) in
theorem arrive (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ {g k e} {b : Mb} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
      Thread.InRole p L X g k .softmax → At X g k e →
      e.kind = .arrive (b.loc L (cta L g)) tx c rel sc →
      b.Arriver L g ∧ tx = b.txBytes ∧ c = 1 ∧ rel = true := by
  intro g k e b tx c rel sc hg hq he hb
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [h] at hb; cases hb
  have hk := kind_at hp hX hg hq he hub
  have hw := (in_role hq).1
  rcases hk with ⟨_, _, _, h⟩ | ⟨_, h⟩ | h | h | ⟨o, par, ok, ho, h⟩ | ⟨o, ho, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h | h |
    ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h <;>
    rw [h] at hb <;> simp only [reduceCtorEq, Kind.arrive.injEq] at hb
  obtain ⟨h1, rfl, rfl, rfl, -⟩ := hb
  have hb' := bl_named hw (by omega) h1
  subst hb'
  have hs : softStage L g % 2 = softStage L g := by unfold softStage; omega
  rcases ho with rfl | rfl | rfl <;>
    simp [objOf, Mb.Arriver, Mb.txBytes, IsSoft, hw, hs]

/-- The kinds a softmax event never has. -/
structure NotKind (k : Kind) : Prop where
  init : ∀ m c, k ≠ .mbInit m c
  inval : ∀ m, k ≠ .mbInval m
  clc : ∀ sp tg, k ≠ .clcIssue sp tg
  commit : ∀ sp, k ≠ .tc (.commit sp)
  issue : ∀ a sp, k ≠ .tensorIssue a sp
  arriveOn : ∀ m n, k ≠ .asyncArrive m n
  copy : ∀ s, k ≠ .copy s
  resource : ∀ grp dst r, k ≠ .tc (.resource grp dst r)
  cp : ∀ c, k ≠ .tc (.cp c)
  shift : ∀ s, k ≠ .tc (.shift s)

theorem notKind {g : Nat} {k : Kind} (hk : SoftKind L g k) : NotKind k := by
  rcases hk with ⟨_, _, _, h⟩ | ⟨_, h⟩ | h | h | ⟨o, par, ok, ho, h⟩ | ⟨o, ho, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h | h |
    ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h <;>
    subst h <;> exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp⟩

theorem notKind_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) (hq : Thread.InRole p L X g k .softmax) {e : Event}
    (he : At X g k e) (hne : ∀ f, e.kind ≠ .ub f) : NotKind e.kind :=
  notKind (kind_at hp hX hg hq he hne)

theorem barKind {g : Nat} (hw : warp L g < 8) {k : Kind} (hk : SoftKind L g k) {id : Nat}
    {cnt : Option Nat} {md : BarMode} (hb : k = .bar id cnt md) :
    (id = barTmem ∧ cnt = some 416) ∨
    (id = barSoft (warp L g / 4) ∧ cnt = some 128 ∧ md = .sync) ∨
    (id = statId (warp L g / 4) (warp L g % 4) ∧ cnt = some 64 ∧ md = .arrive) := by
  rcases hk with ⟨_, _, _, h⟩ | ⟨_, h⟩ | h | h | ⟨o, par, ok, ho, h⟩ | ⟨o, ho, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h | h |
    ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h <;>
    subst h <;> simp only [reduceCtorEq, Kind.bar.injEq] at hb
  · exact .inl ⟨hb.1.symm, hb.2.1.symm⟩
  · refine .inr (.inl ⟨?_, hb.2.1.symm, hb.2.2.symm⟩)
    rw [← hb.1, stg_eq hw]; unfold barSoft
    generalize warp L g = w at *; interval_cases w <;> rfl
  · exact .inr (.inr ⟨by rw [← hb.1, nbW_eq hw], hb.2.1.symm, hb.2.2.symm⟩)

theorem bar_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) (hq : Thread.InRole p L X g k .softmax) {pc id : Nat}
    {cnt : Option Nat} {md : BarMode} (he : At X g k ⟨pc, .bar id cnt md⟩) :
    (id = barTmem ∧ cnt = some 416) ∨
    (id = barSoft (warp L g / 4) ∧ cnt = some 128 ∧ md = .sync) ∨
    (id = statId (warp L g / 4) (warp L g % 4) ∧ cnt = some 64 ∧ md = .arrive) :=
  barKind (in_role hq).1 (kind_at hp hX hg hq he fun f h => by cases h) rfl

variable (p) in
theorem bar_count (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ {g k e id cnt md}, g < L.threads → Thread.InRole p L X g k .softmax → At X g k e →
      e.kind = .bar id cnt md → cnt = barCount id := by
  intro g k e id cnt md hg hq he hb
  obtain ⟨pc, kd⟩ := e
  simp only at hb; subst hb
  have hw := (in_role hq).1
  rcases bar_at hp hX hg hq he with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · rfl
  · unfold barCount barSoft barStart barTmem; split_ifs <;> first | rfl | (exfalso; omega)
  · unfold barCount barSoft barStart barTmem statId
    split_ifs <;> first | rfl | (exfalso; omega)

variable (p) in
theorem no_bar0 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ {g k e cnt md}, g < L.threads → Thread.InRole p L X g k .softmax → At X g k e →
      e.kind ≠ .bar barStart cnt md := by
  intro g k e cnt md hg hq he hb
  obtain ⟨pc, kd⟩ := e
  simp only at hb; subst hb
  rcases bar_at hp hX hg hq he with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
    simp only [barStart, barTmem, barSoft, statId] at h <;> omega

variable (p) in
theorem bar_group (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ {g k pc id cnt md}, g < L.threads → Thread.InRole p L X g k .softmax →
      At X g k ⟨pc, .bar id cnt md⟩ → warp L g ∈ barGroup id := by
  intro g k pc id cnt md hg hq he
  have hw := (in_role hq).1
  rcases bar_at hp hX hg hq he with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    unfold barGroup barStart barTmem barSoft <;> generalize warp L g = w at * <;>
    interval_cases w <;> decide

variable (p) in
theorem arrive_ids (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ {g k pc id cnt}, g < L.threads → Thread.InRole p L X g k .softmax →
      At X g k ⟨pc, .bar id cnt .arrive⟩ → id = barTmem ∨ ∃ st < 2, ∃ q < 4, id = statId st q := by
  intro g k pc id cnt hg hq he
  have hw := (in_role hq).1
  rcases bar_at hp hX hg hq he with ⟨rfl, -⟩ | ⟨-, -, h⟩ | ⟨rfl, -⟩
  · exact .inl rfl
  · cases h
  · exact .inr ⟨_, by omega, _, by omega, rfl⟩

variable (p) in
theorem stat_mode (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ {g k pc cnt md} {st q : Nat}, g < L.threads → Thread.InRole p L X g k .softmax →
      st < 2 → q < 4 → At X g k ⟨pc, .bar (statId st q) cnt md⟩ →
      (warp L g = q + 4 * st ∧ md = .arrive) ∨ (warp L g = 8 + q ∧ md = .sync) := by
  intro g k pc cnt md st q hg hq hs hq4 he
  have hw := (in_role hq).1
  rcases bar_at hp hX hg hq he with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -, rfl⟩
  · simp [statId, barTmem] at h; omega
  · simp [statId, barSoft] at h; omega
  · simp [statId] at h; exact .inl ⟨by omega, rfl⟩

variable (p X) in
theorem bar_warp :
    ∀ {g k pc cnt md}, g < L.threads → Thread.InRole p L X g k .softmax →
      At X g k ⟨pc, .bar barTmem cnt md⟩ → warp L g < 13 :=
  fun _ hq _ => by have := (in_role hq).1; omega

open Softmax Softmax.Control in
theorem succ_to_parr2 {p L g} {d d' : Control.D} {e : Event} {r : Rd}
    (h : Control.succ p L g d e = some (some d')) (hs : d'.site = .parr2 r) :
    d.site = .pel r ∧ ∃ msk inst, e.kind = .elect msk inst (laneOf L g) := by
  rcases d with ⟨site, v, k, acc⟩
  by_cases hp : site = .pel r
  · subst hp
    simp only [Control.succ] at h
    split at h
    · next msk inst ld hk =>
      simp only [Option.some.injEq] at h
      subst h
      split at hs
      · next hl => exact ⟨rfl, msk, inst, by rw [hk, hl]⟩
      · cases hs
    · cases h
  exfalso
  cases site <;> simp only [Control.succ] at h
  all_goals (repeat' split at h) <;>
    simp_all [Control.D.ite, Control.D.mk', Control.scAt, Control.passStart, Control.scanExit,
      Control.loopHead, Control.afterTotal, Control.afterTiles, Control.plainEntry,
      Control.afterFirst, Control.afterBias, Control.afterPlain, Control.afterRound,
      Control.word32, Softmax.afterLoads, Softmax.pstNext]
  all_goals (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> (repeat' split at hs) <;> (try simp_all)
  all_goals (rcases h with ⟨-, -, rfl⟩; simp at hs)

/-- **The predecessor of a softmax state** other than the first is a softmax state, whose
successor along the thread's event it is. -/
theorem pred_soft {g k : Nat} {d : Softmax.Control.D}
    (h : V5.Frame.stateAt (Thread.ctl p L) X g (k + 1) = some (some (.inr ⟨.softmax, d⟩)))
    (hk : k < (X.tr g).length) (hd : d.site ≠ .setmax) :
    ∃ d0 e, V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d0⟩)) ∧
      X.get (g, k) = some e ∧ Softmax.Control.succ p L g d0 e = some (some d) := by
  rcases Thread.step_of h with ⟨hl, -⟩ | ⟨σ, e, hσ, he, hn⟩
  · omega
  · cases σ with
    | inl s =>
      obtain ⟨s', -, -, hd'⟩ := Thread.br_next_inl_inr (R := Thread.roleCtl p L) hn
      cases hd'
      exact absurd rfl hd
    | inr a =>
      obtain ⟨i0, d0⟩ := a
      obtain ⟨rfl, hn'⟩ := Thread.br_next_inr_some (R := Thread.roleCtl p L) hn
      exact ⟨d0, e, hσ, he, hn'⟩

/-- The site of an arrival. -/
theorem arrive_site {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hE : Softmax.Control.Ev p L g d e) {mm : Loc} {tx c : Nat} {rel : Bool} {sc : MbarScope}
    (hk : e.kind = .arrive mm tx c rel sc) :
    (∃ b, d.site = .barr b ∧ mm = Softmax.bl L g 336) ∨
    (∃ r, d.site = .parr r ∧ mm = Softmax.bl L g 96) ∨
    (∃ r, d.site = .parr2 r ∧ mm = Softmax.bl L g 112) := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
    Softmax.tcLdOrUb, hk] at hE <;> (try split at hE) <;> simp at hE
  · exact .inl ⟨_, rfl, hE.1⟩
  · exact .inr (.inl ⟨_, rfl, hE.1⟩)
  · exact .inr (.inr ⟨_, rfl, hE.1⟩)


variable (p) in
theorem elected (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ {g k e mm} {b : Mb}, g < L.threads → Thread.InRole p L X g k .softmax → At X g k e →
      namedMbar e.kind = some mm → mm = b.loc L (cta L g) → b.elected = true →
      (∀ par ok acq sc, e.kind ≠ .wait mm par ok acq sc) →
      ∃ j < k, ∃ pc inst, At X g j ⟨pc, .elect 4294967295 inst (lane L g)⟩ := by
  intro g k e mm b hg hq he hn hm hel hnw
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [h] at hn; cases hn
  obtain ⟨hw, d, hσ⟩ := in_role hq
  have hE := (ev_at hp hX hg he hub hσ).1
  have hk := softKind hE hub
  rcases hk with ⟨_, _, _, h⟩ | ⟨_, h⟩ | h | h | ⟨o, par, ok, ho, h⟩ | ⟨o, ho, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h | h |
    ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h <;>
    rw [h] at hn <;> simp only [namedMbar, reduceCtorEq, Option.some.injEq] at hn
  · exact absurd (hn ▸ h) (hnw _ _ _ _)
  rcases arrive_site hE h with ⟨_, -, h1⟩ | ⟨_, -, h1⟩ | ⟨r, hs, h1⟩
  · have hb : Softmax.bl L g 336 = b.loc L (cta L g) := by rw [← h1, hn]; exact hm
    rw [bl_named hw (by omega) hb] at hel; simp [objOf, Mb.elected] at hel
  · have hb : Softmax.bl L g 96 = b.loc L (cta L g) := by rw [← h1, hn]; exact hm
    rw [bl_named hw (by omega) hb] at hel; simp [objOf, Mb.elected] at hel
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
    rcases k with _ | k
    · rw [Thread.stateAt_zero_br] at hσ; simp at hσ
    · exact ⟨k, rfl⟩
  have hlen : k < (X.tr g).length := by
    have := (List.getElem?_eq_some_iff.mp (show (X.tr g)[k + 1]? = some e from he)).1; omega
  obtain ⟨d0, e0, hσ0, he0, hn0⟩ := pred_soft hσ hlen (by rw [hs]; simp)
  obtain ⟨hs0, msk, inst, hk0⟩ := succ_to_parr2 hn0 hs
  have hE0 := (ev_at hp hX hg he0 (fun f h => by rw [hk0] at h; cases h) hσ0).1
  rcases d0 with ⟨site0, v0, k0, acc0⟩
  simp only at hs0; subst hs0
  simp only [Softmax.Control.Ev] at hE0
  rcases hE0 with ⟨inst', ld, -, h2⟩ | ⟨f, h2⟩ <;> rw [hk0] at h2
  · simp only [Kind.elect.injEq] at h2
    obtain ⟨pc0, kd0⟩ := e0
    simp only at hk0
    refine ⟨k, by omega, pc0, inst, ?_⟩
    show X.get (g, k) = _
    rw [he0, hk0, h2.1]; rfl
  · cases h2


/-- The operand of a softmax shuffle is a 32-bit word. -/
theorem shfl_word {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hE : Softmax.Control.Ev p L g d e) {md : ShflMode} {a : Value} {b c : Nat} {recv : Value}
    {ok : Bool} (hk : e.kind = .shfl md a b c recv ok) : ∃ x, a = .bits 32 x := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
    Softmax.tcLdOrUb, hk] at hE <;> (try split at hE) <;> simp at hE
  all_goals exact ⟨_, hE.2.1⟩

variable (p) in
theorem shflOperand (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hg : g < L.threads) : Thread.ShflOperand p L X g .softmax := by
  intro k d pc md a b c recv ok hσ he
  exact shfl_word (ev_at hp hX hg he (fun f h => by cases h) hσ).1 rfl


/-! ## 5. Forward induction from a softmax state -/

/-- An event before the thread's event `j` is not undefined behaviour. -/
theorem noub_before (hX : Consistent L kernel Assumptions.all m X) {g j j' : Nat} {e e' : Event}
    (he : X.get (g, j) = some e) (hj : j' < j) (he' : X.get (g, j') = some e') :
    ∀ f, e'.kind ≠ .ub f :=
  Thread.not_last hX he' (by have := (List.getElem?_eq_some_iff.mp
    (show (X.tr g)[j]? = some e from he)).1; omega)

/-- **Forward induction along a softmax lane** from its state at event `i`: a property of the
control state and the event index that holds at `i` and that the steps along non-UB events
preserve holds at every later softmax state. -/
theorem lift_from {g i : Nat} (P : Softmax.Control.D → Nat → Prop) {di : Softmax.Control.D}
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.softmax, di⟩)))
    (h0 : P di i)
    (hstep : ∀ j d e d', i ≤ j →
      V5.Frame.stateAt (Thread.ctl p L) X g j = some (some (.inr ⟨.softmax, d⟩)) →
      P d j → X.get (g, j) = some e → (∀ f, e.kind ≠ .ub f) →
      Softmax.Control.succ p L g d e = some (some d') → P d' (j + 1)) :
    ∀ j d, i ≤ j → j ≤ (X.tr g).length →
      (∀ j' e', i ≤ j' → j' < j → X.get (g, j') = some e' → ∀ f, e'.kind ≠ .ub f) →
      V5.Frame.stateAt (Thread.ctl p L) X g j = some (some (.inr ⟨.softmax, d⟩)) → P d j := by
  intro j
  induction j with
  | zero =>
    intro d hj _ _ h
    obtain rfl : i = 0 := by omega
    rw [hσ] at h
    cases h; exact h0
  | succ j ih =>
    intro d hj hl hub h
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rw [hσ] at h; cases h; exact h0
    rcases Thread.step_of h with ⟨hl', -⟩ | ⟨σ, e, hσj, he, hn⟩
    · omega
    · cases σ with
      | inl s =>
        obtain ⟨s', hs'⟩ := Thread.inl_le (R := Thread.roleCtl p L) hσj (show i ≤ j by omega)
        rw [hσ] at hs'; cases hs'
      | inr a =>
        obtain ⟨i0, d0⟩ := a
        obtain ⟨rfl, hn'⟩ := Thread.br_next_inr_some (R := Thread.roleCtl p L) hn
        exact hstep j d0 e d (by omega) hσj
          (ih d0 (by omega) (by omega) (fun j' e' h1 h2 h3 => hub j' e' h1 (by omega) h3) hσj) he
          (hub j e (by omega) (by omega) he) hn'


/-- The kinds of a startup event. -/
theorem start_kinds (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) {s : Startup.D}
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inl s))) :
    (∃ md a b c r o, e.kind = .shfl md a b c r o) ∨ (∃ msk inst ld, e.kind = .elect msk inst ld) ∨
    (∃ ml c, e.kind = .mbInit ml c) ∨ e.kind = .fenceMbarInit ∨ e.kind = .bar 0 none .sync := by
  have hE := Thread.start_ev hp hX he hub hσ
  have hx := Thread.inl_exit (R := Thread.roleCtl p L) hσ
  unfold Startup.Ev at hE
  cases hs : s.site with
  | sh j =>
    rw [hs] at hE
    left
    rcases j with ⟨_ | _ | _ | j, hj⟩
    · obtain ⟨r, ok, h⟩ := hE; exact ⟨_, _, _, _, _, _, h⟩
    · obtain ⟨r, ok, h⟩ := hE; exact ⟨_, _, _, _, _, _, h⟩
    · obtain ⟨r, ok, h⟩ := hE; exact ⟨_, _, _, _, _, _, h⟩
    · omega
  | elect j =>
    rw [hs] at hE
    rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩
    · exact .inr (.inl ⟨_, inst, ld, h⟩)
    · exact absurd h (hub f)
  | init n =>
    rw [hs] at hE
    rcases hE with ⟨ml, c, h⟩ | ⟨f, h⟩
    · exact .inr (.inr (.inl ⟨ml, c, h⟩))
    · exact absurd h (hub f)
  | fence => rw [hs] at hE; exact .inr (.inr (.inr (.inl hE)))
  | bar => rw [hs] at hE; exact .inr (.inr (.inr (.inr hE)))
  | enter r => unfold Thread.exit at hx; rw [hs] at hx; cases hx

/-- **The softmax state at an event**: under tracking, an event of a softmax lane that is not
undefined behaviour and is not of a startup kind fires at a softmax state. -/
theorem soft_state (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) {g k : Nat} (hw : warp L g < 8) {e : Event}
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hns : ¬ ((∃ md a b c r o, e.kind = .shfl md a b c r o) ∨
      (∃ msk inst ld, e.kind = .elect msk inst ld) ∨ (∃ ml c, e.kind = .mbInit ml c) ∨
      e.kind = .fenceMbarInit ∨ e.kind = .bar 0 none .sync)) :
    ∃ d : Softmax.Control.D,
      V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) := by
  have hi : Role.ofWarp (Thread.warp L g) = .softmax := by
    have hw' : Thread.warp L g < 8 := hw
    unfold Role.ofWarp; simp [hw']
  rcases Thread.role_at hp hX ht he hub hi with ⟨s, hs⟩ | h
  · exact absurd (start_kinds hp hX he hub hs) hns
  · exact h

/-- After a softmax state, every event that is not undefined behaviour fires at a softmax
state. -/
theorem soft_state_after (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) {g i k : Nat} (hw : warp L g < 8)
    {di : Softmax.Control.D}
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.softmax, di⟩)))
    (hik : i ≤ k) {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ d : Softmax.Control.D,
      V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) := by
  have hi : Role.ofWarp (Thread.warp L g) = .softmax := by
    have hw' : Thread.warp L g < 8 := hw
    unfold Role.ofWarp; simp [hw']
  rcases Thread.role_at hp hX ht he hub hi with ⟨s, hs⟩ | h
  · obtain ⟨s', hs'⟩ := Thread.inl_le (R := Thread.roleCtl p L) hs hik
    rw [hσ] at hs'; cases hs'
  · exact h

/-- The states between a P store and its store wait. -/
@[expose] def PreWaitSt (d : Softmax.Control.D) : Prop :=
  (∃ r q, d.site = .pst r q ∧ d.k = 0 ∧ d.site.delayed = false) ∨ ∃ r j, d.site = .pwst r j

theorem st_site {g : Nat} {d : Softmax.Control.D} {e : Event} (hE : Softmax.Control.Ev p L g d e)
    (hi : Softmax.Control.Inv d) {a vals sh} (hk : e.kind = .tc (.st a vals sh)) :
    ∃ r q, d.site = .pst r q ∧ (d.site.delayed = false ∨ d.k ≠ 0) := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
    Softmax.tcLdOrUb, hk] at hE <;> (try split at hE) <;> simp at hE
  rename_i hc
  refine ⟨_, _, rfl, ?_⟩
  simp only at hc ⊢
  generalize (Softmax.Site.pst _ _).delayed = b at hc ⊢
  cases b
  · exact .inl rfl
  · refine .inr fun h0 => hc ?_
    subst h0; rfl

theorem succ_preWaitSt {g : Nat} {d d' : Softmax.Control.D} {e : Event} {r : Softmax.Rd}
    {q : Fin 4} (hs : d.site = .pst r q) (hk : d.site.delayed = false ∨ d.k ≠ 0)
    (h : Softmax.Control.succ p L g d e = some (some d')) : PreWaitSt d' := by
  rcases d with ⟨site, v, k, acc⟩
  simp only at hs; subst hs
  unfold PreWaitSt
  cases r <;> simp only [Softmax.Control.succ] at h
  all_goals (fin_cases q <;> simp only [Softmax.pstNext, Fin.zero_eta, Fin.isValue] at h ⊢)
  all_goals (try split at h)
  all_goals (simp only [Option.some.injEq] at h; subst h)
  all_goals first
    | exact .inl ⟨_, _, rfl, rfl, rfl⟩
    | exact .inr ⟨_, _, rfl⟩
    | (rename_i hk0; subst hk0; simp [Softmax.Site.delayed] at hk)


theorem get_lt {g k : Nat} {e : Event} (he : X.get (g, k) = some e) : k < (X.tr g).length :=
  (List.getElem?_eq_some_iff.mp (show (X.tr g)[k]? = some e from he)).1

theorem same_state {g k : Nat} {d d' : Softmax.Control.D}
    (h : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (h' : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d'⟩))) :
    d = d' := by
  rw [h] at h'
  simp only [Option.some.injEq, Sum.inr.injEq] at h'
  exact eq_of_heq (Sigma.mk.inj_iff.mp h').2

/-- **A wait between two events of a softmax lane**: from the state at `i`, the lane's states
stay in `A` until an event of kind `W`; an event at an `A` state is never a `Tgt` event. Then a
`W` event lies between `i` and every later `Tgt` event. -/
theorem wait_before (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) {g i : Nat} (hg : g < L.threads)
    (hw : warp L g < 8) {di : Softmax.Control.D}
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.softmax, di⟩)))
    (A : Softmax.Control.D → Prop) (W : Kind) (Tgt : Event → Prop)
    (hA0 : ∀ e d', X.get (g, i) = some e → Softmax.Control.succ p L g di e = some (some d') → A d')
    (hstep : ∀ d ev d', A d → Softmax.Control.Ev p L g d ev → (∀ f, ev.kind ≠ .ub f) →
      ev.kind ≠ W → Softmax.Control.succ p L g d ev = some (some d') → A d')
    (htgt : ∀ d ev, A d → Softmax.Control.Ev p L g d ev → (∀ f, ev.kind ≠ .ub f) → Tgt ev → False)
    {f : Nat} {ef : Event} (hif : i < f) (hef : X.get (g, f) = some ef)
    (hubf : ∀ f, ef.kind ≠ .ub f) (htf : Tgt ef) :
    ∃ w pc, i < w ∧ w < f ∧ At X g w ⟨pc, W⟩ := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have key := lift_from (P := fun d j => i < j → j ≤ f → A d) hσ (fun h => by omega)
    (by
      intro j d0 e d' hij hσj hP hej hub0 hn hj1 hj1f
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · rw [same_state hσj hσ] at hn
        exact hA0 e d' hej hn
      · have hA := hP hlt (by omega)
        obtain ⟨hE0, -⟩ := ev_at hp hX hg hej hub0 hσj
        refine hstep d0 e d' hA hE0 hub0 (fun hW => ?_) hn
        obtain ⟨pc0, kd0⟩ := e
        simp only at hW; subst hW
        exact hno j pc0 hlt (by omega) hej)
  obtain ⟨df, hσf⟩ := soft_state_after hp hX ht hw hσ hif.le hef hubf
  have hA := key f df hif.le (get_lt hef).le
    (fun j' e' _ h2 h3 => noub_before hX hef h2 h3) hσf hif le_rfl
  exact htgt df ef hA (ev_at hp hX hg hef hubf hσf).1 hubf htf

variable (p) in
/-- **A P store's `wait::st` precedes the lane's next non-`tcgen05` event.** -/
theorem st_wait (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g k a vals}, g < L.threads → IsSoft L g → X.TSt (g, k) a vals .s32x32b →
      ∀ f, Tm.NonTcAfter X g k f → ∃ w pc, k < w ∧ w < f ∧ At X g w ⟨pc, .tc .waitSt⟩ := by
  intro g k a vals hg hs ⟨pc, he⟩ f ⟨hkf, ef, hef, hntc, hubf⟩
  have hw : warp L g < 8 := hs
  have hube : ∀ f, Kind.tc (.st a vals .s32x32b) ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw he hube (by simp)
  obtain ⟨hE, hi⟩ := ev_at hp hX hg he hube hσ
  obtain ⟨r, q, hsq, hdk⟩ := st_site hE hi rfl
  refine wait_before hp hX ht hg hw hσ PreWaitSt _ (fun ev => ∀ tk, ev.kind ≠ .tc tk)
    (fun e d' _ hn => succ_preWaitSt hsq hdk hn) ?_ ?_ hkf hef hubf hntc
  · intro d0 ev d' hA hE0 hub0 hW hn
    rcases hA with ⟨r', q', hs', -, hd'⟩ | ⟨r', j', hs'⟩
    · exact succ_preWaitSt hs' (.inl hd') hn
    · rcases d0 with ⟨site0, v0, k0, acc0⟩
      simp only at hs'; subst hs'
      simp only [Softmax.Control.Ev] at hE0
      rcases hE0 with h0 | ⟨f0, h0⟩
      · exact absurd h0 hW
      · exact absurd h0 (hub0 f0)
  · intro d0 ev hA hE0 hub0 hT
    rcases d0 with ⟨site0, v0, k0, acc0⟩
    rcases hA with ⟨r', q', hs', -, hd'⟩ | ⟨r', j', hs'⟩
    · simp only at hs' hd'; subst hs'
      simp only [Softmax.Control.Ev, hd', Bool.false_and] at hE0
      rcases hE0 with ⟨_, _, _, h0⟩ | ⟨f0, h0⟩
      · exact hT _ h0
      · exact hub0 f0 h0
    · simp only at hs'; subst hs'
      simp only [Softmax.Control.Ev] at hE0
      rcases hE0 with h0 | ⟨f0, h0⟩
      · exact hT _ h0
      · exact hub0 f0 h0

/-- The states between a round's score loads and their `wait::ld`. -/
@[expose] def PreWaitLd (d : Softmax.Control.D) : Prop :=
  (∃ r c, d.site = .sld r c ∧ r ≠ .plain) ∨ (∃ c, d.site = .sldw c ∧ d.k = 1) ∨
  (∃ b, d.site = .wb b) ∨ (∃ b c, d.site = .bld b c) ∨ (∃ b, d.site = .fence b) ∨
  (∃ b, d.site = .bsync b) ∨ (∃ b, d.site = .barr b) ∨ d.site = .stat false ∨
  (∃ r, d.site = .narr r ∧ r ≠ .plain) ∨ (∃ r, d.site = .pst r 0 ∧ d.k = 0 ∧ r ≠ .plain)

theorem succ_sld {g : Nat} {d d' : Softmax.Control.D} {e : Event} {r : Softmax.Rd} {c : Fin 4}
    (hs : d.site = .sld r c) (h : Softmax.Control.succ p L g d e = some (some d')) :
    PreWaitLd d' := by
  rcases d with ⟨site, v, k, acc⟩
  simp only at hs; subst hs
  unfold PreWaitLd
  simp only [Softmax.Control.succ] at h
  split at h
  · cases r <;> simp only [Option.some.injEq] at h <;> subst h
    · split_ifs <;> simp [Softmax.afterLoads]
    · split_ifs <;> simp [Softmax.afterLoads]
    · simp
  · cases h

theorem succ_preWaitLd {g : Nat} {d d' : Softmax.Control.D} {ev : Event}
    (hA : PreWaitLd d) (hE : Softmax.Control.Ev p L g d ev) (hub : ∀ f, ev.kind ≠ .ub f)
    (hW : ev.kind ≠ .tc .waitLd) (h : Softmax.Control.succ p L g d ev = some (some d')) :
    PreWaitLd d' := by
  rcases d with ⟨site, v, k, acc⟩
  rcases hA with ⟨r, c, hs, hr⟩ | ⟨c, hs, hk⟩ | ⟨b, hs⟩ | ⟨b, c, hs⟩ | ⟨b, hs⟩ | ⟨b, hs⟩ |
    ⟨b, hs⟩ | hs | ⟨r, hs, hr⟩ | ⟨r, hs, hk, hr⟩ <;> simp only at hs <;> subst hs
  · exact succ_sld rfl h
  · subst hk
    simp only [Softmax.Control.Ev] at hE
    rcases hE with h0 | ⟨f, h0⟩
    exacts [absurd h0 hW, absurd h0 (hub f)]
  rotate_left 7
  · subst hk
    cases r
    · exact absurd hE hW
    · exact absurd hE hW
    · exact absurd rfl hr
  all_goals (unfold PreWaitLd; simp only [Softmax.Control.succ] at h)
  all_goals (repeat' split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> simp only [Softmax.Control.D.ite, Softmax.Control.D.mk'] <;>
    (try split_ifs) <;> simp_all

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem preWaitLd_tgt {g : Nat} (hw : warp L g < 8) (hnb : (Softmax.nbW L g).toNat ≠ 2)
    {d : Softmax.Control.D}
    {ev : Event} (hA : PreWaitLd d) (hE : Softmax.Control.Ev p L g d ev)
    (hub : ∀ f, ev.kind ≠ .ub f)
    (ht : arrivesOn (Tm.pFull L (g / L.block) (warp L g / 4)) ev = true ∨
      ∃ cnt md, ev.kind = .bar barTmem cnt md) : False := by
  rcases d with ⟨site, v, k, acc⟩
  rcases hA with ⟨r, c, hs, hr⟩ | ⟨c, hs, hk⟩ | ⟨b, hs⟩ | ⟨b, c, hs⟩ | ⟨b, hs⟩ | ⟨b, hs⟩ |
    ⟨b, hs⟩ | hs | ⟨r, hs, hr⟩ | ⟨r, hs, hk, hr⟩ <;> simp only at hs <;> subst hs
  all_goals (try subst hk)
  all_goals simp only [Softmax.Control.Ev, Softmax.tcLdOrUb, Softmax.rdOrUb, Softmax.pollOff,
    Softmax.arrOff] at hE
  all_goals (rcases ht with ht | ⟨cnt, md, ht⟩)
  all_goals (try split at hE)
  all_goals (try (rw [ht] at hE))
  all_goals (try simp at hE)
  all_goals first
    | (simp [barTmem] at hE; done)
    | exact hnb hE.1.symm
    | (rcases hE with ⟨_, _, _, h0⟩ | ⟨f, h0⟩ <;>
        first | exact hub _ h0 | (simp [arrivesOn, sourceArrive, h0] at ht; done))
    | (rcases hE with ⟨_, _, h0⟩ | ⟨f, h0⟩ <;>
        first | exact hub _ h0 | (simp [arrivesOn, sourceArrive, h0] at ht; done))
    | (rcases hE with h0 | ⟨f, h0⟩
       · simp [arrivesOn, sourceArrive, h0] at ht
       · exact hub _ h0)
    | (obtain ⟨_, _, h0⟩ := hE; simp [arrivesOn, sourceArrive, h0] at ht; done)
    | (simp [arrivesOn, sourceArrive, hE] at ht; done)
    | (rcases hE with h0 | h0 <;> simp [arrivesOn, sourceArrive, h0] at ht; done)
    | (simp only [arrivesOn, sourceArrive, hE, Softmax.bl, Tm.pFull, Tm.bar, Softmax.stS,
        decide_eq_true_eq, Loc.mk.injEq] at ht; split_ifs at ht <;> omega)


theorem ld_site {g : Nat} {d : Softmax.Control.D} {e : Event} (hE : Softmax.Control.Ev p L g d e)
    (hi : Softmax.Control.Inv d) {a vals sh} (hk : e.kind = .tc (.ld a vals sh)) :
    ∃ r c, d.site = .sld r c := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
    Softmax.tcLdOrUb, hk] at hE <;> (try split at hE) <;> simp at hE
  · exact ⟨_, _, rfl⟩
  · rename_i hc
    simp only [Softmax.Control.Inv, Softmax.Control.midOk, Softmax.Site.first] at hi
    rcases hi with ⟨-, -, h⟩ | ⟨h, -⟩
    · cases h
    · subst h; exact absurd rfl hc

/-- **A score load's `wait::ld` precedes the lane's later P-full arrivals and barrier-2
events.** -/
theorem ld_wait_tgt (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) {g i a : Nat} {vals : List Value} {sh : TcShape}
    (hg : g < L.threads) (hw : warp L g < 8) (hl : X.TLd (g, i) a vals sh) {f : Nat} {ef : Event}
    (hif : i < f) (hef : X.get (g, f) = some ef) (hubf : ∀ f, ef.kind ≠ .ub f)
    (htf : arrivesOn (Tm.pFull L (g / L.block) (warp L g / 4)) ef = true ∨
      ∃ cnt md, ef.kind = .bar barTmem cnt md) :
    ∃ w pc, i < w ∧ w < f ∧ At X g w ⟨pc, .tc .waitLd⟩ := by
  obtain ⟨pc, he⟩ := hl
  have hube : ∀ f, Kind.tc (.ld a vals sh) ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw he hube (by simp)
  obtain ⟨hE, hi⟩ := ev_at hp hX hg he hube hσ
  obtain ⟨r, c, hsq⟩ := ld_site hE hi rfl
  have hnb : (Softmax.nbW L g).toNat ≠ 2 := by rw [nbW_eq hw]; unfold statId; omega
  exact wait_before hp hX ht hg hw hσ PreWaitLd _ _
    (fun e d' _ hn => succ_sld hsq hn)
    (fun _ _ _ hA hE0 hub0 hW hn => succ_preWaitLd hA hE0 hub0 hW hn)
    (fun _ _ hA hE0 hub0 hT => preWaitLd_tgt hw hnb hA hE0 hub0 hT) hif hef hubf htf


/-- The site of a barrier-2 arrival is `barEnd`; of a `setmaxnreg`, `setmax`. -/
theorem bar2_site {g : Nat} {d : Softmax.Control.D} {e : Event} (hE : Softmax.Control.Ev p L g d e)
    (hw : warp L g < 8) {cnt : Option Nat} (hk : e.kind = .bar barTmem cnt .arrive) :
    ∃ l, d.site = .barEnd l := by
  have hnb : (Softmax.nbW L g).toNat ≠ 2 := by rw [nbW_eq hw]; unfold statId; omega
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
    Softmax.tcLdOrUb, hk, barTmem] at hE <;> (try split at hE) <;> simp at hE
  all_goals first | exact ⟨_, rfl⟩ | exact absurd hE.1.symm hnb

theorem setmax_site {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hE : Softmax.Control.Ev p L g d e) {inc n t} (hk : e.kind = .setMaxReg inc n t) :
    d.site = .setmax := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
    Softmax.tcLdOrUb, hk] at hE <;> (try split at hE) <;> simp at hE
  rfl

variable (p) in
theorem bar2_last (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g i j pc cnt f}, g < L.threads → Thread.InRole p L X g i .softmax →
      At X g i ⟨pc, .bar barTmem cnt .arrive⟩ → i < j → At X g j f →
      isBarId barTmem f = false := by
  intro g i j pc cnt f hg hq he hij hf
  obtain ⟨hw, d, hσ⟩ := in_role hq
  by_cases hubf : ∀ fl, f.kind ≠ .ub fl
  swap
  · simp only [not_forall, not_not] at hubf
    obtain ⟨fl, h⟩ := hubf
    obtain ⟨pcf, kf⟩ := f
    simp only at h; subst h; rfl
  obtain ⟨hE, -⟩ := ev_at hp hX hg he (fun f h => by cases h) hσ
  obtain ⟨l, hs⟩ := bar2_site hE hw rfl
  have key := lift_from (P := fun d j => i < j → ∃ l', d.site = .exit l') hσ (fun h => by omega)
    (by
      intro j' d0 e d' hij' hσj hP hej hub0 hn _
      rcases Nat.eq_or_lt_of_le hij' with rfl | hlt
      · rw [same_state hσj hσ] at hn
        rcases d with ⟨site, v, k, acc⟩
        simp only at hs; subst hs
        simp only [Softmax.Control.succ, Option.some.injEq] at hn
        subst hn; exact ⟨_, rfl⟩
      · obtain ⟨l', hs'⟩ := hP hlt
        rcases d0 with ⟨site, v, k, acc⟩
        simp only at hs'; subst hs'
        simp only [Softmax.Control.succ] at hn
        cases hn)
  obtain ⟨df, hσf⟩ := soft_state_after hp hX ht hw hσ hij.le hf hubf
  obtain ⟨l', hs'⟩ := key j df hij.le (get_lt hf).le
    (fun j' e' _ h2 h3 => noub_before hX hf h2 h3) hσf hij
  obtain ⟨hEf, -⟩ := ev_at hp hX hg hf hubf hσf
  rcases df with ⟨site, v, k, acc⟩
  simp only at hs'; subst hs'
  simp only [Softmax.Control.Ev] at hEf
  obtain ⟨pcf, kf⟩ := f
  simp only at hEf; subst hEf; rfl

/-- A `setmaxnreg` of a softmax lane is its role's first event. -/
theorem setmax_first (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) (hq : Thread.InRole p L X g k .softmax) {e : Event} (he : At X g k e)
    {inc n t} (hk : e.kind = .setMaxReg inc n t) : ∀ j < k, ¬ Thread.InRole p L X g j .softmax := by
  intro j hjk hqj
  obtain ⟨hw, d, hσ⟩ := in_role hq
  obtain ⟨-, dj, hσj⟩ := in_role hqj
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨hE, -⟩ := ev_at hp hX hg he hub hσ
  have hs := setmax_site hE hk
  have key := lift_from (P := fun d j' => j < j' → d.site ≠ .setmax) hσj (fun h => by omega)
    (fun j' d0 e d' _ _ _ _ _ hn _ => succ_ne_setmax hn)
  exact key k d hjk.le (get_lt he).le (fun j' e' _ h2 h3 => noub_before hX he h2 h3) hσ hjk hs

theorem succ_to_parr {g : Nat} {d d' : Softmax.Control.D} {e : Event} {r : Softmax.Rd}
    (h : Softmax.Control.succ p L g d e = some (some d')) (hs : d'.site = .parr r) :
    d.site = .pwst r 0 := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ] at h
  all_goals (repeat' split at h) <;>
    simp_all [Softmax.Control.D.ite, Softmax.Control.D.mk', Softmax.Control.scAt,
      Softmax.Control.passStart, Softmax.Control.scanExit, Softmax.Control.loopHead,
      Softmax.Control.afterTotal, Softmax.Control.afterTiles, Softmax.Control.plainEntry,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.afterRound, Softmax.Control.word32, Softmax.afterLoads, Softmax.pstNext]
  all_goals (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> (repeat' split at hs) <;> (try simp_all)
  all_goals (rcases h with ⟨-, -, rfl⟩; simp at hs)

theorem succ_to_pwst0 {g : Nat} {d d' : Softmax.Control.D} {e : Event} {r : Softmax.Rd}
    (h : Softmax.Control.succ p L g d e = some (some d')) (hs : d'.site = .pwst r 0) :
    d.site = .pst r 2 := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ] at h
  all_goals (repeat' split at h) <;>
    simp_all [Softmax.Control.D.ite, Softmax.Control.D.mk', Softmax.Control.scAt,
      Softmax.Control.passStart, Softmax.Control.scanExit, Softmax.Control.loopHead,
      Softmax.Control.afterTotal, Softmax.Control.afterTiles, Softmax.Control.plainEntry,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.afterRound, Softmax.Control.word32, Softmax.afterLoads, Softmax.pstNext]
  all_goals (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> (repeat' split at hs) <;> (try simp_all)
  all_goals (rcases h with ⟨-, -, rfl⟩; simp at hs)

theorem succ_to_pst2 {g : Nat} {d d' : Softmax.Control.D} {e : Event} {r : Softmax.Rd}
    (h : Softmax.Control.succ p L g d e = some (some d')) (hs : d'.site = .pst r 2) :
    d.site = .pst r 1 := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ] at h
  all_goals (repeat' split at h) <;>
    simp_all [Softmax.Control.D.ite, Softmax.Control.D.mk', Softmax.Control.scAt,
      Softmax.Control.passStart, Softmax.Control.scanExit, Softmax.Control.loopHead,
      Softmax.Control.afterTotal, Softmax.Control.afterTiles, Softmax.Control.plainEntry,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.afterRound, Softmax.Control.word32, Softmax.afterLoads, Softmax.pstNext]
  all_goals (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> (repeat' split at hs) <;> (try simp_all)
  all_goals (rcases h with ⟨-, -, rfl⟩; simp at hs)

theorem succ_to_pst1 {g : Nat} {d d' : Softmax.Control.D} {e : Event} {r : Softmax.Rd}
    (h : Softmax.Control.succ p L g d e = some (some d')) (hs : d'.site = .pst r 1) :
    d.site = .pst r 0 ∧ (d.site.delayed = false ∨ d.k ≠ 0) := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ] at h
  all_goals (repeat' split at h) <;>
    simp_all [Softmax.Control.D.ite, Softmax.Control.D.mk', Softmax.Control.scAt,
      Softmax.Control.passStart, Softmax.Control.scanExit, Softmax.Control.loopHead,
      Softmax.Control.afterTotal, Softmax.Control.afterTiles, Softmax.Control.plainEntry,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.afterRound, Softmax.Control.word32, Softmax.afterLoads, Softmax.pstNext]
  all_goals (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> (repeat' split at hs) <;> (try simp_all)
  all_goals first
    | (rcases h with ⟨-, -, rfl⟩; simp at hs)
    | (subst hs; exact .inl rfl)

theorem succ_to_pws {g : Nat} {d d' : Softmax.Control.D} {e : Event} {r : Softmax.Rd}
    (h : Softmax.Control.succ p L g d e = some (some d')) (hs : d'.site = .pws r) :
    d.site = .pwst r 1 := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ] at h
  all_goals (repeat' split at h) <;>
    simp_all [Softmax.Control.D.ite, Softmax.Control.D.mk', Softmax.Control.scAt,
      Softmax.Control.passStart, Softmax.Control.scanExit, Softmax.Control.loopHead,
      Softmax.Control.afterTotal, Softmax.Control.afterTiles, Softmax.Control.plainEntry,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.afterRound, Softmax.Control.word32, Softmax.afterLoads, Softmax.pstNext]
  all_goals (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> (repeat' split at hs) <;> (try simp_all)
  all_goals first
    | (rcases h with ⟨-, -, rfl⟩; simp at hs)
    | (apply Fin.ext; simp only [Fin.val_one]; omega)

theorem succ_to_pwst1 {g : Nat} {d d' : Softmax.Control.D} {e : Event} {r : Softmax.Rd}
    (h : Softmax.Control.succ p L g d e = some (some d')) (hs : d'.site = .pwst r 1) :
    d.site = .pst r 3 := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ] at h
  all_goals (repeat' split at h) <;>
    simp_all [Softmax.Control.D.ite, Softmax.Control.D.mk', Softmax.Control.scAt,
      Softmax.Control.passStart, Softmax.Control.scanExit, Softmax.Control.loopHead,
      Softmax.Control.afterTotal, Softmax.Control.afterTiles, Softmax.Control.plainEntry,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.afterRound, Softmax.Control.word32, Softmax.afterLoads, Softmax.pstNext]
  all_goals (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> (repeat' split at hs) <;> (try simp_all)
  all_goals (rcases h with ⟨-, -, rfl⟩; simp at hs)

theorem succ_to_pst3 {g : Nat} {d d' : Softmax.Control.D} {e : Event} {r : Softmax.Rd}
    (h : Softmax.Control.succ p L g d e = some (some d')) (hs : d'.site = .pst r 3) :
    d.site = .parr r := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ] at h
  all_goals (repeat' split at h) <;>
    simp_all [Softmax.Control.D.ite, Softmax.Control.D.mk', Softmax.Control.scAt,
      Softmax.Control.passStart, Softmax.Control.scanExit, Softmax.Control.loopHead,
      Softmax.Control.afterTotal, Softmax.Control.afterTiles, Softmax.Control.plainEntry,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.afterRound, Softmax.Control.word32, Softmax.afterLoads, Softmax.pstNext]
  all_goals (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> (repeat' split at hs) <;> (try simp_all)
  all_goals (rcases h with ⟨-, -, rfl⟩; simp at hs)

theorem succ_to_finarr {g : Nat} {d d' : Softmax.Control.D} {e : Event}
    (h : Softmax.Control.succ p L g d e = some (some d')) (hs : d'.site = .finarr) :
    d.site = .fin 1 := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ] at h
  all_goals (repeat' split at h) <;>
    simp_all [Softmax.Control.D.ite, Softmax.Control.D.mk', Softmax.Control.scAt,
      Softmax.Control.passStart, Softmax.Control.scanExit, Softmax.Control.loopHead,
      Softmax.Control.afterTotal, Softmax.Control.afterTiles, Softmax.Control.plainEntry,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.afterRound, Softmax.Control.word32, Softmax.afterLoads, Softmax.pstNext]
  all_goals (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> (repeat' split at hs) <;> (try simp_all)
  all_goals (rcases h with ⟨-, -, rfl⟩; simp at hs)


/-- **One step back** from a softmax state other than the first, inside the trace. -/
theorem back {g n : Nat} {d' : Softmax.Control.D}
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g n = some (some (.inr ⟨.softmax, d'⟩)))
    (hn : n ≤ (X.tr g).length) (hd : d'.site ≠ .setmax) :
    ∃ n' d e, n = n' + 1 ∧
      V5.Frame.stateAt (Thread.ctl p L) X g n' = some (some (.inr ⟨.softmax, d⟩)) ∧
      X.get (g, n') = some e ∧ Softmax.Control.succ p L g d e = some (some d') := by
  rcases n with _ | n
  · rw [Thread.stateAt_zero_br] at hσ; simp at hσ
  obtain ⟨d, e, h1, h2, h3⟩ := pred_soft hσ (by omega) hd
  exact ⟨n, d, e, rfl, h1, h2, h3⟩

/-- The polls of an object do not change over an event that is not a poll. -/
theorem polls_succ {g j : Nat} {e : Event} (he : X.get (g, j) = some e)
    (hw : ∀ l par ok acq sc, e.kind ≠ .wait l par ok acq sc) (b : Mb) :
    polls L X g (j + 1) b = polls L X g j b := by
  unfold polls pre okPolls
  rw [Thread.countP_succ he, okPoll_notWait hw]
  rfl



theorem stg_mod {g : Nat} (hw : warp L g < 8) : softStage L g % 2 = warp L g / 4 := by
  unfold softStage; omega

theorem sPolls_eq {g : Nat} (hw : warp L g < 8) (i : Nat) :
    Tm.sPolls L X g (warp L g / 4) i = polls L X g i (.sFull (sfOf L g)) := by
  simp only [Tm.sPolls, polls, pre, Mb.loc, Mb.off, Tm.sFull, stg_mod hw, cta]

theorem pArr_eq {g : Nat} (hw : warp L g < 8) (i : Nat) :
    Tm.pArr L X g (warp L g / 4) i = arrs L X g i (.pFull (sfOf L g)) := by
  simp only [Tm.pArr, arrs, pre, Mb.loc, Mb.off, Tm.pFull, stg_mod hw, cta]

/-- The refined event table at an event of a softmax state. -/
theorem evX_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) (hw : warp L g < 8) {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) {d : Softmax.Control.D}
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))) :
    EvX p L g d e := by
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := Thread.fires hp hX he hub hσ
  exact evX hp hg hw hat hi.1 hc hf hub

theorem sat_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) (hw : warp L g < 8) {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) {d : Softmax.Control.D}
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))) :
    SAt p L m X g k d e := ⟨hp, hX, hg, hw, hσ, he, hub⟩


/-- **An arrival of a softmax lane**: its state, site and object. -/
theorem arr_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) {g k : Nat} (hg : g < L.threads)
    (hw : warp L g < 8) {e : Event} (he : X.get (g, k) = some e) {b : Mb} {tx c : Nat}
    {rel : Bool} {sc : MbarScope} (hk : e.kind = .arrive (b.loc L (cta L g)) tx c rel sc) :
    ∃ d, SAt p L m X g k d e ∧
      ((∃ r, d.site = .barr r) ∧ b = .biasEmpty (sfOf L g) ∨
       (∃ r, d.site = .parr r) ∧ b = .pFull (sfOf L g) ∨
       (∃ r, d.site = .parr2 r) ∧ b = .p2Full (sfOf L g)) := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw he hub (by rw [hk]; simp)
  refine ⟨d, sat_of hp hX hg hw he hub hσ, ?_⟩
  obtain ⟨hE, -⟩ := ev_at hp hX hg he hub hσ
  rcases arrive_site hE hk with ⟨r, hs, h1⟩ | ⟨r, hs, h1⟩ | ⟨r, hs, h1⟩
  · rw [loc_biasEmpty hw] at h1; exact .inl ⟨⟨r, hs⟩, mb_inj h1⟩
  · rw [loc_pFull hw] at h1; exact .inr (.inl ⟨⟨r, hs⟩, mb_inj h1⟩)
  · rw [loc_p2Full hw] at h1; exact .inr (.inr ⟨⟨r, hs⟩, mb_inj h1⟩)

variable (p) in
theorem p_gate (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g k e} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
      IsSoft L g → At X g k e → e.kind = .arrive ((Mb.pFull st).loc L (cta L g)) tx c rel sc →
      arrs L X g k (.pFull st) + 1 = polls L X g k (.sFull st) := by
  intro g k e st tx c rel sc hg hs he hk
  obtain ⟨d, h, hc⟩ := arr_at hp hX ht hg hs he hk
  rcases hc with ⟨-, hb⟩ | ⟨⟨r, hr⟩, hb⟩ | ⟨-, hb⟩ <;>
    simp only [Mb.pFull.injEq, reduceCtorEq] at hb
  subst hb; exact p_gate_at h hr

variable (p) in
theorem p2_gate (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hring : RingFacts L X) :
    ∀ {g k e} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
      At X g k e → e.kind = .arrive ((Mb.p2Full st).loc L (cta L g)) tx c rel sc →
      arrs L X g k (.p2Full st) + 1 = polls L X g k (.sFull st) := by
  intro g k e st tx c rel sc hg he hk
  have hs : IsSoft L g := (hring.arrive hg he hk).1.1
  obtain ⟨d, h, hc⟩ := arr_at hp hX ht hg hs he hk
  rcases hc with ⟨-, hb⟩ | ⟨-, hb⟩ | ⟨⟨r, hr⟩, hb⟩ <;>
    simp only [Mb.p2Full.injEq, reduceCtorEq] at hb
  subst hb; exact p2_gate_at h hr

variable (p) in
theorem bias_gate (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hring : RingFacts L X) :
    ∀ {g k e} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
      At X g k e → e.kind = .arrive ((Mb.biasEmpty st).loc L (cta L g)) tx c rel sc →
      arrs L X g k (.biasEmpty st) < polls L X g k (.biasFull st) ∧ lane L g = 0 := by
  intro g k e st tx c rel sc hg he hk
  have hs : IsSoft L g := (hring.arrive hg he hk).1.1
  obtain ⟨d, h, hc⟩ := arr_at hp hX ht hg hs he hk
  rcases hc with ⟨⟨r, hr⟩, hb⟩ | ⟨-, hb⟩ | ⟨-, hb⟩ <;>
    simp only [Mb.biasEmpty.injEq, reduceCtorEq] at hb
  subst hb; exact bias_gate_at h hr


/-- The site of a shared or global access. -/
theorem wr_site {g : Nat} {d : Softmax.Control.D} {e : Event} (hE : Softmax.Control.Ev p L g d e)
    {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs) :
    (∃ pl, d.site = .stat pl) ∨ ∃ j, d.site = .fin j := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
    Softmax.tcLdOrUb, hk] at hE <;> (try split at hE) <;> simp at hE
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

theorem rd_site {g : Nat} {d : Softmax.Control.D} {e : Event} (hE : Softmax.Control.Ev p L g d e)
    {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .rd a bs) :
    (∃ b c, d.site = .bld b c) ∨ (∃ s, d.site = .word s) ∨ d.site = .q0 ∨ d.site = .q1 ∨
      d.site = .uk := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
    Softmax.tcLdOrUb, hk] at hE <;> (try split at hE) <;> simp at hE <;> simp

variable (p) in
theorem ld (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g k a vals}, g < L.threads → IsSoft L g → X.TLd (g, k) a vals .s32x32b →
      1 ≤ polls L X g k (.sFull ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩) ∧
      ∀ j < vals.length, Tm.InS (softStage L g) (tcDataCell32 L g a j) := by
  intro g k a vals hg hw ⟨pc, he⟩
  have hub : ∀ f, Kind.tc (.ld a vals .s32x32b) ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw he hub (by simp)
  obtain ⟨hE, hi⟩ := ev_at hp hX hg he hub hσ
  obtain ⟨r, c, hs⟩ := ld_site hE hi rfl
  have hx := evX_at hp hX hg hw he hub hσ
  simp only [EvX, hs] at hx
  obtain ⟨a', vals', hk, hl, ha⟩ := hx
  simp only [Kind.tc.injEq, TcKind.ld.injEq] at hk
  obtain ⟨rfl, rfl, -⟩ := hk
  refine ⟨(ld_at (sat_of hp hX hg hw he hub hσ) hs).1, fun j hj => ?_⟩
  have hc := c.isLt
  simp only [Tm.InS, tcDataCell32, ha, sCol, softStage]
  omega


/-- **A P store**: its state, site and Tensor Memory columns. -/
theorem st_info (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) {g k a : Nat} {vals : List Value} {pc : Nat}
    (hg : g < L.threads) (hw : warp L g < 8)
    (he : X.get (g, k) = some ⟨pc, .tc (.st a vals .s32x32b)⟩) :
    ∃ d r q, SAt p L m X g k d ⟨pc, .tc (.st a vals .s32x32b)⟩ ∧ d.site = .pst r q ∧
      vals.length = 16 ∧ a % 2 ^ 16 = 128 * (warp L g / 4) + 64 + 16 * q.val := by
  have hub : ∀ f, Kind.tc (.st a vals .s32x32b) ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw he hub (by simp)
  obtain ⟨hE, hi⟩ := ev_at hp hX hg he hub hσ
  obtain ⟨r, q, hs, -⟩ := st_site hE hi rfl
  have hx := evX_at hp hX hg hw he hub hσ
  simp only [EvX, hs] at hx
  rcases hx with ⟨-, -, hk⟩ | ⟨-, a', vals', hk, hl, ha⟩
  · cases hk
  simp only [Kind.tc.injEq, TcKind.st.injEq] at hk
  obtain ⟨rfl, rfl, -⟩ := hk
  exact ⟨d, r, q, sat_of hp hX hg hw he hub hσ, hs, hl, by rw [ha, pCol]; ring⟩

theorem st_cells {g a q : Nat} (hq : q < 4)
    (ha : a % 2 ^ 16 = 128 * (warp L g / 4) + 64 + 16 * q) {j : Nat} (hj : j < 16) :
    Tm.InP (softStage L g) (tcDataCell32 L g a j) ∧
      (Tm.InPHigh (softStage L g) (tcDataCell32 L g a j) ↔ q = 3) := by
  simp only [Tm.InP, Tm.InPHigh, tcDataCell32, ha, softStage]
  omega

variable (p) in
theorem st (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g k a vals}, g < L.threads → IsSoft L g → X.TSt (g, k) a vals .s32x32b →
      (∀ j < vals.length, Tm.InP (softStage L g) (tcDataCell32 L g a j)) ∧
      ((∀ j < vals.length, ¬ Tm.InPHigh (softStage L g) (tcDataCell32 L g a j)) ∨
        ∀ j < vals.length, Tm.InPHigh (softStage L g) (tcDataCell32 L g a j)) := by
  intro g k a vals hg hw ⟨pc, he⟩
  obtain ⟨d, r, q, -, -, hl, ha⟩ := st_info hp hX ht hg hw he
  have hc := fun j (hj : j < vals.length) => st_cells q.isLt ha (j := j) (by omega)
  refine ⟨fun j hj => (hc j hj).1, ?_⟩
  by_cases h3 : q.val = 3
  · exact .inr fun j hj => (hc j hj).2.2 h3
  · exact .inl fun j hj h => h3 ((hc j hj).2.1 h)

variable (p) in
theorem stat_wr (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g k e} {a : Acc} {bs : List Byte}, g < L.threads → IsSoft L g → At X g k e →
      e.kind = .wr a bs → Sh.Contains L (cta L g) .stats a.loc ∧
        bars X g k (statId (softStage L g) (warp L g % 4)) ≤ polls L X g k
          (.credit ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩) + 1 := by
  intro g k e a bs hg hw he hk
  have hw' : warp L g < 8 := hw
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw he hub (by rw [hk]; simp)
  obtain ⟨hE, -⟩ := ev_at hp hX hg he hub hσ
  have h := sat_of hp hX hg hw he hub hσ
  have hx := evX_at hp hX hg hw he hub hσ
  have hrow : row L g < 128 := Nat.mod_lt _ (by decide)
  rcases wr_site hE hk with ⟨pl, hs⟩ | ⟨j, hs⟩
  · simp only [EvX, hs] at hx
    obtain ⟨a', bs', hk', hl, -⟩ := hx
    rw [hk] at hk'; simp only [Kind.wr.injEq] at hk'; obtain ⟨rfl, rfl⟩ := hk'
    refine ⟨?_, (stat_wr_at h hs).1⟩
    rw [hl]; simp only [Sh.Contains, statLoc, Sh.base, Sh.size]
    refine ⟨trivial, trivial, .inl ⟨?_, ?_⟩⟩ <;> omega
  · simp only [EvX, hs] at hx
    obtain ⟨a', bs', hk', hl, -⟩ := hx
    rw [hk] at hk'; simp only [Kind.wr.injEq] at hk'; obtain ⟨rfl, rfl⟩ := hk'
    refine ⟨?_, (fin_wr_at h hs).1⟩
    have := j.isLt
    rw [hl]; simp only [Sh.Contains, statLoc, Sh.base, Sh.size]
    refine ⟨trivial, trivial, .inl ⟨?_, ?_⟩⟩ <;> omega

variable (p) in
theorem bias_rd (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g k e} {a : Acc} {bs : List (Option Byte)}, g < L.threads → IsSoft L g →
      At X g k e → e.kind = .rd a bs → a.loc.space = .shared →
      ∃ st : Fin 2, Sh.Contains L (cta L g) (.bias st) a.loc ∧
        arrs L X g k (.biasEmpty st) < polls L X g k (.biasFull st) := by
  intro g k e a bs hg hw he hk hsp
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw he hub (by rw [hk]; simp)
  obtain ⟨hE, -⟩ := ev_at hp hX hg he hub hσ
  have hx := evX_at hp hX hg hw he hub hσ
  rcases rd_site hE hk with ⟨b, c, hs⟩ | ⟨s, hs⟩ | hs | hs | hs
  · simp only [EvX, hs] at hx
    obtain ⟨a', bs', hk', -, h2⟩ := hx
    rw [hk] at hk'; simp only [Kind.rd.injEq] at hk'
    refine ⟨sfOf L g, ?_, bias_rd_at (sat_of hp hX hg hw he hub hσ) hs⟩
    rw [hk'.1]; exact h2
  all_goals
    simp only [EvX, hs] at hx
    obtain ⟨a', bs', hk', h1⟩ := hx
    rw [hk] at hk'; simp only [Kind.rd.injEq] at hk'
    rw [hk'.1, h1] at hsp; cases hsp


/-- Polls are constant over a stretch of non-poll events. -/
theorem polls_const {g i w : Nat} (hiw : i ≤ w)
    (h : ∀ j e, i ≤ j → j < w → X.get (g, j) = some e →
      ∀ l par ok acq sc, e.kind ≠ .wait l par ok acq sc) (b : Mb) :
    polls L X g w b = polls L X g i b := by
  induction w, hiw using Nat.le_induction with
  | base => rfl
  | succ w hiw ih =>
    have hl : w < (X.tr g).length ∨ (X.tr g).length ≤ w := Nat.lt_or_ge _ _
    rcases hl with hl | hl
    · obtain ⟨e, he⟩ := Thread.get_of_lt (X := X) hl
      rw [polls_succ he (h w e hiw (by omega) he), ih fun j e h1 h2 h3 => h j e h1 (by omega) h3]
    · rw [← ih fun j e h1 h2 h3 => h j e h1 (by omega) h3]
      unfold polls pre
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- **The first `wait::st` after a P store keeps the store's S-full count.** -/
theorem st_wait_same (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) {g i a : Nat} {vals : List Value}
    (hg : g < L.threads) (hw : warp L g < 8) (hst : X.TSt (g, i) a vals .s32x32b) (f : Nat)
    (hf : Tm.NonTcAfter X g i f) :
    ∃ w pc, i < w ∧ w < f ∧ At X g w ⟨pc, .tc .waitSt⟩ ∧
      polls L X g w (.sFull (sfOf L g)) = polls L X g i (.sFull (sfOf L g)) := by
  classical
  have hex := st_wait p hp hX ht hg hw hst f hf
  let P := fun w => i < w ∧ w < f ∧ ∃ pc, At X g w ⟨pc, .tc .waitSt⟩
  have hP : ∃ w, P w := by
    obtain ⟨w, pc, h1, h2, h3⟩ := hex; exact ⟨w, h1, h2, pc, h3⟩
  have hmin : ∀ {j}, j < Nat.find hP → ¬ P j := fun h => Nat.find_min hP h
  obtain ⟨h1, h2, pc, h3⟩ := Nat.find_spec hP
  set w0 := Nat.find hP
  refine ⟨w0, pc, h1, h2, h3, ?_⟩
  obtain ⟨pci, he⟩ := hst
  have hube : ∀ f, Kind.tc (.st a vals .s32x32b) ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw he hube (by simp)
  obtain ⟨hE, hi⟩ := ev_at hp hX hg he hube hσ
  obtain ⟨r, q, hsq, hdk⟩ := st_site hE hi rfl
  have nw : ∀ j, i < j → j < w0 → ∀ pc', ¬ At X g j ⟨pc', .tc .waitSt⟩ :=
    fun j h1j h2j pc' hj => hmin h2j ⟨h1j, by omega, pc', hj⟩
  have key := lift_from (P := fun d j => i < j → j ≤ w0 → PreWaitSt d) hσ (fun h => by omega)
    (by
      intro j d0 e d' hij hσj hP hej hub0 hn hj1 hj1w
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · rw [same_state hσj hσ] at hn
        exact succ_preWaitSt hsq hdk hn
      · rcases hP hlt (by omega) with ⟨r', q', hs', -, hd'⟩ | ⟨r', j', hs'⟩
        · exact succ_preWaitSt hs' (.inl hd') hn
        · obtain ⟨hE0, -⟩ := ev_at hp hX hg hej hub0 hσj
          rcases d0 with ⟨site0, v0, k0, acc0⟩
          simp only at hs'; subst hs'
          simp only [Softmax.Control.Ev] at hE0
          rcases hE0 with h0 | ⟨f0, h0⟩
          · obtain ⟨pc0, kd0⟩ := e
            simp only at h0; subst h0
            exact absurd hej (nw j hlt (by omega) pc0)
          · exact absurd h0 (hub0 f0))
  obtain ⟨ef, hef⟩ : ∃ ef, X.get (g, w0) = some ef := ⟨_, h3⟩
  refine polls_const h1.le (fun j e hij hjw hej => ?_) _
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · rw [he] at hej; cases hej; intro _ _ _ _ _ h; cases h
  have hub0 := noub_before hX hef hjw hej
  obtain ⟨dj, hσj⟩ := soft_state_after hp hX ht hw hσ hij hej hub0
  have hA := key j dj hij (get_lt hej).le
    (fun j' e' _ h2 h3 => noub_before hX hej h2 h3) hσj hlt hjw.le
  obtain ⟨hEj, -⟩ := ev_at hp hX hg hej hub0 hσj
  rcases dj with ⟨site0, v0, k0, acc0⟩
  rcases hA with ⟨r', q', hs', -, hd'⟩ | ⟨r', j', hs'⟩
  · simp only at hs' hd'; subst hs'
    simp only [Softmax.Control.Ev, hd', Bool.false_and] at hEj
    rcases hEj with ⟨_, _, _, h0⟩ | ⟨f0, h0⟩
    · intro _ _ _ _ _ h; rw [h0] at h; cases h
    · exact absurd h0 (hub0 f0)
  · simp only at hs'; subst hs'
    simp only [Softmax.Control.Ev] at hEj
    rcases hEj with h0 | ⟨f0, h0⟩
    · obtain ⟨pc0, kd0⟩ := e
      simp only at h0; subst h0
      exact absurd hej (nw j hlt hjw pc0)
    · exact absurd h0 (hub0 f0)


theorem ld_info (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) {g k a : Nat} {vals : List Value} {pc : Nat}
    (hg : g < L.threads) (hw : warp L g < 8)
    (he : X.get (g, k) = some ⟨pc, .tc (.ld a vals .s32x32b)⟩) :
    ∃ d r c, SAt p L m X g k d ⟨pc, .tc (.ld a vals .s32x32b)⟩ ∧ d.site = .sld r c := by
  have hub : ∀ f, Kind.tc (.ld a vals .s32x32b) ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw he hub (by simp)
  obtain ⟨hE, hi⟩ := ev_at hp hX hg he hub hσ
  obtain ⟨r, c, hs⟩ := ld_site hE hi rfl
  exact ⟨d, r, c, sat_of hp hX hg hw he hub hσ, hs⟩

variable (p) in
theorem ld_round (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {h i a : Nat} {vals : List Value}, h < L.threads → warp L h < 8 →
      X.TLd (h, i) a vals .s32x32b →
      (∀ j < vals.length, Tm.InS (warp L h / 4) (tcDataCell32 L h a j)) ∧
      (∀ e ev, i < e → X.get (h, e) = some ev →
        arrivesOn (Tm.pFull L (h / L.block) (warp L h / 4)) ev = true →
        ∃ w pc, i < w ∧ w < e ∧ X.get (h, w) = some ⟨pc, .tc .waitLd⟩) ∧
      Tm.pArr L X h (warp L h / 4) i + 1 = Tm.sPolls L X h (warp L h / 4) i := by
  intro h i a vals hg hw hl
  refine ⟨(ld p hp hX ht hg hw hl).2, fun e ev hie hev har => ?_, ?_⟩
  · have hub : ∀ f, ev.kind ≠ .ub f := fun f hk => by
      simp [arrivesOn, sourceArrive, hk] at har
    exact ld_wait_tgt hp hX ht hg hw hl hie hev hub (.inl har)
  · obtain ⟨pc, he⟩ := hl
    obtain ⟨d, r, c, hs, hsite⟩ := ld_info hp hX ht hg hw he
    rw [pArr_eq hw, sPolls_eq hw]
    exact (ld_at hs hsite).2

variable (p) in
/-- The `wait::ld` form of CR-WP4-1. -/
theorem ld_wait_bar (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g k a vals}, g < L.threads → IsSoft L g → X.TLd (g, k) a vals .s32x32b →
      ∀ f pc cnt md, k < f → At X g f ⟨pc, .bar barTmem cnt md⟩ →
      ∃ w pc', k < w ∧ w < f ∧ At X g w ⟨pc', .tc .waitLd⟩ :=
  fun hg hw hl f _ _ _ hkf hf =>
    ld_wait_tgt hp hX ht hg hw hl hkf hf (fun _ h => by cases h) (.inr ⟨_, _, rfl⟩)

variable (p) in
theorem st_round (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {h i a : Nat} {vals : List Value}, h < L.threads → warp L h < 8 →
      X.TSt (h, i) a vals .s32x32b →
      (∀ j < vals.length, Tm.InP (warp L h / 4) (tcDataCell32 L h a j)) ∧
      ((∀ j < vals.length, ¬ Tm.InPHigh (warp L h / 4) (tcDataCell32 L h a j)) ∨
        ∀ j < vals.length, Tm.InPHigh (warp L h / 4) (tcDataCell32 L h a j)) ∧
      1 ≤ Tm.sPolls L X h (warp L h / 4) i ∧
      ((∀ j < vals.length, Tm.InPHigh (warp L h / 4) (tcDataCell32 L h a j)) ∨
        Tm.pArr L X h (warp L h / 4) i + 1 = Tm.sPolls L X h (warp L h / 4) i) ∧
      ∀ e, Tm.NonTcAfter X h i e →
      ∃ w pc, i < w ∧ w < e ∧ X.get (h, w) = some ⟨pc, .tc .waitSt⟩ ∧
        Tm.sPolls L X h (warp L h / 4) w = Tm.sPolls L X h (warp L h / 4) i := by
  intro h i a vals hg hw hst
  have hS := st p hp hX ht hg hw hst
  obtain ⟨pc, he⟩ := hst
  obtain ⟨d, r, q, hs, hsite, hl, ha⟩ := st_info hp hX ht hg hw he
  have hc := fun j (hj : j < vals.length) => st_cells q.isLt ha (j := j) (by omega)
  have hst := st_at hs hsite
  rw [sPolls_eq hw, pArr_eq hw]
  refine ⟨hS.1, hS.2, hst.1, ?_, fun e he' => ?_⟩
  · rcases hst.2 with h3 | h3
    · exact .inl fun j hj => (hc j hj).2.2 (by rw [h3]; rfl)
    · exact .inr h3
  · obtain ⟨w, pc', h1, h2, h3, h4⟩ := st_wait_same hp hX ht hg hw ⟨pc, he⟩ e he'
    exact ⟨w, pc', h1, h2, h3, by rw [sPolls_eq hw]; exact h4⟩

variable (p) in
theorem ld_st (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {h i i' a a' : Nat} {vals vals' : List Value}, h < L.threads →
      warp L h < 8 → X.TLd (h, i) a vals .s32x32b → X.TSt (h, i') a' vals' .s32x32b →
      Tm.sPolls L X h (warp L h / 4) i = Tm.sPolls L X h (warp L h / 4) i' → i < i' := by
  intro h i i' a a' vals vals' hg hw ⟨pc, hl⟩ ⟨pc', hs⟩ hS
  obtain ⟨d, r, c, h1, hs1⟩ := ld_info hp hX ht hg hw hl
  obtain ⟨d', r', q, h2, hs2, -, -⟩ := st_info hp hX ht hg hw hs
  obtain ⟨u, hu1, hu2, -⟩ := ld_count_at h1 hs1
  obtain ⟨u', hu1', -, hu3'⟩ := st_count_at h2 hs2
  rw [sPolls_eq hw, sPolls_eq hw] at hS
  by_contra hlt
  have hmono : bars X h i' (statId (softStage L h) (warp L h % 4)) ≤
      bars X h i (statId (softStage L h) (warp L h % 4)) :=
    Thread.countP_mono _ (by omega)
  omega


theorem stN_lt {g i i' : Nat} {e : Event} (he : X.get (g, i) = some e) (hs : Tm.isTcSt e = true)
    (h : i < i') : Tm.stN X g i < Tm.stN X g i' := by
  have h1 := Thread.countP_succ he Tm.isTcSt
  have h2 := Thread.countP_mono (X := X) (g := g) Tm.isTcSt (show i + 1 ≤ i' by omega)
  simp only [hs, ite_true] at h1
  unfold Tm.stN; omega

variable (p) in
theorem st_one (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {h i i' a a' j j' : Nat} {vals vals' : List Value}, h < L.threads →
      warp L h < 8 → X.TSt (h, i) a vals .s32x32b → X.TSt (h, i') a' vals' .s32x32b →
      j < vals.length → j' < vals'.length → tcDataCell32 L h a j = tcDataCell32 L h a' j' →
      Tm.sPolls L X h (warp L h / 4) i = Tm.sPolls L X h (warp L h / 4) i' → i = i' := by
  intro h i i' a a' j j' vals vals' hg hw ⟨pc, hs⟩ ⟨pc', hs'⟩ hj hj' hc hS
  obtain ⟨d, r, q, h1, hs1, hl, ha⟩ := st_info hp hX ht hg hw hs
  obtain ⟨d', r', q', h2, hs2, hl', ha'⟩ := st_info hp hX ht hg hw hs'
  obtain ⟨u, hu1, hu2, -⟩ := st_count_at h1 hs1
  obtain ⟨u', hu1', hu2', -⟩ := st_count_at h2 hs2
  rw [sPolls_eq hw, sPolls_eq hw] at hS
  simp only [tcDataCell32, TcMma.Cell.mk.injEq, ha, ha'] at hc
  have hq : q.val = q'.val := by omega
  have hST : Tm.stN X h i = Tm.stN X h i' := by omega
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd hST (stN_lt hs rfl hlt).ne
  · exact heq
  · exact absurd hST (stN_lt hs' rfl hgt).ne'


/-- The P store at a store-mode `pst` state. -/
theorem store_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) (hw : warp L g < 8) {d : Softmax.Control.D} {e : Event}
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) {r : Softmax.Rd} {q : Fin 4}
    (hs : d.site = .pst r q) (hk : d.site.delayed = false ∨ d.k ≠ 0) :
    ∃ a vals, X.TSt (g, k) a vals .s32x32b ∧ vals.length = 16 ∧
      a % 2 ^ 16 = 128 * (warp L g / 4) + 64 + 16 * q.val := by
  have hx := evX_at hp hX hg hw he hub hσ
  simp only [EvX, hs] at hx
  rcases hx with ⟨h1, h2, -⟩ | ⟨-, a, vals, hk', hl, ha⟩
  · rw [hs] at hk; rcases hk with h | h
    · rw [h] at h1; cases h1
    · exact absurd h2 h
  · obtain ⟨pc, kd⟩ := e
    simp only at hk'; subst hk'
    exact ⟨a, vals, ⟨pc, he⟩, hl, by rw [ha, pCol]; ring⟩

/-- No poll at a `pst`/`pwst` state. -/
theorem nowait_p (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) {d : Softmax.Control.D} {e : Event}
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hs : (∃ r q, d.site = .pst r q) ∨ ∃ r j, d.site = .pwst r j) :
    ∀ l par ok acq sc, e.kind ≠ .wait l par ok acq sc := by
  obtain ⟨hE, -⟩ := ev_at hp hX hg he hub hσ
  intro l par ok acq sc hk
  rcases d with ⟨site, v, kk, acc⟩
  rcases hs with ⟨r, q, hs⟩ | ⟨r, j, hs⟩ <;> simp only at hs <;> subst hs <;>
    simp only [Softmax.Control.Ev, hk] at hE <;> (try split at hE) <;> simp at hE

variable (p) in
theorem low (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {h e pc tx cnt col : Nat} {rel : Bool} {sc : MbarScope},
      warp L h < 8 → X.get (h, e) = some ⟨pc,
        .arrive (Tm.pFull L (h / L.block) (warp L h / 4)) tx cnt rel sc⟩ →
      Tm.InP (warp L h / 4) (tcDataCell32 L h 0 col) →
      ¬ Tm.InPHigh (warp L h / 4) (tcDataCell32 L h 0 col) →
      ∃ k a j, ∃ vals : List Value, k < e ∧ X.TSt (h, k) a vals .s32x32b ∧ j < vals.length ∧
        tcDataCell32 L h a j = tcDataCell32 L h 0 col ∧
        Tm.sPolls L X h (warp L h / 4) k = Tm.pArr L X h (warp L h / 4) e + 1 := by
  intro h e pc tx cnt col rel sc hw he hin hhi
  have hg := V5.Frame.lt_of_get hX he
  have hloc : Tm.pFull L (h / L.block) (warp L h / 4) = (Mb.pFull (sfOf L h)).loc L (cta L h) := by
    simp only [Tm.pFull, Mb.loc, Mb.off, stg_mod hw, cta]
  rw [hloc] at he
  obtain ⟨d, hS, hc⟩ := arr_at hp hX ht hg hw he rfl
  obtain ⟨r, hr⟩ : ∃ r, d.site = .parr r := by
    rcases hc with ⟨-, hb⟩ | ⟨h1, -⟩ | ⟨-, hb⟩
    · cases hb
    · exact h1
    · cases hb
  have hpg := p_gate_at hS hr
  have hlen := get_lt he
  -- back to pwst r 0, pst r 2, pst r 1, pst r 0
  obtain ⟨e1, d1, ev1, rfl, hσ1, he1, hn1⟩ := back hS.hσ hlen.le (by rw [hr]; simp)
  have hs1 := succ_to_parr hn1 hr
  obtain ⟨e2, d2, ev2, rfl, hσ2, he2, hn2⟩ := back hσ1 (by omega) (by rw [hs1]; simp)
  have hs2 := succ_to_pwst0 hn2 hs1
  obtain ⟨e3, d3, ev3, rfl, hσ3, he3, hn3⟩ := back hσ2 (by omega) (by rw [hs2]; simp)
  have hs3 := succ_to_pst2 hn3 hs2
  obtain ⟨e4, d4, ev4, rfl, hσ4, he4, hn4⟩ := back hσ3 (by omega) (by rw [hs3]; simp)
  obtain ⟨hs4, hk4⟩ := succ_to_pst1 hn4 hs3
  have nu := fun j ev (hj : j < e4 + 4) (hev : X.get (h, j) = some ev) => noub_before hX he hj hev
  -- polls constant from e4 to e
  have hpc : polls L X h (e4 + 4) (.sFull (sfOf L h)) = polls L X h e4 (.sFull (sfOf L h)) := by
    refine polls_const (by omega) (fun j ev h1 h2 hev => ?_) _
    have hub := nu j ev (by omega) hev
    rcases (show j = e4 ∨ j = e4 + 1 ∨ j = e4 + 2 ∨ j = e4 + 3 by omega) with rfl | rfl | rfl | rfl
    · rw [he4] at hev; cases hev; exact nowait_p hp hX hg hσ4 he4 hub (.inl ⟨_, _, hs4⟩)
    · rw [he3] at hev; cases hev; exact nowait_p hp hX hg hσ3 he3 hub (.inl ⟨_, _, hs3⟩)
    · rw [he2] at hev; cases hev; exact nowait_p hp hX hg hσ2 he2 hub (.inl ⟨_, _, hs2⟩)
    · rw [he1] at hev; cases hev; exact nowait_p hp hX hg hσ1 he1 hub (.inr ⟨_, _, hs1⟩)
  have hcol : 128 * (warp L h / 4) + 64 ≤ col ∧ col < 128 * (warp L h / 4) + 112 := by
    simp only [Tm.InP, Tm.InPHigh, tcDataCell32, Nat.zero_mod, zero_add] at hin hhi; omega
  have key : ∀ {k : Nat} {dk : Softmax.Control.D} {evk : Event} (q : Fin 4),
      e4 ≤ k → k < e4 + 4 →
      V5.Frame.stateAt (Thread.ctl p L) X h k = some (some (.inr ⟨.softmax, dk⟩)) →
      X.get (h, k) = some evk → dk.site = .pst r q → (dk.site.delayed = false ∨ dk.k ≠ 0) →
      128 * (warp L h / 4) + 64 + 16 * q.val ≤ col → col < 128 * (warp L h / 4) + 80 + 16 * q.val →
      ∃ k a j, ∃ vals : List Value, k < e4 + 4 ∧ X.TSt (h, k) a vals .s32x32b ∧
        j < vals.length ∧ tcDataCell32 L h a j = tcDataCell32 L h 0 col ∧
        Tm.sPolls L X h (warp L h / 4) k = Tm.pArr L X h (warp L h / 4) (e4 + 4) + 1 := by
    intro k dk evk q hk1 hk2 hσk hek hsk hdk hq1 hq2
    obtain ⟨a, vals, hst, hl, ha⟩ := store_at hp hX hg hw hσk hek (nu k evk hk2 hek) hsk hdk
    refine ⟨k, a, col - (128 * (warp L h / 4) + 64 + 16 * q.val), vals, hk2, hst, by omega, ?_, ?_⟩
    · simp only [tcDataCell32, ha, Nat.zero_mod, zero_add]; congr 1; omega
    · rw [sPolls_eq hw, pArr_eq hw, hpg, hpc]
      exact polls_const hk1 (fun j ev h1 h2 hev => by
        have hub := nu j ev (by omega) hev
        rcases (show j = e4 ∨ j = e4 + 1 ∨ j = e4 + 2 by omega) with rfl | rfl | rfl
        · rw [he4] at hev; cases hev; exact nowait_p hp hX hg hσ4 he4 hub (.inl ⟨_, _, hs4⟩)
        · rw [he3] at hev; cases hev; exact nowait_p hp hX hg hσ3 he3 hub (.inl ⟨_, _, hs3⟩)
        · rw [he2] at hev; cases hev; exact nowait_p hp hX hg hσ2 he2 hub (.inl ⟨_, _, hs2⟩)) _
  by_cases h0 : col < 128 * (warp L h / 4) + 80
  · exact key 0 le_rfl (by omega) hσ4 he4 hs4 hk4 (by simp; omega) (by simp; omega)
  by_cases h1 : col < 128 * (warp L h / 4) + 96
  · exact key 1 (by omega) (by omega) hσ3 he3 hs3
      (.inl (by rw [hs3]; cases r <;> rfl)) (by simp; omega) (by simp; omega)
  · exact key 2 (by omega) (by omega) hσ2 he2 hs2
      (.inl (by rw [hs2]; cases r <;> rfl)) (by simp; omega) (by simp; omega)


theorem narr_site {g : Nat} (hw : warp L g < 8) {d : Softmax.Control.D} {e : Event}
    (hE : Softmax.Control.Ev p L g d e) {cnt : Option Nat} {md : BarMode}
    (hk : e.kind = .bar (statId (softStage L g) (warp L g % 4)) cnt md) :
    (∃ r, d.site = .narr r) ∨ d.site = .finarr := by
  have hn := nbW_eq hw
  have hst : softStage L g = warp L g / 4 := rfl
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
    Softmax.tcLdOrUb, hk] at hE <;> (try split at hE) <;> simp [statId] at hE
  all_goals first | exact .inl ⟨_, rfl⟩ | exact .inr rfl | omega

theorem warpBar_site {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hE : Softmax.Control.Ev p L g d e) {msk inst : Nat} (hk : e.kind = .warpBar msk inst) :
    ∃ r, d.site = .pws r := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
    Softmax.tcLdOrUb, hk] at hE <;> (try split at hE) <;> simp at hE
  exact ⟨_, rfl⟩

variable (p) in
theorem high (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {h b mask inst col : Nat}, warp L h < 8 →
      X.WarpBar (h, b) mask inst → Tm.InP (warp L h / 4) (tcDataCell32 L h 0 col) →
      Tm.InPHigh (warp L h / 4) (tcDataCell32 L h 0 col) →
      ∃ k a j, ∃ vals : List Value, k < b ∧ X.TSt (h, k) a vals .s32x32b ∧ j < vals.length ∧
        tcDataCell32 L h a j = tcDataCell32 L h 0 col ∧
        Tm.sPolls L X h (warp L h / 4) k = warpBars X h b + 1 := by
  intro h b mask inst col hw ⟨pc, he⟩ hin hhi
  have hg := V5.Frame.lt_of_get hX he
  have hub : ∀ f, Kind.warpBar mask inst ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw he hub (by simp)
  obtain ⟨hE, -⟩ := ev_at hp hX hg he hub hσ
  obtain ⟨r, hr⟩ := warpBar_site hE rfl
  have hpw := pws_at (sat_of hp hX hg hw he hub hσ) hr
  have hlen := get_lt he
  obtain ⟨e1, d1, ev1, rfl, hσ1, he1, hn1⟩ := back hσ hlen.le (by rw [hr]; simp)
  have hs1 := succ_to_pws hn1 hr
  obtain ⟨e2, d2, ev2, rfl, hσ2, he2, hn2⟩ := back hσ1 (by omega) (by rw [hs1]; simp)
  have hs2 := succ_to_pwst1 hn2 hs1
  have nu := fun j ev (hj : j < e2 + 2) (hev : X.get (h, j) = some ev) => noub_before hX he hj hev
  obtain ⟨a, vals, hst, hl, ha⟩ :=
    store_at hp hX hg hw hσ2 he2 (nu e2 ev2 (by omega) he2) hs2
      (.inl (by rw [hs2]; cases r <;> rfl))
  have hcol : 128 * (warp L h / 4) + 112 ≤ col ∧ col < 128 * (warp L h / 4) + 128 := by
    simp only [Tm.InP, Tm.InPHigh, tcDataCell32, Nat.zero_mod, zero_add] at hin hhi; omega
  refine ⟨e2, a, col - (128 * (warp L h / 4) + 112), vals, by omega, hst, by omega, ?_, ?_⟩
  · simp only [tcDataCell32, ha, Nat.zero_mod, zero_add]; congr 1; simp; omega
  · rw [sPolls_eq hw, ← hpw]
    refine (polls_const (by omega) (fun j ev h1 h2 hev => ?_) _).symm
    have hub := nu j ev (by omega) hev
    rcases (show j = e2 ∨ j = e2 + 1 by omega) with rfl | rfl
    · rw [he2] at hev; cases hev; exact nowait_p hp hX hg hσ2 he2 hub (.inl ⟨_, _, hs2⟩)
    · rw [he1] at hev; cases hev; exact nowait_p hp hX hg hσ1 he1 hub (.inr ⟨_, _, hs1⟩)

variable (p) in
theorem stat_bar (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g k pc id cnt md}, g < L.threads → IsSoft L g →
      At X g k ⟨pc, .bar id cnt md⟩ → id = statId (softStage L g) (warp L g % 4) →
      bars X g k id + 1 =
        polls L X g k (.credit ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩) := by
  intro g k pc id cnt md hg hw he hid
  have hub : ∀ f, Kind.bar id cnt md ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw he hub (by simp [hid, statId])
  obtain ⟨hE, -⟩ := ev_at hp hX hg he hub hσ
  subst hid
  exact stat_bar_at (sat_of hp hX hg hw he hub hσ) (narr_site hw hE rfl)


variable (p) in
theorem stat_arrive (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g k pc id cnt md}, g < L.threads → IsSoft L g →
      At X g k ⟨pc, .bar id cnt md⟩ → id = statId (softStage L g) (warp L g % 4) →
      polls L X g k (.sFull ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩) = bars X g k id + 1 ∨
        (polls L X g k (.sFull ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩) = bars X g k id ∧
          ∃ i < k, ∃ pc' a bs, At X g i ⟨pc', .wr a bs⟩ ∧
            a.loc = statLoc L (cta L g) (softStage L g) (row L g) 1) := by
  intro g k pc id cnt md hg hw he hid
  have hub : ∀ f, Kind.bar id cnt md ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw he hub (by simp [hid, statId])
  obtain ⟨hE, -⟩ := ev_at hp hX hg he hub hσ
  subst hid
  have hS := sat_of hp hX hg hw he hub hσ
  rcases narr_site hw hE rfl with ⟨r, hr⟩ | hr
  · exact .inl ((stat_arrive_at hS).1 r hr)
  refine .inr ⟨(stat_arrive_at hS).2 hr, ?_⟩
  obtain ⟨e1, d1, ev1, rfl, hσ1, he1, hn1⟩ := back hσ (get_lt he).le (by rw [hr]; simp)
  have hs1 := succ_to_finarr hn1 hr
  have hub1 := noub_before hX he (Nat.lt_succ_self e1) he1
  have hx := evX_at hp hX hg hw he1 hub1 hσ1
  simp only [EvX, hs1] at hx
  obtain ⟨a, bs, hk, hl, -⟩ := hx
  obtain ⟨pc1, kd1⟩ := ev1
  simp only at hk; subst hk
  exact ⟨e1, by omega, pc1, a, bs, he1, hl⟩


/-! ## Batch-4 rows (`stat_wr_poll`, `wb_full`, `p2_wb`, `st_wb`, `stat_stored`) -/

theorem succ_to_pel {g : Nat} {d d' : Softmax.Control.D} {e : Event} {r : Softmax.Rd}
    (h : Softmax.Control.succ p L g d e = some (some d')) (hs : d'.site = .pel r) :
    d.site = .pws r := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ] at h
  all_goals (repeat' split at h) <;>
    simp_all [Softmax.Control.D.ite, Softmax.Control.D.mk', Softmax.Control.scAt,
      Softmax.Control.passStart, Softmax.Control.scanExit, Softmax.Control.loopHead,
      Softmax.Control.afterTotal, Softmax.Control.afterTiles, Softmax.Control.plainEntry,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.afterRound, Softmax.Control.word32, Softmax.afterLoads, Softmax.pstNext]
  all_goals (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> (repeat' split at hs) <;> (try simp_all)
  all_goals (rcases h with ⟨-, -, rfl⟩; simp at hs)

theorem succ_to_narr {g : Nat} {d d' : Softmax.Control.D} {e : Event} {r : Softmax.Rd}
    (h : Softmax.Control.succ p L g d e = some (some d')) (hs : d'.site = .narr r) :
    (∃ pl, d.site = .stat pl) ∨ r = .first := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ] at h
  all_goals (repeat' split at h) <;>
    simp_all [Softmax.Control.D.ite, Softmax.Control.D.mk', Softmax.Control.scAt,
      Softmax.Control.passStart, Softmax.Control.scanExit, Softmax.Control.loopHead,
      Softmax.Control.afterTotal, Softmax.Control.afterTiles, Softmax.Control.plainEntry,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.afterRound, Softmax.Control.word32, Softmax.afterLoads, Softmax.pstNext]
  all_goals (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> (repeat' split at hs) <;> (try simp_all)
  all_goals (rcases h with ⟨-, -, rfl⟩; simp at hs)

theorem succ_to_fin1 {g : Nat} {d d' : Softmax.Control.D} {e : Event}
    (h : Softmax.Control.succ p L g d e = some (some d')) (hs : d'.site = .fin 1) :
    d.site = .fin 0 := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ] at h
  all_goals (repeat' split at h) <;>
    simp_all [Softmax.Control.D.ite, Softmax.Control.D.mk', Softmax.Control.scAt,
      Softmax.Control.passStart, Softmax.Control.scanExit, Softmax.Control.loopHead,
      Softmax.Control.afterTotal, Softmax.Control.afterTiles, Softmax.Control.plainEntry,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.afterRound, Softmax.Control.word32, Softmax.afterLoads, Softmax.pstNext]
  all_goals (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> (repeat' split at hs) <;> (try simp_all)
  all_goals (rcases h with ⟨-, -, rfl⟩; simp at hs)

/-- The barrier counts do not change over an event that is no barrier. -/
theorem bars_succ {g j id : Nat} {e : Event} (he : X.get (g, j) = some e)
    (hb : ∀ i c md, e.kind ≠ .bar i c md) : bars X g (j + 1) id = bars X g j id := by
  unfold bars pre
  rw [Thread.countP_succ he]
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [Execution.isBarId]

/-- The warp-barrier count over one event. -/
theorem warpBars_succ {g j : Nat} {e : Event} (he : X.get (g, j) = some e) :
    warpBars X g (j + 1) = warpBars X g j +
      (match e.kind with | .warpBar .. => 1 | _ => 0) := by
  unfold warpBars
  rw [Thread.countP_succ he]
  obtain ⟨pc, k⟩ := e
  cases k <;> simp [Execution.isWarpBar]

theorem credit_wr_at (h : SAt p L m X g k d e)
    (hs : (∃ pl, d.site = .stat pl) ∨ ∃ j, d.site = .fin j) :
    Iface.polls L X g k (.credit (sfOf L g)) =
      Iface.bars X g k (Iface.statId (Iface.softStage L g) (Iface.warp L g % 4)) + 1 := by
  have hl := h.led
  rw [← ct_C h.hw, ← ct_N h.hw]
  rcases hs with ⟨pl, hs⟩ | ⟨j, hs⟩ <;> simp only [Led, hs] at hl
  · obtain ⟨u, hr, -⟩ := hl; simp only [Rnd] at hr; omega
  · obtain ⟨n, hf⟩ := hl; simp only [Fin'] at hf; omega

variable (p) in
theorem stat_wr_poll (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {h i pc a bs}, h < L.threads → IsSoft L h →
      At X h i ⟨pc, .wr a bs⟩ → StatWrAt L h a →
      polls L X h i (.credit ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) =
        bars X h i (statId (softStage L h) (warp L h % 4)) + 1 := by
  intro g k pc a bs hg hw he _
  have hub : ∀ f, Kind.wr a bs ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw he hub (by simp)
  obtain ⟨hE, -⟩ := ev_at hp hX hg he hub hσ
  exact credit_wr_at (sat_of hp hX hg hw he hub hσ) (wr_site hE rfl)

variable (p) in
theorem wb_full (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g b mask inst}, g < L.threads → warp L g < 8 →
      X.WarpBar (g, b) mask inst → mask = 4294967295 := by
  intro g b mask inst hg hw ⟨pc, he⟩
  have hub : ∀ f, Kind.warpBar mask inst ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw he hub (by simp)
  obtain ⟨hE, -⟩ := ev_at hp hX hg he hub hσ
  obtain ⟨r, hr⟩ := warpBar_site hE rfl
  simp only [Softmax.Control.Ev, hr] at hE
  rcases hE with ⟨i, hi⟩ | ⟨f, hf⟩
  · simp only [Kind.warpBar.injEq] at hi; exact hi.1
  · cases hf

variable (p) in
theorem p2_wb (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g k pc tx cnt rel sc} {st : Fin 2}, g < L.threads → warp L g < 8 →
      At X g k ⟨pc, .arrive ((Mb.p2Full st).loc L (cta L g)) tx cnt rel sc⟩ →
      ∃ b < k, ∃ mask inst, X.WarpBar (g, b) mask inst ∧
        warpBars X g b = arrs L X g k (.p2Full st) := by
  intro g k pc tx cnt rel sc st hg hw he
  obtain ⟨d, h, hc⟩ := arr_at hp hX ht hg hw he rfl
  rcases hc with ⟨-, hb⟩ | ⟨-, hb⟩ | ⟨⟨r, hr⟩, hb⟩ <;>
    simp only [Mb.p2Full.injEq, reduceCtorEq] at hb
  subst hb
  have hl := h.led
  simp only [Led, hr] at hl
  obtain ⟨hz, u, hrd, -⟩ := hl
  simp only [Rnd, hz, ite_true] at hrd
  rw [← ct_P2 hw]
  obtain ⟨e1, d1, ev1, rfl, hσ1, he1, hn1⟩ := back h.hσ (get_lt he).le (by rw [hr]; simp)
  obtain ⟨hs1, -⟩ := succ_to_parr2 hn1 hr
  obtain ⟨e2, d2, ev2, rfl, hσ2, he2, hn2⟩ := back hσ1 (by have := get_lt he; omega)
    (by rw [hs1]; simp)
  have hs2 := succ_to_pel hn2 hs1
  have hub2 := noub_before hX he (by omega) he2
  obtain ⟨hE2, -⟩ := ev_at hp hX hg he2 hub2 hσ2
  have hE1 := (ev_at hp hX hg he1 (noub_before hX he (by omega) he1) hσ1).1
  simp only [Softmax.Control.Ev, hs2] at hE2
  simp only [Softmax.Control.Ev, hs1] at hE1
  rcases hE2 with ⟨i2, hk2⟩ | ⟨f, hf⟩
  swap; · exact absurd hf (hub2 f)
  rcases hE1 with ⟨i1, l1, -, hk1⟩ | ⟨f, hf⟩
  swap; · exact absurd hf (noub_before hX he (by omega) he1 f)
  refine ⟨e2, by omega, 4294967295, i2, ⟨ev2.pc, by rw [he2, ← hk2]⟩, ?_⟩
  have w1 := warpBars_succ he1
  have w2 := warpBars_succ he2
  rw [hk1] at w1; rw [hk2] at w2
  simp only at w1 w2
  rw [ct_W] at hrd
  omega

variable (p) in
theorem st_wb (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g i a} {vals : List Value}, g < L.threads → warp L g < 8 →
      X.TSt (g, i) a vals .s32x32b → (∀ j < vals.length, Tm.InPHigh (warp L g / 4)
        (tcDataCell32 L g a j)) → warpBars X g i + 1 = Tm.sPolls L X g (warp L g / 4) i := by
  intro g i a vals hg hw ⟨pc, he⟩ hhi
  obtain ⟨d, r, q, h, hs, hl, ha⟩ := st_info hp hX ht hg hw he
  have h3 : q.val = 3 := ((st_cells q.isLt ha (j := 0) (by omega)).2).1 (hhi 0 (by omega))
  have hl' := h.led
  simp only [Led, hs] at hl'
  obtain ⟨u, hrd, -⟩ := hl'
  have hq : q = 3 := Fin.ext h3
  subst hq
  obtain ⟨hS, -, -, -, hW, -⟩ := hrd
  rw [sPolls_eq hw, ← ct_S hw, ← ct_W, hS, hW]

variable (p) in
theorem stat_stored (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ {h i pc cnt md}, h < L.threads → IsSoft L h →
      At X h i ⟨pc, .bar (statId (softStage L h) (warp L h % 4)) cnt md⟩ →
      1 ≤ bars X h i (statId (softStage L h) (warp L h % 4)) →
      ∃ k < i, ∃ pc' a bs, At X h k ⟨pc', .wr a bs⟩ ∧
        a.loc = statLoc L (cta L h) (softStage L h) (row L h) 0 ∧
        bars X h k (statId (softStage L h) (warp L h % 4)) =
          bars X h i (statId (softStage L h) (warp L h % 4)) := by
  intro g k pc cnt md hg hw he h1
  have hub : ∀ f, Kind.bar (statId (softStage L g) (warp L g % 4)) cnt md ≠ .ub f :=
    fun f h => by cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX ht hw he hub (by simp [statId])
  obtain ⟨hE, -⟩ := ev_at hp hX hg he hub hσ
  have hS := sat_of hp hX hg hw he hub hσ
  have hlen := get_lt he
  obtain ⟨e1, d1, ev1, rfl, hσ1, he1, hn1⟩ :=
    back hσ hlen.le (by rcases narr_site hw hE rfl with ⟨r, hr⟩ | hr <;> rw [hr] <;> simp)
  have hub1 := noub_before hX he (Nat.lt_succ_self e1) he1
  have hx1 := evX_at hp hX hg hw he1 hub1 hσ1
  rcases narr_site hw hE rfl with ⟨r, hr⟩ | hr
  · rcases succ_to_narr hn1 hr with ⟨pl, hs1⟩ | rfl
    · simp only [EvX, hs1] at hx1
      obtain ⟨a, bs, hk, hla, -⟩ := hx1
      obtain ⟨pc1, kd1⟩ := ev1
      simp only at hk; subst hk
      refine ⟨e1, by omega, pc1, a, bs, he1, hla, ?_⟩
      exact (bars_succ he1 (fun _ _ _ h => by cases h)).symm
    · exfalso
      have hl := hS.led
      rw [← ct_N hw] at h1
      simp only [Led, hr] at hl
      obtain ⟨u, hrd, hk⟩ := hl
      simp only [Rnd] at hrd; simp only [Kd] at hk; omega
  · have hs1 := succ_to_finarr hn1 hr
    obtain ⟨e2, d2, ev2, rfl, hσ2, he2, hn2⟩ := back hσ1 (by omega) (by rw [hs1]; simp)
    have hs2 := succ_to_fin1 hn2 hs1
    have hub2 := noub_before hX he (by omega) he2
    have hx2 := evX_at hp hX hg hw he2 hub2 hσ2
    simp only [EvX, hs2] at hx2
    simp only [EvX, hs1] at hx1
    obtain ⟨a, bs, hk, hla, -⟩ := hx2
    obtain ⟨a1, bs1, hk1, -, -⟩ := hx1
    obtain ⟨pc2, kd2⟩ := ev2
    simp only at hk; subst hk
    refine ⟨e2, by omega, pc2, a, bs, he2, hla, ?_⟩
    rw [bars_succ he1 (fun _ _ _ h => by rw [hk1] at h; cases h),
      bars_succ he2 (fun _ _ _ h => by cases h)]

/-! ## The role rows -/

theorem sat_role (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    (hg : g < L.threads) (hq : Thread.InRole p L X g k .softmax) {e : Event}
    (he : At X g k e) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ d, SAt p L m X g k d e := by
  obtain ⟨hw, d, hσ⟩ := in_role hq
  exact ⟨d, sat_of hp hX hg hw he hub hσ⟩

theorem ev_sat (h : SAt p L m X g k d e) : Softmax.Control.Ev p L g d e :=
  (ev_at h.hp h.hX h.hg h.he h.hub h.hσ).1

variable (p) in
/-- **The softmax role's rows** (`Ref/Facts.lean`). -/
theorem rows (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) :
    Thread.RoleRows L X (fun g k => Thread.InRole p L X g k .softmax) where
  own := own p hp hX
  wait := by
    intro g k e b par ok acq sc hg hq he hk
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
    obtain ⟨d, h⟩ := sat_role hp hX hg hq he hub
    have hk' := kind_at hp hX hg hq he hub
    refine ⟨?_, ?_, wait_at h b par ok acq sc hk⟩
    · obtain ⟨hw, -⟩ := in_role hq
      have hs : softStage L g % 2 = softStage L g := by unfold softStage; omega
      rcases hk' with ⟨_, _, _, h1⟩ | ⟨_, h1⟩ | h1 | h1 | ⟨o, par', ok', ho, h1⟩ | ⟨o, ho, h1⟩ |
        h1 <;>
        rw [hk] at h1 <;> simp only [reduceCtorEq, Kind.wait.injEq] at h1
      · rw [bl_named hw (by omega) h1.1.symm]
        rcases ho with rfl | rfl | rfl <;> simp [objOf, Mb.Poller, IsSoft, hw, hs]
      all_goals (exfalso; revert h1; simp)
    · rcases hk' with ⟨_, _, _, h1⟩ | ⟨_, h1⟩ | h1 | h1 | ⟨o, par', ok', ho, h1⟩ | ⟨o, ho, h1⟩ |
        h1 <;>
        rw [hk] at h1 <;> simp only [reduceCtorEq, Kind.wait.injEq] at h1
      · exact h1.2.2.2.1
      all_goals (exfalso; revert h1; simp)
  arrive := arrive p hp hX
  commit := fun hg hq he hk =>
    absurd hk ((notKind_at hp hX hg hq he fun f h => by rw [hk] at h; cases h).commit _)
  issue := fun hg hq he hk =>
    absurd hk ((notKind_at hp hX hg hq he fun f h => by rw [hk] at h; cases h).issue _ _)
  arriveOn := fun hg hq he hk =>
    absurd hk ((notKind_at hp hX hg hq he fun f h => by rw [hk] at h; cases h).arriveOn _ _)
  no_init := fun hg hq he hk =>
    (notKind_at hp hX hg hq he fun f h => by rw [hk] at h; cases h).init _ _ hk
  no_inval := fun hg hq he hk =>
    (notKind_at hp hX hg hq he fun f h => by rw [hk] at h; cases h).inval _ hk
  elected := elected p hp hX
  no_cp := fun _ hg hq he hk =>
    (notKind_at hp hX hg hq he fun f h => by rw [hk] at h; cases h).cp _ hk
  no_shift := fun _ hg hq he hk =>
    (notKind_at hp hX hg hq he fun f h => by rw [hk] at h; cases h).shift _ hk
  tmem_ops := fun hg hq he hk =>
    absurd hk ((notKind_at hp hX hg hq he fun f h => by rw [hk] at h; cases h).resource _ _ _)
  bar_count := bar_count p hp hX
  no_bar0 := no_bar0 p hp hX
  no_clc := fun hg hq he hk =>
    (notKind_at hp hX hg hq he fun f h => by rw [hk] at h; cases h).clc _ _ hk
  copy_group := fun hg hq he hk =>
    absurd hk ((notKind_at hp hX hg hq he fun f h => by rw [hk] at h; cases h).copy _)
  reg := by
    intro g k e inc n t hg hq he hk
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
    obtain ⟨d, h⟩ := sat_role hp hX hg hq he hub
    have hs := setmax_site (ev_sat h) hk
    have hx := evX_at hp hX hg h.hw he hub h.hσ
    simp only [EvX, hs] at hx
    obtain ⟨inst, hx⟩ := hx
    rw [hk] at hx
    simp only [Kind.setMaxReg.injEq] at hx
    have hw : Thread.warp L g < 8 := h.hw
    refine ⟨setmax_first hp hX hg hq he hk, ?_, ?_⟩
    · rw [hx.1]; simp only [Thread.regInc]; symm; simp; omega
    · rw [hx.2.1]; simp only [Thread.regN]; split_ifs <;> first | rfl | omega
  commit_self := fun hg hq he hk =>
    absurd hk ((notKind_at hp hX hg hq he fun f h => by rw [hk] at h; cases h).commit _)
  bar_group := bar_group p hp hX
  arrive_ids := arrive_ids p hp hX
  bar2_last := bar2_last p hp hX ht
  stat_mode := stat_mode p hp hX
  bar_warp := bar_warp p X
  bar_sync := by
    intro g k pc cnt md hg hq he hc
    cases md with
    | sync => rfl
    | arrive =>
      exfalso
      obtain ⟨d, h⟩ := sat_role hp hX hg hq he fun f h => by cases h
      obtain ⟨l, hs⟩ := bar2_site (ev_sat h) h.hw rfl
      have h2 := t2_at h
      rw [hs] at h2
      rcases hc with hc | hc
      · have := h.hw; unfold IsMma at hc; omega
      · rw [hc] at h2; cases h2
  bar_exit := by
    intro g k pc hg hq _ he
    obtain ⟨d, h⟩ := sat_role hp hX hg hq he fun f h => by cases h
    have hE := ev_sat h
    have h2 := t2_at h
    rcases d with ⟨site, v, kk, acc⟩
    cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff,
      Softmax.rdOrUb, Softmax.tcLdOrUb] at hE <;> (try split at hE) <;> (try simp at hE)
    simp only [t2Of] at h2; omega
  ldst := by
    intro g k e hg hq he hk
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by simp [isLdSt, h] at hk
    obtain ⟨d, h⟩ := sat_role hp hX hg hq he hub
    refine ⟨.inl h.hw, ?_⟩
    rw [t2_at h]
    obtain ⟨hE, hi⟩ := ev_at hp hX hg he hub h.hσ
    obtain ⟨pc, kd⟩ := e
    simp only [isLdSt] at hk
    split at hk
    · obtain ⟨r, c, hs⟩ := ld_site hE hi rfl; rw [hs]; rfl
    · obtain ⟨r, q, hs, -⟩ := st_site hE hi rfl; rw [hs]; rfl
    · cases hk
  ldst_shape := by
    intro g k pc a vals sh hg hq he
    rcases he with he | he
    · have hub : ∀ f, Kind.tc (.ld a vals sh) ≠ .ub f := fun f h => by cases h
      obtain ⟨d, h⟩ := sat_role hp hX hg hq he hub
      obtain ⟨hE, hi⟩ := ev_at hp hX hg he hub h.hσ
      obtain ⟨r, c, hs⟩ := ld_site hE hi rfl
      have hx := evX_at hp hX hg h.hw he hub h.hσ
      simp only [EvX, hs] at hx
      obtain ⟨_, _, hk, -⟩ := hx
      simp only [Kind.tc.injEq, TcKind.ld.injEq] at hk; exact hk.2.2
    · have hub : ∀ f, Kind.tc (.st a vals sh) ≠ .ub f := fun f h => by cases h
      obtain ⟨d, h⟩ := sat_role hp hX hg hq he hub
      obtain ⟨hE, hi⟩ := ev_at hp hX hg he hub h.hσ
      obtain ⟨r, q, hs, -⟩ := st_site hE hi rfl
      have hx := evX_at hp hX hg h.hw he hub h.hσ
      simp only [EvX, hs] at hx
      rcases hx with ⟨-, -, hk⟩ | ⟨-, _, _, hk, -⟩
      · cases hk
      · simp only [Kind.tc.injEq, TcKind.st.injEq] at hk; exact hk.2.2
  commit_rank := fun hg hq he hk _ =>
    absurd hk ((notKind_at hp hX hg hq he fun f h => by rw [hk] at h; cases h).commit _)
  elect_full := by
    intro g k pc mask inst ld hg hq he
    have hk := kind_at hp hX hg hq he fun f h => by cases h
    rcases hk with ⟨_, _, _, h⟩ | ⟨_, h⟩ | h | h | ⟨o, par, ok, ho, h⟩ | ⟨o, ho, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h | h |
    ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h <;> simp only [reduceCtorEq, Kind.elect.injEq] at h
    exact h.1
  no_mma := by
    intro g k e hg hq he hm
    obtain ⟨pc, kd⟩ := e
    have hub : ∀ f, kd ≠ .ub f := fun f h => by subst h; simp [isMmaEv] at hm
    have hk := kind_at hp hX hg hq he hub
    exfalso
    rcases hk with ⟨_, _, _, h⟩ | ⟨_, h⟩ | h | h | ⟨o, par, ok, ho, h⟩ | ⟨o, ho, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h | h |
    ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h <;> subst h <;> simp [isMmaEv] at hm

/-! ## The bundle, the ledger and the poll parities for the time table -/

variable (p) in
/-- **The softmax lanes' facts**, given the three cross-lane facts that need the tile's round
counts of other lanes (`lock_bias`, `exit_bias`, `exit_stat`; see the WP4 status). -/
theorem softFacts_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : V5.Frame.Tracked (Thread.ctl p L) X) (hring : RingFacts L X)
    (hlock : ∀ {g h} {st : Fin 2}, g < L.threads → h < L.threads → cta L g = cta L h →
      warp L g = warp L h → IsSoft L h →
      arrs L X g (X.tr g).length (.biasEmpty st) ≤ polls L X h (X.tr h).length (.biasFull st))
    (hbias : ∀ {g k pc y}, g < L.threads → IsSoft L g → lane L g = 0 → At X g k ⟨pc, .exit⟩ →
      y < L.threads → warp L y = 14 → cta L y = cta L g →
      arrs L X y (X.tr y).length (.biasFull ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩) ≤
        polls L X g k (.biasFull ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩))
    (hexit : ∀ {g k pc y}, g < L.threads → IsSoft L g → At X g k ⟨pc, .exit⟩ → y < L.threads →
      IsCorr L y → cta L y = cta L g → warp L y - 8 = warp L g % 4 →
      bars X y (X.tr y).length (statId (softStage L g) (warp L g % 4)) ≤
        bars X g k (statId (softStage L g) (warp L g % 4))) :
    SoftFacts L X where
  p_gate := p_gate p hp hX ht
  p2_gate := p2_gate p hp hX ht hring
  bias_gate := bias_gate p hp hX ht hring
  ld := ld p hp hX ht
  st := st p hp hX ht
  st_wait := st_wait p hp hX ht
  stat_wr := stat_wr p hp hX ht
  bias_rd := bias_rd p hp hX ht
  ld_wait := ld_wait_bar p hp hX ht
  lock_bias := hlock
  exit_bias := hbias
  ld_round := ld_round p hp hX ht
  st_round := st_round p hp hX ht
  ld_st := ld_st p hp hX ht
  st_one := st_one p hp hX ht
  low := low p hp hX ht
  high := high p hp hX ht
  stat_bar := stat_bar p hp hX ht
  stat_arrive := stat_arrive p hp hX ht
  exit_stat := hexit
  stat_wr_poll := stat_wr_poll p hp hX ht
  wb_full := wb_full p hp hX ht
  p2_wb := p2_wb p hp hX ht
  st_wb := st_wb p hp hX ht
  stat_stored := stat_stored p hp hX ht

/-- **The softmax ledger** (for the time table, WP6): the closed forms of the lane's counts at
every softmax state reached without undefined behaviour (`Led`, `Ref/TraceSoftLedger.lean`). -/
theorem ledger (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {d : Softmax.Control.D} (hg : g < L.threads) (hw : warp L g < 8) (hk : k ≤ (X.tr g).length)
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hno : NoUb X g k) : Led (zOf L g) (ldrOf L X g) d (ctOf L X g k) :=
  led hp hX hg hw hk hσ hno

/-- **The poll of a softmax state** (state-level `RingFacts.wait`, for `ThreadNext`): a poll the
state's site makes is of a polled object with the parity of the lane's successful polls. -/
theorem pollAt (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {d : Softmax.Control.D} (hg : g < L.threads) (hw : warp L g < 8) (hk : k ≤ (X.tr g).length)
    (hσ : V5.Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hno : NoUb X g k) {e : Event} (hE : Softmax.Control.Ev p L g d e) {mm : Loc} {par : Nat}
    {ok acq : Bool} {sc : MbarScope} (hk' : e.kind = .wait mm par ok acq sc) :
    ∃ b : Mb, b.Poller L g ∧ mm = b.loc L (cta L g) ∧
      par % 2 = (polls L X g k b + b.pollOffset) % 2 := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk'] at h; cases h
  have hs : softStage L g % 2 = softStage L g := by unfold softStage; omega
  rcases softKind hE hub with ⟨_, _, _, h1⟩ | ⟨_, h1⟩ | h1 | h1 | ⟨o, par', ok', ho, h1⟩ | h1 <;>
    rw [hk'] at h1 <;> simp only [reduceCtorEq, Kind.wait.injEq] at h1
  · obtain ⟨h1, -⟩ := h1
    have hb := bl_obj hw (o := o) (by omega)
    refine ⟨objOf (sf L g) o, ?_, h1.trans hb, ?_⟩
    · rcases ho with rfl | rfl | rfl <;> simp [objOf, Mb.Poller, IsSoft, hw, hs]
    · refine wait_of_led hw (led hp hX hg hw hk hσ hno) hE _ par ok acq sc ?_
      rw [hk', h1, hb]
  all_goals (exfalso; revert h1; simp)

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
