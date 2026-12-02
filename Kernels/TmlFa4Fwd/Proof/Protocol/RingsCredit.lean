-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsOut
public import Kernels.TmlFa4Fwd.Proof.Iface.Contract
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsTmem
public import Lemmas.Exec.Order.OrderWaits
public import Lemmas.Protocol.UnitBlocker
public import Lemmas.Protocol.NamedBarArrive
public import Lemmas.Protocol.NamedBarMember
public import Lemmas.Protocol.NamedBarLedger
public import Lemmas.Protocol.PollIndex
public import Lemmas.Exec.Order.DependencyWitness
public import Kernels.TmlFa4Fwd.Proof.Protocol.Staging

public section

/-! # The credit objects

Stage `st`'s credit object (count 128, polled by the stage's softmax lanes with offset 1) is a
unit object of the CTA's 128 correction lanes (`creditObj`), gated by the softmax polls
(`creditGate`, `MbarRing.Unit.Gate`): correction lane `a` is paired with the lanes of softmax warp
`a / 32 + 4 st`. Its credit arrival of use `s` follows its `bar.sync` of ordinal `s` on the
statistics barrier (`CorrFacts.credit_gate`), whose generation the paired lane's `bar.arrive` of
ordinal `s` joins (`SchedFacts.stat_mode`, `NamedBar.Sources.member_arrival_any`, with
`SoftFacts.exit_stat` for a lane that exits), which follows the lane's credit poll with `s`
earlier successful ones (`SoftFacts.stat_bar`), a canonical spin (`hspin`).

So every record is fault-free (`faultFree_credit`), a blocked softmax poll has a short correction
lane (`shortfall_credit`), and a softmax poll with `q + 1` earlier successful ones synchronizes
with every correction lane's arrival with `q` earlier ones (`creditHandoff`, `credit_arrived`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX PTX.V5 PTX.MbarRing Iface CtaBarrier

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The two warps of statistics barrier `statId st k`. -/
theorem barGroup_stat {st k : Nat} (hst : st < 2) (hk : k < 4) :
    barGroup (statId st k) = {k + 4 * st, 8 + k} := by
  interval_cases st <;> interval_cases k <;> decide

theorem barCount_stat {st k : Nat} (hst : st < 2) (hk : k < 4) :
    barCount (statId st k) = some 64 := by
  interval_cases st <;> interval_cases k <;> decide

theorem stat_shape (hp : Pre p L m) {st k : Nat} (hst : st < 2) (hk : k < 4) :
    NamedBar.Shape L (some 64) (barGroup (statId st k)) (statId st k) where
  pos := by rw [barGroup_stat hst hk, Finset.card_pair (by omega)]; decide
  target := by
    rw [barGroup_stat hst hk, Finset.card_pair (by omega)]
    exact NamedBar.target_some_mul (n := 2) (by decide) (by decide)
  bound := by
    intro w hw
    rw [hp.block]
    rw [barGroup_stat hst hk] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    omega
  id_lt := by unfold statId; omega

theorem stat_sources (ht : ThreadFacts L X) {st k : Nat} (hst : st < 2) (hk : k < 4) :
    NamedBar.Sources L X (some 64) (barGroup (statId st k)) (statId st k) := by
  rintro ⟨h, i⟩ pc cnt ⟨md, he⟩ hh
  exact ⟨ht.sched.bar_group hh he, (ht.sched.bar_count hh he rfl).trans (barCount_stat hst hk)⟩

theorem bars_eq (g k id : Nat) :
    bars X g k id = ((X.tr g).take k).countP (Execution.isBarId id) := rfl

/-- An event satisfying `P` at position `j` adds one to the count of the prefix. -/
theorem countP_take_succ {P : Event → Bool} {g j : Nat} {e : Event} (he : At X g j e)
    (hP : P e = true) :
    ((X.tr g).take (j + 1)).countP P = ((X.tr g).take j).countP P + 1 := by
  rw [List.take_add_one, List.countP_append, show (X.tr g)[j]? = some e from he]
  simp [hP]

/-- The event of a thread with `c` earlier events on barrier `id`, before an event with more. -/
theorem exists_bar {g x c id : Nat}
    (hc : c + 1 ≤ ((X.tr g).take x).countP (Execution.isBarId id)) :
    ∃ y pc cnt md, y < x ∧ At X g y ⟨pc, .bar id cnt md⟩ ∧
      ((X.tr g).take y).countP (Execution.isBarId id) = c := by
  obtain ⟨y, ev, hy, hb, hcnt⟩ := MbarRing.Slot.exists_nth_countP (Execution.isBarId id) hc
  have hyx : y < x := by
    have := (List.getElem?_eq_some_iff.mp hy).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hyx.le] at hcnt
  have hget : X.get (g, y) = some ev := by
    change (X.tr g)[y]? = some ev
    rw [← hy, List.getElem?_take_of_lt hyx]
  obtain ⟨pc, kd⟩ := ev
  cases kd <;> simp only [Execution.isBarId, beq_iff_eq, Bool.false_eq_true] at hb
  subst hb
  exact ⟨y, pc, _, _, hyx, hget, hcnt⟩

/-- The pairing of correction lane `a` of CTA `c` with the lanes of softmax warp `a / 32 + 4 st`
of `c`. -/
@[expose] def CreditPair (L : Launch) (c st : Nat) (a : Fin 128) (h : Nat) : Prop :=
  cta L h = c ∧ warp L h = a.val / 32 + 4 * st

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
include hp hX ht

/-- **The credit object of stage `st`** is a unit object of the CTA's 128 correction lanes. -/
theorem creditObj (c : Nat) (st : Fin 2) :
    Unit.Obj X ((Mb.credit st).loc L c) 128 (corrLane L c) (Mb.credit st).pollOffset :=
  unitObj hp hX ht (by decide) (corrLane_inj L c) rfl rfl (by simp [Mb.pollOffset])
    (fun g _ hA hc => by
      obtain ⟨a, ha⟩ := corrLane_of hp hA
      exact ⟨a, by rw [ha, hc]⟩)
    (fun _ h => h) (fun _ h => h) (fun _ h => h)

/-- **The statistics rendezvous**: a passed `bar.sync` of correction lane `y` on `statId st k`
has the arrival of the same ordinal of every lane `h` of softmax warp `k + 4 st` of its CTA, a
witness of the return. -/
theorem stat_rendezvous {y j pc st k h : Nat} {cnt : Option Nat} (hst : st < 2) (hk : k < 4)
    (hy : At X y j ⟨pc, .bar (statId st k) cnt .sync⟩) (hpass : j + 1 < (X.tr y).length)
    (hh : h < L.threads) (hc : cta L h = cta L y) (hw : warp L h = k + 4 * st) :
    ∃ i pc', At X h i ⟨pc', .bar (statId st k) (some 64) .arrive⟩ ∧
      ((X.tr h).take i).countP (Execution.isBarId (statId st k)) =
        ((X.tr y).take j).countP (Execution.isBarId (statId st k)) ∧
      Witness L X (.thread (h, i)) (y, j) := by
  have hylt := Frame.lt_of_get hX hy
  have hcnt : cnt = some 64 := (ht.sched.bar_count hylt hy rfl).trans (barCount_stat hst hk)
  subst hcnt
  have hf : X.IsBarrier (y, j) (statId st k) (some 64) pc := hy
  have hS := stat_sources ht hst hk
  have hG := stat_shape hp hst hk
  have hwy : warp L y = 8 + k := by
    rcases ht.sched.stat_mode hylt hst hk hy with ⟨-, h2⟩ | ⟨h1, -⟩
    · cases h2
    · exact h1
  have hmem : h % L.block / 32 ∈ barGroup (statId st k) := by
    rw [barGroup_stat hst hk]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact .inl hw
  have hsoft : IsSoft L h := by simp only [IsSoft]; omega
  obtain ⟨i, pc', md, hi, hord⟩ := hS.member_arrival_any hX hG hf hpass hc hmem
    (fun ⟨jx, pcx, hx⟩ => by
      have hss : softStage L h = st := by simp only [softStage]; omega
      have hwk : warp L h % 4 = k := by omega
      have hex := ht.soft.exit_stat hh hsoft hx hylt (by simp only [IsCorr]; omega) hc.symm
        (by omega)
      rw [hss, hwk] at hex
      have hlt : ((X.tr y).take j).countP (Execution.isBarId (statId st k)) + 1 ≤
          bars X y (X.tr y).length (statId st k) := by
        have h1 := countP_take_succ (P := Execution.isBarId (statId st k)) hy
          (by simp [Execution.isBarId])
        have h2 := countP_take_le (Execution.isBarId (statId st k)) (X.tr y)
          (show j + 1 ≤ (X.tr y).length by omega)
        rw [bars_eq, List.take_length] at *
        omega
      obtain ⟨y', pcy, cnty, my, -, hy', hyo⟩ := exists_bar (X := X) (g := h) (x := jx)
        (c := ((X.tr y).take j).countP (Execution.isBarId (statId st k))) (id := statId st k)
        (by rw [bars_eq, bars_eq] at hex; rw [bars_eq] at hlt; omega)
      have := (ht.sched.bar_count hh hy' rfl).trans (barCount_stat hst hk)
      subst this
      exact ⟨y', pcy, my, hy', hyo⟩)
  have hmd : md = .arrive := by
    rcases ht.sched.stat_mode hh hst hk hi with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2
    · omega
  subst hmd
  refine ⟨i, pc', hi, hord, ?_⟩
  have hke := hS.arrive_key_of_credit hX hG hi hh
    (show y / L.block = h / L.block from hc.symm) hf hpass hord.symm
  obtain ⟨key, hkf, hdone⟩ := ctaBarDone_of_returned hX hf hpass
  have hkey := hS.arrival_key hX hG hf (CtaBarK.arrival hkf)
  simp only at hkey hke
  rw [hkey, ← hord] at hkf hdone
  obtain ⟨ic, hcomp⟩ := hdone
  exact Witness.of_ctaBarCounted hkf hcomp hke hc

/-- **The credit gate path**: correction lane `a`'s credit arrival of use `s` follows, in the
dependency order, each paired softmax lane's credit poll with `s` earlier successful ones. -/
theorem credit_path
    (hspin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit)
    {c : Nat} (st : Fin 2) {a : Fin 128} {h i pc : Nat} {sc : MbarScope}
    (hpair : CreditPair L c st.val a h)
    (he : X.get (corrLane L c a, i) =
      some ⟨pc, .arrive ((Mb.credit st).loc L c) 0 1 true sc⟩) :
    ∃ j pc' par acq sc',
      X.get (h, j) = some ⟨pc', .wait ((Mb.credit st).loc L c) par true acq sc'⟩ ∧
      okPolls ((Mb.credit st).loc L c) ((X.tr h).take j) + 1 =
        arrivals ((Mb.credit st).loc L c) ((X.tr (corrLane L c a)).take i) + 1 ∧
      Relation.TransGen (DepStep L kernel X) (.thread (h, j), true)
        (.thread (corrLane L c a, i), false) := by
  set y := corrLane L c a with hydef
  have hcy : cta L y = c := corrLane_cta hp c a
  have hcorr : IsCorr L y := corrLane_corr hp c a
  have hwy : warp L y = 8 + a.val / 32 := by
    have hb := hp.block
    have ha := a.isLt
    simp only [hydef, warp, corrLane, hb]
    omega
  have hylt := Frame.lt_of_get hX he
  have hst := st.isLt
  have hk : a.val / 32 < 4 := by have := a.isLt; omega
  have he' : At X y i ⟨pc, .arrive ((Mb.credit st).loc L (cta L y)) 0 1 true sc⟩ := by
    rw [hcy]; exact he
  have hcc := ht.corr.credit_gate hylt he' rfl
  rw [hwy, show 8 + a.val / 32 - 8 = a.val / 32 by omega] at hcc
  set s := arrs L X y i (.credit st) with hsdef
  obtain ⟨z, pcz, cntz, mz, hzi, hzget, hzo⟩ := exists_bar (X := X) (g := y) (x := i)
    (id := statId st.val (a.val / 32)) (c := s) (by rw [bars_eq] at hcc; omega)
  have hmz : mz = .sync := by
    rcases ht.sched.stat_mode hylt hst hk hzget with ⟨h1, -⟩ | ⟨-, h2⟩
    · omega
    · exact h2
  subst hmz
  have hpass : z + 1 < (X.tr y).length := by
    have := lt_len_of_at he; omega
  obtain ⟨hch, hwh⟩ := hpair
  have hhlt : h < L.threads := lane_lt hp hylt (hch.trans hcy.symm)
  obtain ⟨i', pc', hhget, hord, hwit⟩ := stat_rendezvous hp hX ht hst hk hzget hpass hhlt
    (hch.trans hcy.symm) (by rw [hwh])
  -- the softmax lane's credit poll with `s` earlier successful ones
  have hsoft : IsSoft L h := by simp only [IsSoft]; omega
  have hss : softStage L h = st.val := by simp only [softStage]; omega
  have hbar := ht.soft.stat_bar hhlt hsoft hhget (by rw [hss]; congr 1; omega)
  have hfin : (⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = st := by
    ext; simp only [hss]; omega
  rw [hfin] at hbar
  have hcr : okPolls ((Mb.credit st).loc L c) ((X.tr h).take i') = s + 1 := by
    simp only [polls, pre, hch] at hbar
    simp only [bars, pre] at hbar
    rw [← hbar, hord, hzo]
  obtain ⟨j, pcw, par, acq, scw, hji, hwget, hjq⟩ :=
    MbarRing.Poll.exists_nth (X := X) (m := (Mb.credit st).loc L c) (g := h) (k := i')
      (n := s) (by omega)
  have hnth : MbarRing.Poll.nth X ((Mb.credit st).loc L c) h s = j := by
    rw [← hjq, MbarRing.Poll.nth_eq hwget]
  have g1 := MbarRing.Poll.guard (m := (Mb.credit st).loc L c) (g := h) (k := i')
    (fun w pc mb q acq sc hw => hspin w pc mb q true acq sc hw) (lt_len_of_at hhget) (n := s)
    (by omega)
  rw [hnth] at g1
  have g2 : Resumes kernel X (y, z) (y, i) :=
    Resumes.of_blocking hzget (b := false) rfl ⟨rfl, hzi, lt_len_of_at he⟩
  refine ⟨j, pcw, par, acq, scw, hwget, ?_, ?_⟩
  · simp only [hsdef, arrs, pre, hcy] at hjq
    omega
  · exact ((Relation.TransGen.single (DepStep.of_resumes L g1)).tail
      (DepStep.of_witness L hwit)).tail (DepStep.of_resumes L g2)

/-- **Stage `st`'s credit object is gated by the softmax polls.** -/
theorem creditGate
    (hspin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit) (c : Nat) (st : Fin 2) :
    Unit.Gate L kernel Assumptions.all X ((Mb.credit st).loc L c) 128 (corrLane L c) 1
      (PollerIn L (.credit st) c) (CreditPair L c st.val) where
  toObj := creditObj hp hX ht c st
  cover h hh := by
    obtain ⟨-, hc, hs, hss⟩ := hh
    have hb := hp.block
    simp only [IsSoft, softStage, warp] at hs hss
    refine ⟨⟨h % L.block % 128, by omega⟩, hc, ?_⟩
    simp only [warp]
    rw [hb] at hs hss ⊢
    omega
  partner a := by
    have hb := hp.block
    have ha := a.isLt
    have hst := st.isLt
    refine ⟨c * L.block + (128 * st.val + a.val), ?_, ?_⟩ <;>
      simp only [cta, warp, hb] <;> omega
  gate hpair he _ := credit_path hp hX ht hspin st hpair he
  acq hh he := poll_acq ht hh he
  cta a h hh := by
    obtain ⟨hlt, hc, -⟩ := hh
    have hcy := corrLane_cta hp c a
    exact ⟨lane_lt hp hlt (hcy.trans hc.symm), hlt, hcy.trans hc.symm⟩

/-- **Every record of a credit object is fault-free.** -/
theorem faultFree_credit
    (hspin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit) (st : Fin 2) : FaultFreeOf L X (.credit st) :=
  fun c => (creditObj hp hX ht c st).fault_free hX (creditGate hp hX ht hspin c st).gated

/-- **A blocked poll of a credit object is short**: some correction lane has not made the
waited credit arrival. -/
theorem shortfall_credit
    (hspin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit) (st : Fin 2) : ShortfallOf L X (.credit st) := by
  intro g hg hpg before hst hph
  have G := creditGate hp hX ht hspin (cta L g) st
  simp only [polls, pre, List.take_length] at hph
  obtain ⟨hphase, a, ha⟩ := G.blocked hX ⟨hg, rfl, hpg⟩ hst hph
  rw [Unit.unitsOf_eq_arrivals hX (faultFree_credit hp hX ht hspin st (cta L g))] at ha
  refine short_of hp hX (lane_lt hp hg (corrLane_cta hp _ a)) (corrLane_cta hp _ a)
    (.inl (corrLane_corr hp _ a))
    (.inl (maker_plain rfl (fun _ h => nomatch h) (.inl (corrLane_corr hp _ a)))) ?_
  have hy := lane_lt hp hg (corrLane_cta hp (cta L g) a)
  rw [produced_eq ht hy (fun h => by simp [Mb.Committer] at h)
    (fun h => by simp [Mb.ArriverOn] at h) rfl, corrLane_cta hp]
  simp only [Mb.need, polls, pre, List.take_length]
  simp only [Mb.pollOffset] at hphase ⊢
  omega

/-- **The credit hand-off**: a softmax poll of a credit object with `q + 1` earlier successful
ones synchronizes with every correction lane's credit arrival with `q` earlier ones. -/
theorem creditHandoff
    (hspin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit) (c : Nat) (st : Fin 2) :
    UnitHandoff L X ((Mb.credit st).loc L c) (fun y => ∃ a, y = corrLane L c a)
      (PollerIn L (.credit st) c) 1 :=
  (creditGate hp hX ht hspin c st).handoff hX

/-- **`n + 2` successful credit polls of a softmax lane observe the `n`-th credit arrival of every
correction lane of its CTA** (WP8's `BarFacts.credit_arrived`). -/
theorem credit_arrived
    (hspin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit)
    {g j y n : Nat} {st : Fin 2} (hg : g < L.threads) (hs : IsSoft L g)
    (hss : softStage L g = st.val) (_hy : y < L.threads) (hc : cta L y = cta L g)
    (hcy : IsCorr L y) (hn : n + 2 ≤ polls L X g j (.credit st)) :
    ∃ x e, At X y x e ∧ (∃ tx c rel sc, e.kind = .arrive ((Mb.credit st).loc L (cta L y))
      tx c rel sc) ∧ arrs L X y x (.credit st) = n := by
  simp only [polls, pre] at hn
  obtain ⟨j', pc, p', acq, sc, -, hw, hq⟩ := UnitHandoff.exists_poll (c := n + 1) hn
  obtain ⟨a, ha⟩ := corrLane_of hp hcy
  rw [hc] at ha
  obtain ⟨i, hi, hsy⟩ := creditHandoff hp hX ht hspin (cta L g) st g j' pc p' acq sc n
    ⟨hg, rfl, hs, hss⟩ hw hq y ⟨a, ha⟩
  obtain ⟨rs, ⟨tx, cnt, pcx, hx⟩, -⟩ := hsy
  refine ⟨i, _, hx, ⟨tx, cnt, true, rs, by rw [hc]⟩, ?_⟩
  simp only [arrs, pre, hc]
  exact hi

end

/-! ## The statistics words (WP8's `SharedOrders.stat_wr_rd`) -/

/-- **The statistics rounds of the two lanes** (change requests CR-7.O7, CR-7.O8): a softmax
lane's statistics store of round `u` (after `u` statistics arrivals) follows its `u + 1`-th
successful credit poll; a correction lane's statistics load of stage `st` after `u + 1`
statistics syncs precedes its `u + 1`-th credit arrival. -/
structure StatRounds (L : Launch) (X : Execution) : Prop where
  soft_wr : ∀ {h i pc a bs}, h < L.threads → IsSoft L h → At X h i ⟨pc, .wr a bs⟩ →
    StatWrAt L h a → polls L X h i (.credit ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) =
      bars X h i (statId (softStage L h) (warp L h % 4)) + 1
  corr_rd : ∀ {y j pc a bs} {st : Fin 2} {n : Nat}, y < L.threads → IsCorr L y →
    At X y j ⟨pc, .rd a bs⟩ → a.loc = statLoc L (cta L y) st.val (row L y) n →
    bars X y j (statId st.val (warp L y - 8)) = arrs L X y j (.credit st) + 1

/-- The fields of `StatRounds` are `ThreadFacts` fields (Iface batch 4). -/
theorem statRounds (ht : ThreadFacts L X) : StatRounds L X :=
  ⟨ht.soft.stat_wr_poll, ht.corr.stat_rd_round⟩

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
include hp hX ht

/-- **A softmax store and a correction load of one statistics byte are ordered** (WP8's
`SharedOrders.stat_wr_rd`): a store of round `G` is before a load after the correction lane's
sync of ordinal `G` (the statistics barrier); a load of round `A < G` is before the store
through the lane's credit arrival `A` and the softmax lane's credit poll `A + 2`. -/
theorem stat_wr_rd
    (hspin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit) (hR : StatRounds L X)
    {h i pc a bs y j pc' a' bs' l} (hs : IsSoft L h) (hcy : IsCorr L y)
    (he : At X h i ⟨pc, .wr a bs⟩) (he' : At X y j ⟨pc', .rd a' bs'⟩) (hw : StatWrAt L h a)
    (hr : StatRdAt L y a') (hc : a.Covers l) (hc' : a'.Covers l) :
    baseCausality L X (h, i) (y, j) ∨ baseCausality L X (y, j) (h, i) := by
  have hb := hp.block
  have hhl := Frame.lt_of_get hX he
  have hyl := Frame.lt_of_get hX he'
  obtain ⟨hz, n, hn, hloc⟩ := hw
  obtain ⟨hz', st, hst, n', hn', hloc'⟩ := hr
  -- the two words are one: same CTA, stage, row and word
  have hcta : cta L h = cta L y := by
    have h1 := hc.2.1
    have h2 := hc'.2.1
    rw [hloc] at h1
    rw [hloc'] at h2
    simp only [statLoc] at h1 h2
    omega
  have hrow : softStage L h = st ∧ row L h = row L y := by
    obtain ⟨-, -, c3, c4⟩ := hc
    obtain ⟨-, -, d3, d4⟩ := hc'
    rw [hz] at c4
    rw [hz'] at d4
    rw [hloc] at c3 c4
    rw [hloc'] at d3 d4
    have hr1 : row L h < 128 := Nat.mod_lt _ (by decide)
    have hr2 : row L y < 128 := Nat.mod_lt _ (by decide)
    have hs1 : softStage L h < 2 := by simp only [softStage, IsSoft] at hs ⊢; omega
    simp only [statLoc] at c3 c4 d3 d4
    omega
  obtain ⟨hsth, hrw⟩ := hrow
  have hwy : 8 ≤ warp L y ∧ warp L y < 12 := hcy
  have hwh0 : warp L h = (warp L y - 8) + 4 * st := by
    simp only [row, warp, softStage, IsSoft, hb] at hrw hsth hs hwy ⊢
    omega
  set k := warp L y - 8 with hkdef
  have hk : k < 4 := by omega
  have hwh : warp L h = k + 4 * st := hwh0
  have hwk : warp L h % 4 = k := by omega
  have hstF : (⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = ⟨st, hst⟩ :=
    Fin.ext (by show softStage L h % 2 = st; omega)
  have hwr := hR.soft_wr hhl hs he ⟨hz, n, hn, hloc⟩
  rw [hstF, hsth, hwk] at hwr
  have hrd := hR.corr_rd (st := ⟨st, hst⟩) hyl hcy he' (by rw [hloc', ← hcta])
  simp only at hrd
  have hjl := lt_len_of_at he'
  have hil := lt_len_of_at he
  by_cases hle : bars X h i (statId st k) ≤ arrs L X y j (.credit ⟨st, hst⟩)
  · left
    obtain ⟨z, pcz, cntz, mz, hzj, hzget, hzo⟩ := exists_bar (X := X) (g := y) (x := j)
      (id := statId st k) (c := bars X h i (statId st k)) (by rw [← bars_eq, hrd]; omega)
    have hmz : mz = .sync := by
      rcases ht.sched.stat_mode hyl hst hk hzget with ⟨h1, -⟩ | ⟨-, h2⟩
      · omega
      · exact h2
    subst hmz
    have hpass : z + 1 < (X.tr y).length := by omega
    obtain ⟨i', pci, hi', hord, -⟩ := stat_rendezvous hp hX ht hst hk hzget hpass hhl hcta hwh
    have hii : i < i' := by
      by_contra hcon
      rcases Nat.lt_or_ge i' i with hlt | hge
      · have h1 := countP_take_succ (P := Execution.isBarId (statId st k)) hi'
          (by simp [Execution.isBarId])
        have h2 := countP_take_le (Execution.isBarId (statId st k)) (X.tr h)
          (show i' + 1 ≤ i by omega)
        rw [bars_eq] at hzo
        omega
      · obtain rfl : i = i' := by omega
        have h3 := he.symm.trans hi'
        cases h3
    exact (stat_sources ht hst hk).arrive_sync_baseCausality hX (stat_shape hp hst hk)
      ⟨hhl, hyl, hcta⟩ hi' hzget hpass (by rw [hord, hzo]) hii hzj hjl
  · right
    obtain ⟨a0, ha0⟩ := corrLane_of hp hcy
    refine (creditHandoff hp hX ht hspin (cta L y) ⟨st, hst⟩).baseCausality_of_counts
      (h := h) (g := y) (e := j) (f := i) (q := arrs L X y j (.credit ⟨st, hst⟩))
      ⟨hhl, hcta, hs, hsth⟩ ⟨a0, ha0⟩ le_rfl ?_ hil
    have : polls L X h i (.credit ⟨st, hst⟩) = okPolls ((Mb.credit ⟨st, hst⟩).loc L (cta L y))
        ((X.tr h).take i) := by simp only [polls, pre, hcta]
    omega

end

/-! ## The final O stores (WP8's `StagingOrders.fst_observes`) -/

/-- **Each O-full commit is after every MMA of its CTA, in its lane** (change request CR-7.O9,
the two-stage form of `OLast`, CR-7.T8; old `Protocol/O/Done.lean` `mma_observed` for both
stages). -/
@[expose] def OLastAll (L : Launch) (X : Execution) : Prop :=
  ∀ {g k e} {sp : TcCommit.Spec} {st : Fin 2}, g < L.threads → At X g k e →
    e.kind = .tc (.commit sp) → sp.mbar = (Mb.oFull st).loc L (cta L g) →
    ∀ {h j f}, h < L.threads → cta L h = cta L g → At X h j f → isMmaEv f = true → h = g ∧ j < k

/-- `OLastAll` is `MmaFacts.o_last` (Iface batch 4). -/
theorem oLastAll (ht : ThreadFacts L X) : OLastAll L X := ht.mma.o_last

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
include hp hX ht

/-- **A correction poll of an O-full object observes the completion of every MMA of its CTA**,
given `OLastAll`. -/
theorem o_observed_st (hO : OLastAll L X) (st : Fin 2) {i : EvId} {h k pc par : Nat}
    {acq : Bool} {ws : MbarScope} (hi : Tmem.Access.IsMma X i) (hh : h < L.threads)
    (hc : cta L h = cta L i.1)
    (he : At X h k ⟨pc, .wait ((Mb.oFull st).loc L (cta L h)) par true acq ws⟩) :
    AsyncCopy.AsyncObserved X i .mmaDone (h, k) acq ws := by
  obtain ⟨io, pc', sp, rank, hget, hm, htg, -, hn, hw⟩ :=
    o_observes hp hX ht st (h := h) (j := k) he
  obtain ⟨hYl, hYc, -⟩ := RingsTmem.commitLane_spec hp ht (X := X)
    (RingsTmem.cta_lt (L := L) hh)
  obtain ⟨d, s, acc, mask, pci, hgi⟩ := hi
  have hil := Frame.lt_of_get hX hgi
  have hm' : sp.mbar = (Mb.oFull st).loc L (cta L (RingsTmem.commitLane L X (cta L h))) := by
    rw [hYc]; exact hm
  obtain ⟨h1, h2⟩ := hO hYl hget rfl hm' hil (hc.symm.trans hYc.symm) hgi rfl
  obtain ⟨i1, i2⟩ := i
  simp only at h1 h2
  subst h1
  exact ⟨_, _, ⟨(_, io), sp, rank, rfl, ⟨rfl, h2, .inl ⟨d, s, acc, mask, pci, hgi⟩, sp, pc', hget⟩,
    ⟨pc', hget⟩, htg, hn⟩, hw⟩

/-- **Before each final O store, the lane's O-full poll observes the completion of every MMA of
its CTA** (WP8's `StagingOrders.fst_observes`). -/
theorem fst_observes (hO : OLastAll L X) {h i pc a bs} {st : Fin 2} (hh : h < L.threads)
    (hcr : IsCorr L h) (he : At X h i ⟨pc, .wr a bs⟩) (hf : FstAt L h st a) :
    ∃ j, po X (h, j) (h, i) ∧
      ∀ {g k d s acc mask}, X.MmaIssue (g, k) d s acc mask → cta L g = cta L h →
        ∃ ws, AsyncCopy.AsyncObserved X (g, k) .mmaDone (h, j) true ws ∧
          ScopesMeet L .cluster g ws h := by
  obtain ⟨-, q, -, w, -, hloc⟩ := hf
  obtain ⟨st', -, -, hpo⟩ := ht.corr.stage_wr hh hcr he rfl (by rw [hloc])
  have h1 : 0 + 1 ≤ okPolls ((Mb.oFull st').loc L (cta L h)) ((X.tr h).take i) := by
    simp only [polls, pre] at hpo
    omega
  obtain ⟨j, pcj, par, acq, sc, hji, hj, -⟩ := UnitHandoff.exists_poll h1
  have hacq : acq = true := (ht.ring.wait hh hj rfl).2.1
  subst hacq
  refine ⟨j, po_of_source_not_access rfl hji (lt_len_of_at he) (by simp [hj, Event.acc]),
    fun {g k d s acc mask} hmi hcg => ?_⟩
  obtain ⟨pcm, hgm⟩ := id hmi
  exact ⟨sc, o_observed_st hp hX ht hO st' ⟨d, s, acc, mask, hmi⟩ hh hcg.symm hj,
    ScopesMeet.of_sameCta ⟨Frame.lt_of_get hX hgm, hh, hcg⟩⟩

end

/-! ## The final O stores against the tensor stores (WP8's `StagingOrders.fst_store`) -/

/-- Final stores of a stage precede the proxy fence which publishes them at the ready arrival. -/
@[expose] def FstFence (L : Launch) (X : Execution) : Prop :=
  ∀ {h i pc a bs kr evr} {st : Fin 2}, h < L.threads → IsCorr L h →
    At X h i ⟨pc, .wr a bs⟩ → FstAt L h st a → At X h kr evr →
    arrivesOn ((Mb.ready st).loc L (cta L h)) evr = true →
    ∃ kf, i < kf ∧ kf < kr ∧ X.IsProxyFence (h, kf) (.async (some (.shared .cta))) none

/-- `FstFence` is `CorrFacts.fst_fence`. -/
theorem fstFence (ht : ThreadFacts L X) : FstFence L X := ht.corr.fst_fence

/-- A tensor store's read of a byte covers it. -/
theorem store_covers {e : EvId} {addr : Nat} {s : TensorStore.Spec}
    (hi : X.TensorStoreIssue e addr s) {x y z : Nat} {l : Loc}
    (hl : TensorStore.readLoc s x y z = some l) : AsyncCovers X e (.read (.store x y z)) l :=
  ⟨{ loc := l, size := 1 }, false, ⟨rfl, s, addr, hi, hl, rfl⟩, ⟨rfl, rfl, le_rfl, by simp⟩⟩

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
include hp hX ht

/-- **A final O store of a byte is before every tensor-store read of it** (WP8's
`StagingOrders.fst_store`): the store, then the lane's proxy fence, then its ready arrival, which
the output lane's ready poll observes before its tensor store. -/
theorem fst_store (hF : FstFence L X) {h i pc a bs g k pc' al sp x y z l} {st : Fin 2}
    (hcr : IsCorr L h) (he : At X h i ⟨pc, .wr a bs⟩) (hf : FstAt L h st a) (hc : a.Covers l)
    (hep : IsEpi L g) (hg : At X g k ⟨pc', .tensorStore al sp⟩)
    (hr : TensorStore.readLoc sp x y z = some l) :
    modelCausality L X l (.thread (h, i)) (.async (g, k) (.read (.store x y z))) := by
  have hb := hp.block
  have hhl := Frame.lt_of_get hX he
  have hgl := Frame.lt_of_get hX hg
  obtain ⟨st', hsl, hpo⟩ := ht.epi.store hgl hep hg rfl
  have hcont := hsl x y z l hr
  have hfa := hf
  obtain ⟨hz, q, hq, w, hw4, hloc⟩ := hfa
  -- one CTA and one stage
  obtain ⟨hcs, hcc, hcr'⟩ := hcont
  have hcl : l.cta = cta L h := by rw [hc.2.1, hloc]
  have hcta : cta L h = cta L g := hcl.symm.trans hcc
  have hstt : st = st' := by
    obtain ⟨-, -, c3, c4⟩ := hc
    rw [hz] at c4
    rw [hloc] at c3 c4
    simp only at c3 c4
    have h3 := st.isLt
    have h4 := st'.isLt
    have hrow : row L h < 128 := Nat.mod_lt _ (by decide)
    rcases hcr' with h5 | ⟨h5, -⟩
    · simp only [Sh.base, Sh.size] at h5
      exact Fin.ext (by omega)
    · cases h5
  subst hstt
  obtain ⟨a0, ha0⟩ := corrLane_of hp hcr
  have hU := readyHandoff hp hX ht (cta L h) st
  have hcons : PollerIn L (.ready st) (cta L h) g := ⟨hgl, hcta.symm, hep⟩
  have hcnt : 0 + 1 ≤ okPolls ((Mb.ready st).loc L (cta L h)) ((X.tr g).take k) := by
    rw [hcta]
    simp only [polls, pre] at hpo
    omega
  obtain ⟨jw, pcw, par, acq, sc, hjk, hw, hord⟩ := UnitHandoff.exists_poll hcnt
  have hq : okPolls ((Mb.ready st).loc L (cta L h)) ((X.tr g).take jw) =
      0 + (Mb.ready st).pollOffset := by simpa [Mb.pollOffset] using hord
  obtain ⟨kr, hkr, hsync⟩ := hU g jw pcw par acq sc 0 hcons hw hq h ⟨a0, ha0⟩
  obtain ⟨evr, hready, harr⟩ := hsync.arrives
  obtain ⟨kf, hik, hfk, pcf, hfe⟩ := hF hhl hcr he hf hready harr
  have hfl := lt_len_of_at hfe
  have hle : arrivals ((Mb.ready st).loc L (cta L h)) ((X.tr h).take kf) ≤ 0 := by
    rw [← hkr]
    exact countP_take_le _ _ hfk.le
  have hbase := hU.hb hcons hw hq ⟨a0, ha0⟩ hle hjk (lt_len_of_at hg)
  have hcb : h / L.block = g / L.block := hcta
  refine ⟨store_covers ⟨pc', hg⟩ hr, .inl ⟨(h, kf), some (.shared .cta), none, ⟨pcf, hfe⟩, hhl,
    ⟨hcs, hcl⟩, ⟨hhl, hgl, by rw [hcb]⟩, ?_, hbase⟩⟩
  refine .single (.inl ⟨rfl, hik, hfl, fun hsa => ?_⟩)
  have := hsa.1
  rw [show X.get (h, kf) = _ from hfe] at this
  simp [Event.acc] at this

end

/-! ## The copies against the staging buffers (WP8's `StagingOrders`, copy orders) -/

/-- **The operand use of each copy before the O-full commits** (change request CR-7.O11; old
`packetsUsed`, `kv_read_before`, `kv_copy_read`, `q_read_before`, `q_copy_read`): once a
correction lane of the CTA has passed an O-full poll, every byte a K/V row copy or a Q tensor
copy wrote is read by an MMA of the CTA, after the copy (its ring use's full hand-off). These are
cross-thread facts of the tile schedule (the loader's packets are the MMA lane's ring uses). -/
structure CopyUses (L : Launch) (X : Execution) : Prop where
  kv : ∀ {y jc pc sp l h j pcw par acq sc} {sto : Fin 2}, IsLd L y →
    At X y jc ⟨pc, .copy sp⟩ → sp.dst.Covers l → h < L.threads → IsCorr L h →
    cta L h = cta L y →
    At X h j ⟨pcw, .wait ((Mb.oFull sto).loc L (cta L h)) par true acq sc⟩ →
    (∃ b, X.Intent (.async (y, jc) (.write .copy)) b true ∧ b.Covers l) ∧
    ∃ z k d sp1 acc mask idx, cta L z = cta L y ∧ X.MmaIssue (z, k) d sp1 acc mask ∧
      idx < 4096 ∧ sp1.byteLoc .b idx = some l ∧
      modelCausality L X l (.async (y, jc) (.write .copy)) (.async (z, k) (.mmaRead true idx))
  q : ∀ {g k pc al sp x y z l h j pcw par acq sc} {st sto : Fin 2},
    At X g k ⟨pc, .tensorIssue al sp⟩ → TensorCopy.writeLoc sp x y z = some l →
    sp.mbar = (Mb.qFull st).loc L (cta L g) → h < L.threads → IsCorr L h →
    cta L h = cta L g →
    At X h j ⟨pcw, .wait ((Mb.oFull sto).loc L (cta L h)) par true acq sc⟩ →
    ∃ zm km d sp1 acc mask idx, cta L zm = cta L g ∧ X.MmaIssue (zm, km) d sp1 acc mask ∧
      idx < 4096 ∧ sp1.byteLoc .a idx = some l ∧
      modelCausality L X l (.async (g, k) (.write (.load x y z)))
        (.async (zm, km) (.mmaRead false idx))

/-- An MMA's operand read of a byte covers it. -/
theorem mma_covers {g k d : Nat} {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue (g, k) d sp acc mask) {isB : Bool} {idx : Nat} {l : Loc}
    (hl : sp.byteLoc (if isB then .b else .a) idx = some l) :
    AsyncCovers X (g, k) (.mmaRead isB idx) l :=
  ⟨{ loc := l, size := 1 }, false, ⟨rfl, rfl, .inl ⟨d, sp, acc, mask, hi, hl⟩⟩,
    ⟨rfl, rfl, le_rfl, by simp⟩⟩

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
include hp hX ht

omit hp in
/-- Every MMA of the kernel is a 128 × 128 MMA of its CTA (`Tm.Qk` or `Tm.Pv`). -/
theorem spec128_of {g k d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hm : X.MmaIssue (g, k) d s acc mask) : ∃ c, Tm.Spec128 s c := by
  obtain ⟨pc, hge⟩ := hm
  have hg := Frame.lt_of_get hX hge
  have hmm : IsMma L g := ht.mma.mma_role hg hge rfl
  obtain ⟨st, -, u, j, hq | hq⟩ := ht.mma.mma hg hmm hge rfl
  · obtain ⟨pc', da, db, hi⟩ := hq.issue
    rw [hge] at hi
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at hi
    obtain ⟨-, -, rfl, -⟩ := hi
    exact ⟨_, .inl rfl, rfl, rfl⟩
  · obtain ⟨pc', db, hi⟩ := hq.issue
    rw [hge] at hi
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at hi
    obtain ⟨-, -, rfl, -⟩ := hi
    exact ⟨_, .inr rfl, rfl, rfl⟩

omit hp hX in
/-- **A correction lane's O-full poll before a final O store** of it. -/
theorem fst_poll {h i pc a bs} {st : Fin 2} (hh : h < L.threads) (hcr : IsCorr L h)
    (he : At X h i ⟨pc, .wr a bs⟩) (hf : FstAt L h st a) :
    ∃ j pcw par acq sc, ∃ sto : Fin 2, j < i ∧
      At X h j ⟨pcw, .wait ((Mb.oFull sto).loc L (cta L h)) par true acq sc⟩ := by
  obtain ⟨-, q, -, w, -, hloc⟩ := hf
  obtain ⟨st', -, -, hpo⟩ := ht.corr.stage_wr hh hcr he rfl (by rw [hloc])
  have h1 : 0 + 1 ≤ okPolls ((Mb.oFull st').loc L (cta L h)) ((X.tr h).take i) := by
    simp only [polls, pre] at hpo
    omega
  obtain ⟨j, pcj, par, acq, sc, hji, hj, -⟩ := UnitHandoff.exists_poll h1
  exact ⟨j, pcj, par, acq, sc, st', hji, hj⟩

/-- **A correction lane's O-full poll before an output lane's tensor store**: through its final
stores and its ready arrival, which the output lane's ready poll observes. -/
theorem store_poll {g k pc al sp} (hep : IsEpi L g) (hg : At X g k ⟨pc, .tensorStore al sp⟩) :
    ∃ h j pcw par acq sc, ∃ sto : Fin 2, h < L.threads ∧ IsCorr L h ∧ cta L h = cta L g ∧
      At X h j ⟨pcw, .wait ((Mb.oFull sto).loc L (cta L h)) par true acq sc⟩ ∧
      baseCausality L X (h, j) (g, k) := by
  have hgl := Frame.lt_of_get hX hg
  obtain ⟨st', -, hpo⟩ := ht.epi.store hgl hep hg rfl
  have h1 : 0 + 1 ≤ okPolls ((Mb.ready st').loc L (cta L g)) ((X.tr g).take k) := by
    simp only [polls, pre] at hpo
    omega
  obtain ⟨jw, pcw, pw, acqw, scw, hjk, hw, hq⟩ := UnitHandoff.exists_poll h1
  have hU := readyHandoff hp hX ht (cta L g) st'
  have hcons : PollerIn L (.ready st') (cta L g) g := ⟨hgl, rfl, hep⟩
  have hq' : okPolls ((Mb.ready st').loc L (cta L g)) ((X.tr g).take jw) =
      0 + (Mb.ready st').pollOffset := by simpa [Mb.pollOffset] using hq
  set h := corrLane L (cta L g) 0 with hhd
  have hcc : cta L h = cta L g := corrLane_cta hp _ 0
  have hh : h < L.threads := lane_lt hp hgl hcc
  have hcr : IsCorr L h := corrLane_corr hp _ 0
  obtain ⟨i, hi0, hsy⟩ := hU g jw pcw pw acqw scw 0 hcons hw hq' h ⟨0, rfl⟩
  obtain ⟨ev, hev, harr⟩ := hsy.arrives
  rw [← hcc] at harr
  obtain ⟨j0, hj0i, pc0, a0, bs0, hj0, hloc0, -⟩ := ht.corr.fst_all hh hcr hev harr 0 (by decide)
  obtain ⟨st'', -, -, hpo2⟩ := ht.corr.stage_wr hh hcr hj0 rfl (by rw [hloc0]; rfl)
  have h2 : 0 + 1 ≤ okPolls ((Mb.oFull st'').loc L (cta L h)) ((X.tr h).take j0) := by
    simp only [polls, pre] at hpo2
    omega
  obtain ⟨j1, pc1, p1, acq1, sc1, hj1, hw1, -⟩ := UnitHandoff.exists_poll h2
  have hle : arrivals ((Mb.ready st').loc L (cta L g)) ((X.tr h).take j1) ≤ 0 := by
    have := countP_take_le (arrivesOn ((Mb.ready st').loc L (cta L g))) (X.tr h)
      (show j1 ≤ i by omega)
    simp only [V5.arrivals] at hi0 ⊢
    omega
  exact ⟨h, j1, pc1, p1, acq1, sc1, st'', hh, hcr, hcc, hw1,
    hU.hb hcons hw hq' ⟨0, rfl⟩ hle hjk (lt_len_of_at hg)⟩

/-- **A write before an operand read of a byte is before every final O store of it**: the
store's O-full poll observes the MMA's completion (the observed operand hand-off). -/
theorem through_mma_fst (hO : OLastAll L X) {h i pc a bs} {st : Fin 2} (hh : h < L.threads)
    (hcr : IsCorr L h) (he : At X h i ⟨pc, .wr a bs⟩) (hf : FstAt L h st a) {l : Loc}
    (hl : l.space = .shared) (hc : a.Covers l) {z k d : Nat} {sp : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} (hm : X.MmaIssue (z, k) d sp acc mask)
    (hcz : cta L z = cta L h) {isB : Bool} {idx : Nat}
    (hbl : sp.byteLoc (if isB then .b else .a) idx = some l) (hidx : idx < 4096)
    {src : AsyncCopy.Ref}
    (hsrc : ∃ b, X.Intent src b true ∧ b.Covers l)
    (hW : ByteCausality L X l src (.async (z, k) (.mmaRead isB idx))) :
    ByteCausality L X l src (.thread (h, i)) := by
  obtain ⟨j, hpo, hall⟩ := fst_observes hp hX ht hO hh hcr he hf
  obtain ⟨ws, hob, hsc⟩ := hall hm hcz
  obtain ⟨c', hc'⟩ := spec128_of hX ht hm
  obtain ⟨l', b, ⟨hfp, ops, h1, h2⟩⟩ := PairTmaRing.mmaRead_present hX hob hm hbl
    (lt_of_lt_of_eq hidx (Tm.opBytes hc' _).symm)
  exact .commitOperand hl hsrc (.inl ⟨_, _, _, _, hm⟩) ⟨b, .inl ⟨_, _, _, _, hm, hbl⟩, ops, h1, h2⟩
    hW ⟨ws, hob, hsc⟩ hpo ⟨a, .inl ⟨true, .inr (.inl ⟨bs, ⟨pc, he⟩, rfl⟩)⟩, hc⟩

/-- **A write before an operand read of a byte is before the tensor stores' reads of it**: an
O-full poll of a correction lane observes the MMA's completion and happens before the store. -/
theorem through_mma_store (hO : OLastAll L X) {g k pc al sp x y z l} (hep : IsEpi L g)
    (hg : At X g k ⟨pc, .tensorStore al sp⟩) (hr : TensorStore.readLoc sp x y z = some l)
    {zm km d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hm : X.MmaIssue (zm, km) d s acc mask) (hcz : cta L zm = cta L g) {isB : Bool} {idx : Nat}
    (hbl : s.byteLoc (if isB then .b else .a) idx = some l) (hidx : idx < 4096) {w : EvId}
    {q : AsyncCopy.Part} (hwl : w.1 < L.threads) (hwc : cta L w.1 = cta L g)
    (hW : modelCausality L X l (.async w q) (.async (zm, km) (.mmaRead isB idx))) :
    modelCausality L X l (.async w q) (.async (g, k) (.read (.store x y z))) := by
  obtain ⟨h, j, pcw, par, acq, sc, sto, hh, -, hhc, hj, hbase⟩ := store_poll hp hX ht hep hg
  have hgl := Frame.lt_of_get hX hg
  obtain ⟨pcm, hmg⟩ := id hm
  have hzl := Frame.lt_of_get hX hmg
  have hacq : acq = true := (ht.ring.wait hh hj rfl).2.1
  subst hacq
  have hob := o_observed_st hp hX ht hO sto ⟨d, s, acc, mask, hm⟩ hh (hhc.trans hcz.symm) hj
  obtain ⟨c', hc'⟩ := spec128_of hX ht hm
  have hpres := PairTmaRing.mmaRead_present hX hob hm hbl
    (lt_of_lt_of_eq hidx (Tm.opBytes hc' _).symm)
  refine ⟨.inl ⟨hwl, hgl, hwc⟩, .tail hW.2 hpres ⟨mma_covers hm hbl,
    store_covers ⟨pc, hg⟩ hr, .inl ⟨(h, j), .inr ⟨sc, hob, ?_⟩, hbase⟩⟩⟩
  exact ScopesMeet.of_sameCta ⟨hzl, hh, hcz.trans hhc.symm⟩

omit hp in
/-- The byte of a K/V row copy is in its lane's CTA. -/
theorem copy_cta {y jc pc sp l} (hld : IsLd L y) (hcp : At X y jc ⟨pc, .copy sp⟩)
    (hcl : sp.dst.Covers l) : l.space = .shared ∧ l.cta = cta L y := by
  obtain ⟨h1, h2, -⟩ := ht.ld.kv_dst (Frame.lt_of_get hX hcp) hld hcp rfl l hcl
  exact ⟨h1, h2⟩

omit hp hX ht in
/-- A Q tensor copy writes its byte. -/
theorem q_intent {g k pc al sp x y z l} (hg : At X g k ⟨pc, .tensorIssue al sp⟩)
    (hwl : TensorCopy.writeLoc sp x y z = some l) :
    ∃ b, X.Intent (.async (g, k) (.write (.load x y z))) b true ∧ b.Covers l :=
  ⟨{ loc := l, size := 1 }, ⟨rfl, sp, al, ⟨pc, hg⟩, hwl, rfl⟩, ⟨rfl, rfl, le_rfl, by simp⟩⟩

/-- **A K/V row copy of a byte is before every final O store of it** (WP8's
`StagingOrders.kv_copy_fst`). -/
theorem kv_copy_fst (hO : OLastAll L X) (hU : CopyUses L X) {y jc pc sp h i pc' a bs l}
    {st : Fin 2} (hld : IsLd L y) (hcp : At X y jc ⟨pc, .copy sp⟩) (hcl : sp.dst.Covers l)
    (hcr : IsCorr L h) (he : At X h i ⟨pc', .wr a bs⟩) (hf : FstAt L h st a) (hc : a.Covers l) :
    ByteCausality L X l (.async (y, jc) (.write .copy)) (.thread (h, i)) := by
  have hh := Frame.lt_of_get hX he
  obtain ⟨hls, hlc⟩ := copy_cta hX ht hld hcp hcl
  have hhc : cta L h = cta L y := by
    obtain ⟨-, q, -, w, -, hloc⟩ := hf
    rw [← hlc, hc.2.1, hloc]
  obtain ⟨j, pcw, par, acq, sc, sto, -, hj⟩ := fst_poll ht hh hcr he hf
  obtain ⟨hsrc, z, k, d, sp1, acc, mask, idx, hzc, hm, hidx, hbl, hW⟩ :=
    hU.kv hld hcp hcl hh hcr hhc hj
  exact through_mma_fst hp hX ht hO hh hcr he hf hls hc hm (hzc.trans hhc.symm) (isB := true)
    hbl hidx hsrc (.direct hW)

/-- **A Q copy's byte is before every final O store of it** (WP8's
`StagingOrders.q_copy_fst`). -/
theorem q_copy_fst (hO : OLastAll L X) (hU : CopyUses L X) {g k pc al sp x y z h i pc' a bs l}
    {st st' : Fin 2} (hg : At X g k ⟨pc, .tensorIssue al sp⟩)
    (hwl : TensorCopy.writeLoc sp x y z = some l) (hmb : sp.mbar = (Mb.qFull st').loc L (cta L g))
    (hcr : IsCorr L h) (he : At X h i ⟨pc', .wr a bs⟩) (hf : FstAt L h st a) (hc : a.Covers l) :
    ByteCausality L X l (.async (g, k) (.write (.load x y z))) (.thread (h, i)) := by
  have hh := Frame.lt_of_get hX he
  have hlc := ht.ld.tma_cta (Frame.lt_of_get hX hg) hg hwl
  have hhc : cta L h = cta L g := by
    obtain ⟨-, q, -, w, -, hloc⟩ := hf
    rw [← hlc, hc.2.1, hloc]
  have hls : l.space = .shared := by
    obtain ⟨-, q, -, w, -, hloc⟩ := hf
    have h1 := hc.1
    rw [hloc] at h1
    exact h1
  obtain ⟨j, pcw, par, acq, sc, sto, -, hj⟩ := fst_poll ht hh hcr he hf
  obtain ⟨zm, km, d, sp1, acc, mask, idx, hzc, hm, hidx, hbl, hW⟩ :=
    hU.q hg hwl hmb hh hcr hhc hj
  exact through_mma_fst hp hX ht hO hh hcr he hf hls hc hm (hzc.trans hhc.symm) (isB := false)
    hbl hidx (q_intent hg hwl) (.direct hW)

/-- **A K/V row copy of a byte is before every tensor-store read of it** (WP8's
`StagingOrders.kv_copy_store`). -/
theorem kv_copy_store (hO : OLastAll L X) (hU : CopyUses L X) {y jc pc sp g k pc' al sp' x y' z l}
    (hld : IsLd L y) (hcp : At X y jc ⟨pc, .copy sp⟩) (hcl : sp.dst.Covers l) (hep : IsEpi L g)
    (hg : At X g k ⟨pc', .tensorStore al sp'⟩) (hr : TensorStore.readLoc sp' x y' z = some l) :
    modelCausality L X l (.async (y, jc) (.write .copy))
      (.async (g, k) (.read (.store x y' z))) := by
  have hgl := Frame.lt_of_get hX hg
  obtain ⟨-, hlc⟩ := copy_cta hX ht hld hcp hcl
  obtain ⟨st', hsl, -⟩ := ht.epi.store hgl hep hg rfl
  obtain ⟨-, hcc, -⟩ := hsl x y' z l hr
  have hyg : cta L y = cta L g := hlc.symm.trans hcc
  obtain ⟨h, j, pcw, par, acq, sc, sto, hh, hcr, hhc, hj, -⟩ := store_poll hp hX ht hep hg
  obtain ⟨-, zm, km, d, sp1, acc, mask, idx, hzc, hm, hidx, hbl, hW⟩ :=
    hU.kv hld hcp hcl hh hcr (hhc.trans hyg.symm) hj
  exact through_mma_store hp hX ht hO hep hg hr hm (hzc.trans hyg) (isB := true) hbl hidx
    (Frame.lt_of_get hX hcp) hyg hW

/-- **A Q copy's byte is before every tensor-store read of it** (WP8's
`StagingOrders.q_copy_store`). -/
theorem q_copy_store (hO : OLastAll L X) (hU : CopyUses L X)
    {g k pc al sp x y z g' k' pc' al' sp' x' y' z' l} {st : Fin 2}
    (hg : At X g k ⟨pc, .tensorIssue al sp⟩) (hwl : TensorCopy.writeLoc sp x y z = some l)
    (hmb : sp.mbar = (Mb.qFull st).loc L (cta L g)) (hep : IsEpi L g')
    (hg' : At X g' k' ⟨pc', .tensorStore al' sp'⟩)
    (hr : TensorStore.readLoc sp' x' y' z' = some l) :
    modelCausality L X l (.async (g, k) (.write (.load x y z)))
      (.async (g', k') (.read (.store x' y' z'))) := by
  have hgl := Frame.lt_of_get hX hg'
  have hlc := ht.ld.tma_cta (Frame.lt_of_get hX hg) hg hwl
  obtain ⟨st', hsl, -⟩ := ht.epi.store hgl hep hg' rfl
  obtain ⟨-, hcc, -⟩ := hsl x' y' z' l hr
  have hgg : cta L g = cta L g' := hlc.symm.trans hcc
  obtain ⟨h, j, pcw, par, acq, sc, sto, hh, hcr, hhc, hj, -⟩ := store_poll hp hX ht hep hg'
  obtain ⟨zm, km, d, sp1, acc, mask, idx, hzc, hm, hidx, hbl, hW⟩ :=
    hU.q hg hwl hmb hh hcr (hhc.trans hgg.symm) hj
  exact through_mma_store hp hX ht hO hep hg' hr hm (hzc.trans hgg) (isB := false) hbl hidx
    (Frame.lt_of_get hX hg) hgg hW

/-- **WP8's `StagingOrders`**, from the thread facts and the copies' operand uses
(`CopyUses`, CR-7.O11). -/
theorem stagingOrders (hU : CopyUses L X) : StagingOrders L X where
  fst_observes hh hcr he hf := fst_observes hp hX ht (oLastAll ht) hh hcr he hf
  kv_copy_fst hld hcp hcl hcr he hf hc :=
    kv_copy_fst hp hX ht (oLastAll ht) hU hld hcp hcl hcr he hf hc
  q_copy_fst hg hwl hmb hcr he hf hc :=
    q_copy_fst hp hX ht (oLastAll ht) hU hg hwl hmb hcr he hf hc
  fst_store hcr he hf hc hep hg hr := fst_store hp hX ht (fstFence ht) hcr he hf hc hep hg hr
  kv_copy_store hld hcp hcl hep hg hr :=
    kv_copy_store hp hX ht (oLastAll ht) hU hld hcp hcl hep hg hr
  q_copy_store hg hwl hmb hep hg' hr :=
    q_copy_store hp hX ht (oLastAll ht) hU hg hwl hmb hep hg' hr

end

end
end PTX.Kernels.TmlFa4Fwd.Proof.Protocol
