-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Contract
public import Lemmas.Protocol.NamedBarArrive
import Kernels.TmlFa4Fwd.Proof.Protocol.RingsCredit
import Lemmas.Protocol.NamedBarLedger
import Lemmas.V5.Frame

public section

/-! # The CTA barriers and the register requests (ERR-BARRIER-MISMATCH, ERR-CTA-BARRIER,
ERR-SETMAXNREG)

* `noBarMismatch`: the lanes of a warp agree on their `n`-th barrier event
  (`SchedFacts.bar_uniform`).
* `noRegister`: each thread makes one `setmaxnreg` request (`SchedFacts.reg_once`), uniform in its
  warpgroup (`SchedFacts.reg_uniform`), in a 512-thread block of whole warpgroups.
* `noCtaBar` (`NamedBar.no_duplicate_arrival`): the arrivals on a barrier pass its one count
  (`SchedFacts.bar_count`), and a `bar.arrive`'s generation is done before its thread arrives on
  the barrier again. Only barrier 2 and the statistics barriers `statId st k` see `bar.arrive`
  (`BarFacts.arrive_ids`). A barrier-2 `bar.arrive` is its thread's last event on barrier 2
  (`BarFacts.bar2_last`). A softmax lane's next event on `statId st k` follows one more successful
  credit poll (`BarFacts.stat_credit`), which observes every correction lane's credit arrival of
  the round (`BarFacts.credit_arrived`, from `Protocol/RingsOut.lean`), which follows that lane's
  `bar.sync` of the round (`CorrFacts.credit_gate`). That passed `bar.sync` releases the
  generation (`NamedBar.Sources.arrive_done_of_partner`).

`BarFacts` holds the facts the current interface does not state (change request `WP8-global` in
`/tmp/tml_v5_iface_cr.md`; `credit_arrived` is a ring fact of `Protocol/RingsOut.lean`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface CtaBarrier

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## ERR-BARRIER-MISMATCH -/

theorem isBarEv_eq : isBarEv = Execution.isBar := by
  funext e
  obtain ⟨pc, k⟩ := e
  cases k <;> rfl

/-- **ERR-BARRIER-MISMATCH**: the lanes of a warp agree on every barrier event. -/
theorem noBarMismatch (_hp : Pre p L m) (_hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (_hl : LocalSafety L m X) : ¬ BarMismatch L X := by
  have key : ∀ {g h i j pc pc' id id' cnt cnt' md md'}, SameWarp L g h →
      X.get (g, i) = some ⟨pc, .bar id cnt md⟩ → X.get (h, j) = some ⟨pc', .bar id' cnt' md'⟩ →
      ((X.tr g).take i).countP Execution.isBar = ((X.tr h).take j).countP Execution.isBar →
      id = id' ∧ cnt = cnt' ∧ md = md' := by
    intro g h i j pc pc' id id' cnt cnt' md md' hs hi hj hk
    obtain ⟨⟨hg, hh, hc⟩, hw⟩ := hs
    have := ht.sched.bar_uniform hg hh hc hw hi hj rfl rfl (by
      simp only [pre, isBarEv_eq]; exact hk)
    simp only [Kind.bar.injEq] at this
    exact this
  rintro (⟨g, h, i, j, id, id', cnt, cnt', pc, pc', hs, hi, hj, hk, hne⟩ |
    ⟨g, h, i, j, id, id', cnt, cnt', md', pc, pc', hs, hi, hj, hk, hne⟩)
  · obtain ⟨h1, h2, -⟩ := key hs hi hj hk
    exact hne.elim (· h1) (· h2)
  · obtain ⟨h1, h2, h3⟩ := key hs hi hj hk
    exact hne.elim (· h1) (fun h => h.elim (· h2) (· h3.symm))

/-! ## ERR-SETMAXNREG -/

/-- A thread makes no request before its request. -/
private theorem none_before (ht : ThreadFacts L X) {g k pc n inst : Nat} {inc : Bool}
    (hg : g < L.threads) (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) :
    ∀ ev ∈ (X.tr g).take k, SetMaxNReg.isRequest ev = false := by
  intro ev hev
  obtain ⟨j, hj, hjev⟩ := List.getElem_of_mem hev
  have hjk : j < k := by simp only [List.length_take] at hj; omega
  have hget : X.get (g, j) = some ev := by
    show (X.tr g)[j]? = some ev
    rw [← hjev, List.getElem_take]; exact List.getElem?_eq_getElem _
  obtain ⟨pcj, kj⟩ := ev
  cases kj <;> try rfl
  exact absurd (ht.sched.reg_once hg hget he rfl rfl) (by omega)

private theorem foldl_none {l : List Event} (h : ∀ ev ∈ l, SetMaxNReg.isRequest ev = false) :
    ∀ o : Option Nat, l.foldl (fun old ev => match ev.kind with
      | .setMaxReg _ n _ => some n | _ => old) o = o := by
  induction l with
  | nil => intro o; rfl
  | cons a l ih =>
    intro o
    obtain ⟨pc, k⟩ := a
    have ha := h _ List.mem_cons_self
    cases k
    case setMaxReg => simp [SetMaxNReg.isRequest] at ha
    all_goals exact ih (fun ev hev => h ev (List.mem_cons_of_mem _ hev)) o

/-- **ERR-SETMAXNREG**: one request per thread, uniform in its warpgroup, in whole warpgroups. -/
theorem noRegister (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (_hl : LocalSafety L m X) :
    ¬ SetMaxNReg.UnsafeAt Assumptions.all L X := by
  rintro ⟨⟨g, k⟩, pc, inc, n, inst, he, h1 | h2 | h3 | ⟨-, h4, -⟩⟩
  · obtain ⟨m', hm, -⟩ := h1
    have hg := V5.Frame.lt_of_get hX he
    have hn := none_before ht hg he
    have h0 : SetMaxNReg.prior X (g, k) = none := foldl_none hn none
    rw [h0] at hm
    cases hm
  · have hb := hp.block
    simp only at h2
    rw [hb] at h2
    have := Nat.mod_lt g (show 0 < 512 by decide)
    omega
  · obtain ⟨⟨h, j⟩, pc', inc', n', inst', ⟨⟨hg, hh, hc⟩, hgr⟩, hf, -, hne⟩ := h3
    have hw : warp L g / 4 = warp L h / 4 := by
      simp only [Iface.warp, Nat.div_div_eq_div_mul]; exact hgr
    obtain ⟨e1, e2⟩ := ht.sched.reg_uniform hg hh hc hw he hf rfl rfl
    exact hne.elim (· e1) (· e2)
  · have hg := V5.Frame.lt_of_get hX he
    have hn := none_before ht hg he
    have h0 : ((X.tr g).take k).countP SetMaxNReg.isRequest = 0 :=
      List.countP_eq_zero.mpr (fun ev hev => by simp [hn ev hev])
    simp only [SetMaxNReg.ordinal] at h4
    omega

/-! ## ERR-CTA-BARRIER -/

/-- **The barrier facts `noCtaBar` needs beyond the interface** (change request `WP8-global`;
`credit_arrived` is a ring fact of `Protocol/RingsOut.lean`, WP7). -/
structure BarFacts (L : Launch) (X : Execution) : Prop where
  /-- Only barrier 2 and the statistics barriers see `bar.arrive`. -/
  arrive_ids : ∀ {g k pc id cnt}, g < L.threads → At X g k ⟨pc, .bar id cnt .arrive⟩ →
    id = barTmem ∨ ∃ st < 2, ∃ q < 4, id = statId st q
  /-- A `bar.arrive` on barrier 2 is its thread's last event on barrier 2. -/
  bar2_last : ∀ {g i j pc cnt f}, g < L.threads → At X g i ⟨pc, .bar barTmem cnt .arrive⟩ →
    i < j → At X g j f → isBarId barTmem f = false
  /-- Statistics barrier `statId st q` is arrived on by softmax warp `q + 4 st` and synced on by
  correction warp `8 + q`. -/
  stat_mode : ∀ {g k pc cnt md} {st q : Nat}, g < L.threads → st < 2 → q < 4 →
    At X g k ⟨pc, .bar (statId st q) cnt md⟩ →
    (warp L g = q + 4 * st ∧ md = .arrive) ∨ (warp L g = 8 + q ∧ md = .sync)
  /-- A softmax lane's event on its statistics barrier follows one more successful credit poll
  than its earlier events on the barrier. -/
  stat_credit : ∀ {g k pc cnt md} {st : Fin 2} {q : Nat}, g < L.threads → IsSoft L g →
    q < 4 → At X g k ⟨pc, .bar (statId st.val q) cnt md⟩ →
    bars X g k (statId st.val q) + 1 ≤ polls L X g k (.credit st)
  /-- **[WP7, `RingsOut`]** `n + 2` successful credit polls of a softmax lane (the first passes
  the fresh object) observe the `n`-th credit arrival of every correction lane of its CTA. -/
  credit_arrived : ∀ {g j y n} {st : Fin 2}, g < L.threads → IsSoft L g →
    softStage L g = st.val → y < L.threads → cta L y = cta L g → IsCorr L y →
    n + 2 ≤ polls L X g j (.credit st) →
    ∃ x e, At X y x e ∧ (∃ tx c rel sc, e.kind = .arrive ((Mb.credit st).loc L (cta L y))
      tx c rel sc) ∧ arrs L X y x (.credit st) = n

/-- The barrier schedule identifies the participants, and the credit ring observes their polls. -/
theorem barFacts (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (ha : AsyncFacts L m X) : BarFacts L X where
  arrive_ids := ht.sched.arrive_ids
  bar2_last := ht.sched.bar2_last
  stat_mode := ht.sched.stat_mode
  stat_credit := by
    intro g k pc cnt md st q hg hs hq he
    rcases ht.sched.stat_mode hg st.isLt hq he with ⟨hw, -⟩ | ⟨hw, -⟩
    · have hstage : softStage L g = st.val := by unfold softStage; omega
      have hwarp : warp L g % 4 = q := by omega
      have hid : statId st.val q = statId (softStage L g) (warp L g % 4) := by rw [hstage, hwarp]
      have h := ht.soft.stat_bar hg hs he hid
      simpa only [hstage, Nat.mod_eq_of_lt st.isLt] using h.le
    · unfold IsSoft at hs
      omega
  credit_arrived := credit_arrived hp hX ht ha.spin

private theorem isBarId_form {id : Nat} {ev : Event} (h : Execution.isBarId id ev = true) :
    ∃ pc cnt md, ev = ⟨pc, .bar id cnt md⟩ := by
  obtain ⟨pc, kd⟩ := ev
  cases kd <;> simp only [Execution.isBarId, beq_iff_eq, Bool.false_eq_true] at h
  subst h
  exact ⟨pc, _, _, rfl⟩

private theorem bars_lt {g i j pc id : Nat} {cnt : Option Nat} {md : BarMode}
    (he : X.get (g, i) = some ⟨pc, .bar id cnt md⟩) (hij : i < j) :
    bars X g i id + 1 ≤ bars X g j id := by
  have hg : (X.tr g)[i]? = some ⟨pc, .bar id cnt md⟩ := he
  have h2 := (List.take_sublist_take_left (l := X.tr g) (by omega : i + 1 ≤ j)).countP_le
    (p := isBarId id)
  have h1 : ((X.tr g).take (i + 1)).countP (isBarId id) = bars X g i id + 1 := by
    rw [List.take_add_one, hg, Option.toList_some, List.countP_append, List.countP_singleton]
    simp [Execution.isBarId, bars, pre]
  simp only [bars, pre] at *
  omega

/-- **The generation of a softmax arrival is done before the lane arrives again.** -/
private theorem stat_done (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hb : BarFacts L X) {e : EvId} {key pc j st q : Nat}
    {cnt : Option Nat} {ev : Event} (hst : st < 2) (hq : q < 4) (hk : CtaBarArrivalK L X e key)
    (he : X.get e = some ⟨pc, .bar (statId st q) cnt .arrive⟩) (hij : e.2 < j)
    (hj : X.get (e.1, j) = some ev) (hjb : Execution.isBarId (statId st q) ev = true) :
    CtaBarDone L X (e.1 / L.block) key := by
  obtain ⟨g, i⟩ := e
  simp only at hij hj he ⊢
  have hg := V5.Frame.lt_of_get hX he
  have hwg : warp L g = q + 4 * st := by
    rcases hb.stat_mode hg hst hq he with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · cases h
  have hsoft : IsSoft L g := by unfold IsSoft; omega
  have hstage : softStage L g = st := by unfold softStage; omega
  obtain ⟨pcj, cntj, mj, rfl⟩ := isBarId_form hjb
  have hlt := bars_lt he hij
  have hcr : bars X g j (statId st q) + 1 ≤ polls L X g j (.credit ⟨st, hst⟩) :=
    hb.stat_credit (st := ⟨st, hst⟩) hg hsoft hq hj
  -- the correction lane `y` of warp `8 + q` of the CTA
  set y := g / L.block * L.block + 32 * (8 + q) with hy
  have hblk := hp.block
  have hyl : y < L.threads := by
    have : g / L.block * L.block + L.block ≤ L.threads := by
      have h1 : g / L.block < L.grid := (Nat.div_lt_iff_lt_mul (by omega)).mpr hg
      have : L.threads = L.grid * L.block := rfl
      rw [this]
      have := Nat.mul_le_mul_right L.block (show g / L.block + 1 ≤ L.grid by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega
  have hcy : cta L y = cta L g := by
    simp only [Iface.cta, hy]; rw [hblk] at *; omega
  have hwy : warp L y = 8 + q := by
    simp only [Iface.warp, hy]; rw [hblk]; omega
  have hcorr : IsCorr L y := by unfold IsCorr; omega
  obtain ⟨x, ex, hxget, ⟨tx, c, rel, sc, hxk⟩, hxn⟩ :=
    hb.credit_arrived (j := j) (n := bars X g i (statId st q)) (st := ⟨st, hst⟩) hg hsoft
      hstage hyl hcy hcorr (by omega)
  have hcg := ht.corr.credit_gate hyl hxget hxk
  rw [hxn, hwy, show 8 + q - 8 = q by omega] at hcg
  obtain ⟨z, pcz, cntz, mz, hzx, hzget, hzo⟩ := exists_bar (X := X) (g := y) (x := x)
    (c := bars X g i (statId st q)) (id := statId st q) hcg
  have hzy := hb.stat_mode hyl hst hq hzget
  have hmz : mz = .sync := by
    rcases hzy with ⟨h1, -⟩ | ⟨-, h2⟩
    · omega
    · exact h2
  subst hmz
  have hpass : z + 1 < (X.tr y).length := by
    have : x < (X.tr y).length := (List.getElem?_eq_some_iff.mp hxget).1
    omega
  have hcyb : y / L.block = g / L.block := hcy
  exact (stat_sources ht hst hq).arrive_done_of_partner hX (stat_shape hp hst hq) hk he
    (f := (y, z)) hcyb hzget hpass hzo

/-- **ERR-CTA-BARRIER**: no barrier arrival faults. -/
theorem noCtaBar (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (_hl : LocalSafety L m X) (hb : BarFacts L X) :
    ¬ CtaBarFault L X := by
  refine NamedBar.no_duplicate_arrival hX ?_ ?_
  · intro e f id cnt cnt' pc pc' md md' _ he hf
    rw [ht.sched.bar_count (V5.Frame.lt_of_get hX he) he rfl,
      ht.sched.bar_count (V5.Frame.lt_of_get hX hf) hf rfl]
  · intro e key pc cnt j ev hk he hij hj hjb
    have hg := V5.Frame.lt_of_get hX he
    rcases hb.arrive_ids hg he with h2 | ⟨st, hst, q, hq, hid⟩
    · rw [h2] at he hjb
      rw [show Execution.isBarId barTmem ev = false from hb.bar2_last hg he hij hj] at hjb
      cases hjb
    · rw [hid] at he hjb
      exact stat_done hp hX ht hb hst hq hk he hij hj hjb

end
end PTX.Kernels.TmlFa4Fwd.Proof.Protocol
