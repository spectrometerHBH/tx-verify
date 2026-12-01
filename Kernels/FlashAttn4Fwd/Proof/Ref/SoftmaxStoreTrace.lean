-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.StoreDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Ops
public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOpsRun
public import Lemmas.V5.Step.Combinators
public import Lemmas.Arith.CeilDiv
public import Lemmas.V5.ThreadKit
import Kernels.FlashAttn4Fwd.Proof.Ref.StoreV5
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Lemmas.V5.Step.OutRun
public import Lemmas.Real.Rescale
public import Lemmas.Order.WarpBarOrdinal
public import Mathlib.Algebra.BigOperators.Intervals

public section

/-! # The store warp's counts along its run

The store warp keeps one invariant along its run, `Counts`: after the items before the
current one (`done`: the current index, or every item at the exit), and the sites of the
current item already passed (`before`), its successful polls of each stage's staged barrier,
its arrivals on each stage's free barrier, its TMA stores, its bulk commits and its bulk waits
are exactly counted: per item one poll and one arrival per stage, four stores, two commits and
two waits. At the arrival freeing stage `st` its last event is the bulk wait that leaves at most
`1 - st` groups reading shared memory. `counts_ev` proves that every event of a store state's
shape (`Ev`, at the site's position) keeps `Counts`; `counts_step` is its form for an event
fired at a store state (the role's part of the thread's run invariant). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Store
open PTX PTX.Proof PTX.V5 PTX.V5.Core

noncomputable section

theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- Whether an event is a TMA store, a bulk commit, a bulk wait. -/
@[expose]
def isStore (e : Event) : Bool := match e.kind with | .tensorStore _ _ => true | _ => false
@[expose]
def isCommit (e : Event) : Bool := match e.kind with | .bulkCommit => true | _ => false
@[expose]
def isBulkWait (e : Event) : Bool := match e.kind with | .bulkWait _ _ => true | _ => false

/-- The position of a site in an item. -/
@[expose] def Site.pos : Site → Nat
  | .setMaxReg => 0 | .wait 0 => 0 | .tma 0 0 => 1 | .tma 0 1 => 2 | .commit 0 => 3
  | .wait 1 => 4 | .tma 1 0 => 5 | .tma 1 1 => 6 | .commit 1 => 7 | .drain 0 => 8
  | .free 0 => 9 | .drain 1 => 10 | .free 1 => 11 | .exit => 0

/-- The items whose events are all done: the current index, or every item at the exit. -/
@[expose]
def done (L : Launch) (g : Nat) (d : D) : Nat := if d.site = .exit then Work.T L g else d.i

/-- Whether the event of site `s` of the current item is done at `d`. -/
@[expose] def before (s : Site) (d : D) : Nat := if s.pos < d.site.pos then 1 else 0

/-- The store warp's counts at state `d` after the events `es`. -/
structure Counts (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop where
  staged : ∀ st : Fin 2, okPolls (stagedAt L g st) es = done L g d + before (.wait st) d
  freed : ∀ st : Fin 2, arrivals (freeAt L g st) es = done L g d + before (.free st) d
  stores : es.countP isStore = 4 * done L g d + (before (.tma 0 0) d + before (.tma 0 1) d +
    before (.tma 1 0) d + before (.tma 1 1) d)
  commits : es.countP isCommit = 2 * done L g d + (before (.commit 0) d + before (.commit 1) d)
  waits : es.countP isBulkWait = 2 * done L g d + (before (.drain 0) d + before (.drain 1) d)
  lastWait : ∀ st : Fin 2, d.site = .free st →
    ∃ pc, es.getLast? = some ⟨pc, .bulkWait .read (if st = 0 then 1 else 0)⟩
  /-- The role starts at item 0. -/
  start : d.site = .setMaxReg → d.i = 0
  /-- The TMA stores at each store site: one per item. -/
  tmas : ∀ st hh : Fin 2, es.countP (fun e => e.pc == (Site.tma st hh).pc && isStore e) =
    done L g d + before (.tma st hh) d

/-- At the role's start, before any of its events. -/
theorem Counts.init {L : Launch} {g : Nat} {es : List Event}
    (h0 : ∀ e ∈ es, ∀ m, okPoll m e = false ∧ arrivesOn m e = false ∧
      isStore e = false ∧
      isCommit e = false ∧ isBulkWait e = false) :
    Counts L g ⟨.setMaxReg, 0⟩ es := by
  have hc : ∀ (p : Event → Bool), (∀ e ∈ es, p e = false) → es.countP p = 0 := fun p hp =>
    List.countP_eq_zero.mpr fun e he => by simp [hp e he]
  refine ⟨fun st => ?_, fun st => ?_, ?_, ?_, ?_, fun st h => (by cases h), fun _ => rfl,
    fun st hh => ?_⟩
  · simp [okPolls, hc _ fun e he => (h0 e he _).1, done, before, Site.pos]
  · simp [arrivals, hc _ fun e he => (h0 e he _).2.1, done, before, Site.pos]
  · simp [hc _ fun e he => (h0 e he (stagedAt L g 0)).2.2.1, done, before, Site.pos]
  · simp [hc _ fun e he => (h0 e he (stagedAt L g 0)).2.2.2.1, done, before, Site.pos]
  · simp [hc _ fun e he => (h0 e he (stagedAt L g 0)).2.2.2.2, done, before, Site.pos]
  · rw [hc _ fun e he => by simp [(h0 e he (stagedAt L g 0)).2.2.1]]
    rcases fin2_cases st with rfl | rfl <;> rcases fin2_cases hh with rfl | rfl <;>
      simp [done, before, Site.pos]

/-- Close the fields of `Counts` after one event: each count of `pre ++ [e]` is its count of
`pre` (from `hs hfr hst hcm hw`) plus the event's indicator (from the given facts). -/
syntax "counts_close" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| counts_close $[[$extra,*]]?) => do
    let extra := (extra.map (·.getElems)).getD #[]
    `(tactic| (
      refine ⟨fun st => ?_, fun st => ?_, ?_, ?_, ?_, fun st hst' => ?_, fun h0' => ?_,
        fun st hh => ?_⟩
      · rw [okPolls_snoc, hs st]
        rcases fin2_cases st with rfl | rfl <;>
          simp [done, before, Site.pos, $extra,*] <;> omega
      · rw [arrivals_snoc, hfr st]
        rcases fin2_cases st with rfl | rfl <;>
          simp [done, before, Site.pos, $extra,*] <;> omega
      · rw [List.countP_append, List.countP_singleton, hst]
        simp [done, before, Site.pos, $extra,*] <;> omega
      · rw [List.countP_append, List.countP_singleton, hcm]
        simp [done, before, Site.pos, $extra,*] <;> omega
      · rw [List.countP_append, List.countP_singleton, hw]
        simp [done, before, Site.pos, $extra,*] <;> omega
      · first
          | (rcases fin2_cases st with rfl | rfl <;> simp_all [Site.pos])
          | (simp_all [Site.pos]; done)
      · first | (simp_all; done) | (cases h0')
      · rw [List.countP_append, List.countP_singleton, htm st hh, hpc]
        rcases fin2_cases st with rfl | rfl <;> rcases fin2_cases hh with rfl | rfl <;>
          simp [done, before, Site.pos, Site.pc, $extra,*] <;> omega))

/-- The indicators of a poll of `m` with outcome `ok`. -/
theorem ind_wait {e : Event} {m : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hk : e.kind = .wait m p ok acq sc) :
    (∀ m', okPoll m' e = (ok && decide (m = m'))) ∧ (∀ m', arrivesOn m' e = false) ∧
      isStore e = false ∧ isCommit e = false ∧ isBulkWait e = false := by
  obtain ⟨pc, k⟩ := e
  simp only at hk
  subst hk
  refine ⟨fun m' => okPoll_wait rfl, fun m' => arrivesOn_notArrive (by simp), rfl, rfl, rfl⟩

/-- The indicators of an arrival on `m`. -/
theorem ind_arrive {e : Event} {m : Loc} {tx c : Nat} {rel : Bool} {sc : MbarScope}
    (hk : e.kind = .arrive m tx c rel sc) :
    (∀ m', okPoll m' e = false) ∧ (∀ m', arrivesOn m' e = decide (m = m')) ∧
      isStore e = false ∧ isCommit e = false ∧ isBulkWait e = false := by
  obtain ⟨pc, k⟩ := e
  simp only at hk
  subst hk
  exact ⟨fun m' => okPoll_notWait (by simp), fun m' => arrivesOn_arrive rfl, rfl, rfl, rfl⟩

/-- The indicators of an event that is no poll and no arrival. -/
theorem ind_other {e : Event} (hw : ∀ l p ok acq sc, e.kind ≠ .wait l p ok acq sc)
    (ha : ∀ l tx c rel sc, e.kind ≠ .arrive l tx c rel sc) :
    (∀ m', okPoll m' e = false) ∧ (∀ m', arrivesOn m' e = false) :=
  ⟨fun _ => okPoll_notWait hw, fun _ => arrivesOn_notArrive ha⟩

/-- **Every event of a store state's shape keeps `Counts`**, at the site's position. -/
theorem counts_ev {P : Params} {L : Launch} {g : Nat} {d d' : D} {pre : List Event}
    {e : Event} (hJ : Counts L g d pre) (hi : d.site = .setMaxReg ∨ Inv L g d)
    (hev : Ev P L g d e) (hpc : e.pc = d.site.pc) (hn : next L g d e = some (some d')) :
    Counts L g d' (pre ++ [e]) := by
  obtain ⟨site, i⟩ := d
  obtain ⟨hs, hfr, hst, hcm, hw, hl, h0, htm⟩ := hJ
  cases site with
  | setMaxReg =>
    obtain ⟨inc, n, inst, hk⟩ := hev
    obtain ⟨hP, hA⟩ := ind_other (e := e) (by simp [hk]) (by simp [hk])
    have hS : isStore e = false := by simp [isStore, hk]
    have hC : isCommit e = false := by simp [isCommit, hk]
    have hW : isBulkWait e = false := by simp [isBulkWait, hk]
    obtain rfl : i = 0 := h0 rfl
    simp only [next, Option.some.injEq] at hn
    subst hn
    split_ifs with hT
    · counts_close [hP, hA, hS, hC, hW]
    · have hT0 : Work.T L g = 0 := by omega
      counts_close [hP, hA, hS, hC, hW, hT0]
  | wait st0 =>
    obtain ⟨ok, hk⟩ := hev
    obtain ⟨hP, hA, hS, hC, hW⟩ := ind_wait hk
    simp only [next, hk, Option.some.injEq] at hn
    subst hn
    cases ok <;> rcases fin2_cases st0 with rfl | rfl <;>
      counts_close [hP, hA, hS, hC, hW, stagedAt]
  | tma st0 hh =>
    rcases hev with ⟨a, sp, hk⟩ | ⟨f, hk⟩
    · obtain ⟨hP, hA⟩ := ind_other (e := e) (by simp [hk]) (by simp [hk])
      have hS : isStore e = true := by simp [isStore, hk]
      have hC : isCommit e = false := by simp [isCommit, hk]
      have hW : isBulkWait e = false := by simp [isBulkWait, hk]
      simp only [next, hk, Option.some.injEq] at hn
      subst hn
      rcases fin2_cases st0 with rfl | rfl <;> rcases fin2_cases hh with rfl | rfl <;>
        counts_close [hP, hA, hS, hC, hW]
    · simp [next, hk] at hn
  | commit st0 =>
    have hk : e.kind = .bulkCommit := hev
    obtain ⟨hP, hA⟩ := ind_other (e := e) (by simp [hk]) (by simp [hk])
    have hS : isStore e = false := by simp [isStore, hk]
    have hC : isCommit e = true := by simp [isCommit, hk]
    have hW : isBulkWait e = false := by simp [isBulkWait, hk]
    simp only [next, hk, Option.some.injEq] at hn
    subst hn
    rcases fin2_cases st0 with rfl | rfl <;> counts_close [hP, hA, hS, hC, hW]
  | drain r =>
    have hk0 : e.kind = .bulkWait .read (if r = 0 then 1 else 0) := hev
    obtain ⟨epc, ek⟩ := e
    simp only at hk0 hpc
    subst hk0
    simp only [next, Option.some.injEq] at hn
    subst hn
    rcases fin2_cases r with rfl | rfl <;>
    · simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hl ⊢
      counts_close [okPoll, arrivesOn, sourceWaitSuccess, sourceArrive, isStore, isCommit,
        isBulkWait]
  | free st0 =>
    have hk : e.kind = .arrive (freeAt L g st0) 0 1 true .cta := hev
    obtain ⟨hP, hA, hS, hC, hW⟩ := ind_arrive hk
    simp only [next, hk, Option.some.injEq] at hn
    subst hn
    rcases fin2_cases st0 with rfl | rfl
    · counts_close [hP, hA, hS, hC, hW, freeAt]
    · have hiT : i < Work.T L g := (hi.resolve_left (by simp)) (by simp)
      simp only [show ¬ (1 : Fin 2) = 0 by decide, ↓reduceIte]
      unfold itemEnd
      dsimp only
      split_ifs with hT
      · counts_close [hP, hA, hS, hC, hW, freeAt]
      · have hT' : Work.T L g = i + 1 := by omega
        counts_close [hP, hA, hS, hC, hW, freeAt, hT']
  | exit => simp [next] at hn

/-- **Every event fired at a store state keeps `Counts`.** -/
theorem counts_step {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {d d' : D} {pre : List Event} {e : Event} {t : TState} {ins : Instr}
    {o : Option TState} (hJ : Counts L g d pre) (hi : d.site = .setMaxReg ∨ Inv L g d)
    (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o)
    (hn : next L g d e = some (some d')) : Counts L g d' (pre ++ [e]) :=
  counts_ev hJ hi (site_event hpre hg (d := d) h hi hc hf) (PTX.Flow.fires_pc hf) hn

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Store

/-! # Helpers of the softmax trace: list positions and readings of numbers

Flow-free restatements of the facts the softmax trace layer reads its values with: the
position of a selected entry among the selected entries (old `Flow.FilterIndex`), and the
outcomes of the floating primitives of `Ref/ValueOps` on operands that read as numbers (old
`Flow.{ArithCore, FmaPairCore, Ex2Core, SetpCore, FloatOutcome, Recip}`), the numbers of the
constants `0f3F800000`, `0f00000000` and `0fC1000000`, and the scale word (old
`SoftmaxStepArithBase`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Assumption PTX.V5.Core

noncomputable section

theorem filter_getElem_countP {α : Type} {p : α → Bool} :
    ∀ {l : List α} {k : Nat} {x : α}, l[k]? = some x → p x = true →
      (l.filter p)[(l.take k).countP p]? = some x
  | [], _, _, h, _ => by simp at h
  | a :: l, 0, x, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [hp]
  | a :: l, k + 1, x, h, hp => by
    simp only [List.getElem?_cons_succ] at h
    have ih := filter_getElem_countP h hp
    by_cases ha : p a = true
    · simp only [List.filter_cons, ha, ↓reduceIte, List.take_succ_cons, List.countP_cons,
        List.getElem?_cons_succ]
      exact ih
    · simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons,
        List.countP_cons, Nat.add_zero]
      exact ih

theorem filter_append_getElem {α : Type} {p : α → Bool} {l l' : List α} {o : Nat}
    (h : o < l.countP p) : ((l ++ l').filter p)[o]? = (l.filter p)[o]? := by
  rw [List.filter_append, List.getElem?_append_left]
  rw [← List.countP_eq_length_filter]
  exact h

/-! ### Readings of numbers -/

theorem erealValue_coe' (x : ℝ) : erealValue .f32 (x : EReal) = .float .f32 x := by
  unfold erealValue
  rw [ite_eq_right (EReal.coe_ne_top x), ite_eq_right (EReal.coe_ne_bot x)]
  rfl

theorem pairRead_of {v : Value} {x0 x1 : ℝ} (h0 : valFloat .f32 (splitValue 64 v).1 = .ok x0)
    (h1 : valFloat .f32 (splitValue 64 v).2 = .ok x1) :
    pairRead v = some (.ok ((x0 : EReal), (x1 : EReal))) := by
  simp only [pairRead, PTX.V5.Step.readEReal_of_valFloat h0,
    PTX.V5.Step.readEReal_of_valFloat h1, pure, Except.pure]

/-- **A product of numbers** is the number of the exact product. -/
theorem mulE_fin {fz : Bool} {va vb : Value} {x y : ℝ} (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) : mulE fz va vb = .ok (.float .f32 (x * y)) := by
  simp only [mulE, idealMul, PTX.V5.Step.readEReal_of_valFloat hx,
    PTX.V5.Step.readEReal_of_valFloat hy, bindRead, PTX.V5.Step.mulEReal_coe, Option.map_some,
    erealValue_coe', pure, Except.pure]

/-- **A difference of numbers** is the number of the exact difference. -/
theorem subE_fin {fz : Bool} {va vb : Value} {x y : ℝ} (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) : subE fz va vb = .ok (.float .f32 (x - y)) := by
  have h : addEReal (x : EReal) (-(y : EReal)) = some ((x - y : ℝ) : EReal) := by
    rw [← EReal.coe_neg, PTX.V5.Step.addEReal_coe, sub_eq_add_neg]
  simp only [subE, idealSub, PTX.V5.Step.readEReal_of_valFloat hx,
    PTX.V5.Step.readEReal_of_valFloat hy, bindRead, h, Option.map_some, erealValue_coe', pure,
    Except.pure]

/-- **A packed sum of numbers** is the pair of the exact sums. -/
theorem add2E_fin {va vb : Value} {x0 x1 y0 y1 : ℝ}
    (hx0 : valFloat .f32 (splitValue 64 va).1 = .ok x0)
    (hx1 : valFloat .f32 (splitValue 64 va).2 = .ok x1)
    (hy0 : valFloat .f32 (splitValue 64 vb).1 = .ok y0)
    (hy1 : valFloat .f32 (splitValue 64 vb).2 = .ok y1) :
    add2E va vb = .ok (.pair (.float .f32 (x0 + y0)) (.float .f32 (x1 + y1))) := by
  simp only [add2E, idealAdd2, pairRead_of hx0 hx1, pairRead_of hy0 hy1, bindRead,
    PTX.V5.Step.addEReal_coe, erealValue_coe', pure, Except.pure]

/-- **A packed fused multiply-add of numbers** is the pair of the exact results. -/
theorem fma2E_fin {va vb vc : Value} {x0 x1 y0 y1 z0 z1 : ℝ}
    (hx0 : valFloat .f32 (splitValue 64 va).1 = .ok x0)
    (hx1 : valFloat .f32 (splitValue 64 va).2 = .ok x1)
    (hy0 : valFloat .f32 (splitValue 64 vb).1 = .ok y0)
    (hy1 : valFloat .f32 (splitValue 64 vb).2 = .ok y1)
    (hz0 : valFloat .f32 (splitValue 64 vc).1 = .ok z0)
    (hz1 : valFloat .f32 (splitValue 64 vc).2 = .ok z1) :
    fma2E va vb vc =
      .ok (.pair (.float .f32 (x0 * y0 + z0)) (.float .f32 (x1 * y1 + z1))) := by
  simp only [fma2E, idealFma2, pairRead_of hx0 hx1, pairRead_of hy0 hy1, pairRead_of hz0 hz1,
    bindRead, PTX.V5.Step.mulEReal_coe, Option.bind_some, PTX.V5.Step.addEReal_coe,
    erealValue_coe', pure, Except.pure]

/-- **The power of two of a number** is the exact one. -/
theorem ex2E_fin {fz : Bool} {va : Value} {x : ℝ} (hx : valFloat .f32 va = .ok x) :
    ex2E fz va = .ok (.float .f32 (Real.rpow 2 x)) := by
  simp [ex2E, ex2Val, finiteVal_of hx, bindRead, pure, Except.pure]

/-- **A comparison of numbers** is the comparison of the reals. -/
theorem setpE_fin {c : FCmp} {cmp : Cmp} {fz : Bool} {va vb : Value} {x y : ℝ}
    (hc : c = .ord cmp ∨ c = .unord cmp) (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) :
    setpE c fz va vb = .ok (erealCompare cmp (x : EReal) (y : EReal)) := by
  have hbase : fcmpBase c = some cmp := by rcases hc with rfl | rfl <;> rfl
  simp only [setpE, idealSetp, hbase, PTX.V5.Step.readEReal_of_valFloat hx,
    PTX.V5.Step.readEReal_of_valFloat hy, bindRead, pure, Except.pure]

/-- **An addition of numbers** is the number of the exact sum. -/
theorem floatE_add_fin {fz : Bool} {va vb : Value} {x y : ℝ} (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) : floatE (addI fz) [va, vb] = .ok (.float .f32 (x + y)) := by
  simp only [floatE, idealVal, PTX.V5.Step.readEReal_of_valFloat hx,
    PTX.V5.Step.readEReal_of_valFloat hy, bindRead, PTX.V5.Step.addEReal_coe, Option.map_some,
    erealValue_coe', pure, Except.pure]

theorem f32Value_one : f32Value 1065353216 = some 1 := by
  simp [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
    Layout.magnitude, Layout.bias, Layout.width, FVal.num]
  norm_num

/-- `0f3F800000` reads as `1`. -/
theorem valFloat_one : valFloat .f32 (.bits 32 (BitVec.ofNat 64 1065353216)) = .ok 1 := by
  have := valFloat_b32 (n := 1065353216) f32Value_one (by norm_num)
  simpa [b32] using this

/-- `0f00000000` reads as `0`. -/
theorem valFloat_zero : valFloat .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok 0 := valFloat_z0

/-- The number of `0fC1000000`, the threshold of the lazy rescale. -/
theorem neg8 : valFloat .f32 (.bits 32 (BitVec.ofNat 64 3238002688)) = .ok (-8) := by
  have h : f32Value 3238002688 = some (-8) := by
    simp [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
      Layout.magnitude, Layout.bias, Layout.width, FVal.num]
    norm_num
  simpa [b32] using valFloat_b32 h (by norm_num)

/-- The scale parameter's word reads as a number (`Pre.paramScale`). -/
theorem scale_read {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    ∃ x, valFloat .f32 (scaleV L) = .ok x := by
  obtain ⟨bits, hb, hp, hv⟩ := hpre.paramScale
  cases hq : f32Value bits with
  | none => simp [hq] at hv
  | some q =>
    refine ⟨q, ?_⟩
    have hs : scaleV L = b32 bits := by
      simp only [scaleV, hp, Option.getD_some, truncBits, BitVec.toNat_ofNat, b32]
      congr 2
      omega
    rw [hs]
    exact valFloat_b32 hq (by omega)

/-- The scale parameter's word reads as `sc L`. -/
theorem scale_ok {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    valFloat .f32 (scaleV L) = .ok (sc L) := by
  obtain ⟨x, hx⟩ := scale_read hpre
  rw [hx, sc, rd32, hx]
  rfl

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from SoftmaxRealsSums =====
/-! # The real numbers of a softmax row as sums

The value table's terms (`SoftmaxReals`) in the form the value facts state them
(`SoftValues`), with reference exponent `c = sc · m`:

* a probability is `2 ^ (sc · s j - c)` (`p0_eq`, `p1_eq`, with `c = sc · mN` in a loop tile);
* the rescale factor is `2 ^ (c - c')` for the old and new references, and the reference does
  not decrease (`alpha_eq`, `Numeric.lazy_rescale` with threshold `-8`);
* the row sums are the sums of the probabilities over the 128 columns, after the rescaled old
  row sum in a loop tile (`lsum0_eq`, `lsum1_eq`): the `add.rn.f32x2` trees reassociated. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- A first tile's probability. -/
theorem p0_eq (L : Launch) (d : D) (j : Nat) :
    p0 L d j = (2 : ℝ) ^ (sc L * d.s j - sc L * d.mR) := by
  show (2 : ℝ) ^ (d.s j * sc L + negM L d.mR) = _
  unfold negM
  congr 1
  ring

/-- A loop tile's probability. -/
theorem p1_eq (L : Launch) (d : D) (j : Nat) :
    p1 L d j = (2 : ℝ) ^ (sc L * d.s j - sc L * mN L d) := by
  show (2 : ℝ) ^ (d.s j * sc L + negM L (mN L d)) = _
  unfold negM
  congr 1
  ring

/-- The rescale factor of a loop tile, and the reference does not decrease. -/
theorem alpha_eq (L : Launch) (d : D) :
    alpha L d = (2 : ℝ) ^ (sc L * d.mR - sc L * mN L d) ∧ sc L * d.mR ≤ sc L * mN L d :=
  Numeric.lazy_rescale (sc L) d.mR (mx d.mR d.s) (-8) (by norm_num)

/-- The first tile's row sum. -/
theorem lsum0_eq (L : Launch) (d : D) : lsum0 L d = ∑ j ∈ Finset.range 128, p0 L d j := by
  simp only [lsum0, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- A loop tile's row sum. -/
theorem lsum1_eq (L : Launch) (d : D) :
    lsum1 L d = d.lR * alpha L d + ∑ j ∈ Finset.range 128, p1 L d j := by
  simp only [lsum1, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from SoftmaxRef =====
/-! # The reference maximum and row sum of each tile

With `n` tiles per item and scores `S u k` of tile `u` (global over the items, `u = n i + T`),
the softmax's reference maximum `refM` and row sum `rowL` follow the code's recurrence: the first
tile of an item takes its row maximum (`rmax0`) and the sum of its probabilities; a loop tile
moves the reference by the lazy rescale (`mNr`, as `mN`) and rescales the previous sum. The
recurrence is defined for every tile, so tiles that never ran continue it.

The scores of a thread's trace prefix `es` (`tsc`) are the words its loads returned, its load of
ordinal `4 u + c` holding columns `32 c …` of tile `u` (`loadValsAt`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The lazy rescale of reference `m` against scores `s` (`mN`). -/
@[expose] def mNr (sc m : ℝ) (s : Nat → ℝ) : ℝ := if sc * (m - mx m s) ≥ -8 then m else mx m s

/-- The reference maximum of tile `u`. -/
@[expose] def refM (sc : ℝ) (n : Nat) (S : Nat → Nat → ℝ) : Nat → ℝ
  | 0 => rmax0 (S 0)
  | u + 1 => if (u + 1) % n = 0 then rmax0 (S (u + 1)) else mNr sc (refM sc n S u) (S (u + 1))

/-- The probabilities of tile `u`, summed. -/
@[expose] def pSum (sc : ℝ) (n : Nat) (S : Nat → Nat → ℝ) (u : Nat) : ℝ :=
  ∑ k ∈ Finset.range 128, (2 : ℝ) ^ (sc * S u k - sc * refM sc n S u)

/-- The row sum after tile `u`. -/
@[expose] def rowL (sc : ℝ) (n : Nat) (S : Nat → Nat → ℝ) : Nat → ℝ
  | 0 => pSum sc n S 0
  | u + 1 => if (u + 1) % n = 0 then pSum sc n S (u + 1) else
      rowL sc n S u * (2 : ℝ) ^ (sc * refM sc n S u - sc * refM sc n S (u + 1)) +
        pSum sc n S (u + 1)

theorem refM_first {sc : ℝ} {n : Nat} {S : Nat → Nat → ℝ} {u : Nat} (h : u % n = 0) :
    refM sc n S u = rmax0 (S u) := by
  cases u with
  | zero => rfl
  | succ u => simp [refM, h]

theorem refM_loop {sc : ℝ} {n : Nat} {S : Nat → Nat → ℝ} {u : Nat} (h : (u + 1) % n ≠ 0) :
    refM sc n S (u + 1) = mNr sc (refM sc n S u) (S (u + 1)) := by
  simp [refM, h]

theorem rowL_first {sc : ℝ} {n : Nat} {S : Nat → Nat → ℝ} {u : Nat} (h : u % n = 0) :
    rowL sc n S u = pSum sc n S u := by
  cases u with
  | zero => rfl
  | succ u => simp [rowL, h]

theorem rowL_loop {sc : ℝ} {n : Nat} {S : Nat → Nat → ℝ} {u : Nat} (h : (u + 1) % n ≠ 0) :
    rowL sc n S (u + 1) = rowL sc n S u *
      (2 : ℝ) ^ (sc * refM sc n S u - sc * refM sc n S (u + 1)) + pSum sc n S (u + 1) := by
  simp [rowL, h]

/-- The reference does not decrease in a loop tile. -/
theorem refM_mono {sc : ℝ} {n : Nat} {S : Nat → Nat → ℝ} {u : Nat} (h : (u + 1) % n ≠ 0) :
    sc * refM sc n S u ≤ sc * refM sc n S (u + 1) := by
  rw [refM_loop h]
  exact (Numeric.lazy_rescale sc (refM sc n S u) (mx (refM sc n S u) (S (u + 1))) (-8)
    (by norm_num)).2

/-- The scores of the first tile's row maximum are its first 128. -/
theorem rmax0_congr {s s' : Nat → ℝ} (h : ∀ k < 128, s k = s' k) : rmax0 s = rmax0 s' := by
  simp (disch := omega) only [rmax0, h]

/-- A loop tile's row maximum reads its first 128 scores. -/
theorem mx_congr {m : ℝ} {s s' : Nat → ℝ} (h : ∀ k < 128, s k = s' k) : mx m s = mx m s' := by
  simp (disch := omega) only [mx, h]

theorem mNr_congr {sc m : ℝ} {s s' : Nat → ℝ} (h : ∀ k < 128, s k = s' k) :
    mNr sc m s = mNr sc m s' := by
  simp only [mNr, mx_congr h]

/-- The recurrence reads the first 128 scores of the tiles up to `u`. -/
theorem refM_congr {sc : ℝ} {n : Nat} {S S' : Nat → Nat → ℝ} :
    ∀ {u : Nat}, (∀ u' ≤ u, ∀ k < 128, S u' k = S' u' k) → refM sc n S u = refM sc n S' u
  | 0, h => rmax0_congr (h 0 le_rfl)
  | u + 1, h => by
    have ih := refM_congr (sc := sc) (n := n) (u := u) fun u' hu' k hk => h u' (by omega) k hk
    simp only [refM, ih, rmax0_congr (h (u + 1) le_rfl), mNr_congr (h (u + 1) le_rfl)]

theorem pSum_congr {sc : ℝ} {n : Nat} {S S' : Nat → Nat → ℝ} {u : Nat}
    (h : ∀ u' ≤ u, ∀ k < 128, S u' k = S' u' k) : pSum sc n S u = pSum sc n S' u := by
  unfold pSum
  rw [refM_congr h]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h u le_rfl k (Finset.mem_range.mp hk)]

theorem rowL_congr {sc : ℝ} {n : Nat} {S S' : Nat → Nat → ℝ} :
    ∀ {u : Nat}, (∀ u' ≤ u, ∀ k < 128, S u' k = S' u' k) → rowL sc n S u = rowL sc n S' u
  | 0, h => pSum_congr h
  | u + 1, h => by
    have ih := rowL_congr (sc := sc) (n := n) (u := u) fun u' hu' k hk => h u' (by omega) k hk
    have hr := refM_congr (sc := sc) (n := n) (u := u) fun u' hu' k hk => h u' (by omega) k hk
    simp only [rowL, ih, hr, refM_congr h, pSum_congr h]

/-- The values the thread's load of ordinal `o` (of the stage's score columns) returned. -/
@[expose] def loadValsAt (L : Launch) (g : Nat) (es : List Event) (o : Nat) : List Value :=
  match (es.filter (tcLdAt (tmem L g 0) (tmem L g 128)))[o]? with
  | some ⟨_, .tc (.ld _ vals _)⟩ => vals
  | _ => []

/-- The scores of the trace prefix `es`: column `k` of tile `u` is word `k % 32` of the load of
ordinal `4 u + k / 32`. -/
@[expose] def tsc (L : Launch) (g : Nat) (es : List Event) (u k : Nat) : ℝ :=
  rd32 ((loadValsAt L g es (4 * u + k / 32)).getD (k % 32) (b32 0))

/-- Every load of `es` returned 32 single-precision numbers. -/
@[expose] def LoadsF32 (es : List Event) : Prop :=
  ∀ x ∈ es, ∀ pc a vals, x = ⟨pc, .tc (.ld a vals .s32x32b)⟩ →
    vals.length = 32 ∧ ∀ v ∈ vals, ∃ y, v = .float .f32 y

theorem LoadsF32.of_snoc {es : List Event} {e : Event} (h : LoadsF32 (es ++ [e])) :
    LoadsF32 es := fun x hx => h x (List.mem_append_left _ hx)

theorem loadValsAt_snoc {L : Launch} {g : Nat} {es : List Event} {e : Event} {o : Nat}
    (h : o < tcLdsIn (tmem L g 0) (tmem L g 128) es) :
    loadValsAt L g (es ++ [e]) o = loadValsAt L g es o := by
  unfold loadValsAt
  rw [filter_append_getElem h]

/-- The scores of loaded tiles do not change when the trace grows. -/
theorem tsc_snoc {L : Launch} {g : Nat} {es : List Event} {e : Event} {u k : Nat}
    (h : 4 * u + 4 ≤ tcLdsIn (tmem L g 0) (tmem L g 128) es) (hk : k < 128) :
    tsc L g (es ++ [e]) u k = tsc L g es u k := by
  unfold tsc
  rw [loadValsAt_snoc (by omega)]

theorem tsc_snoc_le {L : Launch} {g : Nat} {es : List Event} {e : Event} {u : Nat}
    (h : 4 * u + 4 ≤ tcLdsIn (tmem L g 0) (tmem L g 128) es) :
    ∀ u' ≤ u, ∀ k < 128, tsc L g (es ++ [e]) u' k = tsc L g es u' k :=
  fun _ hu' _ hk => tsc_snoc (by omega) hk

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from SoftmaxReadings =====
/-! # The real readings of the computed values

On words that are single-precision payloads and a reference maximum (and row sum) that is one,
the values the code computes (`SoftmaxReals`: `p0V`, `p1V`, `mNV`, `alphaV`, `lsum0V`, `lsum1V`)
are the real terms of the ideal arithmetic (`p0`, `p1`, `mN`, `alpha`, `lsum0`, `lsum1`): no
operation declines, so each outcome is the ideal one. The hypotheses are the finiteness facts
the loaded words have in a consistent execution (`Safety.LoadFloats`, `StatsFloats`); the
scale word reads as `sc L` (`scale_ok`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The scale word reads as `sc L` (`scale_ok`). -/
abbrev ScaleOk (L : Launch) : Prop := valFloat .f32 (scaleV L) = .ok (sc L)

/-- The words of a state are single-precision payloads. -/
@[expose] def WordsF32 (w : Nat → Value) : Prop := ∀ k < 128, ∃ y, w k = .float .f32 y

theorem rd32_float (x : ℝ) : rd32 (.float .f32 x) = x := by
  rw [rd32, valFloat_float]
  rfl

/-- The pair of two scale words splits into them. -/
theorem scale_split (L : Launch) :
    splitValue 64 (joinValue (scaleV L) (scaleV L)) = (scaleV L, scaleV L) := by
  have hb : (truncBits 32 ((L.params (param "8")).getD 0)).toNat < 2 ^ 32 := by
    simp only [truncBits, BitVec.toNat_ofNat]; omega
  simp only [scaleV]
  generalize truncBits 32 ((L.params (param "8")).getD 0) = b at hb
  simp only [joinValue, splitValue, truncBits, and_self, show 2 * 32 ≤ 64 by norm_num,
    ↓reduceIte, Prod.mk.injEq, Value.bits.injEq, true_and]
  have key : b ||| b <<< 32 = BitVec.ofNat 64 (b.toNat * 2 ^ 32 + b.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      Nat.or_comm, lor_eq_add (k := 32) (by omega) hb]
    omega
  have hX : b.toNat * 4294967296 + b.toNat < 18446744073709551616 := by omega
  have h1 : (b.toNat * 4294967296 + b.toNat) % 4294967296 = b.toNat := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hb
  have h2 : (b.toNat * 4294967296 + b.toNat) / 4294967296 = b.toNat := by
    rw [Nat.mul_comm, Nat.mul_add_div (by norm_num)]; omega
  have h3 : b.toNat % 18446744073709551616 = b.toNat := Nat.mod_eq_of_lt (by omega)
  have h4 : b.toNat % 4294967296 = b.toNat := Nat.mod_eq_of_lt (by omega)
  rw [key]
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_ofNat, Nat.reduceDiv, Nat.reducePow, Nat.mod_eq_of_lt hX, h1, h2,
      h3, h4]

theorem half_eq {w : Nat → Value} (hw : WordsF32 w) {j : Nat} (hj : j < 128) :
    half w j = w j := by
  unfold half
  split
  · obtain ⟨a, ha⟩ := hw j hj
    obtain ⟨b, hb⟩ := hw (j + 1) (by omega)
    rw [ha, hb]; rfl
  · obtain ⟨a, ha⟩ := hw (j - 1) (by omega)
    obtain ⟨b, hb⟩ := hw j hj
    rw [ha, hb]; rfl

theorem half_read' {w : Nat → Value} (hw : WordsF32 w) :
    ∀ j < 128, ∃ x, valFloat .f32 (half w j) = .ok x := by
  intro j hj
  obtain ⟨y, hy⟩ := hw j hj
  exact ⟨y, by rw [half_eq hw hj, hy]; exact valFloat_float⟩

variable {L : Launch}

/-- The negated scaled maximum of a number. -/
theorem negMV_read (hsc : ScaleOk L) (x : ℝ) :
    negMV L (.float .f32 x) = .float .f32 (negM L x) := by
  unfold negMV negM
  rw [mulE_fin (hsc) valFloat_float, okVal, subE_fin valFloat_zero valFloat_float]
  rfl

/-- The exponent argument of a column of payload words, with a maximum that is a number. -/
theorem argV_read (hsc : ScaleOk L) (x : ℝ) {w : Nat → Value} (hw : WordsF32 w)
    {j : Nat} (hj : j < 128) :
    argV L (.float .f32 x) w j = .float .f32 (rd32 (w j) * sc L + negM L x) := by
  have hs := scale_split L
  unfold argV argPairV
  rw [negMV_read hsc]
  split
  · obtain ⟨a, ha⟩ := hw j hj
    obtain ⟨b, hb⟩ := hw (j + 1) (by omega)
    rw [ha, hb, fma2E_fin (x0 := a) (x1 := b) valFloat_float valFloat_float
      (by rw [hs]; exact hsc) (by rw [hs]; exact hsc) valFloat_float
      valFloat_float, okVal, rd32_float]
    rfl
  · obtain ⟨a, ha⟩ := hw (j - 1) (by omega)
    obtain ⟨b, hb⟩ := hw j hj
    rw [ha, hb, fma2E_fin (x0 := a) (x1 := b) valFloat_float valFloat_float
      (by rw [hs]; exact hsc) (by rw [hs]; exact hsc) valFloat_float
      valFloat_float, okVal, rd32_float]
    rfl

/-- The probability of a column of payload words, with a maximum that is a number. -/
theorem pV_read (hsc : ScaleOk L) (x : ℝ) {w : Nat → Value} (hw : WordsF32 w)
    {j : Nat} (hj : j < 128) :
    pV L (.float .f32 x) w j =
      .float .f32 (Real.rpow 2 (rd32 (w j) * sc L + negM L x)) := by
  unfold pV
  rw [argV_read hsc x hw hj]
  split
  · rw [rd32_float]; rfl
  · rw [ex2E_fin valFloat_float]; rfl

/-- **A first tile's probability** is `p0` on payload words and a maximum that is a number. -/
theorem p0V_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) {j : Nat} (hj : j < 128) : p0V L d j = .float .f32 (p0 L d j) := by
  have hsel : mSel d.m = .float .f32 x := by rw [hm]; exact mSel_read valFloat_float
  rw [p0V, hsel, pV_read hsc x hw hj, p0, D.s, half_eq hw hj, D.mR, hm, rd32_float]

theorem split_pair (a b : Value) : splitValue 64 (.pair a b) = (a, b) := rfl

/-- The pair of two numbers. -/
theorem join_float (a b : ℝ) :
    joinValue (.float .f32 a) (.float .f32 b) = .pair (.float .f32 a) (.float .f32 b) := rfl

/-- A packed sum of pairs of numbers. -/
theorem add2V_float (x0 x1 y0 y1 : ℝ) :
    add2V (.pair (.float .f32 x0) (.float .f32 x1)) (.pair (.float .f32 y0) (.float .f32 y1)) =
      .pair (.float .f32 (x0 + y0)) (.float .f32 (x1 + y1)) := by
  rw [add2V, add2E_fin valFloat_float valFloat_float valFloat_float valFloat_float]
  rfl

/-- **The first tile's row sum** is `lsum0` on payload words and a maximum that is a number. -/
theorem lsum0V_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) : lsum0V L d = .float .f32 (lsum0 L d) := by
  have hp : ∀ j < 128, p0V L d j = .float .f32 (p0 L d j) := fun j hj => p0V_read hsc hm hw hj
  unfold lsum0V sum0PairV
  simp (disch := decide) only [hp, join_float, add2V_float, split_pair]
  rw [floatE_add_fin valFloat_float valFloat_float]
  rfl


/-- The first packed sum of a loop tile's row sum, from the pair `{l · α, 0}`. -/
theorem add2V_float0 (x0 y0 y1 : ℝ) :
    add2V (.pair (.float .f32 x0) (.bits 32 (BitVec.ofNat 64 0)))
      (.pair (.float .f32 y0) (.float .f32 y1)) =
      .pair (.float .f32 (x0 + y0)) (.float .f32 (0 + y1)) := by
  rw [add2V, add2E_fin (va := .pair (.float .f32 x0) (.bits 32 (BitVec.ofNat 64 0)))
    (vb := .pair (.float .f32 y0) (.float .f32 y1)) valFloat_float valFloat_zero valFloat_float
    valFloat_float]
  rfl

/-- The scaled distance of a reference maximum that is a number from a loop tile's maximum. -/
theorem gapV_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) : gapV L d.m d.w = .float .f32 (gap L d) := by
  have hmx := mxV_read (m := d.m) (x := x) (by rw [hm]; exact valFloat_float) (half_read' hw)
  unfold gapV gap
  rw [hmx, mSel_read valFloat_float, hm, subE_fin valFloat_float valFloat_float, okVal,
    mulE_fin (hsc) valFloat_float, okVal, D.mR, hm, rd32_float]

theorem keepV_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) : keepV L d.m d.w = decide (gap L d ≥ -8) := by
  unfold keepV
  rw [gapV_read hsc hm hw, setpE_fin (cmp := .ge) (.inl rfl) valFloat_float neg8]
  simp only [okPred, Assumption.erealCompare, ge_iff_le, EReal.coe_le_coe_iff]

/-- **A loop tile's new reference maximum** is `mN`. -/
theorem mNV_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) : mNV L d = .float .f32 (mN L d) := by
  have hmx := mxV_read (m := d.m) (x := x) (by rw [hm]; exact valFloat_float) (half_read' hw)
  unfold mNV mN
  rw [keepV_read hsc hm hw]
  by_cases hg : gap L d ≥ -8
  · simp only [hg, decide_true, ↓reduceIte, D.mR, hm, rd32_float]
  · have hmx' : mxV (.float .f32 x) d.w = .float .f32 (mx x d.s) := by rw [← hm]; exact hmx
    simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte, D.mR, hm, rd32_float, hmx']

/-- **A loop tile's exponent maximum** is `mN`. -/
theorem mExpV_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) : mExpV L d = .float .f32 (mN L d) := by
  have hmx := mxV_read (m := d.m) (x := x) (by rw [hm]; exact valFloat_float) (half_read' hw)
  unfold mExpV mN
  rw [keepV_read hsc hm hw]
  by_cases hg : gap L d ≥ -8
  · simp only [hg, decide_true, ↓reduceIte, D.mR, hm, rd32_float]
  · have hmx' : mxV (.float .f32 x) d.w = .float .f32 (mx x d.s) := by rw [← hm]; exact hmx
    simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte, D.mR, hm, rd32_float, hmx']
    exact mSel_read valFloat_float

/-- **A loop tile's rescale factor** reads as `alpha`. -/
theorem alphaV_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) : valFloat .f32 (alphaV L d) = .ok (alpha L d) := by
  unfold alphaV alpha
  rw [keepV_read hsc hm hw]
  by_cases hg : gap L d ≥ -8
  · simp only [hg, decide_true, ↓reduceIte]
    exact valFloat_one
  · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [gapV_read hsc hm hw, ex2E_fin valFloat_float]
    exact valFloat_float

/-- **A loop tile's probability** is `p1`. -/
theorem p1V_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) {j : Nat} (hj : j < 128) : p1V L d j = .float .f32 (p1 L d j) := by
  rw [p1V, mExpV_read hsc hm hw, pV_read hsc _ hw hj, p1, D.s, half_eq hw hj]

/-- **A loop tile's row sum** is `lsum1` on payload words, a reference maximum and a row sum
that are numbers. -/
theorem lsum1V_read (hsc : ScaleOk L) {d : D} {x y : ℝ} (hm : d.m = .float .f32 x)
    (hl : d.l = .float .f32 y) (hw : WordsF32 d.w) : lsum1V L d = .float .f32 (lsum1 L d) := by
  have hp : ∀ j < 128, p1V L d j = .float .f32 (p1 L d j) := fun j hj => p1V_read hsc hm hw hj
  have hla : okVal (.bits 32 0) (mulE false d.l (alphaV L d)) = .float .f32 (y * alpha L d) := by
    rw [hl, mulE_fin valFloat_float (alphaV_read hsc hm hw)]; rfl
  have hj0 : joinValue (.float .f32 (y * alpha L d)) (.bits 32 (BitVec.ofNat 64 0)) =
      .pair (.float .f32 (y * alpha L d)) (.bits 32 (BitVec.ofNat 64 0)) := rfl
  unfold lsum1V sum1PairV
  rw [hla, hj0]
  simp (disch := decide) only [hp, join_float, add2V_float0, add2V_float, split_pair]
  rw [floatE_add_fin valFloat_float valFloat_float, lsum1, D.lR, hl, rd32_float]
  rfl

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from SoftmaxCounts =====
/-! # The run invariant of a softmax thread

`Counts` is the one run invariant of the softmax role: the exact number of each of its
synchronizing events in the thread's trace before the event of a state, as formulas in the
item `i`, the trip `t` and the site, with `n` the number of key-value tiles (`trips`), `st` the
stage and `k` the warp's index in it:

* successful polls of the statistics barrier (`+240 + 8 st`): `n + 1` per item, `(n + 1) i +
  statsPos`, and one more at the tail;
* successful polls of the score barrier (`+128 + 8 st`): `n` per item, `n i + sPos`;
* arrivals on the leader's P-ready barrier (`+144 + 8 st`): `n i + pPos`; on the leader's
  second P-ready barrier (`+160 + 8 st`): `n i + p2Pos` when every election of the trace
  returned this lane (`ElectLead`), none when none did (`ElectNonLead`);
* `bar.arrive k + 3 + 4 st, 64`: `n + 1` per item, `(n + 1) i + genPos`; before each, one more
  successful statistics poll than arrivals (the credit of the correction warp: `genPos + 1 =
  statsPos` at the `gen` sites);
* the start barrier `bar.sync 2, 416` once, the end barrier `bar.arrive 2, 416` once, last;
* Tensor Memory: per tile four loads of the stage's score columns (`tmem 0 … tmem 128`), four
  stores of its probability columns (`tmem 64 … tmem 128`) and two `tcgen05.wait::st`;
* the writes of the statistics word (`+332 + 4 tid`): `n` per item (`α` per loop trip, `l`);
* the warp barriers (`bar.warp.sync`): one per tile, after its P-ready arrival;
* the elections: one per tile, after its warp barrier, and the prologue's fourteen in warp 0;
* all warp-collective `tcgen05` events: per tile the four loads, their four implicit waits, the
  four stores and the two `wait::st`;
* the successful polls at each poll site (its rounds, `roundOf`);
* the words of the state: the values the current tile's loads returned (`words`);
* the reference maximum and the row sum: the recurrence of the loaded scores (`refs`).

The step of the rounds also uses the event's position, the site's (`counts_step`'s `hpc`).

The shape of each site's event (`Ev`: its kind and object) is all the invariant's step needs;
it is a fact of the site machine's step (`Fires` at the site). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-! ### Positions inside an item -/

/-- Sites of the first tile after its score poll. -/
@[expose] def Site.tile0Ld : Site → Bool
  | .statsW 0 | .sW false => false
  | s => s.tile0

/-- Successful statistics polls in the current item before the site's event (at a site of an
item). -/
@[expose] def statsPos (d : D) : Nat :=
  match d.site with
  | .statsW 0 => 0
  | s => if s.tile0 then 1 else 2 + d.t

/-- Successful score polls in the current item before the site's event. -/
@[expose] def sPos (d : D) : Nat :=
  match d.site with
  | .sW true => 1 + d.t
  | .lSt | .gen 2 => 1 + d.t
  | s => if s.tile0Ld then 1 else if s.inTrip then 2 + d.t else 0

/-- Whether the site follows the tile's P-ready arrival (`+144`). -/
@[expose] def Site.afterP : Site → Bool
  | .pst _ 3 | .pwait _ 1 | .warpBar _ | .el _ | .p2Arr _ | .statsW 1 | .statsW 2 => true
  | _ => false

/-- Whether the site follows the tile's elected arrival (`+160`). -/
@[expose] def Site.afterP2 : Site → Bool
  | .statsW 1 | .statsW 2 => true
  | _ => false

/-- Whether the site follows the tile's named-barrier arrival. -/
@[expose] def Site.afterGen : Site → Bool
  | .ld _ _ | .ldW _ _ | .statsW 0 | .sW _ | .alphaSt | .gen _ => false
  | s => s.tile0 || s.inTrip

/-- The tile index of the site inside the item: the first tile `0`, loop trip `t` is `t + 1`;
the item's end counts its `n = t + 1` tiles. -/
@[expose] def tileNo (d : D) : Nat := if d.site.tile0 then 0 else d.t + 1

/-- Arrivals on the leader's P-ready barrier in the current item. -/
@[expose] def pPos (d : D) : Nat :=
  if d.site.tile0 || d.site.inTrip || d.site = .lSt || d.site = .gen 2 then
    tileNo d + (if d.site.afterP then 1 else 0)
  else 0

/-- Elected arrivals on the leader's second P-ready barrier in the current item. -/
@[expose] def p2Pos (d : D) : Nat :=
  if d.site.tile0 || d.site.inTrip || d.site = .lSt || d.site = .gen 2 then
    tileNo d + (if d.site.afterP2 then 1 else 0)
  else 0

/-- Named-barrier arrivals in the current item. -/
@[expose] def genPos (d : D) : Nat :=
  if d.site.tile0 || d.site.inTrip || d.site = .lSt || d.site = .gen 2 then
    tileNo d + (if d.site.afterGen then 1 else 0)
  else 0

/-- Score loads in the current item. -/
@[expose] def ldPos (d : D) : Nat :=
  if d.site.tile0 || d.site.inTrip || d.site = .lSt || d.site = .gen 2 then
    4 * tileNo d + match d.site with
      | .statsW 0 | .sW _ => 0
      | .ld _ c => c.val
      | .ldW _ c => c.val + 1
      | .lSt | .gen 2 => 0
      | _ => 4
  else 0

/-- Probability stores in the current item. -/
@[expose] def stPos (d : D) : Nat :=
  if d.site.tile0 || d.site.inTrip || d.site = .lSt || d.site = .gen 2 then
    4 * tileNo d + match d.site with
      | .pst _ c => c.val
      | .pwait _ 0 | .pArr _ => 3
      | .pwait _ 1 | .warpBar _ | .el _ | .p2Arr _ | .statsW 1 | .statsW 2 => 4
      | _ => 0
  else 0

/-- `tcgen05.wait::st` in the current item. -/
@[expose] def waitPos (d : D) : Nat :=
  if d.site.tile0 || d.site.inTrip || d.site = .lSt || d.site = .gen 2 then
    2 * tileNo d + match d.site with
      | .pArr _ | .pst _ 3 | .pwait _ 1 => 1
      | .warpBar _ | .el _ | .p2Arr _ | .statsW 1 | .statsW 2 => 2
      | _ => 0
  else 0

/-- Implicit `tcgen05.wait::ld` in the current item. -/
@[expose] def wlPos (d : D) : Nat :=
  if d.site.tile0 || d.site.inTrip || d.site = .lSt || d.site = .gen 2 then
    4 * tileNo d + match d.site with
      | .statsW 0 | .sW _ => 0
      | .ld _ c => c.val
      | .ldW _ c => c.val
      | .lSt | .gen 2 => 0
      | _ => 4
  else 0

/-- Warp-collective `tcgen05` events (loads, their waits, stores, `wait::st`) in the current
item: fourteen per tile. -/
@[expose] def tcPos (d : D) : Nat := ldPos d + wlPos d + stPos d + waitPos d

/-- Whether the site follows a loop trip's store of `α`. -/
@[expose] def Site.afterAlpha : Site → Bool
  | .gen 1 | .pst true _ | .pwait true _ | .pArr true | .warpBar true | .el true | .p2Arr true
  | .statsW 2 | .gen 2 => true
  | _ => false

/-- Writes of the statistics word in the current item. -/
@[expose] def wrPos (d : D) : Nat :=
  if d.site.inTrip || d.site = .lSt || d.site = .gen 2 then
    d.t + (if d.site.afterAlpha then 1 else 0)
  else 0

/-- Whether the site follows the tile's warp barrier. -/
@[expose] def Site.afterWB : Site → Bool
  | .el _ | .p2Arr _ | .statsW 1 | .statsW 2 => true
  | _ => false

/-- Warp barriers in the current item. -/
@[expose] def wbPos (d : D) : Nat :=
  if d.site.tile0 || d.site.inTrip || d.site = .lSt || d.site = .gen 2 then
    tileNo d + (if d.site.afterWB then 1 else 0)
  else 0

/-- An election. -/
@[expose] def isElectE (e : Event) : Bool :=
  match e.kind with
  | .elect .. => true
  | _ => false

/-- Whether the site follows the tile's election. -/
@[expose] def Site.afterEl : Site → Bool
  | .p2Arr _ | .statsW 1 | .statsW 2 => true
  | _ => false

/-- Elections in the current item. -/
@[expose] def elPos (d : D) : Nat :=
  if d.site.tile0 || d.site.inTrip || d.site = .lSt || d.site = .gen 2 then
    tileNo d + (if d.site.afterEl then 1 else 0)
  else 0

/-- The start barrier is passed after `bar0`, the end barrier at the exit. -/
@[expose] def bar2Sync (d : D) : Nat :=
  match d.site with
  | .setMaxReg | .bar0 => 0
  | _ => 1

@[expose] def bar2Arrive (d : D) : Nat :=
  match d.site with
  | .exit => 1
  | _ => 0

/-- The statistics polls after the items (the tail's). -/
@[expose] def tailPos (d : D) : Nat :=
  match d.site with
  | .barEnd | .exit => 1
  | _ => 0

/-- The poll sites. -/
@[expose] def Site.isPoll : Site → Bool
  | .statsW _ | .sW _ => true
  | _ => false

/-- Whether the site follows the trip's S-full poll (inside a loop trip). -/
@[expose] def Site.afterS1 : Site → Bool
  | .sW true => false
  | s => s.inTrip

/-- The successful polls at poll site `s` before the state's event (its rounds): one poll of
`statsW 0`, `statsW 1` and `sW false` per item, one of `statsW 2` and `sW true` per loop trip,
one of `statsW 3` at the tail. -/
@[expose] def roundOf (L : Launch) (d : D) : Site → Nat
  | .statsW 0 => d.i + (if d.site.inItem && d.site != .statsW 0 then 1 else 0)
  | .statsW 1 => d.i + (if d.site.inItem && !d.site.tile0 then 1 else 0)
  | .statsW 2 => (trips L - 1) * d.i +
      (if d.site.inTrip || d.site == .lSt || d.site == .gen 2 then d.t else 0)
  | .statsW 3 => tailPos d
  | .sW false => d.i +
      (if d.site.inItem && d.site != .statsW 0 && d.site != .sW false then 1 else 0)
  | .sW true => (trips L - 1) * d.i +
      (if d.site.inTrip || d.site == .lSt || d.site == .gen 2 then
        d.t + (if d.site.afterS1 then 1 else 0) else 0)
  | _ => 0

/-- The 32-column chunks of the current tile the thread has loaded before the site's event. -/
@[expose] def chunks (d : D) : Nat :=
  match d.site with
  | .ld _ c => c.val
  | .ldW _ c => c.val + 1
  | .alphaSt | .gen 0 | .gen 1 | .pst _ _ | .pwait _ _ | .pArr _ | .warpBar _ | .el _
  | .p2Arr _ | .statsW 1 | .statsW 2 => 4
  | _ => 0

/-- The sites of the first tile after its row maximum, where the words are the selected
halves. -/
@[expose] def Site.halved : Site → Bool
  | .gen 0 | .pst false _ | .pwait false _ | .pArr false | .warpBar false | .el false
  | .p2Arr false | .statsW 1 => true
  | _ => false

/-- The `o`-th load of the stage's score columns among `es`, of chunk `c`, returned `vals`. -/
@[expose]
def LoadOrd (L : Launch) (g : Nat) (es : List Event) (o c : Nat) (vals : List Value) : Prop :=
  ∃ k pc, es[k]? = some ⟨pc, .tc (.ld (tmem L g (32 * c)) vals .s32x32b)⟩ ∧
    (es.take k).countP (tcLdAt (tmem L g 0) (tmem L g 128)) = o

/-! ### The invariant -/

/-- The run invariant of a softmax thread with trace prefix `es` before the event of state
`d`. -/
structure Counts (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop where
  stats : okPolls (ownLoc L g (240 + 8 * stOf L g)) es =
    (trips L + 1) * d.i + (if d.site.inItem then statsPos d else tailPos d)
  score : okPolls (ownLoc L g (128 + 8 * stOf L g)) es = trips L * d.i + sPos d
  pReady : arrivals (leadLoc L g (144 + 8 * stOf L g)) es = trips L * d.i + pPos d
  pReady2 : ElectLead L g es →
    arrivals (leadLoc L g (160 + 8 * stOf L g)) es = trips L * d.i + p2Pos d
  pReady2Non : ElectNonLead L g es → arrivals (leadLoc L g (160 + 8 * stOf L g)) es = 0
  gen : barEvents (kOf L g + 3 + 4 * stOf L g) 64 .arrive es = (trips L + 1) * d.i + genPos d
  bar2 : barEvents 2 416 .sync es = bar2Sync d ∧ barEvents 2 416 .arrive es = bar2Arrive d
  tcLd : tcLdsIn (tmem L g 0) (tmem L g 128) es = 4 * trips L * d.i + ldPos d
  tcSt : tcStsIn (tmem L g 64) (tmem L g 128) es = 4 * trips L * d.i + stPos d
  waitSt : tcWaitSts es = 2 * trips L * d.i + waitPos d
  word : writesAt (statsWord L g) es = trips L * d.i + wrPos d
  /-- At the elected lane's arrival the trace's last election returned this lane. -/
  lead : ∀ lp, d.site = .p2Arr lp → ¬ ElectNonLead L g es
  /-- The warp barriers: one per tile. -/
  warpBar : es.countP Execution.isWarpBar = trips L * d.i + wbPos d
  /-- The elections: one per tile, after its warp barrier; a thread of warp 0 also made the
  prologue's fourteen. -/
  elects : es.countP isElectE = (if warpOf L g = 0 then 14 else 0) + trips L * d.i + elPos d
  /-- The warp-collective `tcgen05` events: fourteen per tile. -/
  tcColl : es.countP isTcColl = 14 * trips L * d.i + tcPos d
  /-- The rounds of each poll site. -/
  rounds : ∀ s : Site, s.isPoll = true → es.countP (okPollAt s.pc) = roundOf L d s
  /-- The words: the loaded chunks of the current tile are the values the loads of the tile
  returned (`R`), as loaded or, after the first tile's row maximum, their selected halves. -/
  words : ∃ R : Nat → Value,
    (∀ c < chunks d, ∀ j < 32, ∃ vals,
      LoadOrd L g es (4 * (trips L * d.i + tileNo d) + c) c vals ∧
      R (32 * c + j) = vals.getD j (b32 0)) ∧
    ∀ k < 32 * chunks d, d.w k = if d.site.halved then half R k else R k
  /-- The reference maximum and the row sum: when every load returned single-precision
  numbers (and the scale word reads as a number), after the first tile's row maximum the reference
  is the tile's (`refM`), and in a loop trip `t` (and at the item's end) the reference and the row
  sum are those after tile `n i + t`. -/
  refs : LoadsF32 es → ScaleOk L →
    (d.site.halved = true →
      d.m = .float .f32 (refM (sc L) (trips L) (tsc L g es) (trips L * d.i))) ∧
    (d.site.inTrip = true ∨ d.site = .lSt ∨ d.site = .gen 2 →
      d.m = .float .f32 (refM (sc L) (trips L) (tsc L g es) (trips L * d.i + d.t)) ∧
      d.l = .float .f32 (rowL (sc L) (trips L) (tsc L g es) (trips L * d.i + d.t)))

/-- The case analysis of a counting step: every site, its event's shape (`hev`) and the
successor (`hn`), with the successor state substituted. -/
syntax "soft_cases" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| soft_cases) => `(tactic| (
      rcases site with _ | _ | w | lp | ⟨lp, c⟩ | ⟨lp, c⟩ | _ | j | ⟨lp, c⟩ | ⟨lp, c⟩ | lp |
        lp | lp | lp | _ | _ | _
      all_goals (try rcases fin4_cases w with rfl | rfl | rfl | rfl)
      all_goals (try rcases fin3_cases j with rfl | rfl | rfl)
      all_goals (try rcases fin4_cases c with rfl | rfl | rfl | rfl)
      all_goals (try rcases fin2_cases c with rfl | rfl)
      all_goals (try cases lp)
      all_goals simp only [Ev] at hev
      all_goals repeat' (first | (obtain rfl := hev) | (obtain ⟨_, hev⟩ := hev))
      all_goals simp only [next, nextItem, afterStats, afterLoad] at hn
      all_goals repeat' (first | split_ifs at hn | split at hn)
      all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
      all_goals (try simp only [Bool.not_eq_true] at *)
      all_goals (try subst hn)
      all_goals subst_vars))

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from SoftmaxCountsSync =====
/-! # `Counts`: the polls, the P-ready arrivals and the named barriers

A step of the softmax machine adds one successful poll of the statistics (score) barrier
exactly at a successful `statsW` (`sW`) poll, one arrival on the leader's P-ready barrier at
`pArr`, one `bar.arrive` of the stage's named barrier at `gen`, and passes the start and end
barriers at `bar0` and `barEnd`; the position formulas follow the item, the trip and the
site. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {L : Launch} {g : Nat} {d d' : D} {e : Event} {es : List Event}

theorem step_stats (hi : Inv L g d) (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (h : okPolls (ownLoc L g (240 + 8 * stOf L g)) es =
      (trips L + 1) * d.i + (if d.site.inItem then statsPos d else tailPos d)) :
    okPolls (ownLoc L g (240 + 8 * stOf L g)) (es ++ [e]) =
      (trips L + 1) * d'.i + (if d'.site.inItem then statsPos d' else tailPos d') := by
  rw [okPolls_snoc, h]
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, s, m, l⟩ := d
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl
  soft_cases
  all_goals simp [okPoll, sourceWaitSuccess, Site.inItem, Site.tile0, Site.inTrip, statsPos,
    tailPos, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

theorem step_score (hi : Inv L g d) (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (h : okPolls (ownLoc L g (128 + 8 * stOf L g)) es = trips L * d.i + sPos d) :
    okPolls (ownLoc L g (128 + 8 * stOf L g)) (es ++ [e]) = trips L * d'.i + sPos d' := by
  rw [okPolls_snoc, h]
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, s, m, l⟩ := d
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl
  soft_cases
  all_goals simp [okPoll, sourceWaitSuccess, Site.inItem, Site.tile0, Site.tile0Ld, Site.inTrip,
    sPos, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

theorem step_pReady (hi : Inv L g d) (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (h : arrivals (leadLoc L g (144 + 8 * stOf L g)) es = trips L * d.i + pPos d) :
    arrivals (leadLoc L g (144 + 8 * stOf L g)) (es ++ [e]) = trips L * d'.i + pPos d' := by
  rw [arrivals_snoc, h]
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, s, m, l⟩ := d
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl
  soft_cases
  all_goals simp [arrivesOn, sourceArrive, Site.inItem, Site.tile0, Site.inTrip, Site.afterP,
    pPos, tileNo, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

theorem step_gen (hi : Inv L g d) (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (h : barEvents (kOf L g + 3 + 4 * stOf L g) 64 .arrive es = (trips L + 1) * d.i + genPos d) :
    barEvents (kOf L g + 3 + 4 * stOf L g) 64 .arrive (es ++ [e]) =
      (trips L + 1) * d'.i + genPos d' := by
  rw [barEvents, List.countP_append, ← barEvents, h]
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, s, m, l⟩ := d
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl
  soft_cases
  all_goals simp [barIs, Site.inItem, Site.tile0, Site.inTrip, Site.afterGen, genPos, tileNo,
    Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

theorem step_bar2 (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (h : barEvents 2 416 .sync es = bar2Sync d ∧ barEvents 2 416 .arrive es = bar2Arrive d) :
    barEvents 2 416 .sync (es ++ [e]) = bar2Sync d' ∧
      barEvents 2 416 .arrive (es ++ [e]) = bar2Arrive d' := by
  simp only [barEvents, List.countP_append] at h ⊢
  rw [h.1, h.2]
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, s, m, l⟩ := d
  soft_cases
  all_goals simp [barIs, bar2Sync, bar2Arrive]

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from SoftmaxCountsElect =====
/-! # `Counts`: the elected lane's arrivals

The arrivals on the leader's second P-ready barrier (`+160 + 8 st`) are issued by the elected
lane only: when every election of the trace returned this lane they follow the position
formula, when none did there are none; at the elected lane's arrival the last election
returned this lane (`lead`). The warp barrier, before the election, is counted here too
(`warpBar`), and so are the elections (`elects`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {L : Launch} {g : Nat} {d d' : D} {e : Event} {es : List Event}

theorem step_pReady2 (hi : Inv L g d) (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (h : ElectLead L g es →
      arrivals (leadLoc L g (160 + 8 * stOf L g)) es = trips L * d.i + p2Pos d) :
    ElectLead L g (es ++ [e]) →
      arrivals (leadLoc L g (160 + 8 * stOf L g)) (es ++ [e]) = trips L * d'.i + p2Pos d' := by
  intro hL
  have hld : ∀ m inst ld, e.kind = .elect m inst ld → ld = laneOf L g :=
    fun _ _ _ he => ((electLead_snoc_elect he).mp hL).2
  rw [arrivals_snoc, h hL.of_snoc]
  clear h hL
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, s, m, l⟩ := d
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl hld
  soft_cases
  all_goals (try (obtain rfl := hld _ _ _ rfl))
  all_goals (try contradiction)
  all_goals simp [arrivesOn, sourceArrive, Site.inItem, Site.tile0, Site.inTrip,
    Site.afterP2, p2Pos, tileNo, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

theorem step_pReady2Non (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (h : ElectNonLead L g es → arrivals (leadLoc L g (160 + 8 * stOf L g)) es = 0)
    (hl : ∀ lp, d.site = .p2Arr lp → ¬ ElectNonLead L g es) :
    ElectNonLead L g (es ++ [e]) →
      arrivals (leadLoc L g (160 + 8 * stOf L g)) (es ++ [e]) = 0 := by
  intro hN
  have hN0 := hN.of_snoc
  rw [arrivals_snoc, h hN0]
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, s, m, l⟩ := d
  simp only at hl
  soft_cases
  all_goals first
    | exact absurd hN0 (hl _ rfl)
    | simp [arrivesOn, sourceArrive]

theorem step_lead (hev : Ev L g d e) (hn : next L g d e = some (some d')) :
    ∀ lp, d'.site = .p2Arr lp → ¬ ElectNonLead L g (es ++ [e]) := by
  intro lp' hs' hN
  have hne : ∀ m inst ld, e.kind = .elect m inst ld → ld ≠ laneOf L g :=
    fun _ _ _ he => ((electNonLead_snoc_elect he).mp hN).2
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, s, m, l⟩ := d
  simp only at hne
  clear hN
  soft_cases
  all_goals (try (exact hne _ _ _ rfl rfl))
  all_goals simp at hs'

theorem counts_step_warpBar (hi : Inv L g d) (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (h : es.countP Execution.isWarpBar = trips L * d.i + wbPos d) :
    (es ++ [e]).countP Execution.isWarpBar = trips L * d'.i + wbPos d' := by
  rw [List.countP_append, h]
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, s, m, l⟩ := d
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl
  soft_cases
  all_goals simp [Execution.isWarpBar, Site.inItem, Site.tile0, Site.inTrip, Site.afterWB, wbPos,
    tileNo, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

theorem counts_step_elects (hi : Inv L g d) (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (h : es.countP isElectE = (if warpOf L g = 0 then 14 else 0) + trips L * d.i + elPos d) :
    (es ++ [e]).countP isElectE =
      (if warpOf L g = 0 then 14 else 0) + trips L * d'.i + elPos d' := by
  rw [List.countP_append, h]
  generalize (if warpOf L g = 0 then 14 else 0) = w0
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, s, m, l⟩ := d
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl
  soft_cases
  all_goals simp [isElectE, Site.inItem, Site.tile0, Site.inTrip, Site.afterEl, elPos,
    tileNo, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from SoftmaxCountsTc =====
/-! # `Counts`: Tensor Memory and the statistics word

A step of the softmax machine adds one load of the stage's score columns exactly at `ld`, one
store of its probability columns at `pst`, one `tcgen05.wait::st` at `pwait`, and one write of
the statistics word at `alphaSt` and `lSt`; with the implicit waits, fourteen warp-collective
`tcgen05` events per tile. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {L : Launch} {g : Nat} {d d' : D} {e : Event} {es : List Event} (hi : Inv L g d)
    (hev : Ev L g d e) (hn : next L g d e = some (some d'))
include hi hev hn

theorem step_tcLd (h : tcLdsIn (tmem L g 0) (tmem L g 128) es = 4 * trips L * d.i + ldPos d) :
    tcLdsIn (tmem L g 0) (tmem L g 128) (es ++ [e]) = 4 * trips L * d'.i + ldPos d' := by
  rw [tcLdsIn, List.countP_append, ← tcLdsIn, h]
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, s, m, l⟩ := d
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl
  soft_cases
  all_goals simp [tcLdAt, Site.inItem, Site.tile0, Site.inTrip, ldPos, tileNo,
    Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

theorem step_tcSt (h : tcStsIn (tmem L g 64) (tmem L g 128) es = 4 * trips L * d.i + stPos d) :
    tcStsIn (tmem L g 64) (tmem L g 128) (es ++ [e]) = 4 * trips L * d'.i + stPos d' := by
  rw [tcStsIn, List.countP_append, ← tcStsIn, h]
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, s, m, l⟩ := d
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl
  soft_cases
  all_goals simp [tcStAt, Site.inItem, Site.tile0, Site.inTrip, stPos, tileNo,
    Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

theorem step_waitSt (h : tcWaitSts es = 2 * trips L * d.i + waitPos d) :
    tcWaitSts (es ++ [e]) = 2 * trips L * d'.i + waitPos d' := by
  rw [tcWaitSts, List.countP_append, ← tcWaitSts, h]
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, s, m, l⟩ := d
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl
  soft_cases
  all_goals simp [isWaitSt, Site.inItem, Site.tile0, Site.inTrip, waitPos, tileNo,
    Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

theorem counts_step_word (h : writesAt (statsWord L g) es = trips L * d.i + wrPos d) :
    writesAt (statsWord L g) (es ++ [e]) = trips L * d'.i + wrPos d' := by
  rw [writesAt, List.countP_append, ← writesAt, h]
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, s, m, l⟩ := d
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl
  soft_cases
  all_goals simp [writeAt, Site.inItem, Site.tile0, Site.inTrip, Site.afterAlpha, wrPos,
    Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

theorem counts_step_tcColl (h : es.countP isTcColl = 14 * trips L * d.i + tcPos d) :
    (es ++ [e]).countP isTcColl = 14 * trips L * d'.i + tcPos d' := by
  rw [List.countP_append, h]
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, s, m, l⟩ := d
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl
  soft_cases
  all_goals simp [isTcColl, Site.inItem, Site.tile0, Site.inTrip, tcPos, ldPos, wlPos, stPos,
    waitPos, tileNo, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from SoftmaxCountsRounds =====
/-! # `Counts`: the completed poll rounds

A step of the softmax machine adds one successful poll at poll site `s` exactly when it leaves
`s` with `ok = true`, and `roundOf L d s` moves by one there (`counts_step_rounds`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Poll sites have distinct program counters from every other site. -/
theorem pc_poll (s0 s : Site) (hs : s.isPoll = true) (h : s0.pc = s.pc) : s0 = s := by
  rcases s with _ | _ | sw | slp | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals simp only [Site.isPoll, Bool.false_eq_true] at hs
  all_goals (try rcases fin4_cases sw with rfl | rfl | rfl | rfl)
  all_goals (try cases slp)
  all_goals
    rcases s0 with _ | _ | sw0 | slp0 | ⟨lp0, c0⟩ | ⟨lp0, c0⟩ | _ | j0 | ⟨lp0, c0⟩ | ⟨lp0, h0⟩ |
      lp0 | lp0 | lp0 | lp0 | _ | _ | _
    all_goals (try rcases fin4_cases sw0 with rfl | rfl | rfl | rfl)
    all_goals (try cases slp0)
    all_goals (try cases lp0)
    all_goals (try rcases fin4_cases c0 with rfl | rfl | rfl | rfl)
    all_goals (try rcases fin3_cases j0 with rfl | rfl | rfl)
    all_goals (try rcases fin2_cases h0 with rfl | rfl)
    all_goals first | rfl | (simp only [Site.pc] at h; exact absurd h (by decide))

/-- At a poll site `s`, `okPollAt s.pc e` matches `e` iff the step is at `s` and succeeds. -/
private theorem okPollAt_site {d : D} {e : Event} {s : Site} (hs : s.isPoll = true)
    (hpc : e.pc = d.site.pc) :
    okPollAt s.pc e = (decide (d.site = s) && okPollAt d.site.pc e) := by
  rcases e with ⟨epc, ek⟩
  simp only at hpc
  subst hpc
  by_cases h : d.site = s
  · subst h; simp
  · have hne : d.site.pc ≠ s.pc := fun h' => h (pc_poll _ _ hs h')
    cases ek <;> simp [okPollAt, h]
    all_goals split <;> simp_all

private theorem counts_step_rounds_s0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hi : Inv L g d) (hev : Ev L g d e) (hpc : e.pc = d.site.pc)
    (hn : next L g d e = some (some d'))
    (h : es.countP (okPollAt (Site.statsW 0).pc) = roundOf L d (.statsW 0)) :
    (es ++ [e]).countP (okPollAt (Site.statsW 0).pc) = roundOf L d' (.statsW 0) := by
  rw [List.countP_append, h, List.countP_singleton, okPollAt_site (s := .statsW 0) rfl hpc]
  clear h; rcases e with ⟨epc, ek⟩; obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at hpc; subst hpc
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl ⊢
  soft_cases
  all_goals simp [okPollAt, roundOf, Site.inItem, Site.tile0, Site.inTrip, Site.afterS1,
    tailPos, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

private theorem counts_step_rounds_s1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hi : Inv L g d) (hev : Ev L g d e) (hpc : e.pc = d.site.pc)
    (hn : next L g d e = some (some d'))
    (h : es.countP (okPollAt (Site.statsW 1).pc) = roundOf L d (.statsW 1)) :
    (es ++ [e]).countP (okPollAt (Site.statsW 1).pc) = roundOf L d' (.statsW 1) := by
  rw [List.countP_append, h, List.countP_singleton, okPollAt_site (s := .statsW 1) rfl hpc]
  clear h; rcases e with ⟨epc, ek⟩; obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at hpc; subst hpc
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl ⊢
  soft_cases
  all_goals simp [okPollAt, roundOf, Site.inItem, Site.tile0, Site.inTrip, Site.afterS1,
    tailPos, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

private theorem counts_step_rounds_s2 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hi : Inv L g d) (hev : Ev L g d e) (hpc : e.pc = d.site.pc)
    (hn : next L g d e = some (some d'))
    (h : es.countP (okPollAt (Site.statsW 2).pc) = roundOf L d (.statsW 2)) :
    (es ++ [e]).countP (okPollAt (Site.statsW 2).pc) = roundOf L d' (.statsW 2) := by
  rw [List.countP_append, h, List.countP_singleton, okPollAt_site (s := .statsW 2) rfl hpc]
  clear h; rcases e with ⟨epc, ek⟩; obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at hpc; subst hpc
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl ⊢
  soft_cases
  all_goals simp [okPollAt, roundOf, Site.inItem, Site.tile0, Site.inTrip, Site.afterS1,
    tailPos, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

private theorem counts_step_rounds_s3 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hi : Inv L g d) (hev : Ev L g d e) (hpc : e.pc = d.site.pc)
    (hn : next L g d e = some (some d'))
    (h : es.countP (okPollAt (Site.statsW 3).pc) = roundOf L d (.statsW 3)) :
    (es ++ [e]).countP (okPollAt (Site.statsW 3).pc) = roundOf L d' (.statsW 3) := by
  rw [List.countP_append, h, List.countP_singleton, okPollAt_site (s := .statsW 3) rfl hpc]
  clear h; rcases e with ⟨epc, ek⟩; obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at hpc; subst hpc
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl ⊢
  soft_cases
  all_goals simp [okPollAt, roundOf, Site.inItem, Site.tile0, Site.inTrip, Site.afterS1,
    tailPos, Nat.mul_add] at htr hla ht0 hit hst htl ⊢

private theorem counts_step_rounds_w0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hi : Inv L g d) (hev : Ev L g d e) (hpc : e.pc = d.site.pc)
    (hn : next L g d e = some (some d'))
    (h : es.countP (okPollAt (Site.sW false).pc) = roundOf L d (.sW false)) :
    (es ++ [e]).countP (okPollAt (Site.sW false).pc) = roundOf L d' (.sW false) := by
  rw [List.countP_append, h, List.countP_singleton, okPollAt_site (s := .sW false) rfl hpc]
  clear h; rcases e with ⟨epc, ek⟩; obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at hpc; subst hpc
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl ⊢
  soft_cases
  all_goals simp [okPollAt, roundOf, Site.inItem, Site.tile0, Site.inTrip, Site.afterS1,
    tailPos, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

private theorem counts_step_rounds_w1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hi : Inv L g d) (hev : Ev L g d e) (hpc : e.pc = d.site.pc)
    (hn : next L g d e = some (some d'))
    (h : es.countP (okPollAt (Site.sW true).pc) = roundOf L d (.sW true)) :
    (es ++ [e]).countP (okPollAt (Site.sW true).pc) = roundOf L d' (.sW true) := by
  rw [List.countP_append, h, List.countP_singleton, okPollAt_site (s := .sW true) rfl hpc]
  clear h; rcases e with ⟨epc, ek⟩; obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at hpc; subst hpc
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl ⊢
  soft_cases
  all_goals simp [okPollAt, roundOf, Site.inItem, Site.tile0, Site.inTrip, Site.afterS1,
    tailPos, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

theorem counts_step_rounds {L : Launch} {g : Nat} {d d' : D} {e : Event} {es : List Event}
    (hi : Inv L g d) (hev : Ev L g d e) (hpc : e.pc = d.site.pc)
    (hn : next L g d e = some (some d'))
    (h : ∀ s : Site, s.isPoll = true → es.countP (okPollAt s.pc) = roundOf L d s) :
    ∀ s : Site, s.isPoll = true → (es ++ [e]).countP (okPollAt s.pc) = roundOf L d' s := by
  intro s hs
  rcases s with _ | _ | sw | slp | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals simp only [Site.isPoll, Bool.false_eq_true] at hs
  · rcases fin4_cases sw with rfl | rfl | rfl | rfl
    · exact counts_step_rounds_s0 hi hev hpc hn (h _ rfl)
    · exact counts_step_rounds_s1 hi hev hpc hn (h _ rfl)
    · exact counts_step_rounds_s2 hi hev hpc hn (h _ rfl)
    · exact counts_step_rounds_s3 hi hev hpc hn (h _ rfl)
  · cases slp
    · exact counts_step_rounds_w0 hi hev hpc hn (h _ rfl)
    · exact counts_step_rounds_w1 hi hev hpc hn (h _ rfl)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from SoftmaxCountsWords =====
/-! # `Counts`: the words of a state

A step of the softmax machine is one of (`step_class`): a load of chunk `c` (the words of chunk
`c` become the load's values), the first tile's row maximum (the words become their selected
halves), a step to a state with no loaded chunk, or a step that keeps the words, the chunks, the
halving, the item and the tile. Each keeps `Counts.words` (`counts_step_words`): a load is the
thread's load of ordinal `4 (n i + T) + c` by its load count (`Counts.tcLd`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The classes of a step. -/
theorem step_class {L : Launch} {g : Nat} {d d' : D} {e : Event} (hi : Inv L g d)
    (hev : Ev L g d e) (hn : next L g d e = some (some d')) :
    (∃ lp c vals, d.site = .ld lp c ∧ e.kind = .tc (.ld (tmem L g (32 * c.val)) vals .s32x32b) ∧
      d'.site = .ldW lp c ∧ d'.w = loadW d.w c.val vals ∧ d'.i = d.i ∧ d'.t = d.t) ∨
    (d.site = .ldW false 3 ∧ d'.site = .gen 0 ∧ d'.w = half d.w ∧ d'.i = d.i ∧ d'.t = d.t) ∨
    chunks d' = 0 ∨
    (d'.w = d.w ∧ chunks d' = chunks d ∧ d'.site.halved = d.site.halved ∧ d'.i = d.i ∧
      tileNo d' = tileNo d) := by
  obtain ⟨site, i, t, s, m, l⟩ := d
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  rcases e with ⟨epc, ek⟩
  simp only at htr hla ht0 hit hst htl
  soft_cases
  all_goals first
    | exact .inl ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | exact .inr (.inl ⟨by trivial, rfl, rfl, rfl, rfl⟩)
    | exact .inr (.inr (.inl rfl))
    | exact .inr (.inr (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))

/-- A load of a prefix is a load of a longer trace. -/
theorem LoadOrd.snoc {L : Launch} {g : Nat} {es : List Event} {e : Event} {o c : Nat}
    {vals : List Value} (h : LoadOrd L g es o c vals) : LoadOrd L g (es ++ [e]) o c vals := by
  obtain ⟨k, pc, hk, ho⟩ := h
  have hlt : k < es.length := (List.getElem?_eq_some_iff.mp hk).1
  refine ⟨k, pc, ?_, ?_⟩
  · rw [List.getElem?_append_left hlt]; exact hk
  · rw [List.take_append_of_le_length (by omega)]; exact ho

/-- The selected halves depend on the words of their pair only. -/
theorem half_congr {w w' : Nat → Value} (h : ∀ j < 128, w j = w' j) {k : Nat} (hk : k < 128) :
    half w k = half w' k := by
  unfold half
  split
  · rw [h k hk, h (k + 1) (by omega)]
  · rw [h (k - 1) (by omega), h k hk]

/-- The loads of the tile before a load site. -/
theorem ldPos_ld {d : D} {lp : Bool} {c : Fin 4} (hs : d.site = .ld lp c) :
    ldPos d = 4 * tileNo d + c.val := by
  obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at hs
  subst hs
  cases lp <;> simp [ldPos, Site.tile0, Site.inTrip]

/-- **`Counts.words` is kept by every step.** -/
theorem counts_step_words {L : Launch} {g : Nat} {d d' : D} {e : Event} {es : List Event}
    (hi : Inv L g d) (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (hld : tcLdsIn (tmem L g 0) (tmem L g 128) es = 4 * trips L * d.i + ldPos d)
    (h : ∃ R : Nat → Value,
      (∀ c < chunks d, ∀ j < 32, ∃ vals,
        LoadOrd L g es (4 * (trips L * d.i + tileNo d) + c) c vals ∧
        R (32 * c + j) = vals.getD j (b32 0)) ∧
      ∀ k < 32 * chunks d, d.w k = if d.site.halved then half R k else R k) :
    ∃ R : Nat → Value,
      (∀ c < chunks d', ∀ j < 32, ∃ vals,
        LoadOrd L g (es ++ [e]) (4 * (trips L * d'.i + tileNo d') + c) c vals ∧
        R (32 * c + j) = vals.getD j (b32 0)) ∧
      ∀ k < 32 * chunks d', d'.w k = if d'.site.halved then half R k else R k := by
  obtain ⟨R, hR, hw⟩ := h
  rcases step_class hi hev hn with ⟨lp, c, vals, hs, hk, hs', hw', hi', ht'⟩ |
    ⟨hs, hs', hw', hi', ht'⟩ | h0 | ⟨hw', hc', hh', hi', hT'⟩
  · -- a load of chunk `c`
    have hT : tileNo d' = tileNo d := by
      simp only [tileNo, hs, hs', ht']
      cases lp <;> rfl
    have hc : chunks d = c.val := by simp [chunks, hs]
    have hc' : chunks d' = c.val + 1 := by simp [chunks, hs']
    have hh : d.site.halved = false := by rw [hs]; rfl
    have hh' : d'.site.halved = false := by rw [hs']; rfl
    refine ⟨fun k => if k / 32 = c.val then vals.getD (k % 32) (b32 0) else R k, ?_, ?_⟩
    · intro c' hc'' j hj
      rw [hc'] at hc''
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc'') with hlt | heq
      · obtain ⟨vs, ho, hr⟩ := hR c' (by omega) j hj
        refine ⟨vs, ?_, ?_⟩
        · rw [hi', hT]; exact ho.snoc
        · simp only [show (32 * c' + j) / 32 ≠ c.val by omega, ↓reduceIte]; exact hr
      · subst heq
        refine ⟨vals, ⟨es.length, e.pc, ?_, ?_⟩, ?_⟩
        · rw [List.getElem?_append_right (by omega), Nat.sub_self]
          obtain ⟨epc, ek⟩ := e
          simp only at hk
          subst hk
          rfl
        · rw [List.take_append_of_le_length (by omega), List.take_length, hi', hT]
          unfold tcLdsIn at hld
          rw [hld, ldPos_ld hs]
          ring
        · simp only [show (32 * c.val + j) / 32 = c.val by omega, ↓reduceIte,
            show (32 * c.val + j) % 32 = j by omega]
    · intro k hk'
      rw [hc'] at hk'
      rw [hw', hh']
      simp only [loadW, Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · have := hw k (by rw [hc]; omega)
        rw [hh] at this
        simpa using this
  · -- the first tile's row maximum
    have hc : chunks d = 4 := by simp [chunks, hs]
    have hc' : chunks d' = 4 := by simp [chunks, hs']
    have hT : tileNo d' = tileNo d := by simp [tileNo, hs, hs', Site.tile0]
    have hh : d.site.halved = false := by rw [hs]; rfl
    have hh' : d'.site.halved = true := by rw [hs']; rfl
    refine ⟨R, fun c hc'' j hj => ?_, fun k hk => ?_⟩
    · obtain ⟨vs, ho, hr⟩ := hR c (by omega) j hj
      exact ⟨vs, by rw [hi', hT]; exact ho.snoc, hr⟩
    · rw [hc'] at hk
      simp only [hw', hh', ↓reduceIte]
      exact half_congr (fun j hj => by
        have := hw j (by rw [hc]; omega)
        rw [hh] at this
        simpa using this) (by omega)
  · -- no loaded chunk
    refine ⟨R, fun c hc => absurd hc (by omega), fun k hk => absurd hk (by omega)⟩
  · -- the words kept
    refine ⟨R, fun c hc j hj => ?_, fun k hk => ?_⟩
    · obtain ⟨vs, ho, hr⟩ := hR c (by omega) j hj
      exact ⟨vs, by rw [hi', hT']; exact ho.snoc, hr⟩
    · rw [hw', hh']
      exact hw k (by omega)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from SoftmaxCountsRefs =====
/-! # `Counts`: the reference maximum and the row sum

A step of the softmax machine changes the reference or the row sum only at the first tile's
row maximum (`m := rmax0 s`), at the statistics poll ending the first tile (`l := lsum0`) and at
the one ending a loop trip (`m := mN`, `l := lsum1`) (`refs_class`). There the state's scores are
the loaded scores of the tile (`Counts.words`: the words are the loads' values or their halves,
which for single-precision words are the words), and the code's terms are the recurrence's
(`refM`, `rowL`, by `p0_eq`, `p1_eq`, `alpha_eq`, `lsum0_eq`, `lsum1_eq`). Elsewhere the
reference, the row sum, the item and the trip are kept, and the loaded tiles' scores do not
change as the trace grows (`tsc_snoc`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The sites where the reference and the row sum are those after the previous tile. -/
@[expose] def Site.rel (s : Site) : Bool := s.inTrip || s == .lSt || s == .gen 2

/-- The classes of a step for the reference and the row sum. -/
theorem refs_class {L : Launch} {g : Nat} {d d' : D} {e : Event} (hi : Inv L g d)
    (hev : Ev L g d e) (hn : next L g d e = some (some d')) :
    (d.site = .ldW false 3 ∧ d'.site = .gen 0 ∧ d'.m = rmax0V d.w ∧ d'.i = d.i) ∨
    (d.site = .statsW 1 ∧ d'.l = lsum0V L d ∧ d'.m = d.m ∧ d'.i = d.i ∧ d'.t = d.t ∧
      d'.site.rel = true) ∨
    (d.site = .statsW 2 ∧ d'.m = mNV L d ∧ d'.l = lsum1V L d ∧ d'.i = d.i ∧ d'.t = d.t + 1 ∧
      d'.site.rel = true) ∨
    (d'.m = d.m ∧ d'.l = d.l ∧ d'.i = d.i ∧ d'.t = d.t ∧
      (d'.site.halved = true → d.site.halved = true) ∧ (d'.site.rel = true → d.site.rel = true)) ∨
    (d'.site.halved = false ∧ d'.site.rel = false) := by
  obtain ⟨site, i, t, s, m, l⟩ := d
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  rcases e with ⟨epc, ek⟩
  simp only at htr hla ht0 hit hst htl
  soft_cases
  all_goals first
    | exact .inl ⟨by trivial, rfl, rfl, rfl⟩
    | exact .inr (.inl ⟨by trivial, rfl, rfl, rfl, rfl, rfl⟩)
    | exact .inr (.inr (.inl ⟨by trivial, rfl, rfl, rfl, rfl, rfl⟩))
    | exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, fun h => h, fun h => h⟩)))
    | exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))


/-- A load of ordinal `o` returned the values the trace's loads number `o`. -/
theorem loadValsAt_of_ord {L : Launch} {g : Nat} {es : List Event} {o c : Nat}
    {vals : List Value} (hc : c < 4) (h : LoadOrd L g es o c vals) :
    loadValsAt L g es o = vals := by
  obtain ⟨k, pc, hk, ho⟩ := h
  have hf := filter_getElem_countP (p := tcLdAt (tmem L g 0) (tmem L g 128)) hk
    (by simp [tcLdAt, tmem]; omega)
  rw [ho] at hf
  unfold loadValsAt
  rw [hf]

/-- The halves of single-precision words are the words. -/
theorem half_self {w : Nat → Value} (hf : ∀ k < 128, ∃ y, w k = .float .f32 y) {j : Nat}
    (hj : j < 128) : half w j = w j := by
  unfold half
  split
  · obtain ⟨x, hx⟩ := hf j hj
    obtain ⟨y, hy⟩ := hf (j + 1) (by omega)
    rw [hx, hy]; rfl
  · obtain ⟨x, hx⟩ := hf (j - 1) (by omega)
    obtain ⟨y, hy⟩ := hf j hj
    rw [hx, hy]; rfl

/-- **With single-precision loads, a state with its tile loaded has the tile's loaded scores.** -/
theorem words_scores {L : Launch} {g : Nat} {d : D} {es : List Event}
    (hw : ∃ R : Nat → Value,
      (∀ c < chunks d, ∀ j < 32, ∃ vals,
        LoadOrd L g es (4 * (trips L * d.i + tileNo d) + c) c vals ∧
        R (32 * c + j) = vals.getD j (b32 0)) ∧
      ∀ k < 32 * chunks d, d.w k = if d.site.halved then half R k else R k)
    (hf : LoadsF32 es) (h4 : chunks d = 4) :
    ∀ j < 128, d.s j = tsc L g es (trips L * d.i + tileNo d) j := by
  obtain ⟨R, hR, hwr⟩ := hw
  have key : ∀ j < 128, (∃ y, R j = .float .f32 y) ∧
      tsc L g es (trips L * d.i + tileNo d) j = rd32 (R j) := by
    intro j hj
    obtain ⟨vals, ho, hr⟩ := hR (j / 32) (by omega) (j % 32) (Nat.mod_lt _ (by decide))
    have hjj : 32 * (j / 32) + j % 32 = j := Nat.div_add_mod j 32
    rw [hjj] at hr
    obtain ⟨k, pc, hk, -⟩ := id ho
    obtain ⟨hl, hv⟩ := hf _ (List.mem_of_getElem? hk) pc _ vals rfl
    have hmem : vals.getD (j % 32) (b32 0) ∈ vals := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    refine ⟨by rw [hr]; exact hv _ hmem, ?_⟩
    unfold tsc
    rw [loadValsAt_of_ord (by omega) ho, hr]
  have hself : ∀ k < 128, half R k = R k := fun k hk => half_self (fun k hk => (key k hk).1) hk
  intro j hj
  rw [(key j hj).2]
  show rd32 (half d.w j) = rd32 (R j)
  have hdw : ∀ k < 128, d.w k = R k := by
    intro k hk
    rw [hwr k (by omega)]
    split
    · exact hself k hk
    · rfl
  rw [half_congr hdw hj, hself j hj]

/-- **With single-precision loads, a state with its tile loaded has payload words.** -/
theorem words_f32 {L : Launch} {g : Nat} {d : D} {es : List Event}
    (hw : ∃ R : Nat → Value,
      (∀ c < chunks d, ∀ j < 32, ∃ vals,
        LoadOrd L g es (4 * (trips L * d.i + tileNo d) + c) c vals ∧
        R (32 * c + j) = vals.getD j (b32 0)) ∧
      ∀ k < 32 * chunks d, d.w k = if d.site.halved then half R k else R k)
    (hf : LoadsF32 es) (h4 : chunks d = 4) : WordsF32 d.w := by
  obtain ⟨R, hR, hwr⟩ := hw
  have key : ∀ j < 128, ∃ y, R j = .float .f32 y := by
    intro j hj
    obtain ⟨vals, ho, hr⟩ := hR (j / 32) (by omega) (j % 32) (Nat.mod_lt _ (by decide))
    have hjj : 32 * (j / 32) + j % 32 = j := Nat.div_add_mod j 32
    rw [hjj] at hr
    obtain ⟨k, pc, hk, -⟩ := id ho
    obtain ⟨hl, hv⟩ := hf _ (List.mem_of_getElem? hk) pc _ vals rfl
    have hmem : vals.getD (j % 32) (b32 0) ∈ vals := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    rw [hr]; exact hv _ hmem
  intro k hk
  rw [hwr k (by omega)]
  split
  · rw [half_self key hk]; exact key k hk
  · exact key k hk

theorem rel_halved {s : Site} (h : s.rel = true) : s.halved = false := by
  rcases s with _ | _ | w | lp | ⟨lp, c⟩ | ⟨lp, c⟩ | _ | j | ⟨lp, c⟩ | ⟨lp, c⟩ | lp |
    lp | lp | lp | _ | _ | _
  all_goals (try rcases fin4_cases w with rfl | rfl | rfl | rfl)
  all_goals (try rcases fin3_cases j with rfl | rfl | rfl)
  all_goals (try cases lp)
  all_goals simp_all [Site.rel, Site.halved, Site.inTrip]

/-- The loads of a state at which its reference is the first tile's. -/
theorem ldPos_halved {d : D} (h : d.site.halved = true) : 4 ≤ ldPos d ∧ tileNo d = 0 := by
  obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at h
  rcases site with _ | _ | w | lp | ⟨lp, c⟩ | ⟨lp, c⟩ | _ | j | ⟨lp, c⟩ | ⟨lp, c⟩ | lp |
    lp | lp | lp | _ | _ | _
  all_goals (try rcases fin4_cases w with rfl | rfl | rfl | rfl)
  all_goals (try rcases fin3_cases j with rfl | rfl | rfl)
  all_goals (try cases lp)
  all_goals simp_all [Site.halved, ldPos, tileNo, Site.tile0]

/-- The loads of a state at which its reference is the previous tile's. -/
theorem ldPos_rel {d : D} (h : d.site.rel = true) : 4 * (d.t + 1) ≤ ldPos d := by
  obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at h ⊢
  rcases site with _ | _ | w | lp | ⟨lp, c⟩ | ⟨lp, c⟩ | _ | j | ⟨lp, c⟩ | ⟨lp, c⟩ | lp |
    lp | lp | lp | _ | _ | _
  all_goals (try rcases fin4_cases w with rfl | rfl | rfl | rfl)
  all_goals (try rcases fin3_cases j with rfl | rfl | rfl)
  all_goals (try cases lp)
  all_goals simp_all [Site.rel, ldPos, tileNo, Site.tile0, Site.inTrip]

/-- **`Counts.refs` is kept by every step.** -/
theorem counts_step_refs {L : Launch} {g : Nat} {d d' : D} {e : Event} {es : List Event}
    (hi : Inv L g d) (hev : Ev L g d e) (hn : next L g d e = some (some d'))
    (hld : tcLdsIn (tmem L g 0) (tmem L g 128) es = 4 * trips L * d.i + ldPos d)
    (hwd : ∃ R : Nat → Value,
      (∀ c < chunks d, ∀ j < 32, ∃ vals,
        LoadOrd L g es (4 * (trips L * d.i + tileNo d) + c) c vals ∧
        R (32 * c + j) = vals.getD j (b32 0)) ∧
      ∀ k < 32 * chunks d, d.w k = if d.site.halved then half R k else R k)
    (h : LoadsF32 es → ScaleOk L →
      (d.site.halved = true →
        d.m = .float .f32 (refM (sc L) (trips L) (tsc L g es) (trips L * d.i))) ∧
      (d.site.inTrip = true ∨ d.site = .lSt ∨ d.site = .gen 2 →
        d.m = .float .f32 (refM (sc L) (trips L) (tsc L g es) (trips L * d.i + d.t)) ∧
        d.l = .float .f32 (rowL (sc L) (trips L) (tsc L g es) (trips L * d.i + d.t)))) :
    LoadsF32 (es ++ [e]) → ScaleOk L →
      (d'.site.halved = true →
        d'.m = .float .f32 (refM (sc L) (trips L) (tsc L g (es ++ [e])) (trips L * d'.i))) ∧
      (d'.site.inTrip = true ∨ d'.site = .lSt ∨ d'.site = .gen 2 →
        d'.m = .float .f32
          (refM (sc L) (trips L) (tsc L g (es ++ [e])) (trips L * d'.i + d'.t)) ∧
        d'.l = .float .f32
          (rowL (sc L) (trips L) (tsc L g (es ++ [e])) (trips L * d'.i + d'.t))) := by
  intro hf' hsk
  have hf := hf'.of_snoc
  have e4 : 4 * trips L * d.i = 4 * (trips L * d.i) := by ring
  obtain ⟨hH, hRl⟩ := h hf hsk
  have hrel : ∀ s : Site, (s.inTrip = true ∨ s = .lSt ∨ s = .gen 2) ↔ s.rel = true := by
    intro s; simp [Site.rel, or_assoc]
  -- the loaded tiles' scores do not change
  have hsnoc : ∀ u, 4 * u + 4 ≤ 4 * trips L * d.i + ldPos d →
      ∀ u' ≤ u, ∀ k < 128, tsc L g (es ++ [e]) u' k = tsc L g es u' k :=
    fun u hu => tsc_snoc_le (by rw [hld]; exact hu)
  have hRef : ∀ u, 4 * u + 4 ≤ 4 * trips L * d.i + ldPos d →
      refM (sc L) (trips L) (tsc L g (es ++ [e])) u = refM (sc L) (trips L) (tsc L g es) u :=
    fun u hu => refM_congr (hsnoc u hu)
  have hRow : ∀ u, 4 * u + 4 ≤ 4 * trips L * d.i + ldPos d →
      rowL (sc L) (trips L) (tsc L g (es ++ [e])) u = rowL (sc L) (trips L) (tsc L g es) u :=
    fun u hu => rowL_congr (hsnoc u hu)
  rcases refs_class hi hev hn with ⟨hs, hs', hm', hi'⟩ | ⟨hs, hl', hm', hi', ht', hr'⟩ |
    ⟨hs, hm', hl', hi', ht', hr'⟩ | ⟨hm', hl', hi', ht', hh', hr'⟩ | ⟨hh', hr'⟩
  · -- the first tile's row maximum
    have hp : ldPos d = 4 := by simp [ldPos, hs, tileNo, Site.tile0]
    have hT : tileNo d = 0 := by simp [tileNo, hs, Site.tile0]
    have hsc := words_scores hwd hf (by simp [chunks, hs])
    rw [hT, Nat.add_zero] at hsc
    refine ⟨fun _ => ?_, fun h' => absurd ((hrel _).mp h') (by rw [hs']; decide)⟩
    rw [hm', hi', hRef _ (by rw [hp]; ring_nf; omega), refM_first (Nat.mul_mod_right _ _),
      rmax0V_read (half_read' (words_f32 hwd hf (by simp [chunks, hs])))]
    exact congrArg (Value.float .f32) (rmax0_congr hsc)
  · -- the end of the first tile
    have hh : d.site.halved = true := by rw [hs]; rfl
    have hp := (ldPos_halved hh).1
    have hT := (ldPos_halved hh).2
    have ht0 := hi.tile0 (by rw [hs]; rfl)
    have hsc := words_scores hwd hf (by simp [chunks, hs])
    rw [hT, Nat.add_zero] at hsc
    refine ⟨fun h' => absurd h' (by rw [rel_halved hr']; decide), fun _ => ⟨?_, ?_⟩⟩
    · rw [hm', hi', ht', ht0, Nat.add_zero, hRef _ (by omega)]
      exact hH hh
    · rw [hl', hi', ht', ht0, Nat.add_zero, hRow _ (by omega), rowL_first (Nat.mul_mod_right _ _),
        lsum0V_read hsk (hH hh) (words_f32 hwd hf (by simp [chunks, hs])), lsum0_eq]
      refine congrArg (Value.float .f32) ?_
      unfold pSum
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [p0_eq, hsc j (Finset.mem_range.mp hj), D.mR, hH hh, rd32_float]
  · -- the end of a loop trip
    have hr : d.site.rel = true := by rw [hs]; rfl
    have hp := ldPos_rel hr
    have htr := hi.trip (by rw [hs]; rfl)
    have hT : tileNo d = d.t + 1 := by simp [tileNo, hs, Site.tile0]
    obtain ⟨hm, hl⟩ := hRl ((hrel _).mpr hr)
    have hwF := words_f32 hwd hf (by simp [chunks, hs])
    have hmR : d.mR = refM (sc L) (trips L) (tsc L g es) (trips L * d.i + d.t) := by
      rw [D.mR, hm, rd32_float]
    have hlR : d.lR = rowL (sc L) (trips L) (tsc L g es) (trips L * d.i + d.t) := by
      rw [D.lR, hl, rd32_float]
    have hsc := words_scores hwd hf (by simp [chunks, hs])
    rw [hT, ← Nat.add_assoc] at hsc
    have hp2 : ldPos d = 4 * (d.t + 1) + 4 := by simp [ldPos, hs, tileNo, Site.tile0, Site.inTrip]
    have hmod : (trips L * d.i + d.t + 1) % trips L ≠ 0 := by
      rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    have hmN : mN L d = refM (sc L) (trips L) (tsc L g es) (trips L * d.i + d.t + 1) := by
      rw [refM_loop hmod, ← hmR, mNr_congr (fun k hk => (hsc k hk).symm)]
      unfold mN gap mNr
      rfl
    refine ⟨fun h' => absurd h' (by rw [rel_halved hr']; decide), fun _ => ⟨?_, ?_⟩⟩
    · rw [hm', hi', ht', ← Nat.add_assoc, hRef _ (by omega), mNV_read hsk hm hwF]
      exact congrArg (Value.float .f32) hmN
    · rw [hl', hi', ht', ← Nat.add_assoc, hRow _ (by omega), rowL_loop hmod,
        lsum1V_read hsk hm hl hwF, lsum1_eq, (alpha_eq L d).1, hmN, ← hmR, ← hlR]
      refine congrArg (Value.float .f32) ?_
      congr 1
      unfold pSum
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [p1_eq, hmN, hsc j (Finset.mem_range.mp hj)]
  · -- kept
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · have hh := hh' h'
      rw [hm', hi', hRef _ (by have := (ldPos_halved hh).1; omega)]
      exact hH hh
    · have hr := hr' ((hrel _).mp h')
      have hp := ldPos_rel hr
      obtain ⟨hm, hl⟩ := hRl ((hrel _).mpr hr)
      rw [hm', hl', hi', ht', hRef _ (by rw [Nat.mul_add] at *; nlinarith),
        hRow _ (by rw [Nat.mul_add] at *; nlinarith)]
      exact ⟨hm, hl⟩
  · exact ⟨fun h' => absurd h' (by rw [hh']; decide),
      fun h' => absurd ((hrel _).mp h') (by rw [hr']; decide)⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from SoftmaxCountsStep =====
/-! # `Counts` is a run invariant

It holds at the role's first state for the prologue's trace prefix, which has none of the
counted events but its elections (fourteen in warp 0, none in the other softmax warps), and every
step of the machine keeps it (`counts_step`, from the step of each count). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- A trace prefix with none of the events `Counts` counts. -/
structure Quiet (L : Launch) (g : Nat) (es : List Event) : Prop where
  stats : okPolls (ownLoc L g (240 + 8 * stOf L g)) es = 0
  score : okPolls (ownLoc L g (128 + 8 * stOf L g)) es = 0
  pReady : arrivals (leadLoc L g (144 + 8 * stOf L g)) es = 0
  pReady2 : arrivals (leadLoc L g (160 + 8 * stOf L g)) es = 0
  gen : barEvents (kOf L g + 3 + 4 * stOf L g) 64 .arrive es = 0
  bar2 : barEvents 2 416 .sync es = 0 ∧ barEvents 2 416 .arrive es = 0
  tcLd : tcLdsIn (tmem L g 0) (tmem L g 128) es = 0
  tcSt : tcStsIn (tmem L g 64) (tmem L g 128) es = 0
  waitSt : tcWaitSts es = 0
  word : writesAt (statsWord L g) es = 0
  warpBar : es.countP Execution.isWarpBar = 0
  tcColl : es.countP isTcColl = 0
  rounds : ∀ pc, es.countP (okPollAt pc) = 0

theorem counts_start {L : Launch} {g : Nat} {es : List Event} (h : Quiet L g es)
    (hel : es.countP isElectE = if warpOf L g = 0 then 14 else 0) :
    Counts L g start es where
  stats := by rw [h.stats]; rfl
  score := by rw [h.score]; rfl
  pReady := by rw [h.pReady]; rfl
  pReady2 _ := by rw [h.pReady2]; rfl
  pReady2Non _ := h.pReady2
  gen := by rw [h.gen]; rfl
  bar2 := by rw [h.bar2.1, h.bar2.2]; exact ⟨rfl, rfl⟩
  tcLd := by rw [h.tcLd]; rfl
  tcSt := by rw [h.tcSt]; rfl
  waitSt := by rw [h.waitSt]; rfl
  word := by rw [h.word]; rfl
  lead _ h := by simp [start] at h
  warpBar := by rw [h.warpBar]; rfl
  elects := by rw [hel]; rfl
  tcColl := by rw [h.tcColl]; rfl
  rounds s hs := by
    rw [h.rounds]
    rcases s with _ | _ | w | lp | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    all_goals (try rcases fin4_cases w with rfl | rfl | rfl | rfl)
    all_goals (try cases lp)
    all_goals simp_all [Site.isPoll, roundOf, start, tailPos, Site.inItem, Site.inTrip]
  words := ⟨fun _ => b32 0, fun c hc => absurd hc (by simp [chunks, start]),
    fun k hk => absurd hk (by simp [chunks, start])⟩
  refs _ _ := ⟨fun h => by simp [start, Site.halved] at h, fun h => by
    simp [start, Site.inTrip] at h⟩

/-- **`Counts` is kept by every step of the machine** whose event has the site's shape. -/
theorem counts_step {L : Launch} {g : Nat} {d d' : D} {e : Event} {es : List Event}
    (hi : Inv L g d) (hev : Ev L g d e) (hpc : e.pc = d.site.pc)
    (hn : next L g d e = some (some d')) (hc : Counts L g d es) :
    Counts L g d' (es ++ [e]) where
  stats := step_stats hi hev hn hc.stats
  score := step_score hi hev hn hc.score
  pReady := step_pReady hi hev hn hc.pReady
  pReady2 := step_pReady2 hi hev hn hc.pReady2
  pReady2Non := step_pReady2Non hev hn hc.pReady2Non hc.lead
  gen := step_gen hi hev hn hc.gen
  bar2 := step_bar2 hev hn hc.bar2
  tcLd := step_tcLd hi hev hn hc.tcLd
  tcSt := step_tcSt hi hev hn hc.tcSt
  waitSt := step_waitSt hi hev hn hc.waitSt
  word := counts_step_word hi hev hn hc.word
  lead := step_lead hev hn
  warpBar := counts_step_warpBar hi hev hn hc.warpBar
  elects := counts_step_elects hi hev hn hc.elects
  tcColl := counts_step_tcColl hi hev hn hc.tcColl
  rounds := counts_step_rounds hi hev hpc hn hc.rounds
  words := counts_step_words hi hev hn hc.tcLd hc.words
  refs := counts_step_refs hi hev hn hc.tcLd hc.words hc.refs

/-- The credit of the statistics barrier: before each named-barrier arrival the thread has
one more successful statistics poll than arrivals (the correction warp's `bar.sync` of the
previous generation precedes the credit). -/
theorem credit {L : Launch} {g : Nat} {d : D} {es : List Event} (hi : Inv L g d)
    (hc : Counts L g d es) (j : Fin 3) (hs : d.site = .gen j) :
    barEvents (kOf L g + 3 + 4 * stOf L g) 64 .arrive es + 1 =
      okPolls (ownLoc L g (240 + 8 * stOf L g)) es := by
  rw [hc.gen, hc.stats]
  obtain ⟨site, i, t, s, m, l⟩ := d
  simp only at hs
  subst hs
  have hla := hi.last
  simp only at hla
  rcases fin3_cases j with rfl | rfl | rfl <;>
    simp [genPos, statsPos, tileNo, Site.inItem, Site.tile0, Site.inTrip, Site.afterGen]
      at hla ⊢ <;> omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core

/-- **`Counts` is kept by every event fired at a softmax state** (its shape by `site_event`). -/
theorem counts_fired {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {d d' : D} {e : Event} {es : List Event} {t : TState} {ins : Instr}
    {o : Option TState} (hJ : Counts L g d es) (h : AtD L g d t) (hi : Inv L g d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o)
    (hn : next L g d e = some (some d')) : Counts L g d' (es ++ [e]) :=
  counts_step hi (site_event hpre hg (d := d) h hi hc hf) (PTX.Flow.fires_pc hf) hn hJ

end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
