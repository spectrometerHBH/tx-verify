-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.Mma
public import Kernels.InklingRelDecode.Proof.Ref.PrologueV5
import Mathlib.Tactic.FinCases
import Tactics.KernelRfl
import Kernels.InklingRelDecode.Proof.Ref.PrologueKit
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5
import Lemmas.V5.Step.OutRun

/-! ## Ref.PrologueValsV5Cut -/

section

public section

/-! # The prologue's value machine: writes on the way to the next site (pure V5)

The data facts of the query sites are written by local instructions between two events: the zero
moves of the query halves whose loads are masked (pcs `387 + 2 k`) and the packs of the query
words (pcs `522 + 6 i + k`). Instead of walking the code between two sites, the data steps of the
query sites take the concrete state of the next site from the control machine's step
(`dataStep_ctl`) and find on the local run to it the state at the position of each write
(`rtg_cut`): from the run's start to that position every local step moves forward and stays at or
before it (`cutB`, a Boolean check of the code). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals
open PTX PTX.Proof PTX.V5 PTX.V5.Core
open Proof.Prologue Proof.Prologue.Data Ref.Prologue

noncomputable section

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-! ## Data steps at the control machine's next state -/

/-- **A data step at the control machine's next state**: the successor's data facts hold at the
concrete state of the successor that the control machine's step reaches. -/
theorem dataStep_ctl (_hp : Pre Q L m) {d : Data.D}
    (h : ∀ {t e u d' t''} ins, (machine Q L g w).AtD d t → inv L g d.c →
      kernel.code[Site.pc d.c.site]? = some ins →
      Fires (Site.pc d.c.site) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      succ Q L g d e = some (some d') →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t'' →
      Ref.Prologue.AtD Q L g w d'.c t'' → inv L g d'.c → DataAt Q L g d' t'') :
    DataStepS Q L g w d := by
  intro t e u d' t' ins ha hi hc hf hn hr _ ha' hi'
  exact .inl (h ins ha hi hc hf hn hr ha' hi')

/-- **The data step of the value machine** from its strict form and the control machine's steps. -/
theorem DataStepS.toOver (hp : Pre Q L m) {d : Data.D} (hD : DataStepS Q L g w d) :
    SiteMachine.Over.DataStep (machine Q L g w) (DataAt Q L g) d := by
  classical
  intro t e u d' ins ha hi hc hf hn
  have hS := fun c => Ref.Prologue.stepAt_all (g := g) (w := w) hp c
  have hnc : Ref.Prologue.next Q L g d.c e = some (some d'.c) := (over Q L g w).next hn
  rcases (hS d.c).step ins ha.1 hi hc hf with (hx | ⟨d'', t'', hx, hr, hg⟩) | ⟨hx, hd⟩
  · change Ref.Prologue.next Q L g d.c e = _ at hx
    rw [hnc] at hx; cases hx
  · change Ref.Prologue.next Q L g d.c e = _ at hx
    rw [hnc] at hx
    obtain rfl := Option.some.inj (Option.some.inj hx)
    rcases hg with ⟨ha', hi'⟩ | ⟨f, hub⟩
    · have hs := SiteMachine.stops_of_atD hS ha' hi'
      rcases hD ins ha hi hc hf hn hr hs ha' hi' with hd' | ⟨s, hs1, hub⟩
      · refine .inl fun t' hr' hs' => ?_
        rw [stop_unique hr' hr hs' hs]
        exact hd'
      · obtain ⟨f, hf'⟩ := hub.ub
        exact .inr ⟨s, f, hs1, hf'⟩
    · exact .inr ⟨t'', f, hr, hub⟩
  · change Ref.Prologue.next Q L g d.c e = _ at hx
    rw [hnc] at hx; cases hx

/-! ## The position of a write on a local run -/

/-- Every local step from a position in `[lo, p)` moves forward to a position at most `p`: no
indexed jump, and every jump is forward to at most `p`. -/
@[expose] def cutB (K : Kernel) (lo p : Nat) : Bool :=
  (List.range (p - lo)).all fun i =>
    match K.code[lo + i]? with
    | none => false
    | some ins =>
      match ins.op with
      | .bra tgt _ => Nat.blt (lo + i) tgt && Nat.ble tgt p
      | .brx .. => false
      | _ => true

theorem cutB_at {K : Kernel} {lo p q : Nat} (h : cutB K lo p = true) (h1 : lo ≤ q) (h2 : q < p) :
    ∃ ins, K.code[q]? = some ins ∧ (match ins.op with
      | .bra tgt _ => Nat.blt q tgt && Nat.ble tgt p
      | .brx .. => false
      | _ => true) = true := by
  have := List.all_eq_true.mp h (q - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (q - lo) = q by omega] at this
  cases hc : K.code[q]? with
  | none => rw [hc] at this; cases this
  | some ins => rw [hc] at this; exact ⟨ins, rfl, this⟩

/-- **One local step before a cut** moves forward, to the cut at most. -/
theorem tau_cut {lo p : Nat} (hB : cutB kernel lo p = true) {s s1 : TState}
    (ht : Tau kernel Assumptions.all L g s s1) (h1 : lo ≤ s.pc) (h2 : s.pc < p)
    (h3 : 27 ≤ s.pc) (h4 : s.pc ≤ 574) : s.pc < s1.pc ∧ s1.pc ≤ p := by
  obtain ⟨ins, hc, hj⟩ := cutB_at hB h1 h2
  unfold Tau out at ht
  cases hf : s.fault with
  | some f => simp [hf] at ht
  | none =>
    simp only [hf, hc] at ht
    cases hg : guardHolds s ins.guard with
    | error e => simp [hg] at ht
    | ok b =>
      simp only [hg] at ht
      cases b with
      | false =>
        simp only [Out.tau.injEq] at ht
        subst ht
        simp only [skip]
        omega
      | true =>
        by_cases hl : ins.op.isLocal = true
        · simp only [hl, ↓reduceIte] at ht
          cases he : execLocalA Assumptions.all L g s ins.op with
          | error e => simp [he] at ht
          | ok t' =>
            simp only [he, Out.tau.injEq] at ht
            subst ht
            have fr := execLocalA_frame rulesFrame he (segFree_range h3 h4)
            rcases fr.pc with hp | hp
            · rw [hp]
              cases hop : ins.op <;> rw [hop] at hj <;>
                simp only [nextPc, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hj ⊢ <;> omega
            · cases hop : ins.op <;> rw [hop] at hj hp <;> simp [BrxTarget] at hj hp
        · simp [hl] at ht

/-- **A local run past a cut** passes through the cut. -/
theorem rtg_cut {lo p : Nat} (hB : cutB kernel lo p = true) (h27 : 27 ≤ lo) (hp : p ≤ 574)
    {x y : TState} (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) x y)
    (hx : lo ≤ x.pc) (hxp : x.pc ≤ p) (hy : p < y.pc) :
    ∃ z, Relation.ReflTransGen (Tau kernel Assumptions.all L g) x z ∧ z.pc = p ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) z y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => omega
  | @head x x1 ht hr ih =>
    by_cases he : x.pc = p
    · exact ⟨x, .refl, he, .head ht hr⟩
    · obtain ⟨a1, a2⟩ := tau_cut hB ht hx (by omega) (by omega) (by omega)
      obtain ⟨z, hz1, hz2, hz3⟩ := ih (by omega) a2
      exact ⟨z, .head ht hz1, hz2, hz3⟩

/-- A local step at an unguarded plain instruction runs it. -/
theorem tau_exec {z z1 : TState} {op : Op} (ht : Tau kernel Assumptions.all L g z z1)
    (hc : kernel.code[z.pc]? = some ⟨none, op⟩) (hp : plainAt z.pc ⟨none, op⟩ = true) :
    execLocal L g z op = .ok z1 := by
  simp only [plainAt, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp
  unfold Tau out at ht
  cases hf : z.fault with
  | some f => simp [hf] at ht
  | none =>
    simp only [hf, hc] at ht
    have hg : guardHolds z none = .ok true := rfl
    simp only [hg] at ht
    by_cases hl : op.isLocal = true
    · simp only [hl, ↓reduceIte] at ht
      rw [execLocalA_plain hp.1 hp.2] at ht
      cases he : execLocal L g z op with
      | error e => simp [he] at ht
      | ok t' => simp only [he, Out.tau.injEq] at ht; rw [ht]
    · simp [hl] at ht

/-- **The state of a write on a local run**: a run from `x` to `y` past the position `p` of an
unguarded plain local instruction runs it at some state `z`, then goes on from its result. -/
theorem run_write {lo p : Nat} (hB : cutB kernel lo p = true) (h27 : 27 ≤ lo) (hp : p < 574)
    {op : Op} (hc : kernel.code[p]? = some ⟨none, op⟩) (hpl : plainAt p ⟨none, op⟩ = true)
    {x y : TState} (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) x y)
    (hx : lo ≤ x.pc) (hxp : x.pc ≤ p) (hy : p < y.pc) :
    ∃ z z1, Relation.ReflTransGen (Tau kernel Assumptions.all L g) x z ∧ z.pc = p ∧
      execLocal L g z op = .ok z1 ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) z1 y ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) z y := by
  obtain ⟨z, hz1, hz2, hz3⟩ := rtg_cut hB h27 hp.le h hx hxp hy
  rcases Relation.ReflTransGen.cases_head hz3 with rfl | ⟨z1, ht, hr⟩
  · omega
  · exact ⟨z, z1, hz1, hz2, tau_exec ht (hz2 ▸ hc) (hz2 ▸ hpl), hr, hz3⟩

/-- The data registers written before `lo` keep their values on a local run from `lo`. -/
theorem keep_run {T : List Tag} {lo : Nat} (h0 : 27 ≤ lo) (hT : ∀ τ ∈ T, tagPc τ < lo)
    {x y : TState} (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) x y)
    (hx : lo ≤ x.pc) (hx' : x.pc ≤ 574) : ∀ τ ∈ T, y.regs τ.reg = x.regs τ.reg := by
  intro τ hτ
  exact region_frame rulesFrame (region_tags h0 hT) (fun pc a b => segFree_range (by omega) b)
    h hx hx' τ.reg (List.mem_map_of_mem hτ)

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals

end

end

/-! ## Ref.PrologueValsV5Query -/

section

public section

/-! # The prologue's value machine: the query halves and words (pure V5)

The query sites' data facts: the zero half (register 199, pc 386), the query halves (`qDst k`),
zeroed by a move before each load (pcs `387 + 2 k`) and loaded when their row group is on, and the
packed words of the query stores (pcs `522 + 6 i + k`). On the local run from an event to the next
site (`run_write`):

* every half whose load the run skips holds the zero half (`halves_zero`);
* the packs before a store join the halves they read (`pack_val`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals
open PTX PTX.Proof PTX.EventFrame PTX.V5 PTX.V5.Core
open Proof.Prologue Proof.Prologue.Data Ref.Prologue

noncomputable section
set_option maxRecDepth 65536

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-! ## The code of the query part -/

/-- The move of the zero half into the destination of load `k`. -/
@[expose] def qMoveOp (k : Fin 64) : Op := .move ⟨.scalar, .int .u 16, [some (qDst k)], [.reg 199]⟩

/-- The pack of halves `8 i + 2 k` and `8 i + 2 k + 1` into word `k` of store `i`. -/
@[expose] def packOp (i : Fin 8) (k : Fin 4) : Op :=
  .move ⟨.pack, .int .b 32, [some (747 + 5 * i.val + k.val)],
    [.reg (qDst ⟨8 * i.val + 2 * k.val, by omega⟩),
      .reg (qDst ⟨8 * i.val + 2 * k.val + 1, by omega⟩)]⟩

theorem qmove_code : ∀ k : Fin 64, kernel.code[387 + 2 * k.val]? = some ⟨none, qMoveOp k⟩ ∧
    plainAt (387 + 2 * k.val) ⟨none, qMoveOp k⟩ = true := by
  have h : ∀ k : Fin 64, plainAt (387 + 2 * k.val) ⟨none, qMoveOp k⟩ = true := by decide +kernel
  intro k
  refine ⟨?_, h k⟩
  fin_cases k <;> kernel_rfl

theorem pack_code : ∀ (i : Fin 8) (k : Fin 4),
    kernel.code[522 + 6 * i.val + k.val]? = some ⟨none, packOp i k⟩ ∧
      plainAt (522 + 6 * i.val + k.val) ⟨none, packOp i k⟩ = true := by
  have h : ∀ (i : Fin 8) (k : Fin 4), plainAt (522 + 6 * i.val + k.val) ⟨none, packOp i k⟩ =
      true := by decide +kernel
  intro i k
  refine ⟨?_, h i k⟩
  fin_cases i <;> fin_cases k <;> kernel_rfl

/-- From pc 180 on, the prologue's jumps go forward to pc 316. -/
theorem fwd_code : (List.range 394).all (fun i =>
    match kernel.code[180 + i]? with
    | none => false
    | some ins =>
      match ins.op with
      | .bra tgt _ => Nat.blt (180 + i) tgt && Nat.ble tgt 316
      | .brx .. => false
      | _ => true) = true := by
  decide +kernel

/-- **Every cut at or after pc 316**, from a position at or after pc 180. -/
theorem cutB_of {lo p : Nat} (h1 : 180 ≤ lo) (h2 : 316 ≤ p) (h3 : p ≤ 574) :
    cutB kernel lo p = true := by
  unfold cutB
  rw [List.all_eq_true]
  intro i hi
  have hi' := List.mem_range.mp hi
  have := List.all_eq_true.mp fwd_code (lo + i - 180) (List.mem_range.mpr (by omega))
  rw [show 180 + (lo + i - 180) = lo + i by omega] at this
  revert this
  cases kernel.code[lo + i]? with
  | none => exact id
  | some ins =>
    intro h
    dsimp only at h ⊢
    cases hop : ins.op <;>
      simp only [hop, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Bool.false_eq_true] at h ⊢
    omega

/-! ## The moves and the packs -/

theorem ex_qmove {t u : TState} {k : Fin 64} (h199 : t.regs 199 = some (.bits 16 0))
    (h : execLocal L g t (qMoveOp k) = .ok u) :
    u = PTX.next (setReg t (qDst k) (.bits 16 0)) := by
  unfold qMoveOp at h
  have hrule : (Op.move ⟨.scalar, .int .u 16, [some (qDst k)], [.reg 199]⟩).rule =
      some .threadMove := rfl
  simp only [execLocal, hrule, execMove, readValue, readReg, h199, bind, Except.bind,
    pure, Except.pure] at h
  split_ifs at h <;> first | (cases h; done) | exact (Except.ok.inj h).symm | contradiction

theorem ex_pack {t u : TState} {i : Fin 8} {k : Fin 4} {x y : Value}
    (hx : t.regs (qDst ⟨8 * i.val + 2 * k.val, by omega⟩) = some x)
    (hy : t.regs (qDst ⟨8 * i.val + 2 * k.val + 1, by omega⟩) = some y)
    (h : execLocal L g t (packOp i k) = .ok u) :
    u = PTX.next (setReg t (747 + 5 * i.val + k.val) (joinValue x y)) := by
  unfold packOp at h
  have hrule : (Op.move ⟨.pack, .int .b 32, [some (747 + 5 * i.val + k.val)],
      [.reg (qDst ⟨8 * i.val + 2 * k.val, by omega⟩),
        .reg (qDst ⟨8 * i.val + 2 * k.val + 1, by omega⟩)]⟩).rule = some .threadMove := rfl
  simp only [execLocal, hrule, execMove, readValue, readReg, hx, hy, bind, Except.bind,
    pure, Except.pure] at h
  split_ifs at h
  exact (Except.ok.inj h).symm

/-! ## The query sites -/

/-- The query site of position `hi`: load `hi`, or the first store. -/
@[expose] def qSiteAt (n : Nat) : Site := if h : n < 64 then .ldq ⟨n, h⟩ else .stq 0 0

theorem qSiteAt_pc (n : Nat) :
    Site.pc (qSiteAt n) = if n < 64 then 388 + 2 * n else 526 := by
  unfold qSiteAt
  split_ifs <;> simp [Site.pc]

/-- **The first query site from group `g0`** is load or store `hi`, and the groups before it are
off. -/
theorem querySite_spec (tid : Nat) (d : Control.D) (g0 : Nat) (hg : g0 ≤ 4) :
    ∃ hi : Nat, hi ≤ 64 ∧ 16 * g0 ≤ hi ∧ querySite tid d g0 = qSiteAt hi ∧
      (∀ n, 16 * g0 ≤ n → n < hi → queryOn tid (n / 16) d = false) := by
  unfold querySite
  split_ifs with h0 h1 h2 h3
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    exact ⟨0, by omega, by omega, rfl, fun n h1 h2 => by omega⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h0 h1
    refine ⟨16, by omega, by omega, rfl, fun n h1' h2 => ?_⟩
    have : n / 16 = 0 := by omega
    rw [this]; simpa using h0 (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h0 h1 h2
    refine ⟨32, by omega, by omega, rfl, fun n h1' h2' => ?_⟩
    by_cases hn : n / 16 = 0
    · rw [hn]; simpa using h0 (by omega)
    · have : n / 16 = 1 := by omega
      rw [this]; simpa using h1 (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h0 h1 h2 h3
    refine ⟨48, by omega, by omega, rfl, fun n h1' h2' => ?_⟩
    by_cases hn : n / 16 = 0
    · rw [hn]; simpa using h0 (by omega)
    · by_cases hn1 : n / 16 = 1
      · rw [hn1]; simpa using h1 (by omega)
      · have : n / 16 = 2 := by omega
        rw [this]; simpa using h2 (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h0 h1 h2 h3
    refine ⟨64, le_rfl, by omega, rfl, fun n h1' h2' => ?_⟩
    by_cases hn : n / 16 = 0
    · rw [hn]; simpa using h0 (by omega)
    · by_cases hn1 : n / 16 = 1
      · rw [hn1]; simpa using h1 (by omega)
      · by_cases hn2 : n / 16 = 2
        · rw [hn2]; simpa using h2 (by omega)
        · have : n / 16 = 3 := by omega
          rw [this]; simpa using h3 (by omega)

/-- **The site after load `j`** is a load or the first store at `hi`; the loads between are
off. -/
theorem after_site (d : Control.D) (tid : Nat) (j : Fin 64) :
    ∃ hi : Nat, hi ≤ 64 ∧ j.val < hi ∧ afterQuery d tid j = qSiteAt hi ∧
      (∀ n, j.val < n → n < hi → queryOn tid (n / 16) d = false) := by
  unfold afterQuery
  split_ifs with h h2
  · obtain ⟨hi, h1, h3, h4, h5⟩ := querySite_spec tid d ((j.val + 1) / 16) (by omega)
    exact ⟨hi, h1, by omega, h4, fun n a b => h5 n (by omega) b⟩
  · exact ⟨j.val + 1, by omega, by omega, by simp [qSiteAt, h], fun n a b => by omega⟩
  · exact ⟨64, le_rfl, by omega, by simp [qSiteAt], fun n a b => by omega⟩

/-! ## The halves and the words on the way to a query site -/

theorem tag1 {τ : Tag} {lo : Nat} (h : tagPc τ < lo) : ∀ σ ∈ [τ], tagPc σ < lo := by
  intro σ hσ
  rw [List.mem_singleton.mp hσ]
  exact h

/-- **The halves whose loads a run skips hold the zero half**: on a local run from `x` (at or
before the move of half `n`, from pc 180 on) to a state `y` past the load of half `n` whose zero
half is register 199's. -/
theorem half_zero {x y : TState} (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) x y)
    {n : Fin 64} (hx : 180 ≤ x.pc) (hxn : x.pc ≤ 387 + 2 * n.val) (hy : 388 + 2 * n.val < y.pc)
    (h199 : y.regs 199 = some (.bits 16 0)) :
    y.regs (qDst n) = some (.bits 16 0) := by
  obtain ⟨hc, hpl⟩ := qmove_code n
  obtain ⟨z, z1, -, hz, he, hr, hzy⟩ := run_write (cutB_of (lo := x.pc) hx (by omega)
    (by omega)) (by omega) (by omega) hc hpl h le_rfl hxn (by omega)
  have hz199 : z.regs 199 = some (.bits 16 0) := by
    rw [← h199]
    exact (keep_run (T := [.zero]) (lo := 387 + 2 * n.val) (by omega)
      (tag1 (by simp only [tagPc]; omega)) hzy
      (by omega) (by omega) .zero (by simp)).symm
  obtain rfl := ex_qmove hz199 he
  have := keep_run (T := [.qh n]) (lo := 388 + 2 * n.val) (by omega) (tag1 (by simp [tagPc])) hr
    (by simp [PTX.next, setReg, hz]; omega) (by simp [PTX.next, setReg, hz]; omega) (.qh n)
    (by simp)
  simp only [Tag.reg] at this
  rw [this]
  simp [PTX.next, setReg]

/-- The zero half at a query site (the control machine's `Tail`). -/
theorem zero_at {c : Control.D} {t : TState} (ha : Ref.Prologue.AtD Q L g w c t)
    (hs : (∃ j, c.site = .ldq j) ∨ ∃ i j, c.site = .stq i j) :
    t.regs 199 = some (.bits 16 0) := by
  obtain ⟨R0, -, -, -, -, -, -, hr⟩ := ha
  obtain ⟨s, a1, a2, a3, a4, a5⟩ := c
  rcases hs with ⟨j, hj⟩ | ⟨i, j, hj⟩ <;> simp only at hj <;> subst hj
  · exact (tail_iff.mp hr.1.2.2.2.2).2.2.2.2
  · exact (tail_iff.mp hr.1.2.2.2.2).2.2.2.2

/-- The pack of word `k` of store `i` on a run past it. -/
theorem pack_run {x y : TState} (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) x y)
    {i : Fin 8} {k : Fin 4} (hx : 180 ≤ x.pc) (hxk : x.pc ≤ 522 + 6 * i.val + k.val)
    (hy : 522 + 6 * i.val + k.val < y.pc) {a b : Value}
    (ha : y.regs (qDst ⟨8 * i.val + 2 * k.val, by omega⟩) = some a)
    (hb : y.regs (qDst ⟨8 * i.val + 2 * k.val + 1, by omega⟩) = some b) :
    y.regs (747 + 5 * i.val + k.val) = some (joinValue a b) := by
  obtain ⟨hc, hpl⟩ := pack_code i k
  have hp : 522 + 6 * i.val + k.val < 574 := by omega
  obtain ⟨z, z1, -, hz, he, hr, hzy⟩ := run_write (cutB_of (lo := x.pc) hx (by omega)
    (by omega)) (by omega) hp hc hpl h le_rfl hxk hy
  have hq : ∀ n : Fin 64, z.regs (qDst n) = y.regs (qDst n) := fun n =>
    (keep_run (T := [.qh n]) (lo := 522 + 6 * i.val + k.val) (by omega)
      (tag1 (by simp only [tagPc]; omega)) hzy (by omega) (by omega) (.qh n) (by simp)).symm
  obtain rfl := ex_pack ((hq _).trans ha) ((hq _).trans hb) he
  have := keep_run (T := [.qw i k]) (lo := 523 + 6 * i.val + k.val) (by omega)
    (tag1 (by simp only [tagPc]; omega)) hr (by simp [PTX.next, setReg, hz]; omega)
    (by simp [PTX.next, setReg, hz]; omega) (.qw i k) (by simp)
  simp only [Tag.reg] at this
  rw [this]
  simp [PTX.next, setReg]

/-- **The data facts of the query halves and words at a query site**, reached by a local run from
`x` before the zero move of half `lo`: the halves before `lo` hold their values (`hold`), and the
loads from `lo` below `hi` are off. -/
theorem query_land {d' : Data.D} {x y : TState} {lo hi : Nat}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) x y) (hx : 180 ≤ x.pc)
    (hxl : x.pc ≤ 387 + 2 * lo) (hlo : lo ≤ hi) (hhi : hi ≤ 64)
    (hs : d'.c.site = qSiteAt hi) (ha : Ref.Prologue.AtD Q L g w d'.c y)
    (hoff : ∀ n : Fin 64, lo ≤ n.val → n.val < hi →
      queryOn (g % L.block) (n.val / 16) d'.c = false)
    (hold : ∀ n : Fin 64, n.val < lo → y.regs (qDst n) = some (qv L g d' n)) :
    ∀ τ ∈ qTags d'.c.site, y.regs τ.reg = some (tval Q L g d' τ) := by
  have hpc : y.pc = Site.pc (qSiteAt hi) := hs ▸ atD_pc ha
  rw [qSiteAt_pc] at hpc
  have h199 : y.regs 199 = some (.bits 16 0) := zero_at ha (by
    rw [hs]; unfold qSiteAt; split_ifs
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨0, 0, rfl⟩)
  have hall : ∀ n : Fin 64, n.val < hi → y.regs (qDst n) = some (qv L g d' n) := by
    intro n hn
    by_cases hl : n.val < lo
    · exact hold n hl
    · have hz := half_zero h hx (n := n) (by omega) (by split_ifs at hpc <;> omega) h199
      rw [hz]
      simp [qv, hoff n (by omega) hn]
  rw [hs]
  unfold qSiteAt
  split_ifs with hh
  · intro τ hτ
    simp only [qTags, qhs, List.mem_append, List.mem_singleton, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq] at hτ
    rcases hτ with rfl | ⟨n, ⟨-, hn⟩, rfl⟩
    · exact h199
    · exact hall n hn
  · have h64 : hi = 64 := by omega
    subst h64
    intro τ hτ
    simp only [qTags, qhs, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hτ
    rcases hτ with ⟨k, -, rfl⟩ | ⟨n, ⟨-, hn⟩, rfl⟩
    · simp only [Tag.reg, tval]
      exact pack_run (i := 0) h hx (by simp; omega) (by simp at hpc ⊢; omega)
        (hall _ (by simp; omega)) (hall _ (by simp; omega))
    · exact hall n hn

/-! ## The events of the query part keep the data facts -/

/-- The event at a site writes none of its data facts. -/
@[expose] def keepB (s : Site) : Bool :=
  match kernel.code[Site.pc s]? with
  | some ins => (tags s).all fun τ => !(eventWrites ins.op).contains τ.reg
  | none => false

theorem qside_keep : ∀ s, qside s = true → keepB s = true := by
  intro s
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

/-- **A data fact of a site survives its event and the local run after it.** -/
theorem carry_reg {d : Data.D} {t u y : TState} {ins : Instr} {e : Event}
    (hpc : t.pc = Site.pc d.c.site) (hlt : Site.pc d.c.site < 574)
    (hc : kernel.code[Site.pc d.c.site]? = some ins) (hk : keepB d.c.site = true)
    (hf : Fires (Site.pc d.c.site) (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u y) :
    ∀ τ ∈ tags d.c.site, y.regs τ.reg = t.regs τ.reg := by
  obtain ⟨hup, hkept⟩ := event_keep hpc (pc_ge _) hlt.le hf
  intro τ hτ
  rw [keep_run (T := tags d.c.site) (lo := Site.pc d.c.site) (pc_ge _)
    (fun σ hσ => tag_before hσ) hr (by omega) (by omega) τ hτ]
  apply hkept
  simp only [keepB, hc, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.contains_eq_mem, decide_eq_false_iff_not] at hk
  exact hk τ hτ


end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals

end

end

/-! ## Ref.PrologueValsV5Steps -/

section

public section

/-! # The prologue's value machine: the data steps of the query part (pure V5)

The sites whose successor may be a query site or that compute a query fact:

* the preload gate (`Site.bar2`), the last election and the last copy of a preload block
  (`Site.pel b 3`, `Site.ptc b 3`): the next preload block, or the first query site, where the
  halves of the masked loads hold the zero half (`dataStep_bar2`, `dataStep_pel3`,
  `dataStep_ptc3`);
* the query loads (`Site.ldq j`): the loaded half, then the next query site (`dataStep_ldq`);
* the last element of a query store (`Site.stq i 3`): the packed words of the next store
  (`dataStep_stq3`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals
open PTX PTX.Proof PTX.V5 PTX.V5.Core
open Proof.Prologue Proof.Prologue.Data Ref.Prologue

noncomputable section

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

theorem old_q (n : Nat) : oldTags (qSiteAt n) = [.scale] := by
  unfold qSiteAt; split <;> rfl

/-! ## The way into the query part -/

/-- **The data facts after a site before the query part**: its successor keeps its data facts, or
is the first query site. -/
theorem entry_data {d d' : Data.D} {t u y : TState} {ins : Instr} {e : Event}
    (hD : DataAt Q L g d t) (hpc : t.pc = Site.pc d.c.site) (h180 : 180 ≤ Site.pc d.c.site)
    (h387 : Site.pc d.c.site < 386) (hc : kernel.code[Site.pc d.c.site]? = some ins)
    (hk : keepB d.c.site = true)
    (hf : Fires (Site.pc d.c.site) (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u y)
    (ha : Ref.Prologue.AtD Q L g w d'.c y)
    (hv : d'.v = d.v) (hb : d'.c.broadcast = d.c.broadcast) (h1 : d'.c.first = d.c.first)
    (h2 : d'.c.last = d.c.last) (hsc : Tag.scale ∈ tags d.c.site)
    (hsite : (∀ τ ∈ tags d'.c.site, τ ∈ tags d.c.site) ∨
      d'.c.site = querySite (g % L.block) d.c 0) :
    DataAt Q L g d' y := by
  have hcar := carry_reg hpc (by omega) hc hk hf hr
  have hval : ∀ τ, tval Q L g d' τ = tval Q L g d τ := fun τ =>
    tval_congr hv hb (queryOn_congr h1 h2)
  rcases hsite with hsub | hq
  · intro τ hτ
    rw [hcar τ (hsub τ hτ), hD τ (hsub τ hτ), hval]
  · obtain ⟨hi, hhi, -, hqs, hoff⟩ := querySite_spec (g % L.block) d.c 0 (by omega)
    have hs' : d'.c.site = qSiteAt hi := hq.trans hqs
    obtain ⟨hup, -⟩ := event_keep hpc (pc_ge _) (by omega) hf
    intro τ hτ
    rcases List.mem_append.mp hτ with ho | hq'
    · rw [hs', old_q] at ho
      obtain rfl := List.mem_singleton.mp ho
      rw [hcar _ hsc, hD _ hsc, hval]
    · exact query_land (lo := 0) hr (by omega) (by omega) (Nat.zero_le _) hhi hs' ha
        (fun n _ hn => by rw [queryOn_congr h1 h2]; exact hoff n.val (by omega) hn)
        (fun n hn => absurd hn (by omega)) τ hq'

/-- The successor of a site whose event is not a load, a shuffle or an election: the control
successor's site, with the words. -/
theorem go_succ {d d' : Data.D} {e : Event} {s : Site}
    (hn : succ Q L g d e = some (some d')) (hl : ∀ b h, d.c.site ≠ .lb b h)
    (hq : ∀ j, d.c.site ≠ .ldq j)
    (hgo : Ref.Prologue.next Q L g d.c e = some (some {d.c with site := s})) :
    d' = ⟨{d.c with site := s}, d.v⟩ := by
  obtain ⟨c, hc, rfl⟩ := succ_split hn
  rw [hgo] at hc
  rw [record_keep hl hq, ← Option.some.inj (Option.some.inj hc)]

private theorem bar2_sub : ∀ τ ∈ tags (.pb 0 0), τ ∈ tags .bar2 := by decide +kernel

private theorem copy3_sub : ∀ (b : Fin 3) (h : b.val + 1 < 3),
    ∀ τ ∈ tags (.pb ⟨b.val + 1, h⟩ 0), τ ∈ tags (.pel b 3) ∧ τ ∈ tags (.ptc b 3) := by
  decide +kernel

private theorem pel3_sub : ∀ b : Fin 3, ∀ τ ∈ tags (.ptc b 3), τ ∈ tags (.pel b 3) := by
  decide +kernel

private theorem entry_facts : Tag.scale ∈ tags .bar2 ∧ (∀ b : Fin 3, Tag.scale ∈ tags (.pel b 3) ∧
    Tag.scale ∈ tags (.ptc b 3)) ∧ (∀ b : Fin 3, 180 ≤ Site.pc (.pel b 3) ∧
    Site.pc (.pel b 3) < 386 ∧ 180 ≤ Site.pc (.ptc b 3) ∧ Site.pc (.ptc b 3) < 386) := by
  decide +kernel

/-- The site after the last copy of block `b`: the next block, or the first query site. -/
theorem copy3_cases (c : Control.D) (tid n : Nat) (b : Fin 3) :
    (∃ h : b.val + 1 < 3, afterCopy c tid n b 3 = .pb ⟨b.val + 1, h⟩ 0) ∨
      afterCopy c tid n b 3 = querySite tid c 0 := by
  by_cases h1 : b.val + 1 < 3
  · by_cases h2 : (if b.val = 0 then n ≠ 1 else ¬n < 3)
    · exact .inl ⟨h1, by simp only [afterCopy, h1, h2, dite_true, ite_true]⟩
    · exact .inr (by simp only [afterCopy, h1, h2, dite_true, ite_false])
  · exact .inr (by simp only [afterCopy, h1, dite_false])

/-- **The data step of the preload gate.** -/
theorem dataStep_bar2 (hp : Pre Q L m) (d : Data.D) (hs : d.c.site = .bar2) :
    DataStepS Q L g w d := by
  apply dataStep_ctl hp
  intro t e u d' y ins ha hi hc hf hn hr ha' _
  obtain ⟨⟨s, a1, a2, a3, a4, a5⟩, vv⟩ := d
  simp only at hs
  subst hs
  have hgo : ∃ s', Ref.Prologue.next Q L g ⟨.bar2, a1, a2, a3, a4, a5⟩ e =
      some (some ⟨s', a1, a2, a3, a4, a5⟩) ∧ ((∀ τ ∈ tags s', τ ∈ tags .bar2) ∨
        s' = querySite (g % L.block) ⟨.bar2, a1, a2, a3, a4, a5⟩ 0) := by
    simp only [Ref.Prologue.next]
    split_ifs
    · exact ⟨_, rfl, .inr rfl⟩
    · exact ⟨_, rfl, .inl bar2_sub⟩
  obtain ⟨s', hnx, hsite⟩ := hgo
  obtain rfl := go_succ (s := s') hn (by nofun) (by nofun) hnx
  exact entry_data ha.2 (atD_pc ha.1) (show 180 ≤ Site.pc .bar2 by decide)
    (show Site.pc .bar2 < 386 by decide) hc (qside_keep _ rfl) hf hr ha'
    rfl rfl rfl rfl entry_facts.1 hsite

/-- **The data step of the last election of a preload block.** -/
theorem dataStep_pel3 (hp : Pre Q L m) (b : Fin 3) (d : Data.D) (hs : d.c.site = .pel b 3) :
    DataStepS Q L g w d := by
  apply dataStep_ctl hp
  intro t e u d' y ins ha hi hc hf hn hr ha' _
  obtain ⟨hv, hb, h1, h2, hsite⟩ := elect_succ hs hn
  have hpc := atD_pc ha.1
  obtain ⟨-, hsc, -⟩ := entry_facts
  refine entry_data ha.2 hpc (by rw [hs]; exact (entry_facts.2.2 b).1)
    (by rw [hs]; exact (entry_facts.2.2 b).2.1) hc (qside_keep _ (by rw [hs]; rfl)) hf hr ha'
    hv hb h1 h2 (by rw [hs]; exact (hsc b).1) ?_
  rcases hsite with h' | h'
  · exact .inl (by rw [h', hs]; exact pel3_sub b)
  · rw [h']
    rcases copy3_cases d.c (g % L.block) (preload Q.splits ((L.ctaidOf (g / L.block)).get .x) d.c)
      b with ⟨h3, h4⟩ | h4
    · exact .inl (by rw [h4, hs]; exact fun τ hτ => (copy3_sub b h3 τ hτ).1)
    · exact .inr h4

/-- **The data step of the last copy of a preload block.** -/
theorem dataStep_ptc3 (hp : Pre Q L m) (b : Fin 3) (d : Data.D) (hs : d.c.site = .ptc b 3) :
    DataStepS Q L g w d := by
  apply dataStep_ctl hp
  intro t e u d' y ins ha hi hc hf hn hr ha' _
  obtain ⟨-, hsc, -⟩ := entry_facts
  have hpc := atD_pc ha.1
  obtain ⟨⟨s, a1, a2, a3, a4, a5⟩, vv⟩ := d
  simp only at hs
  subst hs
  obtain rfl := go_succ hn (by nofun) (by nofun) rfl
  refine entry_data ha.2 hpc (entry_facts.2.2 b).2.2.1 (entry_facts.2.2 b).2.2.2 hc
    (qside_keep _ rfl) hf hr ha' rfl rfl rfl rfl (hsc b).2 ?_
  rcases copy3_cases ⟨.ptc b 3, a1, a2, a3, a4, a5⟩ (g % L.block)
    (preload Q.splits ((L.ctaidOf (g / L.block)).get .x) ⟨.ptc b 3, a1, a2, a3, a4, a5⟩) b with
    ⟨h3, h4⟩ | h4
  · exact .inl (by rw [h4]; exact fun τ hτ => (copy3_sub b h3 τ hτ).2)
  · exact .inr h4

/-! ## The query loads -/

/-- A state with a fault performs no local step. -/
theorem rtg_fault {u y : TState} {f : Fault} (hf : u.fault = some f)
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u y) : y = u := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨x, hx, -⟩
  · rfl
  · unfold Tau out at hx
    simp [hf] at hx

private theorem ldq_scale (j : Fin 64) : Tag.scale ∈ tags (.ldq j) := by
  simp [tags, oldTags, pos]

private theorem ldq_half {j : Fin 64} {n : Fin 64} (h : n.val < j.val) :
    Tag.qh n ∈ tags (.ldq j) := by
  simp only [tags, qTags, qhs, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq, List.mem_singleton, reduceCtorEq, false_or]
  exact .inr ⟨n, ⟨Nat.zero_le _, h⟩, rfl⟩

/-- **The data step of query load `j`**: the loaded half, the zero halves of the masked loads up to
the next query site, and the packed words of the first store. -/
theorem dataStep_ldq (hp : Pre Q L m) (j : Fin 64) (d : Data.D) (hs : d.c.site = .ldq j) :
    DataStepS Q L g w d := by
  apply dataStep_ctl hp
  intro t e u d' y ins ha hi hc hf hn hr ha' _
  have hpc := atD_pc ha.1
  have hk := qside_keep _ (show qside d.c.site = true by rw [hs]; rfl)
  have hcar := carry_reg hpc (by rw [hs]; simp only [Site.pc]; omega) hc hk hf hr
  have hD := ha.2
  have hon : queryOn (g % L.block) (j.val / 16) d.c = true := by
    have := hi.1
    simp only [Ref.Prologue.Inv, hs] at this
    exact this
  obtain ⟨R0, -, hsub, hacc, -⟩ := ha.1
  obtain ⟨⟨s, a1, a2, a3, a4, a5⟩, vv⟩ := d
  simp only at hs
  subst hs
  obtain rfl : ins = qLoad j.val := by rw [q_code] at hc; exact (Option.some.inj hc).symm
  obtain ⟨acc, bs, rfl, rfl⟩ := load_fires rfl rfl rfl rfl rfl rfl hf
  obtain ⟨c, hc', rfl⟩ := succ_split hn
  simp only [Ref.Prologue.next] at hc'
  obtain rfl := Option.some.inj (Option.some.inj hc')
  obtain ⟨hi', hhi, hjhi, hq, hoff⟩ := after_site ⟨.ldq j, a1, a2, a3, a4, a5⟩ (g % L.block) j
  have hdst : (if j.val = 0 then 198 else 199 + j.val) = qDst j := rfl
  cases hv : rebuild 3 bs with
  | error f =>
    exfalso
    have := rtg_fault (afterLoad_fault hv) hr
    have h2 := atD_fault ha'
    rw [this, afterLoad_fault hv] at h2
    cases h2
  | ok v =>
    have hu := afterLoad_ok (d := if j.val = 0 then 198 else 199 + j.val) hsub hacc hv
    change Relation.ReflTransGen _ (afterLoad t [if j.val = 0 then 198 else 199 + j.val] bs) y
      at hr
    rw [hu] at hr
    have hup : (({ setReg t (if j.val = 0 then 198 else 199 + j.val) v with
        pc := t.pc + 1, sub := 0, acc := [] } : TState)).pc = 389 + 2 * j.val := by
      simp only [hpc, Site.pc]; omega
    have hlv : loadVal bs = v := by simp [loadVal, hv, Except.toOption]
    intro τ hτ
    rcases List.mem_append.mp hτ with ho | hq'
    · simp only at ho
      rw [hq, old_q] at ho
      obtain rfl := List.mem_singleton.mp ho
      rw [hcar _ (ldq_scale j), hD _ (ldq_scale j)]
      rfl
    · refine query_land (lo := j.val + 1) hr (by omega) (by omega) (by omega) hhi hq ha'
        (fun n h1 h2 => ?_) (fun n hn => ?_) τ hq'
      · rw [queryOn_congr rfl rfl]
        exact hoff n.val (by omega) h2
      · by_cases hnj : n = j
        · subst hnj
          have := keep_run (T := [.qh n]) (lo := 388 + 2 * n.val) (by omega)
            (tag1 (by simp only [tagPc]; omega)) hr (by omega) (by omega) (.qh n) (by simp)
          simp only [Tag.reg] at this
          rw [this]
          simp only [setReg, hdst, Function.update_self, qv, record, hlv]
          simp [show queryOn (g % L.block) (n.val / 16) ⟨afterQuery ⟨.ldq n, a1, a2, a3, a4, a5⟩
            (g % L.block) n, a1, a2, a3, a4, a5⟩ = true from hon]
        · have hlt : n.val < j.val := by
            have : n.val ≠ j.val := fun e => hnj (Fin.ext e)
            omega
          have h1 := hcar _ (ldq_half hlt)
          have h2 := hD _ (ldq_half hlt)
          simp only [Tag.reg] at h1 h2
          rw [h1, h2]
          simp only [tval, qv, record, Function.update_of_ne hnj]
          rfl

/-! ## The query stores -/

private theorem stq_tags (i : Fin 8) (h : i.val + 1 < 8) :
    ∀ τ ∈ tags (.stq ⟨i.val + 1, h⟩ 0), (∃ k, τ = .qw ⟨i.val + 1, h⟩ k) ∨ τ ∈ tags (.stq i 3) := by
  revert i; decide +kernel

private theorem stq_half (i : Fin 8) (n : Fin 64) (h : 8 * (i.val + 1) ≤ n.val) :
    Tag.qh n ∈ tags (.stq i 3) := by
  simp only [tags, qTags, qhs, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  exact .inr (.inr ⟨n, ⟨h, n.isLt⟩, rfl⟩)

private theorem fnc1_tags (i : Fin 8) : ∀ τ ∈ tags .fnc1, τ ∈ tags (.stq i 3) := by
  revert i; decide +kernel

/-- **The data step of the last element of query store `i`**: the packed words of the next
store. -/
theorem dataStep_stq3 (hp : Pre Q L m) (i : Fin 8) (d : Data.D) (hs : d.c.site = .stq i 3) :
    DataStepS Q L g w d := by
  apply dataStep_ctl hp
  intro t e u d' y ins ha hi hc hf hn hr ha' _
  have hpc := atD_pc ha.1
  have hk := qside_keep _ (show qside d.c.site = true by rw [hs]; rfl)
  have hlt : Site.pc d.c.site < 574 := by rw [hs]; simp only [Site.pc]; omega
  have hcar := carry_reg hpc hlt hc hk hf hr
  obtain ⟨hup, -⟩ := event_keep hpc (pc_ge _) hlt.le hf
  have hD := ha.2
  obtain ⟨⟨s, a1, a2, a3, a4, a5⟩, vv⟩ := d
  simp only at hs
  subst hs
  obtain rfl := go_succ hn (by nofun) (by nofun) rfl
  have hval : ∀ τ, tval Q L g ⟨⟨Ref.Prologue.afterStore i 3, a1, a2, a3, a4, a5⟩, vv⟩ τ =
      tval Q L g ⟨⟨.stq i 3, a1, a2, a3, a4, a5⟩, vv⟩ τ := fun τ =>
    tval_congr rfl rfl (queryOn_congr rfl rfl)
  by_cases hi8 : i.val + 1 < 8
  · have hst : Ref.Prologue.afterStore i 3 = .stq ⟨i.val + 1, hi8⟩ 0 := by
      simp [Ref.Prologue.afterStore, hi8]
    have hy : y.pc = 532 + 6 * i.val := by
      have := atD_pc ha'
      simp only [hst, Site.pc] at this
      omega
    intro τ hτ
    simp only [hst] at hτ
    rcases stq_tags i hi8 τ hτ with ⟨k, rfl⟩ | hτ'
    · have hx : ∀ b : Fin 2, y.regs (qDst ⟨8 * (i.val + 1) + 2 * k.val + b.val, by omega⟩) =
          some (qv L g ⟨⟨.stq ⟨i.val + 1, hi8⟩ 0, a1, a2, a3, a4, a5⟩, vv⟩
            ⟨8 * (i.val + 1) + 2 * k.val + b.val, by omega⟩) := by
        intro b
        have hm := stq_half i ⟨8 * (i.val + 1) + 2 * k.val + b.val, by omega⟩ (by simp; omega)
        have h1 := hcar _ hm
        have h2 := hD _ hm
        simp only [Tag.reg] at h1 h2
        rw [h1, h2]
        simp only [tval, qv]
        rfl
      simp only [Tag.reg, tval, hst]
      exact pack_run (i := ⟨i.val + 1, hi8⟩) (k := k) hr (by simp [Site.pc] at hup; omega)
        (by simp [Site.pc] at hup ⊢; omega) (by simp; omega) (hx 0) (hx 1)
    · rw [hcar τ hτ', hD τ hτ', ← hval, hst]
  · have hst : Ref.Prologue.afterStore i 3 = .fnc1 := by
      simp [Ref.Prologue.afterStore, hi8]
    intro τ hτ
    simp only [hst] at hτ
    rw [hcar τ (fnc1_tags i τ hτ), hD τ (fnc1_tags i τ hτ), ← hval, hst]


end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals

end

end

/-! ## Ref.SoftmaxValsV5Der -/

section

public section

/-! # The derived constants over the softmax value machine (`Ref/SoftmaxValsV5Der.lean`)

The derived constants' facts `DerAt` (`Ref/SoftmaxVals.lean`) after every step of the value
machine `machine e L g R0` (`derStep`):

* the entry barrier (pc 575) starts a run from pc 576 with its inputs (`BarStart`): its first
  stop is the first preload (pc 680) or a loop site;
* the preloads keep the registers `derPreKeys` (the closed pcs `preIvs`); the last preload starts
  a run from pc 807 over the first preload's registers;
* the sites of the loop keep the registers `derLoopKeys` (the closed pcs `loopIvs`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost Plain writesOf insAt)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-- **The derived constants' step** of a state: from a state with its facts, every stop of the
successor holds the successor's facts, or the run after the event is dead. -/
@[expose] def DerStep (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D) :
    Prop :=
  ∀ ⦃t ev u d'⦄ (ins : Instr), (machine e L g R0).AtD d t →
    Control.Inv e (g % L.block) d.c → Ref.Softmax.EntryRegs e L g R0 →
    t.regs 482 = some e.prior → DerAt e L g d t.regs →
    kernel.code[(machine e L g R0).pc d]? = some ins →
    Fires ((machine e L g R0).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
    succ e L g d ev = some (some d') →
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → DerAt e L g d' t'.regs) ∨
    Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u

theorem preSnap_congr {R R' : Nat → Option Value} (h : PreSnap e L g R)
    (hk : ∀ r ∈ derPreKeys, R' r = R r) : PreSnap e L g R' := by
  obtain ⟨s0, s1, h0, hr, hpc, hR⟩ := h
  exact ⟨s0, s1, h0, hr, hpc, fun r hr' => (hk r hr').trans (hR r hr')⟩

theorem loopSnap_congr {R R' : Nat → Option Value} (h : LoopSnap e L g R)
    (hk : ∀ r ∈ derLoopKeys, R' r = R r) : LoopSnap e L g R' := by
  obtain ⟨s0, s1, h0, hr, hpc, hR⟩ := h
  exact ⟨s0, s1, h0, hr, hpc, fun r hr' => (hk r hr').trans (hR r hr')⟩

/-! ## Sites that keep the constants -/

/-- **The step of a site whose run keeps `keep`**, the successor's facts following from the
state's on `keep`. -/
theorem der_keep {d : D} {ins : Instr} (ivs : List (Nat × Nat)) (keep : List Nat)
    (hcode : kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins) (hev : evB ins.op = true)
    (hc : Closed ivs keep = true) (h1 : okPc ivs (Ref.Softmax.Site.pc d.c.site + 1) = true)
    (hw : keep.all (fun r => !(writesOf ins.op).contains r) = true)
    (hsub : ∀ ev d', succ e L g d ev = some (some d') → ∀ R R' : Nat → Option Value,
      DerAt e L g d R → (∀ r ∈ keep, R' r = R r) → DerAt e L g d' R') :
    DerStep e L g R0 d := by
  intro t ev u d' ins' hat _ _ _ hD hc' hf hn
  obtain rfl : ins' = ins := Option.some.inj (hc'.symm.trans hcode)
  obtain ⟨⟨hpc, hs, ha, hft, -⟩, -⟩ := hat
  have hev' : EvPost t (writesOf ins'.op) u := callbackFrame_fires (ev_of hev ⟨hs, ha, hft⟩) hf
  rcases hev' with ⟨f, hfu⟩ | ⟨hupc, hus, hua, -, hreg⟩
  · exact .inr ⟨u, f, .refl, by simp [out, hfu]⟩
  · refine .inl fun t' hr _ => hsub ev d' hn _ _ hD fun r hr' => ?_
    have hok : okPc ivs u.pc = true := by
      rw [hupc, hpc]; exact h1
    have hnw : r ∉ writesOf ins'.op := by
      have := List.all_eq_true.mp hw r hr'
      simpa using this
    rw [closed_run hc hok hus hua hr r hr', hreg r hnw]

private theorem pre_der_checks : ∀ j : Fin 64,
    (Ref.Softmax.slook (680 + 2 * j.val)).isSome = true ∧
    evB (insAt (680 + 2 * j.val)).op = true ∧ okPc preIvs (680 + 2 * j.val + 1) = true ∧
    (derPreKeys.all fun r => !(writesOf (insAt (680 + 2 * j.val)).op).contains r) = true := by
  decide +kernel

private theorem pre_der_closed : Closed preIvs derPreKeys = true := by decide +kernel

theorem der_pre {d : D} {j : Fin 64} (hs : d.c.site = .pre j) (h : j.val + 1 < 64) :
    DerStep e L g R0 d := by
  obtain ⟨h1, h2, h3, h5⟩ := pre_der_checks j
  have hpc : Ref.Softmax.Site.pc d.c.site = 680 + 2 * j.val := by rw [hs]; rfl
  refine der_keep preIvs derPreKeys (by rw [hpc]; exact Ref.Softmax.code_at h1) h2
    pre_der_closed (by rw [hpc]; exact h3) h5 ?_
  intro ev d' hn R R' hD hk
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  simp only [Control.next, hs, h, ↓reduceDIte, Option.some.injEq] at hnc
  subst hnc
  unfold DerAt at hD ⊢
  rw [hs] at hD
  exact preSnap_congr hD hk

/-- The sites of the loop. -/
@[expose] def derLoopB : Site → Bool
  | .setMaxReg | .bar0 | .pre _ | .epilogue => false
  | _ => true

/-- The sites before the loop. -/
@[expose] def derPreB : Site → Bool
  | .setMaxReg | .bar0 | .pre _ => true
  | _ => false

private theorem next_noPre {c c' : Control.D} {ev : Event} (hl : derLoopB c.site = true)
    (h : Control.next e L g c ev = some (some c')) : derPreB c'.site = false := by
  have hloop : ∀ t i, derPreB (Control.loopSite e t i) = false := by
    intro t i
    unfold Control.loopSite
    split_ifs <;> rfl
  unfold Control.next at h
  cases hs : c.site <;> rw [hs] at h hl <;> simp only [derLoopB] at hl <;> (try cases hl) <;>
    dsimp only at h
  all_goals
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (simp only [Option.some.injEq] at h; subst h; first | rfl | exact hloop _ _)

theorem der_loop_succ {d d' : D} {ev : Event} {R : Nat → Option Value}
    (hl : derLoopB d.c.site = true) (hn : succ e L g d ev = some (some d'))
    (h : LoopSnap e L g R) : DerAt e L g d' R := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hp := next_noPre hl hnc
  unfold DerAt
  split <;> simp_all [derPreB]

/-- The local pcs of the loop. -/
@[expose] def loopIvs : List (Nat × Nat) := [(943, 1388), (2560, 6)]

/-- The checks of a site of the loop. -/
@[expose] def loopOk (pc : Nat) : Bool :=
  (Ref.Softmax.slook pc).isSome && evB (insAt pc).op && okPc loopIvs (pc + 1) &&
    derLoopKeys.all (fun r => !(writesOf (insAt pc).op).contains r)

/-- The pcs of the sites of the loop. -/
@[expose] def loopPcs : List Nat :=
  [1257, 1261, 1265, 1298, 1838, 2234, 2239, 2241, 2242, 2244, 2246, 2248, 2250, 2251, 2252,
    2253, 2255, 2260, 2261, 2326, 2328, 2329, 999, 1009, 1010, 1012, 1013] ++
    (List.range 64).map (1124 + 2 * ·)

private theorem loop_closed : Closed loopIvs derLoopKeys = true := by decide +kernel

private theorem loop_oks : loopPcs.all loopOk = true := by decide +kernel

theorem der_loop {d : D} {s : Site} (hs : d.c.site = s) (hl : derLoopB s = true) :
    DerStep e L g R0 d := by
  have hm : Ref.Softmax.Site.pc s ∈ loopPcs := by
    cases s with
    | nxt j =>
      simp only [loopPcs, Ref.Softmax.Site.pc, List.mem_append, List.mem_map, List.mem_range]
      exact .inr ⟨j.val, j.isLt, rfl⟩
    | _ => simp_all [derLoopB, loopPcs, Ref.Softmax.Site.pc]
  have hok := List.all_eq_true.mp loop_oks _ hm
  simp only [loopOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  subst hs
  refine der_keep loopIvs derLoopKeys (Ref.Softmax.code_at h1) h2 loop_closed h3 h4 ?_
  intro ev d' hn R R' hD hk
  have hD' : LoopSnap e L g R := by
    unfold DerAt at hD
    split at hD <;> simp_all [derLoopB]
  exact der_loop_succ hl hn (loopSnap_congr hD' hk)

/-! ## The starts of the runs -/

theorem der_setMaxReg {d : D} (hs : d.c.site = .setMaxReg) : DerStep e L g R0 d := by
  intro t ev u d' ins _ _ _ _ _ _ _ hn
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  simp only [Control.next, hs, Option.some.injEq] at hnc
  subst hnc
  exact .inl fun _ _ _ => trivial

theorem der_epilogue {d : D} (hs : d.c.site = .epilogue) : DerStep e L g R0 d := by
  intro t ev u d' ins _ _ _ _ _ _ _ hn
  obtain ⟨c', hnc, -⟩ := succ_inv hn
  simp [Control.next, hs] at hnc

/-- The facts at a stop of a loop site. -/
theorem der_loop_stop {d' : D} {s0 t' : TState} (hl : loopB d'.c.site)
    (h0 : LoopStart e L g s0) (hr : RunTo L g s0 t') (hpc : t'.pc = Ref.Softmax.Site.pc d'.c.site) :
    DerAt e L g d' t'.regs := by
  unfold DerAt
  rcases hl with h | h | h <;> rw [h] at hpc ⊢
  · exact ⟨s0, t', h0, hr, by rw [hpc]; decide, fun _ _ => rfl⟩
  · exact ⟨s0, t', h0, hr, by rw [hpc]; decide, fun _ _ => rfl⟩
  · trivial

theorem loopSite_loopB (n i : Nat) : loopB (Control.loopSite e n i) := by
  simp only [loopB, Control.loopSite]
  split_ifs <;> simp

theorem der_bar0 {d : D} (hs : d.c.site = .bar0) : DerStep e L g R0 d := by
  intro t ev u d' ins hat hi hE h482 _ hc hf hn
  have hpc : t.pc = 575 := by rw [hat.1.1, hs]; rfl
  have hcode : kernel.code[Ref.Softmax.Site.pc d.c.site]? =
      some ⟨none, .barSync (.imm 1) false⟩ :=
    hs ▸ (by kernel_rfl : kernel.code[575]? = some ⟨none, .barSync (.imm 1) false⟩)
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hu : u = PTX.next t := Option.some.inj hf.2
  subst u
  have h525 := hat.2 (entryFact L) (by change _ ∈ dFS L d.c.site d.v; rw [hs]; simp [dFS])
  obtain ⟨h462, h481, -⟩ := Ref.Softmax.input_regs hE hat.1.2.2.2.2.1
  have hb : BarStart e L g (PTX.next t) :=
    ⟨by simp [PTX.next, hpc], hat.1.2.1, hat.1.2.2.1, hat.1.2.2.2.1, h462, h481, h482, h525⟩
  by_cases hdead : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g)
      (PTX.next t)
  · exact .inr hdead
  refine .inl fun t' hr hst => ?_
  have hgood : ∀ f, out kernel Assumptions.all L g t' ≠ .ev (.ub f) :=
    fun f h => hdead ⟨t', f, hr, h⟩
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hstop := control_stop_pc hE hat.1 hi hc hf hnc hr hst hgood
  simp only [Control.next, hs, Option.some.injEq] at hnc
  subst c'
  by_cases hp : Control.preEnabled e (g % L.block) = true
  · simp only [hp, ↓reduceIte] at hstop
    unfold DerAt
    simp only [hp, ↓reduceIte]
    exact ⟨_, t', hb, ⟨hr, hst, hgood⟩, hstop, fun _ _ => rfl⟩
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hstop
    refine der_loop_stop (d' := ⟨_, _⟩) ?_ (.inl hb) ⟨hr, hst, hgood⟩ ?_
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact loopSite_loopB _ _
    · simpa only [hp, Bool.false_eq_true, ↓reduceIte] using hstop

private theorem pre63_der_facts : (Ref.Softmax.slook 806).isSome = true ∧
    evB (insAt 806).op = true ∧
    (derPreKeys.all fun r => !(writesOf (insAt 806).op).contains r) = true := by
  decide +kernel

theorem der_pre63 {d : D} (hs : d.c.site = .pre 63) : DerStep e L g R0 d := by
  obtain ⟨hcode, hev, hw⟩ := pre63_der_facts
  intro t ev u d' ins hat hi hE _ hD hc hf hn
  have hpc0 : Ref.Softmax.Site.pc d.c.site = 806 := by rw [hs]; rfl
  have hc0 := hc
  have hf0 := hf
  change kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins at hc
  rw [hpc0, Ref.Softmax.code_at hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  change Fires (Ref.Softmax.Site.pc d.c.site) _ ev (some u) at hf
  rw [hpc0] at hf
  obtain ⟨⟨hpc, hs0, ha0, hft, -⟩, -⟩ := id hat
  have hev' : EvPost t (writesOf (insAt 806).op) u :=
    callbackFrame_fires (ev_of hev ⟨hs0, ha0, hft⟩) hf
  rcases hev' with ⟨f, hfu⟩ | ⟨hupc, hus, hua, hfu, hreg⟩
  · exact .inr ⟨u, f, .refl, by simp [out, hfu]⟩
  by_cases hdead : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u
  · exact .inr hdead
  refine .inl fun t' hr hst => ?_
  have hgood : ∀ f, out kernel Assumptions.all L g t' ≠ .ev (.ub f) :=
    fun f h => hdead ⟨t', f, hr, h⟩
  have hPre : PreSnap e L g t.regs := by
    unfold DerAt at hD
    rw [hs] at hD
    exact hD
  have hst0 : LoopStart e L g u := by
    refine .inr ⟨by rw [hupc, hpc, hpc0], hus, hua, hfu, preSnap_congr hPre fun r hr' => ?_⟩
    have := List.all_eq_true.mp hw r hr'
    exact hreg r (by simpa using this)
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hstop := control_stop_pc hE hat.1 hi hc0 hf0 hnc hr hst hgood
  simp only [Control.next, hs, Option.some.injEq] at hnc
  subst c'
  exact der_loop_stop (d' := ⟨_, _⟩) (loopSite_loopB _ _) hst0 ⟨hr, hst, hgood⟩ hstop

/-! ## Steps -/

/-- **The derived constants' step of every state.** -/
theorem derStep (d : D) : DerStep e L g R0 d := by
  obtain ⟨⟨s, i, h⟩, v⟩ := d
  cases s with
  | setMaxReg => exact @der_setMaxReg e L g R0 _ rfl
  | bar0 => exact @der_bar0 e L g R0 _ rfl
  | pre j =>
    rcases Nat.lt_or_ge (j.val + 1) 64 with hj | hj
    · exact @der_pre e L g R0 _ _ rfl hj
    · obtain rfl : j = 63 := Fin.ext (by omega)
      exact @der_pre63 e L g R0 _ rfl
  | epilogue => exact @der_epilogue e L g R0 _ rfl
  | _ => exact der_loop rfl rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

/-! ## Ref.SoftmaxValsV5Words -/

section

public section

/-! # The bias words over the softmax value machine (`Ref/SoftmaxValsV5Words.lean`)

The bias words' facts `wF` (`Ref/SoftmaxVals.lean`): the preloads' words (registers 263 to 326),
the loop's words (332, 334 to 396) and the 32 packs of the words of the round before (1916 to
1947). `wordsStep` proves that they hold after every step of the value machine.

The paths that move the words (`wIvs`): after the entry barrier (pc 575) and after the last
preload (pc 806) the thread sets the preloads' defaults (pcs 679 + 2k), packs the preloads'
words (816 to 847) and sets the loop's defaults (1122, 1123 + 2k); after the round's barrier
(1012) or arrival (1013) it packs the loop's words (1014 to 1045). A table (`wKeys`, `wV1`,
`wV2`) gives the facts at each position of such a path (`tab_run`); the other sites keep the
words (closed sets of pcs). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost Plain writesOf insAt hooks)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-! ## The moves -/

/-- **A move** writes its outcome on the values of its sources. -/
theorem wsp_exec {t : TState} {sp : WSp} (V : Nat → Value)
    (hemu : Assumptions.emuSites.contains t.pc = false)
    (hs : ∀ r ∈ sp.srcs, t.regs r = some (V r)) :
    execLocalA Assumptions.all L g t sp.op =
      (sp.out V).map fun v => PTX.next (setReg t sp.dst v) := by
  rw [Ref.Softmax.execLocalA_plain hemu (by cases sp <;> rfl)]
  cases sp with
  | mv d s =>
    have h := hs s (by simp [WSp.srcs])
    simp only [WSp.op, WSp.out, WSp.dst, mv16Op, execLocal, Op.rule, MoveInstr.rule, execMove,
      readValue, mv16E]
    by_cases hb : (V s).bytes = 2 <;>
      simp [hb, Except.map, DType.width, readReg, h, bind, Except.bind, pure, Except.pure, throw,
        throwThe, MonadExceptOf.throw]
  | mi d =>
    simp only [WSp.op, WSp.out, WSp.dst, mi16Op, execLocal, Op.rule, MoveInstr.rule, execMove,
      readValue]
    simp [Except.map, dflt, readBits, truncBits, DType.width, pure, Except.pure, Value.bytes,
      bind, Except.bind]
  | pk d a b =>
    have ha := hs a (by simp [WSp.srcs])
    have hb := hs b (by simp [WSp.srcs])
    simp only [WSp.op, WSp.out, WSp.dst, pack32Op, execLocal, Op.rule, MoveInstr.rule, execMove,
      readValue, pack32E, List.getD_cons_zero, List.getD_cons_succ]
    by_cases h : (V a).bytes = 2 ∧ (V b).bytes = 2 <;>
      simp [h, Except.map, DType.width, readReg, ha, hb, bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw]

/-! ## The table of a path -/

/-- The values of the table at a position: the loop's words are zero from pc 1123. -/
@[expose] def wVal (ws : Nat → Value) (pc : Nat) : Nat → Value :=
  if wPost pc then wV2 ws else wV1 ws

/-- **The table holds at a state**: every register of its position has its value. -/
@[expose] def TabW (k : WK) (ws : Nat → Value) (t : TState) : Prop :=
  ∀ r ∈ wKeys k t.pc, t.regs r = some (wVal ws t.pc r)

/-- A step of the table from `pc` to `a` that writes `w`: `a` is on the path, its registers are
`pc`'s, none written, and the phase of the values is the same. -/
@[expose] def stepOk (k : WK) (pc a : Nat) (w : List Nat) : Bool :=
  okPc (wIvs k) a && (wKeys k a).all (wKeys k pc).contains &&
    (wKeys k a).all (fun r => !w.contains r) && (wPost a == wPost pc)

/-- The instruction is the move's. -/
@[expose] def spOk : WSp → Op → Bool
  | .mv d s, .move ⟨.scalar, .int .u 16, [some d'], [.reg s']⟩ => d' == d && s' == s
  | .mi d, .move ⟨.scalar, .int .b 16, [some d'], [.imm 0]⟩ => d' == d
  | .pk d a b, .move ⟨.pack, .int .b 32, [some d'], [.reg a', .reg b']⟩ =>
    d' == d && a' == a && b' == b
  | _, _ => false

theorem spOk_eq {sp : WSp} {op : Op} (h : spOk sp op = true) : op = sp.op := by
  unfold spOk at h
  split at h <;> simp_all [WSp.op, mv16Op, mi16Op, pack32Op]

/-- The check of a move at `pc`. -/
@[expose] def moveOk (k : WK) (pc : Nat) (ins : Instr) (sp : WSp) : Bool :=
  ins.guard.isNone && spOk sp ins.op && (hooks pc).isNone &&
    !Assumptions.emuSites.contains pc && okPc (wIvs k) (pc + 1) &&
    (wKeys k (pc + 1)).all (fun r => r == sp.dst || (wKeys k pc).contains r) &&
    sp.srcs.all (wKeys k pc).contains && (pc == 1122 || wPost (pc + 1) == wPost pc) &&
    (pc != 1122 || (wKeys k 1123).all fun r => !(r == 332 || (334 ≤ r && r < 397)))

/-- The check of an instruction of the path. -/
@[expose] def tabIns (k : WK) (pc : Nat) (ins : Instr) : Bool :=
  (ins.guard.isNone || stepOk k pc (pc + 1) []) &&
  (!ins.op.isLocal ||
    match wSpec pc with
    | some sp => moveOk k pc ins sp
    | none =>
      (match ins.op with
        | .bra target _ => stepOk k pc target (Proof.writesRegs ins.op)
        | .brx .. => false
        | _ => stepOk k pc (pc + 1) (Proof.writesRegs ins.op)) &&
      match hooks pc with
      | none => true
      | some h => stepOk k pc h.stop h.writes)

/-- **The check of a path**, interval by interval. -/
@[expose] def TabOk (k : WK) : Bool :=
  (wIvs k).all fun x => (((kernel.code.drop x.1).take x.2).zipIdx x.1).all fun p =>
    tabIns k p.2 p.1

theorem tabOk_a : TabOk .a = true := by decide +kernel
theorem tabOk_p : TabOk .p = true := by decide +kernel
theorem tabOk_b : TabOk .b = true := by decide +kernel

theorem tabOk (k : WK) : TabOk k = true := by
  cases k
  exacts [tabOk_a, tabOk_p, tabOk_b]

private theorem tab_at {k : WK} {pc : Nat} {ins : Instr} (hi : inIvs (wIvs k) pc = true)
    (hcode : kernel.code[pc]? = some ins) : tabIns k pc ins = true := by
  simp only [inIvs, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨a, n⟩, hm, h1, h2⟩ := hi
  have hall := List.all_eq_true.mp (tabOk k) _ hm
  refine List.all_eq_true.mp hall (ins, pc) ?_
  apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
  refine ⟨h1, ?_⟩
  simp only at h2
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le h1]
  exact hcode

private theorem not_mem_of_all {keep l : List Nat} (h : keep.all (fun r => !l.contains r) = true)
    {r : Nat} (hr : r ∈ keep) : r ∉ l := by
  intro hm
  have := List.all_eq_true.mp h r hr
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hm] at this
  cases this

/-- A step of the table keeps it. -/
private theorem step_keep {k : WK} {ws : Nat → Value} {pc : Nat} {w : List Nat} {s s' : TState}
    (hok : stepOk k pc s'.pc w = true) (hpc : s.pc = pc) (hT : TabW k ws s)
    (hreg : ∀ r, r ∉ w → s'.regs r = s.regs r) :
    okPc (wIvs k) s'.pc = true ∧ TabW k ws s' := by
  simp only [stepOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  refine ⟨h1, fun r hr => ?_⟩
  have hr' : r ∈ wKeys k s.pc := by
    rw [hpc]; exact List.contains_iff_mem.mp (List.all_eq_true.mp h2 r hr)
  rw [hreg r (not_mem_of_all h3 hr), hT r hr', hpc]
  simp only [wVal, h4]

set_option maxRecDepth 100000 in
/-- **The values of the table after a move**. -/
theorem wval5 {k : WK} {ws : Nat → Value} {pc : Nat} {sp : WSp} (h : wSpec pc = some sp)
    (hws : 679 ≤ pc → pc < 807 → inIvs (wIvs k) pc = true → ∀ i, ws i = dflt)
    (hin : inIvs (wIvs k) pc = true) (hp : pc = 1122 ∨ wPost (pc + 1) = wPost pc)
    (hn : pc ≠ 1122 ∨ ∀ r ∈ wKeys k 1123, ¬(r = 332 ∨ 334 ≤ r ∧ r < 397)) {v : Value}
    (hv : sp.out (wVal ws pc) = .ok v) :
    ∀ r ∈ wKeys k (pc + 1), wVal ws (pc + 1) r = if r = sp.dst then v else wVal ws pc r := by
  intro r hr
  unfold wSpec at h
  split_ifs at h with h1 h2 h3 h4 h5
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = false := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = false := by simp [wPost]; omega
    simp only [wVal, e0, e1, Bool.false_eq_true, ↓reduceIte, WSp.dst]
    simp only [WSp.out, wVal, e0, Bool.false_eq_true, ↓reduceIte, wV1_199, mv16E,
      dflt_bytes] at hv
    split_ifs with hd
    · have : r = 263 + (pc - 679) / 2 := hd
      subst this
      rw [wV1_pre ws (by omega), hws h1.1 h1.2.1 hin]
      simpa using hv
    · rfl
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = false := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = false := by simp [wPost]; omega
    simp only [wVal, e0, e1, Bool.false_eq_true, ↓reduceIte, WSp.dst]
    simp only [WSp.out, wVal, e0, Bool.false_eq_true, ↓reduceIte] at hv
    split_ifs with hd
    · have : r = 1916 + (pc - 816) := hd
      subst this
      rw [wV1_pack ws (by omega), ← wV1_pre ws (show 2 * (pc - 816) < 64 by omega),
        ← wV1_pre ws (show 2 * (pc - 816) + 1 < 64 by omega),
        show 263 + (2 * (pc - 816) + 1) = 264 + 2 * (pc - 816) by omega]
      simp [packV, hv, Ref.Vals.okVal]
    · rfl
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = false := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = false := by simp [wPost]; omega
    simp only [wVal, e0, e1, Bool.false_eq_true, ↓reduceIte, WSp.dst]
    simp only [WSp.out, wVal, e0, Bool.false_eq_true, ↓reduceIte] at hv
    split_ifs with hd
    · have hm : 1947 - (pc - 1014) = 1916 + (31 - (pc - 1014)) := by omega
      rw [hm] at hd
      subst hd
      rw [wV1_pack ws (by omega), ← wV1_nxt ws (show 2 * (31 - (pc - 1014)) < 64 by omega),
        ← wV1_nxt ws (show 2 * (31 - (pc - 1014)) + 1 < 64 by omega)]
      simp [packV, hv, Ref.Vals.okVal]
    · rfl
  · obtain rfl := Option.some.inj h
    subst h4
    have e0 : wPost 1122 = false := by decide
    have e1 : wPost (1122 + 1) = true := by decide
    simp only [wVal, e0, e1, Bool.false_eq_true, ↓reduceIte, WSp.dst]
    simp only [WSp.out] at hv
    obtain rfl := (Except.ok.inj hv).symm
    split_ifs with hd
    · subst hd
      rw [wV2_333]
    · rcases hn with hn | hn
      · exact absurd rfl hn
      · exact wV2_of ws (hn r hr)
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = true := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = true := by simp [wPost]; omega
    simp only [wVal, e0, e1, ↓reduceIte, WSp.dst]
    simp only [WSp.out, wVal, e0, ↓reduceIte, wV2_333, mv16E, dflt_bytes] at hv
    split_ifs with hd
    · have : r = nxtReg ((pc - 1123) / 2) := hd
      subst this
      rw [wV2_nxt ws (by omega)]
      simpa using hv
    · rfl

/-- **One local step of a path keeps the table.** -/
theorem tab_tau {k : WK} {ws : Nat → Value}
    (hws : ∀ pc, 679 ≤ pc → pc < 807 → inIvs (wIvs k) pc = true → ∀ i, ws i = dflt)
    {s s' : TState} (hp : okPc (wIvs k) s.pc = true) (hP : PlainS s) (hT : TabW k ws s)
    (ht : Tau kernel Assumptions.all L g s s') :
    okPc (wIvs k) s'.pc = true ∧ PlainS s' ∧ TabW k ws s' := by
  obtain ⟨hs, ha, hf⟩ := hP
  unfold Tau out at ht
  cases hcode : kernel.code[s.pc]? with
  | none => simp [hf, hcode] at ht
  | some ins =>
  have hin : inIvs (wIvs k) s.pc = true := by
    simp only [okPc, Bool.or_eq_true] at hp
    rcases hp with hp | hp
    · exact hp
    · exfalso
      simp only [evAt, hcode, Bool.and_eq_true, Option.isNone_iff_eq_none,
        Bool.not_eq_eq_eq_not, Bool.not_true] at hp
      simp [hf, hcode, hp.1, guardHolds, pure, Except.pure, hp.2] at ht
  have hk := tab_at hin hcode
  simp only [tabIns, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
    Bool.not_eq_eq_eq_not, Bool.not_true] at hk
  obtain ⟨hgd, hloc⟩ := hk
  simp only [hf, hcode] at ht
  cases hg : guardHolds s ins.guard with
  | error f => simp [hg] at ht
  | ok b =>
  cases b with
  | false =>
    simp only [hg, Out.tau.injEq] at ht
    subst ht
    rcases hgd with h | h
    · simp [h, guardHolds, pure, Except.pure] at hg
    · obtain ⟨h1, h2⟩ := step_keep (s := s) (s' := skip s) (by simpa [skip] using h) rfl
        hT (fun _ _ => rfl)
      exact ⟨h1, ⟨rfl, rfl, hf⟩, h2⟩
  | true =>
  simp only [hg] at ht
  by_cases hl : ins.op.isLocal = true
  · simp only [hl, ↓reduceIte] at ht
    rcases hloc with h | hloc
    · rw [hl] at h; cases h
    cases hex : execLocalA Assumptions.all L g s ins.op with
    | error f => simp [hex] at ht
    | ok u =>
    simp only [hex, Out.tau.injEq] at ht
    subst ht
    cases hsp : wSpec s.pc with
    | some sp =>
      rw [hsp] at hloc
      simp only [moveOk, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
        Bool.not_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hloc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hop⟩, -⟩, hemu⟩, hnx⟩, hcov⟩, hsrc⟩, hph⟩, hzero⟩ := hloc
      have hop' := spOk_eq hop
      rw [hop', wsp_exec (wVal ws s.pc) hemu (fun r hr => hT r
        (List.contains_iff_mem.mp (List.all_eq_true.mp hsrc r hr)))] at hex
      cases hv : sp.out (wVal ws s.pc) with
      | error f => rw [hv] at hex; cases hex
      | ok v =>
      rw [hv] at hex
      obtain rfl := (Except.ok.inj hex).symm
      have hpc' : (PTX.next (setReg s sp.dst v)).pc = s.pc + 1 := rfl
      refine ⟨by rw [hpc']; exact hnx, ⟨hs, ha, hf⟩, fun r hr => ?_⟩
      rw [hpc'] at hr ⊢
      have hval := wval5 hsp (hws s.pc) hin hph (by
        rcases hzero with h | h
        · exact .inl h
        · refine .inr fun r hr => ?_
          have := List.all_eq_true.mp h r hr
          simp at this
          omega) hv r hr
      rw [hval]
      by_cases hd : r = sp.dst
      · subst hd
        simp [PTX.next, setReg]
      · simp only [hd, ↓reduceIte, PTX.next, setReg, Function.update_of_ne hd]
        have := List.all_eq_true.mp hcov r hr
        simp only [Bool.or_eq_true, beq_iff_eq, hd, false_or] at this
        exact hT r (List.contains_iff_mem.mp this)
    | none =>
      rw [hsp] at hloc
      simp only [Bool.and_eq_true] at hloc
      obtain ⟨hsucc, hhook⟩ := hloc
      unfold execLocalA at hex
      split at hex
      · rename_i v hv
        obtain ⟨asmp, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
        obtain ⟨h, htab, hpc, hsub, hacc, hfu, hreg⟩ :=
          Ref.Softmax.hooks_ok (L := L) (g := g) s asmp _ hs ha ham (hex ▸ hr)
        simp only [htab] at hhook
        obtain ⟨h1, h2⟩ := step_keep (s := s) (s' := u) (by rw [hpc]; exact hhook) rfl hT hreg
        exact ⟨h1, ⟨hsub, hacc, hfu.trans hf⟩, h2⟩
      · have fr := Ref.Softmax.localFrameOfRule hex
        have hst : stepOk k s.pc u.pc (Proof.writesRegs ins.op) = true := by
          rcases fr.pc with h | h
          · rw [h]
            revert hsucc
            cases ins.op <;> simp [Proof.nextPc]
          · revert hsucc h
            cases ins.op <;> simp [Proof.BrxTarget]
        obtain ⟨h1, h2⟩ := step_keep hst rfl hT fr.regs
        exact ⟨h1, ⟨fr.sub.trans hs, fr.acc.trans ha, fr.fault.trans hf⟩, h2⟩
  · simp [hl] at ht

/-- **Every local run of a path keeps the table.** -/
theorem tab_run {k : WK} {ws : Nat → Value}
    (hws : ∀ pc, 679 ≤ pc → pc < 807 → inIvs (wIvs k) pc = true → ∀ i, ws i = dflt)
    {s s' : TState} (hp : okPc (wIvs k) s.pc = true) (hP : PlainS s) (hT : TabW k ws s)
    (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) s s') : TabW k ws s' := by
  induction ht using Relation.ReflTransGen.head_induction_on with
  | refl => exact hT
  | head h1 _ ih =>
    obtain ⟨hp', hP', hT'⟩ := tab_tau hws hp hP hT h1
    exact ih hp' hP' hT'

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

/-! ## Ref.SoftmaxValsV5WordsSteps -/

section

public section

/-! # The bias words' steps (`Ref/SoftmaxValsV5WordsSteps.lean`)

`wordsStep`: the bias words' facts `wF` hold after every step of the softmax value machine. The
sites of the round keep them (closed sets of pcs, `words_site`); a load adds its word
(`words_pre`, `words_nxt`); the entry barrier, the last preload and the round's barrier and
arrival lead through a path of the table (`tab_run`) to their next stop. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost Plain writesOf insAt hooks)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-- **The bias words' step** of a state: from a state with its facts (and the bias default in
register 199), the stop of the successor holds the successor's facts. -/
@[expose] def WordsStep (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D) :
    Prop :=
  ∀ ⦃t ev u d' t'⦄ (ins : Instr), (machine e L g R0).AtD d t → WordsAt d t.regs →
    t.regs 199 = some dflt →
    kernel.code[(machine e L g R0).pc d]? = some ins →
    Fires ((machine e L g R0).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
    succ e L g d ev = some (some d') →
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
    (machine e L g R0).AtD d' t' → WordsAt d' t'.regs

private theorem rtg_fault {u t : TState} {f : Fault} (hu : u.fault = some f)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) : t = u := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
  · rfl
  · simp [Tau, out, hu] at hx

private theorem not_mem_of_all' {keep l : List Nat}
    (h : keep.all (fun r => !l.contains r) = true) {r : Nat} (hr : r ∈ keep) : r ∉ l := by
  intro hm
  have := List.all_eq_true.mp h r hr
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hm] at this
  cases this

/-- The words do not change at the event of a site that neither loads nor packs. -/
theorem record_wd {d : D} (ev : Event) (z : Site) (h : midB d.c.site = true) :
    (record L d ev z).ld = d.v.ld ∧ (record L d ev z).cur = d.v.cur := by
  unfold record
  split <;> simp_all [midB] <;> split <;> simp

/-! ## The sites of the round -/

/-- **The words' step of a site whose successors keep the words.** -/
theorem words_frame {d : D} {ins : Instr} (ivs : List (Nat × Nat)) (keep : List Nat)
    (hcode : kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins)
    (hfr : ∀ t, Plain t → CallbackFrame (EvPost t (writesOf ins.op))
      (eventTmpl Assumptions.all L g t ins.op))
    (hc : Closed ivs keep = true) (h1 : okPc ivs (Ref.Softmax.Site.pc d.c.site + 1) = true)
    (hsub : ∀ ev d', succ e L g d ev = some (some d') →
      ∀ p ∈ wF d', p ∈ wF d ∧ p.1 ∈ keep ∧ p.1 ∉ writesOf ins.op) :
    WordsStep e L g R0 d := by
  intro t ev u d' t' ins' hat hW _ hc' hf hn hr hat'
  obtain rfl : ins' = ins := Option.some.inj (hc'.symm.trans hcode)
  obtain ⟨⟨hpc, hs, ha, hft, -⟩, -⟩ := hat
  have hev : EvPost t (writesOf ins'.op) u := callbackFrame_fires (hfr t ⟨hs, ha, hft⟩) hf
  rcases hev with ⟨f, hfu⟩ | ⟨hupc, hus, hua, -, hreg⟩
  · obtain rfl := rtg_fault hfu hr
    have := (machine e L g R0).atD_fault hat'
    rw [hfu] at this
    cases this
  · intro p hp
    obtain ⟨hp1, hk, hw⟩ := hsub ev d' hn p hp
    have hok : okPc ivs u.pc = true := by
      rw [hupc, hpc]; exact h1
    rw [closed_run hc hok hus hua hr p.1 hk, hreg p.1 hw]
    exact hW p hp1

/-- **The words' step of a frame site** `s` with the successor sites `zs`. -/
theorem words_site {d : D} {s : Site} (hs : d.c.site = s) (zs : List Site)
    (ivs : List (Nat × Nat)) (keep : List Nat)
    (hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc s)).isSome = true)
    (hev : evB (insAt (Ref.Softmax.Site.pc s)).op = true)
    (hc : Closed ivs keep = true)
    (h1 : okPc ivs (Ref.Softmax.Site.pc s + 1) = true)
    (hw : keep.all (fun r => !(writesOf (insAt (Ref.Softmax.Site.pc s)).op).contains r) = true)
    (hv : midB s = true)
    (hz : ∀ ev c', Control.next e L g d.c ev = some (some c') → c'.site ∈ zs)
    (hF : ∀ v, ∀ z ∈ zs, ∀ x ∈ wFS z v, x ∈ wFS s v ∧ x.1 ∈ keep) :
    WordsStep e L g R0 d := by
  subst hs
  refine words_frame ivs keep (Ref.Softmax.code_at hcode) (fun t hp => ev_of hev hp) hc h1 ?_
  intro ev d' hn p hp
  obtain ⟨c', hc, rfl⟩ := succ_inv hn
  have hzs := hz ev c' hc
  obtain ⟨hl, hcur⟩ := record_wd (L := L) (d := d) ev c'.site hv
  change p ∈ wFS c'.site (record L d ev c'.site) at hp
  have hp' : p ∈ wFS c'.site d.v := by
    have key : ∀ (s : Site) (v w : Vals), v.ld = w.ld → v.cur = w.cur → wFS s v = wFS s w := by
      intro s v w h1 h2
      cases s <;> simp [wFS, h1, h2]
    rwa [key c'.site _ d.v hl hcur] at hp
  obtain ⟨h1, h2⟩ := hF d.v _ hzs p hp'
  refine ⟨h1, h2, fun hm => ?_⟩
  have hm' : p.1 ∈ writesOf (insAt (Ref.Softmax.Site.pc d.c.site)).op := hm
  have := List.all_eq_true.mp hw _ h2
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hm'] at this
  cases this

/-- The sites other than the preloads. -/
@[expose] def notPre : Site → Bool
  | .pre _ => false
  | _ => true

theorem wFS_np {s : Site} (h : notPre s = true) (v : Vals) :
    wFS s v = (if wP s then packF v.cur else []) ++ wordF nxtReg v.ld (wN s) := by
  cases s <;> first | rfl | simp [notPre] at h

/-- The facts of a site are among those of a site with more. -/
theorem wFS_mono {s z : Site} (hs : notPre s = true) (hz : notPre z = true)
    (hp : wP z = false ∨ wP s = true) (hn : wN z ≤ wN s) (v : Vals) :
    ∀ x ∈ wFS z v, x ∈ wFS s v := by
  intro x hx
  rw [wFS_np hz] at hx
  rw [wFS_np hs]
  simp only [List.mem_append] at hx ⊢
  rcases hx with hx | hx
  · rcases hp with hp | hp
    · simp [hp] at hx
    · exact .inl (by simpa [hp] using (by split at hx <;> simp_all))
  · refine .inr ?_
    simp only [wordF, List.mem_map, List.mem_range] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨k, by omega, rfl⟩

/-- The registers of the words' facts of the round. -/
@[expose] def wKeep : List Nat := packK ++ nwK

theorem wN_le (s : Site) : wN s ≤ 64 := by
  cases s <;> first | decide | (rename_i j; simp only [wN]; omega)

/-- The facts of a site other than a preload are at the registers of `wKeep`. -/
theorem wFS_keep {s : Site} (hs : notPre s = true) (v : Vals) :
    ∀ x ∈ wFS s v, x.1 ∈ wKeep := by
  intro x hx
  rw [wFS_np hs] at hx
  simp only [List.mem_append, wKeep] at hx ⊢
  rcases hx with hx | hx
  · split at hx
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      exact .inl (List.mem_map.mpr ⟨m, hm, rfl⟩)
    · simp at hx
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact .inr (List.mem_map.mpr ⟨k, List.mem_range.mpr
      (lt_of_lt_of_le (List.mem_range.mp hk) (wN_le s)), rfl⟩)

set_option hygiene false in
/-- The words' step of a frame site: the site, its successors, the closed pcs and the kept
registers. -/
macro "words_frame" "(" s:term "," zs:term "," S:term "," K:term ")" : tactic => `(tactic| (
  apply words_site (s := $s) (zs := $zs) (keep := $K) hs $S (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  · intro ev c' h
    simp only [Proof.Softmax.Control.next, hs] at h
    (try split at h) <;> first | (simp at h; done) |
      (simp only [Option.some.injEq] at h; subst h; (try split) <;>
        simp [Proof.Softmax.Control.advance, Proof.Softmax.Control.loopSite] <;>
        split_ifs <;> simp_all)
  · intro v z hz x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      exact ⟨wFS_mono rfl rfl (by decide) (by decide) v x hx,
        wFS_keep rfl v x hx⟩))

section Frames
variable {d : D}

theorem words_waitS (hs : d.c.site = .waitS) : WordsStep e L g R0 d := by
  words_frame (.waitS, [.shfl4, .waitS], [(1258, 3)], wKeep)

theorem words_shfl4 (hs : d.c.site = .shfl4) : WordsStep e L g R0 d := by
  words_frame (.shfl4, [.ldS], [(1262, 3)], wKeep)

theorem words_ldS (hs : d.c.site = .ldS) : WordsStep e L g R0 d := by
  words_frame (.ldS, [.waitLd], [(1266, 32)], wKeep)

theorem words_waitLd (hs : d.c.site = .waitLd) : WordsStep e L g R0 d := by
  words_frame (.waitLd, [.shfl5], [(1299, 539)], wKeep)

theorem words_shfl5 (hs : d.c.site = .shfl5) : WordsStep e L g R0 d := by
  words_frame (.shfl5, [.shfl6], [(1839, 395)], wKeep)

theorem words_shfl6 (hs : d.c.site = .shfl6) : WordsStep e L g R0 d := by
  words_frame (.shfl6, [.bar20, .waitO], [(2235, 4), (949, 50)], wKeep)

theorem words_waitO (hs : d.c.site = .waitO) : WordsStep e L g R0 d := by
  words_frame (.waitO, [.bar22, .waitO], [(2240, 1)], wKeep)

theorem words_bar22 (hs : d.c.site = .bar22) : WordsStep e L g R0 d := by
  words_frame (.bar22, [.shfl7], [], wKeep)

theorem words_shfl7 (hs : d.c.site = .shfl7) : WordsStep e L g R0 d := by
  words_frame (.shfl7, [.shfl8], [(2243, 1)], wKeep)

theorem words_shfl8 (hs : d.c.site = .shfl8) : WordsStep e L g R0 d := by
  words_frame (.shfl8, [.shfl9], [(2245, 1)], wKeep)

theorem words_shfl9 (hs : d.c.site = .shfl9) : WordsStep e L g R0 d := by
  words_frame (.shfl9, [.shfl10], [(2247, 1)], wKeep)

theorem words_shfl10 (hs : d.c.site = .shfl10) : WordsStep e L g R0 d := by
  words_frame (.shfl10, [.store10], [(2249, 1)], wKeep)

theorem words_store10 (hs : d.c.site = .store10) : WordsStep e L g R0 d := by
  words_frame (.store10, [.bar23], [], wKeep)

theorem words_bar23 (hs : d.c.site = .bar23) : WordsStep e L g R0 d := by
  words_frame (.bar23, [.ldL], [], wKeep)

theorem words_ldL (hs : d.c.site = .ldL) : WordsStep e L g R0 d := by
  words_frame (.ldL, [.shfl11], [], wKeep)

theorem words_shfl11 (hs : d.c.site = .shfl11) : WordsStep e L g R0 d := by
  words_frame (.shfl11, [.shfl12], [(2254, 1)], wKeep)

theorem words_shfl12 (hs : d.c.site = .shfl12) : WordsStep e L g R0 d := by
  words_frame (.shfl12, [.bar20, .ldO], [(2256, 4), (949, 50)], wKeep)

theorem words_ldO (hs : d.c.site = .ldO) : WordsStep e L g R0 d := by
  words_frame (.ldO, [.waitLdO], [], wKeep)

theorem words_waitLdO (hs : d.c.site = .waitLdO) : WordsStep e L g R0 d := by
  words_frame (.waitLdO, [.bar24], [(2262, 64)], wKeep)

theorem words_bar24 (hs : d.c.site = .bar24) : WordsStep e L g R0 d := by
  words_frame (.bar24, [.stO], [(2327, 2)], wKeep)

theorem words_stO (hs : d.c.site = .stO) : WordsStep e L g R0 d := by
  words_frame (.stO, [.waitStO], [(2328, 1)], wKeep)

theorem words_waitStO (hs : d.c.site = .waitStO) : WordsStep e L g R0 d := by
  words_frame (.waitStO, [.bar20], [(2330, 1), (949, 50)], wKeep)

theorem words_bar20 (hs : d.c.site = .bar20) : WordsStep e L g R0 d := by
  words_frame (.bar20, [.tmemSt], [(1000, 10)], wKeep)

theorem words_tmemSt (hs : d.c.site = .tmemSt) : WordsStep e L g R0 d := by
  words_frame (.tmemSt, [.tmemWait], [(1009, 1)], wKeep)

theorem words_tmemWait (hs : d.c.site = .tmemWait) : WordsStep e L g R0 d := by
  words_frame (.tmemWait, [.bar21], [(1011, 1)], wKeep)

end Frames

/-! ## The sites with no words after them -/

theorem words_setMaxReg {d : D} (hs : d.c.site = .setMaxReg) : WordsStep e L g R0 d := by
  intro t ev u d' t' ins _ _ _ _ _ hn _ _ p hp
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc
  subst hnc
  simp [wF, wFS, wP, wN, wordF] at hp

theorem words_epilogue {d : D} (hs : d.c.site = .epilogue) : WordsStep e L g R0 d := by
  intro t ev u d' t' ins _ _ _ _ _ hn
  obtain ⟨c', hnc, -⟩ := succ_inv hn
  simp [Proof.Softmax.Control.next, hs] at hnc

/-! ## The loads -/

/-- A continuing weak load: its event reads bytes, and the state after it is the load's. -/
theorem load_after {t u : TState} {pc : Nat} {a : MemAccess} {ev : Event}
    (h : Ref.Softmax.isLoad1 (.mem a) = true) (hnc : a.nc = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) ev (some u)) :
    ∃ acc bs, ev = ⟨pc, .rd acc bs⟩ ∧ u = afterLoad t a.regs bs := by
  simp only [Ref.Softmax.isLoad1, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hr, hl⟩, hb⟩, hk⟩, hs⟩, -⟩ := h
  obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp hl
  cases hbase : a.addr.base with
  | reg base w =>
    simp only [eventTmpl, memTmpl_direct_weakLoad hr hsp hbase hk hs, loadTmpl, hnc,
      Bool.false_eq_true, ↓reduceIte] at hf
    split at hf
    · exact absurd hf.2 (by simp)
    · obtain ⟨bs, -, rfl, hu⟩ := hf
      exact ⟨_, bs, rfl, Option.some.inj hu⟩
  | _ => simp [hbase] at hb

/-- The instruction at `pc` is a continuing weak load of the one register `r`. -/
@[expose] def ldAt (pc r : Nat) : Bool :=
  match (insAt pc).op with
  | .mem a => Ref.Softmax.isLoad1 (.mem a) && !a.nc && a.regs == [r]
  | _ => false

theorem ldAt_spec {pc r : Nat} (h : ldAt pc r = true) :
    ∃ a, (insAt pc).op = .mem a ∧ Ref.Softmax.isLoad1 (.mem a) = true ∧ a.nc = false ∧
      a.regs = [r] := by
  unfold ldAt at h
  revert h
  cases (insAt pc).op with
  | mem a =>
    intro h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at h
    exact ⟨a, rfl, h.1.1, h.1.2, h.2⟩
  | _ => intro h; cases h

/-- **A load of one word**: the state after it, or a fault. -/
theorem load_post {d : D} {t u : TState} {ev : Event} {ins : Instr} {r : Nat}
    (hat : (machine e L g R0).AtD d t)
    (hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc d.c.site)).isSome = true)
    (hld : ldAt (Ref.Softmax.Site.pc d.c.site) r = true)
    (hc : kernel.code[(machine e L g R0).pc d]? = some ins)
    (hf : Fires ((machine e L g R0).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u)) :
    ∃ acc bs, ev = ⟨Ref.Softmax.Site.pc d.c.site, .rd acc bs⟩ ∧
      ((∃ f, u.fault = some f) ∨ ∃ v, Lib.loadWord bs = v ∧
        u = { setReg t r v with pc := t.pc + 1, sub := 0, acc := [] }) := by
  obtain ⟨a, hop, hl, hnc, hregs⟩ := ldAt_spec hld
  change kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins at hc
  rw [Ref.Softmax.code_at hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  change Fires (Ref.Softmax.Site.pc d.c.site)
    (eventTmpl Assumptions.all L g t (insAt (Ref.Softmax.Site.pc d.c.site)).op) ev (some u) at hf
  rw [hop] at hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_after hl hnc hf
  refine ⟨acc, bs, rfl, ?_⟩
  rw [hregs]
  cases hv : rebuild 3 bs with
  | error f => exact .inl ⟨f, by simp [afterLoad, hv]⟩
  | ok v =>
    refine .inr ⟨v, by simp [Lib.loadWord, hv, Except.toOption], ?_⟩
    exact afterLoad_ok hat.1.2.1 hat.1.2.2.1 hv

/-- The code a preload's continuation runs through. -/
@[expose] def preIvsW (j : Nat) : List (Nat × Nat) := [(681 + 2 * j, 318 - 2 * j), (1049, 208),
  (2560, 5)]

/-- The code a loop load's continuation runs through. -/
@[expose] def nxtIvsW (j : Nat) : List (Nat × Nat) := [(1125 + 2 * j, 132 - 2 * j)]

private theorem pre_checks : ∀ j : Fin 63,
    (Ref.Softmax.slook (680 + 2 * j.val)).isSome = true ∧ ldAt (680 + 2 * j.val) (263 + j.val) ∧
      Closed (preIvsW j.val) ((List.range (j.val + 1)).map preReg) = true ∧
      okPc (preIvsW j.val) (680 + 2 * j.val + 1) = true := by
  decide +kernel

private theorem nxt_checks : ∀ j : Fin 64,
    (Ref.Softmax.slook (1124 + 2 * j.val)).isSome = true ∧ ldAt (1124 + 2 * j.val) (nxtReg j.val) ∧
      Closed (nxtIvsW j.val) (packK ++ (List.range (j.val + 1)).map nxtReg) = true ∧
      okPc (nxtIvsW j.val) (1124 + 2 * j.val + 1) = true := by
  decide +kernel

/-- A load's state after it holds the facts of `F`, given the word's and the others'. -/
private theorem load_frame {t u t' : TState} {r : Nat} {v : Value}
    {ivs : List (Nat × Nat)} {keep : List Nat} {F : List (Nat × Value)}
    (hu : u = { setReg t r v with pc := t.pc + 1, sub := 0, acc := [] })
    (hc : Closed ivs keep = true) (h1 : okPc ivs (t.pc + 1) = true)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t')
    (hF : ∀ p ∈ F, p.1 ∈ keep ∧ (p.1 = r ∧ p.2 = v ∨ p.1 ≠ r ∧ t.regs p.1 = some p.2)) :
    ∀ p ∈ F, t'.regs p.1 = some p.2 := by
  intro p hp
  obtain ⟨hk, hv⟩ := hF p hp
  subst hu
  rw [closed_run hc h1 rfl rfl hr p.1 hk]
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [setReg, h1, h2]
  · simp [setReg, Function.update_of_ne h1, h2]

/-- **A preload but the last** adds its word. -/
theorem words_pre {d : D} {j : Fin 64} (hs : d.c.site = .pre j) (hj : j.val < 63) :
    WordsStep e L g R0 d := by
  obtain ⟨hcode, hld, hcl, hok⟩ := pre_checks ⟨j.val, hj⟩
  have hpc : Ref.Softmax.Site.pc d.c.site = 680 + 2 * j.val := by rw [hs]; rfl
  intro t ev u d' t' ins hat hW _ hc hf hn hr hat'
  obtain ⟨acc, bs, rfl, hpost⟩ := load_post hat (hpc ▸ hcode) (hpc ▸ hld) hc hf
  rcases hpost with ⟨f, hfu⟩ | ⟨v, hv, hu⟩
  · obtain rfl := rtg_fault hfu hr
    have := (machine e L g R0).atD_fault hat'
    rw [hfu] at this
    cases this
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hjj : j.val + 1 < 64 := by omega
  simp only [Proof.Softmax.Control.next, hs, hjj, ↓reduceDIte, Option.some.injEq] at hnc
  subst hnc
  have htpc : t.pc = 680 + 2 * j.val := by rw [hat.1.1, hpc]
  refine load_frame hu hcl (by rw [htpc]; exact hok) hr ?_
  intro p hp
  simp only [wF, wFS, record, hs, hv, loopB, reduceCtorEq, or_self, ↓reduceIte, wordF,
    List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  refine ⟨List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
  by_cases hij : i = j.val
  · subst hij
    exact .inl ⟨rfl, by simp⟩
  · refine .inr ⟨by simp only [preReg]; omega, ?_⟩
    rw [Function.update_of_ne hij]
    exact hW (preReg i, d.v.ld i) (by
      simp only [wF, hs, wFS, wordF, List.mem_map, List.mem_range]
      exact ⟨i, by omega, rfl⟩)

/-- **A load of the loop** adds its word. -/
theorem words_nxt {d : D} {j : Fin 64} (hs : d.c.site = .nxt j) : WordsStep e L g R0 d := by
  obtain ⟨hcode, hld, hcl, hok⟩ := nxt_checks j
  have hpc : Ref.Softmax.Site.pc d.c.site = 1124 + 2 * j.val := by rw [hs]; rfl
  intro t ev u d' t' ins hat hW _ hc hf hn hr hat'
  obtain ⟨acc, bs, rfl, hpost⟩ := load_post hat (hpc ▸ hcode) (hpc ▸ hld) hc hf
  rcases hpost with ⟨f, hfu⟩ | ⟨v, hv, hu⟩
  · obtain rfl := rtg_fault hfu hr
    have := (machine e L g R0).atD_fault hat'
    rw [hfu] at this
    cases this
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have htpc : t.pc = 1124 + 2 * j.val := by rw [hat.1.1, hpc]
  have hw : wF ⟨c', record L d ⟨Ref.Softmax.Site.pc d.c.site, .rd acc bs⟩ c'.site⟩ =
      packF d.v.cur ++ wordF nxtReg (Function.update d.v.ld j.val v) (j.val + 1) := by
    by_cases h : j.val + 1 < 64
    · simp only [Proof.Softmax.Control.next, hs, h, ↓reduceDIte, Option.some.injEq] at hnc
      subst hnc
      simp [wF, wFS, wP, wN, record, hs, hv]
    · have h63 : j.val + 1 = 64 := by omega
      simp only [Proof.Softmax.Control.next, hs, h, ↓reduceDIte, Option.some.injEq] at hnc
      subst hnc
      simp [wF, wFS, wP, wN, record, hs, hv, h63]
  refine load_frame hu hcl (by rw [htpc]; exact hok) hr ?_
  intro p hp
  rw [hw] at hp
  have hW' : ∀ p ∈ packF d.v.cur ++ wordF nxtReg d.v.ld j.val, t.regs p.1 = some p.2 :=
    fun p hp => hW p (by simpa [wF, hs, wFS, wP, wN] using hp)
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
    have hm' := List.mem_range.mp hm
    refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, rfl⟩), .inr ⟨?_, ?_⟩⟩
    · simp only [nxtReg]; split_ifs <;> omega
    · exact hW' _ (List.mem_append_left _ hp)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hi' := List.mem_range.mp hi
    refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩), ?_⟩
    by_cases hij : i = j.val
    · subst hij
      exact .inl ⟨rfl, by simp⟩
    · refine .inr ⟨fun h => hij ?_, ?_⟩
      · simp only [nxtReg] at h; split_ifs at h <;> omega
      · rw [Function.update_of_ne hij]
        exact hW' _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr
          (by omega), rfl⟩))

/-! ## The paths of the table -/

theorem wk_pack (k : WK) : ∀ m, m < 32 → 1916 + m ∈ wKeys k 1124 ∧ 1916 + m ∈ wKeys k 1257 := by
  cases k <;> decide +kernel

theorem wk_nxt (k : WK) : ∀ i, i < 64 → nxtReg i ∈ wKeys k 1257 := by
  cases k <;> decide +kernel

theorem wk_arr : ∀ i, i < 64 → nxtReg i ∈ wKeys .b 1013 := by decide +kernel

/-- The packs of the table's words hold at a loop's first sites. -/
theorem conv_packs5 {k : WK} {ws : Nat → Value} {t : TState} (hT : TabW k ws t)
    (hq : t.pc = 1124 ∨ t.pc = 1257) : ∀ p ∈ packF ws, t.regs p.1 = some p.2 := by
  intro p hp
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
  have hm32 := List.mem_range.mp hm
  have hk : 1916 + m ∈ wKeys k t.pc := by
    rcases hq with h | h <;> rw [h]
    exacts [(wk_pack k m hm32).1, (wk_pack k m hm32).2]
  have hpost : wPost t.pc = true := by rcases hq with h | h <;> rw [h] <;> decide
  have := hT _ hk
  simp only [wVal, hpost, ↓reduceIte] at this
  rwa [wV2_of ws (by omega), wV1_pack ws hm32] at this

/-- **The words at a loop site** after a path of the table. -/
theorem conv_loop5 {k : WK} {ws : Nat → Value} {t : TState} {z : Site} {v' : Vals}
    (hz : z = .nxt 0 ∨ z = .waitS ∨ z = .epilogue) (hc : v'.cur = ws)
    (hl : v'.ld = fun _ => dflt) (hT : TabW k ws t) (hpc : t.pc = Ref.Softmax.Site.pc z) :
    ∀ p ∈ wFS z v', t.regs p.1 = some p.2 := by
  rcases hz with rfl | rfl | rfl
  · have e : wFS (.nxt 0) v' = packF v'.cur ++ wordF nxtReg v'.ld 0 := rfl
    rw [e, hc]
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact conv_packs5 hT (.inl hpc) p hp
    · simp [wordF] at hp
  · have e : wFS .waitS v' = packF v'.cur ++ wordF nxtReg v'.ld 64 := rfl
    rw [e, hc, hl]
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact conv_packs5 hT (.inr hpc) p hp
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi' := List.mem_range.mp hi
      have := hT _ (by rw [hpc]; exact wk_nxt k i hi')
      rw [hpc] at this
      simpa only [wVal, show wPost (Ref.Softmax.Site.pc .waitS) = true by decide, ↓reduceIte,
        wV2_nxt ws hi'] using this
  · intro p hp
    simp [wFS, wP, wN, wordF] at hp

/-- The loop sites of an entry. -/
theorem loopSite_mem5 (e : Entry) (tid i : Nat) :
    Proof.Softmax.Control.loopSite e tid i = .nxt 0 ∨
      Proof.Softmax.Control.loopSite e tid i = .waitS ∨
      Proof.Softmax.Control.loopSite e tid i = .epilogue := by
  unfold Proof.Softmax.Control.loopSite
  split_ifs <;> simp

/-- **The words' step of an event followed by a path of the table.** -/
theorem words_tab {d : D} {k : WK} {ws : Nat → Value} {ins : Instr}
    (hcode : kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins)
    (hfr : ∀ t, Plain t → CallbackFrame (EvPost t (writesOf ins.op))
      (eventTmpl Assumptions.all L g t ins.op))
    (hws : ∀ pc, 679 ≤ pc → pc < 807 → inIvs (wIvs k) pc = true → ∀ i, ws i = dflt)
    (hok : okPc (wIvs k) (Ref.Softmax.Site.pc d.c.site + 1) = true)
    (hkw : (wKeys k (Ref.Softmax.Site.pc d.c.site + 1)).all
      (fun r => !(writesOf ins.op).contains r) = true)
    (hstart : ∀ t, (machine e L g R0).AtD d t → WordsAt d t.regs → t.regs 199 = some dflt →
      ∀ r ∈ wKeys k (Ref.Softmax.Site.pc d.c.site + 1),
        t.regs r = some (wVal ws (Ref.Softmax.Site.pc d.c.site + 1) r))
    (hconv : ∀ ev d' t', succ e L g d ev = some (some d') → TabW k ws t' →
      t'.pc = Ref.Softmax.Site.pc d'.c.site → WordsAt d' t'.regs) :
    WordsStep e L g R0 d := by
  intro t ev u d' t' ins' hat hW h199 hc' hf hn hr hat'
  obtain rfl : ins' = ins := Option.some.inj (hc'.symm.trans hcode)
  have hst := hstart t hat hW h199
  obtain ⟨⟨hpc, hs, ha, hft, -⟩, -⟩ := hat
  have hev : EvPost t (writesOf ins'.op) u := callbackFrame_fires (hfr t ⟨hs, ha, hft⟩) hf
  rcases hev with ⟨f, hfu⟩ | ⟨hupc, hus, hua, hfu, hreg⟩
  · obtain rfl := rtg_fault hfu hr
    have := (machine e L g R0).atD_fault hat'
    rw [hfu] at this
    cases this
  have hu : u.pc = Ref.Softmax.Site.pc d.c.site + 1 := by rw [hupc, hpc]
  have hT : TabW k ws u := by
    intro r hr
    rw [hu] at hr ⊢
    rw [hreg r (not_mem_of_all' hkw hr)]
    exact hst r hr
  have hT' := tab_run hws (by rw [hu]; exact hok) ⟨hus, hua, hfu⟩ hT hr
  exact hconv ev d' t' hn hT' ((machine e L g R0).atD_pc hat')

/-- **The words after the entry barrier**: the table of the path from pc 576. -/
theorem words_bar0 {d : D} (hs : d.c.site = .bar0) : WordsStep e L g R0 d := by
  have hp : Ref.Softmax.Site.pc d.c.site = 575 := by rw [hs]; rfl
  have hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc d.c.site)).isSome = true := by
    rw [hp]; decide +kernel
  have hev : evB (insAt (Ref.Softmax.Site.pc d.c.site)).op = true := by rw [hp]; decide +kernel
  refine words_tab (e := e) (L := L) (g := g) (R0 := R0) (d := d) (k := .a)
    (ws := fun _ => dflt) (Ref.Softmax.code_at hcode)
    (fun t hP => ev_of hev hP) (fun _ _ _ _ _ => rfl) (by rw [hp]; decide +kernel)
    (by rw [hp]; decide +kernel) ?_ ?_
  · intro t _ _ h199 r hr
    rw [hp] at hr ⊢
    have hk : wKeys .a 576 = [199] := by decide +kernel
    rw [hk] at hr
    obtain rfl := List.mem_singleton.mp hr
    simpa [wVal, wPost, wV1_199] using h199
  · intro ev d' t' hn hT hpc
    obtain ⟨c', hnc, rfl⟩ := succ_inv hn
    simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc
    subst hnc
    change t'.pc = Ref.Softmax.Site.pc (if _ then _ else _) at hpc
    split at hpc
    · rename_i hpre
      intro p hp'
      simp [wF, wFS, hpre, wordF] at hp'
    · rename_i hpre
      have hm := loopSite_mem5 e (g % L.block) d.c.i
      have hb : loopB (Proof.Softmax.Control.loopSite e (g % L.block) d.c.i) := by
        rcases hm with h | h | h <;> simp [h, loopB]
      intro p hp'
      change p ∈ wFS _ (record L d ev _) at hp'
      simp only [hpre, Bool.false_eq_true, ↓reduceIte] at hp'
      exact conv_loop5 hm (by simp [record, hs, hb]) (by simp [record, hs, hb]) hT hpc p hp'

/-- The values of the round's words in the table from the round's barrier. -/
private theorem start_b {d : D} {t : TState} {pc : Nat}
    (hd : d.c.site = .bar21 ∨ d.c.site = .arrive)
    (hW : WordsAt d t.regs) (hk : wKeys .b pc = nwK) (hpost : wPost pc = false) :
    ∀ r ∈ wKeys .b pc, t.regs r = some (wVal d.v.ld pc r) := by
  intro r hr
  rw [hk] at hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  have hi' := List.mem_range.mp hi
  simp only [wVal, hpost, Bool.false_eq_true, ↓reduceIte, wV1_nxt _ hi']
  exact hW (nxtReg i, d.v.ld i) (by
    rcases hd with h | h <;>
      simp only [wF, h, wFS, wP, wN, Bool.false_eq_true, ↓reduceIte, List.nil_append, wordF,
        List.mem_map, List.mem_range] <;> exact ⟨i, hi', rfl⟩)

/-- The words at the round's next loop site, from its barrier or arrival. -/
private theorem conv_b {d : D} {ev : Event} {t' : TState}
    (hd : d.c.site = .bar21 ∨ d.c.site = .arrive) (hT : TabW .b d.v.ld t')
    {z : Site} (hz : z = .nxt 0 ∨ z = .waitS ∨ z = .epilogue) (hz' : z ≠ .arrive)
    (hpc : t'.pc = Ref.Softmax.Site.pc z) {c' : Control.D} (hc : c'.site = z) :
    WordsAt ⟨c', record L d ev c'.site⟩ t'.regs := by
  intro p hp
  change p ∈ wFS c'.site _ at hp
  rw [hc] at hp
  refine conv_loop5 hz ?_ ?_ hT hpc p hp <;> rcases hd with h | h <;> simp [record, h, hz']

/-- **The words after the round's barrier** (pc 1012). -/
theorem words_bar21 {d : D} (hs : d.c.site = .bar21) : WordsStep e L g R0 d := by
  have hp : Ref.Softmax.Site.pc d.c.site = 1012 := by rw [hs]; rfl
  have hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc d.c.site)).isSome = true := by
    rw [hp]; decide +kernel
  have hev : evB (insAt (Ref.Softmax.Site.pc d.c.site)).op = true := by rw [hp]; decide +kernel
  refine words_tab (e := e) (L := L) (g := g) (R0 := R0) (d := d) (k := .b) (ws := d.v.ld)
    (Ref.Softmax.code_at hcode)
    (fun t hP => ev_of hev hP) (fun pc h1 h2 h3 => absurd h3 (by simp [inIvs, wIvs]; omega))
    (by rw [hp]; decide +kernel) (by rw [hp]; decide +kernel) ?_ ?_
  · intro t _ hW _
    rw [hp]
    exact start_b (.inl hs) hW (by decide +kernel) (by decide)
  · intro ev d' t' hn hT hpc
    obtain ⟨c', hnc, rfl⟩ := succ_inv hn
    change t'.pc = Ref.Softmax.Site.pc c'.site at hpc
    simp only [Proof.Softmax.Control.next, hs] at hnc
    split at hnc
    · simp only [Option.some.injEq] at hnc
      subst hnc
      intro p hp'
      change p ∈ wFS .arrive (record L d ev .arrive) at hp'
      have hrec : record L d ev .arrive = d.v := by simp [record, hs]
      rw [hrec] at hp'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp'
      have hi' := List.mem_range.mp hi
      have := hT _ (by rw [hpc]; exact wk_arr i hi')
      rw [hpc] at this
      simpa only [wVal, show wPost (Ref.Softmax.Site.pc .arrive) = false by decide,
        Bool.false_eq_true, ↓reduceIte, wV1_nxt _ hi'] using this
    · simp only [Option.some.injEq] at hnc
      subst hnc
      have hm := loopSite_mem5 e (g % L.block) (d.c.i + 1)
      refine conv_b (.inl hs) hT hm ?_ hpc rfl
      rcases hm with h | h | h <;> rw [h] <;> decide

/-- **The words after the round's arrival** (pc 1013). -/
theorem words_arrive {d : D} (hs : d.c.site = .arrive) : WordsStep e L g R0 d := by
  have hp : Ref.Softmax.Site.pc d.c.site = 1013 := by rw [hs]; rfl
  have hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc d.c.site)).isSome = true := by
    rw [hp]; decide +kernel
  have hev : evB (insAt (Ref.Softmax.Site.pc d.c.site)).op = true := by rw [hp]; decide +kernel
  refine words_tab (e := e) (L := L) (g := g) (R0 := R0) (d := d) (k := .b) (ws := d.v.ld)
    (Ref.Softmax.code_at hcode)
    (fun t hP => ev_of hev hP) (fun pc h1 h2 h3 => absurd h3 (by simp [inIvs, wIvs]; omega))
    (by rw [hp]; decide +kernel) (by rw [hp]; decide +kernel) ?_ ?_
  · intro t _ hW _
    rw [hp]
    exact start_b (.inr hs) hW (by decide +kernel) (by decide)
  · intro ev d' t' hn hT hpc
    obtain ⟨c', hnc, rfl⟩ := succ_inv hn
    change t'.pc = Ref.Softmax.Site.pc c'.site at hpc
    simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc
    subst hnc
    have hm := loopSite_mem5 e (g % L.block) (d.c.i + 1)
    refine conv_b (.inr hs) hT hm ?_ hpc rfl
    rcases hm with h | h | h <;> rw [h] <;> decide

private theorem pre63_checks : (Ref.Softmax.slook 806).isSome = true ∧ ldAt 806 326 = true ∧
    okPc (wIvs .p) 807 = true ∧ wKeys .p 807 = 199 :: (List.range 64).map preReg := by
  decide +kernel

/-- **The words after the last preload**: the table of the path from pc 807. -/
theorem words_pre63 {d : D} (hs : d.c.site = .pre 63) : WordsStep e L g R0 d := by
  obtain ⟨hcode, hld, hok, hk⟩ := pre63_checks
  have hpc : Ref.Softmax.Site.pc d.c.site = 806 := by rw [hs]; rfl
  intro t ev u d' t' ins hat hW h199 hc hf hn hr hat'
  obtain ⟨acc, bs, rfl, hpost⟩ := load_post hat (hpc ▸ hcode) (hpc ▸ hld) hc hf
  rcases hpost with ⟨f, hfu⟩ | ⟨v, hv, hu⟩
  · obtain rfl := rtg_fault hfu hr
    have := (machine e L g R0).atD_fault hat'
    rw [hfu] at this
    cases this
  have htpc : t.pc = 806 := by rw [hat.1.1, hpc]
  have hT : TabW .p (Function.update d.v.ld 63 v) u := by
    intro r hr
    have hupc : u.pc = 807 := by rw [hu, htpc]
    rw [hupc, hk] at hr
    rw [hupc]
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [hu]
      simpa [setReg, wVal, wPost, wV1_199] using h199
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have hi' := List.mem_range.mp hi
      simp only [wVal, show wPost 807 = false by decide, Bool.false_eq_true, ↓reduceIte,
        preReg, wV1_pre _ hi']
      rw [hu]
      by_cases h63 : i = 63
      · subst h63
        simp [setReg]
      · simp only [setReg, Function.update_of_ne h63]
        rw [Function.update_of_ne (show 263 + i ≠ 326 by omega)]
        exact hW (preReg i, d.v.ld i) (by
          simp only [wF, hs, wFS, wordF, List.mem_map, List.mem_range]
          exact ⟨i, by omega, rfl⟩)
  have hT' := tab_run (fun pc h1 h2 h3 => absurd h3 (by simp [inIvs, wIvs]; omega))
    (by rw [hu, htpc]; exact hok) (by rw [hu]; exact ⟨rfl, rfl,
      by simpa [setReg] using hat.1.2.2.2.1⟩)
    hT hr
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hpcT := (machine e L g R0).atD_pc hat'
  change t'.pc = Ref.Softmax.Site.pc c'.site at hpcT
  simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc
  subst hnc
  have hm := loopSite_mem5 e (g % L.block) d.c.i
  have hb : loopB (Proof.Softmax.Control.loopSite e (g % L.block) d.c.i) := by
    rcases hm with h | h | h <;> simp [h, loopB]
  intro p hp'
  change p ∈ wFS _ (record L d _ _) at hp'
  exact conv_loop5 hm (by simp [record, hs, hb, hv]) (by simp [record, hs, hb]) hT' hpcT p hp'

/-! ## Steps -/

/-- **The bias words' step of every state.** -/
theorem wordsStep (d : D) : WordsStep e L g R0 d := by
  obtain ⟨⟨s, i, h⟩, v⟩ := d
  cases s with
  | setMaxReg => exact @words_setMaxReg e L g R0 _ rfl
  | bar0 => exact @words_bar0 e L g R0 _ rfl
  | pre j =>
    rcases Nat.lt_or_ge j.val 63 with hj | hj
    · exact @words_pre e L g R0 _ _ rfl hj
    · obtain rfl : j = 63 := Fin.ext (by omega)
      exact @words_pre63 e L g R0 _ rfl
  | nxt j => exact @words_nxt e L g R0 _ _ rfl
  | waitS => exact @words_waitS e L g R0 _ rfl
  | shfl4 => exact @words_shfl4 e L g R0 _ rfl
  | ldS => exact @words_ldS e L g R0 _ rfl
  | waitLd => exact @words_waitLd e L g R0 _ rfl
  | shfl5 => exact @words_shfl5 e L g R0 _ rfl
  | shfl6 => exact @words_shfl6 e L g R0 _ rfl
  | waitO => exact @words_waitO e L g R0 _ rfl
  | bar22 => exact @words_bar22 e L g R0 _ rfl
  | shfl7 => exact @words_shfl7 e L g R0 _ rfl
  | shfl8 => exact @words_shfl8 e L g R0 _ rfl
  | shfl9 => exact @words_shfl9 e L g R0 _ rfl
  | shfl10 => exact @words_shfl10 e L g R0 _ rfl
  | store10 => exact @words_store10 e L g R0 _ rfl
  | bar23 => exact @words_bar23 e L g R0 _ rfl
  | ldL => exact @words_ldL e L g R0 _ rfl
  | shfl11 => exact @words_shfl11 e L g R0 _ rfl
  | shfl12 => exact @words_shfl12 e L g R0 _ rfl
  | ldO => exact @words_ldO e L g R0 _ rfl
  | waitLdO => exact @words_waitLdO e L g R0 _ rfl
  | bar24 => exact @words_bar24 e L g R0 _ rfl
  | stO => exact @words_stO e L g R0 _ rfl
  | waitStO => exact @words_waitStO e L g R0 _ rfl
  | bar20 => exact @words_bar20 e L g R0 _ rfl
  | tmemSt => exact @words_tmemSt e L g R0 _ rfl
  | tmemWait => exact @words_tmemWait e L g R0 _ rfl
  | bar21 => exact @words_bar21 e L g R0 _ rfl
  | arrive => exact @words_arrive e L g R0 _ rfl
  | epilogue => exact @words_epilogue e L g R0 _ rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end
