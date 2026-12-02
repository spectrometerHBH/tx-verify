-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Proof.Ref.PrologueValsV5Cut
public import Kernels.InklingRelDecode.Proof.Ref.PrologueValsV5Pre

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
