-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.Hw.Cluster.Unit
import Kernels.InklingRelDecode.Proof.Cert.Paths0
public import Kernels.InklingRelDecode.Proof.Ref.PrologueV5PreloadCode
public import Kernels.InklingRelDecode.Proof.Ref.PrologueValsV5Base

/-! ## Ref.PrologueValsV5Pre -/

section

public section

/-! # The prologue's value machine: the data steps of the preload (pure V5)

The sites of a preload block that compute a data fact of their successor:

* the block-table load `(b, h)` (`Site.lb b h`) returns the page word; the code after it computes
  the row of the page (`mad.lo`, the word times the page stride plus the head's row offset) and,
  after the first load of block 0, the head's row and column offsets (`dataStep_lb`);
* the elections of the first two copies of block `b` (`Site.pel b 0`, `Site.pel b 1`) are followed
  by the columns of the two half tiles (the broadcast bit times 64 plus the head's column offset,
  plus 128 for the second half, `dataStep_pel`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue Proof.Prologue.Data Ref.Prologue

noncomputable section
set_option maxRecDepth 65536

variable {Q : Params} {L : Launch} {g : Nat} {w : Value}

/-! ## Arithmetic of the computed words -/

theorem u32_of_mod {x y : Nat} (h : x % 2 ^ 32 = y % 2 ^ 32) : u32 x = u32 y := by
  simp only [u32, h]

theorem mad_mod (A P Y : Nat) :
    (A % 2 ^ 32 * (P % 2 ^ 32) % 2 ^ 64 + Y % 2 ^ 32) % 2 ^ 32 =
      (A % 2 ^ 32 * P + Y) % 2 ^ 32 := by
  have h1 : A % 2 ^ 32 * (P % 2 ^ 32) % 2 ^ 64 ≡ A % 2 ^ 32 * P [MOD 2 ^ 32] :=
    (Nat.mod_mod_of_dvd _ (by decide) : _ ≡ _ [MOD 2 ^ 32]).trans
      ((Nat.mod_modEq P _).mul_left _)
  exact h1.add (Nat.mod_modEq Y _)

/-- `mad.lo.s32 d, a, b, c` on a loaded word and two 32-bit words. -/
theorem ex_madrow {t u : TState} {d a b c : Nat} {v : Value} {P Y : Nat}
    (ha : t.regs a = some v) (hb : t.regs b = some (u32 P)) (hc : t.regs c = some (u32 Y))
    (h : execLocal L g t (.int ⟨.mad .lo, .int .s 32, false, [some d],
      [.reg a, .reg b, .reg c]⟩) = .ok u) :
    u = PTX.next (setReg t d (u32 ((word v).toNat * P + Y))) := by
  have hrule : (Op.int ⟨.mad .lo, .int .s 32, false, [some d],
      [.reg a, .reg b, .reg c]⟩).rule = some .threadInt := rfl
  have hrb : readBits L g t 32 (.reg b) = .ok (truncBits 32 (BitVec.ofNat 64 (P % 2 ^ 32))) := by
    simp [readBits, readReg, hb, u32, b32, bind, Except.bind, pure, Except.pure]
  have hrc : readBits L g t 32 (.reg c) = .ok (truncBits 32 (BitVec.ofNat 64 (Y % 2 ^ 32))) := by
    simp [readBits, readReg, hc, u32, b32, bind, Except.bind, pure, Except.pure]
  cases hx : bitsOf v with
  | none =>
    obtain ⟨f, hf⟩ := readBits_bitsOf_none (L := L) (g := g) (w := 32) ha hx
    simp only [execLocal, hrule, execInt, hf, bind, Except.bind, DType.width] at h
    cases h
  | some x =>
    have hr := readBits_bitsOf (L := L) (g := g) (w := 32) ha hx
    simp only [execLocal, hrule, execInt, DType.width, hr, hrb, hrc, bind, Except.bind, pure,
      Except.pure, Except.ok.injEq] at h
    subst h
    simp only [word, hx, Option.getD_some, u32, b32]
    congr 3
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_add]
    have e1 : ∀ n, n % 2 ^ 32 % 2 ^ 64 = n % 2 ^ 32 := fun n =>
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    have e2 : ∀ n, n % 2 ^ 64 % 2 ^ 32 = n % 2 ^ 32 := fun n =>
      Nat.mod_mod_of_dvd n (by decide)
    simp only [e1, e2, Nat.mod_mod]
    exact mad_mod _ _ _

/-- `mul.lo.s32 d, a, c` on two 32-bit words. -/
theorem ex_mul32 {t : TState} {d a c A C : Nat} (ha : t.regs a = some (u32 A))
    (hc : t.regs c = some (u32 C)) :
    execLocal L g t (.int ⟨.mul .lo, .int .s 32, false, [some d], [.reg a, .reg c]⟩) =
      .ok (PTX.next (setReg t d (u32 (A * C)))) := by
  rw [ex_mullo ha hc]
  congr 3
  exact u32_of_mod (by rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod])

/-! ## Data facts through a written state -/

/-- A data register outside an overlay's keys keeps the fact's value. -/
theorem keep_fact {m : List (Nat × Value)} {regs : Nat → Option Value} {τ : Tag} {v : Value}
    (hr : regs τ.reg = some v) (hk : τ.reg ∉ m.map Prod.fst) : toRegsOver m regs τ.reg = some v :=
  (toRegsOver_of_fresh (freshFrom_iff.mpr hk)).trans hr

/-- The values of the data facts other than the rows, columns and query halves depend on the
launch only. -/
theorem tval_congr {d d' : Data.D} {τ : Tag} (hv : d'.v = d.v)
    (hb : d'.c.broadcast = d.c.broadcast) (hq : ∀ t grp, queryOn t grp d'.c = queryOn t grp d.c) :
    tval Q L g d' τ = tval Q L g d τ := by
  cases τ <;> simp [tval, qv, hv, hb, hq]

/-! ## The block-table loads -/

/-- The destination of block-table load `h` of block `k`. -/
@[expose] def lbDst : Fin 3 → Fin 2 → Nat
  | 0, 0 => 681 | 0, 1 => 687 | 1, 0 => 701 | 1, 1 => 707 | 2, 0 => 723 | 2, 1 => 729

private theorem lb_shape (k : Fin 3) (h : Fin 2) :
    ∃ a base, plLbIns k h = ⟨none, .mem a⟩ ∧ a.rule = some .threadAccess ∧
      a.locSpace? = some .global ∧ a.addr.base = .reg base 64 ∧ a.kind = .load ∧
      a.sem = .weak ∧ a.nc = false ∧ a.regs = [lbDst k h] ∧ (Op.mem a).isLocal = false := by
  fin_cases k <;> fin_cases h <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The site after block-table load `h`. -/
@[expose] def afterLb (k : Fin 3) (h : Fin 2) : Site := if h.val = 0 then .pb k 1 else .pb k 3

/-- The local instructions after block-table load `h` of block `k`. -/
private def lbPath : Fin 3 → Fin 2 → List (Nat × Instr)
  | 0, 0 => Cert.Paths0.path_entry_23 | 1, 0 => Cert.Paths0.path_entry_33
  | 2, 0 => Cert.Paths0.path_entry_43 | 0, 1 => Cert.Paths0.path_entry_27
  | 1, 1 => Cert.Paths0.path_entry_37 | 2, 1 => Cert.Paths0.path_entry_47

private theorem lbPath_ok : ∀ (k : Fin 3) (h : Fin 2), checkCodeTable kernel (lbPath k h)
  | 0, 0 => Cert.Paths0.path_entry_23_ok | 1, 0 => Cert.Paths0.path_entry_33_ok
  | 2, 0 => Cert.Paths0.path_entry_43_ok | 0, 1 => Cert.Paths0.path_entry_27_ok
  | 1, 1 => Cert.Paths0.path_entry_37_ok | 2, 1 => Cert.Paths0.path_entry_47_ok

/-- The facts after a block-table load: the row it computes, and facts it carries. -/
private theorem lb_tags : ∀ (k : Fin 3) (h : Fin 2), ∀ τ ∈ tags (afterLb k h),
    τ = .row k h ∨ ((k, h) = (0, 0) ∧ (τ = .oy ∨ τ = .ox)) ∨
      (τ ∈ tags (.lb k h) ∧ τ.reg ≠ lbDst k h ∧ τ.reg ≠ Tag.reg (.row k h) ∧
        ((k, h) = (0, 0) → τ.reg ≠ 494 ∧ τ.reg ≠ 495)) := by
  decide +kernel

private theorem lb_rows : ∀ (k : Fin 3) (h : Fin 2) (k' : Fin 3) (h' : Fin 2),
    Tag.row k' h' ∈ tags (.lb k h) → (k', h') ≠ (k, h) := by
  decide +kernel

private theorem lb_facts : ∀ (k : Fin 3) (h : Fin 2), Tag.stride ∈ tags (.lb k h) ∧
    ((k, h) = (0, 0) → Tag.rows ∈ tags (.lb k h) ∧ Tag.cols ∈ tags (.lb k h)) ∧
    ((k, h) ≠ (0, 0) → Tag.oy ∈ tags (.lb k h)) := by
  decide +kernel

/-- The successor of a block-table load: its word in the record. -/
theorem lb_succ {d d' : Data.D} {k : Fin 3} {h : Fin 2} {acc : Acc} {bs : List (Option Byte)}
    (hs : d.c.site = .lb k h) (hn : succ Q L g d ⟨Site.pc (.lb k h), .rd acc bs⟩ = some (some d')) :
    d'.c = {d.c with site := afterLb k h} ∧
      d'.v = ⟨Function.update d.v.pay k (Function.update (d.v.pay k) h (loadVal bs)), d.v.q⟩ := by
  obtain ⟨c, hc, rfl⟩ := succ_split hn
  obtain ⟨⟨s, a1, a2, a3, a4, a5⟩, vv⟩ := d
  simp only at hs
  subst hs
  refine ⟨?_, by simp [record]⟩
  fin_cases h <;> simp only [Ref.Prologue.next] at hc <;> exact (Option.some.inj
    (Option.some.inj hc)).symm ▸ rfl

/-- The values of the facts a block-table load carries. -/
private theorem lb_tval {d d' : Data.D} {k : Fin 3} {h : Fin 2} {bs : List (Option Byte)}
    (hc : d'.c = {d.c with site := afterLb k h})
    (hv : d'.v = ⟨Function.update d.v.pay k (Function.update (d.v.pay k) h (loadVal bs)), d.v.q⟩)
    {τ : Tag} (hτ : τ ∈ tags (.lb k h)) : tval Q L g d' τ = tval Q L g d τ := by
  cases τ with
  | row k' h' =>
    have hne := lb_rows k h k' h' hτ
    simp only [tval, hv]
    by_cases hk : k' = k
    · subst hk
      have hh : h' ≠ h := fun e => hne (by rw [e])
      simp [Function.update_of_ne hh]
    · simp [Function.update_of_ne hk]
  | col _ _ => simp [tval, hc]
  | qh _ | qw _ _ =>
    have hq : ∀ t grp, queryOn t grp d'.c = queryOn t grp d.c := fun t grp => by rw [hc]; rfl
    simp [tval, qv, hv, hq]
  | _ => rfl

/-- The row a block-table load computes. -/
private theorem lb_row {d d' : Data.D} {k : Fin 3} {h : Fin 2} {bs : List (Option Byte)}
    {v : Value} (hl : loadVal bs = v)
    (hv : d'.v = ⟨Function.update d.v.pay k (Function.update (d.v.pay k) h (loadVal bs)), d.v.q⟩) :
    tval Q L g d' (.row k h) = rowVal Q L g v := by
  simp [tval, hv, hl]

/-- Read a register through an overlay and match the evaluation lemma's operand. -/
local macro "prd" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (pread [$ts,*] <;> try exact rfl))

set_option hygiene false in
/-- Close the facts after a block-table load. -/
local macro "lb_close" : tactic => `(tactic| (
  apply walk_nil
  refine ⟨by dsimp only; decide, by dsimp only; decide, fun τ hτ => ?_⟩
  dsimp only
  rw [hd's] at hτ
  rcases lb_tags _ _ τ hτ with rfl | ⟨hkh, hτo | hτo⟩ | ⟨hτ', hne1, hne2, hne3⟩
  · rw [lb_row hlv hv']
    pread []
    first
      | rfl
      | (simp only [rowVal, Option.some.injEq]
         refine u32_of_mod ?_
         simp only [Nat.add_mod (_ * _), Nat.mul_mod (Q.headRows % _)]
         simp [Nat.mul_mod, Nat.add_mod])
  · first | (cases hkh; done) | (subst hτo; pread []; first | rfl | simp [tval])
  · first | (cases hkh; done) | (subst hτo; pread []; first | rfl | simp [tval])
  · rw [lb_tval hc' hv' hτ']
    refine keep_fact (hD τ hτ') ?_
    simp only [lbDst, Tag.reg, List.getD_cons_zero, List.getD_cons_succ, Fin.isValue,
      Fin.val_zero, Fin.val_one, Nat.reduceMul, Nat.reduceAdd] at hne1 hne2 hne3 ⊢
    simp_all))

/-- **The data step of block-table load `(k, h)`**: the page word, the row it computes and, after
the first load of block 0, the head's row and column offsets. -/
theorem dataStep_lb (k : Fin 3) (h : Fin 2) (d : Data.D) (hs : d.c.site = .lb k h) :
    DataStepS Q L g w d := by
  obtain ⟨mm, base, hins, hr, hl, hb, hk, hsem, hnc, hregs, hloc⟩ := lb_shape k h
  apply dataStep_of
  intro t e u d' ins ha hi hc hf hn
  obtain rfl : ins = ⟨none, .mem mm⟩ := by
    rw [hs, pl_lb_code, hins] at hc; exact (Option.some.inj hc).symm
  change Fires (Site.pc d.c.site) _ _ _ at hf
  rw [hs] at hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_fires hr hl hb hk hsem hnc hf
  obtain ⟨hc', hv'⟩ := lb_succ hs hn
  have hd's : d'.c.site = afterLb k h := by rw [hc']
  refine ⟨Site.pc (afterLb k h), pc_ge _, region_tags (pc_ge _)
    (fun τ hτ => tag_before (hd's ▸ hτ)), ?_⟩
  obtain ⟨⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr5⟩, hD⟩ := ha
  obtain ⟨⟨s, a1, a2, a3, a4, a5⟩, vv⟩ := d
  simp only at hs
  subst hs
  obtain ⟨pc, regs, cf, sub, acc', fault⟩ := t
  obtain rfl : pc = Site.pc (.lb k h) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc' = [] := hacc
  obtain rfl : fault = none := hfl
  have h479 : regs 479 = some (u32 (ctaY L g)) := (coords_iff.mp hr5.1).2.1
  change ∀ τ ∈ tags (.lb k h), regs τ.reg = some (tval Q L g _ τ) at hD
  obtain ⟨hst, h00, hoy⟩ := lb_facts k h
  have h529 := hD _ hst
  simp only [tval, Tag.reg] at h529
  rw [hregs]
  cases hvb : rebuild 3 bs with
  | error f' => exact reach_fault (afterLoad_fault hvb)
  | ok v =>
    rw [afterLoad_over hvb]
    have hlv : loadVal bs = v := by simp [loadVal, hvb, Except.toOption]
    refine walk_reach (lbPath_ok k h) ?_
    fin_cases k <;> fin_cases h
    · obtain ⟨hrw, hcl⟩ := h00 rfl
      have h530 := hD _ hrw
      have h531 := hD _ hcl
      simp only [tval, Tag.reg] at h530 h531
      dsimp only [lbPath, Cert.Paths0.path_entry_23, lbDst]
      refine walk_det _ rfl (by decide) rfl rfl
        (fun u1 hu => (Except.ok.inj ((ex_mul32 (by prd [h530]) (by prd [h479])).symm.trans
          hu)).symm) ?_
      pnorm
      refine walk_det _ rfl (by decide) rfl rfl
        (fun u1 hu => ex_madrow (by prd []) (by prd [h529]) (by prd []) hu) ?_
      pnorm
      refine walk_det _ rfl (by decide) rfl rfl
        (fun u1 hu => (Except.ok.inj ((ex_mul32 (by prd [h531]) (by prd [h479])).symm.trans
          hu)).symm) ?_
      pnorm
      lb_close
    all_goals
      have h494 := hD _ (hoy (by decide))
      simp only [tval, Tag.reg] at h494
      dsimp only [lbPath, Cert.Paths0.path_entry_33, Cert.Paths0.path_entry_43,
        Cert.Paths0.path_entry_27, Cert.Paths0.path_entry_37, Cert.Paths0.path_entry_47, lbDst]
      refine walk_det _ rfl (by decide) rfl rfl
        (fun u1 hu => ex_madrow (by prd []) (by prd [h529]) (by prd [h494]) hu) ?_
      pnorm
      lb_close


/-! ## The column elections -/

private def pelLane : Fin 3 → Fin 4 → Nat
  | 0, 0 => 694 | 0, 1 => 698 | 1, 0 => 715 | 1, 1 => 720 | 2, 0 => 737 | 2, 1 => 742
  | _, _ => 0

private def pelPred : Fin 3 → Fin 4 → Nat
  | 0, 0 => 58 | 0, 1 => 60 | 1, 0 => 68 | 1, 1 => 69 | 2, 0 => 77 | 2, 1 => 78
  | _, _ => 0

private theorem pel_op (k : Fin 3) (j : Fin 4) (hj : j.val < 2) :
    (plElIns k j).op = .warp ⟨.elect, none, [some (pelLane k j),
      some (pelPred k j)], [], some (.imm (-1))⟩ := by
  revert hj; fin_cases k <;> fin_cases j <;> intro hj <;> first | rfl | (simp at hj)

/-- The local instructions between election `j` of block `k` and its copy. -/
private def pelPath : Fin 3 → Fin 4 → List (Nat × Instr)
  | 0, 0 => Cert.Paths0.path_entry_24 | 0, 1 => Cert.Paths0.path_entry_25
  | 1, 0 => Cert.Paths0.path_entry_34 | 1, 1 => Cert.Paths0.path_entry_35
  | 2, 0 => Cert.Paths0.path_entry_44 | 2, 1 => Cert.Paths0.path_entry_45
  | _, _ => []

private theorem pelPath_ok (k : Fin 3) (j : Fin 4) (hj : j.val < 2) :
    checkCodeTable kernel (pelPath k j) := by
  revert hj
  fin_cases k <;> fin_cases j <;> intro hj <;> try (simp at hj; done)
  · exact Cert.Paths0.path_entry_24_ok
  · exact Cert.Paths0.path_entry_25_ok
  · exact Cert.Paths0.path_entry_34_ok
  · exact Cert.Paths0.path_entry_35_ok
  · exact Cert.Paths0.path_entry_44_ok
  · exact Cert.Paths0.path_entry_45_ok

/-- The facts at the copy after a column election: the column it computes, and facts it
carries. -/
private theorem pel_tags : ∀ (k : Fin 3) (j : Fin 4), j.val < 2 →
    ∀ τ ∈ tags (.ptc k j), τ = .col k ⟨j.val % 2, by omega⟩ ∨ τ ∈ tags (.pel k j) := by
  decide +kernel

private theorem pel_facts : ∀ (k : Fin 3) (j : Fin 4), j.val < 2 → Tag.ox ∈ tags (.pel k j) ∧
    (j.val = 1 → Tag.col k 0 ∈ tags (.pel k j)) := by
  decide +kernel

/-- The successors of a column election: its copy, or the site after it. -/
private theorem pel_sub (k : Fin 3) (j : Fin 4) (hj : j.val < 2) (c : Control.D) (tid n : Nat) :
    ∀ τ ∈ tags (afterCopy c tid n k j), τ ∈ tags (.ptc k j) := by
  revert hj
  fin_cases j <;> intro hj <;> try (simp at hj; done)
  · show ∀ τ ∈ tags (.pb k 2), τ ∈ tags (.ptc k 0)
    revert k; decide +kernel
  · show ∀ τ ∈ tags (.lb k 1), τ ∈ tags (.ptc k 1)
    revert k; decide +kernel

/-- The successor of an election keeps the words and the broadcast. -/
theorem elect_succ {d d' : Data.D} {k : Fin 3} {j : Fin 4} {e : Event}
    (hs : d.c.site = .pel k j) (hn : succ Q L g d e = some (some d')) :
    d'.v = d.v ∧ d'.c.broadcast = d.c.broadcast ∧ d'.c.first = d.c.first ∧
      d'.c.last = d.c.last ∧
      (d'.c.site = .ptc k j ∨ d'.c.site = afterCopy d.c (g % L.block)
        (preload Q.splits ((L.ctaidOf (g / L.block)).get .x) d.c) k j) := by
  obtain ⟨c, hc, rfl⟩ := succ_split hn
  have hv : record d e = d.v := record_keep (by rw [hs]; nofun) (by rw [hs]; nofun)
  obtain ⟨⟨s, a1, a2, a3, a4, a5⟩, vv⟩ := d
  simp only at hs
  subst hs
  simp only [Ref.Prologue.next] at hc
  split at hc
  · obtain rfl := Option.some.inj (Option.some.inj hc)
    refine ⟨hv, rfl, rfl, rfl, ?_⟩
    dsimp only
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  · cases hc

/-- The query guards of a successor with the same request words. -/
theorem queryOn_congr {c c' : Control.D} (h1 : c'.first = c.first) (h2 : c'.last = c.last) :
    ∀ t grp, queryOn t grp c' = queryOn t grp c := by
  intro t grp
  simp only [queryOn, qlen, h1, h2]

set_option hygiene false in
/-- Close the facts after a column election. -/
local macro "pel_close" : tactic => `(tactic| (
  apply walk_nil
  refine ⟨by dsimp only; decide, by dsimp only; decide, fun τ hτ => ?_⟩
  dsimp only
  rcases pel_tags _ _ hj τ hτ with rfl | hτ'
  · pread []
    simp only [tval, colVal, word] at *
    first
      | rfl
      | (simp only [u32, b32, Option.some.injEq, Value.bits.injEq, true_and]
         apply BitVec.eq_of_toNat_eq
         simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft,
           Nat.shiftLeft_eq, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.reducePow,
           Nat.reduceMod, Nat.reduceMul, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofInt,
           Int.reduceMod, Int.reduceToNat, Nat.cast_ofNat, Nat.reduceLeDiff, ↓reduceIte]
         omega)
  · refine keep_fact (hD τ hτ') ?_
    simp only [List.map_cons, List.map_nil]
    revert hτ'
    revert τ
    decide +kernel))

/-- **The data step of a column election** (`Site.pel k j`, `j < 2`): the column of half `j` of
block `k`. -/
theorem dataStep_pel (k : Fin 3) (j : Fin 4) (hj : j.val < 2) (d : Data.D)
    (hs : d.c.site = .pel k j) :
    DataStepS Q L g w d := by
  apply dataStep_of
  intro t e u d' ins ha hi hc hf hn
  obtain rfl : ins = plElIns k j := by
    rw [hs, pl_pel_code] at hc; exact (Option.some.inj hc).symm
  change Fires (Site.pc d.c.site) _ _ _ at hf
  rw [hs, pel_op k j hj] at hf
  obtain ⟨mask, inst, leader, rfl, rfl⟩ := elect_fires hf
  obtain ⟨hv, hb, h1', h2', hsite⟩ := elect_succ hs hn
  have hsub : ∀ τ ∈ tags d'.c.site, τ ∈ tags (.ptc k j) := by
    rcases hsite with h' | h'
    · rw [h']; exact fun τ hτ => hτ
    · rw [h']; exact pel_sub k j hj _ _ _
  refine ⟨Site.pc (.ptc k j), pc_ge _, region_tags (pc_ge _) (fun τ hτ => ?_), ?_⟩
  · have := tag_before (hsub τ hτ)
    revert this hj
    generalize tagPc τ = n
    fin_cases k <;> fin_cases j <;> simp [Site.pc, ptcPc]
  refine reach_mono (fun t1 hP => ⟨hP.1, hP.2.1, fun τ hτ => ?_⟩) (P := fun t1 =>
    Site.pc (.ptc k j) ≤ t1.pc ∧ t1.pc ≤ 574 ∧
      ∀ τ ∈ tags (.ptc k j), t1.regs τ.reg = some (tval Q L g d τ)) ?_
  · rw [hP.2.2 τ (hsub τ hτ)]
    exact congrArg some (tval_congr hv hb (queryOn_congr h1' h2')).symm
  obtain ⟨⟨R0, hpc, hsub', hacc, hfl, hR, hF, hr5⟩, hD⟩ := ha
  obtain ⟨⟨s, a1, a2, a3, a4, a5⟩, vv⟩ := d
  simp only at hs
  subst hs
  obtain ⟨pc, regs, cf, sb, acc', fault⟩ := t
  obtain rfl : pc = Site.pc (.pel k j) := hpc
  obtain rfl : sb = 0 := hsub'
  obtain rfl : acc' = [] := hacc
  obtain rfl : fault = none := hfl
  change ∀ τ ∈ tags (.pel k j), regs τ.reg = some (tval Q L g _ τ) at hD
  obtain ⟨hox, hc0⟩ := pel_facts k j hj
  have h495 := hD _ hox
  simp only [tval, Tag.reg] at h495
  rw [next_setReg2_over]
  refine walk_reach (pelPath_ok k j hj) ?_
  revert hj hc0
  fin_cases k <;> fin_cases j <;> intro hj hc0 <;> try (simp at hj; done)
  · have hbc := pre5_key hr5 (.bc 0) (by decide)
    simp only [AKey.regN, AKey.val, List.getD_cons_zero, Fin.isValue, Fin.val_zero] at hbc
    dsimp only [pelPath, Cert.Paths0.path_entry_24, pelLane, pelPred]
    pwalk_step []
    pwalk_step []
    refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
    obtain rfl := ex_and1 (by prd [hbc]) hu
    pnorm
    pwalk [h495, u32]
    pel_close
  · have h683 := hD _ (hc0 rfl)
    simp only [tval, Tag.reg, colVal, u32, b32] at h683
    dsimp only [pelPath, Cert.Paths0.path_entry_25, pelLane, pelPred]
    pwalk_step []
    pwalk_step []
    pex_step (ex_addi (by pread []; exact h683))
    pel_close
  · have hbc := pre5_key hr5 (.bc 1) (by decide)
    simp only [AKey.regN, AKey.val, List.getD_cons_zero, List.getD_cons_succ, Fin.isValue,
      Fin.val_one] at hbc
    dsimp only [pelPath, Cert.Paths0.path_entry_34, pelLane, pelPred]
    pwalk_step []
    refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
    obtain rfl := ex_and1 (by prd [hbc]) hu
    pnorm
    pwalk [h495, u32]
    pel_close
  · have h683 := hD _ (hc0 rfl)
    simp only [tval, Tag.reg, colVal, u32, b32] at h683
    dsimp only [pelPath, Cert.Paths0.path_entry_35, pelLane, pelPred]
    pwalk_step []
    pwalk_step []
    pex_step (ex_addi (by pread []; exact h683))
    pel_close
  · have hbc := pre5_key hr5 (.bc 2) (by decide)
    simp only [AKey.regN, AKey.val, List.getD_cons_zero, List.getD_cons_succ, Fin.isValue,
      Fin.val_two] at hbc
    dsimp only [pelPath, Cert.Paths0.path_entry_44, pelLane, pelPred]
    pwalk_step []
    refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
    obtain rfl := ex_and1 (by prd [hbc]) hu
    pnorm
    pwalk [h495, u32]
    pel_close
  · have h683 := hD _ (hc0 rfl)
    simp only [tval, Tag.reg, colVal, u32, b32] at h683
    dsimp only [pelPath, Cert.Paths0.path_entry_45, pelLane, pelPred]
    pwalk_step []
    pwalk_step []
    pex_step (ex_addi (by pread []; exact h683))
    pel_close

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals

end

end
