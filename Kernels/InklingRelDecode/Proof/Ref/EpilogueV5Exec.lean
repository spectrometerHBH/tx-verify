-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Tactics.PccClose
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Mem
import Kernels.InklingRelDecode.Proof.Cert.Paths5
public import Kernels.InklingRelDecode.Proof.Ref.EpilogueV5Run

/-! ## Ref.EpilogueV5Exec -/

section

public section

/-! # The address arithmetic of the epilogue (`Ref/EpilogueV5Exec.lean`)

The register anchors of `Ref/Epilogue.lean` as numbers, and the runs of the store gate:

* `run_gate`: from the gate (pc 2674) with the hand-off registers `Keep`, the row index, the LSE
  address and the store predicates (pcs 2674 to 2681), then the LSE store (`lead && valid`) or
  the output addresses and the first store or, for an invalid row, the end of the stores;
* `run_addr`: the output addresses (pcs 2683 to 2750) from the row index word;
* `run_skips`: the skipped output stores of an invalid row;
* `run_gap`: the unpack between two output stores. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.Proof Proof.Epilogue

noncomputable section
set_option linter.constructorNameAsVariable false

variable {e : Entry} {L : Launch} {g : Nat}

/-! ## The anchors as numbers -/

theorem rLow_eq : rLow = 3 := by kernel_rfl
theorem rBase_eq : rBase = 463 := by kernel_rfl
theorem rSkip_eq : rSkip = 173 := by kernel_rfl
theorem rValid_eq : rValid = 175 := by kernel_rfl
theorem rLead_eq : rLead = 174 := by kernel_rfl
theorem rLaneT_eq : rLaneT = 176 := by kernel_rfl
theorem rPoll_eq : rPoll = 2612 := by kernel_rfl
theorem rWarp_eq : rWarp = 464 := by kernel_rfl
theorem rRecv_eq : rRecv = 1828 := by kernel_rfl
theorem rFinal_eq : rFinal = 624 := by kernel_rfl
theorem rZero_eq : rZero = 1760 := by kernel_rfl
theorem rTmBase_eq : rTmBase = 491 := by kernel_rfl
theorem rTokens_eq : rTokens = 533 := by kernel_rfl
theorem rSplit_eq : rSplit = 478 := by kernel_rfl
theorem rToken_eq : rToken = 496 := by kernel_rfl
theorem rFirst_eq : rFirst = 610 := by kernel_rfl
theorem rHead_eq : rHead = 497 := by kernel_rfl
theorem rLseBase_eq : rLseBase = 2024 := by kernel_rfl
theorem rTid_eq : rTid = 462 := by kernel_rfl
theorem rTile_eq : rTile = 1898 := by kernel_rfl
theorem rOut_eq : rOut = 2023 := by kernel_rfl
theorem rHalf_eq : rHalf = 1956 := by kernel_rfl
theorem rLseAddr_eq : rLseAddr = 2379 := by kernel_rfl
theorem rAddr_eq (k : Fin 64) : rAddr k = 2380 + k.val := by revert k; decide +kernel

/-- Rewrite the anchors to their numbers. -/
macro "epi_lits" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [rLow_eq, rBase_eq, rSkip_eq, rValid_eq, rLead_eq, rLaneT_eq, rPoll_eq,
    rWarp_eq, rRecv_eq, rFinal_eq, rZero_eq, rTmBase_eq, rTokens_eq, rSplit_eq, rToken_eq,
    rFirst_eq, rHead_eq, rLseBase_eq, rTid_eq, rTile_eq, rOut_eq, rHalf_eq, rLseAddr_eq] $[$loc]?)

/-! ## Tracked register sets -/

/-- The registers of `Keep`. -/
@[expose] def keepS : List Nat :=
  [rLow, rBase, rValid, rTid, rWarp, rTmBase, rTokens, rSplit, rToken, rHead, rFirst, rLseBase,
    rOut, rHalf]

/-- The registers of `EntryRegs`. -/
@[expose] def entryS : List Nat := keepS ++ [rSkip, rFinal, rZero]

/-- The registers of the output stores. -/
@[expose] def storeS : List Nat := rLow :: rBase :: rValid :: (List.finRange 64).map rAddr

local macro "mem_s" : tactic =>
  `(tactic| simp only [keepS, entryS, storeS, List.mem_cons, List.mem_append, true_or, or_true,
    List.mem_map, List.mem_finRange, true_and, exists_eq])

theorem stable_keep : Stable keepS (Keep e L g) := by
  intro regs regs' h hS
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨(hS _ (by mem_s)).trans h1, (hS _ (by mem_s)).trans h2, (hS _ (by mem_s)).trans h3,
    (hS _ (by mem_s)).trans h4, (hS _ (by mem_s)).trans h5, (hS _ (by mem_s)).trans h6,
    (hS _ (by mem_s)).trans h7, (hS _ (by mem_s)).trans h8, (hS _ (by mem_s)).trans h9,
    (hS _ (by mem_s)).trans h10, (hS _ (by mem_s)).trans h11, (hS _ (by mem_s)).trans h12,
    (hS _ (by mem_s)).trans h13, (hS _ (by mem_s)).trans h14⟩

theorem stable_entry : Stable entryS (EntryRegs e L g) := by
  intro regs regs' h hS
  obtain ⟨hk, h1, h2, h3⟩ := h
  exact ⟨stable_keep _ _ hk (fun r hr => hS r (List.mem_append_left _ hr)),
    (hS _ (by mem_s)).trans h1, (hS _ (by mem_s)).trans h2, (hS _ (by mem_s)).trans h3⟩

theorem stable_keepRecv {v : Value} :
    Stable (rRecv :: keepS) (fun regs => Keep e L g regs ∧ regs rRecv = some v) := by
  intro regs regs' h hS
  exact ⟨stable_keep _ _ h.1 (fun r hr => hS r (List.mem_cons_of_mem _ hr)),
    (hS _ List.mem_cons_self).trans h.2⟩

theorem stable_store {j : Nat} : Stable storeS (StoreRegs e L g j) := by
  intro regs regs' h hS
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨(hS _ (by mem_s)).trans h1, (hS _ (by mem_s)).trans h2⟩, (hS _ (by mem_s)).trans h3,
    fun k hk => (hS _ ?_).trans (h4 k hk)⟩
  simp only [storeS, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
  exact .inr (.inr (.inr ⟨k, rfl⟩))

/-- The registers of an invalid row's skipped stores. -/
@[expose] def SkipRegs (e : Entry) (L : Launch) (g : Nat) (regs : Nat → Option Value) : Prop :=
  TailRegs e L g regs ∧ regs rValid = some (.pred false)

theorem stable_skip : Stable storeS (SkipRegs e L g) := by
  intro regs regs' h hS
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨⟨(hS _ (by mem_s)).trans h1, (hS _ (by mem_s)).trans h2⟩, (hS _ (by mem_s)).trans h3⟩

/-- An overlay whose keys avoid `S` keeps a register predicate that only reads `S`. -/
theorem stable_over {S : List Nat} {R : (Nat → Option Value) → Prop} (hS : Stable S R)
    {m : List (Nat × Value)} {base : Nat → Option Value}
    (hm : (m.map Prod.fst).all (fun k => !S.contains k) = true) (h : R base) :
    R (toRegsOver m base) := by
  refine hS _ _ h fun r hr => toRegsOver_of_fresh ?_
  rw [freshFrom_iff]
  intro hk
  have := List.all_eq_true.mp hm r hk
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hr] at this
  cases this

local macro "fresh_tac" : tactic =>
  `(tactic| (simp only [List.map_cons, List.map_nil]; decide +kernel))

/-! ## Word arithmetic helpers -/

private theorem readBits_bitsOf {t : TState} {r w : Nat} {v : Value} {x : BitVec 64}
    (hx : Control.bitsOf v = some x) (hr : t.regs r = some v) :
    readBits L g t w (.reg r) = .ok (truncBits w x) := by
  cases v with
  | bits w' y =>
    simp only [Control.bitsOf, Option.some.injEq] at hx
    subst hx
    simp [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
  | ptr => simp [Control.bitsOf] at hx
  | policy => simp [Control.bitsOf, Value.bitPattern] at hx
  | _ =>
    simp only [Control.bitsOf] at hx
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hx
    simp only [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
    rw [hn]

/-- `add.s32 d, a, b` of a word and a register whose value has a bit pattern. -/
private theorem execLocal_add_word {t : TState} {d a b : Nat} {x y : BitVec 64} {v : Value}
    (ha : t.regs a = some (.bits 32 x)) (hb : t.regs b = some v)
    (hv : Control.bitsOf v = some y) :
    execLocal L g t (.int
        { op := .add, ty := .int .s 32, sat := false, dsts := [some d], srcs := [.reg a, .reg b] })
      =
      .ok (PTX.next (setReg t d (.bits 32 (truncBits 32 (truncBits 32 x + truncBits 32 y))))) := by
  have hrb := readBits_bitsOf (L := L) (g := g) (w := 32) hv hb
  have hra : readBits L g t 32 (.reg a) = .ok (truncBits 32 x) := by
    simp [readBits, readReg, ha, bind, Except.bind, pure, Except.pure]
  cases v with
  | ptr => simp [Control.bitsOf] at hv
  | _ =>
    rw [execLocal_int rfl]
    simp only [execInt, readValue, readReg, ha, hb, DType.width, bind, Except.bind, pure,
      Except.pure, hra, hrb]

/-- `add.s64 d, a, k` of a 64-bit word and an immediate. -/
private theorem execLocal_add64_imm {t : TState} {d a : Nat} {k : Int} {x : BitVec 64}
    (ha : t.regs a = some (.bits 64 x)) :
    execLocal L g t (.int
        { op := .add, ty := .int .s 64, sat := false, dsts := [some d], srcs := [.reg a, .imm k] })
      =
      .ok (PTX.next (setReg t d
        (.bits 64 (truncBits 64 (truncBits 64 x + truncBits 64 (BitVec.ofInt 64 k)))))) := by
  rw [execLocal_int rfl]
  simp only [execInt, readValue, readReg, readBits, ha, bind, Except.bind, pure, Except.pure]
  rfl

/-! ## The floating registers -/

/-- The registers of the row's floating data the strict window tracks along the address
arithmetic: the LSE word and its selector, the 32 normalized pairs and the 64 unpacked words. -/
@[expose] def floatS : List Nat :=
  524 :: 178 :: 1831 :: (List.range' 2479 32 ++ List.range' 1832 64)

theorem stable_true : Stable floatS (fun _ => True) := fun _ _ _ _ => trivial

/-! ## The store gate -/

/-- After pc 2674: the row word `tokens * split + token`. -/
@[expose] def Gate1 (e : Entry) (L : Launch) (g : Nat) (regs : Nat → Option Value) : Prop :=
  Keep e L g regs ∧ regs (dstAt (Site.pc .lse - 8) 0) = some (.bits 32 (rowW e (tidOf L g)))

/-- After pc 2675: the token index word. -/
@[expose] def Gate2 (e : Entry) (L : Launch) (g : Nat) (regs : Nat → Option Value) : Prop :=
  Keep e L g regs ∧ regs (dstAt (Site.pc .lse - 7) 0) = some (.bits 32 (tokW e (tidOf L g)))

/-- After pc 2679: the tile word, the LSE address and the lane predicate. -/
@[expose] def Gate3 (e : Entry) (L : Launch) (g : Nat) (regs : Nat → Option Value) : Prop :=
  Keep e L g regs ∧ regs rTile = some (.bits 32 (tileW e (tidOf L g))) ∧
  regs rLseAddr = some (.bits 64 (lseAddrW e (tidOf L g))) ∧
  regs rLaneT = some (.pred (Control.lead (tidOf L g)))

/-- After pc 2681: the LSE-store predicate. -/
@[expose] def Gate4 (e : Entry) (L : Launch) (g : Nat) (regs : Nat → Option Value) : Prop :=
  Gate3 e L g regs ∧ regs rLead = some (.pred (Control.lead (tidOf L g) && e.valid))

theorem stable_gate3 : Stable (rTile :: rLseAddr :: rLaneT :: keepS) (Gate3 e L g) := by
  intro regs regs' h hS
  obtain ⟨hk, h1, h2, h3⟩ := h
  exact ⟨stable_keep _ _ hk (fun r hr => hS r (by simp [hr])),
    (hS _ (by simp)).trans h1, (hS _ (by simp)).trans h2, (hS _ (by simp)).trans h3⟩

private theorem dst2674 : dstAt (Site.pc .lse - 8) 0 = 1896 := by kernel_rfl
private theorem dst2675 : dstAt (Site.pc .lse - 7) 0 = 1897 := by kernel_rfl

private theorem trunc64 (x : BitVec 64) : truncBits 64 x = x :=
  BitVec.eq_of_toNat_eq (by simp [truncBits, Nat.mod_eq_of_lt x.isLt])

/-- Normalize a register value to the vocabulary of `Ref/Epilogue.lean`. -/
local macro "epi_word" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Option.some.injEq, Value.bits.injEq, Value.pred.injEq, true_and, b32, b64,
      rowW, tokW, tileW, madWide, lseAddrW, rowAddrW, addrW, w32, imm32, firstW,
      truncBits_idem, trunc64, Nat.reduceMul, ↓reduceIte, $ts,*])

/-- Look a register up in a symbolic register overlay. -/
local macro "epi_read" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
      PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym, Nat.reduceBEq,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, $ts,*])

private theorem keep_hyps {regs : Nat → Option Value} (h : Keep e L g regs) :
    regs 533 = some (b32 e.tokens) ∧ regs 478 = some (b32 e.split) ∧
    regs 496 = some (b32 (Control.token (tidOf L g))) ∧ regs 610 = some e.firstWord ∧
    regs 497 = some (b32 ((e.head + Control.headInGroup (tidOf L g)) % 2 ^ 32)) ∧
    regs 2024 = some (b64 e.lseBase) ∧ regs 462 = some (b32 (tidOf L g)) ∧
    regs 175 = some (.pred e.valid) ∧ regs 2023 = some (b64 e.outBase) ∧
    regs 1956 = some (b64 (tidOf L g / 16 % 2 * 64)) := by
  obtain ⟨-, -, h175, h462, -, -, h533, h478, h496, h497, h610, h2024, h2023, h1956⟩ := h
  epi_lits at h175 h462 h533 h478 h496 h497 h610 h2024 h2023 h1956
  exact ⟨h533, h478, h496, h610, h497, h2024, h462, h175, h2023, h1956⟩

private theorem imm7 : (truncBits 32 (BitVec.ofInt 64 7)).toNat = 7 := by decide
private theorem imm2 : (truncBits 32 (BitVec.ofInt 64 2)).toNat = 2 := by decide

/-- pc 2674: `mad.lo.s32 %r, tokens, split, token`. -/
theorem run_g1F {F : (Nat → Option Value) → Prop} (hF : Stable floatS F) :
    SRun L g (St 2674 (fun r => Keep e L g r ∧ F r))
      (St 2675 (fun r => Gate1 e L g r ∧ F r)) := by
  refine SRun.plain (path := Cert.Paths5.path_entry_344.take 1)
    (checkCodeTable_take 1 Cert.Paths5.path_entry_344_ok) (by decide +kernel) ?_
  rintro ⟨pc, rr, cf, sub, acc, fault⟩ ⟨hpc, hsub, hacc, hf, hk, hF0⟩
  obtain rfl : pc = 2674 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hf
  dsimp only at hk hF0
  obtain ⟨h533, h478, h496, -⟩ := keep_hyps hk
  apply Exists.intro; constructor
  · change execPath [] L g _ ⟨2674, toRegsOver [] rr, cf, 0, [], none⟩ = _
    simp only [Cert.Paths5.path_entry_344, List.take_succ_cons, List.take_zero]
    pcc_unroll_run [h533, h478, h496]
  · refine ⟨rfl, rfl, rfl, rfl, ⟨stable_over stable_keep (by fresh_tac) hk, ?_⟩,
      stable_over hF (by fresh_tac) hF0⟩
    rw [dst2674]
    epi_read []
    epi_word []

/-- pc 2675: `add.s32 %r, %row, first`. -/
theorem run_g2F {F : (Nat → Option Value) → Prop} (hF : Stable floatS F) :
    SRun L g (St 2675 (fun r => Gate1 e L g r ∧ F r))
      (St 2676 (fun r => Gate2 e L g r ∧ F r)) := by
  have hc := codeTable_at Cert.Paths5.path_entry_344_ok (i := 1) rfl
  refine SRun.one hc rfl rfl (by decide) ?_
  intro u ⟨hpc, hsub, hacc, hf, ⟨hk, h1896⟩, hF0⟩
  obtain ⟨-, -, -, h610, -⟩ := keep_hyps hk
  rw [dst2674] at h1896
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp e.addr.good.1
  refine ⟨hpc, hf, _, execLocal_add_word h1896 h610 hy, ?_, hsub, hacc, hf, ⟨?_, ?_⟩, ?_⟩
  · simp [PTX.next, setReg, hpc]
  · refine stable_keep _ _ hk fun r hr => ?_
    simp only [PTX.next, setReg]
    rw [Function.update_of_ne]
    intro h
    subst h
    revert hr
    decide +kernel
  · simp only [PTX.next, setReg, dst2675, Function.update_self, tokW, firstW, word, hy,
      Option.getD_some]
  · refine hF _ _ hF0 fun r hr => ?_
    simp only [PTX.next, setReg]
    rw [Function.update_of_ne]
    intro h
    subst h
    revert hr
    decide +kernel

/-- pcs 2676 to 2679: the tile word, the LSE address and the lane test. -/
theorem run_g3F {F : (Nat → Option Value) → Prop} (hF : Stable floatS F) :
    SRun L g (St 2676 (fun r => Gate2 e L g r ∧ F r))
      (St 2680 (fun r => Gate3 e L g r ∧ F r)) := by
  refine SRun.plain (path := (Cert.Paths5.path_entry_344.drop 2).take 4)
    (checkCodeTable_take 4 (checkCodeTable_drop 2 Cert.Paths5.path_entry_344_ok))
    (by decide +kernel) ?_
  rintro ⟨pc, rr, cf, sub, acc, fault⟩ ⟨hpc, hsub, hacc, hf, ⟨hk, h1897⟩, hF0⟩
  obtain rfl : pc = 2676 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hf
  dsimp only at hk h1897 hF0
  obtain ⟨-, -, -, -, h497, h2024, h462, -⟩ := keep_hyps hk
  rw [dst2675] at h1897
  apply Exists.intro; constructor
  · change execPath [] L g _ ⟨2676, toRegsOver [] rr, cf, 0, [], none⟩ = _
    simp only [Cert.Paths5.path_entry_344, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero]
    pcc_unroll_run [h1897, h497, h2024, h462, PTX.intResult, PTX.DType.intLanes?]
  · refine ⟨rfl, rfl, rfl, rfl, ⟨stable_over stable_keep (by fresh_tac) hk, ?_, ?_, ?_⟩,
      stable_over hF (by fresh_tac) hF0⟩
    · epi_lits
      epi_read []
      epi_word []
    · epi_lits
      epi_read []
      epi_word []
    · epi_lits
      epi_read []
      simp only [Option.some.injEq, Value.pred.injEq, Control.lead]
      rfl

/-- pc 2681: `and.pred %lead, %lane, %valid`. -/
theorem run_g4F {F : (Nat → Option Value) → Prop} (hF : Stable floatS F) :
    SRun L g (St 2681 (fun r => Gate3 e L g r ∧ F r))
      (St 2682 (fun r => Gate4 e L g r ∧ F r)) := by
  refine SRun.plain (path := Cert.Paths5.path_entry_344.drop 7)
    (checkCodeTable_drop 7 Cert.Paths5.path_entry_344_ok) (by decide +kernel) ?_
  rintro ⟨pc, rr, cf, sub, acc, fault⟩ ⟨hpc, hsub, hacc, hf, hg, hF0⟩
  obtain rfl : pc = 2681 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hf
  dsimp only at hg hF0
  have h176 := hg.2.2.2
  obtain ⟨-, -, -, -, -, -, -, h175, -⟩ := keep_hyps hg.1
  epi_lits at h176
  apply Exists.intro; constructor
  · change execPath [] L g _ ⟨2681, toRegsOver [] rr, cf, 0, [], none⟩ = _
    simp only [Cert.Paths5.path_entry_344, List.drop_succ_cons, List.drop_zero]
    pcc_unroll_run [h176, h175]
  · refine ⟨rfl, rfl, rfl, rfl, ⟨stable_over stable_gate3 (by fresh_tac) hg, ?_⟩,
      stable_over hF (by fresh_tac) hF0⟩
    epi_lits
    epi_read []

private theorem St_and_true {pc : Nat} {R : (Nat → Option Value) → Prop} {t : TState} :
    St pc R t ↔ St pc (fun r => R r ∧ True) t := by
  simp [St]

private theorem srun_true {a b : Nat} {R R' : (Nat → Option Value) → Prop}
    (h : SRun L g (St a (fun r => R r ∧ True)) (St b (fun r => R' r ∧ True))) :
    SRun L g (St a R) (St b R') :=
  (h.pre fun _ ht => St_and_true.mp ht).mono fun _ ht => St_and_true.mpr ht

theorem run_g1 : SRun L g (St 2674 (Keep e L g)) (St 2675 (Gate1 e L g)) :=
  srun_true (run_g1F stable_true)

theorem run_g2 : SRun L g (St 2675 (Gate1 e L g)) (St 2676 (Gate2 e L g)) :=
  srun_true (run_g2F stable_true)

theorem run_g3 : SRun L g (St 2676 (Gate2 e L g)) (St 2680 (Gate3 e L g)) :=
  srun_true (run_g3F stable_true)

theorem run_g4 : SRun L g (St 2681 (Gate3 e L g)) (St 2682 (Gate4 e L g)) :=
  srun_true (run_g4F stable_true)

/-! ## The output addresses -/

/-- The registers the output addresses are built from. -/
@[expose] def AddrIn (e : Entry) (L : Launch) (g : Nat) (regs : Nat → Option Value) : Prop :=
  TailRegs e L g regs ∧ regs rValid = some (.pred e.valid) ∧
  regs rTile = some (.bits 32 (tileW e (tidOf L g))) ∧ regs rOut = some (b64 e.outBase) ∧
  regs rHalf = some (b64 (tidOf L g / 16 % 2 * 64))

/-- The output addresses after the `k` first of them. -/
@[expose] def AddrUpTo (e : Entry) (L : Launch) (g : Nat) (n : Nat)
    (regs : Nat → Option Value) : Prop :=
  TailRegs e L g regs ∧ regs rValid = some (.pred e.valid) ∧
  ∀ k : Fin 64, k.val < n → regs (rAddr k) = some (.bits 64 (addrW e (tidOf L g) k.val))

/-- pcs 2683 to 2686: the first address `out + 4 * (tile << 7) + (half << 2)`. -/
theorem run_rowAddrF {F : (Nat → Option Value) → Prop} (hF : Stable floatS F) :
    SRun L g (St 2683 (fun r => AddrIn e L g r ∧ F r))
      (St 2687 (fun r => AddrUpTo e L g 1 r ∧ F r)) := by
  refine SRun.plain (path := Cert.Paths5.path_entry_345.take 4)
    (checkCodeTable_take 4 Cert.Paths5.path_entry_345_ok) (by decide +kernel) ?_
  rintro ⟨pc, rr, cf, sub, acc, fault⟩
    ⟨hpc, hsub, hacc, hf, ⟨⟨h3, h463⟩, h175, h1898, h2023, h1956⟩, hF0⟩
  obtain rfl : pc = 2683 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hf
  dsimp only at hF0
  epi_lits at h3 h463 h175 h1898 h2023 h1956
  apply Exists.intro; constructor
  · change execPath [] L g _ ⟨2683, toRegsOver [] rr, cf, 0, [], none⟩ = _
    simp only [Cert.Paths5.path_entry_345, List.take_succ_cons, List.take_zero]
    pcc_unroll_run [h1898, h2023, h1956, imm7, imm2, Nat.reduceLeDiff, PTX.intResult,
      PTX.DType.intLanes?]
  · refine ⟨rfl, rfl, rfl, rfl, ⟨⟨?_, ?_⟩, ?_, ?_⟩, stable_over hF (by fresh_tac) hF0⟩
    · epi_lits; epi_read [h3]
    · epi_lits; epi_read [h463]
    · epi_lits; epi_read [h175]
    · intro k hk
      obtain ⟨k, hk'⟩ := k
      obtain rfl : k = 0 := by simp at hk; omega
      rw [rAddr_eq]
      epi_read []
      epi_word []

/-- The `k`-th address add (pc `2686 + k`): `add.s64 addr_k, addr_0, 4 * k`. -/
@[expose] def addOp (k : Fin 64) : Op :=
  .int { op := .add, ty := .int .s 64, sat := false, dsts := [some (rAddr k)],
         srcs := [.reg (rAddr 0), .imm (4 * (k.val : Int))] }

private def addCheck (k : Fin 64) : Bool :=
  match kernel.code[2686 + k.val]? with
  | some ⟨none, .int i⟩ =>
    decide (i = { op := .add, ty := .int .s 64, sat := false, dsts := [some (rAddr k)],
                  srcs := [.reg (rAddr 0), .imm (4 * (k.val : Int))] })
  | _ => false

private theorem addChecks : ∀ k : Fin 64, 0 < k.val → addCheck k = true := by decide +kernel

private theorem add_code {k : Fin 64} (h : addCheck k = true) :
    kernel.code[2686 + k.val]? = some ⟨none, addOp k⟩ := by
  unfold addCheck at h
  split at h
  · rename_i i hc
    rw [hc, of_decide_eq_true h]
    rfl
  · cases h

/-- The adds of the addresses 1 to `n - 1`. -/
theorem run_addsF {F : (Nat → Option Value) → Prop} (hF : Stable floatS F) :
    ∀ n : Nat, 1 ≤ n → n ≤ 64 →
    SRun L g (St 2687 (fun r => AddrUpTo e L g 1 r ∧ F r))
      (St (2686 + n) (fun r => AddrUpTo e L g n r ∧ F r))
  | 0, h, _ => absurd h (by decide)
  | 1, _, _ => SRun.of_imp fun _ h => h
  | n + 2, _, hn => by
    refine (run_addsF hF (n + 1) (by omega) (by omega)).trans ?_
    have hk : n + 1 < 64 := by omega
    let k : Fin 64 := ⟨n + 1, hk⟩
    have hc := add_code (addChecks k (by simp [k]))
    refine SRun.one (pc := 2686 + (n + 1)) hc rfl rfl ?_ ?_
    · have he : ∀ m : Fin 64, Assumptions.emuSites.contains (2686 + m.val) = false := by
        decide +kernel
      exact he k
    intro u ⟨hpc, hsub, hacc, hf, ⟨⟨h3, h463⟩, h175, ha⟩, hF0⟩
    have h0 := ha ⟨0, by decide⟩ (Nat.succ_pos n)
    refine ⟨hpc, hf, _, execLocal_add64_imm h0, ?_, hsub, hacc, hf, ⟨?_, ?_⟩⟩
    · show u.pc + 1 = 2686 + (n + 2)
      omega
    · have hne : ∀ r, r ≠ rAddr k → (Function.update u.regs (rAddr k) (some
          (.bits 64 (truncBits 64 (truncBits 64 (addrW e (tidOf L g) 0) +
            truncBits 64 (BitVec.ofInt 64 (4 * ((n + 1 : Nat) : Int)))))))) r = u.regs r :=
        fun r hr => Function.update_of_ne hr _ _
      simp only [PTX.next, setReg]
      refine ⟨⟨(hne _ ?_).trans h3, (hne _ ?_).trans h463⟩, (hne _ ?_).trans h175, ?_⟩
      · rw [rAddr_eq, rLow_eq]; simp only [k]; omega
      · rw [rAddr_eq, rBase_eq]; simp only [k]; omega
      · rw [rAddr_eq, rValid_eq]; simp only [k]; omega
      · intro m hm
        by_cases hmk : m = k
        · subst hmk
          rw [Function.update_self]
          simp only [k, addrW, Option.some.injEq, Value.bits.injEq, true_and]
          simp
        · have hne' : rAddr m ≠ rAddr k := by
            rw [rAddr_eq, rAddr_eq]
            intro h
            exact hmk (Fin.ext (by omega))
          rw [hne _ hne']
          exact ha m (by
            have : m.val ≠ n + 1 := fun h => hmk (Fin.ext h)
            omega)
    · refine hF _ _ hF0 fun r hr => ?_
      simp only [PTX.next, setReg]
      rw [Function.update_of_ne]
      intro h
      subst h
      have hk' : ∀ m : Fin 64, rAddr m ∉ floatS := by decide +kernel
      exact hk' k hr

theorem run_rowAddr : SRun L g (St 2683 (AddrIn e L g)) (St 2687 (AddrUpTo e L g 1)) :=
  srun_true (run_rowAddrF stable_true)

theorem run_adds (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 64) :
    SRun L g (St 2687 (AddrUpTo e L g 1)) (St (2686 + n) (AddrUpTo e L g n)) :=
  srun_true (run_addsF stable_true n h1 h2)

/-- pc 2750: the unpack before the first store. -/
theorem run_unpack0 : Run L g (St 2750 (StoreRegs e L g 0)) (St 2751 (StoreRegs e L g 0)) :=
  havoc_one stable_store (by decide +kernel)

/-- **The output addresses** (pcs 2683 to 2750). -/
theorem run_addr : Run L g (St 2683 (AddrIn e L g)) (St 2751 (StoreRegs e L g 0)) := by
  refine (run_rowAddr.trans ((run_adds 64 (by decide) (by decide)).trans ?_)).toRun.trans
    run_unpack0
  exact SRun.of_imp fun t ⟨hpc, hs, ha, hf, ⟨h3, h463⟩, h175, hk⟩ =>
    ⟨hpc, hs, ha, hf, ⟨h3, h463⟩, h175, fun k _ => hk k k.isLt⟩

/-! ## The output stores -/

/-- The store at `pc` is guarded by `pred`, writes one source and is not local. -/
@[expose] def storeCheck (pc pred : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨some (p, neg), .mem a⟩ =>
    p == pred && !neg && a.kind == MemKind.store && a.srcs.length == 1 && !(Op.mem a).isLocal
  | _ => false

theorem store_fetch {p r : Nat} (h : storeCheck p r = true) :
    ∃ a : MemAccess, kernel.code[p]? = some ⟨some (r, false), .mem a⟩ ∧ a.kind = .store ∧
      a.srcs.length = 1 ∧ (Op.mem a).isLocal = false := by
  unfold storeCheck at h
  split at h
  · rename_i q neg a hc
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, kind⟩, len⟩, nl⟩ := h
    exact ⟨a, hc, kind, len, nl⟩
  · cases h

theorem store_checks : ∀ j : Fin 64, storeCheck (storePc j) rValid = true := by decide +kernel

/-- Between the stores `j` and `j + 1`: nothing, or the unpack of the next pair. -/
private theorem gap_checks : ∀ j : Fin 63, storePc j + 1 = storePc (j + 1) ∨
    (storePc j + 2 = storePc (j + 1) ∧ havocOk storeS (storePc j + 1) = true) := by
  decide +kernel

/-- From after the store `j` to the store `j + 1`. -/
theorem run_gap {R : (Nat → Option Value) → Prop} (hR : Stable storeS R) (j : Nat)
    (hj : j < 63) : Run L g (St (storePc j + 1) R) (St (storePc (j + 1)) R) := by
  rcases gap_checks ⟨j, hj⟩ with h | ⟨h1, h2⟩
  · exact Run.of_imp fun t ht => h ▸ ht
  · have := havoc_one (L := L) (g := g) hR h2
    rw [show storePc j + 1 + 1 = storePc j + 2 by omega, h1] at this
    exact this

/-- **The stores of an invalid row** are skipped down to the closing barrier (pc 2846). -/
theorem run_skips : ∀ n j : Nat, j + n = 63 →
    Run L g (St (storePc j) (SkipRegs e L g)) (St (Site.pc .join) (SkipRegs e L g))
  | n, j, h => by
    have hj : j < 64 := by omega
    obtain ⟨a, hc, -, -, -⟩ := store_fetch (store_checks ⟨j, hj⟩)
    have hskip : Run L g (St (storePc j) (SkipRegs e L g))
        (St (storePc j + 1) (SkipRegs e L g)) :=
      skip_one hc fun regs h => ⟨false, h.2, rfl⟩
    refine hskip.trans ?_
    match n, h with
    | 0, h =>
      obtain rfl : j = 63 := by omega
      exact Run.of_imp fun t ht => ht
    | n + 1, h =>
      exact (run_gap stable_skip j (by omega)).trans (run_skips n (j + 1) (by omega))

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue

end
end
