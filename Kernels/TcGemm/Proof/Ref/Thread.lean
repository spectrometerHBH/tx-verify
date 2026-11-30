-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TcGemm.Proof.Contracts
import Kernels.TcGemm.Proof.Cert
import Lemmas.V5.ThreadKit
import Lemmas.Kernel.Frame
import Lemmas.Kernel.Bound
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.SiteStep
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SafetyKit
import Tactics.ExecRun
import Mathlib.Tactic.IntervalCases

public section

/-! # `tc_gemm`: Pure-PCC v5.3 thread refinement (`Ref/Thread.lean`)

Certifies the opening local runs, all 10 local basic-block paths, and all 23 event sites directly
against `Cert.lean`'s semantic register anchors, O(N) site table, and O(N) path tables using
`pcc_run`, `Lemmas.V5.SiteStep`, `Lemmas.V5.SiteStep.Tc`, and `Lemmas.V5.SafetyKit`, and exports
`pcs : SitePcs` and `thread_facts : ThreadFacts pcs L A B D X`. -/

namespace PTX.Kernels.TcGemm.Proof
open PTX PTX.Proof PTX.Flow PTX.V5
open PTX.V5.Cert hiding At Holds

-- ExecRun quotes these names without importing their definitions.
open Lean in
local macro_rules
  | `(tactic| simp only [$lemmas,*]) => do
    let resolve : Syntax → Option Syntax
      | term@(.ident _ _ name []) =>
        if name.hasMacroScopes &&
            [`PTX.Proof.b32, `PTX.Proof.b64].contains name.eraseMacroScopes then
          some (mkIdentFrom term name.eraseMacroScopes)
        else none
      | _ => none
    let args := lemmas.elemsAndSeps
    unless args.any (fun arg => (arg.find? (resolve · |>.isSome)).isSome) do
      Macro.throwUnsupported
    let resolved := ⟨args.map (Syntax.replaceM (m := Id) resolve)⟩
    `(tactic| simp only [$resolved,*])

noncomputable section

/-! ### Semantic register anchors for local control-flow registers -/

private abbrev reg_tid : Nat := match path_entry_0[0]? with
  | some (_, ins) =>
    match ins.op with
    | .move m => match m.dsts with | [some r] => r | _ => 0
    | _ => 0
  | _ => 0

private abbrev reg_warp : Nat := match path_entry_0[1]? with
  | some (_, ins) =>
    match ins.op with
    | .int i => match i.dsts with | [some r] => r | _ => 0
    | _ => 0
  | _ => 0

private abbrev reg_isNonZeroWarp : Nat := match path_entry_0[7]? with
  | some (_, ins) => match ins.guard with | some (r, _) => r | _ => 0
  | _ => 0

private abbrev reg_isNonZeroTid : Nat := match path_entry_1[0]? with
  | some (_, ins) => match ins.guard with | some (r, _) => r | _ => 0
  | _ => 0

/-! ### Concrete site PCs and static properties anchored to `Cert.lean` -/

private theorem spin0_pf : ∃ exit, kernel.CanonicalSpin pc_mbarWait_0 exit :=
  ⟨_, PTX.V5.Domain.canonicalSpin_of_selfLoop code_mbarWait_0
    (codeTable_at path_entry_4_ok (i := 0) rfl)
    (by decide) (by decide) (by decide +kernel) (by unfold Kernel.SpinPred; decide +kernel)⟩

private theorem spin1_pf : ∃ exit, kernel.CanonicalSpin pc_mbarWait_1 exit :=
  ⟨_, PTX.V5.Domain.canonicalSpin_of_selfLoop code_mbarWait_1
    (codeTable_at path_entry_6_ok (i := 0) rfl)
    (by decide) (by decide) (by decide +kernel) (by unfold Kernel.SpinPred; decide +kernel)⟩

private theorem noBarArrive_pf : kernel.NoBarArrive :=
  noBarArrive_of_flags (by decide +kernel)

/-- Concrete site PCs and static properties anchored to `Cert.lean`. -/
def pcs : SitePcs where
  alloc := pc_tc_0
  init0 := pc_mbarInit_0
  init1 := pc_mbarInit_1
  fence := pc_fence_0
  arrive := pc_mbarArrive_0
  bulkA := pc_bulkCopy_0
  bulkB := pc_bulkCopy_1
  bar0 := pc_bar_0
  load := pc_load_0
  wait0 := pc_mbarWait_0
  mma := pc_mma_0
  commit := pc_tc_1
  wait1 := pc_mbarWait_1
  fence1 := pc_tc_2
  ld := pc_tc_3
  waitLd := pc_tc_4
  store0 := pc_store_0
  store1 := pc_store_1
  fenceB := pc_tc_5
  bar1 := pc_bar_1
  fence2 := pc_tc_6
  dealloc := pc_tc_7
  exit := pc_exit_0
  spin0 := spin0_pf
  spin1 := spin1_pf
  noBarArrive := noBarArrive_pf
  bar_ne := by decide
  bar0_aligned := by simp [Kernel.alignedAt, kernel, code_bar_0, instr_bar_0, Op.aligned]
  bar1_aligned := by simp [Kernel.alignedAt, kernel, code_bar_1, instr_bar_1, Op.aligned]

private def pcsVal : SitePcs :=
  ⟨pc_tc_0, pc_mbarInit_0, pc_mbarInit_1, pc_fence_0, pc_mbarArrive_0, pc_bulkCopy_0,
   pc_bulkCopy_1, pc_bar_0, pc_load_0, pc_mbarWait_0, pc_mma_0, pc_tc_1, pc_mbarWait_1,
   pc_tc_2, pc_tc_3, pc_tc_4, pc_store_0, pc_store_1, pc_tc_5, pc_bar_1, pc_tc_6, pc_tc_7,
   pc_exit_0, spin0_pf, spin1_pf, noBarArrive_pf, by decide,
   by simp [Kernel.alignedAt, kernel, code_bar_0, instr_bar_0, Op.aligned],
   by simp [Kernel.alignedAt, kernel, code_bar_1, instr_bar_1, Op.aligned]⟩

private theorem pcs_eq : pcs = pcsVal := rfl

/-! ### Per-site register facts and abstract machine -/

private def facts (L : Launch) (A B D g : Nat) (d : ThreadD) : List (Nat × Value) :=
  match d.site with
  | .alloc | .allocSt =>
    [(reg_tc_0_addr, b32 (L.sharedBase + 4368)),
     (reg_isNonZeroTid, .pred (decide (g ≠ 0))),
     (reg_mbarInit_0_addr, b32 (L.sharedBase + 4352)),
     (reg_mbarInit_1_addr, b32 (L.sharedBase + 4360)),
     (reg_warp, b32 (g / 32)),
     (reg_tid, b32 g),
     (reg_isNonZeroWarp, .pred (decide (g / 32 ≠ 0)))]
  | .init0 | .init1 | .fence | .arrive | .bulkA =>
    [(reg_mbarInit_0_addr, b32 (L.sharedBase + 4352)),
     (reg_mbarInit_1_addr, b32 (L.sharedBase + 4360)),
     (reg_bulkCopy_0_addr0, b32 L.sharedBase),
     (reg_bulkCopy_0_addr1, b64 A),
     (reg_bulkCopy_1_addr0, b32 (L.sharedBase + 4096)),
     (reg_bulkCopy_1_addr1, b64 B),
     (reg_load_0_addr, b32 (L.sharedBase + 4368)),
     (reg_isNonZeroTid, .pred (decide (g ≠ 0))),
     (reg_warp, b32 (g / 32)),
     (reg_tid, b32 g),
     (reg_isNonZeroWarp, .pred (decide (g / 32 ≠ 0)))]
  | .bulkB =>
    [(reg_mbarInit_0_addr, b32 (L.sharedBase + 4352)),
     (reg_mbarInit_1_addr, b32 (L.sharedBase + 4360)),
     (reg_bulkCopy_0_addr0, b32 L.sharedBase),
     (reg_bulkCopy_1_addr0, b32 (L.sharedBase + 4096)),
     (reg_bulkCopy_1_addr1, b64 B),
     (reg_load_0_addr, b32 (L.sharedBase + 4368)),
     (reg_isNonZeroTid, .pred (decide (g ≠ 0))),
     (reg_warp, b32 (g / 32)),
     (reg_tid, b32 g),
     (reg_isNonZeroWarp, .pred (decide (g / 32 ≠ 0)))]
  | .bar0 true | .load true =>
    [(reg_load_0_addr, b32 (L.sharedBase + 4368)),
     (reg_isNonZeroTid, .pred (decide (g ≠ 0))),
     (reg_mbarInit_0_addr, b32 (L.sharedBase + 4352)),
     (reg_mbarInit_1_addr, b32 (L.sharedBase + 4360)),
     (reg_bulkCopy_0_addr0, b32 L.sharedBase),
     (reg_bulkCopy_1_addr0, b32 (L.sharedBase + 4096)),
     (reg_warp, b32 (g / 32)),
     (reg_tid, b32 g),
     (reg_isNonZeroWarp, .pred (decide (g / 32 ≠ 0)))]
  | .bar0 false | .load false =>
    [(reg_load_0_addr, b32 (L.sharedBase + 4368)),
     (reg_isNonZeroTid, .pred (decide (g ≠ 0))),
     (reg_mbarInit_1_addr, b32 (L.sharedBase + 4360)),
     (reg_warp, b32 (g / 32)),
     (reg_tid, b32 g),
     (reg_isNonZeroWarp, .pred (decide (g / 32 ≠ 0)))]
  | .wait0 =>
    [(reg_mbarWait_0_addr, b32 (L.sharedBase + 4352)),
     (reg_mbarInit_1_addr, b32 (L.sharedBase + 4360)),
     (reg_bulkCopy_0_addr0, b32 L.sharedBase),
     (reg_bulkCopy_1_addr0, b32 (L.sharedBase + 4096)),
     (reg_load_0_dst, b32 d.c),
     (reg_warp, b32 (g / 32)),
     (reg_tid, b32 g),
     (reg_isNonZeroWarp, .pred (decide (g / 32 ≠ 0)))]
  | .mma =>
    [(reg_mma_0_addr, b32 d.c),
     (reg_mma_0_src0, b64 (L.sharedBase / 16 + 524288 + 70437463654400)),
     (reg_mma_0_src1, b64 ((L.sharedBase + 4096) / 16 + 524288 + 70437463654400)),
     (reg_mma_0_src2, b32 134349984),
     (reg_mma_0_src3, b32 0),
     (reg_mma_0_src4, .pred (decide (g ≠ 0))),
     (reg_tc_1_addr, b32 (L.sharedBase + 4360)),
     (reg_warp, b32 (g / 32)),
     (reg_tid, b32 g),
     (reg_isNonZeroWarp, .pred (decide (g / 32 ≠ 0)))]
  | .commit | .wait1 =>
    [(reg_tc_1_addr, b32 (L.sharedBase + 4360)),
     (reg_load_0_dst, b32 d.c),
     (reg_warp, b32 (g / 32)),
     (reg_tid, b32 g),
     (reg_isNonZeroWarp, .pred (decide (g / 32 ≠ 0)))]
  | .fence1 =>
    [(reg_load_0_dst, b32 d.c),
     (reg_warp, b32 (g / 32)),
     (reg_tid, b32 g),
     (reg_isNonZeroWarp, .pred (decide (g / 32 ≠ 0)))]
  | .ld =>
    [(reg_tc_3_addr, b32 (taddr g d.c)),
     (reg_load_0_dst, b32 d.c),
     (reg_tid, b32 g),
     (reg_isNonZeroWarp, .pred (decide (g / 32 ≠ 0)))]
  | .waitLd =>
    [(reg_tid, b32 g),
     (reg_tc_3_dst0, word d.vals 0), (reg_tc_3_dst1, word d.vals 1),
     (reg_tc_3_dst2, word d.vals 2), (reg_tc_3_dst3, word d.vals 3),
     (reg_tc_3_dst4, word d.vals 4), (reg_tc_3_dst5, word d.vals 5),
     (reg_tc_3_dst6, word d.vals 6), (reg_tc_3_dst7, word d.vals 7),
     (reg_load_0_dst, b32 d.c),
     (reg_isNonZeroWarp, .pred (decide (g / 32 ≠ 0)))]
  | .st j =>
    if j < 4 then
      [(reg_store_0_addr, b64 (D + 32 * g)),
       (reg_store_0_src0, word d.vals 0), (reg_store_0_src1, word d.vals 1),
       (reg_store_0_src2, word d.vals 2), (reg_store_0_src3, word d.vals 3),
       (reg_store_1_src0, word d.vals 4), (reg_store_1_src1, word d.vals 5),
       (reg_store_1_src2, word d.vals 6), (reg_store_1_src3, word d.vals 7),
       (reg_load_0_dst, b32 d.c),
       (reg_isNonZeroWarp, .pred (decide (g / 32 ≠ 0)))]
    else
      [(reg_store_1_addr, b64 (D + 32 * g)),
       (reg_store_1_src0, word d.vals 4), (reg_store_1_src1, word d.vals 5),
       (reg_store_1_src2, word d.vals 6), (reg_store_1_src3, word d.vals 7),
       (reg_load_0_dst, b32 d.c),
       (reg_isNonZeroWarp, .pred (decide (g / 32 ≠ 0)))]
  | .fenceB | .bar1 | .fence2 =>
    [(reg_load_0_dst, b32 d.c),
     (reg_isNonZeroWarp, .pred (decide (g / 32 ≠ 0)))]
  | .dealloc => [(reg_tc_7_val, b32 d.c)]
  | .exit => []

private def Site.zero : Site → Bool
  | .allocSt | .init0 | .init1 | .fence | .arrive | .bulkA | .bulkB | .bar0 true | .load true
  | .wait0 | .mma | .commit => true
  | _ => false

private structure Inv (g : Nat) (d : ThreadD) : Prop where
  zero : d.site.zero = true → g = 0
  nz : (d.site = .bar0 false ∨ d.site = .load false) → g ≠ 0
  warp : (d.site = .alloc ∨ d.site = .dealloc) → g / 32 = 0
  col : d.c < 2 ^ 16
  st : ∀ j, d.site = .st j → j < 8
  vals : (d.site = .waitLd ∨ ∃ j, d.site = .st j) → d.vals.length = 8

private def code (L : Launch) (A B D g : Nat) : Code kernel [] L g where
  D := ThreadD
  init := initD g
  pc := fun d => pcsVal.pc d.site
  facts := facts L A B D g
  sub := fun d => d.site.sub
  inv := Inv g
  next := next g

/-! ### Bit-vector, descriptor, and state helpers -/

variable {L : Launch} {A B D : Nat} {a b : Nat → Nat → Int} {mem0 : Mem0} {g : Nat}

private theorem trunc32_ofNat_lt {n : Nat} (hn : n < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  have h64 : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h64]

private theorem trunc64_idem (v : BitVec 64) : truncBits 64 v = v := by
  apply BitVec.eq_of_toNat_eq; simp [truncBits, Nat.mod_eq_of_lt v.isLt]

private theorem mask16_lt (x : BitVec 64) : (mask16 x).toNat < 2 ^ 16 := by
  have h : (truncBits 32 (BitVec.ofInt 64 65535)).toNat = 65535 := by decide
  rw [mask16, BitVec.toNat_and, h]
  exact lt_of_le_of_lt Nat.and_le_right (by norm_num)

private theorem readBits_wordOf {t : TState} {r w : Nat} {v : Value} {x : BitVec 64}
    (h : t.regs r = some v) (hx : wordOf v = some x) :
    readBits L g t w (.reg r) = .ok (truncBits w x) := by
  cases v <;> simp only [wordOf, Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at hx <;>
    first
    | (subst hx; simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure])
    | (obtain ⟨n, hn, -⟩ := hx; simp [Value.bitPattern] at hn; done)
    | (obtain ⟨n, hn, rfl⟩ := hx
       simp [readBits, readReg, h, hn, bind, Except.bind, pure, Except.pure])

private theorem decode_descA (hS : L.sharedBase + 4372 ≤ 2 ^ 18) (hA : L.sharedBase % 128 = 0) :
    TcShared.decode (L.sharedBase / 16 + 524288 + 70437463654400) = some (descA L.sharedBase) := by
  rw [V5.Core.sharedDecode_canon (s := L.sharedBase / 16) (by omega) rfl]
  simp only [descA, Option.some.injEq, TcShared.Descriptor.mk.injEq, and_true]; omega

private theorem decode_descB (hS : L.sharedBase + 4372 ≤ 2 ^ 18) (hA : L.sharedBase % 128 = 0) :
    TcShared.decode ((L.sharedBase + 4096) / 16 + 524288 + 70437463654400) =
      some (descB L.sharedBase) := by
  rw [V5.Core.sharedDecode_canon (s := (L.sharedBase + 4096) / 16) (by omega) rfl]
  simp only [descB, Option.some.injEq, TcShared.Descriptor.mk.injEq, and_true]; omega

private theorem state_toRegsOver {t : TState} {pc : Nat}
    (hpc : t.pc = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none) :
    t = ⟨pc, toRegsOver [] t.regs, t.cf, 0, [], none⟩ := by
  cases t; subst hpc hsub hacc hflt; rfl

private theorem next_toRegsOver {t : TState} {pc : Nat}
    (hpc : t.pc + 1 = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none) :
    PTX.next t = ⟨pc, toRegsOver [] t.regs, t.cf, 0, [], none⟩ := by
  cases t; simp only [PTX.next] at *; subst hpc hsub hacc hflt; rfl

private theorem next_setReg_toRegsOver {t : TState} {pc r : Nat} {v : Value}
    (hpc : t.pc + 1 = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none) :
    PTX.next (setReg t r v) = ⟨pc, toRegsOver [(r, v)] t.regs, t.cf, 0, [], none⟩ := by
  cases t; simp only [PTX.next, setReg] at *; subst hpc hsub hacc hflt
  simp only [TState.mk.injEq, true_and, and_true]
  funext k; simp only [toRegsOver, Function.update]; split_ifs with h <;> simp_all

private theorem out_mask {t : TState} {v : Value} {x : BitVec 64}
    (hpc : t.pc = pc_load_0 + 1) (hf : t.fault = none)
    (h14 : t.regs reg_load_0_dst = some v) (hx : wordOf v = some x) :
    out kernel [] L g t = .tau (PTX.next (setReg t reg_load_0_dst (.bits 32 (mask16 x)))) := by
  have hc : kernel.code[t.pc]? = some (path_entry_3[0]'(by decide)).2 := by
    rw [hpc]; exact codeTable_at path_entry_3_ok (i := 0) rfl
  refine out_tau hf hc rfl rfl ?_
  rw [execLocalA_nil]
  refine (execLocal_int (by rfl)).trans ?_
  simp only [execInt, DType.width]
  rw [readBits_wordOf h14 hx]
  simp [mask16, readBits, bind, Except.bind, pure, Except.pure]

private theorem out_mask_ub {t : TState} {v : Value}
    (hpc : t.pc = pc_load_0 + 1) (hf : t.fault = none)
    (h14 : t.regs reg_load_0_dst = some v) (hx : wordOf v = none) :
    ∃ f, out kernel [] L g t = .ev (.ub f) := by
  have hc : kernel.code[t.pc]? = some (path_entry_3[0]'(by decide)).2 := by
    rw [hpc]; exact codeTable_at path_entry_3_ok (i := 0) rfl
  have he : ∃ f, execLocalA [] L g t (path_entry_3[0]'(by decide)).2.op = .error f := by
    rw [execLocalA_nil]
    simp only [path_entry_3, List.getElem_cons_zero]
    rw [execLocal_int (by rfl)]
    cases v <;> simp only [wordOf, Option.map_eq_none_iff, reduceCtorEq] at hx <;>
      simp [execInt, DType.width, readBits, readReg, h14, hx, bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw]
  obtain ⟨f, he⟩ := he
  exact ⟨f, out_ub hf hc rfl rfl he⟩

/-! ### Opening local run (`start`) -/

private theorem bv_shr5 {g : Nat} (hg : g < 128) :
    (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 5)).toNat then 0
     else truncBits 32 (BitVec.ofNat 64 g) >>> (truncBits 32 (BitVec.ofInt 64 5)).toNat) =
      BitVec.ofNat 64 (g / 32) := by
  have h5 : (truncBits 32 (BitVec.ofInt 64 5)).toNat = 5 := by decide
  rw [h5, ite_eq_right (by omega), trunc32_ofNat_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show g < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show g / 32 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]

private theorem bv_ne_zero_iff {n : Nat} (hn : n < 2 ^ 32) :
    decide (((BitVec.ofNat 64 n).toNat : Int) ≠
      ((truncBits 32 (BitVec.ofInt 64 0)).toNat : Int)) = decide (n ≠ 0) := by
  rw [show (truncBits 32 (BitVec.ofInt 64 0)).toNat = 0 by decide]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.cast_zero,
    ne_eq, Int.natCast_eq_zero]

private theorem start (hpre : Pre L A B D a b mem0) (hg : g < L.threads) :
    ∃ t, Relation.ReflTransGen (Tau kernel [] L g) {} t ∧
      (code L A B D g).AtD (code L A B D g).init t ∧
      (code L A B D g).inv (code L A B D g).init := by
  have hg' := lt_block hpre hg
  have hS := hpre.sharedRange
  have htid := Launch.oneDim_tidOf hpre.oneDimLaunch.1 g
  have hsr : sregValue L g { name := .tid, dim := some .x } = some g := by
    simp [sregValue, htid, hpre.block, Nat.mod_eq_of_lt hg', Dim3.get]
  have hsh := bv_shr5 hg'
  have hg32 : g < 2 ^ 32 := by omega
  have hw32 : g / 32 < 2 ^ 32 := by omega
  have hsh' : (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 5)).toNat then 0
      else BitVec.ofNat 64 g >>> (truncBits 32 (BitVec.ofInt 64 5)).toNat) =
      BitVec.ofNat 64 (g / 32) := by
    simpa only [trunc32_ofNat_lt hg32] using hsh
  have hne_g := bv_ne_zero_iff hg32
  have hne_w := bv_ne_zero_iff hw32
  by_cases hw : g / 32 = 0
  · have hbr : decide (g / 32 ≠ 0) = false := by simp [hw]
    have hev : ∃ t', execPath [] L g path_entry_0 {} = some t' ∧
        (code L A B D g).AtD (code L A B D g).init t' := by
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · dsimp only [path_entry_0]
        rw [PTX.V5.Cert.init_tstate_toRegs]
        pcc_step [hsr]; pcc_step [hsr]; pcc_step; pcc_step; pcc_step
        pcc_step; pcc_step
        apply execPath_step rfl (execInstr_guarded_skip rfl
          (by simp only [PTX.V5.Tactics.reduceToRegs, hsh, trunc32_ofNat_lt hw32, hne_w, hbr]))
        rfl
      · refine ⟨by simp [code, initD, hw, pcsVal, SitePcs.pc, skip],
          by simp [code, initD, hw, Site.sub, skip], rfl, rfl, ?_⟩
        simp only [code, initD, hw, ↓reduceIte, facts, Holds, skip, reg_tid, reg_warp,
          reg_isNonZeroWarp, reg_isNonZeroTid, path_entry_0, path_entry_1,
          List.getElem?_cons_zero, List.getElem?_cons_succ, PTX.V5.Tactics.reduceToRegs,
          b32, trunc32_ofNat_lt hg32, hsh',
          trunc32_ofNat_lt (show L.sharedBase + 4352 < 2 ^ 32 by omega),
          trunc32_ofNat_lt (show L.sharedBase + 4360 < 2 ^ 32 by omega),
          trunc32_ofNat_lt (show L.sharedBase + 4368 < 2 ^ 32 by omega), hne_g]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, by decide, trivial⟩
    obtain ⟨t', hev, hAt⟩ := hev
    exact ⟨t', V5.Core.run_rtg (runPath_generic path_entry_0_ok hev), hAt,
      ⟨by simp [code, initD, hw, Site.zero], by simp [code, initD, hw], by simp [code, initD, hw],
       by simp [code, initD], by simp [code, initD, hw], by simp [code, initD, hw]⟩⟩
  · have hg0 : g ≠ 0 := by omega
    have hbr1 : decide (g / 32 ≠ 0) = true := by simp [hw]
    have hbr2 : decide (g ≠ 0) = true := by simp [hg0]
    have hev : ∃ t', execPath [] L g (path_entry_0 ++ path_entry_1) {} = some t' ∧
        (code L A B D g).AtD (code L A B D g).init t' := by
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · dsimp only [path_entry_0, path_entry_1]
        rw [PTX.V5.Cert.init_tstate_toRegs]
        pcc_step [hsr]; pcc_step [hsr]; pcc_step; pcc_step; pcc_step
        pcc_step; pcc_step
        apply execPath_step rfl (execInstr_guarded_take rfl
          (by simp only [PTX.V5.Tactics.reduceToRegs, hsh, trunc32_ofNat_lt hw32, hne_w, hbr1]; rfl)
          rfl (by rw [execLocalA_nil, execLocal_bra]; rfl))
        apply execPath_step rfl (execInstr_guarded_take rfl
          (by simp only [PTX.V5.Tactics.reduceToRegs, trunc32_ofNat_lt hg32, hne_g, hbr2]; rfl)
          rfl (by rw [execLocalA_nil, execLocal_bra]; rfl))
        rfl
      · refine ⟨by simp [code, initD, hw, pcsVal, SitePcs.pc], by simp [code, initD, hw, Site.sub],
          rfl, rfl, ?_⟩
        simp only [code, initD, hw, ↓reduceIte, facts, Holds, reg_tid, reg_warp,
          reg_isNonZeroWarp, reg_isNonZeroTid, path_entry_0, path_entry_1,
          List.getElem?_cons_zero, List.getElem?_cons_succ, PTX.V5.Tactics.reduceToRegs,
          b32, trunc32_ofNat_lt hg32, hsh', trunc32_ofNat_lt hw32,
          trunc32_ofNat_lt (show L.sharedBase + 4360 < 2 ^ 32 by omega),
          trunc32_ofNat_lt (show L.sharedBase + 4368 < 2 ^ 32 by omega),
          hne_g, hne_w, and_self]
    obtain ⟨t', hev, hAt⟩ := hev
    exact ⟨t', V5.Core.run_rtg (runPath_generic
      (checkCodeTable_append path_entry_0_ok path_entry_1_ok) hev),
      hAt, ⟨by simp [code, initD, hw, Site.zero], by simp [code, initD, hw, hg0],
       by simp [code, initD, hw], by simp [code, initD], by simp [code, initD, hw],
       by simp [code, initD, hw]⟩⟩

/-! ### Site validity (`site_ok`) -/

private theorem site_ok (d : ThreadD) : ∃ ins, kernel.code[pcsVal.pc d.site]? = some ins ∧
    ins.op.isLocal = false ∧ Code.GuardTrue (facts L A B D g d) ins.guard := by
  cases d.site with
  | alloc | allocSt => exact checkSitesLinear_unguarded_at siteCert_ok (i := 0) rfl rfl _
  | init0 => exact checkSitesLinear_unguarded_at siteCert_ok (i := 1) rfl rfl _
  | init1 => exact checkSitesLinear_unguarded_at siteCert_ok (i := 2) rfl rfl _
  | fence => exact checkSitesLinear_unguarded_at siteCert_ok (i := 3) rfl rfl _
  | arrive => exact checkSitesLinear_unguarded_at siteCert_ok (i := 4) rfl rfl _
  | bulkA => exact checkSitesLinear_unguarded_at siteCert_ok (i := 5) rfl rfl _
  | bulkB => exact checkSitesLinear_unguarded_at siteCert_ok (i := 6) rfl rfl _
  | bar0 _ => exact checkSitesLinear_unguarded_at siteCert_ok (i := 7) rfl rfl _
  | load _ => exact checkSitesLinear_unguarded_at siteCert_ok (i := 8) rfl rfl _
  | wait0 => exact checkSitesLinear_unguarded_at siteCert_ok (i := 9) rfl rfl _
  | mma => exact checkSitesLinear_unguarded_at siteCert_ok (i := 10) rfl rfl _
  | commit => exact checkSitesLinear_unguarded_at siteCert_ok (i := 11) rfl rfl _
  | wait1 => exact checkSitesLinear_unguarded_at siteCert_ok (i := 12) rfl rfl _
  | fence1 => exact checkSitesLinear_unguarded_at siteCert_ok (i := 13) rfl rfl _
  | ld => exact checkSitesLinear_unguarded_at siteCert_ok (i := 14) rfl rfl _
  | waitLd => exact checkSitesLinear_unguarded_at siteCert_ok (i := 15) rfl rfl _
  | st j =>
    by_cases hj : j < 4
    · rw [show pcsVal.pc (.st j) = pc_store_0 by simp [pcsVal, SitePcs.pc, hj]]
      exact checkSitesLinear_unguarded_at siteCert_ok (i := 16) rfl rfl _
    · rw [show pcsVal.pc (.st j) = pc_store_1 by simp [pcsVal, SitePcs.pc, hj]]
      exact checkSitesLinear_unguarded_at siteCert_ok (i := 17) rfl rfl _
  | fenceB => exact checkSitesLinear_unguarded_at siteCert_ok (i := 18) rfl rfl _
  | bar1 => exact checkSitesLinear_unguarded_at siteCert_ok (i := 19) rfl rfl _
  | fence2 => exact checkSitesLinear_unguarded_at siteCert_ok (i := 20) rfl rfl _
  | dealloc => exact checkSitesLinear_unguarded_at siteCert_ok (i := 21) rfl rfl _
  | exit => exact checkSitesLinear_unguarded_at siteCert_ok (i := 22) rfl rfl _

/-! ### Exact per-site templates (`tmpl_*`) -/

private theorem effAddr_shared_zero {t : TState} {base a : Nat}
    (hr : t.regs base = some (b32 a)) (ha : a < 2 ^ 32) :
    effAddr L g t .shared base 0 = .ok ⟨.shared, g / L.block, a⟩ := by
  have h64 : a < 2 ^ 64 := by omega
  simp only [effAddr, sharedEffAddr, readBits, readReg, hr, b32, bind, Except.bind, pure,
    Except.pure]
  rw [trunc32_ofNat_lt ha, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    trunc32_ofNat_lt ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]

private theorem effAddr_tslot {t : TState} (hpre : Pre L A B D a b mem0) (hg : g < L.threads)
    (h11 : t.regs reg_tc_0_addr = some (b32 (L.sharedBase + 4368))) :
    effAddr L g t .shared reg_tc_0_addr 0 = .ok (tslot L.sharedBase) := by
  have hS := hpre.sharedRange
  have hc := cta_zero hpre (lt_block hpre hg)
  simpa [tslot, hc] using effAddr_shared_zero (L := L) (g := g) h11 (by omega)

private theorem mma_makeOperands (hpre : Pre L A B D a b mem0) (hg : g < L.threads) :
    TcMma.makeOperands L (g / L.block) mmaDesc (descA L.sharedBase) (descB L.sharedBase) =
      some (mmaSpec L.sharedBase) := by
  have hcs := clusterSize_eq hpre
  have hcg : L.ctaGroup 0 .one = some [0] := by
    have hr := Launch.oneDim_rankOfCta hpre.oneDimLaunch.1 0
    have hsz := Launch.oneDim_clusterSizeOf hpre.oneDimLaunch.1 0
    have hco := Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1 0
    simp [Launch.ctaGroup_one, Launch.peerCta, Launch.clusterStart, hcs, hr, hsz, hco, hpre.grid]
  rw [cta_zero hpre (lt_block hpre hg)]
  simp [TcMma.makeOperands, mmaDesc, mmaSpec, hcg]

private theorem commit_resolve (hpre : Pre L A B D a b mem0) (hg : g < L.threads) :
    TcCommit.resolve L .one (g / L.block) (bar1 L.sharedBase)
      (BitVec.ofNat 16 (2 ^ L.rankOfCta (bar1 L.sharedBase).cta)) =
      some (commitSpec L.sharedBase) := by
  have hcs := clusterSize_eq hpre
  have hone := Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch
  have hr := Launch.oneDim_rankOfCta hpre.oneDimLaunch.1 0
  have hsz := Launch.oneDim_clusterSizeOf hpre.oneDimLaunch.1 0
  have hco := Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1 0
  rw [cta_zero hpre (lt_block hpre hg)]
  simp [TcCommit.resolve, commitSpec, TcCommit.unicast, bar1, Launch.clusterStart, hcs, hr, hsz,
    hco, hpre.grid, hone]

private theorem mbarCluster_bar1 {t : TState} (hpre : Pre L A B D a b mem0) (hg : g < L.threads)
    (h10 : t.regs reg_tc_1_addr = some (b32 (L.sharedBase + 4360))) :
    mbarClusterLoc L g t reg_tc_1_addr 0 = .ok (bar1 L.sharedBase) := by
  have hS := hpre.sharedRange; have hA := hpre.sharedAlign
  have hc := cta_zero hpre (lt_block hpre hg)
  have hlt : L.sharedBase + 4360 < 2 ^ 32 := by omega
  have h64 : L.sharedBase + 4360 < 2 ^ 64 := by omega
  have hsh : sharedEffAddr L g t true reg_tc_1_addr 0 = .ok (bar1 L.sharedBase) := by
    simp only [sharedEffAddr, readBits, readReg, h10, b32, bind, Except.bind, pure, Except.pure,
      bar1, hc]
    rw [trunc32_ofNat_lt hlt, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      trunc32_ofNat_lt hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  simp only [mbarClusterLoc, hsh, bind, Except.bind, pure, Except.pure, bar1]
  rw [ite_eq_left (by omega)]

private theorem laneOf_eq (hpre : Pre L A B D a b mem0) (hg : g < L.threads) (hw : g / 32 = 0) :
    laneOf L g = g := by
  have hg' := lt_block hpre hg
  simp only [laneOf, hpre.block]; omega

private theorem bv_shl21_add {g c : Nat} (hg : g < 128) (hc : c < 2 ^ 16) :
    truncBits 32
      (truncBits 32 (BitVec.ofNat 64 c) +
        truncBits 32
          (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 21)).toNat then 0
           else truncBits 32 (truncBits 32 (BitVec.ofNat 64 (g / 32)) <<<
             (truncBits 32 (BitVec.ofInt 64 21)).toNat))) =
      BitVec.ofNat 64 (taddr g c) := by
  have h21 : (truncBits 32 (BitVec.ofInt 64 21)).toNat = 21 := by decide
  rw [h21, ite_eq_right (by omega), trunc32_ofNat_lt (by omega), trunc32_ofNat_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, taddr]
  have h1 : g / 32 < 4 := by omega
  have h2 : g / 32 * 2097152 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show g / 32 < 2 ^ 64 by omega),
    Nat.shiftLeft_eq]
  have h3 : g / 32 * 2 ^ 21 = g / 32 * 2097152 := by omega
  rw [h3, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv_mul32_add {D g : Nat} (hg : g < 128) (hD : D + 4096 < 2 ^ 64) :
    truncBits 64
      (truncBits 64 (BitVec.ofNat 64 D) +
        truncBits 64
          (BitVec.ofNat 64
            ((truncBits 32 (BitVec.ofNat 64 g)).toNat *
              (truncBits 32 (BitVec.ofInt 64 32)).toNat))) =
      BitVec.ofNat 64 (D + 32 * g) := by
  rw [trunc32_ofNat_lt (by omega), show truncBits 32 (BitVec.ofInt 64 32) = 32#64 by decide,
    trunc64_idem, trunc64_idem, trunc64_idem]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show g < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show D < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show g * 32 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show D + 32 * g < 2 ^ 64 by omega)]
  omega

private theorem bv_desc_calc_gen {base kn : Nat} {k : Int} (hkn : k = (kn : Int))
    (hS : base ≤ 2 ^ 18) (hk : base / 16 + 524288 + kn < 2 ^ 64) :
    truncBits 64
      (truncBits 64
        (BitVec.ofNat 64
          ((truncBits 32
              (truncBits 32
                  (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 4)).toNat then 0
                   else truncBits 32 (BitVec.ofNat 64 base) >>>
                     (truncBits 32 (BitVec.ofInt 64 4)).toNat) +
                truncBits 32 (BitVec.ofInt 64 524288))).toNat *
            (truncBits 32 (BitVec.ofInt 64 1)).toNat)) +
        truncBits 64 (BitVec.ofInt 64 k)) =
      BitVec.ofNat 64 (base / 16 + 524288 + kn) := by
  subst hkn
  have h4 : (truncBits 32 (BitVec.ofInt 64 4)).toNat = 4 := by decide
  have h524 : truncBits 32 (BitVec.ofInt 64 524288) = BitVec.ofNat 64 524288 := by
    rw [show (524288 : Int) = ((524288 : Nat) : Int) from rfl, BitVec.ofInt_natCast]
    exact trunc32_ofNat_lt (by norm_num)
  have h1 : (truncBits 32 (BitVec.ofInt 64 1)).toNat = 1 := by decide
  rw [h4, ite_eq_right (by omega), trunc32_ofNat_lt (by omega), h524, h1,
    BitVec.ofInt_natCast, trunc64_idem, trunc64_idem, trunc64_idem]
  have hshr : BitVec.ofNat 64 base >>> 4 = BitVec.ofNat 64 (base / 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (show base < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base / 16 < 2 ^ 64 by omega)]
  rw [hshr, trunc32_ofNat_lt (by omega)]
  have hadd1 : BitVec.ofNat 64 (base / 16) + BitVec.ofNat 64 524288 =
      BitVec.ofNat 64 (base / 16 + 524288) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show base / 16 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 524288 < 2 ^ 64 by norm_num),
      Nat.mod_eq_of_lt (show base / 16 + 524288 < 2 ^ 64 by omega)]
  rw [hadd1, trunc32_ofNat_lt (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show base / 16 + 524288 < 2 ^ 64 by omega), Nat.mul_one]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show base / 16 + 524288 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show kn < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hk]

private theorem tcDataAddressOk_taddr (hblk : L.block = 128) (hg : g < 128) {c : Nat}
    (hc : c < 2 ^ 16) : tcDataAddressOk L g .s32x32b (taddr g c) = true := by
  have hdiv : (c + g / 32 * 2097152) / 2 ^ 16 = g / 32 * 32 := by omega
  have hlb : laneBase L g = g / 32 * 32 := by
    simp only [laneBase, hblk, Nat.mod_eq_of_lt hg]; omega
  simp only [tcDataAddressOk, TcShape.splitOk, TcShape.lanes, tmemLaneFieldOk, taddr, hdiv, hlb]
  simp

/-! ### Machine soundness (`sound`) -/

private theorem inv_mk {g c : Nat} {s : Site} {vals : List Value}
    (h0 : s.zero = true → g = 0) (hnz : (s = .bar0 false ∨ s = .load false) → g ≠ 0)
    (hw : (s = .alloc ∨ s = .dealloc) → g / 32 = 0) (hc : c < 2 ^ 16)
    (hst : ∀ j, s = .st j → j < 8) (hv : (s = .waitLd ∨ ∃ j, s = .st j) → vals.length = 8) :
    Inv g ⟨s, c, vals⟩ :=
  ⟨h0, hnz, hw, hc, hst, hv⟩

private theorem inv_plain {g c : Nat} {s : Site} {vals : List Value}
    (h0 : s.zero = true → g = 0 := by simp [Site.zero])
    (hnz : (s = .bar0 false ∨ s = .load false) → g ≠ 0 := by simp)
    (hw : (s = .alloc ∨ s = .dealloc) → g / 32 = 0 := by simp)
    (hc : c < 2 ^ 16)
    (hst : ∀ j, s = .st j → j < 8 := by simp)
    (hv : (s = .waitLd ∨ ∃ j, s = .st j) → vals.length = 8 := by simp) :
    Inv g ⟨s, c, vals⟩ :=
  ⟨h0, hnz, hw, hc, hst, hv⟩

private theorem step_head (hpre : Pre L A B D a b mem0) (hg : g < L.threads) {s : Site}
    {c : Nat} {vals : List Value}
    (hs : s = .alloc ∨ s = .allocSt ∨ s = .init0 ∨ s = .init1 ∨ s = .fence ∨
      s = .arrive ∨ s = .bulkA ∨ s = .bulkB ∨ ∃ z, s = .bar0 z) :
    (code L A B D g).StepAt ⟨s, c, vals⟩ :=
  ⟨fun _ => site_ok ⟨s, c, vals⟩, fun {t e u} ins h hi hc hf => by
    have hS := hpre.sharedRange
    have hS128 := hpre.sharedAlign
    have hA := hpre.rangeA
    have hB := hpre.rangeB
    have hD := hpre.rangeD
    have hblk := hpre.block
    have hg' := lt_block hpre hg
    have hcta := cta_zero hpre hg'
    cases s with
    | alloc =>
      obtain ⟨h11, hp2, hm0, hm1, hw, htid, hp1, -⟩ := h.2.2.2.2
      have hwarp := hi.warp (.inl rfl)
      obtain ⟨rfl, ho⟩ := site_tc_alloc hc code_tc_0 (by rw [hblk])
        (effAddr_tslot hpre hg h11) (by rfl) (by simp [tslot]; omega) (by decide) h.2.1 hf
      cases ho
      rw [laneOf_eq hpre hg hwarp]
      by_cases hg0 : g = 0
      · subst hg0
        exact .inl (.inr ⟨⟨.allocSt, c, vals⟩, _, by simp [code, next], .refl,
          ⟨h.1, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
          inv_plain (h0 := fun _ => rfl) (hc := hi.col)⟩)
      · simp only [hg0, ↓reduceIte]
        have hp2' : t.regs reg_isNonZeroTid = some (.pred true) := by simpa [hg0] using hp2
        have hst := next_toRegsOver (t := t) (pc := pc_path_entry_1)
          (by rw [h.1]; rfl) h.2.1 h.2.2.1 h.2.2.2.1
        have hev : ∃ t', execPath [] L g path_entry_1 (PTX.next t) = some t' ∧
            (code L A B D g).AtD ⟨.bar0 false, c, vals⟩ t' := by
          rw [hst]
          dsimp only [reg_isNonZeroTid, path_entry_1, List.getElem?_cons_zero] at hp2'
          apply Exists.intro; refine ⟨?_, ?_⟩
          · dsimp only [path_entry_1]; pcc_run [hp2']
          · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
            simp only [code, facts, Holds, PTX.V5.Tactics.reduceToRegsOver]
            exact ⟨h11, hp2, hm1, hw, htid, hp1, trivial⟩
        obtain ⟨t', hev, hAt'⟩ := hev
        exact .inl (.inr ⟨⟨.bar0 false, c, vals⟩, t', by simp [code, next, hg0],
          V5.Core.run_rtg (runPath_generic path_entry_1_ok hev), hAt',
          inv_plain (hnz := fun _ => hg0) (hc := hi.col)⟩)
    | allocSt =>
      obtain ⟨h11, hp2, hm0, hm1, hw, htid, hp1, -⟩ := h.2.2.2.2
      obtain rfl := hi.zero rfl
      obtain ⟨col, -, rfl, ho⟩ := site_tc_alloc_store hc code_tc_0 (by rw [hblk])
        (effAddr_tslot hpre hg h11) (by rfl) (by simp [tslot]; omega) (by decide)
        (by rw [h.2.1]; simp [code, Site.sub]) hf
      cases ho
      have hst : ({ t with pc := t.pc + 1, sub := 0 } : TState) =
          ⟨pc_path_entry_1, toRegsOver [] t.regs, t.cf, 0, [], none⟩ := by
        cases t
        have hpc : _ = pc_tc_0 := h.1
        have hacc := h.2.2.1; have hflt := h.2.2.2.1
        subst hpc hacc hflt; rfl
      have hev : ∃ t', execPath [] L 0 (path_entry_1 ++ path_entry_2)
            { t with pc := t.pc + 1, sub := 0 } = some t' ∧
          (code L A B D 0).AtD ⟨.init0, c, vals⟩ t' := by
        rw [hst]
        have hp2_0 : t.regs reg_isNonZeroTid = some (.pred false) := by simpa using hp2
        dsimp only [reg_isNonZeroTid, path_entry_1, List.getElem?_cons_zero] at hp2_0
        apply Exists.intro; refine ⟨?_, ?_⟩
        · dsimp only [path_entry_1, path_entry_2]
          pcc_run [hp2_0, hpre.param0, hpre.param1]
        · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          simp only [code, facts, Holds, PTX.V5.Tactics.reduceToRegsOver,
            b32, b64, trunc64_idem,
            trunc32_ofNat_lt (show L.sharedBase < 2 ^ 32 by omega),
            trunc32_ofNat_lt (show L.sharedBase + 4096 < 2 ^ 32 by omega),
            Nat.add_zero]
          exact ⟨hm0, hm1, trivial, trivial, trivial, trivial, h11, hp2, hw, htid, hp1, trivial⟩
      obtain ⟨t', hev, hAt'⟩ := hev
      exact .inl (.inr ⟨⟨.init0, c, vals⟩, t', rfl,
        V5.Core.run_rtg (runPath_generic
          (checkCodeTable_append path_entry_1_ok path_entry_2_ok) hev),
        hAt', inv_plain (h0 := fun _ => rfl) (hc := hi.col)⟩)
    | init0 =>
      obtain ⟨hm0, -⟩ := h.2.2.2.2
      obtain ⟨rfl, ho⟩ := site_mbar_init hc code_mbarInit_0 hm0 (by omega) (by omega)
        (by decide) (by decide) hf
      cases ho
      exact .inl (.inr ⟨⟨.init1, c, vals⟩, _, rfl, .refl,
        ⟨by simp [PTX.next, h.1, code, pcsVal, SitePcs.pc], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
        inv_plain (h0 := fun _ => hi.zero rfl) (hc := hi.col)⟩)
    | init1 =>
      obtain ⟨-, hm1, -⟩ := h.2.2.2.2
      obtain ⟨rfl, ho⟩ := site_mbar_init hc code_mbarInit_1 hm1 (by omega) (by omega)
        (by decide) (by decide) hf
      cases ho
      exact .inl (.inr ⟨⟨.fence, c, vals⟩, _, rfl, .refl,
        ⟨by simp [PTX.next, h.1, code, pcsVal, SitePcs.pc], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
        inv_plain (h0 := fun _ => hi.zero rfl) (hc := hi.col)⟩)
    | fence =>
      obtain ⟨rfl, ho⟩ := site_fence_proxy hc code_fence_0 hf
      cases ho
      exact .inl (.inr ⟨⟨.arrive, c, vals⟩, _, rfl, .refl,
        ⟨by simp [PTX.next, h.1, code, pcsVal, SitePcs.pc], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
        inv_plain (h0 := fun _ => hi.zero rfl) (hc := hi.col)⟩)
    | arrive =>
      obtain ⟨hm0, -⟩ := h.2.2.2.2
      obtain ⟨_, _, rfl, ho⟩ := site_mbar_arrive hc code_mbarArrive_0 hm0 (by omega) (by omega)
        (by decide) (by decide) hf
      cases ho
      exact .inl (.inr ⟨⟨.bulkA, c, vals⟩, _, rfl, .refl,
        ⟨by simp [PTX.next, h.1, code, pcsVal, SitePcs.pc], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
        inv_plain (h0 := fun _ => hi.zero rfl) (hc := hi.col)⟩)
    | bulkA =>
      obtain ⟨hm0, hm1, hsA, hgA, hsB, hgB, h11, hp2, hw, htid, hp1, -⟩ := h.2.2.2.2
      obtain ⟨rfl, ho⟩ := site_cp_bulk_g2s hc code_bulkCopy_0 hsA (by omega) hgA (by omega)
        hm0 (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) hpre.alignA
        (by simp only [bulkRangeOk, bulkSpaceEnd]; omega) hf
      cases ho
      exact .inl (.inr ⟨⟨.bulkB, c, vals⟩, _, rfl, .refl,
        ⟨by simp [PTX.next, h.1, code, pcsVal, SitePcs.pc], h.2.1, h.2.2.1, h.2.2.2.1,
          hm0, hm1, hsA, hsB, hgB, h11, hp2, hw, htid, hp1, trivial⟩,
        inv_plain (h0 := fun _ => hi.zero rfl) (hc := hi.col)⟩)
    | bulkB =>
      obtain ⟨hm0, hm1, hsA, hsB, hgB, h11, hp2, hw, htid, hp1, -⟩ := h.2.2.2.2
      obtain ⟨rfl, ho⟩ := site_cp_bulk_g2s hc code_bulkCopy_1 hsB (by omega) hgB (by omega)
        hm0 (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) hpre.alignB
        (by simp only [bulkRangeOk, bulkSpaceEnd]; omega) hf
      cases ho
      exact .inl (.inr ⟨⟨.bar0 true, c, vals⟩, _, rfl, .refl,
        ⟨by simp [PTX.next, h.1, code, pcsVal, SitePcs.pc], h.2.1, h.2.2.1, h.2.2.2.1,
          h11, hp2, hm0, hm1, hsA, hsB, hw, htid, hp1, trivial⟩,
        inv_plain (h0 := fun _ => hi.zero rfl) (hc := hi.col)⟩)
    | bar0 z =>
      obtain ⟨rfl, ho⟩ := site_bar_sync hc code_bar_0 (id := 0#64) rfl (by decide) hf
      cases ho
      cases z
      · exact .inl (.inr ⟨⟨.load false, c, vals⟩, _, rfl, .refl,
          ⟨by simp [PTX.next, h.1, code, pcsVal, SitePcs.pc], h.2.1, h.2.2.1, h.2.2.2.1,
            h.2.2.2.2⟩, inv_plain (hnz := fun _ => hi.nz (.inl rfl)) (hc := hi.col)⟩)
      · exact .inl (.inr ⟨⟨.load true, c, vals⟩, _, rfl, .refl,
          ⟨by simp [PTX.next, h.1, code, pcsVal, SitePcs.pc], h.2.1, h.2.2.1, h.2.2.2.1,
            h.2.2.2.2⟩, inv_plain (h0 := fun _ => hi.zero rfl) (hc := hi.col)⟩)
    | _ => simp at hs⟩

private theorem step_mid (hpre : Pre L A B D a b mem0) (hg : g < L.threads) {s : Site}
    {c : Nat} {vals : List Value}
    (hs : (∃ z, s = .load z) ∨ s = .wait0 ∨ s = .mma ∨ s = .commit ∨
      s = .wait1 ∨ s = .fence1 ∨ s = .ld) :
    (code L A B D g).StepAt ⟨s, c, vals⟩ :=
  ⟨fun _ => site_ok ⟨s, c, vals⟩, fun {t e u} ins h hi hc hf => by
    have hS := hpre.sharedRange; have hS128 := hpre.sharedAlign
    have hblk := hpre.block; have hg' := lt_block hpre hg
    cases s with
    | load z =>
      have h11 : t.regs reg_load_0_addr = some (b32 (L.sharedBase + 4368)) := by
        cases z <;> exact h.2.2.2.2.1
      obtain ⟨bs, rfl, ho⟩ := site_load_shared hc code_load_0 (hsub := h.2.1) (hreg := h11)
        (ha := by omega) (hal := by change (L.sharedBase + 4368) % 4 = 0; omega) (hf := hf)
      cases ho
      cases hv : rebuild 3 bs with
      | error f =>
        exact .inr ⟨by simp [code, next, rdCol, hv],
          Machine.dead_of_fault (f := f) (by simp [afterLoad, hv])⟩
      | ok v =>
        rw [afterLoad_ok h.2.1 h.2.2.1 hv]
        set t24 : TState := { setReg t reg_load_0_dst v with pc := t.pc + 1, sub := 0, acc := [] }
        have h24pc : t24.pc = pc_load_0 + 1 := by simp [t24, h.1, code, pcsVal, SitePcs.pc]
        have h24r : t24.regs reg_load_0_dst = some v := by simp [t24, setReg]
        cases hx : wordOf v with
        | none =>
          obtain ⟨f, hf'⟩ := out_mask_ub (L := L) (g := g) h24pc h.2.2.2.1 h24r hx
          exact .inr ⟨by simp [code, next, rdCol, hv, hx], Machine.dead_of_ub hf'⟩
        | some x =>
          have hout := out_mask (L := L) (g := g) h24pc h.2.2.2.1 h24r hx
          have hcol : rdCol bs = some (mask16 x).toNat := by simp [rdCol, hv, hx]
          have hcl := mask16_lt x
          set t25 := PTX.next (setReg t24 reg_load_0_dst (.bits 32 (mask16 x)))
          have h25st : t25 = ⟨pc_load_0 + 2,
              toRegsOver [(reg_load_0_dst, b32 (mask16 x).toNat)] t.regs, t.cf, 0, [], none⟩ := by
            have hb : b32 (mask16 x).toNat = Value.bits 32 (mask16 x) := by simp [b32]
            rw [hb]
            cases t
            have hpc : _ = pc_load_0 := h.1
            have hflt := h.2.2.2.1
            subst hpc hflt
            simp only [t25, t24, PTX.next, setReg, TState.mk.injEq, true_and, and_true]
            funext r; simp only [toRegsOver, Function.update]; split_ifs <;> simp_all
          have hbra_ok : checkCodeTable kernel [path_entry_3[1]'(by decide)] :=
            congrArg (· :: []) (codeTable_at path_entry_3_ok (i := 1) rfl)
          cases z
          · obtain ⟨-, hp2, hm1, hw, htid, hp1, -⟩ := h.2.2.2.2
            have hg0 := hi.nz (.inr rfl)
            have hp2' : t.regs reg_isNonZeroTid = some (.pred true) := by simpa [hg0] using hp2
            dsimp only [reg_isNonZeroTid, path_entry_1, List.getElem?_cons_zero] at hp2'
            have hev : ∃ t', execPath [] L g [path_entry_3[1]'(by decide)] t25 = some t' ∧
                (code L A B D g).AtD ⟨.wait1, (mask16 x).toNat, vals⟩ t' := by
              rw [h25st]
              apply Exists.intro; refine ⟨?_, ?_⟩
              · dsimp only [path_entry_3]; pcc_run [hp2']
              · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                simp only [code, facts, Holds, PTX.V5.Tactics.reduceToRegsOver, b32]
                exact ⟨hm1, trivial, hw, htid, hp1, trivial⟩
            obtain ⟨t', hev, hAt'⟩ := hev
            exact .inl (.inr ⟨⟨.wait1, (mask16 x).toNat, vals⟩, t', by simp [code, next, hcol],
              .head hout (V5.Core.run_rtg (runPath_generic hbra_ok hev)), hAt',
              inv_plain (hc := hcl)⟩)
          · obtain ⟨-, hp2, hm0, hm1, hsA, hsB, hw, htid, hp1, -⟩ := h.2.2.2.2
            obtain rfl := hi.zero rfl
            have hp2' : t.regs reg_isNonZeroTid = some (.pred false) := by simpa using hp2
            dsimp only [reg_isNonZeroTid, path_entry_1, List.getElem?_cons_zero] at hp2'
            have hev : ∃ t', execPath [] L 0 [path_entry_3[1]'(by decide)] t25 = some t' ∧
                (code L A B D 0).AtD ⟨.wait0, (mask16 x).toNat, vals⟩ t' := by
              rw [h25st]
              apply Exists.intro; refine ⟨?_, ?_⟩
              · dsimp only [path_entry_3]; pcc_run [hp2']
              · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                simp only [code, facts, Holds, PTX.V5.Tactics.reduceToRegsOver, b32]
                exact ⟨hm0, hm1, hsA, hsB, trivial, hw, htid, hp1, trivial⟩
            obtain ⟨t', hev, hAt'⟩ := hev
            exact .inl (.inr ⟨⟨.wait0, (mask16 x).toNat, vals⟩, t', by simp [code, next, hcol],
              .head hout (V5.Core.run_rtg (runPath_generic hbra_ok hev)), hAt',
              inv_plain (h0 := fun _ => rfl) (hc := hcl)⟩)
    | wait0 =>
      obtain ⟨hm0, hm1, hsA, hsB, hc14, hw, htid, hp1, -⟩ := h.2.2.2.2
      obtain rfl := hi.zero rfl
      obtain ⟨ok, _, _, rfl, hu⟩ := site_mbar_wait hc code_mbarWait_0 hm0 (by omega) (by omega)
        (by decide) hf
      obtain rfl := hu u rfl
      have hst := next_setReg_toRegsOver (t := t) (pc := pc_path_entry_4)
        (r := reg_mbarWait_0_dst) (v := .pred ok) (by rw [h.1]; rfl) h.2.1 h.2.2.1 h.2.2.2.1
      cases ok
      · have hev : ∃ t', execPath [] L 0 path_entry_4
            (PTX.next (setReg t reg_mbarWait_0_dst (.pred false))) = some t' ∧
            (code L A B D 0).AtD ⟨.wait0, c, vals⟩ t' := by
          rw [hst]; apply Exists.intro; refine ⟨?_, ?_⟩
          · dsimp only [path_entry_4]; pcc_run
          · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
            simp only [code, facts, Holds, PTX.V5.Tactics.reduceToRegsOver]
            exact ⟨hm0, hm1, hsA, hsB, hc14, hw, htid, hp1, trivial⟩
        obtain ⟨t', hev, hAt'⟩ := hev
        exact .inl (.inr ⟨⟨.wait0, c, vals⟩, t', rfl,
          V5.Core.run_rtg (runPath_generic path_entry_4_ok hev), hAt',
          inv_plain (h0 := fun _ => rfl) (hc := hi.col)⟩)
      · have hdA := bv_desc_calc_gen (base := L.sharedBase) (k := 70437463654400)
          (kn := 70437463654400) rfl (by omega) (by omega)
        have hdB := bv_desc_calc_gen (base := L.sharedBase + 4096) (k := 70437463654400)
          (kn := 70437463654400) rfl (by omega) (by omega)
        have hu_ne_s : (some IType.u == some IType.s) = false := rfl
        have h134 : truncBits 32 (BitVec.ofInt 64 134349984) = BitVec.ofNat 64 134349984 := by
          rw [show (134349984 : Int) = ((134349984 : Nat) : Int) from rfl, BitVec.ofInt_natCast]
          exact trunc32_ofNat_lt (by norm_num)
        have hsA' := hsA; have hsB' := hsB; have htid' := htid
        dsimp only [reg_bulkCopy_0_addr0] at hsA'
        dsimp only [reg_bulkCopy_1_addr0] at hsB'
        simp only [reg_tid, path_entry_0, List.getElem?_cons_zero] at htid'
        have hev : ∃ t', execPath [] L 0 (path_entry_4 ++ path_entry_5)
            (PTX.next (setReg t reg_mbarWait_0_dst (.pred true))) = some t' ∧
            (code L A B D 0).AtD ⟨.mma, c, vals⟩ t' := by
          rw [hst]; apply Exists.intro; refine ⟨?_, ?_⟩
          · dsimp only [path_entry_4, path_entry_5]; pcc_run [hsA', hsB', htid']
          · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
            simp only [code, facts, Holds, PTX.V5.Tactics.reduceToRegsOver,
              b32, b64, hu_ne_s, Bool.false_eq_true, ↓reduceIte, hdA, hdB, h134]
            exact ⟨hc14, trivial, trivial, trivial, by decide, by decide, hm1, hw, htid, hp1,
              trivial⟩
        obtain ⟨t', hev, hAt'⟩ := hev
        exact .inl (.inr ⟨⟨.mma, c, vals⟩, t', rfl,
          V5.Core.run_rtg (runPath_generic
            (checkCodeTable_append path_entry_4_ok path_entry_5_ok) hev),
          hAt', inv_plain (h0 := fun _ => rfl) (hc := hi.col)⟩)
    | mma =>
      obtain ⟨h14, h42, h44, h19, h30, h4, hm1, hw, htid, hp1, -⟩ := h.2.2.2.2
      obtain rfl := hi.zero rfl
      have hcol := hi.col
      have h30b : readBits L 0 t 32 (.reg reg_mma_0_src3) = .ok (BitVec.ofNat 64 0) :=
        V5.Core.readBits_b32 h30 (by decide)
      obtain ⟨rfl, ho⟩ := site_tc_mma hc code_mma_0 hg h14 (by omega) h42 (by omega) h44 (by omega)
        h19 (by decide) (ms := List.replicate 4 (BitVec.ofNat 64 0))
        (by simp [List.mapM_cons, h30b]; rfl) rfl h4
        (decode_descA hS hS128) (decode_descB hS hS128) rfl (mma_makeOperands hpre hg) hf
      cases ho
      exact .inl (.inr ⟨⟨.commit, c, vals⟩, _, rfl, .refl,
        ⟨by simp [PTX.next, h.1, code, pcsVal, SitePcs.pc], h.2.1, h.2.2.1, h.2.2.2.1,
          hm1, h14, hw, htid, hp1, trivial⟩, inv_plain (h0 := fun _ => rfl) (hc := hi.col)⟩)
    | commit =>
      obtain ⟨hm1, -⟩ := h.2.2.2.2
      obtain ⟨rfl, ho⟩ := site_tc_commit hc code_tc_1 hg (mbarCluster_bar1 hpre hg hm1)
        (commit_resolve hpre hg) hf
      cases ho
      exact .inl (.inr ⟨⟨.wait1, c, vals⟩, _, rfl, .refl,
        ⟨by simp [PTX.next, h.1, code, pcsVal, SitePcs.pc], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
        inv_plain (hc := hi.col)⟩)
    | wait1 =>
      obtain ⟨hm1, h14, hw, htid, hp1, -⟩ := h.2.2.2.2
      obtain ⟨ok, _, _, rfl, hu⟩ := site_mbar_wait hc code_mbarWait_1 hm1 (by omega) (by omega)
        (by decide) hf
      obtain rfl := hu u rfl
      have hst := next_setReg_toRegsOver (t := t) (pc := pc_path_entry_6)
        (r := reg_mbarWait_1_dst) (v := .pred ok) (by rw [h.1]; rfl) h.2.1 h.2.2.1 h.2.2.2.1
      cases ok
      · have hev : ∃ t', execPath [] L g path_entry_6
            (PTX.next (setReg t reg_mbarWait_1_dst (.pred false))) = some t' ∧
            (code L A B D g).AtD ⟨.wait1, c, vals⟩ t' := by
          rw [hst]; apply Exists.intro; refine ⟨?_, ?_⟩
          · dsimp only [path_entry_6]; pcc_run
          · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
            simp only [code, facts, Holds, PTX.V5.Tactics.reduceToRegsOver]
            exact ⟨hm1, h14, hw, htid, hp1, trivial⟩
        obtain ⟨t', hev, hAt'⟩ := hev
        exact .inl (.inr ⟨⟨.wait1, c, vals⟩, t', rfl,
          V5.Core.run_rtg (runPath_generic path_entry_6_ok hev), hAt', inv_plain (hc := hi.col)⟩)
      · have hev : ∃ t', execPath [] L g path_entry_6
            (PTX.next (setReg t reg_mbarWait_1_dst (.pred true))) = some t' ∧
            (code L A B D g).AtD ⟨.fence1, c, vals⟩ t' := by
          rw [hst]; apply Exists.intro; refine ⟨?_, ?_⟩
          · dsimp only [path_entry_6]; pcc_run
          · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
            simp only [code, facts, Holds, PTX.V5.Tactics.reduceToRegsOver]
            exact ⟨h14, hw, htid, hp1, trivial⟩
        obtain ⟨t', hev, hAt'⟩ := hev
        exact .inl (.inr ⟨⟨.fence1, c, vals⟩, t', rfl,
          V5.Core.run_rtg (runPath_generic path_entry_6_ok hev), hAt', inv_plain (hc := hi.col)⟩)
    | fence1 =>
      obtain ⟨h14, hw, htid, hp1, -⟩ := h.2.2.2.2
      obtain ⟨rfl, ho⟩ := site_tc_fence_after hc code_tc_2 hf
      cases ho
      have hst := next_toRegsOver (t := t) (pc := pc_path_entry_7)
        (by rw [h.1]; rfl) h.2.1 h.2.2.1 h.2.2.2.1
      have hta := bv_shl21_add hg' hi.col
      have hw' := hw; have h14' := h14
      dsimp only [reg_warp, path_entry_0, List.getElem?_cons_succ, List.getElem?_cons_zero] at hw'
      dsimp only [reg_load_0_dst] at h14'
      have hev : ∃ t', execPath [] L g path_entry_7 (PTX.next t) = some t' ∧
          (code L A B D g).AtD ⟨.ld, c, vals⟩ t' := by
        rw [hst]; apply Exists.intro; refine ⟨?_, ?_⟩
        · dsimp only [path_entry_7]; pcc_run [hw', h14']
        · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          simp only [code, facts, Holds, PTX.V5.Tactics.reduceToRegsOver, b32, hta]
          exact ⟨trivial, h14, htid, hp1, trivial⟩
      obtain ⟨t', hev, hAt'⟩ := hev
      exact .inl (.inr ⟨⟨.ld, c, vals⟩, t', rfl,
        V5.Core.run_rtg (runPath_generic path_entry_7_ok hev), hAt', inv_plain (hc := hi.col)⟩)
    | ld =>
      obtain ⟨h21, h14, htid, hp1, -⟩ := h.2.2.2.2
      have hcol := hi.col
      obtain ⟨vs, hl, rfl, ho⟩ := site_tc_ld hc code_tc_3 rfl (by intro s h; cases h)
        (by rw [hblk]) h21 (by unfold taddr; omega) (by decide)
        (tcDataAddressOk_taddr hblk hg' hcol) hf
      cases ho
      match vs, hl with
      | [v0, v1, v2, v3, v4, v5, v6, v7], _ =>
        refine .inl (.inr ⟨⟨.waitLd, c, [v0, v1, v2, v3, v4, v5, v6, v7]⟩, _,
          by simp [code, next], .refl, ?_, inv_plain (hc := hi.col) (hv := fun _ => rfl)⟩)
        refine ⟨by simp only [setRegs, setReg, PTX.next]; rw [h.1]; rfl,
          by simp only [setRegs, setReg, PTX.next]; exact h.2.1,
          by simp only [setRegs, setReg, PTX.next]; exact h.2.2.1,
          by simp only [setRegs, setReg, PTX.next]; exact h.2.2.2.1, ?_⟩
        simp only [code, facts, Holds, setRegs, setReg, PTX.next, Function.update_apply,
          ↓reduceIte, htid, h14, hp1, word]
        trivial
    | _ => simp at hs⟩

private theorem step_tail (hpre : Pre L A B D a b mem0) (hg : g < L.threads) {s : Site}
    {c : Nat} {vals : List Value}
    (hs : s = .waitLd ∨ (∃ j, s = .st j) ∨ s = .fenceB ∨ s = .bar1 ∨
      s = .fence2 ∨ s = .dealloc ∨ s = .exit) :
    (code L A B D g).StepAt ⟨s, c, vals⟩ :=
  ⟨fun _ => site_ok ⟨s, c, vals⟩, fun {t e u} ins h hi hc hf => by
    have hD := hpre.rangeD; have hblk := hpre.block; have hg' := lt_block hpre hg
    cases s with
    | waitLd =>
      obtain ⟨htid, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, h14, hp1, -⟩ := h.2.2.2.2
      obtain ⟨rfl, ho⟩ := site_tc_wait_ld hc code_tc_4 (by rw [hblk]) hf
      cases ho
      have hst := next_toRegsOver (t := t) (pc := pc_path_entry_8)
        (by rw [h.1]; rfl) h.2.1 h.2.2.1 h.2.2.2.1
      have hmul := bv_mul32_add hg' hD
      have hu_ne_s : (some IType.u == some IType.s) = false := rfl
      have htid' := htid
      dsimp only [reg_tid, path_entry_0, List.getElem?_cons_zero] at htid'
      have hev : ∃ t', execPath [] L g path_entry_8 (PTX.next t) = some t' ∧
          (code L A B D g).AtD ⟨.st 0, c, vals⟩ t' := by
        rw [hst]; apply Exists.intro; refine ⟨?_, ?_⟩
        · dsimp only [path_entry_8]; pcc_run [hpre.param2, htid']
        · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          simp only [code, facts, b64, hu_ne_s, Bool.false_eq_true, ↓reduceIte, hmul]
          exact ⟨rfl, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, h14, hp1, trivial⟩
      obtain ⟨t', hev, hAt'⟩ := hev
      exact .inl (.inr ⟨⟨.st 0, c, vals⟩, t', rfl,
        V5.Core.run_rtg (runPath_generic path_entry_8_ok hev), hAt',
        inv_plain (hc := hi.col) (hst := fun j h => by cases h; decide)
          (hv := fun _ => hi.vals (.inl rfl))⟩)
    | st j =>
      have hj := hi.st j rfl
      have hsub : t.sub = j % 4 := h.2.1
      by_cases hj4 : j < 4
      · simp only [Code.AtD, code, facts, hj4, ↓reduceIte] at h
        obtain ⟨h47, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, h14, hp1, -⟩ := h.2.2.2.2
        have hc' : kernel.code[pc_store_0]? = some ins := by
          simpa [code, pcsVal, SitePcs.pc, hj4] using hc
        have hsrc_v : ∃ r,
            ([Opnd.reg reg_store_0_src0, .reg reg_store_0_src1, .reg reg_store_0_src2,
              .reg reg_store_0_src3])[t.sub]? = some (.reg r) ∧
            t.regs r = some (word vals j) := by
          rw [hsub]; interval_cases j
          · exact ⟨_, rfl, hw0⟩
          · exact ⟨_, rfl, hw1⟩
          · exact ⟨_, rfl, hw2⟩
          · exact ⟨_, rfl, hw3⟩
        obtain ⟨r, hsr_at, hrv⟩ := hsrc_v
        have htm := tmpl_store_global_vec (A := []) (L := L) (g := g) hc' code_store_0 (off := 0)
          (src := r) (v := word vals j) (hsub := hsr_at) (hreg := h47) (ha := by omega)
          (hal := by change (D + 32 * g + 0) % 16 = 0; have := hpre.alignD; omega) (hv := hrv)
        simp only [code, pcsVal, SitePcs.pc, hj4, ↓reduceIte] at hf
        rw [htm] at hf
        cases hv : storeValue 32 (word vals j) with
        | error f => simp only [DType.width, hv] at hf; exact absurd hf.2 (by simp)
        | ok v' =>
          simp only [DType.width, hv] at hf; obtain ⟨rfl, ho⟩ := hf; cases ho
          unfold afterStore
          have hlen : ([Opnd.reg reg_store_0_src0, .reg reg_store_0_src1, .reg reg_store_0_src2,
              .reg reg_store_0_src3]).length = 4 := rfl
          rw [hlen]
          by_cases h3 : j < 3
          · have hlt3 : t.sub + 1 < 4 := by omega
            simp only [hlt3, ↓reduceIte]
            refine .inl (.inr ⟨⟨.st (j + 1), c, vals⟩, _, by simp [code, next]; omega, .refl,
              ?_, inv_plain (hc := hi.col) (hst := fun j' h => by cases h; omega)
                (hv := fun _ => hi.vals (.inr ⟨j, rfl⟩))⟩)
            refine ⟨?_, ?_, h.2.2.1, h.2.2.2.1, ?_⟩
            · simp only [code, pcsVal, SitePcs.pc, show j + 1 < 4 by omega, ↓reduceIte]
              simpa [code, pcsVal, SitePcs.pc, hj4] using h.1
            · show t.sub + 1 = (j + 1) % 4; omega
            · simpa [code, facts, show j + 1 < 4 by omega] using h.2.2.2.2
          · obtain rfl : j = 3 := by omega
            have hlt3 : ¬ (t.sub + 1 < 4) := by omega
            simp only [hlt3, ↓reduceIte]
            refine .inl (.inr ⟨⟨.st 4, c, vals⟩, _, by simp [code, next], .refl, ?_,
              inv_plain (hc := hi.col) (hst := fun j' h => by cases h; decide)
                (hv := fun _ => hi.vals (.inr ⟨3, rfl⟩))⟩)
            refine ⟨?_, rfl, h.2.2.1, h.2.2.2.1, h47, hw4, hw5, hw6, hw7, h14, hp1, trivial⟩
            simp only [code, pcsVal, SitePcs.pc]
            have h1 : t.pc = pc_store_0 := by simpa [code, pcsVal, SitePcs.pc] using h.1
            rw [h1]; rfl
      · simp only [Code.AtD, code, facts, hj4, ↓reduceIte] at h
        obtain ⟨h47, hw4, hw5, hw6, hw7, h14, hp1, -⟩ := h.2.2.2.2
        have hc' : kernel.code[pc_store_1]? = some ins := by
          simpa [code, pcsVal, SitePcs.pc, hj4] using hc
        have hsrc_v : ∃ r,
            ([Opnd.reg reg_store_1_src0, .reg reg_store_1_src1, .reg reg_store_1_src2,
              .reg reg_store_1_src3])[t.sub]? = some (.reg r) ∧
            t.regs r = some (word vals j) := by
          rw [hsub]; interval_cases j
          · exact ⟨_, rfl, hw4⟩
          · exact ⟨_, rfl, hw5⟩
          · exact ⟨_, rfl, hw6⟩
          · exact ⟨_, rfl, hw7⟩
        obtain ⟨r, hsr_at, hrv⟩ := hsrc_v
        have htm := tmpl_store_global_vec (A := []) (L := L) (g := g) hc' code_store_1 (off := 16)
          (src := r) (v := word vals j) (hsub := hsr_at) (hreg := h47) (ha := by omega)
          (hal := by change (D + 32 * g + 16) % 16 = 0; have := hpre.alignD; omega) (hv := hrv)
        simp only [code, pcsVal, SitePcs.pc, hj4, ↓reduceIte] at hf
        rw [htm] at hf
        cases hv : storeValue 32 (word vals j) with
        | error f => simp only [DType.width, hv] at hf; exact absurd hf.2 (by simp)
        | ok v' =>
          simp only [DType.width, hv] at hf; obtain ⟨rfl, ho⟩ := hf; cases ho
          unfold afterStore
          have hlen : ([Opnd.reg reg_store_1_src0, .reg reg_store_1_src1, .reg reg_store_1_src2,
              .reg reg_store_1_src3]).length = 4 := rfl
          rw [hlen]
          by_cases h7 : j < 7
          · have hlt3 : t.sub + 1 < 4 := by omega
            simp only [hlt3, ↓reduceIte]
            refine .inl (.inr ⟨⟨.st (j + 1), c, vals⟩, _, by simp [code, next, h7], .refl,
              ?_, inv_plain (hc := hi.col) (hst := fun j' h => by cases h; omega)
                (hv := fun _ => hi.vals (.inr ⟨j, rfl⟩))⟩)
            refine ⟨?_, ?_, h.2.2.1, h.2.2.2.1, ?_⟩
            · simp only [code, pcsVal, SitePcs.pc, show ¬ j + 1 < 4 by omega, ↓reduceIte]
              simpa [code, pcsVal, SitePcs.pc, hj4] using h.1
            · show t.sub + 1 = (j + 1) % 4; omega
            · simpa [code, facts, show ¬ j + 1 < 4 by omega] using h.2.2.2.2
          · obtain rfl : j = 7 := by omega
            have hlt3 : ¬ (t.sub + 1 < 4) := by omega
            simp only [hlt3, ↓reduceIte]
            refine .inl (.inr ⟨⟨.fenceB, c, vals⟩, _, by simp [code, next], .refl, ?_,
              inv_plain (hc := hi.col)⟩)
            refine ⟨?_, rfl, h.2.2.1, h.2.2.2.1, h14, hp1, trivial⟩
            simp only [code, pcsVal, SitePcs.pc]
            have h1 : t.pc = pc_store_1 := by simpa [code, pcsVal, SitePcs.pc] using h.1
            rw [h1]
    | fenceB =>
      obtain ⟨rfl, ho⟩ := site_tc_fence_before hc code_tc_5 hf
      cases ho
      exact .inl (.inr ⟨⟨.bar1, c, vals⟩, _, rfl, .refl,
        ⟨by simp [PTX.next, h.1, code, pcsVal, SitePcs.pc], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
        inv_plain (hc := hi.col)⟩)
    | bar1 =>
      obtain ⟨rfl, ho⟩ := site_bar_sync hc code_bar_1 (id := 0#64) rfl (by decide) hf
      cases ho
      exact .inl (.inr ⟨⟨.fence2, c, vals⟩, _, rfl, .refl,
        ⟨by simp [PTX.next, h.1, code, pcsVal, SitePcs.pc], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
        inv_plain (hc := hi.col)⟩)
    | fence2 =>
      obtain ⟨h14, hp1, -⟩ := h.2.2.2.2
      obtain ⟨rfl, ho⟩ := site_tc_fence_after hc code_tc_6 hf
      cases ho
      have hst := next_toRegsOver (t := t) (pc := pc_path_entry_9)
        (by rw [h.1]; rfl) h.2.1 h.2.2.1 h.2.2.2.1
      by_cases hw : g / 32 = 0
      · have hp1' : t.regs reg_isNonZeroWarp = some (.pred false) := by simpa [hw] using hp1
        dsimp only [reg_isNonZeroWarp, path_entry_0, List.getElem?_cons_succ,
          List.getElem?_cons_zero] at hp1'
        have hev : ∃ t', execPath [] L g path_entry_9 (PTX.next t) = some t' ∧
            (code L A B D g).AtD ⟨.dealloc, c, vals⟩ t' := by
          rw [hst]; apply Exists.intro; refine ⟨?_, ?_⟩
          · dsimp only [path_entry_9]; pcc_run [hp1']
          · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
            simp only [code, facts, Holds, PTX.V5.Tactics.reduceToRegsOver]
            exact ⟨h14, trivial⟩
        obtain ⟨t', hev, hAt'⟩ := hev
        exact .inl (.inr ⟨⟨.dealloc, c, vals⟩, t', by simp [code, next, hw],
          V5.Core.run_rtg (runPath_generic path_entry_9_ok hev), hAt',
          inv_plain (hw := fun _ => hw) (hc := hi.col)⟩)
      · have hp1' : t.regs reg_isNonZeroWarp = some (.pred true) := by simpa [hw] using hp1
        dsimp only [reg_isNonZeroWarp, path_entry_0, List.getElem?_cons_succ,
          List.getElem?_cons_zero] at hp1'
        have hev : ∃ t', execPath [] L g path_entry_9 (PTX.next t) = some t' ∧
            (code L A B D g).AtD ⟨.exit, c, vals⟩ t' := by
          rw [hst]; apply Exists.intro; refine ⟨?_, ?_⟩
          · dsimp only [path_entry_9]; pcc_run [hp1']
          · exact ⟨rfl, rfl, rfl, rfl, trivial⟩
        obtain ⟨t', hev, hAt'⟩ := hev
        exact .inl (.inr ⟨⟨.exit, c, vals⟩, t', by simp [code, next, hw],
          V5.Core.run_rtg (runPath_generic path_entry_9_ok hev), hAt', inv_plain (hc := hi.col)⟩)
    | dealloc =>
      obtain ⟨h14, -⟩ := h.2.2.2.2
      have hcol := hi.col
      obtain ⟨rfl, ho⟩ := site_tc_dealloc hc code_tc_7 (by rw [hblk])
        (V5.Core.readBits_b32 h14 (by omega)) (by rfl) (by decide) hf
      cases ho
      exact .inl (.inr ⟨⟨.exit, c, vals⟩, _, rfl, .refl,
        ⟨by simp [PTX.next, h.1, code, pcsVal, SitePcs.pc], h.2.1, h.2.2.1, h.2.2.2.1, trivial⟩,
        inv_plain (hc := hi.col)⟩)
    | exit => exact (site_ret_succ hc code_exit_0 hf).elim
    | _ => simp at hs⟩

private theorem sound (hpre : Pre L A B D a b mem0) (hg : g < L.threads) :
    (code L A B D g).Sound where
  start := start hpre hg
  steps := fun ⟨s, c, vals⟩ => by
    cases s with
    | alloc | allocSt | init0 | init1 | fence | arrive | bulkA | bulkB | bar0 _ =>
      exact step_head hpre hg (by simp)
    | load _ | wait0 | mma | commit | wait1 | fence1 | ld =>
      exact step_mid hpre hg (by simp)
    | waitLd | st _ | fenceB | bar1 | fence2 | dealloc | exit =>
      exact step_tail hpre hg (by simp)

/-! ### Templates, events, and run invariant -/

private theorem site_tmpl (hpre : Pre L A B D a b mem0) (hg : g < L.threads) {d : ThreadD}
    {t : TState} (hat : (code L A B D g).AtD d t) (hi : Inv g d) :
    SiteTmpl L A B D g d ((code L A B D g).tmpl (some d) t) := by
  have hS := hpre.sharedRange; have hS128 := hpre.sharedAlign
  have hA := hpre.rangeA; have hB := hpre.rangeB; have hD := hpre.rangeD
  have hblk := hpre.block; have hg' := lt_block hpre hg; have hcta := cta_zero hpre hg'
  obtain ⟨s, c, vals⟩ := d
  cases s with
  | alloc =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_tc_0]
    exact ⟨_, tmpl_tc_alloc code_tc_0 code_tc_0 (by rw [hblk])
      (effAddr_tslot hpre hg hat.2.2.2.2.1) (by rfl) (by simp [tslot]; omega) (by decide) hat.2.1⟩
  | allocSt =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_tc_0]
    exact ⟨_, tmpl_tc_alloc_store code_tc_0 code_tc_0 (by rw [hblk])
      (effAddr_tslot hpre hg hat.2.2.2.2.1) (by rfl) (by simp [tslot]; omega) (by decide)
      (by rw [hat.2.1]; simp [code, Site.sub])⟩
  | init0 =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_mbarInit_0]
    refine ⟨PTX.next t, ?_⟩
    simpa [bar0, hcta] using tmpl_mbar_init (A := []) (L := L) (g := g)
      code_mbarInit_0 code_mbarInit_0 hat.2.2.2.2.1 (by omega) (by omega) (by decide) (by decide)
  | init1 =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_mbarInit_1]
    refine ⟨PTX.next t, ?_⟩
    simpa [bar1, hcta] using tmpl_mbar_init (A := []) (L := L) (g := g)
      code_mbarInit_1 code_mbarInit_1 hat.2.2.2.2.2.1 (by omega) (by omega) (by decide) (by decide)
  | fence =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_fence_0]
    exact ⟨_, tmpl_fence_proxy code_fence_0 code_fence_0⟩
  | arrive =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_mbarArrive_0, instr_mbarArrive_0,
      eventTmpl, widenMbarScope, List.any_nil, Bool.false_eq_true, ↓reduceIte]
    refine ⟨PTX.next t, ?_⟩
    simpa [bar0, hcta] using V5.Core.tma_arrive (L := L) (g := g) (n := 4352) hat.2.2.2.2.1
      (by omega) (by omega) (by decide)
  | bulkA =>
    obtain ⟨hm0, -, hsA, hgA, -⟩ := hat.2.2.2.2
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_bulkCopy_0]
    refine ⟨PTX.next t, ?_⟩
    simpa [specA, sA, gA, bar0, hcta] using tmpl_cp_bulk_g2s (A := []) (L := L)
      (g := g) code_bulkCopy_0 code_bulkCopy_0 hsA (by omega) hgA (by omega) hm0 (by omega)
      (by omega) (by decide) (by decide) (by decide) (by omega) hpre.alignA
      (by simp only [bulkRangeOk, bulkSpaceEnd]; omega)
  | bulkB =>
    obtain ⟨hm0, -, -, hsB, hgB, -⟩ := hat.2.2.2.2
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_bulkCopy_1]
    refine ⟨PTX.next t, ?_⟩
    simpa [specB, sB, gB, bar0, hcta] using tmpl_cp_bulk_g2s (A := []) (L := L)
      (g := g) code_bulkCopy_1 code_bulkCopy_1 hsB (by omega) hgB (by omega) hm0 (by omega)
      (by omega) (by decide) (by decide) (by decide) (by omega) hpre.alignB
      (by simp only [bulkRangeOk, bulkSpaceEnd]; omega)
  | bar0 _ =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_bar_0]
    exact ⟨_, tmpl_bar_sync code_bar_0 code_bar_0 (id := 0#64) rfl (by decide)⟩
  | load z =>
    have h11 : t.regs reg_load_0_addr = some (b32 (L.sharedBase + 4368)) := by
      cases z <;> exact hat.2.2.2.2.1
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_load_0]
    have htm := tmpl_load_shared (A := []) (L := L) (g := g) code_load_0 code_load_0
      (hsub := hat.2.1) (hreg := h11) (ha := by omega)
      (hal := by change (L.sharedBase + 4368) % 4 = 0; omega)
    exact ⟨_, by simpa [tslot, hcta, DType.width] using htm⟩
  | wait0 =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_mbarWait_0, instr_mbarWait_0,
      eventTmpl, widenMbarScope, List.any_nil, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun ok => PTX.next (setReg t reg_mbarWait_0_dst (.pred ok)), ?_⟩
    simpa [bar0, hcta] using V5.Core.tma_tryWait (L := L) (g := g) hat.2.2.2.2.1 (by omega)
      (by omega)
  | mma =>
    obtain ⟨h14, h42, h44, h19, h30, h4, -⟩ := hat.2.2.2.2
    obtain rfl := hi.zero rfl; have hcol := hi.col
    have h30b : readBits L 0 t 32 (.reg reg_mma_0_src3) = .ok (BitVec.ofNat 64 0) :=
      V5.Core.readBits_b32 h30 (by decide)
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_mma_0]
    refine ⟨PTX.next t, ?_⟩
    have htm := tmpl_tc_mma (A := []) (L := L) (g := 0) code_mma_0
      code_mma_0 hg h14 (by omega) h42 (by omega) h44 (by omega) h19 (by decide)
      (ms := List.replicate 4 (BitVec.ofNat 64 0)) (by simp [List.mapM_cons, h30b]; rfl) rfl h4
      (decode_descA hS hS128) (decode_descB hS hS128) rfl (mma_makeOperands hpre hg)
    exact htm
  | commit =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_tc_1]
    exact ⟨_, tmpl_tc_commit code_tc_1 code_tc_1 hg (mbarCluster_bar1 hpre hg hat.2.2.2.2.1)
      (commit_resolve hpre hg)⟩
  | wait1 =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_mbarWait_1, instr_mbarWait_1,
      eventTmpl, widenMbarScope, List.any_nil, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun ok => PTX.next (setReg t reg_mbarWait_1_dst (.pred ok)), ?_⟩
    simpa [bar1, hcta] using V5.Core.tma_tryWait (L := L) (g := g) hat.2.2.2.2.1 (by omega)
      (by omega)
  | fence1 =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_tc_2]
    exact ⟨_, tmpl_tc_fence_after code_tc_2 code_tc_2⟩
  | ld =>
    have hcol := hi.col
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_tc_3]
    exact ⟨_, tmpl_tc_ld code_tc_3 code_tc_3 rfl (by intro s h; cases h) (by rw [hblk])
      hat.2.2.2.2.1 (by unfold taddr; omega) (by decide) (tcDataAddressOk_taddr hblk hg' hcol)⟩
  | waitLd =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_tc_4]
    exact ⟨_, tmpl_tc_wait_ld code_tc_4 code_tc_4 (by rw [hblk])⟩
  | st j =>
    have hj := hi.st j rfl; have hsub : t.sub = j % 4 := hat.2.1
    by_cases hj4 : j < 4
    · simp only [Code.AtD, code, facts, hj4, ↓reduceIte] at hat
      obtain ⟨h47, hw0, hw1, hw2, hw3, -⟩ := hat.2.2.2.2
      have hsrc_v : ∃ r,
          ([Opnd.reg reg_store_0_src0, .reg reg_store_0_src1, .reg reg_store_0_src2,
            .reg reg_store_0_src3])[t.sub]? = some (.reg r) ∧
          t.regs r = some (word vals j) := by
        rw [hsub]; interval_cases j
        · exact ⟨_, rfl, hw0⟩
        · exact ⟨_, rfl, hw1⟩
        · exact ⟨_, rfl, hw2⟩
        · exact ⟨_, rfl, hw3⟩
      obtain ⟨r, hsr_at, hrv⟩ := hsrc_v
      simp only [Code.tmpl, code, pcsVal, SitePcs.pc, hj4, ↓reduceIte, kernel, code_store_0]
      rw [tmpl_store_global_vec (A := []) (L := L) (g := g) code_store_0 code_store_0 (off := 0)
        (src := r) (v := word vals j) (hsub := hsr_at) (hreg := h47) (ha := by omega)
        (hal := by change (D + 32 * g + 0) % 16 = 0; have := hpre.alignD; omega) (hv := hrv)]
      cases hv : storeValue 32 (word vals j) with
      | ok v' =>
        refine .inl ⟨⟨v', hv⟩, afterStore t [.reg reg_store_0_src0, .reg reg_store_0_src1,
          .reg reg_store_0_src2, .reg reg_store_0_src3], ?_⟩
        simp only [stAcc, stBytes, hv, hsub, Nat.mod_eq_of_lt hj4, Nat.add_zero, DType.width]
      | error f =>
        exact .inr ⟨(fun ⟨_, h'⟩ => by rw [hv] at h'; cases h'), f, by simp only [DType.width, hv]⟩
    · simp only [Code.AtD, code, facts, hj4, ↓reduceIte] at hat
      obtain ⟨h47, hw4, hw5, hw6, hw7, -⟩ := hat.2.2.2.2
      have hsrc_v : ∃ r,
          ([Opnd.reg reg_store_1_src0, .reg reg_store_1_src1, .reg reg_store_1_src2,
            .reg reg_store_1_src3])[t.sub]? = some (.reg r) ∧
          t.regs r = some (word vals j) := by
        rw [hsub]; interval_cases j
        · exact ⟨_, rfl, hw4⟩
        · exact ⟨_, rfl, hw5⟩
        · exact ⟨_, rfl, hw6⟩
        · exact ⟨_, rfl, hw7⟩
      obtain ⟨r, hsr_at, hrv⟩ := hsrc_v
      simp only [Code.tmpl, code, pcsVal, SitePcs.pc, hj4, ↓reduceIte, kernel, code_store_1]
      rw [tmpl_store_global_vec (A := []) (L := L) (g := g) code_store_1 code_store_1 (off := 16)
        (src := r) (v := word vals j) (hsub := hsr_at) (hreg := h47) (ha := by omega)
        (hal := by change (D + 32 * g + 16) % 16 = 0; have := hpre.alignD; omega) (hv := hrv)]
      have haddr : D + 32 * g + 16 + 4 * (j % 4) = D + 32 * g + 4 * j := by omega
      cases hv : storeValue 32 (word vals j) with
      | ok v' =>
        refine .inl ⟨⟨v', hv⟩, afterStore t [.reg reg_store_1_src0, .reg reg_store_1_src1,
          .reg reg_store_1_src2, .reg reg_store_1_src3], ?_⟩
        simp only [stAcc, stBytes, hv, hsub, haddr, DType.width]
      | error f =>
        exact .inr ⟨(fun ⟨_, h'⟩ => by rw [hv] at h'; cases h'), f, by simp only [DType.width, hv]⟩
  | fenceB =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_tc_5]
    exact ⟨_, tmpl_tc_fence_before code_tc_5 code_tc_5⟩
  | bar1 =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_bar_1]
    exact ⟨_, tmpl_bar_sync code_bar_1 code_bar_1 (id := 0#64) rfl (by decide)⟩
  | fence2 =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_tc_6]
    exact ⟨_, tmpl_tc_fence_after code_tc_6 code_tc_6⟩
  | dealloc =>
    have hcol : c < 2 ^ 16 := hi.col
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_tc_7]
    refine ⟨PTX.next t, ?_⟩
    have htm := tmpl_tc_dealloc (A := []) (L := L) (g := g) code_tc_7 code_tc_7 (by rw [hblk])
      (V5.Core.readBits_b32 hat.2.2.2.2.1 (by dsimp; omega)) (by rfl) (by decide)
    have hc64 : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
    have h32 : (truncBits 32 (BitVec.ofInt 64 32)).toNat = 32 := by decide
    simpa only [hc64, h32] using htm
  | exit =>
    simp only [Code.tmpl, code, pcsVal, SitePcs.pc, kernel, code_exit_0]
    exact tmpl_ret code_exit_0 code_exit_0

private theorem event_of_tmpl {d : ThreadD} {m : Tmpl} {e : Event} {o : Option TState}
    (hm : SiteTmpl L A B D g d m) (hf : Fires (pcsVal.pc d.site) m e o) :
    SiteEvent pcsVal L A B D g d e := by
  obtain ⟨s, c, vals⟩ := d
  cases s <;> simp only [SiteTmpl, SiteEvent] at hm ⊢
  all_goals try first
    | (obtain ⟨u, rfl⟩ := hm; exact hf.1)
    | (obtain ⟨k, rfl⟩ := hm; obtain ⟨ok, he, -⟩ := hf; exact ⟨ok, he⟩)
    | (obtain ⟨k, rfl⟩ := hm; obtain ⟨vs, hl, he, -⟩ := hf; exact ⟨vs, hl, he⟩)
  · rcases hm with ⟨hok, u, rfl⟩ | ⟨hno, f, rfl⟩
    · exact .inl ⟨hok, hf.1⟩
    · exact .inr ⟨hno, f, hf.1⟩

private theorem site_event (hpre : Pre L A B D a b mem0) (hg : g < L.threads) {d : ThreadD}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : (code L A B D g).AtD d t) (hi : Inv g d)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl [] L g t ins.op) e o) :
    SiteEvent pcsVal L A B D g d e := by
  have hm := site_tmpl hpre hg hat hi
  simp only [Code.tmpl, code, hc] at hm
  exact event_of_tmpl hm hf

/-! ### Equivalence of `Frame.stateAt (code L A B D)` and pure `stateAt` -/

private theorem frame_stateAt_eq (X : Execution) (g k : Nat) :
    Frame.stateAt (code L A B D) X g k = stateAt X g k := by
  induction k with
  | zero => exact Frame.stateAt_zero.trans stateAt_zero.symm
  | succ k ih =>
    by_cases hk : k < (X.tr g).length
    · obtain ⟨e, he⟩ : ∃ e, X.get (g, k) = some e := ⟨_, List.getElem?_eq_getElem hk⟩
      rw [Frame.stateAt_succ he, stateAt_succ he, ih]
      have hne := stateAt_ne_some_none X g k
      cases hsk : stateAt X g k with
      | none => rfl
      | some σ =>
        cases σ with
        | none => exact absurd hsk hne
        | some d => rfl
    · rw [Frame.stateAt_of_le (by omega), stateAt_of_le (by omega),
        ← Frame.stateAt_of_le (k := k) (by omega), ← stateAt_of_le (k := k) (by omega), ih]

/-! ### `Along` step and invariant -/

private theorem lastE_take_succ (D S g c : Nat) (vals : List Value) {k : Nat}
    (hk : k < (lastE pcsVal D S g c vals).length) :
    (lastE pcsVal D S g c vals).take (k + 1) =
      (lastE pcsVal D S g c vals).take k ++ [(lastE pcsVal D S g c vals)[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]

private theorem after_step {d d' : ThreadD} {k : Nat} {pre : List Event} {e : Event}
    (hA : After pcsVal L A B D g d k pre) (hc : d'.c = d.c) (hv : d'.vals = d.vals)
    (hk : k < (lastE pcsVal D L.sharedBase g d.c d.vals).length)
    (he : e = (lastE pcsVal D L.sharedBase g d.c d.vals)[k]) :
    After pcsVal L A B D g d' (k + 1) (pre ++ [e]) := by
  obtain ⟨col, bs, n0, n, hcol, hbs, hrd, rfl⟩ := hA
  refine ⟨col, bs, n0, n, hcol, hbs, hc ▸ hrd, ?_⟩
  rw [hc, hv, List.append_assoc, he, ← lastE_take_succ D L.sharedBase g d.c d.vals hk]

private theorem along_step (hpre : Pre L A B D a b mem0) (hg : g < L.threads)
    {d d' : ThreadD} {pre : List Event} {e : Event} {t : TState} {ins : Instr} {o : Option TState}
    (hJ : Along pcsVal L A B D g d pre) (hat : (code L A B D g).AtD d t) (hi : Inv g d)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl [] L g t ins.op) e o)
    (hn : next g d e = some (some d')) :
    Along pcsVal L A B D g d' (pre ++ [e]) := by
  have hev := site_event hpre hg hat hi hc hf
  obtain ⟨s, c, vals⟩ := d
  obtain ⟨s', c', vals'⟩ := d'
  cases s with
  | alloc =>
    obtain ⟨hw, rfl⟩ := hJ; subst hev; simp only [next, Option.some.injEq] at hn; cases hn
    by_cases hg0 : g = 0
    · subst hg0; exact ⟨rfl, rfl⟩
    · simp only [hg0, ↓reduceIte, Along, decide_false, headE, hw]
      exact ⟨trivial, 0, by decide, rfl⟩
  | allocSt =>
    obtain ⟨rfl, rfl⟩ := hJ; obtain ⟨col, hcol, rfl⟩ := hev; cases hn
    exact ⟨rfl, col, hcol, rfl⟩
  | init0 =>
    obtain ⟨rfl, col, hcol, rfl⟩ := hJ; subst hev; cases hn; exact ⟨rfl, col, hcol, rfl⟩
  | init1 =>
    obtain ⟨rfl, col, hcol, rfl⟩ := hJ; subst hev; cases hn; exact ⟨rfl, col, hcol, rfl⟩
  | fence =>
    obtain ⟨rfl, col, hcol, rfl⟩ := hJ; subst hev; cases hn; exact ⟨rfl, col, hcol, rfl⟩
  | arrive =>
    obtain ⟨rfl, col, hcol, rfl⟩ := hJ; subst hev; cases hn; exact ⟨rfl, col, hcol, rfl⟩
  | bulkA =>
    obtain ⟨rfl, col, hcol, rfl⟩ := hJ; subst hev; cases hn; exact ⟨rfl, col, hcol, rfl⟩
  | bulkB =>
    obtain ⟨rfl, col, hcol, rfl⟩ := hJ; subst hev; cases hn; exact ⟨rfl, col, hcol, rfl⟩
  | bar0 z =>
    obtain ⟨hz, col, hcol, rfl⟩ := hJ; subst hev; cases hn; exact ⟨hz, col, hcol, rfl⟩
  | load z =>
    obtain ⟨hz, col, hcol, rfl⟩ := hJ; obtain ⟨bs, hbs, rfl⟩ := hev
    simp only [next, rdE, Option.map_eq_some_iff] at hn
    obtain ⟨c2, hrd, h'⟩ := hn; cases h'
    cases z
    · have hg0 : g ≠ 0 := by intro h0; subst h0; simp at hz
      exact ⟨col, bs, 0, 0, hcol, hbs, hrd, by simp [preW1, hg0]⟩
    · have hg0 : g = 0 := by simpa using hz.symm
      subst hg0; exact ⟨rfl, col, bs, 0, hcol, hbs, hrd, by simp⟩
  | wait0 =>
    obtain ⟨rfl, col, bs, n, hcol, hbs, hrd, rfl⟩ := hJ; obtain ⟨ok, rfl⟩ := hev
    simp only [next, wait0E, Option.some.injEq] at hn; cases hn
    cases ok
    · exact ⟨rfl, col, bs, n + 1, hcol, hbs, hrd, by simp [List.replicate_succ']⟩
    · exact ⟨rfl, col, bs, n, hcol, hbs, hrd, by simp⟩
  | mma =>
    obtain ⟨rfl, col, bs, n, hcol, hbs, hrd, rfl⟩ := hJ; subst hev; cases hn
    exact ⟨rfl, col, bs, n, hcol, hbs, hrd, by simp⟩
  | commit =>
    obtain ⟨rfl, col, bs, n, hcol, hbs, hrd, rfl⟩ := hJ; subst hev; cases hn
    exact ⟨col, bs, n, 0, hcol, hbs, hrd, by simp [preW1, midE]⟩
  | wait1 =>
    obtain ⟨col, bs, n0, n, hcol, hbs, hrd, rfl⟩ := hJ; obtain ⟨ok, rfl⟩ := hev
    simp only [next, wait1E, Option.some.injEq] at hn; cases hn
    cases ok
    · exact ⟨col, bs, n0, n + 1, hcol, hbs, hrd, by simp [List.replicate_succ']⟩
    · exact ⟨col, bs, n0, n, hcol, hbs, hrd, by simp [lastE]⟩
  | fence1 =>
    subst hev; cases hn
    exact after_step hJ rfl rfl (by simp [lastE, storesE]) (by simp [lastE])
  | ld =>
    obtain ⟨vs, hl, rfl⟩ := hev; simp only [next, ldE, Option.some.injEq] at hn; cases hn
    obtain ⟨col, bs, n0, n, hcol, hbs, hrd, rfl⟩ := hJ
    refine ⟨⟨col, bs, n0, n, hcol, hbs, hrd, ?_⟩, hl⟩
    simp [lastE]
  | waitLd =>
    obtain ⟨hA, hl⟩ := hJ; subst hev; cases hn
    exact ⟨after_step hA rfl rfl (by simp [lastE, storesE]) (by simp [lastE]), hl, by decide,
      fun _ h => by omega⟩
  | st j =>
    obtain ⟨hA, hl, hj, hw⟩ := hJ
    rcases hev with ⟨hok, rfl⟩ | ⟨-, f, rfl⟩
    · simp only [next, stE, Option.some.injEq] at hn; cases hn
      have hlen : 4 + j < (lastE pcsVal D L.sharedBase g c vals).length := by
        unfold lastE; split_ifs <;> simp [storesE] <;> omega
      have hget : stE pcsVal D g vals j = (lastE pcsVal D L.sharedBase g c vals)[4 + j] := by
        have h1 : (lastE pcsVal D L.sharedBase g c vals)[4 + j]? =
            some (stE pcsVal D g vals j) := by
          unfold lastE
          rw [List.append_assoc, List.append_assoc, List.append_assoc,
            List.getElem?_append_right (by simp),
            show [wait1E pcsVal L.sharedBase true, fa1E pcsVal, ldE pcsVal g c vals,
              wldE pcsVal].length = 4 from rfl,
            show 4 + j - 4 = j by omega,
            List.getElem?_append_left (by simp [storesE]; omega)]
          simp [storesE, hj]
        rw [List.getElem?_eq_getElem hlen] at h1; exact (Option.some.inj h1).symm
      have hw' : Words vals (j + 1) := fun i hi' => by
        by_cases hij : i < j
        · exact hw i hij
        · obtain rfl : i = j := by omega
          exact hok
      by_cases hj7 : j < 7
      · simp only [hj7, ↓reduceIte, Along]
        exact ⟨by simpa [Nat.add_assoc] using
          after_step (d' := ⟨.st (j + 1), c, vals⟩) hA rfl rfl hlen hget, hl, by omega, hw'⟩
      · obtain rfl : j = 7 := by omega
        exact ⟨after_step (d' := ⟨.fenceB, c, vals⟩) hA rfl rfl hlen hget, hl, hw'⟩
    · simp [next] at hn
  | fenceB =>
    obtain ⟨hA, hl, hw⟩ := hJ; subst hev; cases hn
    have hlen : 12 < (lastE pcsVal D L.sharedBase g c vals).length := by
      unfold lastE; split_ifs <;> simp [storesE]
    have hget : fbE pcsVal = (lastE pcsVal D L.sharedBase g c vals)[12] := by
      have h1 : (lastE pcsVal D L.sharedBase g c vals)[12]? = some (fbE pcsVal) := by
        unfold lastE
        rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp [storesE]),
          show ([wait1E pcsVal L.sharedBase true, fa1E pcsVal, ldE pcsVal g c vals,
            wldE pcsVal] ++ storesE pcsVal D g vals 8).length = 12 by simp [storesE]]
        rfl
      rw [List.getElem?_eq_getElem hlen] at h1; exact (Option.some.inj h1).symm
    exact ⟨after_step hA rfl rfl hlen hget, hl, hw⟩
  | bar1 =>
    obtain ⟨hA, hl, hw⟩ := hJ; subst hev; cases hn
    have hlen : 13 < (lastE pcsVal D L.sharedBase g c vals).length := by
      unfold lastE; split_ifs <;> simp [storesE]
    have hget : bar1E pcsVal = (lastE pcsVal D L.sharedBase g c vals)[13] := by
      have h1 : (lastE pcsVal D L.sharedBase g c vals)[13]? = some (bar1E pcsVal) := by
        unfold lastE
        rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp [storesE]),
          show ([wait1E pcsVal L.sharedBase true, fa1E pcsVal, ldE pcsVal g c vals,
            wldE pcsVal] ++ storesE pcsVal D g vals 8).length = 12 by simp [storesE]]
        rfl
      rw [List.getElem?_eq_getElem hlen] at h1; exact (Option.some.inj h1).symm
    exact ⟨after_step hA rfl rfl hlen hget, hl, hw⟩
  | fence2 =>
    obtain ⟨hA, hl, hw⟩ := hJ; subst hev; cases hn
    have hlen : 14 < (lastE pcsVal D L.sharedBase g c vals).length := by
      unfold lastE; split_ifs <;> simp [storesE]
    have hget : fa2E pcsVal = (lastE pcsVal D L.sharedBase g c vals)[14] := by
      have h1 : (lastE pcsVal D L.sharedBase g c vals)[14]? = some (fa2E pcsVal) := by
        unfold lastE
        rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp [storesE]),
          show ([wait1E pcsVal L.sharedBase true, fa1E pcsVal, ldE pcsVal g c vals,
            wldE pcsVal] ++ storesE pcsVal D g vals 8).length = 12 by simp [storesE]]
        rfl
      rw [List.getElem?_eq_getElem hlen] at h1; exact (Option.some.inj h1).symm
    by_cases h32 : g / 32 = 0
    · simp only [h32, ↓reduceIte, Along]
      exact ⟨trivial, after_step (d' := ⟨.dealloc, c, vals⟩) hA rfl rfl hlen hget, hl, hw⟩
    · simp only [h32, ↓reduceIte, Along]
      exact ⟨after_step (d' := ⟨.exit, c, vals⟩) hA rfl rfl hlen hget, hl, hw⟩
  | dealloc =>
    obtain ⟨h32, hA, hl, hw⟩ := hJ; subst hev; cases hn
    have hlen : 15 < (lastE pcsVal D L.sharedBase g c vals).length := by
      unfold lastE; simp [h32, storesE]
    have hget : deallocE pcsVal c = (lastE pcsVal D L.sharedBase g c vals)[15] := by
      have h1 : (lastE pcsVal D L.sharedBase g c vals)[15]? = some (deallocE pcsVal c) := by
        unfold lastE
        rw [List.append_assoc, List.getElem?_append_right (by simp [storesE]),
          show ([wait1E pcsVal L.sharedBase true, fa1E pcsVal, ldE pcsVal g c vals,
            wldE pcsVal] ++ storesE pcsVal D g vals 8 ++
            [fbE pcsVal, bar1E pcsVal, fa2E pcsVal]).length = 15 by simp [storesE]]
        simp [h32]
      rw [List.getElem?_eq_getElem hlen] at h1; exact (Option.some.inj h1).symm
    exact ⟨by simpa [h32] using after_step (d' := ⟨.exit, c, vals⟩) hA rfl rfl hlen hget, hl, hw⟩
  | exit => simp [next] at hn

/-! ### Assembling `ThreadFacts` -/

variable {X : Execution}

private theorem tracked : Frame.Tracked (code L A B D) X :=
  Frame.tracked_of_next fun _ d e => next_ne_some_none _ d e

private theorem along (hpre : Pre L A B D a b mem0) (hX : Consistent L kernel [] mem0 X)
    (hg : g < L.threads) {k : Nat} {d : ThreadD} (hσ : stateAt X g k = some (some d)) :
    Along pcsVal L A B D g d ((X.tr g).take k) := by
  rw [← frame_stateAt_eq (L := L) (A := A) (B := B) (D := D)] at hσ
  have htr := Frame.trace (C := code L A B D) (fun _ h => sound hpre h) hX hg
  refine Code.run_inv (sound hpre hg) htr (Along pcsVal L A B D g) ?_ ?_ k d hσ
  · show Along pcsVal L A B D g (initD g) []
    unfold initD; split_ifs with h32
    · exact ⟨h32, rfl⟩
    · have hg0 : g ≠ 0 := by omega
      exact ⟨by simp [hg0], 0, by decide, by simp [headE, hg0, h32]⟩
  · intro d d' pre e t ins o hJ hat hi hc hf hn
    exact along_step hpre hg hJ hat hi hc hf hn

private theorem event (hpre : Pre L A B D a b mem0) (hX : Consistent L kernel [] mem0 X) {k : Nat}
    {e : Event} {d : ThreadD} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : stateAt X g k = some (some d)) : SiteEvent pcsVal L A B D g d e := by
  rw [← frame_stateAt_eq (L := L) (A := A) (B := B) (D := D)] at hσ
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := Frame.fired_site (fun _ h => sound hpre h) hX he hσ
  exact site_event hpre hg hat hi hc hf

private theorem dead (hpre : Pre L A B D a b mem0) (hX : Consistent L kernel [] mem0 X) {k : Nat}
    {e : Event} (hg : g < L.threads) (he : X.get (g, k) = some e) (hσ : stateAt X g k = none) :
    ∃ pc f bs, e = ⟨pc, .ub f⟩ ∧ 0 < k ∧ X.get (g, k - 1) = some (rdE pcsVal L.sharedBase bs) ∧
      rdCol bs = none := by
  have hC : ∀ g < L.threads, (code L A B D g).Sound := fun _ h => sound hpre h
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨i, d, hi, -, hs, hs'⟩ := first_stop hσ
  obtain ⟨ei, hei⟩ : ∃ ei, X.get (g, i) = some ei :=
    ⟨_, List.getElem?_eq_getElem (show i < (X.tr g).length by omega)⟩
  have hn : next g d ei = none := by
    have h := stateAt_succ hei; rw [hs] at h; rw [h] at hs'; exact hs'
  have hlast : ¬ Flow.Ends ei := fun hend => by
    obtain ⟨o, hr⟩ := hX.thr g hg
    have := Flow.Run.end_last hr hei hend; omega
  have hev := event hpre hX hg hei hs
  obtain ⟨bs, rfl, hbad⟩ : ∃ bs, ei = rdE pcsVal L.sharedBase bs ∧ rdCol bs = none := by
    obtain ⟨s, c, vals⟩ := d
    cases s <;> simp only [SiteEvent] at hev
    all_goals try first
      | (subst hev; simp [next] at hn; done)
      | (obtain ⟨_, _, rfl⟩ := hev; simp [next] at hn; done)
      | (obtain ⟨_, rfl⟩ := hev; simp [next, wait0E, wait1E] at hn; done)
      | (obtain ⟨_, _, rfl⟩ := hev; simp [next, ldE] at hn; done)
    · obtain ⟨bs, -, rfl⟩ := hev
      refine ⟨bs, rfl, ?_⟩
      simp only [next, rdE] at hn
      cases h : rdCol bs <;> simp [h] at hn ⊢
    · rcases hev with ⟨-, rfl⟩ | ⟨-, f, rfl⟩
      · simp [next, stE] at hn
      · exact absurd (.inl ⟨f, rfl⟩) hlast
    · subst hev; exact absurd (.inr rfl) hlast
  obtain ⟨e1, he1⟩ : ∃ e1, X.get (g, i + 1) = some e1 :=
    ⟨_, List.getElem?_eq_getElem (show i + 1 < (X.tr g).length by omega)⟩
  obtain ⟨pc, f, rfl⟩ : ∃ pc f, e1 = ⟨pc, .ub f⟩ := by
    rcases Frame.fired hC hX he1 with ⟨σ, o, hσ1, -⟩ | ⟨-, h⟩
    · rw [frame_stateAt_eq, hs'] at hσ1; cases hσ1
    · exact h
  obtain ⟨o, hr⟩ := hX.thr g hg
  have hend := Flow.Run.end_last hr he1 (.inl ⟨f, rfl⟩)
  obtain rfl : k = i + 1 := by omega
  rw [he1] at he; cases he
  exact ⟨pc, f, bs, rfl, by omega, by simpa using hei, hbad⟩

private theorem fire (hpre : Pre L A B D a b mem0) {d : ThreadD} {t : TState}
    (hg : g < L.threads) (hσ : stateAt X g (X.tr g).length = some (some d))
    (hrun : Run kernel [] L g {} (X.tr g) (some t)) :
    ∃ t1 m, Relation.ReflTransGen (Tau kernel [] L g) t t1 ∧ t1.pc = pcsVal.pc d.site ∧
      t1.sub = d.site.sub ∧ out kernel [] L g t1 = .ev m ∧ SiteTmpl L A B D g d m := by
  rw [← frame_stateAt_eq (L := L) (A := A) (B := B) (D := D)] at hσ
  obtain ⟨t1, ins, hl, hat, hi, hc, hout⟩ := Frame.end_at (fun _ h => sound hpre h) hg hrun hσ
  have hc' : kernel.code[pcsVal.pc d.site]? = some ins := hc
  have hm := site_tmpl hpre hg hat hi
  simp only [Code.tmpl, code, hc'] at hm
  exact ⟨t1, _, hl, hat.1, hat.2.1, hout, hm⟩

private def siteRank : Site → Nat
  | .alloc => 30 | .allocSt => 29 | .init0 => 28 | .init1 => 27 | .fence => 26 | .arrive => 25
  | .bulkA => 24 | .bulkB => 23 | .bar0 _ => 22 | .load _ => 21 | .wait0 => 20 | .mma => 19
  | .commit => 18 | .wait1 => 17 | .fence1 => 16 | .ld => 15 | .waitLd => 14
  | .st j => if j < 8 then 13 - j else 6
  | .fenceB => 5 | .bar1 => 4 | .fence2 => 3 | .dealloc => 2 | .exit => 1

private theorem rank_step {g : Nat} {d d' : ThreadD} {e : Event}
    (hn : next g d e = some (some d')) :
    siteRank d'.site + (if e.counts then 1 else 0) ≤ siteRank d.site := by
  have hc : (if e.counts then 1 else 0) ≤ 1 := by split <;> omega
  obtain ⟨site, c, vals⟩ := d; obtain ⟨pc, k⟩ := e
  cases site with
  | load z =>
    simp only [next] at hn
    split at hn
    · rename_i _ bs
      cases h : rdCol bs <;> simp only [h, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at hn
      subst hn; split <;> simp only [siteRank] <;> omega
    · cases hn
  | wait0 =>
    cases k <;> simp only [next] at hn <;> try cases hn
    rename_i ok _ _; cases ok <;> simp [siteRank, Event.counts]
  | wait1 =>
    cases k <;> simp only [next] at hn <;> try cases hn
    rename_i ok _ _; cases ok <;> simp [siteRank, Event.counts]
  | ld =>
    simp only [next] at hn; split at hn
    · cases hn; simp only [siteRank]; omega
    · cases hn
  | st j =>
    simp only [next] at hn; split at hn
    · cases hn
      by_cases hj : j < 7
      · simp only [hj, ↓reduceIte, siteRank, show j < 8 by omega, show j + 1 < 8 by omega]; omega
      · simp only [hj, ↓reduceIte, siteRank]; split_ifs <;> omega
    · cases hn
  | alloc =>
    simp only [next, Option.some.injEq] at hn; subst hn; split <;> simp only [siteRank] <;> omega
  | fence2 =>
    simp only [next, Option.some.injEq] at hn; subst hn; split <;> simp only [siteRank] <;> omega
  | exit => simp [next] at hn
  | _ =>
    simp only [next, Option.some.injEq] at hn; subst hn; simp only [siteRank]
    first | omega | (split_ifs <;> omega)

/-- **The thread facts of a consistent execution.** -/
theorem thread_facts (hpre : Pre L A B D a b mem0) (hX : Consistent L kernel [] mem0 X) :
    ThreadFacts pcs L A B D X := by
  rw [pcs_eq]
  exact
    { state_of_noUb := fun hub he => by
        obtain ⟨d, hd⟩ := Frame.state_of_noUb (fun _ h => sound hpre h) hX tracked hub he
        exact ⟨d, by rwa [frame_stateAt_eq] at hd⟩
      event := fun hg he hσ => event hpre hX hg he hσ
      along := fun hg _ hσ => along hpre hX hg hσ
      dead := fun hg he hσ => dead hpre hX hg he hσ
      end_dead := fun {g} _ hg hrun hσ => by
        have hne : X.tr g ≠ [] := by
          rintro hnil; rw [hnil, List.length_nil, stateAt_zero] at hσ; cases hσ
        rw [← frame_stateAt_eq (L := L) (A := A) (B := B) (D := D)] at hσ
        exact ⟨hne, Frame.end_dead (fun _ h => sound hpre h) hg hrun hσ⟩
      fire := fun hg hσ hrun => fire hpre hg hσ hrun
      count_le := fun g hg => by
        have h := Frame.count_le (C := code L A B D) (fun _ h => sound hpre h) hX hg tracked
          (fun d => siteRank d.site) (fun _ => false) 0
          (fun _ _ _ _ _ _ _ hn => by simpa using rank_step hn)
        have hr : siteRank (code L A B D g).init.site ≤ 30 := by
          show siteRank (if g / 32 = 0 then Site.alloc else .bar0 false) ≤ 30
          split <;> simp [siteRank]
        simp only [Nat.zero_mul, Nat.add_zero] at h
        omega
      end_last := fun {g i e} he hk => by
        obtain ⟨o, hr⟩ := hX.thr g (Frame.lt_of_get hX he)
        exact Flow.Run.end_last hr he hk }

end

end PTX.Kernels.TcGemm.Proof
