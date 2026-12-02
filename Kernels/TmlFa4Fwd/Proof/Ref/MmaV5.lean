-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.TmlFa4Fwd.Proof.Ref.Mma
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
import Kernels.TmlFa4Fwd.Proof.Cert.Shard1
import Kernels.TmlFa4Fwd.Proof.Cert.Paths1
import Kernels.TmlFa4Fwd.Proof.Cert.Shard2
import Kernels.TmlFa4Fwd.Proof.Cert.Paths2
import Kernels.TmlFa4Fwd.Proof.Cert.Paths3
import Kernels.TmlFa4Fwd.Proof.Cert.Paths5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.Cert.UnrollCheck
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.Step.Combinators
import Tactics.PccClose
import Mathlib.Tactic.FinCases

public section

/-! # Pure-PCC v5.3 MMA warp thread refinement (`Ref/MmaV5.lean`)

Proves `shape` (`Ev` for all 174 sites of `code`), `stepAt_S` (`Start` machine pcs 1907..1910),
`handoff` (`Start.enter` -> `code.init`), `stepAt` (all 174 sites of `code`), and `stepAt_M`
(the glued MMA warp machine `M`) over `Cert.Shard0/1/2/6`, `Cert.Paths1/2`, and `Cert.Regs`,
with zero `Lemmas/Flow` imports. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Mma
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (Scan)
open Cert

noncomputable section
set_option maxRecDepth 65536

/-! ## 1. Assumption transparency & execution helpers -/

private def corePath (path : List (Nat × Instr)) : Bool :=
  path.all fun e => decide (e.1 < 6059 ∨ 7307 < e.1) && Assumptions.coreOp e.2.op

private theorem execLocalA_lt6059 {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : t.pc < 6059 ∨ 7307 < t.pc) (hop : Assumptions.coreOp op = true) :
    execLocalA Assumptions.all L g t op = execLocalA [] L g t op := by
  rw [Assumptions.execLocalA_all_eq_numeric, Assumptions.execLocalA_eq_nil _ hop]
  intro hmem
  have hlt : ∀ pc ∈ Assumptions.swExp2Sites, 6059 ≤ pc ∧ pc ≤ 7307 := by decide
  have ⟨h1, h2⟩ := hlt t.pc hmem
  omega

private theorem execInstr_all_eq_nil {L : Launch} {g : Nat} {ins : Instr} {t : TState}
    (hpc : t.pc < 6059 ∨ 7307 < t.pc) (hop : Assumptions.coreOp ins.op = true) :
    execInstr Assumptions.all L g ins t = execInstr [] L g ins t := by
  unfold execInstr
  cases t.fault with
  | some _ => rfl
  | none =>
    cases guardHolds t ins.guard with
    | error _ => rfl
    | ok b =>
      cases b with
      | false => rfl
      | true =>
        cases ins.op.isLocal with
        | false => rfl
        | true =>
          simp only []
          rw [execLocalA_lt6059 hpc hop]

private theorem execPath_all_eq_nil {L : Launch} {g : Nat} :
    ∀ {path : List (Nat × Instr)} {t : TState}, corePath path = true →
      execPath Assumptions.all L g path t = execPath [] L g path t
  | [], _, _ => rfl
  | (pc, ins) :: rest, t, h => by
    simp only [corePath, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [execPath]
    by_cases ht : t.pc = pc
    · simp only [ht, ↓reduceIte, execInstr_all_eq_nil (ht ▸ h.1.1) h.1.2]
      cases execInstr [] L g ins t with
      | none => rfl
      | some t' => exact execPath_all_eq_nil h.2
    · simp [ht]

private theorem execPath_step_selp {L : Launch} {g pc pc' d p sub : Nat} {ty : DType}
    {a b : Opnd} {rest : List (Nat × Instr)} {m : List (Nat × Value)}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {o : Option TState}
    {pick : Bool} {va vb : BitVec 64}
    (hpc : pc' = pc) (hw : ty.width = 32)
    (hr : (⟨.selp, ty, false, [some d], [a, b, .reg p]⟩ : IntInstr).rule = some .threadMove)
    (hv : (Op.int ⟨.selp, ty, false, [some d], [a, b, .reg p]⟩).varyingSregs = [])
    (hp : toRegsOver m regs p = some (.pred pick))
    (ha : readValue L g ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok (.bits 32 va))
    (hb : readValue L g ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok (.bits 32 vb))
    (hrest : execPath [] L g rest
      ⟨pc' + 1, toRegsOver (insReg d (.bits 32 (if pick then va else vb)) m) regs,
       cf, sub, acc, none⟩ = o) :
    execPath [] L g ((pc, ⟨none, .int ⟨.selp, ty, false, [some d], [a, b, .reg p]⟩⟩) :: rest)
      ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ = o := by
  subst hpc
  simp only [execPath, ↓reduceIte, execInstr, guardHolds, Op.isLocal, hv, List.isEmpty,
    execLocalA, List.findSome?, execLocalRule, execLocal_selp hr, execMove, hw, readReg, hp,
    bind, Except.bind, pure, Except.pure]
  cases pick
  · simp only [Bool.false_eq_true, ↓reduceIte, hb, Value.bytes, PTX.next, PTX.setReg,
      PTX.V5.Cert.update_toRegsOver, Option.bind] at hrest ⊢
    exact hrest
  · simp only [↓reduceIte, ha, Value.bytes, PTX.next, PTX.setReg,
      PTX.V5.Cert.update_toRegsOver, Option.bind] at hrest ⊢
    exact hrest

local macro "pcc_selp_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    apply execPath_step_selp
    (on_goal 1 => first | rfl | (simp only [Nat.reduceAdd]; rfl))
    (on_goal 1 => rfl)
    (on_goal 1 => rfl)
    (on_goal 1 => rfl)
    (on_goal 1 => try simp only [PTX.V5.Tactics.reduceToRegsOver,
      PTX.V5.Cert.toRegsOver_cons, PTX.V5.Cert.toRegsOver_nil, Nat.reduceBEq,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, $ts,*]; rfl)
    (on_goal 1 => try simp only [PTX.readValue, PTX.readBits, PTX.readReg,
      PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_cons, PTX.V5.Cert.toRegsOver_nil,
      Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure, $ts,*]; rfl)
    (on_goal 1 => try simp only [PTX.readValue, PTX.readBits, PTX.readReg,
      PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_cons, PTX.V5.Cert.toRegsOver_nil,
      Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure, $ts,*]; rfl)
    (on_goal 1 => try simp only [PTX.V5.Tactics.reduceInsReg, Nat.reduceAdd])))

local macro "pcc_mma" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try dsimp only [HAppend.hAppend, Append.append, List.append])
    (repeat (first | pcc_selp_step [$ts,*] | pcc_step [$ts,*]))
    try rfl))
local macro "pf" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| pcc_frame [$ts,*])
local macro "pp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| pcc_post [$ts,*])
local macro "ppo" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_cons,
      PTX.V5.Cert.toRegsOver_nil, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true,
      ↓reduceIte, PTX.V5.Core.truncBits_idem, PTX.compare, BitVec.ofInt_ofNat,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul,
      Nat.reduceDiv, Nat.reduceLT, Nat.reduceLeDiff, ge_iff_le, gt_iff_lt,
      Int.ofNat_inj, Int.ofNat_le, Int.ofNat_lt, $ts,*]
    try rfl))

private abbrev appT := @Step.checkCodeTable_append

private theorem nxo {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    (hf : t.fault = none) :
    execPath [] L g path (PTX.next t) =
      execPath [] L g path ⟨t.pc + 1, toRegsOver [] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf; rfl

private theorem nxs {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath [] L g path (PTX.next (setReg t r v)) =
      execPath [] L g path ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf; simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

private theorem nxs2 {L : Launch} {g r1 r2 : Nat} {v1 v2 : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath [] L g path (PTX.next (setReg (setReg t r1 v1) r2 v2)) =
      execPath [] L g path
        ⟨t.pc + 1, toRegsOver [(r2, v2), (r1, v1)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf; simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk2 : k = r2
  · subst hk2; simp [toRegsOver_cons, Function.update]
  · by_cases hk1 : k = r1
    · subst hk1; simp [toRegsOver_cons, Function.update, hk2, beq_false_of_ne hk2]
    · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk1, hk2,
        beq_false_of_ne hk1, beq_false_of_ne hk2]

/-! ## 2. O(1) semantic register anchor certificates -/

private def opDst0 : Op → Nat
  | .move m => match m.dsts with | some r :: _ => r | _ => 0
  | .int i => match i.dsts with | some r :: _ => r | _ => 0
  | .warp w => match w.dsts with | some r :: _ => r | _ => 0
  | .mem m => match m.dsts with | some r :: _ => r | _ => 0
  | _ => 0

private theorem dstRegAt_of_slice {base : Nat} {code : List Instr}
    (hslice : checkCodeSlice kernel base code) {pairs : List (Nat × Nat)}
    (hchk : pairs.all (fun p =>
      decide (base ≤ p.1) &&
      match code[p.1 - base]? with
      | some ins => opDst0 ins.op == p.2
      | none => false) = true) :
    ∀ p ∈ pairs, dstRegAt p.1 = p.2 := by
  intro ⟨pc, r⟩ hmem
  have h := List.all_eq_true.mp hchk (pc, r) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hm⟩ := h
  cases hget : code[pc - base]? with
  | none => rw [hget] at hm; cases hm
  | some ins =>
    rw [hget, beq_iff_eq] at hm
    have hc : kernel.code[pc]? = some ins :=
      shard_code hslice (by simp [shardInstr, hle, hget])
    simp only [dstRegAt, hc]
    exact hm

private def s0Regs : List (Nat × Nat) :=
  [(12, 7502), (13, 7503), (19, 7506), (25, 2535), (35, 1062), (102, 6495), (174, 1072)]

private def s1Regs : List (Nat × Nat) :=
  [(1901, 1178), (1906, 7203), (1908, 2451), (1911, 1179), (1915, 2455),
   (1917, 9624), (1919, 9625)]

private def s2Regs : List (Nat × Nat) :=
  [(1921, 9626), (1923, 9627), (1925, 9628), (1927, 9629), (1929, 9630), (1931, 9631),
   (1932, 9632), (1934, 1180), (1939, 7877), (1940, 7193), (1946, 7196), (1947, 337),
   (1959, 7139), (1963, 2465), (1967, 2468), (1971, 2471), (1975, 2474), (1979, 7197),
   (1983, 7199), (1985, 1182), (1987, 7194), (1993, 1184), (1998, 7879), (1999, 7195),
   (2000, 349), (2017, 355), (2018, 356), (2019, 357), (2020, 358), (2021, 359),
   (2024, 2486), (2027, 2489), (2030, 2492), (2033, 2495), (2036, 7197),
   (2047, 1186), (2049, 362), (2051, 1187), (2052, 7203), (2054, 7201), (2056, 2501),
   (2059, 7156), (2060, 7148), (2105, 7202), (2106, 2562), (2109, 1188), (2110, 7880),
   (2111, 7881), (2112, 2538), (2114, 2540), (2115, 7882), (2139, 1189), (2140, 2536),
   (2144, 2537), (2150, 2560), (2151, 2564), (2152, 2574), (2209, 2563), (2213, 2565),
   (2214, 2602), (2275, 2610), (2276, 2614), (2277, 2615), (2278, 2618), (2280, 7207),
   (2281, 7205), (2282, 7206), (2283, 7208), (2285, 1190), (2286, 7204), (2292, 1191),
   (2293, 2568), (2305, 2581), (2306, 2582), (2307, 2569), (2308, 2595), (2309, 2583),
   (2310, 2570), (2315, 9676), (2316, 9678), (2320, 9677), (2346, 1192), (2348, 2572),
   (2350, 1193), (2351, 2571), (2360, 2592), (2361, 2600), (2362, 2573), (2422, 2597),
   (2423, 2594), (2424, 2598), (2425, 2596), (2430, 9704), (2431, 9706), (2435, 9705),
   (2463, 2601), (2543, 1194), (2544, 2609), (2556, 2625), (2557, 2626), (2558, 2611),
   (2559, 2612), (2560, 2627), (2561, 2613), (2566, 9732), (2567, 9734), (2571, 9733),
   (2598, 2628), (2599, 2616), (2600, 2629), (2601, 2617), (2606, 9743), (2607, 9745),
   (2611, 9744), (2647, 7149), (2652, 7884), (2653, 7209), (2656, 7212), (2668, 414),
   (2669, 415), (2670, 416), (2671, 417), (2672, 418), (2675, 2642), (2678, 2645),
   (2681, 2648), (2684, 2651), (2687, 7213), (2691, 7215), (2693, 1196), (2695, 7210),
   (2701, 1198), (2706, 7886), (2707, 7211), (2708, 422), (2725, 428), (2726, 429),
   (2727, 430), (2728, 431), (2729, 432), (2732, 2663), (2735, 2666), (2738, 2669),
   (2741, 2672), (2744, 7213), (2755, 435), (2757, 1200), (2760, 2679), (2765, 2682)]

private theorem s0Regs_ok : ∀ p ∈ s0Regs, dstRegAt p.1 = p.2 :=
  dstRegAt_of_slice Shard0.shardCode_ok (by kernel_rfl)

private theorem s1Regs_ok : ∀ p ∈ s1Regs, dstRegAt p.1 = p.2 :=
  dstRegAt_of_slice Shard1.shardCode_ok (by kernel_rfl)

private theorem s2Regs_ok : ∀ p ∈ s2Regs, dstRegAt p.1 = p.2 :=
  dstRegAt_of_slice Shard2.shardCode_ok (by kernel_rfl)

private theorem dstReg_s0 {pc r : Nat} (h : (pc, r) ∈ s0Regs := by decide) : dstRegAt pc = r :=
  s0Regs_ok (pc, r) h

private theorem dstReg_s1 {pc r : Nat} (h : (pc, r) ∈ s1Regs := by decide) : dstRegAt pc = r :=
  s1Regs_ok (pc, r) h

private theorem dstReg_s2 {pc r : Nat} (h : (pc, r) ∈ s2Regs := by decide) : dstRegAt pc = r :=
  s2Regs_ok (pc, r) h

/-! ## 3. `UnrollSpec` site tables (O(1) certificates over `Shard2`) -/

private theorem chkS2 {α : Type} {sp : UnrollSpec α}
    (h : extractAt Shard2.basePc Shard2.shardCode (sp.allEntries.map Prod.fst) = sp.allEntries) :
    checkUnrollCode kernel sp :=
  checkCodeTable_of_slice_extractAt Shard2.shardCode_ok (pcs := sp.allEntries.map Prod.fst) h

private def wtPred : Fin 10 → Nat
  | 0 => 9634 | 1 => 9635 | 2 => 9652 | 3 => 9669 | 4 => 9670
  | 5 => 9681 | 6 => 9698 | 7 => 9725 | 8 => 9726 | 9 => 9737

private def wtAddr : Fin 10 → Nat
  | 0 => 2535 | 1 => 2537 | 2 => 2562 | 3 => 2568 | 4 => 2610
  | 5 => 2571 | 6 => 2615 | 7 => 2609 | 8 => 2610 | 9 => 2615

private def wtPar : Fin 10 → Nat
  | 0 => 2536 | 1 => 2536 | 2 => 2563 | 3 => 7208 | 4 => 7205
  | 5 => 2572 | 6 => 7205 | 7 => 7208 | 8 => 7205 | 9 => 7205

private def wtSiteSpec : UnrollSpec (Fin 10) :=
  ⟨fun k => [(Site.pc (.wt k),
    ⟨none, .mbarWait (wtPred k) (wtAddr k) 0 (.reg (wtPar k)) true .cta⟩)], List.finRange 10⟩

private theorem wtSiteSpec_ok : checkUnrollCode kernel wtSiteSpec := chkS2 (by kernel_rfl)

private def mwPred : Fin 4 → Nat
  | 0 => 9680 | 1 => 9708 | 2 => 9736 | 3 => 9747

private def mwAddr : Fin 4 → Nat
  | 0 => 2614 | 1 => 2618 | 2 => 2614 | 3 => 2618

private def mwSiteSpec : UnrollSpec (Fin 4) :=
  ⟨fun b => [(Site.pc (.mw b true),
    ⟨none, .mbarWait (mwPred b) (mwAddr b) 0 (.reg 7205) true .cta⟩)], List.finRange 4⟩

private theorem mwSiteSpec_ok : checkUnrollCode kernel mwSiteSpec := chkS2 (by kernel_rfl)

private def cmAddr : Fin 12 → Nat
  | 0 => 1188 | 1 => 2535 | 2 => 2535 | 3 => 1188 | 4 => 1191 | 5 => 1190
  | 6 => 1193 | 7 => 2535 | 8 => 2535 | 9 => 1194 | 10 => 6495 | 11 => 2535

private def cmOff : Fin 12 → Int
  | 0 => 0 | 1 => 88 | 2 => 56 | 3 => 0 | 4 => 56 | 5 => 0
  | 6 => 56 | 7 => 16 | 8 => 24 | 9 => 56 | 10 => 0 | 11 => 152

private def cmSiteSpec : UnrollSpec (Fin 12) :=
  ⟨fun c => [(Site.pc (.cm c), ⟨none, .tcCommit .one (cmAddr c) (cmOff c) none⟩)],
   List.finRange 12⟩

private theorem cmSiteSpec_ok : checkUnrollCode kernel cmSiteSpec := chkS2 (by kernel_rfl)

private def shDst : Fin 14 → Nat
  | 0 => 2564 | 1 => 2574 | 2 => 2602 | 3 => 2569 | 4 => 2595 | 5 => 2570 | 6 => 2600
  | 7 => 2594 | 8 => 2596 | 9 => 2611 | 10 => 2612 | 11 => 2613 | 12 => 2616 | 13 => 2617

private def shSrcReg : Fin 14 → Nat
  | 0 => 2560 | 1 => 2536 | 2 => 2565 | 3 => 2582 | 4 => 2581 | 5 => 2583 | 6 => 2592
  | 7 => 2597 | 8 => 2598 | 9 => 2626 | 10 => 2625 | 11 => 2627 | 12 => 2628 | 13 => 2629

private def shSiteSpec : UnrollSpec (Fin 14) :=
  ⟨fun k => [(Site.pc (.sh k), ⟨none, .warp ⟨.shfl .idx, some (.int .b 32), [some (shDst k)],
    [.reg (shSrcReg k), .imm 0, .imm 31], some (.imm (-1))⟩⟩)], List.finRange 14⟩

private theorem shSiteSpec_ok : checkUnrollCode kernel shSiteSpec := chkS2 (by kernel_rfl)

private def qkBase : Fin 4 → Nat
  | 0 => 9636 | 1 => 9653 | 2 => 9682 | 3 => 9709

private def pvBase : Fin 4 → Nat
  | 0 => 9671 | 1 => 9699 | 2 => 9727 | 3 => 9738

private def eqSiteSpec : UnrollSpec (Fin 4) :=
  ⟨fun b => [(Site.pc (.eq b), ⟨none, .warp ⟨.elect, none, [none, some (qkBase b)], [],
    some (.imm (-1))⟩⟩)], List.finRange 4⟩

private theorem eqSiteSpec_ok : checkUnrollCode kernel eqSiteSpec := chkS2 (by kernel_rfl)

private def epSiteSpec : UnrollSpec (Fin 4) :=
  ⟨fun b => [(Site.pc (.ep b), ⟨none, .warp ⟨.elect, none, [none, some (pvBase b)], [],
    some (.imm (-1))⟩⟩)], List.finRange 4⟩

private theorem epSiteSpec_ok : checkUnrollCode kernel epSiteSpec := chkS2 (by kernel_rfl)

private def ceDst0 : Fin 12 → Nat
  | 0 => 2561 | 1 => 2566 | 2 => 2567 | 3 => 2593 | 4 => 2599 | 5 => 2603
  | 6 => 2604 | 7 => 2607 | 8 => 2608 | 9 => 2630 | 10 => 2631 | 11 => 2632

private def cePred : Fin 12 → Nat
  | 0 => 382 | 1 => 384 | 2 => 386 | 3 => 390 | 4 => 392 | 5 => 394
  | 6 => 396 | 7 => 400 | 8 => 402 | 9 => 404 | 10 => 406 | 11 => 408

private def ceSiteSpec : UnrollSpec (Fin 12) :=
  ⟨fun c => [(Site.pc (.ce c), ⟨none, .warp ⟨.elect, none, [some (ceDst0 c), some (cePred c)], [],
    some (.imm (-1))⟩⟩)], List.finRange 12⟩

private theorem ceSiteSpec_ok : checkUnrollCode kernel ceSiteSpec := chkS2 (by kernel_rfl)

private def qkPairs : List (Fin 4 × Fin 8) :=
  (List.finRange 4).flatMap fun b => (List.finRange 8).map fun j => (b, j)

private def qkSiteSpec : UnrollSpec (Fin 4 × Fin 8) :=
  ⟨fun p => let r := qkBase p.1
    [(Site.pc (.qk p.1 p.2), ⟨some (r, false), .tcMma (.dense .one false .f16 (r + 2)
      (.smem (.reg (9624 + p.2.val))) (.reg (r + 8 + p.2.val)) (.reg 9632)
      (List.replicate 4 (.imm 0)) (.imm (if p.2.val = 0 then 0 else 1)))⟩)], qkPairs⟩

private theorem qkSiteSpec_ok : checkUnrollCode kernel qkSiteSpec := chkS2 (by kernel_rfl)

private def pvSiteSpec : UnrollSpec (Fin 4 × Fin 8) :=
  ⟨fun p => let r := pvBase p.1
    [(Site.pc (.pv p.1 p.2), ⟨some (r, false), .tcMma (.dense .one false .f16 (r + 3)
      (.tmem (r + 4) (8 * p.2.val)) (.reg (r + 8)) (.reg (r + 2))
      (List.replicate 4 (.imm 0))
      (if p.2.val = 0 then .reg (r + 1) else .imm 1))⟩)], qkPairs⟩

private theorem pvSiteSpec_ok : checkUnrollCode kernel pvSiteSpec := chkS2 (by kernel_rfl)

private theorem code_qk_site (b : Fin 4) (j : Fin 8) :
    kernel.code[Site.pc (.qk b j)]? = some ⟨some (qkBase b, false), .tcMma (.dense .one false .f16
      (qkBase b + 2) (.smem (.reg (9624 + j.val))) (.reg (qkBase b + 8 + j.val)) (.reg 9632)
      (List.replicate 4 (.imm 0)) (.imm (if j.val = 0 then 0 else 1)))⟩ :=
  unroll_code qkSiteSpec_ok (r := (b, j)) (List.mem_flatMap.mpr
    ⟨b, List.mem_finRange b, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
    (List.mem_singleton.mpr rfl)

private theorem code_pv_site (b : Fin 4) (j : Fin 8) :
    kernel.code[Site.pc (.pv b j)]? = some ⟨some (pvBase b, false), .tcMma (.dense .one false .f16
      (pvBase b + 3) (.tmem (pvBase b + 4) (8 * j.val)) (.reg (pvBase b + 8)) (.reg (pvBase b + 2))
      (List.replicate 4 (.imm 0)) (if j.val = 0 then .reg (pvBase b + 1) else .imm 1))⟩ :=
  unroll_code pvSiteSpec_ok (r := (b, j)) (List.mem_flatMap.mpr
    ⟨b, List.mem_finRange b, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
    (List.mem_singleton.mpr rfl)

/-! ## 4. Event-shape firing helpers & `shape` theorem (`Ev`) -/

private theorem fires_wait_ev {L : Launch} {g pc p base par : Nat} {off : Int} {acq : Bool}
    {sc : MbarScope} {t : TState} {e : Event} {o : Option TState} {x q : BitVec 64}
    (hA : Assumptions.all.any (·.clusterScopeMbar t.pc) = false)
    (hb : t.regs base = some (.bits 32 x)) (hq : t.regs par = some (.bits 32 q))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarWait p base off (.reg par) acq sc))
      e o) :
    (∃ ok, e.kind = .wait (smLoc L g x off) ((truncBits 32 q).toNat % 2) ok acq sc) ∨
      ∃ f, e.kind = .ub f := by
  simp only [eventTmpl, widenMbarScope, hA, Bool.false_eq_true, ↓reduceIte, tmaTmpl, mbarLoc,
    effAddr, sharedEffAddr, readReg, hb, hq, readBits, bind, Except.bind, pure, Except.pure,
    ofExec] at hf
  split_ifs at hf with hal
  · obtain ⟨ok, rfl, -⟩ := hf; exact .inl ⟨ok, rfl⟩
  · simp only [throw, throwThe, MonadExceptOf.throw, Fires] at hf
    exact .inr ⟨_, congrArg Event.kind hf.1⟩

private theorem fires_commit_ev {L : Launch} {g pc base : Nat} {off : Int}
    {t : TState} {e : Event} {o : Option TState} {x : BitVec 64}
    (hb : t.regs base = some (.bits 32 x))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcCommit .one base off none)) e o) :
    (∃ s, e.kind = .tc (.commit s) ∧ s.mbar = smLoc L g x off ∧ s.group = .one) ∨
      ∃ f, e.kind = .ub f := by
  simp only [eventTmpl, tcCommitTmpl, ofExec, bind, Except.bind, pure, Except.pure] at hf
  by_cases hg : g < L.threads
  · simp only [hg, ↓reduceIte] at hf
    simp only [mbarClusterLoc, sharedEffAddr, readBits, readReg, hb,
      bind, Except.bind, pure, Except.pure] at hf
    split_ifs at hf with hal
    · cases hr : TcCommit.resolve L .one (g / L.block)
          ⟨.shared, g / L.block, (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat⟩
          (BitVec.ofNat 16 (2 ^ L.rankOfCta (g / L.block))) with
      | none =>
        simp only [hr, throw, throwThe, MonadExceptOf.throw, Fires] at hf
        exact .inr ⟨_, congrArg Event.kind hf.1⟩
      | some s =>
        simp only [hr, Fires] at hf
        have hm : s.mbar = smLoc L g x off ∧ s.group = .one := by
          unfold TcCommit.resolve at hr
          split_ifs at hr
          simp at hr; obtain rfl := hr; exact ⟨rfl, rfl⟩
        exact .inl ⟨s, congrArg Event.kind hf.1, hm.1, hm.2⟩
    · simp only [throw, throwThe, MonadExceptOf.throw, Fires] at hf
      exact .inr ⟨_, congrArg Event.kind hf.1⟩
  · simp only [hg, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    exact .inr ⟨_, congrArg Event.kind hf.1⟩

private theorem fires_elect_ev {L : Launch} {g pc : Nat} {dst : Option Nat} {pr : Nat}
    {t : TState} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.elect, none, [dst, some pr], [], some (.imm (-1))⟩)) e o) :
    (∃ inst ld, e.pc = pc ∧ e.kind = .elect (2 ^ 32 - 1) inst ld) ∨ ∃ f, e.kind = .ub f := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  simp only [eventTmpl, warpTmpl, WarpInstr.rule, electTmpl, hm] at hf
  split_ifs at hf with hmem
  · simp only [Fires] at hf
    obtain ⟨inst, ld, rfl, -⟩ := hf; exact .inl ⟨inst, ld, rfl, rfl⟩
  · simp only [Fires] at hf
    exact .inr ⟨_, congrArg Event.kind hf.1⟩

private theorem fires_tcMma_ev {L : Launch} {g pc : Nat} {m : TcMmaInstr}
    {t : TState} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcMma m)) e o) :
    (∃ a s acc ms, e.kind = .tc (.mma a s acc ms)) ∨ ∃ f, e.kind = .ub f := by
  have hcls := fires_eventClass hf
  change EventInClass .tcMma e.kind at hcls
  cases hk : e.kind <;> rw [hk] at hcls
  case ub f => exact .inr ⟨f, rfl⟩
  case tc k =>
    cases k with
    | mma a s acc ms => exact .inl ⟨a, s, acc, ms, rfl⟩
    | _ => simp [EventInClass] at hcls
  all_goals simp [EventInClass] at hcls

private theorem fires_load_global32_ev {L : Launch} {g pc dst base : Nat} {off : Int}
    {t : TState} {e : Event} {o : Option TState} {x : BitVec 64}
    (hsub : t.sub = 0) (hb : t.regs base = some (.bits 64 x))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem ⟨.load, some .global, .weak, none,
      .int .b 32, 1, .same, false, false, ⟨none, none, none, none, none⟩,
      ⟨.reg base 64, off⟩, [some dst], [], false⟩)) e o) :
    (∃ bs, e.kind = .rd (wordAcc (truncBits 64 x + BitVec.ofInt 64 off).toNat) bs) ∨
      ∃ f, e.kind = .ub f := by
  change Fires pc (loadTmpl Assumptions.all L g t .global false 32 [dst] base off) e o at hf
  simp only [loadTmpl, effAddr, readBits, readReg, hb, elemAcc, hsub,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    List.length_cons, List.length_nil, Loc.at, Nat.mul_zero, Nat.add_zero,
    Nat.reduceDiv, Nat.zero_add, Nat.mul_one, show (4 = 0) = False from by decide,
    false_or] at hf
  split_ifs at hf with hmis
  · simp only [throw, throwThe, MonadExceptOf.throw, Fires] at hf
    exact .inr ⟨_, congrArg Event.kind hf.1⟩
  · simp only [Fires] at hf
    obtain ⟨bs, -, rfl, -⟩ := hf; exact .inl ⟨bs, rfl⟩

private theorem fires_load_shared32_ev {L : Launch} {g pc dst base : Nat} {off : Int}
    {t : TState} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem ⟨.load, some (.shared .cta), .weak, none,
      .int .b 32, 1, .same, false, false, ⟨none, none, none, none, none⟩,
      ⟨.reg base 32, off⟩, [some dst], [], false⟩)) e o) :
    (∃ a bs, e.kind = .rd a bs) ∨ ∃ f, e.kind = .ub f := by
  change Fires pc (loadTmpl Assumptions.all L g t .shared false 32 [dst] base off) e o at hf
  simp only [loadTmpl, Bool.false_eq_true, ↓reduceIte] at hf
  cases h : (do let loc ← effAddr L g t .shared base off
                elemAcc loc (32 / 8) [dst].length t.sub) with
  | error f => simp only [h, Fires] at hf; exact .inr ⟨f, congrArg Event.kind hf.1⟩
  | ok a => simp only [h, Fires] at hf; obtain ⟨bs, -, rfl, -⟩ := hf; exact .inl ⟨a, bs, rfl⟩

private theorem fires_bar_ev {L : Launch} {g pc : Nat} {t : TState} {e : Event} {o : Option TState}
    (hblk : L.block = 512)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.barSyncN (.imm 2) (.imm 416) true)) e o) :
    e.kind = .bar 2 (some 416) .sync := by
  have h1 : readBits L g t 32 (.imm 2) = .ok (BitVec.ofNat 64 2) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have h2 : readBits L g t 32 (.imm 416) = .ok (BitVec.ofNat 64 416) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  simp only [eventTmpl, barTmpl, h1, h2, hblk, BitVec.toNat_ofNat, Fires] at hf
  exact congrArg Event.kind hf.1

private theorem fires_shfl_ev {L : Launch} {g pc dst src : Nat} {mode : ShflMode}
    {delta clamp : Opnd} {dv cv : BitVec 64} {x : BitVec 64}
    {t : TState} {e : Event} {o : Option TState}
    (hblk : L.block % 32 = 0) (hs : t.regs src = some (.bits 32 x))
    (hd : readBits L g t 32 delta = .ok dv) (hc : readBits L g t 32 clamp = .ok cv)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.warp ⟨.shfl mode, some (.int .b 32),
      [some dst], [.reg src, delta, clamp], some (.imm (-1))⟩)) e o) :
    ∃ recv ok, e.kind = .shfl mode (.bits 32 x) dv.toNat cv.toNat recv ok := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hva : readValue L g t 32 (.reg src) = .ok (.bits 32 x) := by
    simp [readValue, readReg, hs, pure, Except.pure]
  let ins : Instr := ⟨none, .warp ⟨.shfl mode, some (.int .b 32), [some dst],
    [.reg src, delta, clamp], some (.imm (-1))⟩⟩
  have hcode : ({ name := "", params := [], code := [ins] } : Kernel).code[0]? = some ins := rfl
  rw [tmpl_shfl (p := none) hcode hcode hm (by decide) hblk hva rfl hd hc] at hf
  obtain ⟨recv, ok, he, -⟩ := hf; exact ⟨recv, ok, by rw [he]⟩

private theorem no_cluster_mbar (pc : Nat) :
    Assumptions.all.any (·.clusterScopeMbar pc) = false := rfl

private theorem startRegs_val {p : Params} {L : Launch} {g : Nat} {t : TState}
    (h : StartRegs p L g t) :
    t.regs 1062 = some (b32 12) ∧ t.regs 1072 = some (.bits 32 (ctaW L g)) ∧
    t.regs 1178 = some (b32 (L.sharedBase + 68608)) ∧ t.regs 2535 = some (b32 L.sharedBase) ∧
    t.regs 6495 = some (b32 (L.sharedBase + 144)) ∧ t.regs 7502 = some (b64 p.cuQBase) ∧
    t.regs 7506 = some (b64 p.cuQBase) ∧ t.regs 7503 = some (b64 p.usedKBase) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [dstReg_s0 (pc := 35) (r := 1062)] at h1
  rw [dstReg_s0 (pc := 174) (r := 1072)] at h2
  rw [dstReg_s1 (pc := 1901) (r := 1178)] at h3
  rw [dstReg_s0 (pc := 25) (r := 2535)] at h4
  rw [dstReg_s0 (pc := 102) (r := 6495)] at h5
  rw [dstReg_s0 (pc := 12) (r := 7502)] at h6
  rw [dstReg_s0 (pc := 19) (r := 7506)] at h7
  rw [dstReg_s0 (pc := 13) (r := 7503)] at h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Event-shape theorem (`Ev`)** for all 174 sites of the MMA warp. -/
theorem shape {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev p L g d e := by
  have hblk32 : L.block % 32 = 0 := by rw [hp.block]
  have hblk512 : L.block = 512 := hp.block
  obtain ⟨hpc, hflt, hsub, hacc, hst, hreg⟩ := hat
  have hS := startRegs_val hst
  obtain ⟨site, v⟩ := d
  cases site with
  | bar1 =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard1.code_bar_1)
    exact fires_bar_ev hblk512 hf
  | ldAlloc =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard1.code_load_34)
    exact fires_load_shared32_ev hf
  | bcast =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard1.code_shfl_227)
    have h2455 := hreg.2.2; rw [dstReg_s1 (pc := 1915) (r := 2455)] at h2455
    exact fires_shfl_ev hblk32 h2455 (readBits_imm (n := 0) (by decide))
      (readBits_imm (n := 31) (by decide)) hf
  | word k =>
    cases k with
    | first =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_35)
      have ha := hreg.2.2; rw [dstReg_s2 (pc := 1939) (r := 7877)] at ha
      exact fires_load_global32_ev hsub ha hf
    | loop =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_36)
      have ha := hreg.2.2.2.2.2.2.2.2; rw [dstReg_s2 (pc := 1998) (r := 7879)] at ha
      exact fires_load_global32_ev hsub ha hf
    | second =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_40)
      have ha := hreg.2.2.2.2; rw [dstReg_s2 (pc := 2652) (r := 7884)] at ha
      exact fires_load_global32_ev hsub ha hf
    | loop2 =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_41)
      have ha := hreg.2.2.2.2.2.2.2.2; rw [dstReg_s2 (pc := 2706) (r := 7886)] at ha
      exact fires_load_global32_ev hsub ha hf
  | down k =>
    cases k with
    | first =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_228)
      have hw := hreg.2.2; rw [dstReg_s2 (pc := 1940) (r := 7193)] at hw
      exact fires_shfl_ev hblk32 hw (readBits_imm (n := 1) (by decide))
        (readBits_imm (n := 31) (by decide)) hf
    | loop =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_235)
      have hw := hreg.2.2.2.2.2.2.2.2.1; rw [dstReg_s2 (pc := 1999) (r := 7195)] at hw
      exact fires_shfl_ev hblk32 hw (readBits_imm (n := 1) (by decide))
        (readBits_imm (n := 31) (by decide)) hf
    | second =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_258)
      have hw := hreg.2.2.2.2; rw [dstReg_s2 (pc := 2653) (r := 7209)] at hw
      exact fires_shfl_ev hblk32 hw (readBits_imm (n := 1) (by decide))
        (readBits_imm (n := 31) (by decide)) hf
    | loop2 =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_265)
      have hw := hreg.2.2.2.2.2.2.2.2.1; rw [dstReg_s2 (pc := 2707) (r := 7211)] at hw
      exact fires_shfl_ev hblk32 hw (readBits_imm (n := 1) (by decide))
        (readBits_imm (n := 31) (by decide)) hf
  | up k j =>
    cases k with
    | first =>
      obtain ⟨-, -, -, htl, hp1, hp2, hp3, hp4, -⟩ := hreg.2
      fin_cases j
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_229)
        rw [dstReg_s2 (pc := 1946) (r := 7196)] at htl
        exact fires_shfl_ev hblk32 htl (readBits_imm (n := 1) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_230)
        have h := hp1 rfl; rw [dstReg_s2 (pc := 1963) (r := 2465)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 2) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_231)
        have h := hp2 rfl; rw [dstReg_s2 (pc := 1967) (r := 2468)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 4) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_232)
        have h := hp3 rfl; rw [dstReg_s2 (pc := 1971) (r := 2471)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 8) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_233)
        have h := hp4 rfl; rw [dstReg_s2 (pc := 1975) (r := 2474)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 16) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
    | loop =>
      obtain ⟨htl, -, hp1, hp2, hp3, hp4, -⟩ := hreg.2.2.2.2.2.2.2.2
      fin_cases j
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_236)
        rw [dstReg_s2 (pc := 1946) (r := 7196)] at htl
        exact fires_shfl_ev hblk32 htl (readBits_imm (n := 1) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_237)
        have h := hp1 rfl; rw [dstReg_s2 (pc := 2024) (r := 2486)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 2) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_238)
        have h := hp2 rfl; rw [dstReg_s2 (pc := 2027) (r := 2489)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 4) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_239)
        have h := hp3 rfl; rw [dstReg_s2 (pc := 2030) (r := 2492)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 8) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_240)
        have h := hp4 rfl; rw [dstReg_s2 (pc := 2033) (r := 2495)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 16) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
    | second =>
      obtain ⟨htl, -, hp1, hp2, hp3, hp4, -⟩ := hreg.2.2.2.2
      fin_cases j
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_259)
        rw [dstReg_s2 (pc := 2656) (r := 7212)] at htl
        exact fires_shfl_ev hblk32 htl (readBits_imm (n := 1) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_260)
        have h := hp1 rfl; rw [dstReg_s2 (pc := 2675) (r := 2642)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 2) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_261)
        have h := hp2 rfl; rw [dstReg_s2 (pc := 2678) (r := 2645)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 4) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_262)
        have h := hp3 rfl; rw [dstReg_s2 (pc := 2681) (r := 2648)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 8) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_263)
        have h := hp4 rfl; rw [dstReg_s2 (pc := 2684) (r := 2651)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 16) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
    | loop2 =>
      obtain ⟨htl, -, hp1, hp2, hp3, hp4, -⟩ := hreg.2.2.2.2.2.2.2.2
      fin_cases j
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_266)
        rw [dstReg_s2 (pc := 2656) (r := 7212)] at htl
        exact fires_shfl_ev hblk32 htl (readBits_imm (n := 1) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_267)
        have h := hp1 rfl; rw [dstReg_s2 (pc := 2732) (r := 2663)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 2) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_268)
        have h := hp2 rfl; rw [dstReg_s2 (pc := 2735) (r := 2666)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 4) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_269)
        have h := hp3 rfl; rw [dstReg_s2 (pc := 2738) (r := 2669)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 8) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
      · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_270)
        have h := hp4 rfl; rw [dstReg_s2 (pc := 2741) (r := 2672)] at h
        exact fires_shfl_ev hblk32 h (readBits_imm (n := 16) (by decide))
          (readBits_imm (n := 0) (by decide)) hf
  | total k =>
    cases k with
    | first =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_234)
      have h := hreg.2.2.2.2.2; rw [dstReg_s2 (pc := 1979) (r := 7197)] at h
      exact fires_shfl_ev hblk32 h (readBits_imm (n := 31) (by decide))
        (readBits_imm (n := 31) (by decide)) hf
    | loop =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_241)
      have h := hreg.2.2.2.2.2.2.2.2.2; rw [dstReg_s2 (pc := 2036) (r := 7197)] at h
      exact fires_shfl_ev hblk32 h (readBits_imm (n := 31) (by decide))
        (readBits_imm (n := 31) (by decide)) hf
    | second =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_264)
      have h := hreg.2.2.2.2.2; rw [dstReg_s2 (pc := 2687) (r := 7213)] at h
      exact fires_shfl_ev hblk32 h (readBits_imm (n := 31) (by decide))
        (readBits_imm (n := 31) (by decide)) hf
    | loop2 =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_271)
      have h := hreg.2.2.2.2.2.2.2.2.2; rw [dstReg_s2 (pc := 2744) (r := 7213)] at h
      exact fires_shfl_ev hblk32 h (readBits_imm (n := 31) (by decide))
        (readBits_imm (n := 31) (by decide)) hf
  | vote late =>
    have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
      pcc_close [readBits, truncBits, pure, Except.pure]
    cases late with
    | false =>
      have hpr := hreg.2.2.2.2.2.2.2; rw [dstReg_s2 (pc := 2049) (r := 362)] at hpr
      obtain ⟨b, he, -⟩ := site_vote hc Shard2.code_vote_2 hm (by decide) hblk32 hpr hf
      exact ⟨b, by simp [he]⟩
    | true =>
      have hpr := hreg.2.2.2; rw [dstReg_s2 (pc := 2755) (r := 435)] at hpr
      obtain ⟨b, he, -⟩ := site_vote hc Shard2.code_vote_3 hm (by decide) hblk32 hpr hf
      exact ⟨b, by simp [he]⟩
  | pre late =>
    cases late with
    | false =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_242)
      have hs := hreg.2.2.2.2.2.1; rw [dstReg_s2 (pc := 1979) (r := 7197)] at hs
      have hd := hreg.2.2.2.2.2.2.2.1; rw [dstReg_s2 (pc := 2056) (r := 2501)] at hd
      exact fires_shfl_ev hblk32 hs
        (by simp [readBits, readReg, hd, bind, Except.bind, pure, Except.pure])
        (readBits_imm (n := 31) (by decide)) hf
    | true =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_272)
      have hs := hreg.2.2.1; rw [dstReg_s2 (pc := 2687) (r := 7213)] at hs
      have hd := hreg.2.2.2.2; rw [dstReg_s2 (pc := 2760) (r := 2679)] at hd
      exact fires_shfl_ev hblk32 hs
        (by simp [readBits, readReg, hd, bind, Except.bind, pure, Except.pure])
        (readBits_imm (n := 31) (by decide)) hf
  | tiles late =>
    cases late with
    | false =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_243)
      have hs := hreg.2.2.2.2.1; rw [dstReg_s2 (pc := 1946) (r := 7196)] at hs
      have hd := hreg.2.2.2.2.2.2.1; rw [dstReg_s2 (pc := 2051) (r := 1187)] at hd
      exact fires_shfl_ev hblk32 hs
        (by simp [readBits, readReg, hd, bind, Except.bind, pure, Except.pure])
        (readBits_imm (n := 31) (by decide)) hf
    | true =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_273)
      dsimp only [SiteRegs, Select2Regs] at hreg
      have hs := hreg.2.1; rw [dstReg_s2 (pc := 2656) (r := 7212)] at hs
      have hd := hreg.2.2.2; rw [dstReg_s2 (pc := 2757) (r := 1200)] at hd
      exact fires_shfl_ev hblk32 hs
        (by simp [readBits, readReg, hd, bind, Except.bind, pure, Except.pure])
        (readBits_imm (n := 31) (by decide)) hf
  | q0 =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_37)
    have ha := hreg.2.2.2.2.2.2.2; rw [dstReg_s2 (pc := 2111) (r := 7881)] at ha
    exact fires_load_global32_ev hsub ha hf
  | q1 =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_38)
    have ha := hreg.2.2.2.2.2.2.2.1; rw [dstReg_s2 (pc := 2111) (r := 7881)] at ha
    exact fires_load_global32_ev hsub ha hf
  | uk =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_39)
    have ha := hreg.2.2.2.2.2.2.2; rw [dstReg_s2 (pc := 2115) (r := 7882)] at ha
    exact fires_load_global32_ev hsub ha hf
  | wt k =>
    have hcode := unroll_code wtSiteSpec_ok (List.mem_finRange k) (List.mem_singleton.mpr rfl)
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    fin_cases k <;> dsimp only [Ev, wtAddr, wtPar, wtOp, Fin.reduceFinMk] at hf ⊢
    · exact fires_wait_ev (no_cluster_mbar _) hS.2.2.2.1
        (by rw [← dstReg_s2 (pc := 2140) (r := 2536)]; exact hreg.2.2) hf
    · exact fires_wait_ev (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2144) (r := 2537)]; exact hreg.2.2.2)
        (by rw [← dstReg_s2 (pc := 2140) (r := 2536)]; exact hreg.2.2.1) hf
    · exact fires_wait_ev (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2106) (r := 2562)]; exact hreg.2.1.2.2.2.2)
        (by rw [← dstReg_s2 (pc := 2209) (r := 2563)]; exact hreg.2.2.2.2) hf
    · exact fires_wait_ev (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2293) (r := 2568)]; exact hreg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2283) (r := 7208)]; exact hreg.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hf
    · exact fires_wait_ev (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2275) (r := 2610)]; exact hreg.2.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.2.2.2.2.2.2.2.2.2.1) hf
    · exact fires_wait_ev (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2351) (r := 2571)]; exact hreg.2.2.2.2.2.2)
        (by rw [← dstReg_s2 (pc := 2348) (r := 2572)]; exact hreg.2.2.2.2.1) hf
    · exact fires_wait_ev (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2277) (r := 2615)]; exact hreg.2.1.2.2.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.1.2.2.2.2.2.2.2.2.2.1) hf
    · exact fires_wait_ev (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2544) (r := 2609)]; exact hreg.2.2.2)
        (by rw [← dstReg_s2 (pc := 2283) (r := 7208)]; exact hreg.2.1.2.2.2.2.2.2.2.2.2) hf
    · exact fires_wait_ev (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2275) (r := 2610)]; exact hreg.2.1.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.1.2.2.2.2.2.2.1) hf
    · exact fires_wait_ev (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2277) (r := 2615)]; exact hreg.2.1.2.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.1.2.2.2.2.2.2.1) hf
  | mw b ld =>
    have hcode := unroll_code mwSiteSpec_ok (List.mem_finRange b) (List.mem_singleton.mpr rfl)
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    fin_cases b <;> dsimp only [Ev, mwAddr, mwOp, Fin.reduceFinMk] at hf ⊢
    · exact fires_wait_ev (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2276) (r := 2614)]; exact hreg.2.1.2.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.1.2.2.2.2.2.2.2.2.2.1) hf
    · exact fires_wait_ev (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2278) (r := 2618)]; exact hreg.2.1.2.2.2.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.1.2.2.2.2.2.2.2.2.2.1) hf
    · exact fires_wait_ev (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2276) (r := 2614)]; exact hreg.2.1.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.1.2.2.2.2.2.2.1) hf
    · exact fires_wait_ev (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2278) (r := 2618)]; exact hreg.2.1.2.2.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.1.2.2.2.2.2.2.1) hf
  | cm c =>
    have hcode := unroll_code cmSiteSpec_ok (List.mem_finRange c) (List.mem_singleton.mpr rfl)
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    fin_cases c <;> dsimp only [Ev, cmAddr, cmOff, cmOp, Fin.reduceFinMk] at hf ⊢
    · exact fires_commit_ev
        (by rw [← dstReg_s2 (pc := 2109) (r := 1188)]; exact hreg.2.1.2.2.1) hf
    · exact fires_commit_ev hS.2.2.2.1 hf
    · exact fires_commit_ev hS.2.2.2.1 hf
    · exact fires_commit_ev
        (by rw [← dstReg_s2 (pc := 2109) (r := 1188)]; exact hreg.2.1.2.2.1) hf
    · exact fires_commit_ev
        (by rw [← dstReg_s2 (pc := 2292) (r :=
          1191)]; exact hreg.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hf
    · exact fires_commit_ev
        (by rw [← dstReg_s2 (pc := 2285) (r := 1190)]; exact hreg.2.1.2.2.2.2.2.2.2.1) hf
    · exact fires_commit_ev
        (by rw [← dstReg_s2 (pc := 2350) (r := 1193)]; exact hreg.2.2.2.2) hf
    · exact fires_commit_ev hS.2.2.2.1 hf
    · exact fires_commit_ev hS.2.2.2.1 hf
    · exact fires_commit_ev
        (by rw [← dstReg_s2 (pc := 2543) (r := 1194)]; exact hreg.2.2) hf
    · exact fires_commit_ev hS.2.2.2.2.1 hf
    · exact fires_commit_ev hS.2.2.2.1 hf
  | sh k =>
    have hcode := unroll_code shSiteSpec_ok (List.mem_finRange k) (List.mem_singleton.mpr rfl)
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    have h0 := readBits_imm (L := L) (g := g) (t := t) (n := 0) (by decide)
    have h31 := readBits_imm (L := L) (g := g) (t := t) (n := 31) (by decide)
    fin_cases k <;> dsimp only [Ev, shSrcReg, shSrc, Fin.reduceFinMk] at hf ⊢
    · exact fires_shfl_ev hblk32
        (by rw [← dstReg_s2 (pc := 2150) (r := 2560)]; exact hreg.2.2.2) h0 h31 hf
    · exact fires_shfl_ev hblk32
        (by rw [← dstReg_s2 (pc := 2140) (r := 2536)]; exact hreg.2.2.1) h0 h31 hf
    · exact fires_shfl_ev hblk32
        (by rw [← dstReg_s2 (pc := 2213) (r := 2565)]; exact hreg.2.2.2.2.2) h0 h31 hf
    · exact fires_shfl_ev hblk32
        (by rw [← dstReg_s2 (pc := 2306) (r := 2582)]; exact hreg.2.2.1) h0 h31 hf
    · exact fires_shfl_ev hblk32
        (by rw [← dstReg_s2 (pc := 2305) (r := 2581)]; exact hreg.2.2.1) h0 h31 hf
    · exact fires_shfl_ev hblk32
        (by rw [← dstReg_s2 (pc := 2309) (r := 2583)]; exact hreg.2.2.2.2) h0 h31 hf
    · exact fires_shfl_ev hblk32
        (by rw [← dstReg_s2 (pc := 2360) (r := 2592)]; exact hreg.2.2.2.2.2.2) h0 h31 hf
    · exact fires_shfl_ev hblk32
        (by rw [← dstReg_s2 (pc := 2422) (r := 2597)]; exact hreg.2.2.2.2.2.2.2) h0 h31 hf
    · exact fires_shfl_ev hblk32
        (by rw [← dstReg_s2 (pc := 2424) (r := 2598)]; exact hreg.2.2.2.2.2.2.2.2) h0 h31 hf
    · exact fires_shfl_ev hblk32
        (by rw [← dstReg_s2 (pc := 2557) (r := 2626)]; exact hreg.2.2.2.1) h0 h31 hf
    · exact fires_shfl_ev hblk32
        (by rw [← dstReg_s2 (pc := 2556) (r := 2625)]; exact hreg.2.2.2.1) h0 h31 hf
    · exact fires_shfl_ev hblk32
        (by rw [← dstReg_s2 (pc := 2560) (r := 2627)]; exact hreg.2.2.2.2.2) h0 h31 hf
    · exact fires_shfl_ev hblk32
        (by rw [← dstReg_s2 (pc := 2598) (r := 2628)]; exact hreg.2.2.2.2) h0 h31 hf
    · exact fires_shfl_ev hblk32
        (by rw [← dstReg_s2 (pc := 2600) (r := 2629)]; exact hreg.2.2.2.2.2) h0 h31 hf
  | eq b =>
    have hcode := unroll_code eqSiteSpec_ok (List.mem_finRange b) (List.mem_singleton.mpr rfl)
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    exact fires_elect_ev hf
  | ep b =>
    have hcode := unroll_code epSiteSpec_ok (List.mem_finRange b) (List.mem_singleton.mpr rfl)
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    exact fires_elect_ev hf
  | ce c =>
    have hcode := unroll_code ceSiteSpec_ok (List.mem_finRange c) (List.mem_singleton.mpr rfl)
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    exact fires_elect_ev hf
  | qk b j =>
    obtain rfl := Option.some.inj (hc.symm.trans (code_qk_site b j))
    exact fires_tcMma_ev hf
  | pv b j =>
    obtain rfl := Option.some.inj (hc.symm.trans (code_pv_site b j))
    exact fires_tcMma_ev hf
  | relinq l =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_tc_13)
    obtain ⟨he, -⟩ := site_tc_relinquish hc Shard2.code_tc_13 hblk32 hf
    exact .inl ⟨none, .relinquish, by rw [he]⟩
  | bar2 l =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bar_2)
    exact fires_bar_ev hblk512 hf
  | dealloc l =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_tc_14)
    cases ha : readBits L g t 32 (.reg 1179) with
    | error f =>
      simp only [Shard2.instr_tc_14, eventTmpl, tcTmpl, hblk32, ha, ↓reduceIte, ofExec, bind,
        Except.bind, Fires] at hf
      exact .inr ⟨f, congrArg Event.kind hf.1⟩
    | ok a =>
      have h512 : readBits L g t 32 (.reg 2682) = .ok (i32 512) := by
        have h2 := hreg.2; rw [dstReg_s2 (pc := 2765) (r := 2682)] at h2
        simp [readBits, readReg, h2, i32, truncBits, bind, Except.bind, pure, Except.pure]
      obtain ⟨he, -⟩ := site_tc_dealloc hc Shard2.code_tc_14 hblk32 ha h512 (by decide) hf
      exact .inl ⟨none, .dealloc a.toNat (i32 512).toNat, by rw [he]⟩
  | exit l =>
    obtain ⟨he, -⟩ := site_ret hc Shard6.code_exit_0 hf
    simp [Ev, he]

/-! ## 5. Startup machine `S` (`set`, `alloc`, `wr`) and `handoff` -/

private theorem startRegs_frame {p : Params} {L : Launch} {g : Nat} {t t' : TState}
    (h : StartRegs p L g t)
    (heq : ∀ r ∈ ([1062, 1072, 1178, 2535, 6495, 7502, 7506, 7503] : List Nat),
      t'.regs r = t.regs r) : StartRegs p L g t' := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := startRegs_val h
  unfold StartRegs
  rw [dstReg_s0 (pc := 35) (r := 1062), dstReg_s0 (pc := 174) (r := 1072),
    dstReg_s1 (pc := 1901) (r := 1178), dstReg_s0 (pc := 25) (r := 2535),
    dstReg_s0 (pc := 102) (r := 6495), dstReg_s0 (pc := 12) (r := 7502),
    dstReg_s0 (pc := 19) (r := 7506), dstReg_s0 (pc := 13) (r := 7503)]
  exact ⟨(heq _ (by simp)).trans h1, (heq _ (by simp)).trans h2,
    (heq _ (by simp)).trans h3, (heq _ (by simp)).trans h4,
    (heq _ (by simp)).trans h5, (heq _ (by simp)).trans h6,
    (heq _ (by simp)).trans h7, (heq _ (by simp)).trans h8⟩

private theorem startRegs_over {p : Params} {L : Launch} {g pc pc' sub : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : StartRegs p L g ⟨pc, regs, cf, sub, acc, none⟩)
    (hf : ([1062, 1072, 1178, 2535, 6495, 7502, 7506, 7503] : List Nat).all
      (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide) :
    StartRegs p L g ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ :=
  startRegs_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)

/-- A strict step obligation of `C` at `d`: `StepAt` with the successor at a concrete state. -/
private structure SAt {L : Launch} {g : Nat} (C : SiteMachine .deferred kernel Assumptions.all L g)
    (d : C.D) : Prop where
  site : C.inv d → ∃ ins, kernel.code[C.pc d]? = some ins ∧ ins.op.isLocal = false ∧
    C.guardOk d ins.guard
  step : ∀ {t e u} ins, C.AtD d t → C.inv d → kernel.code[C.pc d]? = some ins →
    Fires (C.pc d) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
    (C.next d e = some none ∨
      ∃ d' t', C.next d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ C.AtD d' t' ∧ C.inv d') ∨
    (C.next d e = none ∧ UbEnd kernel Assumptions.all L g u)

private theorem SAt.stepAt {L : Launch} {g : Nat}
    {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D} (h : SAt C d) :
    C.StepAt d where
  site := h.site
  step := fun ins ha hi hc hf => by
    rcases h.step ins ha hi hc hf with (hn | ⟨d', t', hn, hl, ha', hi'⟩) | hd
    · exact .inl (.inl hn)
    · exact .inl (.inr ⟨d', t', hn, hl, .inl ⟨ha', hi'⟩⟩)
    · exact .inr hd

private theorem SAt.stepFor {L : Launch} {g : Nat}
    {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D} (h : SAt C d) (e : Event) :
    C.StepFor d e :=
  fun ins ha hi hc hf => h.step ins ha hi hc hf
/-- (strict) Every non-exit state of `S` (`set`, `alloc`, `wr`) satisfies its step obligation. -/
private theorem stepAtS_S {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (d : Start)
    (hx : d.exit = none) : SAt (S p L g) d := by
  have hblk32 : L.block % 32 = 0 := by rw [hp.block]
  have hsh := hp.shared
  cases d with
  | set =>
    refine ⟨fun _ => ⟨_, Shard1.code_setMaxReg_1, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hbat, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard1.code_setMaxReg_1)
    simp only [eventTmpl, Fires] at hf
    obtain ⟨_, rfl, hu⟩ := hf
    obtain rfl := Option.some.inj hu.symm
    refine .inl (.inr ⟨.alloc, ⟨1909, toRegsOver [(2451, w32 (i32 512))] regs, cf, 0, [],
      none⟩, rfl, ?_, ⟨?_, trivial⟩⟩)
    · have hex : execPath [] L g Paths1.path_entry_426
          (PTX.next ⟨pc, regs, cf, 0, [], none⟩) =
          some ⟨1909, toRegsOver [(2451, w32 (i32 512))] regs, cf, 0, [], none⟩ := by
        rw [nxo rfl, hpc]
        dsimp only [Paths1.path_entry_426]
        pcc_mma [w32, i32]
      exact V5.Core.run_rtg (runPath_generic Paths1.path_entry_426_ok
        ((execPath_all_eq_nil (by decide)).trans hex))
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_, ?_⟩
      · rw [dstReg_s1 (pc := 1906) (r := 7203)] at hbat ⊢; pf [hbat]
      · intro _; rw [dstReg_s1 (pc := 1908) (r := 2451)]; pp [w32, i32]
  | alloc =>
    refine ⟨fun _ => ⟨_, Shard1.code_tc_0, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨hpc, hflt, hsub, hacc, hst, hbat, h512⟩ := hat
    have hS := startRegs_val hst
    have hd : effAddr L g t .shared 2535 312 = .ok ⟨.shared, g / L.block, L.sharedBase + 312⟩ := by
      simp only [effAddr, sharedEffAddr, readBits, readReg, hS.2.2.2.1, b32, bind, Except.bind,
        pure, Except.pure, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
      congr 2; omega
    have hn : readBits L g t 32 (.reg 2451) = .ok (i32 512) := by
      have h2 := h512 (.inl rfl)
      rw [dstReg_s1 (pc := 1908) (r := 2451)] at h2
      simp [readBits, readReg, h2, i32, truncBits, bind, Except.bind, pure, Except.pure]
    obtain ⟨_, hu⟩ := site_tc_alloc hc Shard1.code_tc_0 hblk32 hd hn (by dsimp; omega) (by decide)
      hsub hf
    obtain rfl := Option.some.inj hu.symm
    by_cases hl0 : laneOf L g = 0
    · refine .inl (.inr ⟨.wr, _, by simp [S, hl0], .refl, ⟨?_, trivial⟩⟩)
      simp only [hl0, ↓reduceIte]
      exact ⟨hpc, hflt, rfl, hacc, hst, hbat, fun _ => h512 (.inl rfl)⟩
    · refine .inl (.inr ⟨.enter, _, by simp [S, hl0], .refl, ⟨?_, trivial⟩⟩)
      simp only [hl0, ↓reduceIte]
      exact ⟨by simp [PTX.next, hpc, Start.pc], hflt, hsub, hacc, hst, hbat,
        fun h => by cases h <;> contradiction⟩
  | wr =>
    refine ⟨fun _ => ⟨_, Shard1.code_tc_0, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨hpc, hflt, hsub, hacc, hst, hbat, h512⟩ := hat
    have hS := startRegs_val hst
    have hd : effAddr L g t .shared 2535 312 = .ok ⟨.shared, g / L.block, L.sharedBase + 312⟩ := by
      simp only [effAddr, sharedEffAddr, readBits, readReg, hS.2.2.2.1, b32, bind, Except.bind,
        pure, Except.pure, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
      congr 2; omega
    have hn : readBits L g t 32 (.reg 2451) = .ok (i32 512) := by
      have h2 := h512 (.inr rfl)
      rw [dstReg_s1 (pc := 1908) (r := 2451)] at h2
      simp [readBits, readReg, h2, i32, truncBits, bind, Except.bind, pure, Except.pure]
    obtain ⟨_, _, _, hu⟩ := site_tc_alloc_store hc Shard1.code_tc_0 hblk32 hd hn (by dsimp; omega)
      (by decide) (by rw [hsub]; decide) hf
    obtain rfl := Option.some.inj hu.symm
    exact .inl (.inr ⟨.enter, _, rfl, .refl, ⟨⟨by simp [hpc, Start.pc], hflt, rfl, hacc, hst,
      hbat, fun h => by cases h <;> contradiction⟩, trivial⟩⟩)
  | enter => cases hx

/-- Every non-exit state of `S` (`set`, `alloc`, `wr`) satisfies its step obligation. -/
theorem stepAt_S {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) (d : Start)
    (hx : d.exit = none) : (S p L g).StepAt d :=
  (stepAtS_S hp d hx).stepAt

/-- Hand-off from `S` at `.enter` to `code.init` (`⟨.bar1, {}⟩`). -/
theorem handoff {p : Params} {L : Launch} {g : Nat} :
    SiteMachine.Handoff (S p L g) (fun _ : Unit => code p L g) Start.exit := by
  intro d i t hx hat _
  cases d <;> simp only [Start.exit, reduceCtorEq] at hx
  obtain ⟨hpc, hflt, hsub, hacc, hst, hbat, -⟩ := hat
  exact ⟨⟨hpc, hflt, hsub, hacc, hst, hbat⟩, trivial⟩

/-! ## 6. Continuation extractors, frame helpers, and parameter lemmas -/

private abbrev MmaStep (p : Params) (L : Launch) (g : Nat) (d : D) (e : Event) (u : TState) :
    Prop :=
  ((code p L g).next d e = some none ∨
    (∃ d' t', (code p L g).next d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      (code p L g).AtD d' t' ∧ (code p L g).inv d')) ∨
  ((code p L g).next d e = none ∧ UbEnd kernel Assumptions.all L g u)

private theorem mkStep {p : Params} {L : Launch} {g : Nat} {d d' : D} {e : Event} {u : TState}
    {path : List (Nat × Instr)} (hn : succ p L g d e = some (some d'))
    (ht : checkCodeTable kernel path) (hc : corePath path = true := by decide)
    (h : ∃ t', execPath [] L g path u = some t' ∧ AtD p L g d' t') :
    MmaStep p L g d e u := by
  obtain ⟨t', hx, ha⟩ := h
  exact .inl (.inr ⟨d', t', hn, V5.Core.run_rtg (runPath_generic ht
    ((execPath_all_eq_nil hc).trans hx)), ⟨ha, trivial⟩⟩)

private theorem mkHere {p : Params} {L : Launch} {g : Nat} {d d' : D} {e : Event} {u : TState}
    (hn : succ p L g d e = some (some d')) (ha : AtD p L g d' u) : MmaStep p L g d e u :=
  .inl (.inr ⟨d', u, hn, .refl, ⟨ha, trivial⟩⟩)

private theorem mkStop {p : Params} {L : Launch} {g : Nat} {d : D} {e : Event} {u : TState}
    (hn : succ p L g d e = some none) : MmaStep p L g d e u := .inl (.inl hn)

private theorem mkFault {p : Params} {L : Launch} {g : Nat} {d : D} {e : Event} {u : TState}
    {f : Fault} (hn : succ p L g d e = none) (hf : u.fault = some f) : MmaStep p L g d e u :=
  .inr ⟨hn, ⟨u, f, .refl, out_fault hf⟩⟩

private theorem mkDead {p : Params} {L : Launch} {g : Nat} {d : D} {e : Event} {u : TState}
    (hn : succ p L g d e = none) (hd : UbEnd kernel Assumptions.all L g u) :
    MmaStep p L g d e u :=
  .inr ⟨hn, hd⟩

private theorem fires_bar_cont {L : Launch} {g pc : Nat} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.barSyncN (.imm 2) (.imm 416) true))
      e (some u)) : u = PTX.next t := by
  simp only [eventTmpl, barTmpl, readBits, BitVec.ofInt_ofNat, truncBits, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Fires] at hf
  exact Option.some.inj hf.2

private theorem fires_load32_cont {L : Launch} {g pc dst base bw : Nat} {off : Int}
    {sp : StateSpace} {t u : TState} {e : Event}
    (hsp : (sp = .global ∧ bw = 64) ∨ (sp = .shared .cta ∧ bw = 32))
    (hsub : t.sub = 0) (hacc : t.acc = [])
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem ⟨.load, some sp, .weak, none,
      .int .b 32, 1, .same, false, false, ⟨none, none, none, none, none⟩,
      ⟨.reg base bw, off⟩, [some dst], [], false⟩)) e (some u)) :
    ∃ a bs, e.kind = .rd a bs ∧
      (match rebuild 3 bs with
       | .ok v => u = PTX.next (setReg t dst v)
       | .error f => u = { t with fault := some f }) := by
  have h1 : ∀ ls, Fires pc (loadTmpl Assumptions.all L g t ls false 32 [dst] base off) e (some u) →
      ∃ a bs, e.kind = .rd a bs ∧
        (match rebuild 3 bs with
         | .ok v => u = PTX.next (setReg t dst v)
         | .error f => u = { t with fault := some f }) := by
    intro ls hf'
    simp only [loadTmpl, Bool.false_eq_true, ↓reduceIte] at hf'
    cases ha : (do let loc ← effAddr L g t ls base off
                   elemAcc loc (32 / 8) [dst].length t.sub) with
    | error _ => simp only [ha, Fires] at hf'; cases hf'.2
    | ok a =>
      simp only [ha, Fires] at hf'
      obtain ⟨bs, -, he, hu⟩ := hf'
      refine ⟨a, bs, congrArg Event.kind he, ?_⟩
      cases hrb : rebuild 3 bs with
      | ok v =>
        simp only [afterLoad, hrb, hsub, hacc, List.length_singleton, Nat.zero_add,
          Nat.lt_irrefl, ↓reduceIte, List.nil_append, setRegs, PTX.next, setReg,
          Option.some.injEq] at hu ⊢
        exact hu
      | error f => simp only [afterLoad, hrb, Option.some.injEq] at hu; exact hu
  rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [eventTmpl] at hf
    rw [memTmpl_direct_weakLoad (sp := .global) rfl rfl rfl rfl rfl] at hf
    exact h1 .global hf
  · simp only [eventTmpl] at hf
    rw [memTmpl_direct_weakLoad (sp := .shared) rfl rfl rfl rfl rfl] at hf
    exact h1 .shared hf

private theorem fires_shfl_cont {L : Launch} {g pc dst src : Nat} {mode : ShflMode}
    {delta clamp : Opnd} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.warp ⟨.shfl mode, some (.int .b 32),
      [some dst], [.reg src, delta, clamp], some (.imm (-1))⟩)) e (some u)) :
    ∃ a b c recv ok, e.kind = .shfl mode a b c recv ok ∧ u = PTX.next (setReg t dst recv) := by
  change Fires pc (shflTmpl L g t mode dst none (.reg src) delta clamp (.imm (-1))) e (some u) at hf
  simp only [shflTmpl] at hf
  cases h1 : readBits L g t 32 (.imm (-1)) with
  | error _ => simp only [h1, Fires] at hf; cases hf.2
  | ok mv =>
    cases h2 : readValue L g t 32 (.reg src) with
    | error _ => simp only [h1, h2, Fires] at hf; cases hf.2
    | ok av =>
      cases h3 : readBits L g t 32 delta with
      | error _ => simp only [h1, h2, h3, Fires] at hf; cases hf.2
      | ok bv =>
        cases h4 : readBits L g t 32 clamp with
        | error _ => simp only [h1, h2, h3, h4, Fires] at hf; cases hf.2
        | ok cv =>
          simp only [h1, h2, h3, h4] at hf
          split_ifs at hf
          · simp only [Fires] at hf
            obtain ⟨recv, ok, he, hu⟩ := hf
            exact ⟨av, bv.toNat, cv.toNat, recv, ok, congrArg Event.kind he, Option.some.inj hu⟩
          · simp only [Fires] at hf; cases hf.2
          · simp only [Fires] at hf; cases hf.2

private theorem fires_vote_cont {L : Launch} {g pc dst src : Nat} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.warp ⟨.vote .ballot false,
      some (.int .b 32), [some dst], [.reg src], some (.imm (-1))⟩)) e (some u)) :
    ∃ m a b, e.kind = .vote m a b ∧
      u = PTX.next (setReg t dst (.bits 32 (BitVec.ofNat 64 b.toNat))) := by
  change Fires pc (voteTmpl L g t dst src false (.imm (-1))) e (some u) at hf
  simp only [voteTmpl] at hf
  cases h1 : readBits L g t 32 (.imm (-1)) with
  | error _ => simp only [h1] at hf; unfold Fires at hf; cases hf.2
  | ok mv =>
    cases h2 : readPred L g t (.reg src) with
    | error _ => simp only [h1, h2] at hf; unfold Fires at hf; cases hf.2
    | ok pv =>
      simp only [h1, h2] at hf
      split_ifs at hf
      · simp only [Fires] at hf
        obtain ⟨b, he, hu⟩ := hf
        exact ⟨mv.toNat, pv != false, b, congrArg Event.kind he, Option.some.inj hu⟩
      · unfold Fires at hf; cases hf.2

private theorem fires_elect_none_cont {L : Launch} {g pc pr : Nat} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.elect, none, [none, some pr], [], some (.imm (-1))⟩)) e (some u)) :
    ∃ m inst ld, e.kind = .elect m inst ld ∧
      u = PTX.next (setReg t pr (.pred (laneOf L g == ld))) := by
  change Fires pc (electTmpl L g t none pr (.imm (-1))) e (some u) at hf
  simp only [electTmpl] at hf
  cases h1 : readBits L g t 32 (.imm (-1)) with
  | error _ => simp only [h1] at hf; unfold Fires at hf; cases hf.2
  | ok mv =>
    simp only [h1] at hf
    split_ifs at hf
    · simp only [Fires] at hf
      obtain ⟨inst, ld, he, hu⟩ := hf
      exact ⟨mv.toNat, inst, ld, congrArg Event.kind he, Option.some.inj hu⟩
    · unfold Fires at hf; cases hf.2

private theorem fires_elect_some_cont {L : Launch} {g pc d pr : Nat} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.elect, none, [some d, some pr], [], some (.imm (-1))⟩)) e (some u)) :
    ∃ m inst ld, e.kind = .elect m inst ld ∧
      u = PTX.next (setReg (setReg t d (.bits 32 (BitVec.ofNat 64 ld))) pr
        (.pred (laneOf L g == ld))) := by
  change Fires pc (electTmpl L g t (some d) pr (.imm (-1))) e (some u) at hf
  simp only [electTmpl] at hf
  cases h1 : readBits L g t 32 (.imm (-1)) with
  | error _ => simp only [h1] at hf; unfold Fires at hf; cases hf.2
  | ok mv =>
    simp only [h1] at hf
    split_ifs at hf
    · simp only [Fires] at hf
      obtain ⟨inst, ld, he, hu⟩ := hf
      exact ⟨mv.toNat, inst, ld, congrArg Event.kind he, Option.some.inj hu⟩
    · unfold Fires at hf; cases hf.2

private theorem fires_wait_cont {L : Launch} {g pc p base par : Nat} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarWait p base 0 (.reg par) true .cta)) e (some u)) :
    ∃ l q ok sc, e.kind = .wait l q ok true sc ∧ u = PTX.next (setReg t p (.pred ok)) := by
  simp only [eventTmpl, tmaTmpl, ofExec] at hf
  cases h1 : mbarLoc L g t base 0 with
  | error _ => simp only [h1, bind, Except.bind, Fires] at hf; cases hf.2
  | ok l =>
    cases h2 : readBits L g t 32 (.reg par) with
    | error _ => simp only [h1, h2, bind, Except.bind, Fires] at hf; cases hf.2
    | ok pv =>
      simp only [h1, h2, bind, Except.bind, pure, Except.pure, Fires] at hf
      obtain ⟨ok, he, hu⟩ := hf
      exact ⟨l, pv.toNat % 2, ok, _, congrArg Event.kind he, Option.some.inj hu⟩

private theorem fires_tcMma_cont {L : Launch} {g pc : Nat} {m : TcMmaInstr} {t u : TState}
    {e : Event} (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcMma m)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, tcTmpl, mmaTmpl] at hf
  split at hf
  · simp only [mmaSmemTmpl, ofExec, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at hf
    split at hf
    · rename_i tm heq
      repeat (first | (injection heq with heq; subst heq; simp only [Fires] at hf;
                       exact Option.some.inj hf.2)
                    | (cases heq)
                    | (split at heq))
    · simp only [Fires] at hf; cases hf.2
  · simp only [mmaTmemTmpl, ofExec, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at hf
    split at hf
    · rename_i tm heq
      repeat (first | (injection heq with heq; subst heq; simp only [Fires] at hf;
                       exact Option.some.inj hf.2)
                    | (cases heq)
                    | (split at heq))
    · simp only [Fires] at hf; cases hf.2
  · simp only [Fires] at hf; cases hf.2

private theorem fires_tcCommit_cont {L : Launch} {g pc base : Nat} {off : Int} {t u : TState}
    {e : Event} (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.tcCommit .one base off none)) e (some u)) : u = PTX.next t := by
  simp only [eventTmpl, tcCommitTmpl, ofExec, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at hf
  split_ifs at hf
  · cases h1 : mbarClusterLoc L g t base off with
    | error _ => simp only [h1, Fires] at hf; cases hf.2
    | ok m =>
      simp only [h1] at hf
      cases h2 : TcCommit.resolve L .one (g / L.block) m
          (BitVec.ofNat 16 (2 ^ L.rankOfCta m.cta)) with
      | none => simp only [h2, Fires] at hf; cases hf.2
      | some s => simp only [h2, Fires] at hf; exact Option.some.inj hf.2
  · simp only [Fires] at hf; cases hf.2

private theorem fires_tcDealloc_cont {L : Launch} {g pc : Nat} {ta nc : Opnd} {t u : TState}
    {e : Event} (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcDealloc .one ta nc))
      e (some u)) : u = PTX.next t := by
  simp only [eventTmpl, tcTmpl, ofExec, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at hf
  split_ifs at hf
  · cases h1 : readBits L g t 32 ta with
    | error _ => simp only [h1, Fires] at hf; cases hf.2
    | ok a =>
      cases h2 : readBits L g t 32 nc with
      | error _ => simp only [h1, h2, Fires] at hf; cases hf.2
      | ok n =>
        simp only [h1, h2] at hf
        split_ifs at hf
        · simp only [Fires] at hf; exact Option.some.inj hf.2
        · simp only [Fires] at hf; cases hf.2
  · simp only [Fires] at hf; cases hf.2

private theorem postBcast_over {L : Launch} {g pc pc' sub : Nat} {v : V}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : PostBcastRegs L g v ⟨pc, regs, cf, sub, acc, none⟩)
    (hf : ([1179, 1180, 9632, 9624, 9625, 9626, 9627, 9628, 9629, 9630, 9631] : List Nat).all
      (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide) :
    PostBcastRegs L g v ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ := by
  have hfr := fun r (hm : r ∈ ([1179, 1180, 9632, 9624, 9625, 9626, 9627, 9628, 9629, 9630, 9631] :
      List Nat)) => toRegsOver_of_fresh (List.all_eq_true.mp hf r hm) (base := regs)
  obtain ⟨h1, h2, h3, hq⟩ := h
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · rw [dstReg_s1 (pc := 1911) (r := 1179)] at h1 ⊢; exact (hfr _ (by simp)).trans h1
  · rw [dstReg_s2 (pc := 1934) (r := 1180)] at h2 ⊢; exact (hfr _ (by simp)).trans h2
  · rw [dstReg_s2 (pc := 1932) (r := 9632)] at h3 ⊢; exact (hfr _ (by simp)).trans h3
  · fin_cases i
    · have hi : regs (dstRegAt 1917) = some (.bits 64 (v.qd 0)) := hq 0
      dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
      rw [dstReg_s1 (pc := 1917) (r := 9624)] at hi ⊢; exact (hfr _ (by simp)).trans hi
    · have hi : regs (dstRegAt 1919) = some (.bits 64 (v.qd 1)) := hq 1
      dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
      rw [dstReg_s1 (pc := 1919) (r := 9625)] at hi ⊢; exact (hfr _ (by simp)).trans hi
    · have hi : regs (dstRegAt 1921) = some (.bits 64 (v.qd 2)) := hq 2
      dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
      rw [dstReg_s2 (pc := 1921) (r := 9626)] at hi ⊢; exact (hfr _ (by simp)).trans hi
    · have hi : regs (dstRegAt 1923) = some (.bits 64 (v.qd 3)) := hq 3
      dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
      rw [dstReg_s2 (pc := 1923) (r := 9627)] at hi ⊢; exact (hfr _ (by simp)).trans hi
    · have hi : regs (dstRegAt 1925) = some (.bits 64 (v.qd 4)) := hq 4
      dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
      rw [dstReg_s2 (pc := 1925) (r := 9628)] at hi ⊢; exact (hfr _ (by simp)).trans hi
    · have hi : regs (dstRegAt 1927) = some (.bits 64 (v.qd 5)) := hq 5
      dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
      rw [dstReg_s2 (pc := 1927) (r := 9629)] at hi ⊢; exact (hfr _ (by simp)).trans hi
    · have hi : regs (dstRegAt 1929) = some (.bits 64 (v.qd 6)) := hq 6
      dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
      rw [dstReg_s2 (pc := 1929) (r := 9630)] at hi ⊢; exact (hfr _ (by simp)).trans hi
    · have hi : regs (dstRegAt 1931) = some (.bits 64 (v.qd 7)) := hq 7
      dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
      rw [dstReg_s2 (pc := 1931) (r := 9631)] at hi ⊢; exact (hfr _ (by simp)).trans hi

private def pipeLoopInvRegs : List Nat :=
  [337, 7139, 1188, 2610, 2614, 2615, 2618, 1190, 7204, 7205, 7206, 7207, 7208, 1191, 2568,
    2574, 2602]

private def pipeTailInvRegs : List Nat :=
  [337, 7139, 2610, 2614, 2615, 2618, 7205, 7206, 7207, 7208]

private theorem pipeLoopInv_over {p : Params} {L : Launch} {g pc pc' sub : Nat} {v : V}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : PipeLoopInv p L g v ⟨pc, regs, cf, sub, acc, none⟩)
    (hf : pipeLoopInvRegs.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [pipeLoopInvRegs, List.map_cons, List.map_nil]; decide) :
    PipeLoopInv p L g v ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ := by
  have hfr := fun r (hm : r ∈ pipeLoopInvRegs) =>
    toRegsOver_of_fresh (List.all_eq_true.mp hf r hm) (base := regs)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  unfold PipeLoopInv
  rw [dstReg_s2 (pc := 1947) (r := 337), dstReg_s2 (pc := 1959) (r := 7139),
    dstReg_s2 (pc := 2109) (r := 1188), dstReg_s2 (pc := 2275) (r := 2610),
    dstReg_s2 (pc := 2276) (r := 2614), dstReg_s2 (pc := 2277) (r := 2615),
    dstReg_s2 (pc := 2278) (r := 2618), dstReg_s2 (pc := 2285) (r := 1190),
    dstReg_s2 (pc := 2286) (r := 7204), dstReg_s2 (pc := 2281) (r := 7205),
    dstReg_s2 (pc := 2282) (r := 7206), dstReg_s2 (pc := 2280) (r := 7207),
    dstReg_s2 (pc := 2283) (r := 7208), dstReg_s2 (pc := 2292) (r := 1191),
    dstReg_s2 (pc := 2293) (r := 2568), dstReg_s2 (pc := 2152) (r := 2574),
    dstReg_s2 (pc := 2214) (r := 2602)] at *
  exact ⟨(hfr _ (by simp [pipeLoopInvRegs])).trans h1, (hfr _ (by simp [pipeLoopInvRegs])).trans h2,
    (hfr _ (by simp [pipeLoopInvRegs])).trans h3, (hfr _ (by simp [pipeLoopInvRegs])).trans h4,
    (hfr _ (by simp [pipeLoopInvRegs])).trans h5, (hfr _ (by simp [pipeLoopInvRegs])).trans h6,
    (hfr _ (by simp [pipeLoopInvRegs])).trans h7, (hfr _ (by simp [pipeLoopInvRegs])).trans h8,
    (hfr _ (by simp [pipeLoopInvRegs])).trans h9, (hfr _ (by simp [pipeLoopInvRegs])).trans h10,
    (hfr _ (by simp [pipeLoopInvRegs])).trans h11, (hfr _ (by simp [pipeLoopInvRegs])).trans h12,
    (hfr _ (by simp [pipeLoopInvRegs])).trans h13, (hfr _ (by simp [pipeLoopInvRegs])).trans h14,
    (hfr _ (by simp [pipeLoopInvRegs])).trans h15, (hfr _ (by simp [pipeLoopInvRegs])).trans h16,
    (hfr _ (by simp [pipeLoopInvRegs])).trans h17⟩

private theorem pipeTailInv_over {p : Params} {L : Launch} {g pc pc' sub : Nat} {v : V}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : PipeTailInv p L g v ⟨pc, regs, cf, sub, acc, none⟩)
    (hf : pipeTailInvRegs.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [pipeTailInvRegs, List.map_cons, List.map_nil]; decide) :
    PipeTailInv p L g v ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ := by
  have hfr := fun r (hm : r ∈ pipeTailInvRegs) =>
    toRegsOver_of_fresh (List.all_eq_true.mp hf r hm) (base := regs)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  unfold PipeTailInv
  rw [dstReg_s2 (pc := 1947) (r := 337), dstReg_s2 (pc := 1959) (r := 7139),
    dstReg_s2 (pc := 2275) (r := 2610), dstReg_s2 (pc := 2276) (r := 2614),
    dstReg_s2 (pc := 2277) (r := 2615), dstReg_s2 (pc := 2278) (r := 2618),
    dstReg_s2 (pc := 2281) (r := 7205), dstReg_s2 (pc := 2282) (r := 7206),
    dstReg_s2 (pc := 2280) (r := 7207), dstReg_s2 (pc := 2283) (r := 7208)] at *
  exact ⟨(hfr _ (by simp [pipeTailInvRegs])).trans h1, (hfr _ (by simp [pipeTailInvRegs])).trans h2,
    (hfr _ (by simp [pipeTailInvRegs])).trans h3, (hfr _ (by simp [pipeTailInvRegs])).trans h4,
    (hfr _ (by simp [pipeTailInvRegs])).trans h5, (hfr _ (by simp [pipeTailInvRegs])).trans h6,
    (hfr _ (by simp [pipeTailInvRegs])).trans h7, (hfr _ (by simp [pipeTailInvRegs])).trans h8,
    (hfr _ (by simp [pipeTailInvRegs])).trans h9, (hfr _ (by simp [pipeTailInvRegs])).trans h10⟩

private theorem param17 : param 17 =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_17" := by
  have h : toString (17 : Nat) = "17" := by
    rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
    simp only [show (17 / 10 : Nat) = 1 by decide, show (17 % 10 : Nat) = 7 by decide,
      Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 7) (by decide),
      Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_seven.mpr rfl]; rfl
  unfold param; rw [h]; rfl

private theorem param19 : param 19 =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_19" := by
  have h : toString (19 : Nat) = "19" := by
    rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
    simp only [show (19 / 10 : Nat) = 1 by decide, show (19 % 10 : Nat) = 9 by decide,
      Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 9) (by decide),
      Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_nine.mpr rfl]; rfl
  unfold param; rw [h]; rfl

private theorem param22 : param 22 =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_22" := by
  have h : toString (22 : Nat) = "22" := by
    rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
    simp only [show (22 / 10 : Nat) = 2 by decide, show (22 % 10 : Nat) = 2 by decide,
      Nat.repr_of_lt (n := 2) (by decide), Nat.digitChar_eq_two.mpr rfl]; rfl
  unfold param; rw [h]; rfl

private theorem param17_val {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads) := by
  rw [← param17]; exact (hp.values (17, p.heads) (by simp [Params.scalarWords])).2

private theorem param19_val {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_19" = some (BitVec.ofNat 64 p.batch) := by
  rw [← param19]; exact (hp.values (19, p.batch) (by simp [Params.scalarWords])).2

private theorem param22_val {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_22" = some (BitVec.ofNat 64 800) := by
  rw [← param22]; exact (hp.values (22, 800) (by simp [Params.scalarWords])).2

private theorem cta_succ_le {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) :
    scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false := by
  have hb := hp.block; have hgr := hp.grid
  have hc : g / L.block < 2 ^ 31 - 1 := by
    simp only [Launch.threads] at hg; rw [hb] at hg ⊢; omega
  have h1 : addi (ctaW L g) 1 = W (g / L.block + 1) := addi1_W (by omega)
  rw [h1, scmp_le_W (by omega) (by omega)]; simp

/-! ## 7. `stepAt_early`, `stepAt_end`, and `stepAt_req` -/

private theorem stepAt_early {p : Params} {L : Launch} {g : Nat}
    (d : D) (hs : d.site = .bar1 ∨ d.site = .ldAlloc) :
    SAt (code p L g) d := by
  obtain ⟨site, v⟩ := d
  rcases hs with rfl | rfl
  · refine ⟨fun _ => ⟨_, Shard1.code_bar_1, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨hpc, hflt, hsub, hacc, hst, hbat⟩ := hat
    obtain rfl := Option.some.inj (hc.symm.trans Shard1.code_bar_1)
    obtain rfl := fires_bar_cont hf
    exact mkHere rfl ⟨by simp [PTX.next, hpc, Site.pc], hflt, hsub, hacc, hst, hbat⟩
  · refine ⟨fun _ => ⟨_, Shard1.code_load_34, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hbat⟩ := hat
    simp only at hpc hflt hsub hacc; subst hflt hsub hacc
    dsimp only [SiteRegs] at hbat
    obtain rfl := Option.some.inj (hc.symm.trans Shard1.code_load_34)
    obtain ⟨a, bs, he, hcont⟩ := fires_load32_cont (.inr ⟨rfl, rfl⟩) rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f =>
      rw [hrb] at hcont
      exact mkFault (by simp [succ, he, hrb]) (by rw [hcont])
    | ok rv =>
      rw [hrb] at hcont; subst hcont
      have hS := startRegs_val hst
      have h2535 : regs 2535 = some (b32 L.sharedBase) := hS.2.2.2.1
      refine mkStep (d' := ⟨.bcast, { v with ta := rv }⟩)
        (by simp [succ, he, hrb]) Paths1.path_entry_427_ok (by decide) ?_
      rw [nxs rfl, hpc]
      apply Exists.intro; constructor
      · dsimp only [Paths1.path_entry_427, Site.pc]
        pcc_mma [h2535, b32]
      · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · exact startRegs_over (pc' := 1916) hst
        · rw [dstReg_s1 (pc := 1906) (r := 7203)] at hbat ⊢; pf [hbat]
        · rw [dstReg_s1 (pc := 1911) (r := 1179)]; pp []
        · rw [dstReg_s1 (pc := 1915) (r := 2455)]
          ppo [w32, ori, andi, shru, addi, sbW, r32, i32]

private theorem bcast_gt {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨1916, regs, cf, 0, [], none⟩)
    (hbat : regs (dstRegAt 1906) = some (b32 p.batch))
    (hta : regs (dstRegAt 1911) = some v.ta)
    (htid : (L.tidOf g).get .x % 32 = laneOf L g)
    (hgt : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = true) :
    ∃ t', execPath [] L g Paths1.path_entry_428
      ⟨1917, toRegsOver [(2450, .bits 32 x)] regs, cf, 0, [], none⟩ = some t' ∧
      AtD p L g (passStart p L g false ⟨.bcast, { v with qd := qinit x }⟩) t' := by
  have _ := htid
  have h7203 : regs 7203 = some (b32 p.batch) := by
    rw [← dstReg_s1 (pc := 1906) (r := 7203)]; exact hbat
  have hgt1 : decide (toSigned 32 (truncBits 32 (BitVec.ofNat 64 p.batch)) <
      toSigned 32 (truncBits 32 (BitVec.ofNat 64 (g % L.block % 32)))) = true := by
    simpa only [scmp, compare, laneW, laneOf, r32, truncBits_idem] using hgt
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_428]
    pcc_mma [h7203, b32, hgt1, htid, laneOf]
  · simp only [passStart, hgt, Bool.false_eq_true, ↓reduceIte, scAt]
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · exact startRegs_over (pc' := 1941) hst
    · refine ⟨?_, ?_, ?_, fun i => ?_⟩
      · rw [dstReg_s1 (pc := 1911) (r := 1179)] at hta ⊢; pf [hta]
      · rw [dstReg_s2 (pc := 1934) (r := 1180)]; ppo [laneW, htid, laneOf, r32]
      · rw [dstReg_s2 (pc := 1932) (r := 9632)]; ppo [w32, i32]
      · fin_cases i
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s1 (pc := 1917) (r := 9624)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s1 (pc := 1919) (r := 9625)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s2 (pc := 1921) (r := 9626)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s2 (pc := 1923) (r := 9627)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s2 (pc := 1925) (r := 9628)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s2 (pc := 1927) (r := 9629)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s2 (pc := 1929) (r := 9630)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s2 (pc := 1931) (r := 9631)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
    · rw [dstReg_s1 (pc := 1906) (r := 7203)] at hbat ⊢; pf [hbat]
    · rw [dstReg_s2 (pc := 1940) (r := 7193)]; ppo [i32]

private theorem bcast_le {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨1916, regs, cf, 0, [], none⟩)
    (hbat : regs (dstRegAt 1906) = some (b32 p.batch))
    (hta : regs (dstRegAt 1911) = some v.ta)
    (htid : (L.tidOf g).get .x % 32 = laneOf L g)
    (hgt : ¬scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = true) :
    ∃ t', execPath [] L g (Paths1.path_entry_428 ++ Paths2.path_entry_429)
      ⟨1917, toRegsOver [(2450, .bits 32 x)] regs, cf, 0, [], none⟩ = some t' ∧
      AtD p L g (passStart p L g false ⟨.bcast, { v with qd := qinit x }⟩) t' := by
  have _ := htid
  have h7506 : regs 7506 = some (b64 p.cuQBase) := (startRegs_val hst).2.2.2.2.2.2.1
  have h7203 : regs 7203 = some (b32 p.batch) := by
    rw [← dstReg_s1 (pc := 1906) (r := 7203)]; exact hbat
  have hgt' : decide (toSigned 32 (truncBits 32 (BitVec.ofNat 64 p.batch)) <
      toSigned 32 (truncBits 32 (BitVec.ofNat 64 (g % L.block % 32)))) = false := by
    simpa only [scmp, compare, laneW, laneOf, r32, truncBits_idem] using
      Bool.eq_false_iff.mpr hgt
  apply Exists.intro; constructor
  · dsimp only [List.cons_append, List.nil_append, Paths1.path_entry_428, Paths2.path_entry_429]
    pcc_mma [h7203, h7506, b32, b64, hgt', htid, laneOf]
  · simp only [passStart, hgt, Bool.false_eq_true, ↓reduceIte]
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · exact startRegs_over (pc' := 1940) hst
    · refine ⟨?_, ?_, ?_, fun i => ?_⟩
      · rw [dstReg_s1 (pc := 1911) (r := 1179)] at hta ⊢; pf [hta]
      · rw [dstReg_s2 (pc := 1934) (r := 1180)]; ppo [laneW, htid, laneOf, r32]
      · rw [dstReg_s2 (pc := 1932) (r := 9632)]; ppo [w32, i32]
      · fin_cases i
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s1 (pc := 1917) (r := 9624)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s1 (pc := 1919) (r := 9625)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s2 (pc := 1921) (r := 9626)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s2 (pc := 1923) (r := 9627)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s2 (pc := 1925) (r := 9628)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s2 (pc := 1927) (r := 9629)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s2 (pc := 1929) (r := 9630)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
        · dsimp only; simp only [Nat.reduceMul, Nat.reduceAdd]
          rw [dstReg_s2 (pc := 1931) (r := 9631)]
          ppo [qinit, qlo, qoff, dhi, addi, r32, i32, joinValue]
    · rw [dstReg_s1 (pc := 1906) (r := 7203)] at hbat ⊢; pf [hbat]
    · rw [dstReg_s2 (pc := 1939) (r := 7877)]
      ppo [addrU, laneW, b64, r32, i32, htid, laneOf]

private theorem stepAt_bcast {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) : SAt (code p L g) ⟨.bcast, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard1.code_shfl_227, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hbat, hta, -⟩ := hat
  simp only [Site.pc] at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard1.code_shfl_227)
  obtain ⟨_, _, _, rv, _, he, rfl⟩ := fires_shfl_cont hf
  cases rv with
  | bits w x =>
    by_cases hw32 : w = 32
    · subst hw32
      have htid : (L.tidOf g).get .x % 32 = laneOf L g := by
        have := Launch.oneDim_tidOf hp.cluster.2.2 (g := g)
        simp [this, Dim3.get, laneOf]
      by_cases hgt : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = true
      · refine mkStep (d' := passStart p L g false ⟨.bcast, { v with qd := qinit x }⟩)
          (by simp [succ, he, word32]) Paths1.path_entry_428_ok (by decide) ?_
        rw [nxs rfl]; exact bcast_gt hst hbat hta htid hgt
      · refine mkStep (d' := passStart p L g false ⟨.bcast, { v with qd := qinit x }⟩)
          (by simp [succ, he, word32])
          (appT Paths1.path_entry_428_ok Paths2.path_entry_429_ok) (by decide) ?_
        rw [nxs rfl]; exact bcast_le hst hbat hta htid hgt
    · exact mkStop (by simp [succ, he, word32, hw32])
  | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_end {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (d : D)
    (hs : (∃ l, d.site = .relinq l) ∨ (∃ l, d.site = .bar2 l) ∨
      (∃ l, d.site = .dealloc l) ∨ (∃ l, d.site = .exit l)) :
    SAt (code p L g) d := by
  have hblk32 : L.block % 32 = 0 := by rw [hp.block]
  obtain ⟨site, v⟩ := d
  rcases hs with ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · refine ⟨fun _ => ⟨_, Shard2.code_tc_13, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨hpc, hflt, hsub, hacc, hst, hta⟩ := hat
    obtain ⟨-, hu⟩ := site_tc_relinquish hc Shard2.code_tc_13 hblk32 hf
    obtain rfl := Option.some.inj hu.symm
    exact mkHere rfl ⟨by simp [PTX.next, hpc, Site.pc], hflt, hsub, hacc, hst, hta⟩
  · refine ⟨fun _ => ⟨_, Shard2.code_bar_2, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hta⟩ := hat
    simp only at hpc hflt hsub hacc; subst hflt hsub hacc
    dsimp only [SiteRegs] at hta
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bar_2)
    obtain rfl := fires_bar_cont hf
    refine mkStep (d' := ⟨.dealloc l, v⟩) rfl Paths2.path_entry_592_ok (by decide) ?_
    rw [nxo rfl, hpc]
    apply Exists.intro; constructor
    · dsimp only [Paths2.path_entry_592, Site.pc]; pcc_mma []
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_, ?_⟩
      · rw [dstReg_s1 (pc := 1911) (r := 1179)] at hta ⊢; pf [hta]
      · rw [dstReg_s2 (pc := 2765) (r := 2682)]; pp [w32, i32]
  · refine ⟨fun _ => ⟨_, Shard2.code_tc_14, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_tc_14)
    obtain rfl := fires_tcDealloc_cont hf
    have h1062 : regs 1062 = some (b32 12) := (startRegs_val hst).1
    refine mkStep (d' := ⟨.exit l, v⟩) rfl
      (appT Paths2.path_entry_593_ok (appT Paths3.path_entry_672_ok Paths5.path_entry_852_ok))
      (by decide) ?_
    rw [nxo rfl, hpc]
    apply Exists.intro; constructor
    · dsimp only [List.cons_append, List.nil_append, Paths2.path_entry_593,
        Paths3.path_entry_672, Paths5.path_entry_852, Site.pc]
      pcc_mma [h1062, b32]
    · exact ⟨rfl, rfl, rfl, rfl, startRegs_over hst, trivial⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_exit_0, rfl, rfl⟩, ?_⟩
    intro t e u ins _ _ hc hf
    exact False.elim (site_ret_succ hc Shard6.code_exit_0 hf)

private theorem stepAt_req {p : Params} {L : Launch} {g : Nat} (d : D)
    (hs : d.site = .q0 ∨ d.site = .q1) :
    SAt (code p L g) d := by
  obtain ⟨site, v⟩ := d
  rcases hs with rfl | rfl
  · refine ⟨fun _ => ⟨_, Shard2.code_load_37, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, hsf, hhd, h80, h8, hrow, hwc, hcq⟩ := hat
    simp only at hpc hflt hsub hacc; subst hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_37)
    obtain ⟨_, bs, he, hcont⟩ := fires_load32_cont (.inl ⟨rfl, rfl⟩) rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f =>
      rw [hrb] at hcont
      exact mkFault (by simp [succ, he, hrb]) (by rw [hcont])
    | ok rv =>
      rw [hrb] at hcont; subst hcont
      cases rv with
      | bits w x =>
        by_cases hw32 : w = 32
        · subst hw32
          refine mkHere (d' := scAt ⟨.q0, v⟩ .q1 fun c => { c with c0 := x })
            (by simp [succ, he, hrb, word32]) ?_
          have hnext : PTX.next (setReg ⟨pc, regs, cf, 0, [], none⟩ 2538 (.bits 32 x)) =
              ⟨pc + 1, toRegsOver [(2538, .bits 32 x)] regs, cf, 0, [], none⟩ := by
            simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
            funext k; by_cases hk : k = 2538
            · subst hk; simp [Function.update, toRegsOver]
            · simp [Function.update, hk, toRegsOver, beq_false_of_ne hk]
          rw [hnext]
          refine ⟨by simp [hpc, Site.pc], rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at hsf ⊢; pf [hsf]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at hhd ⊢; pf [hhd]
          · rw [dstReg_s2 (pc := 2109) (r := 1188)] at h80 ⊢; pf [h80]
          · rw [dstReg_s2 (pc := 2106) (r := 2562)] at h8 ⊢; pf [h8]
          · rw [dstReg_s2 (pc := 2105) (r := 7202)] at hrow ⊢; pf [hrow]
          · rw [dstReg_s2 (pc := 2110) (r := 7880)] at hwc ⊢; pf [hwc]
          · rw [dstReg_s2 (pc := 2111) (r := 7881)] at hcq ⊢; pf [hcq]
          · rw [dstReg_s2 (pc := 2112) (r := 2538)]; pp []
        · exact mkStop (by simp [succ, he, hrb, word32, hw32])
      | _ => exact mkStop (by simp [succ, he, hrb, word32])
  · refine ⟨fun _ => ⟨_, Shard2.code_load_38, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, hsf, hhd, h80, h8, hrow, hwc, hcq, hc0⟩ := hat
    simp only at hpc hflt hsub hacc; subst hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_38)
    obtain ⟨_, bs, he, hcont⟩ := fires_load32_cont (.inl ⟨rfl, rfl⟩) rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f =>
      rw [hrb] at hcont
      exact mkFault (by simp [succ, he, hrb]) (by rw [hcont])
    | ok rv =>
      rw [hrb] at hcont; subst hcont
      cases rv with
      | bits w x =>
        by_cases hw32 : w = 32
        · subst hw32
          have hS := startRegs_val hst
          have h7503 : regs 7503 = some (b64 p.usedKBase) := hS.2.2.2.2.2.2.2
          have h2538 : regs 2538 = some (.bits 32 v.sc.c0) := by
            rw [← dstReg_s2 (pc := 2112) (r := 2538)]; exact hc0
          have h7880 : regs 7880 = some (wideS (chosen v.sc)) := by
            rw [← dstReg_s2 (pc := 2110) (r := 7880)]; exact hwc
          refine mkStep (d' := scAt ⟨.q1, v⟩ .uk fun c => { c with c1 := x })
            (by simp [succ, he, hrb, word32]) Paths2.path_entry_463_ok (by decide) ?_
          rw [nxs rfl, hpc]
          apply Exists.intro; constructor
          · dsimp only [Paths2.path_entry_463, Site.pc]
            pcc_mma [h2538, h7503, h7880, b64, wideS]
          · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb, ?_, ?_, ?_, ?_, ?_,
              ?_, ?_⟩
            · rw [dstReg_s2 (pc := 1947) (r := 337)] at hsf ⊢; pf [hsf]
            · rw [dstReg_s2 (pc := 1959) (r := 7139)] at hhd ⊢; pf [hhd]
            · rw [dstReg_s2 (pc := 2109) (r := 1188)] at h80 ⊢; pf [h80]
            · rw [dstReg_s2 (pc := 2106) (r := 2562)] at h8 ⊢; pf [h8]
            · rw [dstReg_s2 (pc := 2105) (r := 7202)] at hrow ⊢; pf [hrow]
            · rw [dstReg_s2 (pc := 2114) (r := 2540)]; pp [sub32, r32]
            · rw [dstReg_s2 (pc := 2115) (r := 7882)]; pp [addrS, wideS, b64]
        · exact mkStop (by simp [succ, he, hrb, word32, hw32])
      | _ => exact mkStop (by simp [succ, he, hrb, word32])

private theorem execPath_append {L : Launch} {g : Nat} : ∀ (p1 p2 : List (Nat × Instr)) (t t1 :
  TState),
    execPath [] L g p1 t = some t1 →
    execPath [] L g (p1 ++ p2) t = execPath [] L g p2 t1
  | [], _, _, _, h => by simp only [execPath, Option.some.injEq] at h; subst h; rfl
  | (pc, ins) :: rest, p2, t, t1, h => by
    simp only [List.cons_append, execPath] at h ⊢
    split_ifs at h ⊢ with hpc
    · cases hx : execInstr [] L g ins t with
      | none => simp [hx] at h
      | some t' =>
        simp only [hx, Option.bind_some] at h ⊢
        exact execPath_append rest p2 t' t1 h

private theorem uk_part1 {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨2116, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨2116, regs, cf, 0, [], none⟩) :
    ∃ m1, execPath [] L g (Paths2.path_entry_464.take 10)
      ⟨2117, toRegsOver [(2541, .bits 32 x)] regs, cf, 0, [], none⟩ =
      some ⟨2127, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
      toRegsOver m1 regs 2541 = some (.bits 32 x) ∧
      toRegsOver m1 regs 2548 = some (.bits 32 (ceil128 x)) ∧
      StartRegs p L g ⟨2127, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
      PostBcastRegs L g v ⟨2127, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
      (∀ r ∈ [337, 7139, 1188, 2562, 7202, 2540], toRegsOver m1 regs r = regs r) := by
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Paths2.path_entry_464, List.take]; pcc_mma []
  · ppo []
  · ppo [ceil128, add32, shru, shrs, sel, scmpi, scmp, andi, r32, i32,
      show min 31 32 = 31 by decide, show min 7 32 = 7 by decide]
  · exact startRegs_over (pc' := 2127) hst
  · exact postBcast_over (pc' := 2127) hpb
  · intro r hr
    exact toRegsOver_of_fresh (List.all_eq_true.mp (by
      simp only [List.map_cons, List.map_nil]; decide) r hr)

private theorem uk_part2a {L : Launch} {g : Nat} {x r c01 : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hx : regs 2541 = some (.bits 32 x))
    (hr : regs 7202 = some (.bits 32 r))
    (hc : regs 2540 = some (.bits 32 c01)) :
    ∃ m2a, execPath [] L g ((Paths2.path_entry_464.drop 10).take 2)
      ⟨2127, regs, cf, 0, [], none⟩ =
      some ⟨2129, toRegsOver m2a regs, cf, 0, [], none⟩ ∧
      toRegsOver m2a regs 2550 = some (.bits 32 (add32 (add32 x r) c01)) ∧
      (∀ reg ∈ [1062, 1072, 1178, 2535, 6495, 7502, 7506, 7503, 1179, 1180, 9632,
          9624, 9625, 9626, 9627, 9628, 9629, 9630, 9631, 337, 7139, 1188, 2562, 2548],
        toRegsOver m2a regs reg = regs reg) := by
  have hregs : (⟨2127, regs, cf, 0, [], none⟩ : TState) =
      ⟨2127, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  rw [hregs]
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · dsimp only [Paths2.path_entry_464, List.drop, List.take]; pcc_mma [hx, hr, hc]
  · ppo [add32, r32, i32]
  · intro reg hreg
    exact toRegsOver_of_fresh (List.all_eq_true.mp (by
      simp only [List.map_cons, List.map_nil]; decide) reg hreg)

private theorem uk_part2b {L : Launch} {g : Nat} {y : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hy : regs 2550 = some (.bits 32 y)) :
    ∃ m2b, execPath [] L g ((Paths2.path_entry_464.drop 12).take 10)
      ⟨2129, regs, cf, 0, [], none⟩ =
      some ⟨2139, toRegsOver m2b regs, cf, 0, [], none⟩ ∧
      toRegsOver m2b regs 2557 = some (.bits 32 (ceil128 y)) ∧
      (∀ reg ∈ [1062, 1072, 1178, 2535, 6495, 7502, 7506, 7503, 1179, 1180, 9632,
          9624, 9625, 9626, 9627, 9628, 9629, 9630, 9631, 337, 7139, 1188, 2562, 2548],
        toRegsOver m2b regs reg = regs reg) := by
  have hregs : (⟨2129, regs, cf, 0, [], none⟩ : TState) =
      ⟨2129, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  rw [hregs]
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · dsimp only [Paths2.path_entry_464, List.drop, List.take]; pcc_mma [hy]
  · ppo [ceil128, add32, shru, shrs, sel, scmpi, scmp, andi, r32, i32,
      show min 31 32 = 31 by decide, show min 7 32 = 7 by decide]
  · intro reg hreg
    exact toRegsOver_of_fresh (List.all_eq_true.mp (by
      simp only [List.map_cons, List.map_nil]; decide) reg hreg)

private theorem stepAt_uk {p : Params} {L : Launch} {g : Nat} (v : V) :
    SAt (code p L g) ⟨.uk, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_load_39, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, hsf, hhd, h80, h8, hrow, hc01, -⟩ := hat
  simp only [Site.pc] at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_39)
  obtain ⟨_, bs, he, hcont⟩ := fires_load32_cont (.inl ⟨rfl, rfl⟩) rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact mkFault (by simp [succ, he, hrb]) (by rw [hcont])
  | ok rv =>
    rw [hrb] at hcont; subst hcont
    cases rv with
    | bits w x =>
      by_cases hw32 : w = 32
      · subst hw32
        have h7202 : regs 7202 = some (.bits 32 (coords p L g v.sc).row) := by
          rw [← dstReg_s2 (pc := 2105) (r := 7202)]; exact hrow
        have h2540 : regs 2540 = some (.bits 32 (sub32 v.sc.c0 v.sc.c1)) := by
          rw [← dstReg_s2 (pc := 2114) (r := 2540)]; exact hc01
        refine mkStep (d' := ⟨.wt 0, { v with ukw := x }⟩)
          (by simp [succ, he, hrb, word32]) Paths2.path_entry_464_ok (by decide) ?_
        rw [nxs rfl]
        have hsplit1 : Paths2.path_entry_464 =
            Paths2.path_entry_464.take 10 ++ Paths2.path_entry_464.drop 10 :=
          (List.take_append_drop 10 _).symm
        have hsplit2 : Paths2.path_entry_464.drop 10 =
            (Paths2.path_entry_464.drop 10).take 2 ++ Paths2.path_entry_464.drop 12 := by
          rw [show (12 : Nat) = 10 + 2 by rfl, ← List.drop_drop]
          exact (List.take_append_drop 2 _).symm
        have hsplit3 : Paths2.path_entry_464.drop 12 =
            (Paths2.path_entry_464.drop 12).take 10 ++ (Paths2.path_entry_464.drop 12).drop 10 :=
          (List.take_append_drop 10 _).symm
        obtain ⟨m1, hex1, hr2541, hr2548, hst1, hpb1, hfr1⟩ := uk_part1 (x := x) hst hpb
        obtain ⟨m2a, hex2a, hr2550, hfr2a⟩ := uk_part2a (L := L) (g := g) (cf := cf) hr2541
          ((hfr1 7202 (by simp)).trans h7202) ((hfr1 2540 (by simp)).trans h2540)
        obtain ⟨m2b, hex2b, hr2557, hfr2b⟩ := uk_part2b (L := L) (g := g) (cf := cf) hr2550
        rw [hsplit1, execPath_append _ _ _ _ hex1, hsplit2, execPath_append _ _ _ _ hex2a,
          hsplit3, execPath_append _ _ _ _ hex2b]
        have hfr2 : ∀ reg ∈ [1062, 1072, 1178, 2535, 6495, 7502, 7506, 7503, 1179, 1180, 9632,
            9624, 9625, 9626, 9627, 9628, 9629, 9630, 9631, 337, 7139, 1188, 2562, 2548],
            toRegsOver m2b (toRegsOver m2a (toRegsOver m1 regs)) reg = toRegsOver m1 regs reg :=
          fun reg hreg => (hfr2b reg hreg).trans (hfr2a reg hreg)
        have hr2548' : toRegsOver m2b (toRegsOver m2a (toRegsOver m1 regs)) 2548 =
            some (.bits 32 (ceil128 x)) := (hfr2 2548 (by simp)).trans hr2548
        have hregs_eq : (⟨2139, toRegsOver m2b (toRegsOver m2a (toRegsOver m1 regs)),
            cf, 0, [], none⟩ : TState) =
            ⟨2139, toRegsOver [] (toRegsOver m2b (toRegsOver m2a (toRegsOver m1 regs))),
              cf, 0, [], none⟩ := rfl
        rw [hregs_eq]
        have hst2 : StartRegs p L g
            ⟨2139, toRegsOver m2b (toRegsOver m2a (toRegsOver m1 regs)), cf, 0, [], none⟩ :=
          startRegs_frame hst1 fun r hr => hfr2 r (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        have hpb2 : PostBcastRegs L g v
            ⟨2139, toRegsOver m2b (toRegsOver m2a (toRegsOver m1 regs)), cf, 0, [], none⟩ := by
          obtain ⟨a, b, c, d⟩ := hpb1
          refine ⟨(hfr2 1179 (by simp)).trans a, (hfr2 1180 (by simp)).trans b,
            (hfr2 9632 (by simp)).trans c, fun k => ?_⟩
          have hk := d k
          fin_cases k <;> exact (hfr2 _ (by decide)).trans hk
        apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_464, List.drop]
          pcc_mma [hr2548', hr2557]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst2, postBcast_over hpb2,
            ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at hsf ⊢
            pf [(hfr2 337 (by simp)).trans ((hfr1 337 (by simp)).trans hsf)]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at hhd ⊢
            pf [(hfr2 7139 (by simp)).trans ((hfr1 7139 (by simp)).trans hhd)]
          · rw [dstReg_s2 (pc := 2109) (r := 1188)] at h80 ⊢
            pf [(hfr2 1188 (by simp)).trans ((hfr1 1188 (by simp)).trans h80)]
          · rw [dstReg_s2 (pc := 2139) (r := 1189)]
            ppo [blocks, min32, r32, i32]
          · rw [dstReg_s2 (pc := 2106) (r := 2562)] at h8 ⊢
            pf [(hfr2 2562 (by simp)).trans ((hfr1 2562 (by simp)).trans h8)]
          · rw [dstReg_s2 (pc := 2140) (r := 2536)]; ppo [w32, i32]
      · exact mkStop (by simp [succ, he, hrb, word32, hw32])
    | _ => exact mkStop (by simp [succ, he, hrb, word32])

/-! ## 8. Parametric `stepAt_qk` (all 32 QK MMAs) and `stepAt_pv` (all 32 PV MMAs) -/

private theorem qkGuard_eq (b : Fin 4) : guardRegAt (Site.pc (.qk b 0)) = qkBase b := by
  have hc := code_qk_site b 0
  simp only [guardRegAt, hc, Option.map_some, Option.getD_some]

private theorem pvGuard_eq (b : Fin 4) : guardRegAt (Site.pc (.pv b 0)) = pvBase b := by
  have hc := code_pv_site b 0
  simp only [guardRegAt, hc, Option.map_some, Option.getD_some]

private theorem stepAt_qk {p : Params} {L : Launch} {g : Nat} (b : Fin 4) (j : Fin 8) (v : V) :
    SAt (code p L g) ⟨.qk b j, v⟩ := by
  refine ⟨fun _ => ⟨_, code_qk_site b j, rfl, by simp [guardOk, qkGuard_eq]⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, hpipe⟩ := hat
  obtain rfl := Option.some.inj (hc.symm.trans (code_qk_site b j))
  obtain rfl := fires_tcMma_cont hf
  by_cases hj : j.val = 7
  · refine mkHere (d' := ⟨qkDone b, v⟩) (by simp [succ, hj]) ?_
    have hpc' : (PTX.next t).pc = (qkDone b).pc := by
      simp only [PTX.next, hpc]
      fin_cases b <;> simp [Site.pc, qkDone, hj]
    refine ⟨hpc', hflt, hsub, hacc, hst, ?_⟩
    fin_cases b
    · exact ⟨hpb, hpipe.1, hpipe.2.1, hpipe.2.2.1⟩
    · exact ⟨hpb, hpipe.1, hpipe.2.1, hpipe.2.2.1⟩
    · exact ⟨hpb, hpipe.1, hpipe.2.1, hpipe.2.2.1, hpipe.2.2.2.1, hpipe.2.2.2.2.1,
        hpipe.2.2.2.2.2.1⟩
    · exact ⟨hpb, hpipe.1, hpipe.2.1, hpipe.2.2.1, hpipe.2.2.2.1⟩
  · refine mkHere (d' := ⟨.qk b (j + 1), v⟩) (by simp [succ, hj]) ?_
    have hpc' : (PTX.next t).pc = (Site.pc (.qk b (j + 1))) := by
      simp only [PTX.next, hpc, Site.pc]
      have hj7 : j.val < 7 := by omega
      have : (j + 1).val = j.val + 1 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : j.val + 1 < 8)]
      rw [this]; omega
    refine ⟨hpc', hflt, hsub, hacc, hst, hpb, ?_⟩
    fin_cases b <;> exact hpipe

private def pvStepPairs : List (Fin 4 × Fin 8) :=
  (List.finRange 4).flatMap fun b => [0, 1, 2, 3, 4, 6].map fun j => (b, j)

private def pvStepSpec : UnrollSpec (Fin 4 × Fin 8) :=
  ⟨fun p => let r := pvBase p.1; let pc := Site.pc (.pv p.1 p.2)
    [(pc + 1, ⟨none, .int ⟨.add, .int .u 32, false, [some (r + 6)],
        [.reg (if p.2.val < 5 then r + 5 else r + 6),
         .imm (if p.2.val < 5 then 128 * (p.2.val + 1) else 128)]⟩⟩),
     (pc + 2, ⟨none, .move ⟨.pack, .int .b 64, [some (r + 8)],
        [.reg (r + 6), .reg (r + 7)]⟩⟩)], pvStepPairs⟩

private theorem pvStepSpec_ok : checkUnrollCode kernel pvStepSpec := chkS2 (by kernel_rfl)

private theorem pv_anchors (b : Fin 4) :
    guardRegAt (Site.pc (.pv b 0)) = pvBase b ∧
    mmaEnAt (Site.pc (.pv b 0)) = pvBase b + 1 ∧
    mmaIdescAt (Site.pc (.pv b 0)) = pvBase b + 2 ∧
    mmaDAt (Site.pc (.pv b 0)) = pvBase b + 3 ∧
    mmaATmemAt (Site.pc (.pv b 0)) = pvBase b + 4 ∧
    dstRegAt (Site.pc (.ep b) + 4) = pvBase b + 5 ∧
    dstRegAt (Site.pc (.pv b 0) + 1) = pvBase b + 6 ∧
    dstRegAt (Site.pc (.ep b) + 5) = pvBase b + 7 ∧
    mmaBAt (Site.pc (.pv b 0)) = pvBase b + 8 := by
  have hc := code_pv_site b 0
  refine ⟨by simp [guardRegAt, hc], by simp [mmaEnAt, hc, TcMmaInstr.dense],
    by simp [mmaIdescAt, hc, TcMmaInstr.dense], by simp [mmaDAt, hc, TcMmaInstr.dense],
    by simp [mmaATmemAt, hc, TcMmaInstr.dense], ?_, ?_, ?_,
    by simp [mmaBAt, hc, TcMmaInstr.dense]⟩
  · fin_cases b
    · exact dstReg_s2 (pc := 2315) (r := 9676)
    · exact dstReg_s2 (pc := 2430) (r := 9704)
    · exact dstReg_s2 (pc := 2566) (r := 9732)
    · exact dstReg_s2 (pc := 2606) (r := 9743)
  · fin_cases b
    · exact dstReg_s2 (pc := 2320) (r := 9677)
    · exact dstReg_s2 (pc := 2435) (r := 9705)
    · exact dstReg_s2 (pc := 2571) (r := 9733)
    · exact dstReg_s2 (pc := 2611) (r := 9744)
  · fin_cases b
    · exact dstReg_s2 (pc := 2316) (r := 9678)
    · exact dstReg_s2 (pc := 2431) (r := 9706)
    · exact dstReg_s2 (pc := 2567) (r := 9734)
    · exact dstReg_s2 (pc := 2607) (r := 9745)

private theorem pvStep_fresh (b : Fin 4) :
    ([1062, 1072, 1178, 2535, 6495, 7502, 7506, 7503, 1179, 1180, 9632, 9624, 9625, 9626,
      9627, 9628, 9629, 9630, 9631, 337, 7139, 1188, 2610, 2614, 2615, 2618, 1190, 7204,
      7205, 7206, 7207, 7208, 1191, 2568, 2602, 2595, 1192, 2572, 1193, 2600, 1194, 2612,
      pvBase b, pvBase b + 1, pvBase b + 2, pvBase b + 3, pvBase b + 4, pvBase b + 5,
      pvBase b + 7] : List Nat).all (freshFrom [pvBase b + 6, pvBase b + 8]) = true := by
  fin_cases b <;> decide

private theorem pvlo_eq (x : BitVec 64) (j : Fin 8) (h : j.val < 5) :
    addi x (128 * (j.val + 1)) = pvlo x (j.val + 1) := by
  fin_cases j <;> dsimp only at h ⊢ <;> (try omega) <;> simp [pvlo, addi, i32]

private theorem pv0_7_path {p : Params} {L : Launch} {g pc : Nat} {v : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨pc, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨pc, regs, cf, 0, [], none⟩)
    (hloop : PipeLoopInv p L g v ⟨pc, regs, cf, 0, [], none⟩)
    (hs4 : regs (dstRegAt 2308) = some (w32 v.s4)) :
    ∃ t', execPath [] L g Paths2.path_entry_499
      ⟨2344, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      AtD p L g ⟨.wt 5, v⟩ t' := by
  have h2535 : regs 2535 = some (b32 L.sharedBase) := (startRegs_val hst).2.2.2.1
  have h7207 : regs 7207 = some (w32 v.slot) := by
    rw [← dstReg_s2 (pc := 2280) (r := 7207)]; exact hloop.2.2.2.2.2.2.2.2.2.2.2.1
  have h7208 : regs 7208 = some (w32 v.kvp) := by
    rw [← dstReg_s2 (pc := 2283) (r := 7208)]; exact hloop.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply Exists.intro; constructor
  · dsimp only [Paths2.path_entry_499]
    pcc_mma [h2535, h7207, h7208, b32, w32]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
      pipeLoopInv_over hloop, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dstReg_s2 (pc := 2308) (r := 2595)] at hs4 ⊢; pf [hs4]
    · rw [dstReg_s2 (pc := 2346) (r := 1192)]
      ppo [w32, slot1, sel, scmpi, addi, r32, i32]
    · rw [dstReg_s2 (pc := 2348) (r := 2572)]
      ppo [w32, kvp1, xor32, sel, scmpi, addi, r32, i32]
    · rw [dstReg_s2 (pc := 2350) (r := 1193)]
      ppo [w32, slotAddr, slot1, add32, shl, sel, scmpi, addi, sbW, r32, i32]
    · rw [dstReg_s2 (pc := 2351) (r := 2571)]
      ppo [w32, slotAddr, slot1, add32, shl, sel, scmpi, addi, sbW, r32, i32]

private theorem stepAt_pv {p : Params} {L : Launch} {g : Nat} (b : Fin 4) (j : Fin 8) (v : V) :
    SAt (code p L g) ⟨.pv b j, v⟩ := by
  refine ⟨fun _ => ⟨_, code_pv_site b j, rfl, by simp [guardOk, pvGuard_eq]⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, hpipe⟩ := hat
  simp only at hpc hflt hsub hacc; subst hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans (code_pv_site b j))
  obtain rfl := fires_tcMma_cont hf
  by_cases hj5 : j.val = 5
  · refine mkHere (d' := ⟨.mw b true, v⟩) (by simp [succ, hj5]) ?_
    have hpc' : (PTX.next ⟨pc, regs, cf, 0, [], none⟩).pc = (Site.pc (.mw b true)) := by
      simp only [PTX.next, hpc]; fin_cases b <;> simp [Site.pc, hj5]
    refine ⟨hpc', rfl, rfl, rfl, hst, hpb, ?_⟩
    fin_cases b
    · exact ⟨hpipe.1, hpipe.2.1, hj5 ▸ hpipe.2.2⟩
    · exact ⟨hpipe.1, hpipe.2.1, hpipe.2.2.1, hpipe.2.2.2.1, hpipe.2.2.2.2.1,
        hj5 ▸ hpipe.2.2.2.2.2⟩
    · exact ⟨hpipe.1, hpipe.2.1, hpipe.2.2.1, hj5 ▸ hpipe.2.2.2⟩
    · exact ⟨hpipe.1, hpipe.2.1, hj5 ▸ hpipe.2.2⟩
  · by_cases hj7 : j.val = 7
    · fin_cases b
      · refine mkStep (d' := ⟨.wt 5, v⟩) (by simp [succ, hj7, pvDone])
          Paths2.path_entry_499_ok (by decide) ?_
        rw [nxo rfl, hpc]
        have hpc3 : Site.pc (.pv 0 j) + 1 = 2344 := by simp [Site.pc, hj7]
        change ∃ t', execPath [] L g Paths2.path_entry_499
          ⟨Site.pc (.pv 0 j) + 1, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧ _
        rw [hpc3]; exact pv0_7_path hst hpb hpipe.1 hpipe.2.1
      · refine mkHere (d' := ⟨.ce 4, v⟩) (by simp [succ, hj7, pvDone]) ?_
        exact ⟨by simp [PTX.next, hpc, Site.pc, hj7], rfl, rfl, rfl, hst, hpb,
          hpipe.1, hpipe.2.1, hpipe.2.2.1, hpipe.2.2.2.1, hpipe.2.2.2.2.1⟩
      · refine mkHere (d' := ⟨.wt 9, v⟩) (by simp [succ, hj7, pvDone]) ?_
        exact ⟨by simp [PTX.next, hpc, Site.pc, hj7], rfl, rfl, rfl, hst, hpb,
          hpipe.1, hpipe.2.1, hpipe.2.2.1⟩
      · refine mkHere (d' := ⟨.ce 9, v⟩) (by simp [succ, hj7, pvDone]) ?_
        exact ⟨by simp [PTX.next, hpc, Site.pc, hj7], rfl, rfl, rfl, hst, hpb, hpipe.1, hpipe.2.1⟩
    · have hmem : (b, j) ∈ pvStepPairs := by
        simp only [pvStepPairs, List.mem_flatMap, List.mem_map]
        refine ⟨b, List.mem_finRange b, j, ?_, rfl⟩
        fin_cases j <;> simp_all
      have hcore : corePath (pvStepSpec.tmpl (b, j)) = true := by
        fin_cases b <;> fin_cases j <;> decide
      have ha := pv_anchors b
      have hpv : PvRegs v b j.val true ⟨pc, regs, cf, 0, [], none⟩ := by
        fin_cases b
        · exact hpipe.2.2
        · exact hpipe.2.2.2.2.2
        · exact hpipe.2.2.2
        · exact hpipe.2.2
      obtain ⟨hg0, hen, hid, hd0, ha0, hb5, hb6, hb7, -⟩ := hpv
      rw [ha.2.2.2.2.2.1] at hb5; rw [ha.2.2.2.2.2.2.1] at hb6; rw [ha.2.2.2.2.2.2.2.1] at hb7
      refine mkStep (d' := ⟨.pv b (j + 1), v⟩) (by simp [succ, hj5, hj7])
        (unroll_table pvStepSpec_ok hmem) hcore ?_
      rw [nxo rfl, hpc]
      have hj1 : (j + 1).val = j.val + 1 := by
        have := j.isLt; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : j.val + 1 < 8)]
      have hpc' : Site.pc (.pv b j) + 3 = Site.pc (.pv b (j + 1)) := by
        fin_cases b <;> fin_cases j <;> simp_all [Site.pc]
      have hfr : ∀ (v1 v2 : Value) r, r ∈ ([1062, 1072, 1178, 2535, 6495, 7502, 7506, 7503, 1179,
          1180, 9632, 9624, 9625, 9626, 9627, 9628, 9629, 9630, 9631, 337, 7139, 1188, 2610, 2614,
          2615, 2618, 1190, 7204, 7205, 7206, 7207, 7208, 1191, 2568, 2602, 2595, 1192, 2572,
          1193, 2600, 1194, 2612, pvBase b, pvBase b + 1, pvBase b + 2, pvBase b + 3,
          pvBase b + 4, pvBase b + 5, pvBase b + 7] : List Nat) →
          toRegsOver [(pvBase b + 6, v1), (pvBase b + 8, v2)] regs r = regs r :=
        fun v1 v2 r hr => toRegsOver_of_fresh (m := [(pvBase b + 6, v1), (pvBase b + 8, v2)])
          (List.all_eq_true.mp (pvStep_fresh b) r hr) (base := regs)
      have hpv' : ∀ (lo : BitVec 64), lo = pvlo (pvB v b) (j + 1).val →
          PvRegs v b (j + 1).val true
            ⟨Site.pc (.pv b j) + 3,
             toRegsOver [(pvBase b + 6, w32 lo), (pvBase b + 8, desc lo)] regs,
             cf, 0, [], none⟩ := by
        intro lo hlo; subst hlo
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ha.1] at hg0 ⊢; exact (hfr _ _ _ (by simp)).trans hg0
        · rw [ha.2.1] at hen ⊢; exact (hfr _ _ _ (by simp)).trans hen
        · rw [ha.2.2.1] at hid ⊢; exact (hfr _ _ _ (by simp)).trans hid
        · rw [ha.2.2.2.1] at hd0 ⊢; exact (hfr _ _ _ (by simp)).trans hd0
        · rw [ha.2.2.2.2.1] at ha0 ⊢; exact (hfr _ _ _ (by simp)).trans ha0
        · rw [ha.2.2.2.2.2.1]; exact (hfr _ _ _ (by simp)).trans hb5
        · intro _; rw [ha.2.2.2.2.2.2.1]; simp [toRegsOver_cons]
        · rw [ha.2.2.2.2.2.2.2.1]; exact (hfr _ _ _ (by simp)).trans hb7
        · rw [ha.2.2.2.2.2.2.2.2]
          have hne : (pvBase b + 8 == pvBase b + 6) = false := by fin_cases b <;> decide
          simp [toRegsOver_cons, hne]
      have hstart' : ∀ v1 v2, StartRegs p L g ⟨Site.pc (.pv b j) + 3,
          toRegsOver [(pvBase b + 6, v1), (pvBase b + 8, v2)] regs, cf, 0, [], none⟩ :=
        fun v1 v2 => startRegs_frame hst fun r hr => hfr v1 v2 r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      have hpb' : ∀ v1 v2, PostBcastRegs L g v ⟨Site.pc (.pv b j) + 3,
          toRegsOver [(pvBase b + 6, v1), (pvBase b + 8, v2)] regs, cf, 0, [], none⟩ := by
        intro v1 v2
        exact postBcast_over hpb (by
          simp only [List.map_cons, List.map_nil]; fin_cases b <;> decide)
      have hpipe' : ∀ (lo : BitVec 64), lo = pvlo (pvB v b) (j + 1).val →
          PipeRegs p L g ⟨.pv b (j + 1), v⟩ ⟨Site.pc (.pv b j) + 3,
            toRegsOver [(pvBase b + 6, w32 lo), (pvBase b + 8, desc lo)] regs,
            cf, 0, [], none⟩ := by
        intro lo hlo
        fin_cases b
        · refine ⟨pipeLoopInv_over hpipe.1 (by simp only [List.map_cons, List.map_nil]; decide),
            ?_, hpv' lo hlo⟩
          have h := hpipe.2.1; rw [dstReg_s2 (pc := 2308) (r := 2595)] at h ⊢
          exact (hfr (w32 lo) (desc lo) _ (by simp)).trans h
        · refine ⟨pipeLoopInv_over hpipe.1 (by simp only [List.map_cons, List.map_nil]; decide),
            ?_, ?_, ?_, ?_, hpv' lo hlo⟩
          · have h := hpipe.2.1; rw [dstReg_s2 (pc := 2346) (r := 1192)] at h ⊢
            exact (hfr (w32 lo) (desc lo) _ (by simp)).trans h
          · have h := hpipe.2.2.1; rw [dstReg_s2 (pc := 2348) (r := 2572)] at h ⊢
            exact (hfr (w32 lo) (desc lo) _ (by simp)).trans h
          · have h := hpipe.2.2.2.1; rw [dstReg_s2 (pc := 2350) (r := 1193)] at h ⊢
            exact (hfr (w32 lo) (desc lo) _ (by simp)).trans h
          · have h := hpipe.2.2.2.2.1; rw [dstReg_s2 (pc := 2361) (r := 2600)] at h ⊢
            exact (hfr (w32 lo) (desc lo) _ (by simp)).trans h
        · refine ⟨pipeTailInv_over hpipe.1 (by simp only [List.map_cons, List.map_nil]; decide),
            ?_, ?_, hpv' lo hlo⟩
          · have h := hpipe.2.1; rw [dstReg_s2 (pc := 2543) (r := 1194)] at h ⊢
            exact (hfr (w32 lo) (desc lo) _ (by simp)).trans h
          · have h := hpipe.2.2.1; rw [dstReg_s2 (pc := 2559) (r := 2612)] at h ⊢
            exact (hfr (w32 lo) (desc lo) _ (by simp)).trans h
        · refine ⟨pipeTailInv_over hpipe.1 (by simp only [List.map_cons, List.map_nil]; decide),
            ?_, hpv' lo hlo⟩
          · have h := hpipe.2.1; rw [dstReg_s2 (pc := 2543) (r := 1194)] at h ⊢
            exact (hfr (w32 lo) (desc lo) _ (by simp)).trans h
      by_cases hjlt : j.val < 5
      · refine ⟨⟨Site.pc (.pv b j) + 3, toRegsOver [(pvBase b + 6,
        w32 (pvlo (pvB v b) (j + 1).val)),
            (pvBase b + 8, desc (pvlo (pvB v b) (j + 1).val))] regs, cf, 0, [], none⟩, ?_,
            hpc', rfl, rfl, rfl, hstart' _ _, hpb' _ _, hpipe' _ rfl⟩
        dsimp only [pvStepSpec]
        simp only [hjlt, ↓reduceIte]
        have hlo : addi (pvB v b) (128 * (j.val + 1)) = pvlo (pvB v b) (j + 1).val := by
          rw [hj1]; exact pvlo_eq (pvB v b) j hjlt
        have heq : ∃ t', execPath [] L g
            [(Site.pc (.pv b j) + 1, ⟨none, .int ⟨.add, .int .u 32, false, [some (pvBase b + 6)],
                [.reg (pvBase b + 5), .imm (128 * (j.val + 1))]⟩⟩),
             (Site.pc (.pv b j) + 2, ⟨none, .move ⟨.pack, .int .b 64, [some (pvBase b + 8)],
                [.reg (pvBase b + 6), .reg (pvBase b + 7)]⟩⟩)]
            ⟨Site.pc (.pv b j) + 1, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
            t' = ⟨Site.pc (.pv b j) + 3,
              toRegsOver [(pvBase b + 6, w32 (pvlo (pvB v b) (j + 1).val)),
                (pvBase b + 8, desc (pvlo (pvB v b) (j + 1).val))] regs, cf, 0, [], none⟩ := by
          fin_cases b <;> dsimp only [pvBase] at hb5 hb7 hlo ⊢ <;>
            (apply Exists.intro; constructor
             · pcc_mma [hb5, hb7, w32, dhi]
             · simp only [TState.mk.injEq, true_and, and_true]
               congr 1; simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
               exact ⟨by rw [← hlo], by rw [← hlo]⟩)
        obtain ⟨t', hx, rfl⟩ := heq; exact hx
      · have hj6 : j.val = 6 := by have := j.isLt; omega
        have hb6' := hb6 (by omega)
        refine ⟨⟨Site.pc (.pv b j) + 3, toRegsOver [(pvBase b + 6,
          w32 (pvlo (pvB v b) (j + 1).val)),
            (pvBase b + 8, desc (pvlo (pvB v b) (j + 1).val))] regs, cf, 0, [], none⟩, ?_,
            hpc', rfl, rfl, rfl, hstart' _ _, hpb' _ _, hpipe' _ rfl⟩
        dsimp only [pvStepSpec]
        simp only [hjlt, ↓reduceIte]
        have hlo : addi (pvlo (pvB v b) j.val) 128 = pvlo (pvB v b) (j + 1).val := by
          rw [hj1, hj6]; rfl
        have heq : ∃ t', execPath [] L g
            [(Site.pc (.pv b j) + 1, ⟨none, .int ⟨.add, .int .u 32, false, [some (pvBase b + 6)],
                [.reg (pvBase b + 6), .imm 128]⟩⟩),
             (Site.pc (.pv b j) + 2, ⟨none, .move ⟨.pack, .int .b 64, [some (pvBase b + 8)],
                [.reg (pvBase b + 6), .reg (pvBase b + 7)]⟩⟩)]
            ⟨Site.pc (.pv b j) + 1, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
            t' = ⟨Site.pc (.pv b j) + 3,
              toRegsOver [(pvBase b + 6, w32 (pvlo (pvB v b) (j + 1).val)),
                (pvBase b + 8, desc (pvlo (pvB v b) (j + 1).val))] regs, cf, 0, [], none⟩ := by
          fin_cases b <;> dsimp only [pvBase] at hb6' hb7 hlo ⊢ <;>
            (apply Exists.intro; constructor
             · pcc_mma [hb6', hb7, w32, dhi]
             · simp only [TState.mk.injEq, true_and, and_true]
               congr 1; simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
               exact ⟨by rw [← hlo], by rw [← hlo]⟩)
        obtain ⟨t', hx, rfl⟩ := heq; exact hx

/-! ## 9. `stepAt_wt` (all 10 `wt k`) and `stepAt_mw` (all 4 `mw b ld`) -/

private def wtLoopSpec : UnrollSpec (Fin 10) :=
  ⟨fun k => let pc := Site.pc (.wt k)
    [(pc + 1, ⟨some (wtPred k, false), .bra (pc + 3) true⟩),
     (pc + 2, ⟨none, .bra pc true⟩)], List.finRange 10⟩

private theorem wtLoopSpec_ok : checkUnrollCode kernel wtLoopSpec := chkS2 (by kernel_rfl)

private def mwLoopSpec : UnrollSpec (Fin 4) :=
  ⟨fun b => let pc := Site.pc (.mw b true)
    [(pc + 1, ⟨some (mwPred b, false), .bra (pc + 3) false⟩),
     (pc + 2, ⟨none, .bra pc false⟩)], List.finRange 4⟩

private theorem mwLoopSpec_ok : checkUnrollCode kernel mwLoopSpec := chkS2 (by kernel_rfl)

private def mwOkSpec : UnrollSpec (Fin 4) :=
  ⟨fun b => let pc := Site.pc (.mw b true); let r := pvBase b
    [(pc + 1, ⟨some (mwPred b, false), .bra (pc + 3) false⟩),
     (pc + 3, ⟨none, .int ⟨.add, .int .u 32, false, [some (r + 6)], [.reg (r + 6), .imm 128]⟩⟩),
     (pc + 4, ⟨none, .move ⟨.pack, .int .b 64, [some (r + 8)], [.reg (r + 6), .reg (r + 7)]⟩⟩)],
   List.finRange 4⟩

private theorem mwOkSpec_ok : checkUnrollCode kernel mwOkSpec := chkS2 (by kernel_rfl)

private theorem exec_wait_fail {L : Launch} {g pc pr : Nat} {uni : Bool}
    {regs : Nat → Option Value} {cf : Option Bool} :
    execPath [] L g
      [(pc + 1, ⟨some (pr, false), .bra (pc + 3) uni⟩), (pc + 2, ⟨none, .bra pc uni⟩)]
      ⟨pc + 1, toRegsOver [(pr, .pred false)] regs, cf, 0, [], none⟩ =
    some ⟨pc, toRegsOver [(pr, .pred false)] regs, cf, 0, [], none⟩ := by
  simp only [execPath, ↓reduceIte, execInstr, guardHolds, readReg, toRegsOver_cons,
    beq_self_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, PTX.skip,
    Op.isLocal, execLocalA, List.findSome?, execLocalRule, execLocal_bra, Option.bind,
    Nat.add_assoc, bne_self_eq_false]

private theorem exec_wait_ok {L : Launch} {g pc pr : Nat} {uni : Bool}
    {regs : Nat → Option Value} {cf : Option Bool} :
    execPath [] L g [(pc + 1, ⟨some (pr, false), .bra (pc + 3) uni⟩)]
      ⟨pc + 1, toRegsOver [(pr, .pred true)] regs, cf, 0, [], none⟩ =
    some ⟨pc + 3, toRegsOver [(pr, .pred true)] regs, cf, 0, [], none⟩ := by
  simp only [execPath, ↓reduceIte, execInstr, guardHolds, readReg, toRegsOver_cons,
    beq_self_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    Op.isLocal, execLocalA, List.findSome?, execLocalRule, execLocal_bra, Option.bind,
    Bool.bne_false]

private theorem wait_branch_table {k : Fin 10} :
    checkCodeTable kernel [(Site.pc (.wt k) + 1,
      ⟨some (wtPred k, false), .bra (Site.pc (.wt k) + 3) true⟩)] := by
  have h := unroll_table wtLoopSpec_ok (List.mem_finRange k)
  simp only [wtLoopSpec, checkCodeTable, List.map_cons, List.map_nil, List.cons.injEq] at h ⊢
  exact ⟨h.1, trivial⟩

private theorem wt_pred_fresh (k : Fin 10) :
    ([1062, 1072, 1178, 2535, 6495, 7502, 7506, 7503, 1179, 1180, 9632, 9624, 9625, 9626,
      9627, 9628, 9629, 9630, 9631, 337, 7139, 1188, 1189, 2562, 2536, 2537, 2563, 2564, 2574,
      2610, 2614, 2615, 2618, 1190, 7204, 7205, 7206, 7207, 7208, 1191, 2568, 2602, 2595, 1192,
      2572, 1193, 2571, 2600, 1194, 2609, 2612] : List Nat).all (freshFrom [wtPred k]) = true := by
  fin_cases k <;> decide

private theorem wt_fail_atD {p : Params} {L : Launch} {g : Nat} {k : Fin 10} {v : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g ⟨.wt k, v⟩ ⟨Site.pc (.wt k), regs, cf, 0, [], none⟩) :
    AtD p L g ⟨.wt k, v⟩
      ⟨Site.pc (.wt k), toRegsOver [(wtPred k, .pred false)] regs, cf, 0, [], none⟩ := by
  obtain ⟨-, -, -, -, hst, hpb, hpipe⟩ := hat
  have hfr : ∀ r ∈ ([1062, 1072, 1178, 2535, 6495, 7502, 7506, 7503, 1179, 1180, 9632, 9624,
      9625, 9626, 9627, 9628, 9629, 9630, 9631, 337, 7139, 1188, 1189, 2562, 2536, 2537, 2563,
      2564, 2574, 2610, 2614, 2615, 2618, 1190, 7204, 7205, 7206, 7207, 7208, 1191, 2568, 2602,
      2595, 1192, 2572, 1193, 2571, 2600, 1194, 2609, 2612] : List Nat),
      toRegsOver [(wtPred k, .pred false)] regs r = regs r :=
    fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp (wt_pred_fresh k) r hr)
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst fun r hr => hfr r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp),
    postBcast_over hpb (by simp only [List.map_cons, List.map_nil]; fin_cases k <;> decide), ?_⟩
  fin_cases k
  · obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hpipe
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [dstReg_s2 (pc := 1947) (r := 337)] at h1 ⊢; exact (hfr _ (by simp)).trans h1
    · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h2 ⊢; exact (hfr _ (by simp)).trans h2
    · rw [dstReg_s2 (pc := 2109) (r := 1188)] at h3 ⊢; exact (hfr _ (by simp)).trans h3
    · rw [dstReg_s2 (pc := 2139) (r := 1189)] at h4 ⊢; exact (hfr _ (by simp)).trans h4
    · rw [dstReg_s2 (pc := 2106) (r := 2562)] at h5 ⊢; exact (hfr _ (by simp)).trans h5
    · rw [dstReg_s2 (pc := 2140) (r := 2536)] at h6 ⊢; exact (hfr _ (by simp)).trans h6
  · obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := hpipe
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [dstReg_s2 (pc := 1947) (r := 337)] at h1 ⊢; exact (hfr _ (by simp)).trans h1
    · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h2 ⊢; exact (hfr _ (by simp)).trans h2
    · rw [dstReg_s2 (pc := 2109) (r := 1188)] at h3 ⊢; exact (hfr _ (by simp)).trans h3
    · rw [dstReg_s2 (pc := 2139) (r := 1189)] at h4 ⊢; exact (hfr _ (by simp)).trans h4
    · rw [dstReg_s2 (pc := 2106) (r := 2562)] at h5 ⊢; exact (hfr _ (by simp)).trans h5
    · rw [dstReg_s2 (pc := 2140) (r := 2536)] at h6 ⊢; exact (hfr _ (by simp)).trans h6
    · rw [dstReg_s2 (pc := 2144) (r := 2537)] at h7 ⊢; exact (hfr _ (by simp)).trans h7
  · obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩ := hpipe
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [dstReg_s2 (pc := 1947) (r := 337)] at h1 ⊢; exact (hfr _ (by simp)).trans h1
    · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h2 ⊢; exact (hfr _ (by simp)).trans h2
    · rw [dstReg_s2 (pc := 2109) (r := 1188)] at h3 ⊢; exact (hfr _ (by simp)).trans h3
    · rw [dstReg_s2 (pc := 2139) (r := 1189)] at h4 ⊢; exact (hfr _ (by simp)).trans h4
    · rw [dstReg_s2 (pc := 2106) (r := 2562)] at h5 ⊢; exact (hfr _ (by simp)).trans h5
    · rw [dstReg_s2 (pc := 2151) (r := 2564)] at h6 ⊢; exact (hfr _ (by simp)).trans h6
    · rw [dstReg_s2 (pc := 2152) (r := 2574)] at h7 ⊢; exact (hfr _ (by simp)).trans h7
    · rw [dstReg_s2 (pc := 2209) (r := 2563)] at h8 ⊢; exact (hfr _ (by simp)).trans h8
  · exact pipeLoopInv_over hpipe (by simp only [List.map_cons, List.map_nil]; decide)
  · exact pipeLoopInv_over hpipe (by simp only [List.map_cons, List.map_nil]; decide)
  · obtain ⟨hl, hs4, h1, h2, h3, h4⟩ := hpipe
    refine ⟨pipeLoopInv_over hl (by simp only [List.map_cons, List.map_nil]; decide),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [dstReg_s2 (pc := 2308) (r := 2595)] at hs4 ⊢; exact (hfr _ (by simp)).trans hs4
    · rw [dstReg_s2 (pc := 2346) (r := 1192)] at h1 ⊢; exact (hfr _ (by simp)).trans h1
    · rw [dstReg_s2 (pc := 2348) (r := 2572)] at h2 ⊢; exact (hfr _ (by simp)).trans h2
    · rw [dstReg_s2 (pc := 2350) (r := 1193)] at h3 ⊢; exact (hfr _ (by simp)).trans h3
    · rw [dstReg_s2 (pc := 2351) (r := 2571)] at h4 ⊢; exact (hfr _ (by simp)).trans h4
  · obtain ⟨hl, hs4, h1, h2, h3, h4⟩ := hpipe
    refine ⟨pipeLoopInv_over hl (by simp only [List.map_cons, List.map_nil]; decide),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [dstReg_s2 (pc := 2308) (r := 2595)] at hs4 ⊢; exact (hfr _ (by simp)).trans hs4
    · rw [dstReg_s2 (pc := 2346) (r := 1192)] at h1 ⊢; exact (hfr _ (by simp)).trans h1
    · rw [dstReg_s2 (pc := 2348) (r := 2572)] at h2 ⊢; exact (hfr _ (by simp)).trans h2
    · rw [dstReg_s2 (pc := 2350) (r := 1193)] at h3 ⊢; exact (hfr _ (by simp)).trans h3
    · rw [dstReg_s2 (pc := 2361) (r := 2600)] at h4 ⊢; exact (hfr _ (by simp)).trans h4
  · obtain ⟨ht, h1, h2⟩ := hpipe
    refine ⟨pipeTailInv_over ht (by simp only [List.map_cons, List.map_nil]; decide), ?_, ?_⟩
    · rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; exact (hfr _ (by simp)).trans h1
    · rw [dstReg_s2 (pc := 2544) (r := 2609)] at h2 ⊢; exact (hfr _ (by simp)).trans h2
  · obtain ⟨ht, h1, h2⟩ := hpipe
    refine ⟨pipeTailInv_over ht (by simp only [List.map_cons, List.map_nil]; decide), ?_, ?_⟩
    · rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; exact (hfr _ (by simp)).trans h1
    · rw [dstReg_s2 (pc := 2544) (r := 2609)] at h2 ⊢; exact (hfr _ (by simp)).trans h2
  · obtain ⟨ht, h1, h2⟩ := hpipe
    refine ⟨pipeTailInv_over ht (by simp only [List.map_cons, List.map_nil]; decide), ?_, ?_⟩
    · rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; exact (hfr _ (by simp)).trans h1
    · rw [dstReg_s2 (pc := 2559) (r := 2612)] at h2 ⊢; exact (hfr _ (by simp)).trans h2

private theorem stepAt_wt {p : Params} {L : Launch} {g : Nat} (k : Fin 10) (v : V) :
    SAt (code p L g) ⟨.wt k, v⟩ := by
  have hcode := unroll_code wtSiteSpec_ok (List.mem_finRange k) (List.mem_singleton.mpr rfl)
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  have hat0 := hat
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, hpipe⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨_, _, ok, _, he, rfl⟩ := fires_wait_cont hf
  cases ok with
  | false =>
    have hcore : corePath (wtLoopSpec.tmpl k) = true := by fin_cases k <;> decide
    refine mkStep (d' := ⟨.wt k, v⟩) (by simp [succ, he])
      (unroll_table wtLoopSpec_ok (List.mem_finRange k)) hcore ?_
    rw [nxs rfl]
    exact ⟨_, exec_wait_fail, wt_fail_atD hat0⟩
  | true =>
    have hbr_core : corePath [(Site.pc (.wt k) + 1,
        ⟨some (wtPred k, false), .bra (Site.pc (.wt k) + 3) true⟩)] = true := by
      fin_cases k <;> decide
    fin_cases k
    · refine mkStep (d' := ⟨.wt 1, v⟩) (by simp [succ, he, wtNext])
        (appT (wait_branch_table (k := 0)) Paths2.path_entry_467_ok) (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, wtPred]
      erw [execPath_append _ _ _ _ (exec_wait_ok (L := L) (g := g) (cf := cf))]
      have h2535 : regs 2535 = some (b32 L.sharedBase) := (startRegs_val hst).2.2.2.1
      apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_467, Site.pc, wtPred]; pcc_mma [h2535, b32]
      · obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hpipe
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at h1 ⊢; pf [h1]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h2 ⊢; pf [h2]
        · rw [dstReg_s2 (pc := 2109) (r := 1188)] at h3 ⊢; pf [h3]
        · rw [dstReg_s2 (pc := 2139) (r := 1189)] at h4 ⊢; pf [h4]
        · rw [dstReg_s2 (pc := 2106) (r := 2562)] at h5 ⊢; pf [h5]
        · rw [dstReg_s2 (pc := 2140) (r := 2536)] at h6 ⊢; pf [h6]
        · rw [dstReg_s2 (pc := 2144) (r := 2537)]; ppo [sbi, b32, addi, sbW, r32, i32]
    · refine mkStep (d' := ⟨.sh 0, v⟩) (by simp [succ, he, wtNext])
        (appT (wait_branch_table (k := 1)) Paths2.path_entry_470_ok) (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, wtPred]
      erw [execPath_append _ _ _ _ (exec_wait_ok (L := L) (g := g) (cf := cf))]
      have h1178 : regs 1178 = some (b32 (L.sharedBase + 68608)) := (startRegs_val hst).2.2.1
      apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_470, Site.pc, wtPred]; pcc_mma [h1178, b32]
      · obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, -⟩ := hpipe
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at h1 ⊢; pf [h1]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h2 ⊢; pf [h2]
        · rw [dstReg_s2 (pc := 2109) (r := 1188)] at h3 ⊢; pf [h3]
        · rw [dstReg_s2 (pc := 2139) (r := 1189)] at h4 ⊢; pf [h4]
        · rw [dstReg_s2 (pc := 2106) (r := 2562)] at h5 ⊢; pf [h5]
        · rw [dstReg_s2 (pc := 2140) (r := 2536)] at h6 ⊢; pf [h6]
        · rw [dstReg_s2 (pc := 2150) (r := 2560)]; ppo [w32, ori, andi, shru, r32, i32]
    · refine mkStep (d' := ⟨.sh 2, v⟩) (by simp [succ, he, wtNext])
        (appT (wait_branch_table (k := 2)) Paths2.path_entry_476_ok) (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, wtPred]
      erw [execPath_append _ _ _ _ (exec_wait_ok (L := L) (g := g) (cf := cf))]
      apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_476, Site.pc, wtPred]; pcc_mma []
      · obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩ := hpipe
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at h1 ⊢; pf [h1]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h2 ⊢; pf [h2]
        · rw [dstReg_s2 (pc := 2109) (r := 1188)] at h3 ⊢; pf [h3]
        · rw [dstReg_s2 (pc := 2139) (r := 1189)] at h4 ⊢; pf [h4]
        · rw [dstReg_s2 (pc := 2106) (r := 2562)] at h5 ⊢; pf [h5]
        · rw [dstReg_s2 (pc := 2151) (r := 2564)] at h6 ⊢; pf [h6]
        · rw [dstReg_s2 (pc := 2152) (r := 2574)] at h7 ⊢; pf [h7]
        · rw [dstReg_s2 (pc := 2209) (r := 2563)] at h8 ⊢; pf [h8]
        · rw [dstReg_s2 (pc := 2213) (r := 2565)]; ppo [w32, i32]
    · refine mkStep (d' := ⟨.wt 4, v⟩) (by simp [succ, he, wtNext])
        (wait_branch_table (k := 3)) hbr_core ?_
      rw [nxs rfl]
      exact ⟨_, exec_wait_ok, rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
        pipeLoopInv_over hpipe⟩
    · refine mkStep (d' := ⟨.sh 3, v⟩) (by simp [succ, he, wtNext])
        (appT (wait_branch_table (k := 4)) Paths2.path_entry_487_ok) (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, wtPred]
      erw [execPath_append _ _ _ _ (exec_wait_ok (L := L) (g := g) (cf := cf))]
      have h2535 : regs 2535 = some (b32 L.sharedBase) := (startRegs_val hst).2.2.2.1
      have h7207 : regs 7207 = some (w32 v.slot) := by
        rw [← dstReg_s2 (pc := 2280) (r := 7207)]; exact hpipe.2.2.2.2.2.2.2.2.2.2.2.1
      apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_487, Site.pc, wtPred]; pcc_mma [h2535, h7207, b32, w32]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          pipeLoopInv_over hpipe, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 2306) (r := 2582)]; ppo [w32, i32]
        · rw [dstReg_s2 (pc := 2305) (r := 2581)]
          ppo [w32, slotDesc, ori, andi, shru, add32, addi, shl, sbW, r32, i32,
            show min 15 32 = 15 by decide, show min 4 32 = 4 by decide]
    · refine mkStep (d' := ⟨.sh 6, v⟩) (by simp [succ, he, wtNext])
        (appT (wait_branch_table (k := 5)) Paths2.path_entry_502_ok) (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, wtPred]
      erw [execPath_append _ _ _ _ (exec_wait_ok (L := L) (g := g) (cf := cf))]
      have h2535 : regs 2535 = some (b32 L.sharedBase) := (startRegs_val hst).2.2.2.1
      obtain ⟨hl, hs4, h1, h2, h3, -⟩ := hpipe
      have h1192 : regs 1192 = some (w32 (slot1 v)) := by
        rw [← dstReg_s2 (pc := 2346) (r := 1192)]; exact h1
      apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_502, Site.pc, wtPred]; pcc_mma [h2535, h1192, b32, w32]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          pipeLoopInv_over hl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 2308) (r := 2595)] at hs4 ⊢; pf [hs4]
        · rw [dstReg_s2 (pc := 2346) (r := 1192)] at h1 ⊢; pf [h1]
        · rw [dstReg_s2 (pc := 2348) (r := 2572)] at h2 ⊢; pf [h2]
        · rw [dstReg_s2 (pc := 2350) (r := 1193)] at h3 ⊢; pf [h3]
        · rw [dstReg_s2 (pc := 2360) (r := 2592)]
          ppo [w32, slotDesc, ori, andi, shru, add32, addi, shl, sbW, r32, i32,
            show min 15 32 = 15 by decide, show min 4 32 = 4 by decide]
    · refine mkStep (d' := ⟨.sh 7, v⟩) (by simp [succ, he, wtNext])
        (appT (wait_branch_table (k := 6)) Paths2.path_entry_508_ok) (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, wtPred]
      erw [execPath_append _ _ _ _ (exec_wait_ok (L := L) (g := g) (cf := cf))]
      apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_508, Site.pc, wtPred]; pcc_mma []
      · obtain ⟨hl, hs4, h1, h2, h3, h4⟩ := hpipe
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          pipeLoopInv_over hl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 2346) (r := 1192)] at h1 ⊢; pf [h1]
        · rw [dstReg_s2 (pc := 2348) (r := 2572)] at h2 ⊢; pf [h2]
        · rw [dstReg_s2 (pc := 2350) (r := 1193)] at h3 ⊢; pf [h3]
        · rw [dstReg_s2 (pc := 2361) (r := 2600)] at h4 ⊢; pf [h4]
        · rw [dstReg_s2 (pc := 2308) (r := 2595)] at hs4 ⊢; pf [hs4]
        · rw [dstReg_s2 (pc := 2422) (r := 2597)]; ppo [w32, i32]
    · refine mkStep (d' := ⟨.wt 8, v⟩) (by simp [succ, he, wtNext])
        (wait_branch_table (k := 7)) hbr_core ?_
      rw [nxs rfl]
      obtain ⟨ht, h1, h2⟩ := hpipe
      refine ⟨_, exec_wait_ok, rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
        pipeTailInv_over ht, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; pf [h1]
      · rw [dstReg_s2 (pc := 2544) (r := 2609)] at h2 ⊢; pf [h2]
    · refine mkStep (d' := ⟨.sh 9, v⟩) (by simp [succ, he, wtNext])
        (appT (wait_branch_table (k := 8)) Paths2.path_entry_533_ok) (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, wtPred]
      erw [execPath_append _ _ _ _ (exec_wait_ok (L := L) (g := g) (cf := cf))]
      have h2535 : regs 2535 = some (b32 L.sharedBase) := (startRegs_val hst).2.2.2.1
      obtain ⟨ht, h1, -⟩ := hpipe
      have h7207 : regs 7207 = some (w32 v.slot) := by
        rw [← dstReg_s2 (pc := 2280) (r := 7207)]; exact ht.2.2.2.2.2.2.2.2.1
      apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_533, Site.pc, wtPred]; pcc_mma [h2535, h7207, b32, w32]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          pipeTailInv_over ht, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; pf [h1]
        · rw [dstReg_s2 (pc := 2557) (r := 2626)]; ppo [w32, i32]
        · rw [dstReg_s2 (pc := 2556) (r := 2625)]
          ppo [w32, slotDesc, ori, andi, shru, add32, addi, shl, sbW, r32, i32,
            show min 15 32 = 15 by decide, show min 4 32 = 4 by decide]
    · refine mkStep (d' := ⟨.sh 12, v⟩) (by simp [succ, he, wtNext])
        (appT (wait_branch_table (k := 9)) Paths2.path_entry_547_ok) (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, wtPred]
      erw [execPath_append _ _ _ _ (exec_wait_ok (L := L) (g := g) (cf := cf))]
      apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_547, Site.pc, wtPred]; pcc_mma []
      · obtain ⟨ht, h1, h2⟩ := hpipe
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          pipeTailInv_over ht, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; pf [h1]
        · rw [dstReg_s2 (pc := 2559) (r := 2612)] at h2 ⊢; pf [h2]
        · rw [dstReg_s2 (pc := 2598) (r := 2628)]; ppo [w32, i32]

private theorem exec_guard_skip {L : Launch} {g pc grd : Nat} {op : Op}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hg : regs grd = some (.pred false)) :
    execPath [] L g [(pc, ⟨some (grd, false), op⟩)] ⟨pc, regs, cf, 0, [], none⟩ =
    some ⟨pc + 1, regs, cf, 0, [], none⟩ := by
  simp only [execPath, ↓reduceIte, execInstr, guardHolds, readReg, hg,
    bind, Except.bind, pure, Except.pure, PTX.skip, Option.bind, bne_self_eq_false]

private theorem truncBits_idem (x : BitVec 64) : truncBits 32 (truncBits 32 x) = truncBits 32 x :=
  by
  simp only [truncBits, BitVec.toNat_ofNat]; congr 1; omega

private theorem execPath_two {L : Launch} {g pc1 pc2 : Nat} {i1 i2 : Instr} {t t1 t2 : TState}
    (hp1 : t.pc = pc1) (h1 : execInstr [] L g i1 t = some t1)
    (hp2 : t1.pc = pc2) (h2 : execInstr [] L g i2 t1 = some t2) :
    execPath [] L g [(pc1, i1), (pc2, i2)] t = some t2 := by
  simp only [execPath, hp1, hp2, ↓reduceIte, h1, h2, Option.bind_some]

private theorem qd_dst (k : Fin 8) : dstRegAt (1917 + 2 * k.val) = 9624 + k.val := by
  fin_cases k
  · exact dstReg_s1 (pc := 1917) (r := 9624)
  · exact dstReg_s1 (pc := 1919) (r := 9625)
  · exact dstReg_s2 (pc := 1921) (r := 9626)
  · exact dstReg_s2 (pc := 1923) (r := 9627)
  · exact dstReg_s2 (pc := 1925) (r := 9628)
  · exact dstReg_s2 (pc := 1927) (r := 9629)
  · exact dstReg_s2 (pc := 1929) (r := 9630)
  · exact dstReg_s2 (pc := 1931) (r := 9631)

private theorem postBcast_frame {L : Launch} {g pc pc' : Nat} {v : V}
    {regs regs' : Nat → Option Value} {cf : Option Bool}
    (hpb : PostBcastRegs L g v ⟨pc, regs, cf, 0, [], none⟩)
    (hfr : ∀ r ∈ ([1179, 1180, 9632, 9624, 9625, 9626, 9627, 9628, 9629, 9630, 9631] : List Nat),
      regs' r = regs r) :
    PostBcastRegs L g v ⟨pc', regs', cf, 0, [], none⟩ := by
  obtain ⟨a1, a2, a3, a4⟩ := hpb
  refine ⟨?_, ?_, ?_, fun k => ?_⟩
  · rw [dstReg_s1 (pc := 1911) (r := 1179)] at a1 ⊢; exact (hfr _ (by simp)).trans a1
  · rw [dstReg_s2 (pc := 1934) (r := 1180)] at a2 ⊢; exact (hfr _ (by simp)).trans a2
  · rw [dstReg_s2 (pc := 1932) (r := 9632)] at a3 ⊢; exact (hfr _ (by simp)).trans a3
  · have hk := a4 k; rw [qd_dst k] at hk ⊢
    fin_cases k <;> exact (hfr _ (by simp)).trans hk

private theorem exec_unpack64 {L : Launch} {g pc d1 d2 src : Nat} {w : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool} (_hd : d1 ≠ d2)
    (hsrc : regs src = some (.bits 64 w)) :
    execInstr [] L g ⟨none, .move ⟨.unpack, .int .b 64, [some d1, some d2], [.reg src]⟩⟩
      ⟨pc, regs, cf, 0, [], none⟩ =
    some ⟨pc + 1, toRegsOver [(d2, w32 (truncBits 32 (BitVec.ofNat 64 (w.toNat / 2 ^ 32)))),
      (d1, w32 (truncBits 32 w))] regs, cf, 0, [], none⟩ := by
  have hrule : (Op.move ⟨.unpack, .int .b 64, [some d1, some d2], [.reg src]⟩).rule =
      some .threadMove := rfl
  apply execInstr_unguarded rfl
    (by simp [Op.isLocal, Op.varyingSregs, List.filterMap, Opnd.varying?, List.isEmpty])
  simp only [execLocalA, List.findSome?, execLocalRule, execLocal, hrule,
    execMove, DType.width, readValue, readReg, hsrc, bind, Except.bind, pure, Except.pure,
    Value.bytes, ↓reduceIte, splitValue, PTX.next, setReg, Except.ok.injEq, TState.mk.injEq,
    true_and, and_true]
  funext r; simp only [Function.update_apply, toRegsOver_cons, toRegsOver_nil, beq_iff_eq, w32]

private theorem exec_add32_imm {L : Launch} {g pc dst src : Nat} {x : BitVec 64} {imm : Int}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hsrc : regs src = some (w32 x)) :
    execInstr [] L g ⟨none, .int ⟨.add, .int .s 32, false, [some dst], [.reg src, .imm imm]⟩⟩
      ⟨pc, regs, cf, 0, [], none⟩ =
    some ⟨pc + 1, toRegsOver [(dst, w32 (addi x imm))] regs, cf, 0, [], none⟩ := by
  have hrule : (Op.int ⟨.add, .int .s 32, false, [some dst], [.reg src, .imm imm]⟩).rule =
      some .threadInt := rfl
  apply execInstr_unguarded rfl
    (by simp [Op.isLocal, Op.varyingSregs, List.filterMap, Opnd.varying?, List.isEmpty])
  simp only [execLocalA, List.findSome?, execLocalRule, execLocal, hrule,
    execInt, DType.width, readBits, readValue, readReg, hsrc, bind, Except.bind,
    pure, Except.pure, PTX.next, setReg, Except.ok.injEq, TState.mk.injEq, true_and, and_true,
    w32, addi, r32, i32]
  funext r; simp only [Function.update_apply, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]

private theorem exec_add32u_imm {L : Launch} {g pc dst src : Nat} {x : BitVec 64} {imm : Int}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hsrc : regs src = some (w32 x)) :
    execInstr [] L g ⟨none, .int ⟨.add, .int .u 32, false, [some dst], [.reg src, .imm imm]⟩⟩
      ⟨pc, regs, cf, 0, [], none⟩ =
    some ⟨pc + 1, toRegsOver [(dst, w32 (addi x imm))] regs, cf, 0, [], none⟩ := by
  have hrule : (Op.int ⟨.add, .int .u 32, false, [some dst], [.reg src, .imm imm]⟩).rule =
      some .threadInt := rfl
  apply execInstr_unguarded rfl
    (by simp [Op.isLocal, Op.varyingSregs, List.filterMap, Opnd.varying?, List.isEmpty])
  simp only [execLocalA, List.findSome?, execLocalRule, execLocal, hrule,
    execInt, DType.width, readBits, readValue, readReg, hsrc, bind, Except.bind,
    pure, Except.pure, PTX.next, setReg, Except.ok.injEq, TState.mk.injEq, true_and, and_true,
    w32, addi, r32, i32]
  funext r; simp only [Function.update_apply, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]

private theorem exec_pack64 {L : Launch} {g pc dst s1 s2 : Nat} {lo hi : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (h1 : regs s1 = some (w32 lo)) (h2 : regs s2 = some (w32 hi)) :
    execInstr [] L g ⟨none, .move ⟨.pack, .int .b 64, [some dst], [.reg s1, .reg s2]⟩⟩
      ⟨pc, regs, cf, 0, [], none⟩ =
    some ⟨pc + 1, toRegsOver [(dst, .bits 64 (lo ||| hi <<< 32))] regs,
      cf, 0, [], none⟩ := by
  have hrule : (Op.move ⟨.pack, .int .b 64, [some dst], [.reg s1, .reg s2]⟩).rule =
      some .threadMove := rfl
  apply execInstr_unguarded rfl
    (by simp [Op.isLocal, Op.varyingSregs, List.filterMap, Opnd.varying?, List.isEmpty])
  simp only [execLocalA, List.findSome?, execLocalRule, execLocal, hrule,
    execMove, DType.width, readValue, readReg, h1, h2, bind, Except.bind, pure, Except.pure,
    Value.bytes, ↓reduceIte, joinValue, PTX.next, setReg, Except.ok.injEq, TState.mk.injEq,
    true_and, and_true, w32]
  funext r; simp only [Function.update_apply, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
  split_ifs <;> first | omega | rfl

private theorem mw_pred_fresh (b : Fin 4) :
    ([1062, 1072, 1178, 2535, 6495, 7502, 7506, 7503, 1179, 1180, 9632, 9624, 9625, 9626,
      9627, 9628, 9629, 9630, 9631, 337, 7139, 1188, 2610, 2614, 2615, 2618, 1190, 7204,
      7205, 7206, 7207, 7208, 1191, 2568, 2602, 2595, 1192, 2572, 1193, 2600, 1194, 2612,
      pvBase b + 1, pvBase b, pvBase b + 2, pvBase b + 3, pvBase b + 4, pvBase b + 5,
      pvBase b + 6, pvBase b + 7, pvBase b + 8] : List Nat).all (freshFrom [mwPred b]) = true := by
  fin_cases b <;> decide

private theorem mw_fail_atD {p : Params} {L : Launch} {g : Nat} {b : Fin 4} {ld : Bool} {v : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g ⟨.mw b ld, v⟩ ⟨Site.pc (.mw b ld), regs, cf, 0, [], none⟩) :
    AtD p L g ⟨.mw b ld, v⟩
      ⟨Site.pc (.mw b ld), toRegsOver [(mwPred b, .pred false)] regs, cf, 0, [], none⟩ := by
  obtain ⟨-, -, -, -, hst, hpb, hpipe⟩ := hat
  have hfr : ∀ r ∈ ([1062, 1072, 1178, 2535, 6495, 7502, 7506, 7503, 1179, 1180, 9632, 9624,
      9625, 9626, 9627, 9628, 9629, 9630, 9631, 337, 7139, 1188, 2610, 2614, 2615, 2618, 1190,
      7204, 7205, 7206, 7207, 7208, 1191, 2568, 2602, 2595, 1192, 2572, 1193, 2600, 1194, 2612,
      pvBase b + 1, pvBase b, pvBase b + 2, pvBase b + 3, pvBase b + 4, pvBase b + 5,
      pvBase b + 6, pvBase b + 7, pvBase b + 8] : List Nat),
      toRegsOver [(mwPred b, .pred false)] regs r = regs r :=
    fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp (mw_pred_fresh b) r hr)
  have hpv : PvRegs v b 5 ld ⟨Site.pc (.mw b ld), regs, cf, 0, [], none⟩ →
      PvRegs v b 5 ld
        ⟨Site.pc (.mw b ld), toRegsOver [(mwPred b, .pred false)] regs, cf, 0, [], none⟩ := by
    intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩ := pv_anchors b
    dsimp only [PvRegs]
    rw [ha1] at h1 ⊢; rw [ha2] at h2 ⊢; rw [ha3] at h3 ⊢; rw [ha4] at h4 ⊢; rw [ha5] at h5 ⊢
    rw [ha6] at h6 ⊢; rw [ha7] at h7 ⊢; rw [ha8] at h8 ⊢; rw [ha9] at h9 ⊢
    exact ⟨(hfr _ (by simp)).trans h1, (hfr _ (by simp)).trans h2, (hfr _ (by simp)).trans h3,
      (hfr _ (by simp)).trans h4, (hfr _ (by simp)).trans h5, (hfr _ (by simp)).trans h6,
      fun h0 => (hfr _ (by simp)).trans (h7 h0), (hfr _ (by simp)).trans h8,
      (hfr _ (by simp)).trans h9⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst fun r hr => hfr r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp),
    postBcast_over hpb (by simp only [List.map_cons, List.map_nil]; fin_cases b <;> decide), ?_⟩
  fin_cases b
  · obtain ⟨hl, hs4, hp⟩ := hpipe
    refine ⟨pipeLoopInv_over hl (by simp only [List.map_cons, List.map_nil]; decide), ?_, hpv hp⟩
    rw [dstReg_s2 (pc := 2308) (r := 2595)] at hs4 ⊢; exact (hfr _ (by simp)).trans hs4
  · obtain ⟨hl, h1, h2, h3, h4, hp⟩ := hpipe
    refine ⟨pipeLoopInv_over hl (by simp only [List.map_cons, List.map_nil]; decide),
      ?_, ?_, ?_, ?_, hpv hp⟩
    · rw [dstReg_s2 (pc := 2346) (r := 1192)] at h1 ⊢; exact (hfr _ (by simp)).trans h1
    · rw [dstReg_s2 (pc := 2348) (r := 2572)] at h2 ⊢; exact (hfr _ (by simp)).trans h2
    · rw [dstReg_s2 (pc := 2350) (r := 1193)] at h3 ⊢; exact (hfr _ (by simp)).trans h3
    · rw [dstReg_s2 (pc := 2361) (r := 2600)] at h4 ⊢; exact (hfr _ (by simp)).trans h4
  · obtain ⟨ht, h1, h2, hp⟩ := hpipe
    refine ⟨pipeTailInv_over ht (by simp only [List.map_cons, List.map_nil]; decide),
      ?_, ?_, hpv hp⟩
    · rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; exact (hfr _ (by simp)).trans h1
    · rw [dstReg_s2 (pc := 2559) (r := 2612)] at h2 ⊢; exact (hfr _ (by simp)).trans h2
  · obtain ⟨ht, h1, hp⟩ := hpipe
    refine ⟨pipeTailInv_over ht (by simp only [List.map_cons, List.map_nil]; decide), ?_, hpv hp⟩
    rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; exact (hfr _ (by simp)).trans h1

private theorem mw_ok_exec {L : Launch} {g : Nat} {b : Fin 4} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hb6 : regs (pvBase b + 6) = some (w32 x))
    (hb7 : regs (pvBase b + 7) = some (w32 dhi)) :
    execPath [] L g (mwOkSpec.tmpl b)
      ⟨Site.pc (.mw b true) + 1, toRegsOver [(mwPred b, .pred true)] regs, cf, 0, [], none⟩ =
    some ⟨Site.pc (.pv b 6),
      toRegsOver [(pvBase b + 6, w32 (addi x 128)), (pvBase b + 8, desc (addi x 128)),
        (mwPred b, .pred true)] regs, cf, 0, [], none⟩ := by
  have heq : ∃ t', execPath [] L g (mwOkSpec.tmpl b)
      ⟨Site.pc (.mw b true) + 1, toRegsOver [(mwPred b, .pred true)] regs, cf, 0, [], none⟩ =
      some t' ∧
      t' = ⟨Site.pc (.pv b 6),
        toRegsOver [(pvBase b + 6, w32 (addi x 128)), (pvBase b + 8, desc (addi x 128)),
          (mwPred b, .pred true)] regs, cf, 0, [], none⟩ := by
    fin_cases b <;> dsimp only [mwOkSpec, mwPred, pvBase, Site.pc] at hb6 hb7 ⊢ <;>
      (simp only [Nat.reduceAdd] at hb6 hb7
       apply Exists.intro; constructor
       · pcc_mma [hb6, hb7, w32, dhi]
       · simp only [TState.mk.injEq, and_true]; rfl)
  obtain ⟨t', hx, rfl⟩ := heq; exact hx

private theorem stepAt_mw {p : Params} {L : Launch} {g : Nat} (b : Fin 4) (ld : Bool) (v : V) :
    SAt (code p L g) ⟨.mw b ld, v⟩ := by
  have hcode := unroll_code mwSiteSpec_ok (List.mem_finRange b) (List.mem_singleton.mpr rfl)
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  have hat0 := hat
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, hpipe⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨_, _, ok, _, he, rfl⟩ := fires_wait_cont hf
  cases ok with
  | false =>
    have hcore : corePath (mwLoopSpec.tmpl b) = true := by fin_cases b <;> decide
    refine mkStep (d' := ⟨.mw b ld, v⟩) (by simp [succ, he])
      (unroll_table mwLoopSpec_ok (List.mem_finRange b)) hcore ?_
    rw [nxs rfl]
    exact ⟨_, exec_wait_fail, mw_fail_atD hat0⟩
  | true =>
    have hpv_regs : PvRegs v b 5 ld ⟨Site.pc (.mw b ld), regs, cf, 0, [], none⟩ := by
      fin_cases b
      · exact hpipe.2.2
      · exact hpipe.2.2.2.2.2
      · exact hpipe.2.2.2
      · exact hpipe.2.2
    obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩ := pv_anchors b
    have hgrd : regs (pvBase b) = some (.pred ld) := by rw [← ha1]; exact hpv_regs.1
    have hb6 : regs (pvBase b + 6) = some (w32 (pvlo (pvB v b) 5)) := by
      rw [← ha7]; exact hpv_regs.2.2.2.2.2.2.1 (by omega)
    have hb7 : regs (pvBase b + 7) = some (w32 dhi) := by
      rw [← ha8]; exact hpv_regs.2.2.2.2.2.2.2.1
    have hmw_ok := mw_ok_exec (L := L) (g := g) (cf := cf) hb6 hb7
    have hmw_tbl : checkCodeTable kernel (mwOkSpec.tmpl b) :=
      unroll_table mwOkSpec_ok (List.mem_finRange b)
    have hmw_core : corePath (mwOkSpec.tmpl b) = true := by fin_cases b <;> decide
    cases ld with
    | true =>
      refine mkStep (d' := ⟨.pv b 6, v⟩) (by simp [succ, he]) hmw_tbl hmw_core ?_
      rw [nxs rfl]
      refine ⟨_, hmw_ok, rfl, rfl, rfl, rfl,
        startRegs_over hst (by simp only [List.map_cons, List.map_nil]; fin_cases b <;> decide),
        postBcast_over hpb (by simp only [List.map_cons, List.map_nil]; fin_cases b <;> decide), ?_⟩
      have hfr : ∀ r ∈ ([1192, 2572, 1193, 2600, 2595, 1194, 2612,
          pvBase b + 1, pvBase b, pvBase b + 2, pvBase b + 3, pvBase b + 4, pvBase b + 5,
          pvBase b + 7] : List Nat),
          toRegsOver [(pvBase b + 6, w32 (addi (pvlo (pvB v b) 5) 128)),
            (pvBase b + 8, desc (addi (pvlo (pvB v b) 5) 128)),
            (mwPred b, .pred true)] regs r = regs r := fun r hr =>
        toRegsOver_of_fresh (List.all_eq_true.mp (by
          simp only [List.map_cons, List.map_nil]; fin_cases b <;> decide) r hr)
      have hpv' : PvRegs v b 6 true ⟨Site.pc (.pv b 6),
          toRegsOver [(pvBase b + 6, w32 (addi (pvlo (pvB v b) 5) 128)),
            (pvBase b + 8, desc (addi (pvlo (pvB v b) 5) 128)),
            (mwPred b, .pred true)] regs, cf, 0, [], none⟩ := by
        obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, -⟩ := hpv_regs
        dsimp only [PvRegs]
        rw [ha1] at h1 ⊢; rw [ha2] at h2 ⊢; rw [ha3] at h3 ⊢; rw [ha4] at h4 ⊢; rw [ha5] at h5 ⊢
        rw [ha6] at h6 ⊢; rw [ha7]; rw [ha8] at h8 ⊢; rw [ha9]
        refine ⟨(hfr _ (by simp)).trans h1, (hfr _ (by simp)).trans h2,
          (hfr _ (by simp)).trans h3, (hfr _ (by simp)).trans h4,
          (hfr _ (by simp)).trans h5, (hfr _ (by simp)).trans h6,
          fun _ => ?_, (hfr _ (by simp)).trans h8, ?_⟩
        · have : pvlo (pvB v b) 6 = addi (pvlo (pvB v b) 5) 128 := rfl
          rw [this]; simp only [toRegsOver_cons, beq_self_eq_true, ↓reduceIte]
        · have : pvlo (pvB v b) 6 = addi (pvlo (pvB v b) 5) 128 := rfl
          rw [this]; simp only [toRegsOver_cons, beq_self_eq_true, ↓reduceIte]
          have hne : (pvBase b + 8 == pvBase b + 6) = false := by fin_cases b <;> decide
          simp [hne]
      fin_cases b
      · obtain ⟨hl, hs4, -⟩ := hpipe
        refine ⟨pipeLoopInv_over hl (by simp only [List.map_cons, List.map_nil]; decide), ?_, hpv'⟩
        rw [dstReg_s2 (pc := 2308) (r := 2595)] at hs4 ⊢; exact (hfr _ (by simp)).trans hs4
      · obtain ⟨hl, h1, h2, h3, h4, -⟩ := hpipe
        refine ⟨pipeLoopInv_over hl (by simp only [List.map_cons, List.map_nil]; decide),
          ?_, ?_, ?_, ?_, hpv'⟩
        · rw [dstReg_s2 (pc := 2346) (r := 1192)] at h1 ⊢; exact (hfr _ (by simp)).trans h1
        · rw [dstReg_s2 (pc := 2348) (r := 2572)] at h2 ⊢; exact (hfr _ (by simp)).trans h2
        · rw [dstReg_s2 (pc := 2350) (r := 1193)] at h3 ⊢; exact (hfr _ (by simp)).trans h3
        · rw [dstReg_s2 (pc := 2361) (r := 2600)] at h4 ⊢; exact (hfr _ (by simp)).trans h4
      · obtain ⟨ht, h1, h2, -⟩ := hpipe
        refine ⟨pipeTailInv_over ht (by simp only [List.map_cons, List.map_nil]; decide),
          ?_, ?_, hpv'⟩
        · rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; exact (hfr _ (by simp)).trans h1
        · rw [dstReg_s2 (pc := 2559) (r := 2612)] at h2 ⊢; exact (hfr _ (by simp)).trans h2
      · obtain ⟨ht, h1, -⟩ := hpipe
        refine ⟨pipeTailInv_over ht (by simp only [List.map_cons, List.map_nil]; decide), ?_, hpv'⟩
        rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; exact (hfr _ (by simp)).trans h1
    | false =>
      have hskip6_tbl : checkCodeTable kernel (pvSiteSpec.tmpl (b, 6)) :=
        unroll_table pvSiteSpec_ok (List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
          List.mem_map.mpr ⟨6, List.mem_finRange 6, rfl⟩⟩)
      have hstep6_tbl : checkCodeTable kernel (pvStepSpec.tmpl (b, 6)) :=
        unroll_table pvStepSpec_ok (List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
          List.mem_map.mpr ⟨6, by decide, rfl⟩⟩)
      have hskip7_tbl : checkCodeTable kernel (pvSiteSpec.tmpl (b, 7)) :=
        unroll_table pvSiteSpec_ok (List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
          List.mem_map.mpr ⟨7, List.mem_finRange 7, rfl⟩⟩)
      let pSkip := mwOkSpec.tmpl b ++ pvSiteSpec.tmpl (b, 6) ++
        pvStepSpec.tmpl (b, 6) ++ pvSiteSpec.tmpl (b, 7)
      have hpSkip_tbl : checkCodeTable kernel pSkip :=
        appT (appT (appT hmw_tbl hskip6_tbl) hstep6_tbl) hskip7_tbl
      have hpSkip_core : corePath pSkip = true := by
        dsimp only [pSkip]; fin_cases b <;> decide
      let m1 : List (Nat × Value) :=
        [(pvBase b + 6, w32 (addi (pvlo (pvB v b) 5) 128)),
         (pvBase b + 8, desc (addi (pvlo (pvB v b) 5) 128)),
         (mwPred b, .pred true)]
      have hgrd1 : toRegsOver m1 regs (pvBase b) = some (.pred false) := by
        rw [toRegsOver_of_fresh (by
          simp only [m1, List.map_cons, List.map_nil]; fin_cases b <;> decide)]; exact hgrd
      have hb6_1 : toRegsOver m1 regs (pvBase b + 6) =
          some (w32 (addi (pvlo (pvB v b) 5) 128)) := by
        dsimp only [m1]; simp only [toRegsOver_cons, beq_self_eq_true, ↓reduceIte]
      have hb7_1 : toRegsOver m1 regs (pvBase b + 7) = some (w32 dhi) := by
        rw [toRegsOver_of_fresh (by
          simp only [m1, List.map_cons, List.map_nil]; fin_cases b <;> decide)]; exact hb7
      have hstep6_exec : execPath [] L g (pvStepSpec.tmpl (b, 6))
          ⟨Site.pc (.pv b 6) + 1, toRegsOver m1 regs, cf, 0, [], none⟩ =
          some ⟨Site.pc (.pv b 7),
            toRegsOver [(pvBase b + 6, w32 (addi (addi (pvlo (pvB v b) 5) 128) 128)),
              (pvBase b + 8, desc (addi (addi (pvlo (pvB v b) 5) 128) 128))]
              (toRegsOver m1 regs), cf, 0, [], none⟩ := by
        have hpc67 : Site.pc (.pv b 6) + 3 = Site.pc (.pv b 7) := by fin_cases b <;> decide
        dsimp only [pvStepSpec]
        simp only [show ¬(6 : Fin 8).val < 5 by decide, ↓reduceIte]
        have hx1 := exec_add32u_imm (L := L) (g := g) (pc := Site.pc (.pv b 6) + 1)
          (dst := pvBase b + 6) (imm := 128) (cf := cf) hb6_1
        set rg1 := toRegsOver
          [(pvBase b + 6, w32 (addi (addi (pvlo (pvB v b) 5) 128) 128))] (toRegsOver m1 regs)
        have h6_1 : rg1 (pvBase b + 6) =
            some (w32 (addi (addi (pvlo (pvB v b) 5) 128) 128)) := by
          simp only [rg1, toRegsOver_cons, beq_self_eq_true, ↓reduceIte]
        have h7_1 : rg1 (pvBase b + 7) = some (w32 dhi) := by
          simp only [rg1, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
          split_ifs <;> first | exact hb7_1 | omega
        have hx2 := exec_pack64 (L := L) (g := g) (pc := Site.pc (.pv b 6) + 2)
          (dst := pvBase b + 8) (cf := cf) h6_1 h7_1
        have h12 : Site.pc (.pv b 6) + 1 + 1 = Site.pc (.pv b 6) + 2 := by omega
        have h23 : Site.pc (.pv b 6) + 2 + 1 = Site.pc (.pv b 7) := by omega
        rw [execPath_two rfl hx1 h12 hx2]
        congr 1; simp only [h23, TState.mk.injEq, true_and, and_true]
        funext reg
        simp only [rg1, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
        split_ifs <;> first | omega | rfl
      let m2 : List (Nat × Value) :=
        [(pvBase b + 6, w32 (addi (addi (pvlo (pvB v b) 5) 128) 128)),
         (pvBase b + 8, desc (addi (addi (pvlo (pvB v b) 5) 128) 128))]
      have hgrd2 : toRegsOver m2 (toRegsOver m1 regs) (pvBase b) = some (.pred false) := by
        rw [toRegsOver_of_fresh (by
          simp only [m2, List.map_cons, List.map_nil]; fin_cases b <;> decide)]; exact hgrd1
      have hpSkip_exec : execPath [] L g pSkip
          ⟨Site.pc (.mw b false) + 1, toRegsOver [(mwPred b, .pred true)] regs, cf, 0, [], none⟩ =
          some ⟨Site.pc (.pv b 7) + 1, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ := by
        dsimp only [pSkip]
        simp only [List.append_assoc]
        erw [execPath_append _ _ _ _ hmw_ok, execPath_append _ _ _ _ (exec_guard_skip hgrd1),
            execPath_append _ _ _ _ hstep6_exec, exec_guard_skip hgrd2]
      have hst1 : StartRegs p L g
          ⟨Site.pc (.pv b 7) + 1, toRegsOver m1 regs, cf, 0, [], none⟩ :=
        startRegs_over hst (by simp only [m1, List.map_cons, List.map_nil]; fin_cases b <;> decide)
      have hst2 : StartRegs p L g
          ⟨Site.pc (.pv b 7) + 1, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ :=
        startRegs_over hst1 (by simp only [m2, List.map_cons, List.map_nil]; fin_cases b <;> decide)
      have hpb1 : PostBcastRegs L g v
          ⟨Site.pc (.pv b 7) + 1, toRegsOver m1 regs, cf, 0, [], none⟩ :=
        postBcast_over hpb (by simp only [m1, List.map_cons, List.map_nil]; fin_cases b <;> decide)
      have hpb2 : PostBcastRegs L g v
          ⟨Site.pc (.pv b 7) + 1, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ :=
        postBcast_over hpb1 (by simp only [m2, List.map_cons, List.map_nil]; fin_cases b <;> decide)
      have hfr2 : ∀ r ∈ ([1192, 2572, 1193, 2600, 2595, 1194, 2612] : List Nat),
          toRegsOver m2 (toRegsOver m1 regs) r = regs r := fun r hr => by
        rw [toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [m2, List.map_cons, List.map_nil]; fin_cases b <;> decide) r hr),
            toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [m1, List.map_cons, List.map_nil]; fin_cases b <;> decide) r hr)]
      fin_cases b
      · refine mkStep (d' := ⟨.wt 5, v⟩) (by simp [succ, he, pvDone])
          (appT hpSkip_tbl Paths2.path_entry_499_ok) (by dsimp only [pSkip]; decide) ?_
        rw [nxs rfl, execPath_append _ _ _ _ hpSkip_exec]
        obtain ⟨hl, hs4, -⟩ := hpipe
        have hl1 : PipeLoopInv p L g v ⟨2344, toRegsOver m1 regs, cf, 0, [], none⟩ :=
          pipeLoopInv_over hl (by simp only [m1, List.map_cons, List.map_nil]; decide)
        have hl2 : PipeLoopInv p L g v
            ⟨2344, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ :=
          pipeLoopInv_over hl1 (by simp only [m2, List.map_cons, List.map_nil]; decide)
        change StartRegs p L g ⟨2344, _, _, _, _, _⟩ at hst2
        change PostBcastRegs L g v ⟨2344, _, _, _, _, _⟩ at hpb2
        exact pv0_7_path hst2 hpb2 hl2 (by
            rw [dstReg_s2 (pc := 2308) (r := 2595)] at hs4 ⊢; exact (hfr2 _ (by simp)).trans hs4)
      · refine mkStep (d' := ⟨.ce 4, v⟩) (by simp [succ, he, pvDone]) hpSkip_tbl hpSkip_core ?_
        rw [nxs rfl]
        obtain ⟨hl, h1, h2, h3, h4, -⟩ := hpipe
        have hl1 : PipeLoopInv p L g v
            ⟨Site.pc (.pv 1 7) + 1, toRegsOver m1 regs, cf, 0, [], none⟩ :=
          pipeLoopInv_over hl (by simp only [m1, List.map_cons, List.map_nil]; decide)
        refine ⟨_, hpSkip_exec, rfl, rfl, rfl, rfl, hst2, hpb2,
          pipeLoopInv_over hl1 (by simp only [m2, List.map_cons, List.map_nil]; decide),
          ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 2346) (r := 1192)] at h1 ⊢; exact (hfr2 _ (by simp)).trans h1
        · rw [dstReg_s2 (pc := 2348) (r := 2572)] at h2 ⊢; exact (hfr2 _ (by simp)).trans h2
        · rw [dstReg_s2 (pc := 2350) (r := 1193)] at h3 ⊢; exact (hfr2 _ (by simp)).trans h3
        · rw [dstReg_s2 (pc := 2361) (r := 2600)] at h4 ⊢; exact (hfr2 _ (by simp)).trans h4
      · refine mkStep (d' := ⟨.wt 9, v⟩) (by simp [succ, he, pvDone]) hpSkip_tbl hpSkip_core ?_
        rw [nxs rfl]
        obtain ⟨ht, h1, h2, -⟩ := hpipe
        have ht1 : PipeTailInv p L g v
            ⟨Site.pc (.pv 2 7) + 1, toRegsOver m1 regs, cf, 0, [], none⟩ :=
          pipeTailInv_over ht (by simp only [m1, List.map_cons, List.map_nil]; decide)
        refine ⟨_, hpSkip_exec, rfl, rfl, rfl, rfl, hst2, hpb2,
          pipeTailInv_over ht1 (by simp only [m2, List.map_cons, List.map_nil]; decide), ?_, ?_⟩
        · rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; exact (hfr2 _ (by simp)).trans h1
        · rw [dstReg_s2 (pc := 2559) (r := 2612)] at h2 ⊢; exact (hfr2 _ (by simp)).trans h2
      · refine mkStep (d' := ⟨.ce 9, v⟩) (by simp [succ, he, pvDone]) hpSkip_tbl hpSkip_core ?_
        rw [nxs rfl]
        obtain ⟨ht, h1, -⟩ := hpipe
        have ht1 : PipeTailInv p L g v
            ⟨Site.pc (.pv 3 7) + 1, toRegsOver m1 regs, cf, 0, [], none⟩ :=
          pipeTailInv_over ht (by simp only [m1, List.map_cons, List.map_nil]; decide)
        refine ⟨_, hpSkip_exec, rfl, rfl, rfl, rfl, hst2, hpb2,
          pipeTailInv_over ht1 (by simp only [m2, List.map_cons, List.map_nil]; decide), ?_⟩
        rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; exact (hfr2 _ (by simp)).trans h1

/-! ## 10. `stepAt_sh` (all 14 `sh k`) -/

private theorem next_setReg_eq {pc d : Nat} {val : Value} {regs : Nat → Option Value}
    {cf : Option Bool} :
    PTX.next (setReg ⟨pc, regs, cf, 0, [], none⟩ d val) =
    ⟨pc + 1, toRegsOver [(d, val)] regs, cf, 0, [], none⟩ := by
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext r; simp only [toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
  by_cases h : r = d <;> simp [h]

private theorem stepAt_sh {p : Params} {L : Launch} {g : Nat} (k : Fin 14) (v : V) :
    SAt (code p L g) ⟨.sh k, v⟩ := by
  have hcode := unroll_code shSiteSpec_ok (List.mem_finRange k) (List.mem_singleton.mpr rfl)
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, hpipe⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨_, _, _, v0, _, he, rfl⟩ := fires_shfl_cont hf
  cases v0 with
  | bits w x =>
    by_cases hw32 : w = 32
    · subst hw32
      fin_cases k
      · refine mkHere (d' := ⟨.sh 1, { setS v x 0 with ps := v.ps + 1 }⟩)
          (by simp [succ, he, word32, shNext]) ?_
        rw [next_setReg_eq]; dsimp only [Site.pc, shDst]
        obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, -⟩ := hpipe
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at h1 ⊢; pf [h1]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h2 ⊢; pf [h2]
        · rw [dstReg_s2 (pc := 2109) (r := 1188)] at h3 ⊢; pf [h3]
        · rw [dstReg_s2 (pc := 2139) (r := 1189)] at h4 ⊢; pf [h4]
        · rw [dstReg_s2 (pc := 2106) (r := 2562)] at h5 ⊢; pf [h5]
        · rw [dstReg_s2 (pc := 2140) (r := 2536)] at h6 ⊢; pf [h6]
        · rw [dstReg_s2 (pc := 2151) (r := 2564)]; ppo [setS, w32]
      · refine mkHere (d' := ⟨.eq 0, { setS v x 1 with ps := v.ps + 1 }⟩)
          (by simp [succ, he, word32, shNext]) ?_
        rw [next_setReg_eq]; dsimp only [Site.pc, shDst]
        obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := hpipe
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at h1 ⊢; pf [h1]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h2 ⊢; pf [h2]
        · rw [dstReg_s2 (pc := 2109) (r := 1188)] at h3 ⊢; pf [h3]
        · rw [dstReg_s2 (pc := 2139) (r := 1189)] at h4 ⊢; pf [h4]
        · rw [dstReg_s2 (pc := 2106) (r := 2562)] at h5 ⊢; pf [h5]
        · rw [dstReg_s2 (pc := 2140) (r := 2536)] at h6 ⊢; pf [h6]
        · rw [dstReg_s2 (pc := 2151) (r := 2564)] at h7 ⊢; pf [h7]
        · rw [dstReg_s2 (pc := 2152) (r := 2574)]; ppo [setS, w32]
      · refine mkHere (d' := ⟨.eq 1, { setS v x 2 with ps := v.ps + 1 }⟩)
          (by simp [succ, he, word32, shNext]) ?_
        rw [next_setReg_eq]; dsimp only [Site.pc, shDst]
        obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, -⟩ := hpipe
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at h1 ⊢; pf [h1]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h2 ⊢; pf [h2]
        · rw [dstReg_s2 (pc := 2109) (r := 1188)] at h3 ⊢; pf [h3]
        · rw [dstReg_s2 (pc := 2139) (r := 1189)] at h4 ⊢; pf [h4]
        · rw [dstReg_s2 (pc := 2106) (r := 2562)] at h5 ⊢; pf [h5]
        · rw [dstReg_s2 (pc := 2151) (r := 2564)] at h6 ⊢; pf [h6]
        · rw [dstReg_s2 (pc := 2152) (r := 2574)] at h7 ⊢; pf [h7]
        · rw [dstReg_s2 (pc := 2209) (r := 2563)] at h8 ⊢; pf [h8]
        · rw [dstReg_s2 (pc := 2214) (r := 2602)]; ppo [setS, w32]
      · refine mkHere (d' := ⟨.sh 4, { setS v x 3 with ps := v.ps + 1 }⟩)
          (by simp [succ, he, word32, shNext]) ?_
        rw [next_setReg_eq]; dsimp only [Site.pc, shDst]
        obtain ⟨hl, -, h2⟩ := hpipe
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          pipeLoopInv_over hl, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 2305) (r := 2581)] at h2 ⊢; pf [h2]
        · rw [dstReg_s2 (pc := 2307) (r := 2569)]; ppo [setS, w32]
      · refine mkStep (d' := ⟨.sh 5, { setS v x 4 with ps := v.ps + 1 }⟩)
          (by simp [succ, he, word32, shNext]) Paths2.path_entry_488_ok (by decide) ?_
        rw [nxs rfl]
        obtain ⟨hl, -, h2⟩ := hpipe
        apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_488, Site.pc, shDst]; pcc_mma []
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            pipeLoopInv_over hl, ?_, ?_, ?_⟩
          · rw [dstReg_s2 (pc := 2307) (r := 2569)] at h2 ⊢; pf [h2]
          · rw [dstReg_s2 (pc := 2308) (r := 2595)]; ppo [setS, w32]
          · rw [dstReg_s2 (pc := 2309) (r := 2583)]; ppo [w32, i32]
      · refine mkHere (d' := ⟨.ep 0, { setS v x 5 with ps := v.ps + 1 }⟩)
          (by simp [succ, he, word32, shNext]) ?_
        rw [next_setReg_eq]; dsimp only [Site.pc, shDst]
        obtain ⟨hl, h1, h2, -⟩ := hpipe
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          pipeLoopInv_over hl, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 2307) (r := 2569)] at h1 ⊢; pf [h1]
        · rw [dstReg_s2 (pc := 2308) (r := 2595)] at h2 ⊢; pf [h2]
        · rw [dstReg_s2 (pc := 2310) (r := 2570)]; ppo [setS, w32]
      · refine mkStep (d' := ⟨.eq 2, { setS v x 6 with ps := v.ps + 1 }⟩)
          (by simp [succ, he, word32, shNext]) Paths2.path_entry_503_ok (by decide) ?_
        rw [nxs rfl]
        obtain ⟨hl, hs4, h1, h2, h3, -⟩ := hpipe
        apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_503, Site.pc, shDst]; pcc_mma []
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            pipeLoopInv_over hl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstReg_s2 (pc := 2308) (r := 2595)] at hs4 ⊢; pf [hs4]
          · rw [dstReg_s2 (pc := 2346) (r := 1192)] at h1 ⊢; pf [h1]
          · rw [dstReg_s2 (pc := 2348) (r := 2572)] at h2 ⊢; pf [h2]
          · rw [dstReg_s2 (pc := 2350) (r := 1193)] at h3 ⊢; pf [h3]
          · rw [dstReg_s2 (pc := 2361) (r := 2600)]; ppo [setS, w32]
          · rw [dstReg_s2 (pc := 2362) (r := 2573)]; ppo [w32, i32]
      · refine mkStep (d' := ⟨.sh 8, { setS v x 7 with ps := v.ps + 1 }⟩)
          (by simp [succ, he, word32, shNext]) Paths2.path_entry_509_ok (by decide) ?_
        rw [nxs rfl]
        obtain ⟨hl, h1, h2, h3, h4, hs4, -⟩ := hpipe
        apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_509, Site.pc, shDst]; pcc_mma []
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            pipeLoopInv_over hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstReg_s2 (pc := 2346) (r := 1192)] at h1 ⊢; pf [h1]
          · rw [dstReg_s2 (pc := 2348) (r := 2572)] at h2 ⊢; pf [h2]
          · rw [dstReg_s2 (pc := 2350) (r := 1193)] at h3 ⊢; pf [h3]
          · rw [dstReg_s2 (pc := 2361) (r := 2600)] at h4 ⊢; pf [h4]
          · rw [dstReg_s2 (pc := 2308) (r := 2595)] at hs4 ⊢; pf [hs4]
          · rw [dstReg_s2 (pc := 2423) (r := 2594)]; ppo [setS, w32]
          · rw [dstReg_s2 (pc := 2424) (r := 2598)]; ppo [w32, i32]
      · refine mkHere (d' := ⟨.ep 1, { setS v x 8 with ps := v.ps + 1 }⟩)
          (by simp [succ, he, word32, shNext]) ?_
        rw [next_setReg_eq]; dsimp only [Site.pc, shDst]
        obtain ⟨hl, h1, h2, h3, h4, hs4, h5, -⟩ := hpipe
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          pipeLoopInv_over hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 2346) (r := 1192)] at h1 ⊢; pf [h1]
        · rw [dstReg_s2 (pc := 2348) (r := 2572)] at h2 ⊢; pf [h2]
        · rw [dstReg_s2 (pc := 2350) (r := 1193)] at h3 ⊢; pf [h3]
        · rw [dstReg_s2 (pc := 2361) (r := 2600)] at h4 ⊢; pf [h4]
        · rw [dstReg_s2 (pc := 2308) (r := 2595)] at hs4 ⊢; pf [hs4]
        · rw [dstReg_s2 (pc := 2423) (r := 2594)] at h5 ⊢; pf [h5]
        · rw [dstReg_s2 (pc := 2425) (r := 2596)]; ppo [setS, w32]
      · refine mkHere (d' := ⟨.sh 10, { setS v x 9 with ps := v.ps + 1 }⟩)
          (by simp [succ, he, word32, shNext]) ?_
        rw [next_setReg_eq]; dsimp only [Site.pc, shDst]
        obtain ⟨ht, h1, -, h3⟩ := hpipe
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          pipeTailInv_over ht, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; pf [h1]
        · rw [dstReg_s2 (pc := 2556) (r := 2625)] at h3 ⊢; pf [h3]
        · rw [dstReg_s2 (pc := 2558) (r := 2611)]; ppo [setS, w32]
      · refine mkStep (d' := ⟨.sh 11, { setS v x 10 with ps := v.ps + 1 }⟩)
          (by simp [succ, he, word32, shNext]) Paths2.path_entry_534_ok (by decide) ?_
        rw [nxs rfl]
        obtain ⟨ht, h1, -, h3⟩ := hpipe
        apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_534, Site.pc, shDst]; pcc_mma []
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            pipeTailInv_over ht, ?_, ?_, ?_, ?_⟩
          · rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; pf [h1]
          · rw [dstReg_s2 (pc := 2558) (r := 2611)] at h3 ⊢; pf [h3]
          · rw [dstReg_s2 (pc := 2559) (r := 2612)]; ppo [setS, w32]
          · rw [dstReg_s2 (pc := 2560) (r := 2627)]; ppo [w32, i32]
      · refine mkHere (d' := ⟨.ep 2, { setS v x 11 with ps := v.ps + 1 }⟩)
          (by simp [succ, he, word32, shNext]) ?_
        rw [next_setReg_eq]; dsimp only [Site.pc, shDst]
        obtain ⟨ht, h1, h2, h3, -⟩ := hpipe
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          pipeTailInv_over ht, ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; pf [h1]
        · rw [dstReg_s2 (pc := 2558) (r := 2611)] at h2 ⊢; pf [h2]
        · rw [dstReg_s2 (pc := 2559) (r := 2612)] at h3 ⊢; pf [h3]
        · rw [dstReg_s2 (pc := 2561) (r := 2613)]; ppo [setS, w32]
      · refine mkStep (d' := ⟨.sh 13, { setS v x 12 with ps := v.ps + 1 }⟩)
          (by simp [succ, he, word32, shNext]) Paths2.path_entry_548_ok (by decide) ?_
        rw [nxs rfl]
        obtain ⟨ht, h1, h2, -⟩ := hpipe
        apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_548, Site.pc, shDst]; pcc_mma []
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            pipeTailInv_over ht, ?_, ?_, ?_, ?_⟩
          · rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; pf [h1]
          · rw [dstReg_s2 (pc := 2559) (r := 2612)] at h2 ⊢; pf [h2]
          · rw [dstReg_s2 (pc := 2599) (r := 2616)]; ppo [setS, w32]
          · rw [dstReg_s2 (pc := 2600) (r := 2629)]; ppo [w32, i32]
      · refine mkHere (d' := ⟨.ep 3, { setS v x 13 with ps := v.ps + 1 }⟩)
          (by simp [succ, he, word32, shNext]) ?_
        rw [next_setReg_eq]; dsimp only [Site.pc, shDst]
        obtain ⟨ht, h1, h2, h3, -⟩ := hpipe
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          pipeTailInv_over ht, ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 2543) (r := 1194)] at h1 ⊢; pf [h1]
        · rw [dstReg_s2 (pc := 2559) (r := 2612)] at h2 ⊢; pf [h2]
        · rw [dstReg_s2 (pc := 2599) (r := 2616)] at h3 ⊢; pf [h3]
        · rw [dstReg_s2 (pc := 2601) (r := 2617)]; ppo [setS, w32]
    · exact mkStop (by simp [succ, he, word32, hw32])
  | _ => exact mkStop (by simp [succ, he, word32])

/-! ## 11. `stepAt_eq` (all 4 `eq b`) and `stepAt_ep` (all 4 `ep b`) -/

private def eqAccSrc : Fin 4 → Nat | 0 => 2574 | 1 => 2602 | 2 => 2574 | 3 => 2602
private def eqStartSrc : Fin 4 → Nat | 0 => 2564 | 1 => 2564 | 2 => 2600 | 3 => 2600
private def eqZeroSrc : Fin 4 → Nat | 0 => 2536 | 1 => 2563 | 2 => 2573 | 3 => 2601

private def eqInitSpec : UnrollSpec (Fin 4) :=
  ⟨fun b => let pc := Site.pc (.eq b); let r := qkBase b
    [(pc + 1, ⟨none, .move ⟨.scalar, .int .b 32, [some (r + 2)], [.reg (eqAccSrc b)]⟩⟩),
     (pc + 2, ⟨none, .move ⟨.scalar, .int .b 32, [some (r + 3)], [.reg (eqStartSrc b)]⟩⟩),
     (pc + 3, ⟨none, .move ⟨.scalar, .int .b 32, [some (r + 7)], [.imm 1073758272]⟩⟩)],
   List.finRange 4⟩

private theorem eqInitSpec_ok : checkUnrollCode kernel eqInitSpec := chkS2 (by kernel_rfl)

private def eqStepSpec : UnrollSpec (Fin 4 × Fin 8) :=
  ⟨fun (b, k) =>
    let r := qkBase b
    let pc := Site.pc (.eq b) + if k.val = 0 then 4 else 3 + 5 * k.val
    if k.val = 0 then
      [(pc, ⟨none, .move ⟨.unpack, .int .b 64, [some (r + 4), some (r + 6)], [.reg 9624]⟩⟩),
       (pc + 1, ⟨none, .int ⟨.add, .int .s 32, false, [some (r + 4)],
         [.reg (r + 4), .imm (qkOff b)]⟩⟩),
       (pc + 2, ⟨none, .move ⟨.pack, .int .b 64, [some 9624], [.reg (r + 4), .reg (r + 6)]⟩⟩),
       (pc + 3, ⟨none, .move ⟨.pack, .int .b 64, [some (r + 8)], [.reg (r + 3), .reg (r + 7)]⟩⟩)]
    else
      [(pc, ⟨none, .move ⟨.unpack, .int .b 64, [some (r + 4), some (r + 6)],
         [.reg (9624 + k.val)]⟩⟩),
       (pc + 1, ⟨none, .int ⟨.add, .int .s 32, false, [some (r + 4)],
         [.reg (r + 4), .imm (qkOff b)]⟩⟩),
       (pc + 2, ⟨none, .int ⟨.add, .int .s 32, false, [some (r + 5)],
         [.reg (r + 3), .imm (qoff k)]⟩⟩),
       (pc + 3, ⟨none, .move ⟨.pack, .int .b 64, [some (9624 + k.val)],
         [.reg (r + 4), .reg (r + 6)]⟩⟩),
       (pc + 4, ⟨none, .move ⟨.pack, .int .b 64, [some (r + 8 + k.val)],
         [.reg (r + 5), .reg (r + 7)]⟩⟩)],
   (List.finRange 4).flatMap fun b => (List.finRange 8).map fun k => (b, k)⟩

private theorem eqStepSpec_ok : checkUnrollCode kernel eqStepSpec := chkS2 (by kernel_rfl)

private def eqEndSpec : UnrollSpec (Fin 4) :=
  ⟨fun b => let pc := Site.pc (.eq b) + 43; let r := qkBase b
    [(pc, ⟨none, .int ⟨.setp .ne none, .int .b 32, false, [some (r + 1)],
      [.reg (eqZeroSrc b), .imm 0]⟩⟩)],
   List.finRange 4⟩

private theorem eqEndSpec_ok : checkUnrollCode kernel eqEndSpec := chkS2 (by kernel_rfl)

private def eqPath (b : Fin 4) : List (Nat × Instr) :=
  eqInitSpec.tmpl b ++
  ((List.finRange 8).flatMap fun k => eqStepSpec.tmpl (b, k)) ++
  eqEndSpec.tmpl b

private theorem eqPath_ok (b : Fin 4) : checkCodeTable kernel (eqPath b) := by
  have h1 := unroll_table eqInitSpec_ok (List.mem_finRange b)
  have h3 := unroll_table eqEndSpec_ok (List.mem_finRange b)
  have h2 : checkCodeTable kernel ((List.finRange 8).flatMap fun k => eqStepSpec.tmpl (b, k)) := by
    have hs : ∀ k : Fin 8, checkCodeTable kernel (eqStepSpec.tmpl (b, k)) := fun k =>
      unroll_table eqStepSpec_ok (List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
        List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩)
    simp only [List.finRange_succ, List.finRange_zero, List.flatMap_cons,
    ]
    exact appT (hs 0) (appT (hs 1) (appT (hs 2) (appT (hs 3)
      (appT (hs 4) (appT (hs 5) (appT (hs 6) (hs 7)))))))
  exact appT (appT h1 h2) h3

private theorem eq_step_exec {L : Launch} {g : Nat} {b : Fin 4} {k : Fin 8}
    {w st : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hw : regs (9624 + k.val) = some (.bits 64 w))
    (hst : regs (qkBase b + 3) = some (w32 st))
    (hdhi : regs (qkBase b + 7) = some (w32 dhi)) :
    ∃ regs', execPath [] L g (eqStepSpec.tmpl (b, k))
      ⟨Site.pc (.eq b) + if k.val = 0 then 4 else 3 + 5 * k.val,
        regs, cf, 0, [], none⟩ =
      some ⟨Site.pc (.eq b) + 8 + 5 * k.val, regs', cf, 0, [], none⟩ ∧
      regs' (9624 + k.val) = some (.bits 64 (qstep w (qkOff b))) ∧
      regs' (qkBase b + 8 + k.val) = some (desc (qlo st k)) ∧
      (∀ reg, reg ≠ 9624 + k.val → reg ≠ qkBase b + 8 + k.val →
        reg ≠ qkBase b + 4 → reg ≠ qkBase b + 5 → reg ≠ qkBase b + 6 →
        regs' reg = regs reg) := by
  have hbase : 9635 < qkBase b := by fin_cases b <;> decide
  have hklt : k.val < 8 := k.isLt
  let r := qkBase b
  change ∃ regs', execPath [] L g (eqStepSpec.tmpl (b, k))
    ⟨Site.pc (.eq b) + if k.val = 0 then 4 else 3 + 5 * k.val,
      regs, cf, 0, [], none⟩ =
    some ⟨Site.pc (.eq b) + 8 + 5 * k.val, regs', cf, 0, [], none⟩ ∧
    regs' (9624 + k.val) = some (.bits 64 (qstep w (qkOff b))) ∧
    regs' (r + 8 + k.val) = some (desc (qlo st k)) ∧
    (∀ reg, reg ≠ 9624 + k.val → reg ≠ r + 8 + k.val →
      reg ≠ r + 4 → reg ≠ r + 5 → reg ≠ r + 6 →
      regs' reg = regs reg)
  by_cases hk0 : k.val = 0
  · have hkeq : k = 0 := Fin.ext hk0
    subst hkeq
    dsimp only [eqStepSpec, Fin.val_zero, Nat.add_zero, Nat.mul_zero, ↓reduceIte] at hw ⊢
    set pc := Site.pc (.eq b) + 4
    have hbase : 9635 < r := by fin_cases b <;> decide
    have hx1 := exec_unpack64 (L := L) (g := g) (pc := pc) (d1 := r + 4) (d2 := r + 6)
      (cf := cf) (by omega) hw
    set rg1 := toRegsOver [(r + 6, w32 (truncBits 32 (BitVec.ofNat 64 (w.toNat / 2 ^ 32)))),
      (r + 4, w32 (truncBits 32 w))] regs
    have hr4_1 : rg1 (r + 4) = some (w32 (truncBits 32 w)) := by
      simp only [rg1, toRegsOver_cons, beq_iff_eq]; split_ifs <;> first | rfl | omega
    have hx2 := exec_add32_imm (L := L) (g := g) (pc := pc + 1) (dst := r + 4)
      (imm := qkOff b) (cf := cf) hr4_1
    set rg2 := toRegsOver [(r + 4, w32 (addi (truncBits 32 w) (qkOff b)))] rg1
    have hr4_2 : rg2 (r + 4) = some (w32 (addi (truncBits 32 w) (qkOff b))) := by
      simp only [rg2, toRegsOver_cons, beq_self_eq_true, ↓reduceIte]
    have hr6_2 : rg2 (r + 6) =
        some (w32 (truncBits 32 (BitVec.ofNat 64 (w.toNat / 2 ^ 32)))) := by
      simp only [rg2, rg1, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
      split_ifs <;> first | rfl | omega
    have hx3 := exec_pack64 (L := L) (g := g) (pc := pc + 2) (dst := 9624) (cf := cf) hr4_2 hr6_2
    set rg3 := toRegsOver [(9624, .bits 64 (addi (truncBits 32 w) (qkOff b) |||
      truncBits 32 (BitVec.ofNat 64 (w.toNat / 2 ^ 32)) <<< 32))] rg2
    have hr3_3 : rg3 (r + 3) = some (w32 st) := by
      simp only [rg3, rg2, rg1, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
      split_ifs <;> first | exact hst | omega
    have hr7_3 : rg3 (r + 7) = some (w32 dhi) := by
      simp only [rg3, rg2, rg1, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
      split_ifs <;> first | exact hdhi | omega
    have hx4 := exec_pack64 (L := L) (g := g) (pc := pc + 3) (dst := r + 8) (cf := cf) hr3_3 hr7_3
    set rg4 := toRegsOver [(r + 8, .bits 64 (st ||| dhi <<< 32))] rg3
    refine ⟨rg4, ?_, ?_, ?_, ?_⟩
    · have h12 : pc + 1 + 1 = pc + 2 := by omega
      have h23 : pc + 2 + 1 = pc + 3 := by omega
      have h34 : pc + 3 + 1 = Site.pc (.eq b) + 8 := by omega
      have hpc1 : pc + 1 = Site.pc (.eq b) + 5 := by omega
      have hpc2 : pc + 2 = Site.pc (.eq b) + 6 := by omega
      have hpc3 : pc + 3 = Site.pc (.eq b) + 7 := by omega
      have h4a := execPath_two rfl hx1 rfl hx2
      rw [h12] at h4a
      have h4b := execPath_two rfl hx3 h23 hx4
      have := (execPath_append _ _ _ _ h4a).trans h4b
      simpa only [List.cons_append, List.nil_append, ↓reduceIte, hpc1, hpc2, hpc3, h34, pc]
        using this
    · have hne : (9624 == r + 8) = false := by simp; omega
      simp only [rg4, rg3, toRegsOver_cons, toRegsOver_nil, hne, ↓reduceIte, beq_self_eq_true,
        qstep]
      rfl
    · simp only [rg4, toRegsOver_cons, beq_self_eq_true, ↓reduceIte, qlo, desc, joinValue,
        Nat.reduceMul]
      rfl
    · intro reg h1 h2 h3 h4 h5
      simp only [rg4, rg3, rg2, rg1, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
      split_ifs <;> first | rfl | omega
  · dsimp only [eqStepSpec]
    simp only [hk0, ↓reduceIte]
    set pc := Site.pc (.eq b) + (3 + 5 * k.val)
    have hbase : 9635 < r := by fin_cases b <;> decide
    have hx1 := exec_unpack64 (L := L) (g := g) (pc := pc) (d1 := r + 4) (d2 := r + 6)
      (cf := cf) (by omega) hw
    set rg1 := toRegsOver [(r + 6, w32 (truncBits 32 (BitVec.ofNat 64 (w.toNat / 2 ^ 32)))),
      (r + 4, w32 (truncBits 32 w))] regs
    have hr4_1 : rg1 (r + 4) = some (w32 (truncBits 32 w)) := by
      simp only [rg1, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
      split_ifs <;> first | rfl | omega
    have hx2 := exec_add32_imm (L := L) (g := g) (pc := pc + 1) (dst := r + 4)
      (imm := qkOff b) (cf := cf) hr4_1
    set rg2 := toRegsOver [(r + 4, w32 (addi (truncBits 32 w) (qkOff b)))] rg1
    have hr3_2 : rg2 (r + 3) = some (w32 st) := by
      simp only [rg2, rg1, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
      split_ifs <;> first | exact hst | omega
    have hx3 := exec_add32_imm (L := L) (g := g) (pc := pc + 2) (dst := r + 5)
      (imm := qoff k) (cf := cf) hr3_2
    set rg3 := toRegsOver [(r + 5, w32 (addi st (qoff k)))] rg2
    have hr4_3 : rg3 (r + 4) = some (w32 (addi (truncBits 32 w) (qkOff b))) := by
      simp only [rg3, rg2, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
      split_ifs <;> first | rfl | omega
    have hr6_3 : rg3 (r + 6) =
        some (w32 (truncBits 32 (BitVec.ofNat 64 (w.toNat / 2 ^ 32)))) := by
      simp only [rg3, rg2, rg1, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
      split_ifs <;> first | rfl | omega
    have hx4 := exec_pack64 (L := L) (g := g) (pc := pc + 3) (dst := 9624 + k.val)
      (cf := cf) hr4_3 hr6_3
    set rg4 := toRegsOver [(9624 + k.val, .bits 64 (addi (truncBits 32 w) (qkOff b) |||
      truncBits 32 (BitVec.ofNat 64 (w.toNat / 2 ^ 32)) <<< 32))] rg3
    have hr5_4 : rg4 (r + 5) = some (w32 (addi st (qoff k))) := by
      simp only [rg4, rg3, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
      split_ifs <;> first | rfl | omega
    have hr7_4 : rg4 (r + 7) = some (w32 dhi) := by
      simp only [rg4, rg3, rg2, rg1, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
      split_ifs <;> first | exact hdhi | omega
    have hx5 := exec_pack64 (L := L) (g := g) (pc := pc + 4) (dst := r + 8 + k.val)
      (cf := cf) hr5_4 hr7_4
    set rg5 := toRegsOver [(r + 8 + k.val, .bits 64 (addi st (qoff k) ||| dhi <<< 32))] rg4
    refine ⟨rg5, ?_, ?_, ?_, ?_⟩
    · have h12 : pc + 1 + 1 = pc + 2 := by omega
      have h23 : pc + 2 + 1 = pc + 3 := by omega
      have h34 : pc + 3 + 1 = pc + 4 := by omega
      have h45 : pc + 4 + 1 = Site.pc (.eq b) + 8 + 5 * k.val := by omega
      have h2 := execPath_two rfl hx1 rfl hx2
      have h4 := execPath_two rfl hx3 h23 hx4
      have h5 : execPath [] L g
          [(pc + 4, ⟨none, .move ⟨.pack, .int .b 64, [some (r + 8 + k.val)],
            [.reg (r + 5), .reg (r + 7)]⟩⟩)]
          ⟨pc + 4, rg4, cf, 0, [], none⟩ =
          some ⟨pc + 4 + 1, rg5, cf, 0, [], none⟩ := by
        simp only [execPath, ↓reduceIte, hx5, Option.bind_some]
      rw [h12] at h2
      rw [h34] at h4
      have h24 := (execPath_append _ _ _ _ h2).trans h4
      have := (execPath_append _ _ _ _ h24).trans h5
      simpa only [List.cons_append, List.nil_append, hk0, ↓reduceIte, h45, pc] using this
    · have hne : (9624 + k.val == r + 8 + k.val) = false := by simp; omega
      simp only [rg5, rg4, toRegsOver_cons, toRegsOver_nil, hne, ↓reduceIte, beq_self_eq_true,
        qstep]
      rfl
    · have hkne : k ≠ 0 := fun h => hk0 (congrArg Fin.val h)
      simp only [rg5, toRegsOver_cons, beq_self_eq_true, ↓reduceIte, qlo, hkne, ↓reduceIte,
        desc, joinValue, Nat.reduceMul]
      rfl
    · intro reg h1 h2 h3 h4 h5
      simp only [rg5, rg4, rg3, rg2, rg1, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
      split_ifs <;> first | rfl | omega

private theorem qk_anchors (b : Fin 4) :
    guardRegAt (Site.pc (.qk b 0)) = qkBase b ∧
    mmaDAt (Site.pc (.qk b 0)) = qkBase b + 2 ∧
    (∀ k : Fin 8, mmaBAt (Site.pc (.qk b k)) = qkBase b + 8 + k.val) := by
  refine ⟨qkGuard_eq b, ?_, fun k => ?_⟩
  · have hc := code_qk_site b 0; dsimp only [mmaDAt]; erw [hc]; rfl
  · have hc := code_qk_site b k; dsimp only [mmaBAt]; erw [hc]; rfl

private theorem eq_exec {L : Launch} {g : Nat} {b : Fin 4} {v : V} {ld : Bool}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hacc : regs (eqAccSrc b) = some (w32 (qkAcc v b)))
    (hst : regs (eqStartSrc b) = some (w32 (qkStart v b)))
    (hzero : regs (eqZeroSrc b) = some (w32 (i32 0)))
    (hqd : ∀ k : Fin 8, regs (9624 + k.val) = some (.bits 64 (v.qd k))) :
    ∃ regs', execPath [] L g (eqPath b)
      ⟨Site.pc (.eq b) + 1, toRegsOver [(qkBase b, .pred ld)] regs, cf, 0, [], none⟩ =
      some ⟨Site.pc (.qk b 0), regs', cf, 0, [], none⟩ ∧
      regs' (qkBase b) = some (.pred ld) ∧
      regs' (qkBase b + 2) = some (w32 (qkAcc v b)) ∧
      (∀ k : Fin 8, regs' (9624 + k.val) = some (.bits 64 (qstep (v.qd k) (qkOff b)))) ∧
      (∀ k : Fin 8, regs' (qkBase b + 8 + k.val) = some (desc (qlo (qkStart v b) k))) ∧
      (∀ reg, reg < 9624 ∨ (9631 < reg ∧ reg < qkBase b) ∨ qkBase b + 15 < reg →
        regs' reg = regs reg) := by
  have hinit : ∃ m0, execPath [] L g (eqInitSpec.tmpl b)
      ⟨Site.pc (.eq b) + 1, toRegsOver [(qkBase b, .pred ld)] regs, cf, 0, [], none⟩ =
      some ⟨Site.pc (.eq b) + 4, toRegsOver m0 regs, cf, 0, [], none⟩ ∧
      toRegsOver m0 regs (qkBase b) = some (.pred ld) ∧
      toRegsOver m0 regs (qkBase b + 2) = some (w32 (qkAcc v b)) ∧
      toRegsOver m0 regs (qkBase b + 3) = some (w32 (qkStart v b)) ∧
      toRegsOver m0 regs (qkBase b + 7) = some (w32 dhi) ∧
      (∀ reg, reg ≠ qkBase b → reg ≠ qkBase b + 2 → reg ≠ qkBase b + 3 → reg ≠ qkBase b + 7 →
        toRegsOver m0 regs reg = regs reg) := by
    fin_cases b <;>
      dsimp only [eqInitSpec, qkBase, Site.pc, eqAccSrc, eqStartSrc] at hacc hst ⊢ <;>
      (apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
       · pcc_mma [hacc, hst, w32]
       · ppo []
       · ppo [w32]
       · ppo [w32]
       · ppo [w32, dhi, i32]
       · intro reg h1 h2 h3 h4
         simp only [toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
         split_ifs <;> first | rfl | omega)
  obtain ⟨m0, hx0, h0g, h0d, h0s, h0h, h0fr⟩ := hinit
  have hstep : ∀ (k : Fin 8) (rIn : Nat → Option Value),
      rIn (9624 + k.val) = some (.bits 64 (v.qd k)) →
      rIn (qkBase b + 3) = some (w32 (qkStart v b)) →
      rIn (qkBase b + 7) = some (w32 dhi) →
      ∃ rOut, execPath [] L g (eqStepSpec.tmpl (b, k))
        ⟨Site.pc (.eq b) + if k.val = 0 then 4 else 3 + 5 * k.val, rIn, cf, 0, [], none⟩ =
        some ⟨Site.pc (.eq b) + 8 + 5 * k.val, rOut, cf, 0, [], none⟩ ∧
        rOut (9624 + k.val) = some (.bits 64 (qstep (v.qd k) (qkOff b))) ∧
        rOut (qkBase b + 8 + k.val) = some (desc (qlo (qkStart v b) k)) ∧
        (∀ reg, reg ≠ 9624 + k.val → reg ≠ qkBase b + 8 + k.val →
          reg ≠ qkBase b + 4 → reg ≠ qkBase b + 5 → reg ≠ qkBase b + 6 →
          rOut reg = rIn reg) := fun k rIn hw hs hh => by
    obtain ⟨rOut, hx, h1, h2, h3⟩ := eq_step_exec (L := L) (g := g) (cf := cf) hw hs hh
    exact ⟨rOut, hx, h1, h2, h3⟩
  have hqd0 : ∀ k : Fin 8, toRegsOver m0 regs (9624 + k.val) = some (.bits 64 (v.qd k)) := by
    intro k; rw [h0fr _ (by fin_cases b <;> fin_cases k <;> decide)
      (by fin_cases b <;> fin_cases k <;> decide) (by fin_cases b <;> fin_cases k <;> decide)
      (by fin_cases b <;> fin_cases k <;> decide)]; exact hqd k
  have hne : ∀ (k1 k2 : Fin 8), k1 ≠ k2 → 9624 + k2.val ≠ 9624 + k1.val := by
    intro k1 k2 h; omega
  have hbase_gt : 9635 < qkBase b := by fin_cases b <;> decide
  have hloop : ∀ (n : Nat) (hn : n ≤ 8),
      ∃ rN, execPath [] L g
          (((List.finRange 8).take n).flatMap fun k => eqStepSpec.tmpl (b, k))
          ⟨Site.pc (.eq b) + 4, toRegsOver m0 regs, cf, 0, [], none⟩ =
        some ⟨Site.pc (.eq b) + if n = 0 then 4 else 3 + 5 * n, rN, cf, 0, [], none⟩ ∧
        (∀ k : Fin 8, k.val < n →
          rN (9624 + k.val) = some (.bits 64 (qstep (v.qd k) (qkOff b))) ∧
          rN (qkBase b + 8 + k.val) = some (desc (qlo (qkStart v b) k))) ∧
        (∀ k : Fin 8, n ≤ k.val → rN (9624 + k.val) = some (.bits 64 (v.qd k))) ∧
        (∀ reg, (reg < 9624 ∨ (9631 < reg ∧ reg < qkBase b + 4) ∨ reg = qkBase b + 7 ∨
          qkBase b + 15 < reg) → rN reg = toRegsOver m0 regs reg) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨toRegsOver m0 regs, rfl, fun k hk => by omega, fun k _ => hqd0 k, fun _ _ => rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨rN, hxN, hdone, hrem, hfrN⟩ := ih (by omega)
      let kn : Fin 8 := ⟨n, by omega⟩
      have hknv : kn.val = n := rfl
      have htake : (List.finRange 8).take (n + 1) = (List.finRange 8).take n ++ [kn] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp [kn]
      have hsN : rN (qkBase b + 3) = some (w32 (qkStart v b)) :=
        (hfrN _ (.inr (.inl ⟨by omega, by omega⟩))).trans h0s
      have hhN : rN (qkBase b + 7) = some (w32 dhi) :=
        (hfrN _ (.inr (.inr (.inl rfl)))).trans h0h
      obtain ⟨rN1, hxS, hqS, hbS, hfS⟩ := hstep kn rN (hrem kn (Nat.le_refl n)) hsN hhN
      refine ⟨rN1, ?_, ?_, ?_, ?_⟩
      · rw [htake, List.flatMap_append, List.flatMap_singleton, execPath_append _ _ _ _ hxN]
        have hpc_eq : (Site.pc (.eq b) + if n = 0 then 4 else 3 + 5 * n) =
            (Site.pc (.eq b) + if kn.val = 0 then 4 else 3 + 5 * kn.val) := rfl
        have hpc_end : Site.pc (.eq b) + 8 + 5 * kn.val =
            Site.pc (.eq b) + if n + 1 = 0 then 4 else 3 + 5 * (n + 1) := by
          dsimp only [kn]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          omega
        rw [hpc_eq, hxS, hpc_end]
      · intro k hk
        have hklt := k.isLt
        by_cases hkn : k.val = n
        · have hkeq : k = kn := Fin.ext hkn
          subst hkeq; exact ⟨hqS, hbS⟩
        · have hlt : k.val < n := by omega
          obtain ⟨hqk, hbk⟩ := hdone k hlt
          exact ⟨(hfS _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans hqk,
            (hfS _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans hbk⟩
      · intro k hk
        have hklt := k.isLt
        exact (hfS _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
          (hrem k (by omega))
      · intro reg hr
        exact (hfS reg (by omega) (by omega) (by omega) (by omega) (by omega)).trans (hfrN reg hr)
  obtain ⟨r7, hx_loop, hdone7, -, hfr7⟩ := hloop 8 (Nat.le_refl 8)
  rw [List.take_of_length_le (by simp)] at hx_loop
  have hz7 : r7 (eqZeroSrc b) = some (w32 (i32 0)) := by
    have hlt : eqZeroSrc b < 9624 := by fin_cases b <;> decide
    rw [hfr7 _ (.inl hlt), h0fr _ (by omega) (by omega) (by omega) (by omega)]; exact hzero
  have hend : execPath [] L g (eqEndSpec.tmpl b)
      ⟨Site.pc (.eq b) + 43, r7, cf, 0, [], none⟩ =
      some ⟨Site.pc (.qk b 0), toRegsOver [(qkBase b + 1, .pred false)] r7, cf, 0, [], none⟩ := by
    have hpc_qk : Site.pc (.eq b) + 44 = Site.pc (.qk b 0) := by fin_cases b <;> decide
    have heq : ∃ t', execPath [] L g (eqEndSpec.tmpl b)
        ⟨Site.pc (.eq b) + 43, toRegsOver [] r7, cf, 0, [], none⟩ = some t' ∧
        t' = ⟨Site.pc (.qk b 0), toRegsOver [(qkBase b + 1, .pred false)] r7, cf, 0, [], none⟩ := by
      fin_cases b <;> dsimp only [eqEndSpec, eqZeroSrc, qkBase, Site.pc] at hz7 ⊢ <;>
        (apply Exists.intro; constructor
         · pcc_mma [hz7, w32, i32]
         · simp only [TState.mk.injEq, and_true]
           simp)
    obtain ⟨t', hx, rfl⟩ := heq; exact hx
  refine ⟨toRegsOver [(qkBase b + 1, .pred false)] r7, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [eqPath]
    simp only [List.append_assoc]
    erw [execPath_append _ _ _ _ hx0, execPath_append _ _ _ _ hx_loop, hend]
  · rw [toRegsOver_of_fresh (by fin_cases b <;> decide),
        hfr7 _ (.inr (.inl ⟨by omega, by omega⟩))]; exact h0g
  · rw [toRegsOver_of_fresh (by fin_cases b <;> decide),
        hfr7 _ (.inr (.inl ⟨by omega, by omega⟩))]; exact h0d
  · intro k
    rw [toRegsOver_of_fresh (by fin_cases b <;> fin_cases k <;> decide)]
    exact (hdone7 k k.isLt).1
  · intro k
    rw [toRegsOver_of_fresh (by fin_cases b <;> fin_cases k <;> decide)]
    exact (hdone7 k k.isLt).2
  · intro reg hr
    have hne1 : reg ≠ qkBase b + 1 := by omega
    rw [toRegsOver_of_fresh (by simp [freshFrom, hne1]),
        hfr7 reg (by omega), h0fr reg (by omega) (by omega) (by omega) (by omega)]

private theorem stepAt_eq {p : Params} {L : Launch} {g : Nat} (b : Fin 4) (v : V) :
    SAt (code p L g) ⟨.eq b, v⟩ := by
  have hcode := unroll_code eqSiteSpec_ok (List.mem_finRange b) (List.mem_singleton.mpr rfl)
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, hpipe⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨_, _, ld, he, rfl⟩ := fires_elect_none_cont hf
  have hacc_r : regs (eqAccSrc b) = some (w32 (qkAcc v b)) := by
    fin_cases b <;> dsimp only [eqAccSrc, qkAcc, PipeRegs] at hpipe ⊢
    · rw [← dstReg_s2 (pc := 2152) (r := 2574)]; exact hpipe.2.2.2
    · rw [← dstReg_s2 (pc := 2214) (r := 2602)]; exact hpipe.2.2.2.2
    · rw [← dstReg_s2 (pc := 2152) (r := 2574)]; exact hpipe.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [← dstReg_s2 (pc := 2214) (r := 2602)]; exact hpipe.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hst_r : regs (eqStartSrc b) = some (w32 (qkStart v b)) := by
    fin_cases b <;> dsimp only [eqStartSrc, qkStart, PipeRegs] at hpipe ⊢
    · rw [← dstReg_s2 (pc := 2151) (r := 2564)]; exact hpipe.2.2.1
    · rw [← dstReg_s2 (pc := 2151) (r := 2564)]; exact hpipe.2.1
    · rw [← dstReg_s2 (pc := 2361) (r := 2600)]; exact hpipe.2.2.2.2.2.1
    · rw [← dstReg_s2 (pc := 2361) (r := 2600)]; exact hpipe.2.2.2.2.1
  have hzero_r : regs (eqZeroSrc b) = some (w32 (i32 0)) := by
    fin_cases b <;> dsimp only [eqZeroSrc, PipeRegs] at hpipe ⊢
    · rw [← dstReg_s2 (pc := 2140) (r := 2536)]; exact hpipe.2.1
    · rw [← dstReg_s2 (pc := 2209) (r := 2563)]; exact hpipe.2.2.2.1
    · rw [← dstReg_s2 (pc := 2362) (r := 2573)]; exact hpipe.2.2.2.2.2.2
    · rw [← dstReg_s2 (pc := 2463) (r := 2601)]; exact hpipe.2.2.2.2.2
  have hqd_r : ∀ k : Fin 8, regs (9624 + k.val) = some (.bits 64 (v.qd k)) := fun k => by
    rw [← qd_dst k]; exact hpb.2.2.2 k
  obtain ⟨regs', hx_eq, hrg, hrd, hrqd, hrb, hrfr⟩ :=
    eq_exec (L := L) (g := g) (cf := cf) (ld := (laneOf L g == ld))
      hacc_r hst_r hzero_r hqd_r
  let v' : V := { v with qd := fun i => qstep (v.qd i) (qkOff b) }
  have hfr_lo : ∀ reg, reg < 9624 → regs' reg = regs reg := fun reg h => hrfr reg (.inl h)
  have hst' : ∀ {pc'}, StartRegs p L g ⟨pc', regs', cf, 0, [], none⟩ := fun {pc'} =>
    startRegs_frame hst fun r hr => hfr_lo r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hpb' : ∀ {pc'}, PostBcastRegs L g v' ⟨pc', regs', cf, 0, [], none⟩ := fun {pc'} => by
    obtain ⟨h1, h2, h3, -⟩ := hpb
    refine ⟨?_, ?_, ?_, fun k => by rw [qd_dst k]; exact hrqd k⟩
    · rw [dstReg_s1 (pc := 1911) (r := 1179)] at h1 ⊢; exact (hfr_lo _ (by decide)).trans h1
    · rw [dstReg_s2 (pc := 1934) (r := 1180)] at h2 ⊢; exact (hfr_lo _ (by decide)).trans h2
    · rw [dstReg_s2 (pc := 1932) (r := 9632)] at h3 ⊢
      exact (hrfr _ (.inr (.inl ⟨by decide, by fin_cases b <;> decide⟩))).trans h3
  have hloop_fr : ∀ {pc'}, PipeLoopInv p L g v ⟨Site.pc (.eq b), regs, cf, 0, [], none⟩ →
      PipeLoopInv p L g v' ⟨pc', regs', cf, 0, [], none⟩ := fun {pc'} hl => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := hl
    unfold PipeLoopInv
    rw [dstReg_s2 (pc := 1947) (r := 337), dstReg_s2 (pc := 1959) (r := 7139),
      dstReg_s2 (pc := 2109) (r := 1188), dstReg_s2 (pc := 2275) (r := 2610),
      dstReg_s2 (pc := 2276) (r := 2614), dstReg_s2 (pc := 2277) (r := 2615),
      dstReg_s2 (pc := 2278) (r := 2618), dstReg_s2 (pc := 2285) (r := 1190),
      dstReg_s2 (pc := 2286) (r := 7204), dstReg_s2 (pc := 2281) (r := 7205),
      dstReg_s2 (pc := 2282) (r := 7206), dstReg_s2 (pc := 2280) (r := 7207),
      dstReg_s2 (pc := 2283) (r := 7208), dstReg_s2 (pc := 2292) (r := 1191),
      dstReg_s2 (pc := 2293) (r := 2568), dstReg_s2 (pc := 2152) (r := 2574),
      dstReg_s2 (pc := 2214) (r := 2602)] at *
    exact ⟨(hfr_lo _ (by decide)).trans a1, (hfr_lo _ (by decide)).trans a2,
      (hfr_lo _ (by decide)).trans a3, (hfr_lo _ (by decide)).trans a4,
      (hfr_lo _ (by decide)).trans a5, (hfr_lo _ (by decide)).trans a6,
      (hfr_lo _ (by decide)).trans a7, (hfr_lo _ (by decide)).trans a8,
      (hfr_lo _ (by decide)).trans a9, (hfr_lo _ (by decide)).trans a10,
      (hfr_lo _ (by decide)).trans a11, (hfr_lo _ (by decide)).trans a12,
      (hfr_lo _ (by decide)).trans a13, (hfr_lo _ (by decide)).trans a14,
      (hfr_lo _ (by decide)).trans a15, (hfr_lo _ (by decide)).trans a16,
      (hfr_lo _ (by decide)).trans a17⟩
  by_cases hld : laneOf L g = ld
  · have hdec : (laneOf L g == ld) = true := beq_iff_eq.mpr hld
    rw [hdec] at hx_eq hrg
    have hcore : corePath (eqPath b) = true := by dsimp only [eqPath]; fin_cases b <;> decide
    refine mkStep (d' := ⟨.qk b 0, v'⟩) (by simp [succ, he, hld, v']) (eqPath_ok b) hcore ?_
    rw [nxs rfl, hdec]
    refine ⟨_, hx_eq, rfl, rfl, rfl, rfl, hst', hpb', ?_⟩
    have hqk : QkRegs v' b ⟨Site.pc (.qk b 0), regs', cf, 0, [], none⟩ := by
      obtain ⟨ha1, ha2, ha3⟩ := qk_anchors b
      dsimp only [QkRegs]; rw [ha1, ha2]; exact ⟨hrg, hrd, fun k => by rw [ha3 k]; exact hrb k⟩
    fin_cases b
    · obtain ⟨⟨a1, a2, a3, a4, a5⟩, -, a6, a7⟩ := hpipe
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hqk⟩
      · rw [dstReg_s2 (pc := 1947) (r := 337)] at a1 ⊢; exact (hfr_lo _ (by decide)).trans a1
      · rw [dstReg_s2 (pc := 1959) (r := 7139)] at a2 ⊢; exact (hfr_lo _ (by decide)).trans a2
      · rw [dstReg_s2 (pc := 2109) (r := 1188)] at a3 ⊢; exact (hfr_lo _ (by decide)).trans a3
      · rw [dstReg_s2 (pc := 2139) (r := 1189)] at a4 ⊢; exact (hfr_lo _ (by decide)).trans a4
      · rw [dstReg_s2 (pc := 2106) (r := 2562)] at a5 ⊢; exact (hfr_lo _ (by decide)).trans a5
      · rw [dstReg_s2 (pc := 2151) (r := 2564)] at a6 ⊢; exact (hfr_lo _ (by decide)).trans a6
      · rw [dstReg_s2 (pc := 2152) (r := 2574)] at a7 ⊢; exact (hfr_lo _ (by decide)).trans a7
    · obtain ⟨⟨a1, a2, a3, a4, a5⟩, -, a7, -, a8⟩ := hpipe
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hqk⟩
      · rw [dstReg_s2 (pc := 1947) (r := 337)] at a1 ⊢; exact (hfr_lo _ (by decide)).trans a1
      · rw [dstReg_s2 (pc := 1959) (r := 7139)] at a2 ⊢; exact (hfr_lo _ (by decide)).trans a2
      · rw [dstReg_s2 (pc := 2109) (r := 1188)] at a3 ⊢; exact (hfr_lo _ (by decide)).trans a3
      · rw [dstReg_s2 (pc := 2139) (r := 1189)] at a4 ⊢; exact (hfr_lo _ (by decide)).trans a4
      · rw [dstReg_s2 (pc := 2106) (r := 2562)] at a5 ⊢; exact (hfr_lo _ (by decide)).trans a5
      · rw [dstReg_s2 (pc := 2152) (r := 2574)] at a7 ⊢; exact (hfr_lo _ (by decide)).trans a7
      · rw [dstReg_s2 (pc := 2214) (r := 2602)] at a8 ⊢; exact (hfr_lo _ (by decide)).trans a8
    · obtain ⟨hl, hs4, a1, a2, a3, a4, -⟩ := hpipe
      refine ⟨hloop_fr hl, ?_, ?_, ?_, ?_, ?_, hqk⟩
      · rw [dstReg_s2 (pc := 2308) (r := 2595)] at hs4 ⊢; exact (hfr_lo _ (by decide)).trans hs4
      · rw [dstReg_s2 (pc := 2346) (r := 1192)] at a1 ⊢; exact (hfr_lo _ (by decide)).trans a1
      · rw [dstReg_s2 (pc := 2348) (r := 2572)] at a2 ⊢; exact (hfr_lo _ (by decide)).trans a2
      · rw [dstReg_s2 (pc := 2350) (r := 1193)] at a3 ⊢; exact (hfr_lo _ (by decide)).trans a3
      · rw [dstReg_s2 (pc := 2361) (r := 2600)] at a4 ⊢; exact (hfr_lo _ (by decide)).trans a4
    · obtain ⟨hl, a1, a2, a3, -, -⟩ := hpipe
      refine ⟨hloop_fr hl, ?_, ?_, ?_, hqk⟩
      · rw [dstReg_s2 (pc := 2346) (r := 1192)] at a1 ⊢; exact (hfr_lo _ (by decide)).trans a1
      · rw [dstReg_s2 (pc := 2348) (r := 2572)] at a2 ⊢; exact (hfr_lo _ (by decide)).trans a2
      · rw [dstReg_s2 (pc := 2350) (r := 1193)] at a3 ⊢; exact (hfr_lo _ (by decide)).trans a3
  · have hdec : (laneOf L g == ld) = false := beq_false_of_ne hld
    rw [hdec] at hx_eq hrg
    let qkSkips := (List.finRange 8).flatMap fun j => qkSiteSpec.tmpl (b, j)
    have hqk_tbl : checkCodeTable kernel qkSkips := by
      have hs : ∀ j : Fin 8, checkCodeTable kernel (qkSiteSpec.tmpl (b, j)) := fun j =>
        unroll_table qkSiteSpec_ok (List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
      dsimp only [qkSkips]
      simp only [List.finRange_succ, List.finRange_zero, List.flatMap_cons,
      ]
      exact appT (hs 0) (appT (hs 1) (appT (hs 2) (appT (hs 3)
        (appT (hs 4) (appT (hs 5) (appT (hs 6) (hs 7)))))))
    have hcore : corePath (eqPath b ++ qkSkips) = true := by
      dsimp only [eqPath, qkSkips]; fin_cases b <;> decide
    refine mkStep (d' := ⟨qkDone b, v'⟩) (by simp [succ, he, hld, v'])
      (appT (eqPath_ok b) hqk_tbl) hcore ?_
    rw [nxs rfl, hdec, execPath_append _ _ _ _ hx_eq]
    have hskip : execPath [] L g qkSkips ⟨Site.pc (.qk b 0), regs', cf, 0, [], none⟩ =
        some ⟨Site.pc (qkDone b), regs', cf, 0, [], none⟩ := by
      dsimp only [qkSkips]
      simp only [List.finRange_succ, List.finRange_zero, List.flatMap_cons,
      ]
      fin_cases b <;> dsimp only [qkSiteSpec, Site.pc, qkDone] at hrg ⊢ <;>
        (erw [execPath_append _ _ _ _ (exec_guard_skip hrg),
              execPath_append _ _ _ _ (exec_guard_skip hrg),
              execPath_append _ _ _ _ (exec_guard_skip hrg),
              execPath_append _ _ _ _ (exec_guard_skip hrg),
              execPath_append _ _ _ _ (exec_guard_skip hrg),
              execPath_append _ _ _ _ (exec_guard_skip hrg),
              execPath_append _ _ _ _ (exec_guard_skip hrg)];
         exact exec_guard_skip hrg)
    refine ⟨_, hskip, rfl, rfl, rfl, rfl, hst', ?_⟩
    fin_cases b
    · obtain ⟨⟨a1, a2, a3, a4, a5⟩, -, a6, a7⟩ := hpipe
      refine ⟨hpb', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 1947) (r := 337)] at a1 ⊢; exact (hfr_lo _ (by decide)).trans a1
      · rw [dstReg_s2 (pc := 1959) (r := 7139)] at a2 ⊢; exact (hfr_lo _ (by decide)).trans a2
      · rw [dstReg_s2 (pc := 2109) (r := 1188)] at a3 ⊢; exact (hfr_lo _ (by decide)).trans a3
      · rw [dstReg_s2 (pc := 2139) (r := 1189)] at a4 ⊢; exact (hfr_lo _ (by decide)).trans a4
      · rw [dstReg_s2 (pc := 2106) (r := 2562)] at a5 ⊢; exact (hfr_lo _ (by decide)).trans a5
      · rw [dstReg_s2 (pc := 2151) (r := 2564)] at a6 ⊢; exact (hfr_lo _ (by decide)).trans a6
      · rw [dstReg_s2 (pc := 2152) (r := 2574)] at a7 ⊢; exact (hfr_lo _ (by decide)).trans a7
    · obtain ⟨⟨a1, a2, a3, a4, a5⟩, -, a7, -, a8⟩ := hpipe
      refine ⟨hpb', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 1947) (r := 337)] at a1 ⊢; exact (hfr_lo _ (by decide)).trans a1
      · rw [dstReg_s2 (pc := 1959) (r := 7139)] at a2 ⊢; exact (hfr_lo _ (by decide)).trans a2
      · rw [dstReg_s2 (pc := 2109) (r := 1188)] at a3 ⊢; exact (hfr_lo _ (by decide)).trans a3
      · rw [dstReg_s2 (pc := 2139) (r := 1189)] at a4 ⊢; exact (hfr_lo _ (by decide)).trans a4
      · rw [dstReg_s2 (pc := 2106) (r := 2562)] at a5 ⊢; exact (hfr_lo _ (by decide)).trans a5
      · rw [dstReg_s2 (pc := 2152) (r := 2574)] at a7 ⊢; exact (hfr_lo _ (by decide)).trans a7
      · rw [dstReg_s2 (pc := 2214) (r := 2602)] at a8 ⊢; exact (hfr_lo _ (by decide)).trans a8
    · obtain ⟨hl, hs4, a1, a2, a3, a4, -⟩ := hpipe
      refine ⟨hpb', hloop_fr hl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 2308) (r := 2595)] at hs4 ⊢; exact (hfr_lo _ (by decide)).trans hs4
      · rw [dstReg_s2 (pc := 2346) (r := 1192)] at a1 ⊢; exact (hfr_lo _ (by decide)).trans a1
      · rw [dstReg_s2 (pc := 2348) (r := 2572)] at a2 ⊢; exact (hfr_lo _ (by decide)).trans a2
      · rw [dstReg_s2 (pc := 2350) (r := 1193)] at a3 ⊢; exact (hfr_lo _ (by decide)).trans a3
      · rw [dstReg_s2 (pc := 2361) (r := 2600)] at a4 ⊢; exact (hfr_lo _ (by decide)).trans a4
    · obtain ⟨hl, a1, a2, a3, -, -⟩ := hpipe
      refine ⟨hpb', hloop_fr hl, ?_, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 2346) (r := 1192)] at a1 ⊢; exact (hfr_lo _ (by decide)).trans a1
      · rw [dstReg_s2 (pc := 2348) (r := 2572)] at a2 ⊢; exact (hfr_lo _ (by decide)).trans a2
      · rw [dstReg_s2 (pc := 2350) (r := 1193)] at a3 ⊢; exact (hfr_lo _ (by decide)).trans a3

private def epAccSrc : Fin 4 → Nat | 0 => 2570 | 1 => 2596 | 2 => 2613 | 3 => 2617
private def epASrc : Fin 4 → Nat | 0 => 2569 | 1 => 2594 | 2 => 2611 | 3 => 2616
private def epBSrc : Fin 4 → Nat | 0 => 2595 | 1 => 2595 | 2 => 2612 | 3 => 2612

private def epSetupSpec : UnrollSpec (Fin 4) :=
  ⟨fun b => let pc := Site.pc (.ep b); let r := pvBase b
    [(pc + 1, ⟨none, .move ⟨.scalar, .int .b 32, [some (r + 2)], [.imm 136381584]⟩⟩),
     (pc + 2, ⟨none, .move ⟨.scalar, .int .b 32, [some (r + 3)], [.reg (epAccSrc b)]⟩⟩),
     (pc + 3, ⟨none, .move ⟨.scalar, .int .b 32, [some (r + 4)], [.reg (epASrc b)]⟩⟩),
     (pc + 4, ⟨none, .move ⟨.scalar, .int .b 32, [some (r + 5)], [.reg (epBSrc b)]⟩⟩),
     (pc + 5, ⟨none, .move ⟨.scalar, .int .b 32, [some (r + 7)], [.imm 1073758272]⟩⟩),
     (pc + 6, ⟨none, .move ⟨.pack, .int .b 64, [some (r + 8)], [.reg (r + 5), .reg (r + 7)]⟩⟩),
     (pc + 7, ⟨none, .int ⟨.setp .ne none, .int .b 32, false, [some (r + 1)],
       [.reg 7206, .imm 0]⟩⟩)],
   List.finRange 4⟩

private theorem epSetupSpec_ok : checkUnrollCode kernel epSetupSpec := chkS2 (by kernel_rfl)

private theorem ep_setup_exec {L : Launch} {g : Nat} {b : Fin 4} {v : V} {ld : Bool}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hacc : regs (epAccSrc b) = some (w32 (pvAcc v b)))
    (ha : regs (epASrc b) = some (w32 (pvA v b)))
    (hb : regs (epBSrc b) = some (w32 (pvB v b)))
    (hacm : regs 7206 = some (w32 v.accum)) :
    ∃ m, execPath [] L g (epSetupSpec.tmpl b)
      ⟨Site.pc (.ep b) + 1, toRegsOver [(pvBase b, .pred ld)] regs, cf, 0, [], none⟩ =
      some ⟨Site.pc (.pv b 0), toRegsOver m regs, cf, 0, [], none⟩ ∧
      PvRegs v b 0 ld ⟨Site.pc (.pv b 0), toRegsOver m regs, cf, 0, [], none⟩ ∧
      (∀ reg, reg < pvBase b ∨ pvBase b + 8 < reg → toRegsOver m regs reg = regs reg) := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩ := pv_anchors b
  fin_cases b <;>
    dsimp only [epSetupSpec, epAccSrc, epASrc, epBSrc, pvBase, Site.pc] at hacc ha hb hacm ⊢ <;>
    (apply Exists.intro; refine ⟨?_, ?_, ?_⟩
     · pcc_mma [hacc, ha, hb, hacm, w32]
     · dsimp only [PvRegs]; rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9]
       dsimp only [pvBase]
       refine ⟨by ppo [], by ppo [scmpi, r32, i32], by ppo [w32, i32], by ppo [w32],
         by ppo [w32], by ppo [w32], fun h0 => by omega, by ppo [w32, dhi, i32],
         by ppo [desc, pvlo, dhi, w32, i32, joinValue]⟩
     · intro reg hr
       exact toRegsOver_of_fresh (by
         simp only [freshFrom, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
           Bool.and_true, Bool.and_eq_true, bne_iff_ne]
         omega))

private theorem ep_skip_step {L : Launch} {g : Nat} {b : Fin 4} {j : Fin 8} {v : V}
    {regs : Nat → Option Value} {cf : Option Bool} (hj : j.val < 5)
    (hpv : PvRegs v b j.val false ⟨Site.pc (.pv b j), regs, cf, 0, [], none⟩) :
    ∃ m, execPath [] L g (pvSiteSpec.tmpl (b, j) ++ pvStepSpec.tmpl (b, j))
      ⟨Site.pc (.pv b j), regs, cf, 0, [], none⟩ =
      some ⟨Site.pc (.pv b j) + 3, toRegsOver m regs, cf, 0, [], none⟩ ∧
      PvRegs v b (j.val + 1) false
        ⟨Site.pc (.pv b j) + 3, toRegsOver m regs, cf, 0, [], none⟩ ∧
      (∀ reg, reg ≠ pvBase b + 6 → reg ≠ pvBase b + 8 → toRegsOver m regs reg = regs reg) := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩ := pv_anchors b
  have hgrd : regs (pvBase b) = some (.pred false) := by rw [← ha1]; exact hpv.1
  have hb5 : regs (pvBase b + 5) = some (w32 (pvB v b)) := by
    rw [← ha6]; exact hpv.2.2.2.2.2.1
  have hb7 : regs (pvBase b + 7) = some (w32 dhi) := by
    rw [← ha8]; exact hpv.2.2.2.2.2.2.2.1
  have hlo : addi (pvB v b) (128 * (j.val + 1)) = pvlo (pvB v b) (j.val + 1) := by
    fin_cases j <;> simp only [pvlo] at hj ⊢ <;> first | omega | rfl
  have hstep : execPath [] L g (pvStepSpec.tmpl (b, j))
      ⟨Site.pc (.pv b j) + 1, regs, cf, 0, [], none⟩ =
      some ⟨Site.pc (.pv b j) + 3,
        toRegsOver [(pvBase b + 6, w32 (pvlo (pvB v b) (j.val + 1))),
          (pvBase b + 8, desc (pvlo (pvB v b) (j.val + 1)))] regs, cf, 0, [], none⟩ := by
    dsimp only [pvStepSpec]
    simp only [hj, ↓reduceIte]
    have hx1 := exec_add32u_imm (L := L) (g := g) (pc := Site.pc (.pv b j) + 1)
      (dst := pvBase b + 6) (imm := 128 * (j.val + 1)) (cf := cf) hb5
    rw [hlo] at hx1
    set rg1 := toRegsOver [(pvBase b + 6, w32 (pvlo (pvB v b) (j.val + 1)))] regs
    have h6_1 : rg1 (pvBase b + 6) = some (w32 (pvlo (pvB v b) (j.val + 1))) := by
      simp only [rg1, toRegsOver_cons, beq_self_eq_true, ↓reduceIte]
    have h7_1 : rg1 (pvBase b + 7) = some (w32 dhi) := by
      simp only [rg1, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
      split_ifs <;> first | exact hb7 | omega
    have hx2 := exec_pack64 (L := L) (g := g) (pc := Site.pc (.pv b j) + 2)
      (dst := pvBase b + 8) (cf := cf) h6_1 h7_1
    have h12 : Site.pc (.pv b j) + 1 + 1 = Site.pc (.pv b j) + 2 := by omega
    have h23 : Site.pc (.pv b j) + 2 + 1 = Site.pc (.pv b j) + 3 := by omega
    rw [execPath_two rfl hx1 h12 hx2]
    congr 1; simp only [h23, TState.mk.injEq, true_and, and_true]
    funext reg
    simp only [rg1, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
    split_ifs <;> first | omega | rfl
  refine ⟨[(pvBase b + 6, w32 (pvlo (pvB v b) (j.val + 1))),
      (pvBase b + 8, desc (pvlo (pvB v b) (j.val + 1)))], ?_, ?_, ?_⟩
  · dsimp only [pvSiteSpec]; rw [execPath_append _ _ _ _ (exec_guard_skip hgrd)]; exact hstep
  · obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, -⟩ := hpv
    dsimp only [PvRegs]
    rw [ha1] at h1 ⊢; rw [ha2] at h2 ⊢; rw [ha3] at h3 ⊢; rw [ha4] at h4 ⊢; rw [ha5] at h5 ⊢
    rw [ha6] at h6 ⊢; rw [ha7]; rw [ha8] at h8 ⊢; rw [ha9]
    have hfr : ∀ reg, reg ≠ pvBase b + 6 → reg ≠ pvBase b + 8 →
        toRegsOver [(pvBase b + 6, w32 (pvlo (pvB v b) (j.val + 1))),
          (pvBase b + 8, desc (pvlo (pvB v b) (j.val + 1)))] regs reg = regs reg := by
      intro reg h1 h2; simp only [toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
      split_ifs <;> first | rfl | omega
    refine ⟨(hfr _ (by omega) (by omega)).trans h1, (hfr _ (by omega) (by omega)).trans h2,
      (hfr _ (by omega) (by omega)).trans h3, (hfr _ (by omega) (by omega)).trans h4,
      (hfr _ (by omega) (by omega)).trans h5, (hfr _ (by omega) (by omega)).trans h6,
      fun _ => by simp only [toRegsOver_cons, beq_self_eq_true, ↓reduceIte],
      (hfr _ (by omega) (by omega)).trans h8,
      by simp only [toRegsOver_cons, beq_self_eq_true, ↓reduceIte];
         have : (pvBase b + 8 == pvBase b + 6) = false := by fin_cases b <;> decide
         simp [this]⟩
  · intro reg h1 h2; simp only [toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
    split_ifs <;> first | rfl | omega

private theorem stepAt_ep {p : Params} {L : Launch} {g : Nat} (b : Fin 4) (v : V) :
    SAt (code p L g) ⟨.ep b, v⟩ := by
  have hcode := unroll_code epSiteSpec_ok (List.mem_finRange b) (List.mem_singleton.mpr rfl)
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, hpipe⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨_, _, ld, he, rfl⟩ := fires_elect_none_cont hf
  have hacc_r : regs (epAccSrc b) = some (w32 (pvAcc v b)) := by
    fin_cases b <;> dsimp only [epAccSrc, pvAcc, PipeRegs] at hpipe ⊢
    · rw [← dstReg_s2 (pc := 2310) (r := 2570)]; exact hpipe.2.2.2
    · rw [← dstReg_s2 (pc := 2425) (r := 2596)]; exact hpipe.2.2.2.2.2.2.2
    · rw [← dstReg_s2 (pc := 2561) (r := 2613)]; exact hpipe.2.2.2.2
    · rw [← dstReg_s2 (pc := 2601) (r := 2617)]; exact hpipe.2.2.2.2
  have ha_r : regs (epASrc b) = some (w32 (pvA v b)) := by
    fin_cases b <;> dsimp only [epASrc, pvA, PipeRegs] at hpipe ⊢
    · rw [← dstReg_s2 (pc := 2307) (r := 2569)]; exact hpipe.2.1
    · rw [← dstReg_s2 (pc := 2423) (r := 2594)]; exact hpipe.2.2.2.2.2.2.1
    · rw [← dstReg_s2 (pc := 2558) (r := 2611)]; exact hpipe.2.2.1
    · rw [← dstReg_s2 (pc := 2599) (r := 2616)]; exact hpipe.2.2.2.1
  have hb_r : regs (epBSrc b) = some (w32 (pvB v b)) := by
    fin_cases b <;> dsimp only [epBSrc, pvB, PipeRegs] at hpipe ⊢
    · rw [← dstReg_s2 (pc := 2308) (r := 2595)]; exact hpipe.2.2.1
    · rw [← dstReg_s2 (pc := 2308) (r := 2595)]; exact hpipe.2.2.2.2.2.1
    · rw [← dstReg_s2 (pc := 2559) (r := 2612)]; exact hpipe.2.2.2.1
    · rw [← dstReg_s2 (pc := 2559) (r := 2612)]; exact hpipe.2.2.1
  have hacm_r : regs 7206 = some (w32 v.accum) := by
    fin_cases b <;> dsimp only [PipeRegs] at hpipe
    · rw [← dstReg_s2 (pc := 2282) (r := 7206)]; exact hpipe.1.2.2.2.2.2.2.2.2.2.2.1
    · rw [← dstReg_s2 (pc := 2282) (r := 7206)]; exact hpipe.1.2.2.2.2.2.2.2.2.2.2.1
    · rw [← dstReg_s2 (pc := 2282) (r := 7206)]; exact hpipe.1.2.2.2.2.2.2.2.1
    · rw [← dstReg_s2 (pc := 2282) (r := 7206)]; exact hpipe.1.2.2.2.2.2.2.2.1
  obtain ⟨m0, hx0, hpv0, hfr0⟩ :=
    ep_setup_exec (L := L) (g := g) (cf := cf) (ld := (laneOf L g == ld))
      hacc_r ha_r hb_r hacm_r
  have hsetup_tbl : checkCodeTable kernel (epSetupSpec.tmpl b) :=
    unroll_table epSetupSpec_ok (List.mem_finRange b)
  have hsetup_core : corePath (epSetupSpec.tmpl b) = true := by fin_cases b <;> decide
  have hfr_lo : ∀ (r' : Nat → Option Value),
      (∀ reg, reg < pvBase b → r' reg = regs reg) →
      StartRegs p L g ⟨Site.pc (.pv b 0), r', cf, 0, [], none⟩ ∧
      PostBcastRegs L g v ⟨Site.pc (.pv b 0), r', cf, 0, [], none⟩ := fun r' hfr => by
    have hlt : ∀ reg ∈ ([1062, 1072, 1178, 2535, 6495, 7502, 7506, 7503, 1179, 1180, 9632,
        9624, 9625, 9626, 9627, 9628, 9629, 9630, 9631] : List Nat), reg < pvBase b := by
      fin_cases b <;> decide
    refine ⟨startRegs_frame hst fun r hr => hfr r (hlt r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)),
      postBcast_frame hpb fun r hr => hfr r (hlt r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))⟩
  have hpipe_fr : ∀ {pc' j' ld'} (r' : Nat → Option Value),
      (∀ reg, reg < pvBase b → r' reg = regs reg) →
      PvRegs v b j' ld' ⟨pc', r', cf, 0, [], none⟩ →
      (match b with
       | 0 => PipeLoopInv p L g v ⟨pc', r', cf, 0, [], none⟩ ∧
           r' (dstRegAt 2308) = some (w32 v.s4) ∧ PvRegs v 0 j' ld' ⟨pc', r', cf, 0, [], none⟩
       | 1 => PipeLoopInv p L g v ⟨pc', r', cf, 0, [], none⟩ ∧
           r' (dstRegAt 2346) = some (w32 (slot1 v)) ∧ r' (dstRegAt 2348) = some (w32 (kvp1 v)) ∧
           r' (dstRegAt 2350) = some (w32 (slotAddr L (slot1 v))) ∧
           r' (dstRegAt 2361) = some (w32 v.s6) ∧ PvRegs v 1 j' ld' ⟨pc', r', cf, 0, [], none⟩
       | 2 => PipeTailInv p L g v ⟨pc', r', cf, 0, [], none⟩ ∧
           r' (dstRegAt 2543) = some (w32 (slotAddr L v.slot)) ∧
           r' (dstRegAt 2559) = some (w32 v.s10) ∧ PvRegs v 2 j' ld' ⟨pc', r', cf, 0, [], none⟩
       | 3 => PipeTailInv p L g v ⟨pc', r', cf, 0, [], none⟩ ∧
           r' (dstRegAt 2543) = some (w32 (slotAddr L v.slot)) ∧
           PvRegs v 3 j' ld' ⟨pc', r', cf, 0, [], none⟩) := fun r' hfr hpv => by
    have hlo : ∀ reg, reg < 9624 → r' reg = regs reg := fun reg hr => by
      have hlt : 9624 < pvBase b := by fin_cases b <;> decide
      exact hfr reg (by omega)
    fin_cases b
    · obtain ⟨hl, -, hs4, -⟩ := hpipe
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := hl
      refine ⟨?_, ?_, hpv⟩
      · unfold PipeLoopInv
        rw [dstReg_s2 (pc := 1947) (r := 337), dstReg_s2 (pc := 1959) (r := 7139),
          dstReg_s2 (pc := 2109) (r := 1188), dstReg_s2 (pc := 2275) (r := 2610),
          dstReg_s2 (pc := 2276) (r := 2614), dstReg_s2 (pc := 2277) (r := 2615),
          dstReg_s2 (pc := 2278) (r := 2618), dstReg_s2 (pc := 2285) (r := 1190),
          dstReg_s2 (pc := 2286) (r := 7204), dstReg_s2 (pc := 2281) (r := 7205),
          dstReg_s2 (pc := 2282) (r := 7206), dstReg_s2 (pc := 2280) (r := 7207),
          dstReg_s2 (pc := 2283) (r := 7208), dstReg_s2 (pc := 2292) (r := 1191),
          dstReg_s2 (pc := 2293) (r := 2568), dstReg_s2 (pc := 2152) (r := 2574),
          dstReg_s2 (pc := 2214) (r := 2602)] at *
        exact ⟨(hlo _ (by decide)).trans a1, (hlo _ (by decide)).trans a2,
          (hlo _ (by decide)).trans a3, (hlo _ (by decide)).trans a4,
          (hlo _ (by decide)).trans a5, (hlo _ (by decide)).trans a6,
          (hlo _ (by decide)).trans a7, (hlo _ (by decide)).trans a8,
          (hlo _ (by decide)).trans a9, (hlo _ (by decide)).trans a10,
          (hlo _ (by decide)).trans a11, (hlo _ (by decide)).trans a12,
          (hlo _ (by decide)).trans a13, (hlo _ (by decide)).trans a14,
          (hlo _ (by decide)).trans a15, (hlo _ (by decide)).trans a16,
          (hlo _ (by decide)).trans a17⟩
      · rw [dstReg_s2 (pc := 2308) (r := 2595)] at hs4 ⊢; exact (hlo _ (by decide)).trans hs4
    · obtain ⟨hl, b1, b2, b3, b4, -, -, -⟩ := hpipe
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := hl
      refine ⟨?_, ?_, ?_, ?_, ?_, hpv⟩
      · unfold PipeLoopInv
        rw [dstReg_s2 (pc := 1947) (r := 337), dstReg_s2 (pc := 1959) (r := 7139),
          dstReg_s2 (pc := 2109) (r := 1188), dstReg_s2 (pc := 2275) (r := 2610),
          dstReg_s2 (pc := 2276) (r := 2614), dstReg_s2 (pc := 2277) (r := 2615),
          dstReg_s2 (pc := 2278) (r := 2618), dstReg_s2 (pc := 2285) (r := 1190),
          dstReg_s2 (pc := 2286) (r := 7204), dstReg_s2 (pc := 2281) (r := 7205),
          dstReg_s2 (pc := 2282) (r := 7206), dstReg_s2 (pc := 2280) (r := 7207),
          dstReg_s2 (pc := 2283) (r := 7208), dstReg_s2 (pc := 2292) (r := 1191),
          dstReg_s2 (pc := 2293) (r := 2568), dstReg_s2 (pc := 2152) (r := 2574),
          dstReg_s2 (pc := 2214) (r := 2602)] at *
        exact ⟨(hlo _ (by decide)).trans a1, (hlo _ (by decide)).trans a2,
          (hlo _ (by decide)).trans a3, (hlo _ (by decide)).trans a4,
          (hlo _ (by decide)).trans a5, (hlo _ (by decide)).trans a6,
          (hlo _ (by decide)).trans a7, (hlo _ (by decide)).trans a8,
          (hlo _ (by decide)).trans a9, (hlo _ (by decide)).trans a10,
          (hlo _ (by decide)).trans a11, (hlo _ (by decide)).trans a12,
          (hlo _ (by decide)).trans a13, (hlo _ (by decide)).trans a14,
          (hlo _ (by decide)).trans a15, (hlo _ (by decide)).trans a16,
          (hlo _ (by decide)).trans a17⟩
      · rw [dstReg_s2 (pc := 2346) (r := 1192)] at b1 ⊢; exact (hlo _ (by decide)).trans b1
      · rw [dstReg_s2 (pc := 2348) (r := 2572)] at b2 ⊢; exact (hlo _ (by decide)).trans b2
      · rw [dstReg_s2 (pc := 2350) (r := 1193)] at b3 ⊢; exact (hlo _ (by decide)).trans b3
      · rw [dstReg_s2 (pc := 2361) (r := 2600)] at b4 ⊢; exact (hlo _ (by decide)).trans b4
    · obtain ⟨ht, b1, -, b2, -⟩ := hpipe
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := ht
      refine ⟨?_, ?_, ?_, hpv⟩
      · unfold PipeTailInv
        rw [dstReg_s2 (pc := 1947) (r := 337), dstReg_s2 (pc := 1959) (r := 7139),
          dstReg_s2 (pc := 2275) (r := 2610), dstReg_s2 (pc := 2276) (r := 2614),
          dstReg_s2 (pc := 2277) (r := 2615), dstReg_s2 (pc := 2278) (r := 2618),
          dstReg_s2 (pc := 2281) (r := 7205), dstReg_s2 (pc := 2282) (r := 7206),
          dstReg_s2 (pc := 2280) (r := 7207), dstReg_s2 (pc := 2283) (r := 7208)] at *
        exact ⟨(hlo _ (by decide)).trans a1, (hlo _ (by decide)).trans a2,
          (hlo _ (by decide)).trans a3, (hlo _ (by decide)).trans a4,
          (hlo _ (by decide)).trans a5, (hlo _ (by decide)).trans a6,
          (hlo _ (by decide)).trans a7, (hlo _ (by decide)).trans a8,
          (hlo _ (by decide)).trans a9, (hlo _ (by decide)).trans a10⟩
      · rw [dstReg_s2 (pc := 2543) (r := 1194)] at b1 ⊢; exact (hlo _ (by decide)).trans b1
      · rw [dstReg_s2 (pc := 2559) (r := 2612)] at b2 ⊢; exact (hlo _ (by decide)).trans b2
    · obtain ⟨ht, b1, -, -, -⟩ := hpipe
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := ht
      refine ⟨?_, ?_, hpv⟩
      · unfold PipeTailInv
        rw [dstReg_s2 (pc := 1947) (r := 337), dstReg_s2 (pc := 1959) (r := 7139),
          dstReg_s2 (pc := 2275) (r := 2610), dstReg_s2 (pc := 2276) (r := 2614),
          dstReg_s2 (pc := 2277) (r := 2615), dstReg_s2 (pc := 2278) (r := 2618),
          dstReg_s2 (pc := 2281) (r := 7205), dstReg_s2 (pc := 2282) (r := 7206),
          dstReg_s2 (pc := 2280) (r := 7207), dstReg_s2 (pc := 2283) (r := 7208)] at *
        exact ⟨(hlo _ (by decide)).trans a1, (hlo _ (by decide)).trans a2,
          (hlo _ (by decide)).trans a3, (hlo _ (by decide)).trans a4,
          (hlo _ (by decide)).trans a5, (hlo _ (by decide)).trans a6,
          (hlo _ (by decide)).trans a7, (hlo _ (by decide)).trans a8,
          (hlo _ (by decide)).trans a9, (hlo _ (by decide)).trans a10⟩
      · rw [dstReg_s2 (pc := 2543) (r := 1194)] at b1 ⊢; exact (hlo _ (by decide)).trans b1
  by_cases hld : laneOf L g = ld
  · have hdec : (laneOf L g == ld) = true := beq_iff_eq.mpr hld
    rw [hdec] at hx0 hpv0
    refine mkStep (d' := ⟨.pv b 0, v⟩) (by simp [succ, he, hld]) hsetup_tbl hsetup_core ?_
    rw [nxs rfl, hdec]
    obtain ⟨hst', hpb'⟩ := hfr_lo (toRegsOver m0 regs) (fun reg hr => hfr0 reg (.inl hr))
    refine ⟨_, hx0, rfl, rfl, rfl, rfl, hst', hpb', ?_⟩
    have hpf := hpipe_fr (pc' := Site.pc (.pv b 0)) (j' := 0) (ld' := true)
      (toRegsOver m0 regs) (fun reg hr => hfr0 reg (.inl hr)) hpv0
    fin_cases b <;> exact hpf
  · have hdec : (laneOf L g == ld) = false := beq_false_of_ne hld
    rw [hdec] at hx0 hpv0
    let pSkip := epSetupSpec.tmpl b ++
      ((pvSiteSpec.tmpl (b, 0) ++ pvStepSpec.tmpl (b, 0)) ++
      ((pvSiteSpec.tmpl (b, 1) ++ pvStepSpec.tmpl (b, 1)) ++
      ((pvSiteSpec.tmpl (b, 2) ++ pvStepSpec.tmpl (b, 2)) ++
      ((pvSiteSpec.tmpl (b, 3) ++ pvStepSpec.tmpl (b, 3)) ++
      ((pvSiteSpec.tmpl (b, 4) ++ pvStepSpec.tmpl (b, 4)) ++
       pvSiteSpec.tmpl (b, 5))))))
    have hsite := fun (j : Fin 8) => unroll_table pvSiteSpec_ok (List.mem_flatMap.mpr
      ⟨b, List.mem_finRange b, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
    have hstep_tbl := fun (j : Fin 8) (hj : j ∈ ([0, 1, 2, 3, 4, 6] : List (Fin 8))) =>
      unroll_table pvStepSpec_ok (List.mem_flatMap.mpr
        ⟨b, List.mem_finRange b, List.mem_map.mpr ⟨j, hj, rfl⟩⟩)
    have hpSkip_tbl : checkCodeTable kernel pSkip :=
      appT hsetup_tbl
        (appT (appT (hsite 0) (hstep_tbl 0 (by decide)))
        (appT (appT (hsite 1) (hstep_tbl 1 (by decide)))
        (appT (appT (hsite 2) (hstep_tbl 2 (by decide)))
        (appT (appT (hsite 3) (hstep_tbl 3 (by decide)))
        (appT (appT (hsite 4) (hstep_tbl 4 (by decide))) (hsite 5))))))
    have hpSkip_core : corePath pSkip = true := by dsimp only [pSkip]; fin_cases b <;> decide
    refine mkStep (d' := ⟨.mw b false, v⟩) (by simp [succ, he, hld]) hpSkip_tbl hpSkip_core ?_
    rw [nxs rfl, hdec]
    obtain ⟨m1, hx1, hpv1, hfr1⟩ := ep_skip_step (L := L) (g := g) (j := 0) (by decide) hpv0
    obtain ⟨m2, hx2, hpv2, hfr2⟩ := ep_skip_step (L := L) (g := g) (j := 1) (by decide) hpv1
    obtain ⟨m3, hx3, hpv3, hfr3⟩ := ep_skip_step (L := L) (g := g) (j := 2) (by decide) hpv2
    obtain ⟨m4, hx4, hpv4, hfr4⟩ := ep_skip_step (L := L) (g := g) (j := 3) (by decide) hpv3
    obtain ⟨m5, hx5, hpv5, hfr5⟩ := ep_skip_step (L := L) (g := g) (j := 4) (by decide) hpv4
    obtain ⟨ha1, -⟩ := pv_anchors b
    have hgrd5 : toRegsOver m5 (toRegsOver m4 (toRegsOver m3 (toRegsOver m2
        (toRegsOver m1 (toRegsOver m0 regs))))) (pvBase b) = some (.pred false) := by
      rw [← ha1]; exact hpv5.1
    have hx_last : execPath [] L g (pvSiteSpec.tmpl (b, 5))
        ⟨Site.pc (.pv b 5), toRegsOver m5 (toRegsOver m4 (toRegsOver m3 (toRegsOver m2
          (toRegsOver m1 (toRegsOver m0 regs))))), cf, 0, [], none⟩ =
        some ⟨Site.pc (.mw b false), toRegsOver m5 (toRegsOver m4 (toRegsOver m3 (toRegsOver m2
          (toRegsOver m1 (toRegsOver m0 regs))))), cf, 0, [], none⟩ := by
      have hpc_mw : Site.pc (.pv b 5) + 1 = Site.pc (.mw b false) := by fin_cases b <;> decide
      rw [← hpc_mw]; exact exec_guard_skip hgrd5
    have hpc01 : Site.pc (.pv b 0) + 3 = Site.pc (.pv b 1) := by fin_cases b <;> decide
    have hpc12 : Site.pc (.pv b 1) + 3 = Site.pc (.pv b 2) := by fin_cases b <;> decide
    have hpc23 : Site.pc (.pv b 2) + 3 = Site.pc (.pv b 3) := by fin_cases b <;> decide
    have hpc34 : Site.pc (.pv b 3) + 3 = Site.pc (.pv b 4) := by fin_cases b <;> decide
    have hpc45 : Site.pc (.pv b 4) + 3 = Site.pc (.pv b 5) := by fin_cases b <;> decide
    rw [hpc01] at hx1; rw [hpc12] at hx2; rw [hpc23] at hx3; rw [hpc34] at hx4; rw [hpc45] at hx5
    have hfull : execPath [] L g pSkip
        ⟨Site.pc (.ep b) + 1, toRegsOver [(pvBase b, .pred false)] regs, cf, 0, [], none⟩ =
        some ⟨Site.pc (.mw b false), toRegsOver m5 (toRegsOver m4 (toRegsOver m3 (toRegsOver m2
          (toRegsOver m1 (toRegsOver m0 regs))))), cf, 0, [], none⟩ := by
      have ha5 := (execPath_append (L := L) (g := g) _ (pvSiteSpec.tmpl (b, 5)) _ _ hx5).trans
        hx_last
      have ha4 := (execPath_append (L := L) (g := g) _ _ _ _ hx4).trans ha5
      have ha3 := (execPath_append (L := L) (g := g) _ _ _ _ hx3).trans ha4
      have ha2 := (execPath_append (L := L) (g := g) _ _ _ _ hx2).trans ha3
      have ha1 := (execPath_append (L := L) (g := g) _ _ _ _ hx1).trans ha2
      exact (execPath_append (L := L) (g := g) _ _ _ _ hx0).trans ha1
    have hfr_all : ∀ reg, reg < pvBase b →
        toRegsOver m5 (toRegsOver m4 (toRegsOver m3 (toRegsOver m2
          (toRegsOver m1 (toRegsOver m0 regs))))) reg = regs reg := fun reg hr => by
      rw [hfr5 reg (by omega) (by omega), hfr4 reg (by omega) (by omega),
          hfr3 reg (by omega) (by omega), hfr2 reg (by omega) (by omega),
          hfr1 reg (by omega) (by omega), hfr0 reg (.inl hr)]
    obtain ⟨hst', hpb'⟩ := hfr_lo _ hfr_all
    refine ⟨_, hfull, rfl, rfl, rfl, rfl,
      ⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1, hst'.2.2.2.2.1, hst'.2.2.2.2.2.1,
        hst'.2.2.2.2.2.2.1, hst'.2.2.2.2.2.2.2⟩, hpb', ?_⟩
    have hpv5' : PvRegs v b 5 false ⟨Site.pc (.mw b false),
        toRegsOver m5 (toRegsOver m4 (toRegsOver m3 (toRegsOver m2
          (toRegsOver m1 (toRegsOver m0 regs))))), cf, 0, [], none⟩ := by
      exact hpv5
    have hpf := hpipe_fr (pc' := Site.pc (.mw b false)) (j' := 5) (ld' := false)
      _ hfr_all hpv5'
    fin_cases b <;> exact hpf

/-! ## 12. `stepAt_ce` (all 12 `ce c`) and `stepAt_cm` (all 12 `cm c`) -/

private def ceBranchSpec : UnrollSpec (Fin 12) :=
  ⟨fun c => let pc := Site.pc (.ce c); let p := cePred c
    [(pc + 1, ⟨none, .int ⟨.not, .pred, false, [some (p + 1)], [.reg p]⟩⟩),
     (pc + 2, ⟨some (p + 1, false), .bra (pc + 4) false⟩)], List.finRange 12⟩

private theorem ceBranchSpec_ok : checkUnrollCode kernel ceBranchSpec := chkS2 (by kernel_rfl)

private theorem exec_ce_true {L : Launch} {g pc pr : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} :
    execPath [] L g
      [(pc + 1, ⟨none, .int ⟨.not, .pred, false, [some (pr + 1)], [.reg pr]⟩⟩),
       (pc + 2, ⟨some (pr + 1, false), .bra (pc + 4) false⟩)]
      ⟨pc + 1, toRegsOver [(pr, .pred true)] regs, cf, 0, [], none⟩ =
    some ⟨pc + 3, toRegsOver [(pr, .pred true), (pr + 1, .pred false)] regs, cf, 0, [], none⟩ := by
  have h1 : execInstr [] L g
      ⟨none, .int ⟨.not, .pred, false, [some (pr + 1)], [.reg pr]⟩⟩
      ⟨pc + 1, toRegsOver [(pr, .pred true)] regs, cf, 0, [], none⟩ =
      some ⟨pc + 2, toRegsOver [(pr, .pred true), (pr + 1, .pred false)] regs,
        cf, 0, [], none⟩ := by
    have hrule : (Op.int ⟨.not, .pred, false, [some (pr + 1)], [.reg pr]⟩).rule =
        some .threadInt := rfl
    apply execInstr_unguarded rfl
      (by simp [Op.isLocal, Op.varyingSregs, List.filterMap, Opnd.varying?, List.isEmpty])
    simp only [execLocalA, List.findSome?, execLocalRule, execLocal, hrule,
      execInt, DType.width, readPred, readReg, toRegsOver_cons, beq_self_eq_true,
      ↓reduceIte, bind, Except.bind, pure, Except.pure, PTX.next, setReg, Except.ok.injEq,
      TState.mk.injEq, true_and, and_true]
    funext r; simp only [Function.update_apply, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
    split_ifs <;> first | rfl | omega
  have hne : (pr + 1 == pr) = false := by simp
  have h2 : execInstr [] L g ⟨some (pr + 1, false), .bra (pc + 4) false⟩
      ⟨pc + 2, toRegsOver [(pr, .pred true), (pr + 1, .pred false)] regs, cf, 0, [], none⟩ =
      some ⟨pc + 3, toRegsOver [(pr, .pred true), (pr + 1, .pred false)] regs, cf, 0, [],
        none⟩ := by
    simpa only [PTX.skip, show pc + 2 + 1 = pc + 3 by omega] using
      (execInstr_guarded_false (A := []) (L := L) (g := g) (b := false) rfl
        (by simp [toRegsOver_cons, hne]) rfl)
  exact execPath_two rfl h1 rfl h2

private theorem exec_ce_false {L : Launch} {g pc pr : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} :
    execPath [] L g
      [(pc + 1, ⟨none, .int ⟨.not, .pred, false, [some (pr + 1)], [.reg pr]⟩⟩),
       (pc + 2, ⟨some (pr + 1, false), .bra (pc + 4) false⟩)]
      ⟨pc + 1, toRegsOver [(pr, .pred false)] regs, cf, 0, [], none⟩ =
    some ⟨pc + 4, toRegsOver [(pr, .pred false), (pr + 1, .pred true)] regs, cf, 0, [], none⟩ := by
  have h1 : execInstr [] L g
      ⟨none, .int ⟨.not, .pred, false, [some (pr + 1)], [.reg pr]⟩⟩
      ⟨pc + 1, toRegsOver [(pr, .pred false)] regs, cf, 0, [], none⟩ =
      some ⟨pc + 2, toRegsOver [(pr, .pred false), (pr + 1, .pred true)] regs, cf, 0, [],
        none⟩ := by
    have hrule : (Op.int ⟨.not, .pred, false, [some (pr + 1)], [.reg pr]⟩).rule =
        some .threadInt := rfl
    apply execInstr_unguarded rfl
      (by simp [Op.isLocal, Op.varyingSregs, List.filterMap, Opnd.varying?, List.isEmpty])
    simp only [execLocalA, List.findSome?, execLocalRule, execLocal, hrule,
      execInt, DType.width, readPred, readReg, toRegsOver_cons, beq_self_eq_true,
      ↓reduceIte, bind, Except.bind, pure, Except.pure, PTX.next, setReg, Except.ok.injEq,
      TState.mk.injEq, true_and, and_true]
    funext r; simp only [Function.update_apply, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]
    split_ifs <;> first | rfl | omega
  have hne : (pr + 1 == pr) = false := by simp
  have h2 : execInstr [] L g ⟨some (pr + 1, false), .bra (pc + 4) false⟩
      ⟨pc + 2, toRegsOver [(pr, .pred false), (pr + 1, .pred true)] regs, cf, 0, [], none⟩ =
      some ⟨pc + 4, toRegsOver [(pr, .pred false), (pr + 1, .pred true)] regs, cf, 0, [],
        none⟩ := by
    apply execInstr_guarded_true (b := true) rfl (by simp [toRegsOver_cons, hne]) rfl
      (by simp [Op.isLocal])
    simp [execLocalA, execLocalRule, execLocal, Op.rule, execBranch, pure, Except.pure]
  exact execPath_two rfl h1 rfl h2

private theorem cmPost_2 {p : Params} {L : Launch} {g : Nat} (v : V)
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨2275, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨2275, regs, cf, 0, [], none⟩)
    (hpipe : PipeRegs p L g ⟨.cm 2, v⟩ ⟨2275, regs, cf, 0, [], none⟩) :
    ∃ path, checkCodeTable kernel path ∧ corePath path = true ∧
      ∃ t', execPath [] L g path ⟨2275, regs, cf, 0, [], none⟩ = some t' ∧
        AtD p L g (ceNext p L g ⟨.cm 2, v⟩ 2) t' := by
  have hregs : (⟨2275, regs, cf, 0, [], none⟩ : TState) =
      ⟨2275, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  obtain ⟨⟨a1, a2, a3, a4, -⟩, a6, a7⟩ := hpipe
  have h2535 : regs 2535 = some (b32 L.sharedBase) := (startRegs_val hst).2.2.2.1
  have h1189 : regs 1189 = some (.bits 32 (blocks p L g v)) := by
    rw [← dstReg_s2 (pc := 2139) (r := 1189)]; exact a4
  by_cases hlt : scmpi .lt .s (blocks p L g v) 2 = true
  · refine ⟨Paths2.path_entry_480, Paths2.path_entry_480_ok, by decide, ?_⟩
    simp only [ceNext, enterLoop, hlt, ↓reduceIte]
    rw [hregs]
    apply Exists.intro; constructor
    · dsimp only [Paths2.path_entry_480, Site.pc]; pcc_mma [h2535, h1189, b32]
      simp only [scmpi, r32, i32, PTX.compare] at hlt; erw [hlt]
      pcc_mma []
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 1947) (r := 337)] at a1 ⊢; pf [a1]
      · rw [dstReg_s2 (pc := 1959) (r := 7139)] at a2 ⊢; pf [a2]
      · rw [dstReg_s2 (pc := 2275) (r := 2610)]; ppo [sbi, b32, addi, sbW, r32, i32]
      · rw [dstReg_s2 (pc := 2276) (r := 2614)]; ppo [sbi, b32, addi, sbW, r32, i32]
      · rw [dstReg_s2 (pc := 2277) (r := 2615)]; ppo [sbi, b32, addi, sbW, r32, i32]
      · rw [dstReg_s2 (pc := 2278) (r := 2618)]; ppo [sbi, b32, addi, sbW, r32, i32]
      · rw [dstReg_s2 (pc := 2281) (r := 7205)]; ppo [w32, i32]
      · rw [dstReg_s2 (pc := 2282) (r := 7206)]; ppo [w32, i32]
      · rw [dstReg_s2 (pc := 2280) (r := 7207)]; ppo [w32, i32]
      · rw [dstReg_s2 (pc := 2283) (r := 7208)]; ppo [w32, i32]
  · have hltf : scmpi .lt .s (blocks p L g v) 2 = false := Bool.eq_false_iff.mpr hlt
    refine ⟨Paths2.path_entry_480 ++ Paths2.path_entry_481 ++ Paths2.path_entry_482,
      appT (appT Paths2.path_entry_480_ok Paths2.path_entry_481_ok) Paths2.path_entry_482_ok,
      by decide, ?_⟩
    simp only [ceNext, enterLoop, hltf, Bool.false_eq_true, ↓reduceIte]
    rw [hregs]
    have hx1 : ∃ m1, execPath [] L g Paths2.path_entry_480
        ⟨2275, toRegsOver [] regs, cf, 0, [], none⟩ =
        some ⟨2285, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
        toRegsOver m1 regs 2610 = some (sbi L 96) ∧
        toRegsOver m1 regs 2614 = some (sbi L 112) ∧
        toRegsOver m1 regs 2615 = some (sbi L 104) ∧
        toRegsOver m1 regs 2618 = some (sbi L 120) ∧
        StartRegs p L g ⟨2285, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
        PostBcastRegs L g v ⟨2285, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
        (∀ reg ∈ ([337, 7139, 1188, 1189, 2535, 2574, 2602] : List Nat),
          toRegsOver m1 regs reg = regs reg) := by
      apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [Paths2.path_entry_480]; pcc_mma [h2535, h1189, b32]
        simp only [scmpi, r32, i32, PTX.compare] at hltf; erw [hltf]
        pcc_mma []
      · ppo [sbi, b32, addi, sbW, r32, i32]
      · ppo [sbi, b32, addi, sbW, r32, i32]
      · ppo [sbi, b32, addi, sbW, r32, i32]
      · ppo [sbi, b32, addi, sbW, r32, i32]
      · exact startRegs_over hst
      · exact postBcast_over hpb
      · intro reg hreg
        exact toRegsOver_of_fresh (List.all_eq_true.mp (by
          simp only [List.map_cons, List.map_nil]; decide) reg hreg)
    obtain ⟨m1, hex1, h2610, h2614, h2615, h2618, hst1, hpb1, hfr1⟩ := hx1
    simp only [List.append_assoc]
    erw [execPath_append _ _ _ _ hex1]
    have h2535_1 : toRegsOver m1 regs 2535 = some (b32 L.sharedBase) :=
      (hfr1 2535 (by simp)).trans h2535
    have h1189_1 : toRegsOver m1 regs 1189 = some (.bits 32 (blocks p L g v)) :=
      (hfr1 1189 (by simp)).trans h1189
    have hx2 : ∃ m2, execPath [] L g Paths2.path_entry_481
        ⟨2285, toRegsOver [] (toRegsOver m1 regs), cf, 0, [], none⟩ =
        some ⟨2291, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ ∧
        toRegsOver m2 (toRegsOver m1 regs) 1190 = some (sbi L 88) ∧
        toRegsOver m2 (toRegsOver m1 regs) 7204 = some (w32 (neg32 (blocks p L g v))) ∧
        toRegsOver m2 (toRegsOver m1 regs) 7205 = some (w32 (i32 0)) ∧
        toRegsOver m2 (toRegsOver m1 regs) 7206 = some (w32 (i32 0)) ∧
        toRegsOver m2 (toRegsOver m1 regs) 7207 = some (w32 (i32 1)) ∧
        toRegsOver m2 (toRegsOver m1 regs) 7208 = some (w32 (i32 0)) ∧
        StartRegs p L g ⟨2291, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ ∧
        PostBcastRegs L g v ⟨2291, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ ∧
        (∀ reg ∈ ([337, 7139, 1188, 2610, 2614, 2615, 2618, 2535, 2574, 2602] : List Nat),
          toRegsOver m2 (toRegsOver m1 regs) reg = toRegsOver m1 regs reg) := by
      apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [Paths2.path_entry_481]; pcc_mma [h2535_1, h1189_1, b32]
      · ppo [sbi, b32, addi, sbW, r32, i32]
      · ppo [w32, neg32, r32]
      · ppo [w32, i32]
      · ppo [w32, i32]
      · ppo [w32, i32]
      · ppo [w32, i32]
      · exact startRegs_over hst1
      · exact postBcast_over hpb1
      · intro reg hreg
        exact toRegsOver_of_fresh (List.all_eq_true.mp (by
          simp only [List.map_cons, List.map_nil]; decide) reg hreg)
    obtain ⟨m2, hex2, h1190, h7204, h7205, h7206, h7207, h7208, hst2, hpb2, hfr2⟩ := hx2
    erw [execPath_append _ _ _ _ hex2]
    have h2535_2 : toRegsOver m2 (toRegsOver m1 regs) 2535 = some (b32 L.sharedBase) :=
      (hfr2 2535 (by simp)).trans h2535_1
    have hregs2 : (⟨2291, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ : TState) =
        ⟨2291, toRegsOver [] (toRegsOver m2 (toRegsOver m1 regs)), cf, 0, [], none⟩ := rfl
    rw [hregs2]
    apply Exists.intro; constructor
    · dsimp only [Paths2.path_entry_482]; pcc_mma [h2535_2, h7207, b32, w32]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst2, postBcast_over hpb2,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 1947) (r := 337)] at a1 ⊢
        exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
          ((hfr2 337 (by simp)).trans ((hfr1 337 (by simp)).trans a1))
      · rw [dstReg_s2 (pc := 1959) (r := 7139)] at a2 ⊢
        exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
          ((hfr2 7139 (by simp)).trans ((hfr1 7139 (by simp)).trans a2))
      · rw [dstReg_s2 (pc := 2109) (r := 1188)] at a3 ⊢
        exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
          ((hfr2 1188 (by simp)).trans ((hfr1 1188 (by simp)).trans a3))
      · rw [dstReg_s2 (pc := 2275) (r := 2610)]
        exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
          ((hfr2 2610 (by simp)).trans h2610)
      · rw [dstReg_s2 (pc := 2276) (r := 2614)]
        exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
          ((hfr2 2614 (by simp)).trans h2614)
      · rw [dstReg_s2 (pc := 2277) (r := 2615)]
        exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
          ((hfr2 2615 (by simp)).trans h2615)
      · rw [dstReg_s2 (pc := 2278) (r := 2618)]
        exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
          ((hfr2 2618 (by simp)).trans h2618)
      · rw [dstReg_s2 (pc := 2285) (r := 1190)]
        exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans h1190
      · rw [dstReg_s2 (pc := 2286) (r := 7204)]
        exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans h7204
      · rw [dstReg_s2 (pc := 2281) (r := 7205)]
        exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans h7205
      · rw [dstReg_s2 (pc := 2282) (r := 7206)]
        exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans h7206
      · rw [dstReg_s2 (pc := 2280) (r := 7207)]
        exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans h7207
      · rw [dstReg_s2 (pc := 2283) (r := 7208)]
        exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans h7208
      · rw [dstReg_s2 (pc := 2292) (r := 1191)]
        ppo [w32, slotAddr, add32, sbW, shl, r32, i32, show min 3 32 = 3 by decide]
      · rw [dstReg_s2 (pc := 2293) (r := 2568)]
        ppo [w32, slotAddr, add32, addi, sbW, shl, r32, i32, show min 3 32 = 3 by decide]
      · rw [dstReg_s2 (pc := 2152) (r := 2574)] at a6 ⊢
        exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
          ((hfr2 2574 (by simp)).trans ((hfr1 2574 (by simp)).trans a6))
      · rw [dstReg_s2 (pc := 2214) (r := 2602)] at a7 ⊢
        exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
          ((hfr2 2602 (by simp)).trans ((hfr1 2602 (by simp)).trans a7))

private theorem cmPost {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (c : Fin 12) (v : V) {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨Site.pc (.cm c) + 1, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨Site.pc (.cm c) + 1, regs, cf, 0, [], none⟩)
    (hpipe : PipeRegs p L g ⟨.cm c, v⟩ ⟨Site.pc (.cm c) + 1, regs, cf, 0, [], none⟩) :
    ∃ path, checkCodeTable kernel path ∧ corePath path = true ∧
      ∃ t', execPath [] L g path ⟨Site.pc (.cm c) + 1, regs, cf, 0, [], none⟩ = some t' ∧
        AtD p L g (ceNext p L g ⟨.cm c, v⟩ c) t' := by
  have hregs : ∀ pc, (⟨pc, regs, cf, 0, [], none⟩ : TState) =
      ⟨pc, toRegsOver [] regs, cf, 0, [], none⟩ := fun _ => rfl
  fin_cases c
  · refine ⟨Paths2.path_entry_473, Paths2.path_entry_473_ok, by decide, ?_⟩
    rw [hregs]
    apply Exists.intro; constructor
    · dsimp only [Paths2.path_entry_473, Site.pc]; pcc_mma []
    · obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩ := hpipe
      refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
        ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 1947) (r := 337)] at a1 ⊢; pf [a1]
      · rw [dstReg_s2 (pc := 1959) (r := 7139)] at a2 ⊢; pf [a2]
      · rw [dstReg_s2 (pc := 2109) (r := 1188)] at a3 ⊢; pf [a3]
      · rw [dstReg_s2 (pc := 2139) (r := 1189)] at a4 ⊢; pf [a4]
      · rw [dstReg_s2 (pc := 2106) (r := 2562)] at a5 ⊢; pf [a5]
      · rw [dstReg_s2 (pc := 2151) (r := 2564)] at a6 ⊢; pf [a6]
      · rw [dstReg_s2 (pc := 2152) (r := 2574)] at a7 ⊢; pf [a7]
      · rw [dstReg_s2 (pc := 2209) (r := 2563)]; ppo [w32, i32]
  · exact ⟨[], rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, hst, hpb, hpipe⟩
  · exact cmPost_2 v hst hpb hpipe
  · exact ⟨[], rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, hst, hpb, hpipe⟩
  · refine ⟨Paths2.path_entry_521, Paths2.path_entry_521_ok, by decide, ?_⟩
    rw [hregs]
    apply Exists.intro; constructor
    · dsimp only [Paths2.path_entry_521, Site.pc]; pcc_mma []
    · obtain ⟨hl, b1, b2, b3, b4⟩ := hpipe
      refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
        pipeLoopInv_over hl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 2346) (r := 1192)] at b1 ⊢; pf [b1]
      · rw [dstReg_s2 (pc := 2348) (r := 2572)] at b2 ⊢; pf [b2]
      · rw [dstReg_s2 (pc := 2350) (r := 1193)] at b3 ⊢; pf [b3]
      · rw [dstReg_s2 (pc := 2361) (r := 2600)] at b4 ⊢; pf [b4]
      · rw [dstReg_s2 (pc := 2463) (r := 2601)]; ppo [w32, i32]
  · exact ⟨[], rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, hst, hpb, hpipe⟩
  · obtain ⟨hl, b1, b2, -⟩ := hpipe
    have h1192 : regs 1192 = some (w32 (slot1 v)) := by
      rw [← dstReg_s2 (pc := 2346) (r := 1192)]; exact b1
    have h2572 : regs 2572 = some (w32 (kvp1 v)) := by
      rw [← dstReg_s2 (pc := 2348) (r := 2572)]; exact b2
    have h7204 : regs 7204 = some (w32 v.trip) := by
      rw [← dstReg_s2 (pc := 2286) (r := 7204)]; exact hl.2.2.2.2.2.2.2.2.1
    have h7205 : regs 7205 = some (w32 v.pp) := by
      rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hl.2.2.2.2.2.2.2.2.2.1
    by_cases hne : scmpi .ne .b (addi v.trip 1) (-1) = true
    · refine ⟨Paths2.path_entry_525 ++ Paths2.path_entry_482,
        appT Paths2.path_entry_525_ok Paths2.path_entry_482_ok, by decide, ?_⟩
      simp only [ceNext, loopEnd, hne, ↓reduceIte]
      rw [hregs]
      have hx1 : ∃ m1, execPath [] L g Paths2.path_entry_525
          ⟨2524, toRegsOver [] regs, cf, 0, [], none⟩ =
          some ⟨2291, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
          toRegsOver m1 regs 7207 =
            some (w32 (sel (scmpi .eq .b (addi (slot1 v) 1) 3) (i32 0) (addi (slot1 v) 1))) ∧
          toRegsOver m1 regs 7208 =
            some (w32 (xor32 (kvp1 v) (sel (scmpi .eq .b (addi (slot1 v) 1) 3) (i32 1) (i32 0)))) ∧
          toRegsOver m1 regs 7205 = some (w32 (xori v.pp 1)) ∧
          toRegsOver m1 regs 7204 = some (w32 (addi v.trip 1)) ∧
          toRegsOver m1 regs 7206 = some (w32 (i32 1)) ∧
          StartRegs p L g ⟨2291, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
          PostBcastRegs L g v ⟨2291, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
          (∀ reg ∈ ([337, 7139, 1188, 2610, 2614, 2615, 2618, 1190, 2535, 2574, 2602] : List Nat),
            toRegsOver m1 regs reg = regs reg) := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [Paths2.path_entry_525]; pcc_mma [h1192, h2572, h7204, h7205, w32]
          simp only [scmpi, addi, r32, i32, PTX.compare, truncBits_idem] at hne; erw [hne]
          pcc_mma []
        · ppo [w32, sel, scmpi, addi, r32, i32]
        · ppo [w32, xor32, sel, scmpi, addi, r32, i32]
        · ppo [w32, xori, r32, i32]
        · ppo [w32, addi, r32, i32]
        · ppo [w32, i32]
        · exact startRegs_over hst
        · exact postBcast_over hpb
        · intro reg hreg
          exact toRegsOver_of_fresh (List.all_eq_true.mp (by
            simp only [List.map_cons, List.map_nil]; decide) reg hreg)
      obtain ⟨m1, hex1, hs7, hk8, hp5, ht4, ha6, hst1, hpb1, hfr1⟩ := hx1
      dsimp only [Site.pc]; erw [execPath_append _ _ _ _ hex1]
      have h2535_1 : toRegsOver m1 regs 2535 = some (b32 L.sharedBase) :=
        (hfr1 2535 (by simp)).trans (startRegs_val hst).2.2.2.1
      have hregs1 : (⟨2291, toRegsOver m1 regs, cf, 0, [], none⟩ : TState) =
          ⟨2291, toRegsOver [] (toRegsOver m1 regs), cf, 0, [], none⟩ := rfl
      rw [hregs1]
      apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_482]; pcc_mma [h2535_1, hs7, b32, w32]
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, -, -, -, -, -, -, a16, a17⟩ := hl
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst1, postBcast_over hpb1,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at a1 ⊢; pf [(hfr1 337 (by simp)).trans a1]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at a2 ⊢; pf [(hfr1 7139 (by simp)).trans a2]
        · rw [dstReg_s2 (pc := 2109) (r := 1188)] at a3 ⊢; pf [(hfr1 1188 (by simp)).trans a3]
        · rw [dstReg_s2 (pc := 2275) (r := 2610)] at a4 ⊢; pf [(hfr1 2610 (by simp)).trans a4]
        · rw [dstReg_s2 (pc := 2276) (r := 2614)] at a5 ⊢; pf [(hfr1 2614 (by simp)).trans a5]
        · rw [dstReg_s2 (pc := 2277) (r := 2615)] at a6 ⊢; pf [(hfr1 2615 (by simp)).trans a6]
        · rw [dstReg_s2 (pc := 2278) (r := 2618)] at a7 ⊢; pf [(hfr1 2618 (by simp)).trans a7]
        · rw [dstReg_s2 (pc := 2285) (r := 1190)] at a8 ⊢; pf [(hfr1 1190 (by simp)).trans a8]
        · rw [dstReg_s2 (pc := 2286) (r := 7204)]; pf [ht4]
        · rw [dstReg_s2 (pc := 2281) (r := 7205)]; pf [hp5]
        · rw [dstReg_s2 (pc := 2282) (r := 7206)]; pf [ha6]
        · rw [dstReg_s2 (pc := 2280) (r := 7207)]; pf [hs7]
        · rw [dstReg_s2 (pc := 2283) (r := 7208)]; pf [hk8]
        · rw [dstReg_s2 (pc := 2292) (r := 1191)]
          ppo [w32, slotAddr, add32, sbW, shl, r32, i32, show min 3 32 = 3 by decide]
        · rw [dstReg_s2 (pc := 2293) (r := 2568)]
          ppo [w32, slotAddr, add32, addi, sbW, shl, r32, i32, show min 3 32 = 3 by decide]
        · rw [dstReg_s2 (pc := 2152) (r := 2574)] at a16 ⊢; pf [(hfr1 2574 (by simp)).trans a16]
        · rw [dstReg_s2 (pc := 2214) (r := 2602)] at a17 ⊢; pf [(hfr1 2602 (by simp)).trans a17]
    · have hnef : scmpi .ne .b (addi v.trip 1) (-1) = false := Bool.eq_false_iff.mpr hne
      refine ⟨Paths2.path_entry_525, Paths2.path_entry_525_ok, by decide, ?_⟩
      simp only [ceNext, loopEnd, hnef, Bool.false_eq_true, ↓reduceIte]
      rw [hregs]
      apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_525]; pcc_mma [h1192, h2572, h7204, h7205, w32]
        simp only [scmpi, addi, r32, i32, PTX.compare, truncBits_idem] at hnef; erw [hnef]
        pcc_mma []
      · obtain ⟨a1, a2, -, a4, a5, a6, a7, -, -, -, -, -, -, -, -, -, -⟩ := hl
        refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at a1 ⊢; pf [a1]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at a2 ⊢; pf [a2]
        · rw [dstReg_s2 (pc := 2275) (r := 2610)] at a4 ⊢; pf [a4]
        · rw [dstReg_s2 (pc := 2276) (r := 2614)] at a5 ⊢; pf [a5]
        · rw [dstReg_s2 (pc := 2277) (r := 2615)] at a6 ⊢; pf [a6]
        · rw [dstReg_s2 (pc := 2278) (r := 2618)] at a7 ⊢; pf [a7]
        · rw [dstReg_s2 (pc := 2281) (r := 7205)]; ppo [w32, xori, r32, i32]
        · rw [dstReg_s2 (pc := 2282) (r := 7206)]; ppo [w32, i32]
        · rw [dstReg_s2 (pc := 2280) (r := 7207)]; ppo [w32, sel, scmpi, addi, r32, i32]
        · rw [dstReg_s2 (pc := 2283) (r := 7208)]; ppo [w32, xor32, sel, scmpi, addi, r32, i32]
  · exact ⟨[], rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, hst, hpb, hpipe⟩
  · refine ⟨Paths2.path_entry_528, Paths2.path_entry_528_ok, by decide, ?_⟩
    rw [hregs]
    have h2535 : regs 2535 = some (b32 L.sharedBase) := (startRegs_val hst).2.2.2.1
    have h7207 : regs 7207 = some (w32 v.slot) := by
      rw [← dstReg_s2 (pc := 2280) (r := 7207)]; exact hpipe.2.2.2.2.2.2.2.2.1
    apply Exists.intro; constructor
    · dsimp only [Paths2.path_entry_528, Site.pc]; pcc_mma [h2535, h7207, b32, w32]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
        pipeTailInv_over hpipe, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 2543) (r := 1194)]
        ppo [w32, slotAddr, add32, sbW, shl, r32, i32, show min 3 32 = 3 by decide]
      · rw [dstReg_s2 (pc := 2544) (r := 2609)]
        ppo [w32, slotAddr, add32, addi, sbW, shl, r32, i32, show min 3 32 = 3 by decide]
  · exact ⟨[], rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, hst, hpb, hpipe.1.1, hpipe.1.2.1⟩
  · exact ⟨[], rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, hst, hpb, hpipe⟩
  · obtain ⟨hsf, hhd⟩ := hpipe
    have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := hpb.2.1
    have h7506 : regs 7506 = some (b64 p.cuQBase) := (startRegs_val hst).2.2.2.2.2.2.1
    have hp19 := param19_val hp
    by_cases hgt : scmp .gt .s (laneW L g) (paramW p.batch) = true
    · refine ⟨Paths2.path_entry_562, Paths2.path_entry_562_ok, by decide, ?_⟩
      simp only [ceNext, passStart, hgt, ↓reduceIte]
      rw [hregs]
      apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_562, Site.pc]; pcc_mma [h1180, hp19]
        simp only [scmp, r32, PTX.compare, laneW, paramW, gt_iff_lt, truncBits_idem] at hgt
        erw [hgt]; pcc_mma []
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb, ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at hsf ⊢; pf [hsf]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at hhd ⊢; pf [hhd]
        · rw [dstReg_s2 (pc := 2647) (r := 7149)]; ppo [paramW, r32]
        · rw [dstReg_s2 (pc := 2653) (r := 7209)]; ppo [i32]
    · have hgtf : scmp .gt .s (laneW L g) (paramW p.batch) = false := Bool.eq_false_iff.mpr hgt
      refine ⟨Paths2.path_entry_562 ++ Paths2.path_entry_563,
        appT Paths2.path_entry_562_ok Paths2.path_entry_563_ok, by decide, ?_⟩
      simp only [ceNext, passStart, hgtf, Bool.false_eq_true, ↓reduceIte]
      rw [hregs]
      apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_562, Paths2.path_entry_563, List.cons_append,
          List.nil_append, Site.pc]
        pcc_mma [h1180, hp19]
        simp only [scmp, r32, PTX.compare, laneW, paramW, gt_iff_lt, truncBits_idem] at hgtf
        erw [hgtf]; pcc_mma [h1180, h7506, b64]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb, ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at hsf ⊢; pf [hsf]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at hhd ⊢; pf [hhd]
        · rw [dstReg_s2 (pc := 2647) (r := 7149)]; ppo [paramW, r32]
        · rw [dstReg_s2 (pc := 2652) (r := 7884)]; ppo [addrU, b64, r32, i32]

private theorem stepAt_cm {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (c : Fin 12) (v : V) : SAt (code p L g) ⟨.cm c, v⟩ := by
  have hcode := unroll_code cmSiteSpec_ok (List.mem_finRange c) (List.mem_singleton.mpr rfl)
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, hpipe⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain rfl := fires_tcCommit_cont hf
  obtain ⟨path, htbl, hcore, t', hx, hat'⟩ := cmPost hp c v hst hpb hpipe
  exact mkStep (d' := ceNext p L g ⟨.cm c, v⟩ c) (by simp [succ]) htbl hcore ⟨t', hx, hat'⟩

private theorem ce_pred_fresh (c : Fin 12) :
    ([1062, 1072, 1178, 2535, 6495, 7502, 7506, 7503, 1179, 1180, 9632, 9624, 9625, 9626,
      9627, 9628, 9629, 9630, 9631, 337, 7139, 1188, 1189, 2562, 2564, 2574, 2602, 2610,
      2614, 2615, 2618, 1190, 7204, 7205, 7206, 7207, 7208, 1191, 2568, 2595, 1192, 2572,
      1193, 2600, 1194] : List Nat).all
      (freshFrom [ceDst0 c, cePred c, cePred c + 1]) = true := by
  fin_cases c <;> decide

private theorem ce_regs_frame {p : Params} {L : Launch} {g pc pc' ld : Nat} {c : Fin 12} {v : V}
    {b1 b2 : Bool} {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨pc, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨pc, regs, cf, 0, [], none⟩)
    (hpipe : PipeRegs p L g ⟨.ce c, v⟩ ⟨pc, regs, cf, 0, [], none⟩) :
    let regs0 := (setReg ⟨pc, regs, cf, 0, [], none⟩ (ceDst0 c)
      (.bits 32 (BitVec.ofNat 64 ld))).regs
    let regs' := toRegsOver [(cePred c, .pred b1), (cePred c + 1, .pred b2)] regs0
    StartRegs p L g ⟨pc', regs', cf, 0, [], none⟩ ∧
    PostBcastRegs L g v ⟨pc', regs', cf, 0, [], none⟩ ∧
    PipeRegs p L g ⟨.cm c, v⟩ ⟨pc', regs', cf, 0, [], none⟩ := by
  have hfr : ∀ r ∈ ([1062, 1072, 1178, 2535, 6495, 7502, 7506, 7503, 1179, 1180, 9632, 9624,
      9625, 9626, 9627, 9628, 9629, 9630, 9631, 337, 7139, 1188, 1189, 2562, 2564, 2574, 2602,
      2610, 2614, 2615, 2618, 1190, 7204, 7205, 7206, 7207, 7208, 1191, 2568, 2595, 1192, 2572,
      1193, 2600, 1194] : List Nat),
      toRegsOver [(cePred c, .pred b1), (cePred c + 1, .pred b2)]
        (setReg ⟨pc, regs, cf, 0, [], none⟩ (ceDst0 c) (.bits 32 (BitVec.ofNat 64 ld))).regs r =
      regs r := by
    intro r hr
    obtain ⟨hne1, hne2, hne3⟩ : r ≠ ceDst0 c ∧ r ≠ cePred c ∧ r ≠ cePred c + 1 := by
      revert r hr; fin_cases c <;> decide
    simp only [toRegsOver_cons, toRegsOver_nil, setReg, Function.update_apply, beq_iff_eq]
    split_ifs <;> first | rfl | omega
  refine ⟨startRegs_frame hst fun r hr => hfr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp),
    postBcast_frame hpb fun r hr => hfr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp),
    ?_⟩
  · have hloop_fr : PipeLoopInv p L g v ⟨pc, regs, cf, 0, [], none⟩ →
        PipeLoopInv p L g v ⟨pc', toRegsOver [(cePred c, .pred b1), (cePred c + 1, .pred b2)]
          (setReg ⟨pc, regs, cf, 0, [], none⟩ (ceDst0 c)
            (.bits 32 (BitVec.ofNat 64 ld))).regs, cf, 0, [], none⟩ := fun hl => by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := hl
      unfold PipeLoopInv
      rw [dstReg_s2 (pc := 1947) (r := 337), dstReg_s2 (pc := 1959) (r := 7139),
        dstReg_s2 (pc := 2109) (r := 1188), dstReg_s2 (pc := 2275) (r := 2610),
        dstReg_s2 (pc := 2276) (r := 2614), dstReg_s2 (pc := 2277) (r := 2615),
        dstReg_s2 (pc := 2278) (r := 2618), dstReg_s2 (pc := 2285) (r := 1190),
        dstReg_s2 (pc := 2286) (r := 7204), dstReg_s2 (pc := 2281) (r := 7205),
        dstReg_s2 (pc := 2282) (r := 7206), dstReg_s2 (pc := 2280) (r := 7207),
        dstReg_s2 (pc := 2283) (r := 7208), dstReg_s2 (pc := 2292) (r := 1191),
        dstReg_s2 (pc := 2293) (r := 2568), dstReg_s2 (pc := 2152) (r := 2574),
        dstReg_s2 (pc := 2214) (r := 2602)] at *
      exact ⟨(hfr _ (by simp)).trans a1, (hfr _ (by simp)).trans a2,
        (hfr _ (by simp)).trans a3, (hfr _ (by simp)).trans a4,
        (hfr _ (by simp)).trans a5, (hfr _ (by simp)).trans a6,
        (hfr _ (by simp)).trans a7, (hfr _ (by simp)).trans a8,
        (hfr _ (by simp)).trans a9, (hfr _ (by simp)).trans a10,
        (hfr _ (by simp)).trans a11, (hfr _ (by simp)).trans a12,
        (hfr _ (by simp)).trans a13, (hfr _ (by simp)).trans a14,
        (hfr _ (by simp)).trans a15, (hfr _ (by simp)).trans a16,
        (hfr _ (by simp)).trans a17⟩
    have htail_fr : PipeTailInv p L g v ⟨pc, regs, cf, 0, [], none⟩ →
        PipeTailInv p L g v ⟨pc', toRegsOver [(cePred c, .pred b1), (cePred c + 1, .pred b2)]
          (setReg ⟨pc, regs, cf, 0, [], none⟩ (ceDst0 c)
            (.bits 32 (BitVec.ofNat 64 ld))).regs, cf, 0, [], none⟩ := fun ht => by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := ht
      unfold PipeTailInv
      rw [dstReg_s2 (pc := 1947) (r := 337), dstReg_s2 (pc := 1959) (r := 7139),
        dstReg_s2 (pc := 2275) (r := 2610), dstReg_s2 (pc := 2276) (r := 2614),
        dstReg_s2 (pc := 2277) (r := 2615), dstReg_s2 (pc := 2278) (r := 2618),
        dstReg_s2 (pc := 2281) (r := 7205), dstReg_s2 (pc := 2282) (r := 7206),
        dstReg_s2 (pc := 2280) (r := 7207), dstReg_s2 (pc := 2283) (r := 7208)] at *
      exact ⟨(hfr _ (by simp)).trans a1, (hfr _ (by simp)).trans a2,
        (hfr _ (by simp)).trans a3, (hfr _ (by simp)).trans a4,
        (hfr _ (by simp)).trans a5, (hfr _ (by simp)).trans a6,
        (hfr _ (by simp)).trans a7, (hfr _ (by simp)).trans a8,
        (hfr _ (by simp)).trans a9, (hfr _ (by simp)).trans a10⟩
    fin_cases c
    · obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩ := hpipe
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 1947) (r := 337)] at a1 ⊢; exact (hfr _ (by simp)).trans a1
      · rw [dstReg_s2 (pc := 1959) (r := 7139)] at a2 ⊢; exact (hfr _ (by simp)).trans a2
      · rw [dstReg_s2 (pc := 2109) (r := 1188)] at a3 ⊢; exact (hfr _ (by simp)).trans a3
      · rw [dstReg_s2 (pc := 2139) (r := 1189)] at a4 ⊢; exact (hfr _ (by simp)).trans a4
      · rw [dstReg_s2 (pc := 2106) (r := 2562)] at a5 ⊢; exact (hfr _ (by simp)).trans a5
      · rw [dstReg_s2 (pc := 2151) (r := 2564)] at a6 ⊢; exact (hfr _ (by simp)).trans a6
      · rw [dstReg_s2 (pc := 2152) (r := 2574)] at a7 ⊢; exact (hfr _ (by simp)).trans a7
    · obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩ := hpipe
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 1947) (r := 337)] at a1 ⊢; exact (hfr _ (by simp)).trans a1
      · rw [dstReg_s2 (pc := 1959) (r := 7139)] at a2 ⊢; exact (hfr _ (by simp)).trans a2
      · rw [dstReg_s2 (pc := 2109) (r := 1188)] at a3 ⊢; exact (hfr _ (by simp)).trans a3
      · rw [dstReg_s2 (pc := 2139) (r := 1189)] at a4 ⊢; exact (hfr _ (by simp)).trans a4
      · rw [dstReg_s2 (pc := 2106) (r := 2562)] at a5 ⊢; exact (hfr _ (by simp)).trans a5
      · rw [dstReg_s2 (pc := 2152) (r := 2574)] at a6 ⊢; exact (hfr _ (by simp)).trans a6
      · rw [dstReg_s2 (pc := 2214) (r := 2602)] at a7 ⊢; exact (hfr _ (by simp)).trans a7
    · obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩ := hpipe
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 1947) (r := 337)] at a1 ⊢; exact (hfr _ (by simp)).trans a1
      · rw [dstReg_s2 (pc := 1959) (r := 7139)] at a2 ⊢; exact (hfr _ (by simp)).trans a2
      · rw [dstReg_s2 (pc := 2109) (r := 1188)] at a3 ⊢; exact (hfr _ (by simp)).trans a3
      · rw [dstReg_s2 (pc := 2139) (r := 1189)] at a4 ⊢; exact (hfr _ (by simp)).trans a4
      · rw [dstReg_s2 (pc := 2106) (r := 2562)] at a5 ⊢; exact (hfr _ (by simp)).trans a5
      · rw [dstReg_s2 (pc := 2152) (r := 2574)] at a6 ⊢; exact (hfr _ (by simp)).trans a6
      · rw [dstReg_s2 (pc := 2214) (r := 2602)] at a7 ⊢; exact (hfr _ (by simp)).trans a7
    · obtain ⟨hl, hs4, a1, a2, a3, a4⟩ := hpipe
      refine ⟨hloop_fr hl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 2308) (r := 2595)] at hs4 ⊢; exact (hfr _ (by simp)).trans hs4
      · rw [dstReg_s2 (pc := 2346) (r := 1192)] at a1 ⊢; exact (hfr _ (by simp)).trans a1
      · rw [dstReg_s2 (pc := 2348) (r := 2572)] at a2 ⊢; exact (hfr _ (by simp)).trans a2
      · rw [dstReg_s2 (pc := 2350) (r := 1193)] at a3 ⊢; exact (hfr _ (by simp)).trans a3
      · rw [dstReg_s2 (pc := 2361) (r := 2600)] at a4 ⊢; exact (hfr _ (by simp)).trans a4
    · obtain ⟨hl, a1, a2, a3, a4⟩ := hpipe
      refine ⟨hloop_fr hl, ?_, ?_, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 2346) (r := 1192)] at a1 ⊢; exact (hfr _ (by simp)).trans a1
      · rw [dstReg_s2 (pc := 2348) (r := 2572)] at a2 ⊢; exact (hfr _ (by simp)).trans a2
      · rw [dstReg_s2 (pc := 2350) (r := 1193)] at a3 ⊢; exact (hfr _ (by simp)).trans a3
      · rw [dstReg_s2 (pc := 2361) (r := 2600)] at a4 ⊢; exact (hfr _ (by simp)).trans a4
    · obtain ⟨hl, a1, a2, a3⟩ := hpipe
      refine ⟨hloop_fr hl, ?_, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 2346) (r := 1192)] at a1 ⊢; exact (hfr _ (by simp)).trans a1
      · rw [dstReg_s2 (pc := 2348) (r := 2572)] at a2 ⊢; exact (hfr _ (by simp)).trans a2
      · rw [dstReg_s2 (pc := 2350) (r := 1193)] at a3 ⊢; exact (hfr _ (by simp)).trans a3
    · obtain ⟨hl, a1, a2, a3⟩ := hpipe
      refine ⟨hloop_fr hl, ?_, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 2346) (r := 1192)] at a1 ⊢; exact (hfr _ (by simp)).trans a1
      · rw [dstReg_s2 (pc := 2348) (r := 2572)] at a2 ⊢; exact (hfr _ (by simp)).trans a2
      · rw [dstReg_s2 (pc := 2350) (r := 1193)] at a3 ⊢; exact (hfr _ (by simp)).trans a3
    · exact htail_fr hpipe
    · exact htail_fr hpipe
    · obtain ⟨ht, a1⟩ := hpipe
      refine ⟨htail_fr ht, ?_⟩
      rw [dstReg_s2 (pc := 2543) (r := 1194)] at a1 ⊢; exact (hfr _ (by simp)).trans a1
    · obtain ⟨a1, a2⟩ := hpipe
      refine ⟨?_, ?_⟩
      · rw [dstReg_s2 (pc := 1947) (r := 337)] at a1 ⊢; exact (hfr _ (by simp)).trans a1
      · rw [dstReg_s2 (pc := 1959) (r := 7139)] at a2 ⊢; exact (hfr _ (by simp)).trans a2
    · obtain ⟨a1, a2⟩ := hpipe
      refine ⟨?_, ?_⟩
      · rw [dstReg_s2 (pc := 1947) (r := 337)] at a1 ⊢; exact (hfr _ (by simp)).trans a1
      · rw [dstReg_s2 (pc := 1959) (r := 7139)] at a2 ⊢; exact (hfr _ (by simp)).trans a2

private theorem stepAt_ce {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (c : Fin 12) (v : V) : SAt (code p L g) ⟨.ce c, v⟩ := by
  have hcode := unroll_code ceSiteSpec_ok (List.mem_finRange c) (List.mem_singleton.mpr rfl)
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, hpipe⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨_, _, ld, he, rfl⟩ := fires_elect_some_cont hf
  have hbr_tbl : checkCodeTable kernel (ceBranchSpec.tmpl c) :=
    unroll_table ceBranchSpec_ok (List.mem_finRange c)
  have hbr_core : corePath (ceBranchSpec.tmpl c) = true := by fin_cases c <;> decide
  have hpc_cm : Site.pc (.ce c) + 3 = Site.pc (.cm c) := by fin_cases c <;> decide
  by_cases hld : laneOf L g = ld
  · have hdec : (laneOf L g == ld) = true := beq_iff_eq.mpr hld
    refine mkStep (d' := ⟨.cm c, v⟩) (by simp [succ, he, hld]) hbr_tbl hbr_core ?_
    rw [nxs rfl, hdec]
    obtain ⟨hst', hpb', hpipe'⟩ :=
      ce_regs_frame (pc' := Site.pc (.cm c)) (ld := ld) (b1 := true) (b2 := false) hst hpb hpipe
    refine ⟨_, exec_ce_true, hpc_cm, rfl, rfl, rfl, hst', hpb', hpipe'⟩
  · have hdec : (laneOf L g == ld) = false := beq_false_of_ne hld
    obtain ⟨hst', hpb', hpipe'⟩ :=
      ce_regs_frame (pc' := Site.pc (.cm c) + 1) (ld := ld) (b1 := false) (b2 := true) hst hpb hpipe
    obtain ⟨path, htbl, hcore, t', hx, hat'⟩ := cmPost hp c v hst' hpb' hpipe'
    have hpc4 : Site.pc (.ce c) + 4 = Site.pc (.cm c) + 1 := by omega
    have hcore_all : corePath (ceBranchSpec.tmpl c ++ path) = true := by
      simp only [corePath, List.all_append, Bool.and_eq_true] at hbr_core hcore ⊢
      exact ⟨hbr_core, hcore⟩
    refine mkStep (d' := ceNext p L g ⟨.ce c, v⟩ c) (by simp [succ, he, hld])
      (appT hbr_tbl htbl) hcore_all ?_
    rw [nxs rfl, hdec]
    have hx_ce : execPath [] L g (ceBranchSpec.tmpl c)
        ⟨Site.pc (.ce c) + 1, toRegsOver [(cePred c, .pred false)]
          (setReg ⟨Site.pc (.ce c), regs, cf, 0, [], none⟩ (ceDst0 c)
            (.bits 32 (BitVec.ofNat 64 ld))).regs, cf, 0, [], none⟩ =
        some ⟨Site.pc (.cm c) + 1,
          toRegsOver [(cePred c, .pred false), (cePred c + 1, .pred true)]
            (setReg ⟨Site.pc (.ce c), regs, cf, 0, [], none⟩ (ceDst0 c)
              (.bits 32 (BitVec.ofNat 64 ld))).regs,
          cf, 0, [], none⟩ := by
      rw [← hpc4]; exact exec_ce_false
    erw [execPath_append _ _ _ _ hx_ce]
    have hnext_eq : ceNext p L g ⟨.ce c, v⟩ c = ceNext p L g ⟨.cm c, v⟩ c := by
      fin_cases c <;> rfl
    rw [hnext_eq]; exact ⟨t', hx, hat'⟩

/-! ## 13. Scheduler scans (`first`, `loop`, `second`, `loop2`) -/

private theorem ctaW_succ_le_false {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) :
    scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false := by
  have hblk : 0 < L.block := by rw [hp.block]; decide
  have hdiv : g / L.block < L.grid := by
    have : g < L.grid * L.block := by simpa [Launch.threads] using hg
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hlt : g / L.block + 1 < 2 ^ 31 := by have := hp.grid.2.2; omega
  have h1 : toSigned 32 (r32 (addi (ctaW L g) 1)) = ((g / L.block + 1 : Nat) : Int) := by
    unfold ctaW; generalize g / L.block = n at hlt ⊢
    simp only [addi, r32, i32, truncBits, toSigned, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofInt]
    norm_num; split_ifs <;> omega
  have h2 : toSigned 32 (r32 (ctaW L g)) = ((g / L.block : Nat) : Int) := by
    unfold ctaW; generalize g / L.block = n at hlt ⊢
    simp only [r32, truncBits, toSigned, BitVec.toNat_ofNat]
    norm_num; split_ifs <;> omega
  simp only [scmp, PTX.compare, h1, h2, decide_eq_false_iff_not]; omega

private theorem scanExit1_exec {p : Params} {L : Launch} {g : Nat} {s : Site} {v : V}
    {gx cur : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨2042, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨2042, regs, cf, 0, [], none⟩)
    (h7203 : regs 7203 = some (b32 p.batch))
    (h337 : regs 337 = some (.pred (skipFirst p L g)))
    (h7139 : regs 7139 = some (.bits 32 (headsW p)))
    (h7196 : regs 7196 = some (.bits 32 v.sc.tl))
    (h7197 : regs 7197 = some (.bits 32 (prefixD L g v.sc)))
    (h7198 : regs 7198 = some (.bits 32 v.sc.tot))
    (h7199 : regs 7199 = some (.bits 32 gx))
    (h7200 : regs 7200 = some (.bits 32 cur)) :
    ∃ path, checkCodeTable kernel path ∧ corePath path = true ∧
      ∃ t', execPath [] L g path ⟨2042, regs, cf, 0, [], none⟩ = some t' ∧
        AtD p L g (scanExit p false ⟨s, v⟩ gx cur) t' := by
  have hregs : (⟨2042, regs, cf, 0, [], none⟩ : TState) =
      ⟨2042, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  have hS := startRegs_val hst; dsimp only at hS
  by_cases hge : scmp .ge .s gx (batchOf p false) = true
  · refine ⟨Paths2.path_entry_454 ++ Paths2.path_entry_461,
      appT Paths2.path_entry_454_ok Paths2.path_entry_461_ok, by decide, ?_⟩
    simp only [scanExit, hge, ↓reduceIte]
    rw [hregs]; apply Exists.intro; constructor
    · dsimp only [Paths2.path_entry_454, Paths2.path_entry_461, List.cons_append, List.nil_append]
      pcc_mma [h7199, h7203, b32]
      simp only [scmp, batchOf, r32, PTX.compare, ge_iff_le, Bool.false_eq_true,
        ↓reduceIte] at hge; erw [hge]
      pcc_mma [hS.2.2.2.1, b32, show (!decide (0 ≠ 0)) = true by decide]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      have hta := hpb.1; dsimp only [SiteRegs, scAt]
      rw [dstReg_s1 (pc := 1911) (r := 1179)] at hta ⊢; pf [hta]
  · have hgef : scmp .ge .s gx (batchOf p false) = false := Bool.eq_false_iff.mpr hge
    refine ⟨Paths2.path_entry_454 ++ Paths2.path_entry_455,
      appT Paths2.path_entry_454_ok Paths2.path_entry_455_ok, by decide, ?_⟩
    simp only [scanExit, hgef, Bool.false_eq_true, ↓reduceIte]
    rw [hregs]; apply Exists.intro; constructor
    · dsimp only [Paths2.path_entry_454, Paths2.path_entry_455, List.cons_append, List.nil_append]
      pcc_mma [h7199, h7203, b32]
      simp only [scmp, batchOf, r32, PTX.compare, ge_iff_le, Bool.false_eq_true,
        ↓reduceIte] at hgef; erw [hgef]
      pcc_mma [h7198, h7139, h7200, h7197, hS.2.1]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 1947) (r := 337)]; pf [h337]
      · rw [dstReg_s2 (pc := 1959) (r := 7139)]; pf [h7139]
      · rw [dstReg_s2 (pc := 2047) (r := 1186)]; ppo [sub32, mul32, r32]
      · rw [dstReg_s2 (pc := 1946) (r := 7196)]; pf [h7196]
      · rw [dstReg_s2 (pc := 1979) (r := 7197)]; pf [h7197]
      · rw [dstReg_s2 (pc := 1983) (r := 7199)]; pf [h7199]
      · rw [dstReg_s2 (pc := 2049) (r := 362)]; ppo [votePred, scmp, mad32, sub32, mul32, r32]

private theorem loopHead1_exec_end {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {s : Site} {v : V} {grp acc : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨1988, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨1988, regs, cf, 0, [], none⟩)
    (h7203 : regs 7203 = some (b32 p.batch))
    (h337 : regs 337 = some (.pred (skipFirst p L g)))
    (h7139 : regs 7139 = some (.bits 32 (headsW p)))
    (h1182 : regs 1182 = some (.bits 32 (addi (ctaW L g) 1)))
    (h7196 : regs 7196 = some (.bits 32 v.sc.tl))
    (h7197 : regs 7197 = some (.bits 32 (prefixD L g v.sc)))
    (h7198 : regs 7198 = some (.bits 32 v.sc.tot))
    (h7199 : regs 7199 = some (.bits 32 grp))
    (hge : scmp .ge .s (addi grp 31) (batchOf p false) = true) :
    ∃ path, checkCodeTable kernel path ∧ corePath path = true ∧
      ∃ t', execPath [] L g path ⟨1988, regs, cf, 0, [], none⟩ = some t' ∧
        AtD p L g (loopHead p L g false ⟨s, v⟩ grp acc) t' := by
  have hregs : (⟨1988, regs, cf, 0, [], none⟩ : TState) =
      ⟨1988, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  simp only [loopHead, hge, ↓reduceIte]
  have hx1a : ∃ m0, execPath [] L g Paths2.path_entry_440
      ⟨1988, toRegsOver [] regs, cf, 0, [], none⟩ =
      some ⟨2039, toRegsOver m0 regs, cf, 0, [], none⟩ ∧
      StartRegs p L g ⟨2039, toRegsOver m0 regs, cf, 0, [], none⟩ ∧
      PostBcastRegs L g v ⟨2039, toRegsOver m0 regs, cf, 0, [], none⟩ ∧
      toRegsOver m0 regs 7199 = some (.bits 32 (min32 (addi grp 31) (batchOf p false))) ∧
      toRegsOver m0 regs 7200 = some (.bits 32 (addi (ctaW L g) 1)) ∧
      (∀ r ∈ ([7203, 337, 7139, 7196, 7197, 7198] : List Nat),
        toRegsOver m0 regs r = regs r) := by
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [Paths2.path_entry_440]; pcc_mma [h7199, h7203, h1182, b32]
      simp only [scmp, batchOf, addi, r32, i32, PTX.compare, ge_iff_le, Bool.false_eq_true,
        ↓reduceIte, truncBits_idem] at hge
      erw [hge]; pcc_mma []
    · exact startRegs_over hst
    · exact postBcast_over hpb
    · ppo [min32, batchOf, addi, r32, i32, b32]
    · ppo [addi, ctaW, r32, i32]
    · intro r hr
      exact toRegsOver_of_fresh (List.all_eq_true.mp (by
        simp only [List.map_cons, List.map_nil]; decide) r hr)
  obtain ⟨m0, hex0, hst0, hpb0, hgx0, hcur0, hfr0⟩ := hx1a
  have hS0 := startRegs_val hst0; dsimp only at hS0
  have hx1b : ∃ m1, execPath [] L g Paths2.path_entry_453
      ⟨2039, toRegsOver [] (toRegsOver m0 regs), cf, 0, [], none⟩ =
      some ⟨2042, toRegsOver m1 (toRegsOver m0 regs), cf, 0, [], none⟩ ∧
      StartRegs p L g ⟨2042, toRegsOver m1 (toRegsOver m0 regs), cf, 0, [], none⟩ ∧
      PostBcastRegs L g v ⟨2042, toRegsOver m1 (toRegsOver m0 regs), cf, 0, [], none⟩ ∧
      (∀ r ∈ ([7203, 337, 7139, 7196, 7197, 7198, 7199, 7200] : List Nat),
        toRegsOver m1 (toRegsOver m0 regs) r = toRegsOver m0 regs r) := by
    have hle := ctaW_succ_le_false hp hg
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [Paths2.path_entry_453]; pcc_mma [hcur0, hS0.2.1]
      simp only [scmp, addi, ctaW, r32, i32, PTX.compare, truncBits_idem] at hle; erw [hle]
      pcc_mma []
    · exact startRegs_over hst0
    · exact postBcast_over hpb0
    · intro r hr
      exact toRegsOver_of_fresh (List.all_eq_true.mp (by
        simp only [List.map_cons, List.map_nil]; decide) r hr)
  obtain ⟨m1, hex1, hst1, hpb1, hfr1⟩ := hx1b
  obtain ⟨p2, htbl2, hcore2, t', hex2, hat'⟩ := scanExit1_exec hst1 hpb1
    ((hfr1 7203 (by simp)).trans ((hfr0 7203 (by simp)).trans h7203))
    ((hfr1 337 (by simp)).trans ((hfr0 337 (by simp)).trans h337))
    ((hfr1 7139 (by simp)).trans ((hfr0 7139 (by simp)).trans h7139))
    ((hfr1 7196 (by simp)).trans ((hfr0 7196 (by simp)).trans h7196))
    ((hfr1 7197 (by simp)).trans ((hfr0 7197 (by simp)).trans h7197))
    ((hfr1 7198 (by simp)).trans ((hfr0 7198 (by simp)).trans h7198))
    ((hfr1 7199 (by simp)).trans hgx0) ((hfr1 7200 (by simp)).trans hcur0)
  refine ⟨(Paths2.path_entry_440 ++ Paths2.path_entry_453) ++ p2,
    appT (appT Paths2.path_entry_440_ok Paths2.path_entry_453_ok) htbl2,
    by simp only [corePath, List.all_append, Bool.and_eq_true] at hcore2 ⊢
       exact ⟨by decide, hcore2⟩, t', ?_, hat'⟩
  rw [hregs, execPath_append _ _ _ _ ((execPath_append _ _ _ _ hex0).trans hex1)]; exact hex2

private theorem loopHead1_exec_skip {p : Params} {L : Launch} {g : Nat}
    {s : Site} {v : V} {grp acc : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨1988, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨1988, regs, cf, 0, [], none⟩)
    (h7203 : regs 7203 = some (b32 p.batch))
    (h337 : regs 337 = some (.pred (skipFirst p L g)))
    (h7139 : regs 7139 = some (.bits 32 (headsW p)))
    (h1182 : regs 1182 = some (.bits 32 (addi (ctaW L g) 1)))
    (h7194 : regs 7194 = some (.bits 32 acc))
    (h7199 : regs 7199 = some (.bits 32 grp))
    (hgef : scmp .ge .s (addi grp 31) (batchOf p false) = false)
    (hgt : scmp .gt .s (reqOf L g grp) (batchOf p false) = true) :
    ∃ path, checkCodeTable kernel path ∧ corePath path = true ∧
      ∃ t', execPath [] L g path ⟨1988, regs, cf, 0, [], none⟩ = some t' ∧
        AtD p L g (loopHead p L g false ⟨s, v⟩ grp acc) t' := by
  have hregs : (⟨1988, regs, cf, 0, [], none⟩ : TState) =
      ⟨1988, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := by
    have h := hpb.2.1; rw [dstReg_s2 (pc := 1934) (r := 1180)] at h; exact h
  simp only [loopHead, hgef, Bool.false_eq_true, ↓reduceIte, loopOf]
  refine ⟨Paths2.path_entry_440 ++ Paths2.path_entry_441 ++ Paths2.path_entry_443,
    appT (appT Paths2.path_entry_440_ok Paths2.path_entry_441_ok) Paths2.path_entry_443_ok,
    by decide, ?_⟩
  simp only [hgt, ↓reduceIte]
  rw [hregs]; apply Exists.intro; constructor
  · dsimp only [Paths2.path_entry_440, Paths2.path_entry_441, Paths2.path_entry_443,
      List.cons_append, List.nil_append]
    pcc_mma [h7199, h7203, h1182, b32]
    simp only [scmp, batchOf, addi, r32, i32, PTX.compare, ge_iff_le, Bool.false_eq_true,
      ↓reduceIte, truncBits_idem] at hgef; rw [hgef]
    pcc_mma [h1180, h7203, b32]
    simp only [scmp, reqOf, batchOf, add32, addi, r32, i32, PTX.compare, gt_iff_lt,
      Bool.false_eq_true, ↓reduceIte, truncBits_idem] at hgt
    rw [hgt]
    pcc_mma [h1180]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dstReg_s1 (pc := 1906) (r := 7203)]; pf [h7203]
    · rw [dstReg_s2 (pc := 1947) (r := 337)]; pf [h337]
    · rw [dstReg_s2 (pc := 1959) (r := 7139)]; pf [h7139]
    · rw [dstReg_s2 (pc := 1985) (r := 1182)]; pf [h1182]
    · rw [dstReg_s2 (pc := 1993) (r := 1184)]; ppo [reqOf, add32, addi, r32, i32]
    · rw [dstReg_s2 (pc := 1987) (r := 7194)]; pf [h7194]
    · rw [dstReg_s2 (pc := 1983) (r := 7199)]; ppo [min32, batchOf, addi, r32, i32, b32]
    · rw [dstReg_s2 (pc := 1999) (r := 7195)]; ppo [i32]
    · rw [dstReg_s2 (pc := 2000) (r := 349)]; ppo [scmpi, r32, i32]

private theorem loopHead1_exec_read {p : Params} {L : Launch} {g : Nat}
    {s : Site} {v : V} {grp acc : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨1988, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨1988, regs, cf, 0, [], none⟩)
    (h7203 : regs 7203 = some (b32 p.batch))
    (h337 : regs 337 = some (.pred (skipFirst p L g)))
    (h7139 : regs 7139 = some (.bits 32 (headsW p)))
    (h1182 : regs 1182 = some (.bits 32 (addi (ctaW L g) 1)))
    (h7194 : regs 7194 = some (.bits 32 acc))
    (h7199 : regs 7199 = some (.bits 32 grp))
    (hgef : scmp .ge .s (addi grp 31) (batchOf p false) = false)
    (hgtf : scmp .gt .s (reqOf L g grp) (batchOf p false) = false) :
    ∃ path, checkCodeTable kernel path ∧ corePath path = true ∧
      ∃ t', execPath [] L g path ⟨1988, regs, cf, 0, [], none⟩ = some t' ∧
        AtD p L g (loopHead p L g false ⟨s, v⟩ grp acc) t' := by
  have hregs : (⟨1988, regs, cf, 0, [], none⟩ : TState) =
      ⟨1988, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  have hS := startRegs_val hst; dsimp only at hS
  have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := by
    have h := hpb.2.1; rw [dstReg_s2 (pc := 1934) (r := 1180)] at h; exact h
  simp only [loopHead, hgef, Bool.false_eq_true, ↓reduceIte, loopOf]
  refine ⟨Paths2.path_entry_440 ++ Paths2.path_entry_441 ++ Paths2.path_entry_442,
    appT (appT Paths2.path_entry_440_ok Paths2.path_entry_441_ok) Paths2.path_entry_442_ok,
    by decide, ?_⟩
  simp only [hgtf, Bool.false_eq_true, ↓reduceIte]
  rw [hregs]; apply Exists.intro; constructor
  · dsimp only [Paths2.path_entry_440, Paths2.path_entry_441, Paths2.path_entry_442,
      List.cons_append, List.nil_append]
    pcc_mma [h7199, h7203, h1182, b32]
    simp only [scmp, batchOf, addi, r32, i32, PTX.compare, ge_iff_le, Bool.false_eq_true,
      ↓reduceIte, truncBits_idem] at hgef; rw [hgef]
    pcc_mma [h1180, h7203, b32]
    simp only [scmp, reqOf, batchOf, add32, addi, r32, i32, PTX.compare, gt_iff_lt,
      Bool.false_eq_true, ↓reduceIte, truncBits_idem] at hgtf
    rw [hgtf]
    pcc_mma [hS.2.2.2.2.2.2.1, b64]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dstReg_s1 (pc := 1906) (r := 7203)]; pf [h7203]
    · rw [dstReg_s2 (pc := 1947) (r := 337)]; pf [h337]
    · rw [dstReg_s2 (pc := 1959) (r := 7139)]; pf [h7139]
    · rw [dstReg_s2 (pc := 1985) (r := 1182)]; pf [h1182]
    · rw [dstReg_s2 (pc := 1993) (r := 1184)]; ppo [reqOf, add32, addi, r32, i32]
    · rw [dstReg_s2 (pc := 1987) (r := 7194)]; pf [h7194]
    · rw [dstReg_s2 (pc := 1983) (r := 7199)]; ppo [min32, batchOf, addi, r32, i32, b32]
    · rw [dstReg_s2 (pc := 1998) (r := 7879)]
      ppo [addrS, reqOf, add32, addi, b64, r32, i32]

private theorem loopHead1_exec {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {s : Site} {v : V} {grp acc : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨1988, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨1988, regs, cf, 0, [], none⟩)
    (h7203 : regs 7203 = some (b32 p.batch))
    (h337 : regs 337 = some (.pred (skipFirst p L g)))
    (h7139 : regs 7139 = some (.bits 32 (headsW p)))
    (h1182 : regs 1182 = some (.bits 32 (addi (ctaW L g) 1)))
    (h7194 : regs 7194 = some (.bits 32 acc))
    (h7196 : regs 7196 = some (.bits 32 v.sc.tl))
    (h7197 : regs 7197 = some (.bits 32 (prefixD L g v.sc)))
    (h7198 : regs 7198 = some (.bits 32 v.sc.tot))
    (h7199 : regs 7199 = some (.bits 32 grp)) :
    ∃ path, checkCodeTable kernel path ∧ corePath path = true ∧
      ∃ t', execPath [] L g path ⟨1988, regs, cf, 0, [], none⟩ = some t' ∧
        AtD p L g (loopHead p L g false ⟨s, v⟩ grp acc) t' := by
  by_cases hge : scmp .ge .s (addi grp 31) (batchOf p false) = true
  · exact loopHead1_exec_end hp hg hst hpb h7203 h337 h7139 h1182 h7196 h7197 h7198 h7199 hge
  · have hgef := Bool.eq_false_iff.mpr hge
    by_cases hgt : scmp .gt .s (reqOf L g grp) (batchOf p false) = true
    · exact loopHead1_exec_skip hst hpb h7203 h337 h7139 h1182 h7194 h7199 hgef hgt
    · exact loopHead1_exec_read hst hpb h7203 h337 h7139 h1182 h7194 h7199
        hgef (Bool.eq_false_iff.mpr hgt)

private theorem stepAt_word_first {p : Params} {L : Launch} {g : Nat} (v : V) :
    SAt (code p L g) ⟨.word .first, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_load_35, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, h7203, -⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_35)
  obtain ⟨_, bs, he, hu⟩ := fires_load32_cont (.inl ⟨rfl, rfl⟩) rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f =>
    simp only [hrb] at hu; subst hu
    exact mkFault (by simp [succ, he, hrb]) rfl
  | ok val =>
    simp only [hrb] at hu; subst hu
    cases val with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        refine mkHere (d' := scAt ⟨.word .first, v⟩ (.down .first) fun c => { c with w := x })
          (by simp [succ, he, hrb, word32]) ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · exact startRegs_frame hst fun r hr => by
            simp only [PTX.next, setReg, Function.update_apply]
            have : r ≠ 7193 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            simp [this]
        · exact postBcast_frame hpb fun r hr => by
            simp only [setReg, Function.update_apply]
            have : r ≠ 7193 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                decide
            simp [this]
        · rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203 ⊢
          simp only [PTX.next, setReg, Function.update_apply, show (7203 : Nat) ≠ 7193 by decide,
            ↓reduceIte]; exact h7203
        · rw [dstReg_s2 (pc := 1940) (r := 7193)]
          simp only [PTX.next, setReg, Function.update_apply, ↓reduceIte]
      · exact mkStop (by simp [succ, he, hrb, word32, h32])
    | _ => exact mkStop (by simp [succ, he, hrb, word32])

private theorem stepAt_down_first {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (v : V) : SAt (code p L g) ⟨.down .first, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_shfl_228, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, h7203, h7193⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_228)
  obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
  cases recv with
  | bits bw x =>
    by_cases h32 : bw = 32
    · subst h32
      rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203; dsimp only at h7203
      rw [dstReg_s2 (pc := 1940) (r := 7193)] at h7193; dsimp only at h7193
      have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := by
        have h := hpb.2.1; rw [dstReg_s2 (pc := 1934) (r := 1180)] at h; exact h
      have hp17 := param17_val hp
      by_cases hsk : skipFirst p L g = true
      · refine mkStep (d' := scAt ⟨.down .first, v⟩ (.up .first 0) fun c =>
            { c with dn := x, tl := tlOf p L g .first c x })
          (by simp [succ, he, word32])
          (appT Paths2.path_entry_430_ok Paths2.path_entry_432_ok) (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_430, Paths2.path_entry_432, List.cons_append,
            List.nil_append]
          pcc_mma [h7193, h1180, h7203, b32]
          simp only [skipFirst, scmpi, scmp, r32, i32, PTX.compare, laneW, truncBits_idem] at hsk
          erw [hsk]
          pcc_mma [hp17]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s1 (pc := 1906) (r := 7203)]; pf [h7203]
          · rw [dstReg_s2 (pc := 1947) (r := 337)]
            ppo [hsk]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)]; ppo [headsW, paramW, r32]
          · rw [dstReg_s2 (pc := 1946) (r := 7196)]; ppo [tlOf, hsk, sel, i32]
      · have hskf : skipFirst p L g = false := Bool.eq_false_iff.mpr hsk
        refine mkStep (d' := scAt ⟨.down .first, v⟩ (.up .first 0) fun c =>
            { c with dn := x, tl := tlOf p L g .first c x })
          (by simp [succ, he, word32])
          (appT (appT Paths2.path_entry_430_ok Paths2.path_entry_431_ok) Paths2.path_entry_432_ok)
          (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc]
        have hx1 : ∃ m1, execPath [] L g Paths2.path_entry_430
            ⟨1942, toRegsOver [(2456, .bits 32 x)] regs, cf, 0, [], none⟩ =
            some ⟨1949, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            toRegsOver m1 regs 1181 = some (.bits 32 (sub32 x v.sc.w)) ∧
            toRegsOver m1 regs 337 = some (.pred (skipFirst p L g)) ∧
            StartRegs p L g ⟨1949, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            PostBcastRegs L g v ⟨1949, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            toRegsOver m1 regs 7203 = some (b32 p.batch) := by
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [Paths2.path_entry_430]; pcc_mma [h7193, h1180, h7203, b32]
            simp only [skipFirst, scmpi, scmp, r32, i32, PTX.compare, laneW, truncBits_idem] at hskf
            erw [hskf]
            pcc_mma []
          · ppo [sub32, r32]
          · ppo [hskf]
          · exact startRegs_over hst
          · exact postBcast_over hpb
          · pf [h7203]
        obtain ⟨m1, hex1, h1181, h337, hst1, hpb1, h7203_1⟩ := hx1
        simp only [List.append_assoc]; rw [execPath_append _ _ _ _ hex1]
        have hregs1 : (⟨1949, toRegsOver m1 regs, cf, 0, [], none⟩ : TState) =
            ⟨1949, toRegsOver [] (toRegsOver m1 regs), cf, 0, [], none⟩ := rfl
        rw [hregs1]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_431, Paths2.path_entry_432, List.cons_append,
            List.nil_append]
          pcc_mma [h1181, hp17]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst1, postBcast_over hpb1,
            ?_, ?_, ?_, ?_, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s1 (pc := 1906) (r := 7203)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              h7203_1
          · rw [dstReg_s2 (pc := 1947) (r := 337)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              h337
          · rw [dstReg_s2 (pc := 1959) (r := 7139)]; ppo [headsW, paramW, r32]
          · rw [dstReg_s2 (pc := 1946) (r := 7196)]
            ppo [tlOf, hskf, sel, tilesOf, add32, sub32, shrs, shru, andi, scmpi, scmp, r32, i32,
              show min 31 32 = 31 by decide, show min 24 32 = 24 by decide,
              show min 8 32 = 8 by decide]
    · exact mkStop (by simp [succ, he, word32, h32])
  | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_up_first {p : Params} {L : Launch} {g : Nat} (j : Fin 5) (v : V) :
    SAt (code p L g) ⟨.up .first j, v⟩ := by
  fin_cases j
  · refine ⟨fun _ => ⟨_, Shard2.code_shfl_229, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, h7203, h337, h7139, h7196, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_229)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := by
          have h := hpb.2.1; rw [dstReg_s2 (pc := 1934) (r := 1180)] at h; exact h
        rw [dstReg_s2 (pc := 1946) (r := 7196)] at h7196; dsimp only at h7196
        refine mkStep (d' := scAt ⟨.up .first 0, v⟩ (.up .first 1) fun c => { c with u1 := x })
          (by simp [succ, he, word32]) Paths2.path_entry_433_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_433]; pcc_mma [h1180, h7196]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, fun _ => ?_, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203 ⊢; pf [h7203]
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 1946) (r := 7196)]; pf [h7196]
          · rw [dstReg_s2 (pc := 1963) (r := 2465)]
            ppo [partialAt, ps1, add32, sel, scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])
  · refine ⟨fun _ => ⟨_, Shard2.code_shfl_230, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, h7203, h337, h7139, h7196, hp1, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_230)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := by
          have h := hpb.2.1; rw [dstReg_s2 (pc := 1934) (r := 1180)] at h; exact h
        have h2465 := hp1 rfl; rw [dstReg_s2 (pc := 1963) (r := 2465)] at h2465; dsimp only at h2465
        refine mkStep (d' := scAt ⟨.up .first 1, v⟩ (.up .first 2) fun c => { c with u2 := x })
          (by simp [succ, he, word32]) Paths2.path_entry_434_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.mul_one, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_434]; pcc_mma [h1180, h2465]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, fun h => by omega, fun _ => ?_, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203 ⊢; pf [h7203]
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 1946) (r := 7196)] at h7196 ⊢; pf [h7196]
          · rw [dstReg_s2 (pc := 1967) (r := 2468)]
            ppo [partialAt, psk, add32, sel, scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])
  · refine ⟨fun _ => ⟨_, Shard2.code_shfl_231, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, h7203, h337, h7139, h7196, -, hp2, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_231)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := by
          have h := hpb.2.1; rw [dstReg_s2 (pc := 1934) (r := 1180)] at h; exact h
        have h2468 := hp2 rfl; rw [dstReg_s2 (pc := 1967) (r := 2468)] at h2468; dsimp only at h2468
        refine mkStep (d' := scAt ⟨.up .first 2, v⟩ (.up .first 3) fun c => { c with u4 := x })
          (by simp [succ, he, word32]) Paths2.path_entry_435_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.reduceMul, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_435]; pcc_mma [h1180, h2468]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, fun h => by omega, fun h => by omega, fun _ => ?_,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203 ⊢; pf [h7203]
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 1946) (r := 7196)] at h7196 ⊢; pf [h7196]
          · rw [dstReg_s2 (pc := 1971) (r := 2471)]
            ppo [partialAt, psk, add32, sel, scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])
  · refine ⟨fun _ => ⟨_, Shard2.code_shfl_232, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, h7203, h337, h7139, h7196, -, -, hp3, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_232)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := by
          have h := hpb.2.1; rw [dstReg_s2 (pc := 1934) (r := 1180)] at h; exact h
        have h2471 := hp3 rfl; rw [dstReg_s2 (pc := 1971) (r := 2471)] at h2471; dsimp only at h2471
        refine mkStep (d' := scAt ⟨.up .first 3, v⟩ (.up .first 4) fun c => { c with u8 := x })
          (by simp [succ, he, word32]) Paths2.path_entry_436_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.reduceMul, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_436]; pcc_mma [h1180, h2471]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => ?_, fun h => by omega⟩
          · rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203 ⊢; pf [h7203]
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 1946) (r := 7196)] at h7196 ⊢; pf [h7196]
          · rw [dstReg_s2 (pc := 1975) (r := 2474)]
            ppo [partialAt, psk, add32, sel, scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])
  · refine ⟨fun _ => ⟨_, Shard2.code_shfl_233, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, h7203, h337, h7139, h7196, -, -, -, hp4, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_233)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := by
          have h := hpb.2.1; rw [dstReg_s2 (pc := 1934) (r := 1180)] at h; exact h
        have h2474 := hp4 rfl; rw [dstReg_s2 (pc := 1975) (r := 2474)] at h2474; dsimp only at h2474
        refine mkStep (d' := scAt ⟨.up .first 4, v⟩ (.total .first) fun c => { c with u16 := x })
          (by simp [succ, he, word32]) Paths2.path_entry_437_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.reduceMul, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_437]; pcc_mma [h1180, h2474]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203 ⊢; pf [h7203]
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 1946) (r := 7196)] at h7196 ⊢; pf [h7196]
          · rw [dstReg_s2 (pc := 1979) (r := 7197)]
            ppo [prefixD, prefixOf, partialAt, psk, add32, sel, scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_total_first {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) : SAt (code p L g) ⟨.total .first, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_shfl_234, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, h7203, h337, h7139, h7196, h7197⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_234)
  obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
  cases recv with
  | bits bw x =>
    by_cases h32 : bw = 32
    · subst h32
      have hS := startRegs_val hst; dsimp only at hS
      rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203; dsimp only at h7203
      rw [dstReg_s2 (pc := 1947) (r := 337)] at h337; dsimp only at h337
      rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139; dsimp only at h7139
      rw [dstReg_s2 (pc := 1946) (r := 7196)] at h7196; dsimp only at h7196
      rw [dstReg_s2 (pc := 1979) (r := 7197)] at h7197; dsimp only at h7197
      let v' : V := { v with sc := { v.sc with tot := x } }
      by_cases hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
      · have hx1 : ∃ m1, execPath [] L g Paths2.path_entry_438
            ⟨1981, toRegsOver [(7198, .bits 32 x)] regs, cf, 0, [], none⟩ =
            some ⟨2042, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            StartRegs p L g ⟨2042, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            PostBcastRegs L g v' ⟨2042, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            toRegsOver m1 regs 7198 = some (.bits 32 x) ∧
            toRegsOver m1 regs 7199 = some (.bits 32 (i32 0)) ∧
            toRegsOver m1 regs 7200 = some (.bits 32 (mul32 x (headsW p))) ∧
            (∀ r ∈ ([7203, 337, 7139, 7196, 7197] : List Nat),
              toRegsOver m1 regs r = regs r) := by
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [Paths2.path_entry_438]; pcc_mma [h7139, hS.2.1]
            simp only [scmp, mul32, headsW, paramW, r32, PTX.compare, gt_iff_lt,
              truncBits_idem] at hgt; erw [hgt]
            pcc_mma []
          · exact startRegs_over hst
          · exact postBcast_over hpb
          · ppo []
          · ppo [i32]
          · ppo [mul32, r32]
          · intro r hr
            exact toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [List.map_cons, List.map_nil]; decide) r hr)
        obtain ⟨m1, hex1, hst1, hpb1, h7198_1, h7199_1, h7200_1, hfr1⟩ := hx1
        obtain ⟨p2, htbl2, hcore2, t', hex2, hat'⟩ := scanExit1_exec (s := .total .first)
          hst1 hpb1 ((hfr1 7203 (by simp)).trans h7203) ((hfr1 337 (by simp)).trans h337)
          ((hfr1 7139 (by simp)).trans h7139) ((hfr1 7196 (by simp)).trans h7196)
          ((hfr1 7197 (by simp)).trans h7197) h7198_1 h7199_1 h7200_1
        refine mkStep (d' := afterTotal p L g .first ⟨.total .first, v⟩ x)
          (by simp [succ, he, word32]) (appT Paths2.path_entry_438_ok htbl2)
          (by simp only [corePath, List.all_append, Bool.and_eq_true] at hcore2 ⊢
              exact ⟨by decide, hcore2⟩) ?_
        rw [nxs rfl]; dsimp only [Site.pc]; rw [execPath_append _ _ _ _ hex1]
        simp only [afterTotal, scanLate, hgt, ↓reduceIte]
        exact ⟨t', hex2, hat'⟩
      · have hgtf : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false :=
          Bool.eq_false_iff.mpr hgt
        have hx1 : ∃ m1, execPath [] L g (Paths2.path_entry_438 ++ Paths2.path_entry_439)
            ⟨1981, toRegsOver [(7198, .bits 32 x)] regs, cf, 0, [], none⟩ =
            some ⟨1988, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            StartRegs p L g ⟨1988, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            PostBcastRegs L g v' ⟨1988, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            toRegsOver m1 regs 1182 = some (.bits 32 (addi (ctaW L g) 1)) ∧
            toRegsOver m1 regs 7194 = some (.bits 32 (mul32 x (headsW p))) ∧
            toRegsOver m1 regs 7198 = some (.bits 32 x) ∧
            toRegsOver m1 regs 7199 = some (.bits 32 (i32 0)) ∧
            (∀ r ∈ ([7203, 337, 7139, 7196, 7197] : List Nat),
              toRegsOver m1 regs r = regs r) := by
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [Paths2.path_entry_438, Paths2.path_entry_439, List.cons_append,
              List.nil_append]
            pcc_mma [h7139, hS.2.1]
            simp only [scmp, mul32, headsW, paramW, r32, PTX.compare, gt_iff_lt,
              truncBits_idem] at hgtf; erw [hgtf]
            pcc_mma [hS.2.1]
          · exact startRegs_over hst
          · exact postBcast_over hpb
          · ppo [addi, ctaW, r32, i32]
          · ppo [mul32, r32]
          · ppo []
          · ppo [i32]
          · intro r hr
            exact toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [List.map_cons, List.map_nil]; decide) r hr)
        obtain ⟨m1, hex1, hst1, hpb1, h1182_1, h7194_1, h7198_1, h7199_1, hfr1⟩ := hx1
        obtain ⟨p2, htbl2, hcore2, t', hex2, hat'⟩ := loopHead1_exec hp hg (s := .total .first)
          hst1 hpb1 ((hfr1 7203 (by simp)).trans h7203) ((hfr1 337 (by simp)).trans h337)
          ((hfr1 7139 (by simp)).trans h7139) h1182_1 h7194_1
          ((hfr1 7196 (by simp)).trans h7196) ((hfr1 7197 (by simp)).trans h7197) h7198_1 h7199_1
        refine mkStep (d' := afterTotal p L g .first ⟨.total .first, v⟩ x)
          (by simp [succ, he, word32])
          (appT (appT Paths2.path_entry_438_ok Paths2.path_entry_439_ok) htbl2)
          (by simp only [corePath, List.all_append, Bool.and_eq_true] at hcore2 ⊢
              exact ⟨by decide, hcore2⟩) ?_
        rw [nxs rfl]; dsimp only [Site.pc]; rw [execPath_append _ _ _ _ hex1]
        simp only [afterTotal, scanLate, hgtf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨t', hex2, hat'⟩
    · exact mkStop (by simp [succ, he, word32, h32])
  | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_word_loop {p : Params} {L : Launch} {g : Nat} (v : V) :
    SAt (code p L g) ⟨.word .loop, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_load_36, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, h7203, h337, h7139, h1182, h1184, h7194, h7199, -⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_36)
  obtain ⟨_, bs, he, hu⟩ := fires_load32_cont (.inl ⟨rfl, rfl⟩) rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f =>
    simp only [hrb] at hu; subst hu
    exact mkFault (by simp [succ, he, hrb]) rfl
  | ok val =>
    simp only [hrb] at hu; subst hu
    cases val with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := by
          have h := hpb.2.1; rw [dstReg_s2 (pc := 1934) (r := 1180)] at h; exact h
        refine mkStep (d' := scAt ⟨.word .loop, v⟩ (.down .loop) fun c => { c with w := x })
          (by simp [succ, he, hrb, word32]) Paths2.path_entry_443_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_443]; pcc_mma [h1180]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203 ⊢; pf [h7203]
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 1985) (r := 1182)] at h1182 ⊢; pf [h1182]
          · rw [dstReg_s2 (pc := 1993) (r := 1184)] at h1184 ⊢; pf [h1184]
          · rw [dstReg_s2 (pc := 1987) (r := 7194)] at h7194 ⊢; pf [h7194]
          · rw [dstReg_s2 (pc := 1983) (r := 7199)] at h7199 ⊢; pf [h7199]
          · rw [dstReg_s2 (pc := 1999) (r := 7195)]; ppo []
          · rw [dstReg_s2 (pc := 2000) (r := 349)]; ppo [scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, hrb, word32, h32])
    | _ => exact mkStop (by simp [succ, he, hrb, word32])

private theorem stepAt_down_loop {p : Params} {L : Launch} {g : Nat} (v : V) :
    SAt (code p L g) ⟨.down .loop, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_shfl_235, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
    h7203, h337, h7139, h1182, h1184, h7194, h7199, h7195, h349⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_235)
  obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
  cases recv with
  | bits bw x =>
    by_cases h32 : bw = 32
    · subst h32
      rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203; dsimp only at h7203
      rw [dstReg_s2 (pc := 1947) (r := 337)] at h337; dsimp only at h337
      rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139; dsimp only at h7139
      rw [dstReg_s2 (pc := 1985) (r := 1182)] at h1182; dsimp only at h1182
      rw [dstReg_s2 (pc := 1993) (r := 1184)] at h1184; dsimp only at h1184
      rw [dstReg_s2 (pc := 1987) (r := 7194)] at h7194; dsimp only at h7194
      rw [dstReg_s2 (pc := 1983) (r := 7199)] at h7199; dsimp only at h7199
      rw [dstReg_s2 (pc := 1999) (r := 7195)] at h7195; dsimp only at h7195
      rw [dstReg_s2 (pc := 2000) (r := 349)] at h349; dsimp only at h349
      have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := by
        have h := hpb.2.1; rw [dstReg_s2 (pc := 1934) (r := 1180)] at h; exact h
      by_cases hsk : skipLoop p L g false v.sc.grp = true
      · refine mkStep (d' := scAt ⟨.down .loop, v⟩ (.up .loop 0) fun c =>
            { c with dn := x, tl := tlOf p L g .loop c x })
          (by simp [succ, he, word32])
          (appT Paths2.path_entry_444_ok Paths2.path_entry_446_ok) (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_444, Paths2.path_entry_446, List.cons_append,
            List.nil_append]
          pcc_mma [h7195, h1184, h7203, h349, b32]
          simp only [skipLoop, scmpi, scmp, batchOf, r32, i32, PTX.compare, ge_iff_le,
            Bool.false_eq_true, ↓reduceIte, truncBits_idem] at hsk; erw [hsk]
          pcc_mma [h1180]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s1 (pc := 1906) (r := 7203)]; pf [h7203]
          · rw [dstReg_s2 (pc := 1947) (r := 337)]; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)]; pf [h7139]
          · rw [dstReg_s2 (pc := 1985) (r := 1182)]; pf [h1182]
          · rw [dstReg_s2 (pc := 1993) (r := 1184)]; pf [h1184]
          · rw [dstReg_s2 (pc := 1987) (r := 7194)]; pf [h7194]
          · rw [dstReg_s2 (pc := 1983) (r := 7199)]; pf [h7199]
          · rw [dstReg_s2 (pc := 1946) (r := 7196)]; ppo [tlOf, hsk, sel, i32]
          · rw [dstReg_s2 (pc := 2017) (r := 355)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2018) (r := 356)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2019) (r := 357)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2020) (r := 358)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2021) (r := 359)]; ppo [scmpi, r32, i32]
      · have hskf : skipLoop p L g false v.sc.grp = false := Bool.eq_false_iff.mpr hsk
        refine mkStep (d' := scAt ⟨.down .loop, v⟩ (.up .loop 0) fun c =>
            { c with dn := x, tl := tlOf p L g .loop c x })
          (by simp [succ, he, word32])
          (appT (appT Paths2.path_entry_444_ok Paths2.path_entry_445_ok) Paths2.path_entry_446_ok)
          (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc]
        have hx1 : ∃ m1, execPath [] L g Paths2.path_entry_444
            ⟨2002, toRegsOver [(2477, .bits 32 x)] regs, cf, 0, [], none⟩ =
            some ⟨2007, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            toRegsOver m1 regs 1185 = some (.bits 32 (sub32 x v.sc.w)) ∧
            StartRegs p L g ⟨2007, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            PostBcastRegs L g v ⟨2007, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            (∀ r ∈ ([7203, 337, 7139, 1182, 1184, 7194, 7199, 1180] : List Nat),
              toRegsOver m1 regs r = regs r) := by
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [Paths2.path_entry_444]; pcc_mma [h7195, h1184, h7203, h349, b32]
            simp only [skipLoop, scmpi, scmp, batchOf, r32, i32, PTX.compare, ge_iff_le,
              Bool.false_eq_true, ↓reduceIte, truncBits_idem] at hskf; erw [hskf]
            pcc_mma []
          · ppo [sub32, r32]
          · exact startRegs_over hst
          · exact postBcast_over hpb
          · intro r hr
            exact toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [List.map_cons, List.map_nil]; decide) r hr)
        obtain ⟨m1, hex1, h1185, hst1, hpb1, hfr1⟩ := hx1
        have hx2 : ∃ m2, execPath [] L g Paths2.path_entry_445
            ⟨2007, toRegsOver [] (toRegsOver m1 regs), cf, 0, [], none⟩ =
            some ⟨2017, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ ∧
            toRegsOver m2 (toRegsOver m1 regs) 7196 = some (.bits 32 (tilesOf x v.sc.w)) ∧
            StartRegs p L g ⟨2017, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ ∧
            PostBcastRegs L g v ⟨2017, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ ∧
            (∀ r ∈ ([7203, 337, 7139, 1182, 1184, 7194, 7199, 1180] : List Nat),
              toRegsOver m2 (toRegsOver m1 regs) r = toRegsOver m1 regs r) := by
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [Paths2.path_entry_445]; pcc_mma [h1185]
          · ppo [tilesOf, add32, sub32, shrs, shru, andi, scmpi, scmp, r32, i32,
              show min 31 32 = 31 by decide, show min 24 32 = 24 by decide,
              show min 8 32 = 8 by decide]
          · exact startRegs_over hst1
          · exact postBcast_over hpb1
          · intro r hr
            exact toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [List.map_cons, List.map_nil]; decide) r hr)
        obtain ⟨m2, hex2, h7196_2, hst2, hpb2, hfr2⟩ := hx2
        have h1180_2 : toRegsOver m2 (toRegsOver m1 regs) 1180 = some (.bits 32 (laneW L g)) :=
          (hfr2 1180 (by simp)).trans ((hfr1 1180 (by simp)).trans h1180)
        simp only [List.append_assoc]
        erw [execPath_append _ _ _ _ hex1, execPath_append _ _ _ _ hex2]
        have hregs2 : (⟨2017, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ : TState) =
            ⟨2017, toRegsOver [] (toRegsOver m2 (toRegsOver m1 regs)), cf, 0, [], none⟩ := rfl
        rw [hregs2]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_446]; pcc_mma [h1180_2]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst2, postBcast_over hpb2,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s1 (pc := 1906) (r := 7203)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 7203 (by simp)).trans ((hfr1 7203 (by simp)).trans h7203))
          · rw [dstReg_s2 (pc := 1947) (r := 337)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 337 (by simp)).trans ((hfr1 337 (by simp)).trans h337))
          · rw [dstReg_s2 (pc := 1959) (r := 7139)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 7139 (by simp)).trans ((hfr1 7139 (by simp)).trans h7139))
          · rw [dstReg_s2 (pc := 1985) (r := 1182)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 1182 (by simp)).trans ((hfr1 1182 (by simp)).trans h1182))
          · rw [dstReg_s2 (pc := 1993) (r := 1184)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 1184 (by simp)).trans ((hfr1 1184 (by simp)).trans h1184))
          · rw [dstReg_s2 (pc := 1987) (r := 7194)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 7194 (by simp)).trans ((hfr1 7194 (by simp)).trans h7194))
          · rw [dstReg_s2 (pc := 1983) (r := 7199)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 7199 (by simp)).trans ((hfr1 7199 (by simp)).trans h7199))
          · rw [dstReg_s2 (pc := 1946) (r := 7196)]
            simp only [tlOf, hskf, sel, Bool.false_eq_true, ↓reduceIte]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              h7196_2
          · rw [dstReg_s2 (pc := 2017) (r := 355)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2018) (r := 356)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2019) (r := 357)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2020) (r := 358)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2021) (r := 359)]; ppo [scmpi, r32, i32]
    · exact mkStop (by simp [succ, he, word32, h32])
  | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_up_loop {p : Params} {L : Launch} {g : Nat} (j : Fin 5) (v : V) :
    SAt (code p L g) ⟨.up .loop j, v⟩ := by
  fin_cases j
  · refine ⟨fun _ => ⟨_, Shard2.code_shfl_236, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
      h7203, h337, h7139, h1182, h1184, h7194, h7199, h7196, ⟨hp0, hp1, hp2, hp3, hp4⟩, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_236)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        rw [dstReg_s2 (pc := 1946) (r := 7196)] at h7196; dsimp only at h7196
        rw [dstReg_s2 (pc := 2021) (r := 359)] at hp4; dsimp only at hp4
        refine mkStep (d' := scAt ⟨.up .loop 0, v⟩ (.up .loop 1) fun c => { c with u1 := x })
          (by simp [succ, he, word32]) Paths2.path_entry_447_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_447]; pcc_mma [hp4, h7196]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
            fun _ => ?_, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203 ⊢; pf [h7203]
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 1985) (r := 1182)] at h1182 ⊢; pf [h1182]
          · rw [dstReg_s2 (pc := 1993) (r := 1184)] at h1184 ⊢; pf [h1184]
          · rw [dstReg_s2 (pc := 1987) (r := 7194)] at h7194 ⊢; pf [h7194]
          · rw [dstReg_s2 (pc := 1983) (r := 7199)] at h7199 ⊢; pf [h7199]
          · rw [dstReg_s2 (pc := 1946) (r := 7196)]; pf [h7196]
          · rw [dstReg_s2 (pc := 2017) (r := 355)] at hp0 ⊢; pf [hp0]
          · rw [dstReg_s2 (pc := 2018) (r := 356)] at hp1 ⊢; pf [hp1]
          · rw [dstReg_s2 (pc := 2019) (r := 357)] at hp2 ⊢; pf [hp2]
          · rw [dstReg_s2 (pc := 2020) (r := 358)] at hp3 ⊢; pf [hp3]
          · rw [dstReg_s2 (pc := 2021) (r := 359)]; pf [hp4]
          · rw [dstReg_s2 (pc := 2024) (r := 2486)]
            ppo [partialAt, ps1, add32, sel, scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])
  · refine ⟨fun _ => ⟨_, Shard2.code_shfl_237, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
      h7203, h337, h7139, h1182, h1184, h7194, h7199, h7196, ⟨hp0, hp1, hp2, hp3, hp4⟩,
      hq1, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_237)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        have h2486 := hq1 rfl; rw [dstReg_s2 (pc := 2024) (r := 2486)] at h2486; dsimp only at h2486
        rw [dstReg_s2 (pc := 2020) (r := 358)] at hp3; dsimp only at hp3
        refine mkStep (d' := scAt ⟨.up .loop 1, v⟩ (.up .loop 2) fun c => { c with u2 := x })
          (by simp [succ, he, word32]) Paths2.path_entry_448_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.mul_one, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_448]; pcc_mma [hp3, h2486]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
            fun h => by omega, fun _ => ?_, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203 ⊢; pf [h7203]
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 1985) (r := 1182)] at h1182 ⊢; pf [h1182]
          · rw [dstReg_s2 (pc := 1993) (r := 1184)] at h1184 ⊢; pf [h1184]
          · rw [dstReg_s2 (pc := 1987) (r := 7194)] at h7194 ⊢; pf [h7194]
          · rw [dstReg_s2 (pc := 1983) (r := 7199)] at h7199 ⊢; pf [h7199]
          · rw [dstReg_s2 (pc := 1946) (r := 7196)] at h7196 ⊢; pf [h7196]
          · rw [dstReg_s2 (pc := 2017) (r := 355)] at hp0 ⊢; pf [hp0]
          · rw [dstReg_s2 (pc := 2018) (r := 356)] at hp1 ⊢; pf [hp1]
          · rw [dstReg_s2 (pc := 2019) (r := 357)] at hp2 ⊢; pf [hp2]
          · rw [dstReg_s2 (pc := 2020) (r := 358)]; pf [hp3]
          · rw [dstReg_s2 (pc := 2021) (r := 359)] at hp4 ⊢; pf [hp4]
          · rw [dstReg_s2 (pc := 2027) (r := 2489)]
            ppo [partialAt, psk, add32, sel, scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])
  · refine ⟨fun _ => ⟨_, Shard2.code_shfl_238, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
      h7203, h337, h7139, h1182, h1184, h7194, h7199, h7196, ⟨hp0, hp1, hp2, hp3, hp4⟩,
      -, hq2, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_238)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        have h2489 := hq2 rfl; rw [dstReg_s2 (pc := 2027) (r := 2489)] at h2489; dsimp only at h2489
        rw [dstReg_s2 (pc := 2019) (r := 357)] at hp2; dsimp only at hp2
        refine mkStep (d' := scAt ⟨.up .loop 2, v⟩ (.up .loop 3) fun c => { c with u4 := x })
          (by simp [succ, he, word32]) Paths2.path_entry_449_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.reduceMul, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_449]; pcc_mma [hp2, h2489]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
            fun h => by omega, fun h => by omega, fun _ => ?_,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203 ⊢; pf [h7203]
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 1985) (r := 1182)] at h1182 ⊢; pf [h1182]
          · rw [dstReg_s2 (pc := 1993) (r := 1184)] at h1184 ⊢; pf [h1184]
          · rw [dstReg_s2 (pc := 1987) (r := 7194)] at h7194 ⊢; pf [h7194]
          · rw [dstReg_s2 (pc := 1983) (r := 7199)] at h7199 ⊢; pf [h7199]
          · rw [dstReg_s2 (pc := 1946) (r := 7196)] at h7196 ⊢; pf [h7196]
          · rw [dstReg_s2 (pc := 2017) (r := 355)] at hp0 ⊢; pf [hp0]
          · rw [dstReg_s2 (pc := 2018) (r := 356)] at hp1 ⊢; pf [hp1]
          · rw [dstReg_s2 (pc := 2019) (r := 357)]; pf [hp2]
          · rw [dstReg_s2 (pc := 2020) (r := 358)] at hp3 ⊢; pf [hp3]
          · rw [dstReg_s2 (pc := 2021) (r := 359)] at hp4 ⊢; pf [hp4]
          · rw [dstReg_s2 (pc := 2030) (r := 2492)]
            ppo [partialAt, psk, add32, sel, scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])
  · refine ⟨fun _ => ⟨_, Shard2.code_shfl_239, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
      h7203, h337, h7139, h1182, h1184, h7194, h7199, h7196, ⟨hp0, hp1, hp2, hp3, hp4⟩,
      -, -, hq3, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_239)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        have h2492 := hq3 rfl; rw [dstReg_s2 (pc := 2030) (r := 2492)] at h2492; dsimp only at h2492
        rw [dstReg_s2 (pc := 2018) (r := 356)] at hp1; dsimp only at hp1
        refine mkStep (d' := scAt ⟨.up .loop 3, v⟩ (.up .loop 4) fun c => { c with u8 := x })
          (by simp [succ, he, word32]) Paths2.path_entry_450_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.reduceMul, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_450]; pcc_mma [hp1, h2492]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => ?_, fun h => by omega⟩
          · rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203 ⊢; pf [h7203]
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 1985) (r := 1182)] at h1182 ⊢; pf [h1182]
          · rw [dstReg_s2 (pc := 1993) (r := 1184)] at h1184 ⊢; pf [h1184]
          · rw [dstReg_s2 (pc := 1987) (r := 7194)] at h7194 ⊢; pf [h7194]
          · rw [dstReg_s2 (pc := 1983) (r := 7199)] at h7199 ⊢; pf [h7199]
          · rw [dstReg_s2 (pc := 1946) (r := 7196)] at h7196 ⊢; pf [h7196]
          · rw [dstReg_s2 (pc := 2017) (r := 355)] at hp0 ⊢; pf [hp0]
          · rw [dstReg_s2 (pc := 2018) (r := 356)]; pf [hp1]
          · rw [dstReg_s2 (pc := 2019) (r := 357)] at hp2 ⊢; pf [hp2]
          · rw [dstReg_s2 (pc := 2020) (r := 358)] at hp3 ⊢; pf [hp3]
          · rw [dstReg_s2 (pc := 2021) (r := 359)] at hp4 ⊢; pf [hp4]
          · rw [dstReg_s2 (pc := 2033) (r := 2495)]
            ppo [partialAt, psk, add32, sel, scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])
  · refine ⟨fun _ => ⟨_, Shard2.code_shfl_240, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
      h7203, h337, h7139, h1182, h1184, h7194, h7199, h7196, ⟨hp0, -⟩, -, -, -, hq4, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_240)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        have h2495 := hq4 rfl; rw [dstReg_s2 (pc := 2033) (r := 2495)] at h2495; dsimp only at h2495
        rw [dstReg_s2 (pc := 2017) (r := 355)] at hp0; dsimp only at hp0
        refine mkStep (d' := scAt ⟨.up .loop 4, v⟩ (.total .loop) fun c => { c with u16 := x })
          (by simp [succ, he, word32]) Paths2.path_entry_451_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.reduceMul, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_451]; pcc_mma [hp0, h2495]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203 ⊢; pf [h7203]
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 1985) (r := 1182)] at h1182 ⊢; pf [h1182]
          · rw [dstReg_s2 (pc := 1993) (r := 1184)] at h1184 ⊢; pf [h1184]
          · rw [dstReg_s2 (pc := 1987) (r := 7194)] at h7194 ⊢; pf [h7194]
          · rw [dstReg_s2 (pc := 1983) (r := 7199)] at h7199 ⊢; pf [h7199]
          · rw [dstReg_s2 (pc := 1946) (r := 7196)] at h7196 ⊢; pf [h7196]
          · rw [dstReg_s2 (pc := 2036) (r := 7197)]
            ppo [prefixD, prefixOf, partialAt, psk, add32, sel, scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_total_loop {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) : SAt (code p L g) ⟨.total .loop, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_shfl_241, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
    h7203, h337, h7139, h1182, -, h7194, h7199, h7196, h7197⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_241)
  obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
  cases recv with
  | bits bw x =>
    by_cases h32 : bw = 32
    · subst h32
      have hS := startRegs_val hst; dsimp only at hS
      rw [dstReg_s1 (pc := 1906) (r := 7203)] at h7203; dsimp only at h7203
      rw [dstReg_s2 (pc := 1947) (r := 337)] at h337; dsimp only at h337
      rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139; dsimp only at h7139
      rw [dstReg_s2 (pc := 1985) (r := 1182)] at h1182; dsimp only at h1182
      rw [dstReg_s2 (pc := 1987) (r := 7194)] at h7194; dsimp only at h7194
      rw [dstReg_s2 (pc := 1983) (r := 7199)] at h7199; dsimp only at h7199
      rw [dstReg_s2 (pc := 1946) (r := 7196)] at h7196; dsimp only at h7196
      rw [dstReg_s2 (pc := 2036) (r := 7197)] at h7197; dsimp only at h7197
      let v' : V := { v with sc := { v.sc with tot := x } }
      by_cases hle : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true
      · have hx1 : ∃ m1, execPath [] L g (Paths2.path_entry_452 ++ Paths2.path_entry_453)
            ⟨2038, toRegsOver [(7198, .bits 32 x)] regs, cf, 0, [], none⟩ =
            some ⟨1988, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            StartRegs p L g ⟨1988, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            PostBcastRegs L g v' ⟨1988, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            toRegsOver m1 regs 7194 = some (.bits 32 (mad32 x (headsW p) v.sc.acc)) ∧
            toRegsOver m1 regs 7198 = some (.bits 32 x) ∧
            (∀ r ∈ ([7203, 337, 7139, 1182, 7196, 7197, 7199] : List Nat),
              toRegsOver m1 regs r = regs r) := by
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [Paths2.path_entry_452, Paths2.path_entry_453, List.cons_append,
              List.nil_append]
            pcc_mma [h7139, h7194, hS.2.1]
            simp only [scmp, mad32, headsW, paramW, r32, PTX.compare, truncBits_idem] at hle
            erw [hle]
            pcc_mma []
          · exact startRegs_over hst
          · exact postBcast_over hpb
          · ppo [mad32, r32]
          · ppo []
          · intro r hr
            exact toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [List.map_cons, List.map_nil]; decide) r hr)
        obtain ⟨m1, hex1, hst1, hpb1, h7194_1, h7198_1, hfr1⟩ := hx1
        obtain ⟨p2, htbl2, hcore2, t', hex2, hat'⟩ := loopHead1_exec hp hg (s := .total .loop)
          hst1 hpb1 ((hfr1 7203 (by simp)).trans h7203) ((hfr1 337 (by simp)).trans h337)
          ((hfr1 7139 (by simp)).trans h7139) ((hfr1 1182 (by simp)).trans h1182) h7194_1
          ((hfr1 7196 (by simp)).trans h7196) ((hfr1 7197 (by simp)).trans h7197) h7198_1
          ((hfr1 7199 (by simp)).trans h7199)
        refine mkStep (d' := afterTotal p L g .loop ⟨.total .loop, v⟩ x)
          (by simp [succ, he, word32])
          (appT (appT Paths2.path_entry_452_ok Paths2.path_entry_453_ok) htbl2)
          (by simp only [corePath, List.all_append, Bool.and_eq_true] at hcore2 ⊢
              exact ⟨by decide, hcore2⟩) ?_
        rw [nxs rfl]; dsimp only [Site.pc]; rw [execPath_append _ _ _ _ hex1]
        simp only [afterTotal, scanLate, hle, ↓reduceIte]
        exact ⟨t', hex2, hat'⟩
      · have hlef : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = false :=
          Bool.eq_false_iff.mpr hle
        have hx1 : ∃ m1, execPath [] L g (Paths2.path_entry_452 ++ Paths2.path_entry_453)
            ⟨2038, toRegsOver [(7198, .bits 32 x)] regs, cf, 0, [], none⟩ =
            some ⟨2042, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            StartRegs p L g ⟨2042, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            PostBcastRegs L g v' ⟨2042, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            toRegsOver m1 regs 7198 = some (.bits 32 x) ∧
            toRegsOver m1 regs 7200 = some (.bits 32 (mad32 x (headsW p) v.sc.acc)) ∧
            (∀ r ∈ ([7203, 337, 7139, 7196, 7197, 7199] : List Nat),
              toRegsOver m1 regs r = regs r) := by
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [Paths2.path_entry_452, Paths2.path_entry_453, List.cons_append,
              List.nil_append]
            pcc_mma [h7139, h7194, hS.2.1]
            simp only [scmp, mad32, headsW, paramW, r32, PTX.compare, truncBits_idem] at hlef
            erw [hlef]
            pcc_mma []
          · exact startRegs_over hst
          · exact postBcast_over hpb
          · ppo []
          · ppo [mad32, r32]
          · intro r hr
            exact toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [List.map_cons, List.map_nil]; decide) r hr)
        obtain ⟨m1, hex1, hst1, hpb1, h7198_1, h7200_1, hfr1⟩ := hx1
        obtain ⟨p2, htbl2, hcore2, t', hex2, hat'⟩ := scanExit1_exec (s := .total .loop)
          hst1 hpb1 ((hfr1 7203 (by simp)).trans h7203) ((hfr1 337 (by simp)).trans h337)
          ((hfr1 7139 (by simp)).trans h7139) ((hfr1 7196 (by simp)).trans h7196)
          ((hfr1 7197 (by simp)).trans h7197) h7198_1
          ((hfr1 7199 (by simp)).trans h7199) h7200_1
        refine mkStep (d' := afterTotal p L g .loop ⟨.total .loop, v⟩ x)
          (by simp [succ, he, word32])
          (appT (appT Paths2.path_entry_452_ok Paths2.path_entry_453_ok) htbl2)
          (by simp only [corePath, List.all_append, Bool.and_eq_true] at hcore2 ⊢
              exact ⟨by decide, hcore2⟩) ?_
        rw [nxs rfl]; dsimp only [Site.pc]; rw [execPath_append _ _ _ _ hex1]
        simp only [afterTotal, scanLate, hlef, Bool.false_eq_true, ↓reduceIte]
        exact ⟨t', hex2, hat'⟩
    · exact mkStop (by simp [succ, he, word32, h32])
  | _ => exact mkStop (by simp [succ, he, word32])

private theorem scanExit2_exec {p : Params} {L : Launch} {g : Nat} {s : Site} {v : V}
    {gx cur : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨2750, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨2750, regs, cf, 0, [], none⟩)
    (h7139 : regs 7139 = some (.bits 32 (headsW p)))
    (h7149 : regs 7149 = some (.bits 32 (paramW p.batch)))
    (h7212 : regs 7212 = some (.bits 32 v.sc.tl))
    (h7213 : regs 7213 = some (.bits 32 (prefixD L g v.sc)))
    (h7214 : regs 7214 = some (.bits 32 v.sc.tot))
    (h7215 : regs 7215 = some (.bits 32 gx))
    (h7216 : regs 7216 = some (.bits 32 cur)) :
    ∃ path, checkCodeTable kernel path ∧ corePath path = true ∧
      ∃ t', execPath [] L g path ⟨2750, regs, cf, 0, [], none⟩ = some t' ∧
        AtD p L g (scanExit p true ⟨s, v⟩ gx cur) t' := by
  have hregs : (⟨2750, regs, cf, 0, [], none⟩ : TState) =
      ⟨2750, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  have hS := startRegs_val hst; dsimp only at hS
  by_cases hge : scmp .ge .s gx (batchOf p true) = true
  · refine ⟨Paths2.path_entry_588, Paths2.path_entry_588_ok, by decide, ?_⟩
    simp only [scanExit, hge, ↓reduceIte]
    rw [hregs]; apply Exists.intro; constructor
    · dsimp only [Paths2.path_entry_588]; pcc_mma [h7215, h7149]
      simp only [scmp, batchOf, paramW, r32, PTX.compare, ge_iff_le, ↓reduceIte,
        truncBits_idem] at hge; erw [hge]
      pcc_mma []
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      have hta := hpb.1; dsimp only [SiteRegs, scAt]
      rw [dstReg_s1 (pc := 1911) (r := 1179)] at hta ⊢; pf [hta]
  · have hgef : scmp .ge .s gx (batchOf p true) = false := Bool.eq_false_iff.mpr hge
    refine ⟨Paths2.path_entry_588 ++ Paths2.path_entry_589,
      appT Paths2.path_entry_588_ok Paths2.path_entry_589_ok, by decide, ?_⟩
    simp only [scanExit, hgef, Bool.false_eq_true, ↓reduceIte]
    rw [hregs]; apply Exists.intro; constructor
    · dsimp only [Paths2.path_entry_588, Paths2.path_entry_589, List.cons_append, List.nil_append]
      pcc_mma [h7215, h7149]
      simp only [scmp, batchOf, paramW, r32, PTX.compare, ge_iff_le, ↓reduceIte,
        truncBits_idem] at hgef; erw [hgef]
      pcc_mma [h7214, h7139, h7216, h7213, hS.2.1]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb, ?_, ?_, ?_⟩
      · rw [dstReg_s2 (pc := 2656) (r := 7212)]; pf [h7212]
      · rw [dstReg_s2 (pc := 2687) (r := 7213)]; pf [h7213]
      · rw [dstReg_s2 (pc := 2755) (r := 435)]; ppo [votePred, scmp, mad32, sub32, mul32, r32]

private theorem loopHead2_exec_end {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {s : Site} {v : V} {grp acc : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨2696, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨2696, regs, cf, 0, [], none⟩)
    (h7139 : regs 7139 = some (.bits 32 (headsW p)))
    (h7149 : regs 7149 = some (.bits 32 (paramW p.batch)))
    (h1196 : regs 1196 = some (.bits 32 (addi (ctaW L g) 1)))
    (h7212 : regs 7212 = some (.bits 32 v.sc.tl))
    (h7213 : regs 7213 = some (.bits 32 (prefixD L g v.sc)))
    (h7214 : regs 7214 = some (.bits 32 v.sc.tot))
    (h7215 : regs 7215 = some (.bits 32 grp))
    (hge : scmp .ge .s (addi grp 31) (batchOf p true) = true) :
    ∃ path, checkCodeTable kernel path ∧ corePath path = true ∧
      ∃ t', execPath [] L g path ⟨2696, regs, cf, 0, [], none⟩ = some t' ∧
        AtD p L g (loopHead p L g true ⟨s, v⟩ grp acc) t' := by
  have hregs : (⟨2696, regs, cf, 0, [], none⟩ : TState) =
      ⟨2696, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  simp only [loopHead, hge, ↓reduceIte]
  have hx1a : ∃ m0, execPath [] L g Paths2.path_entry_574
      ⟨2696, toRegsOver [] regs, cf, 0, [], none⟩ =
      some ⟨2747, toRegsOver m0 regs, cf, 0, [], none⟩ ∧
      StartRegs p L g ⟨2747, toRegsOver m0 regs, cf, 0, [], none⟩ ∧
      PostBcastRegs L g v ⟨2747, toRegsOver m0 regs, cf, 0, [], none⟩ ∧
      toRegsOver m0 regs 7215 = some (.bits 32 (min32 (addi grp 31) (batchOf p true))) ∧
      toRegsOver m0 regs 7216 = some (.bits 32 (addi (ctaW L g) 1)) ∧
      (∀ r ∈ ([7139, 7149, 7212, 7213, 7214] : List Nat),
        toRegsOver m0 regs r = regs r) := by
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [Paths2.path_entry_574]; pcc_mma [h7215, h7149, h1196]
      simp only [scmp, batchOf, paramW, addi, r32, i32, PTX.compare, ge_iff_le, ↓reduceIte,
        truncBits_idem] at hge
      erw [hge]; pcc_mma []
    · exact startRegs_over hst
    · exact postBcast_over hpb
    · ppo [min32, batchOf, addi, r32, i32]
    · ppo [addi, ctaW, r32, i32]
    · intro r hr
      exact toRegsOver_of_fresh (List.all_eq_true.mp (by
        simp only [List.map_cons, List.map_nil]; decide) r hr)
  obtain ⟨m0, hex0, hst0, hpb0, hgx0, hcur0, hfr0⟩ := hx1a
  have hS0 := startRegs_val hst0; dsimp only at hS0
  have hx1b : ∃ m1, execPath [] L g Paths2.path_entry_587
      ⟨2747, toRegsOver [] (toRegsOver m0 regs), cf, 0, [], none⟩ =
      some ⟨2750, toRegsOver m1 (toRegsOver m0 regs), cf, 0, [], none⟩ ∧
      StartRegs p L g ⟨2750, toRegsOver m1 (toRegsOver m0 regs), cf, 0, [], none⟩ ∧
      PostBcastRegs L g v ⟨2750, toRegsOver m1 (toRegsOver m0 regs), cf, 0, [], none⟩ ∧
      (∀ r ∈ ([7139, 7149, 7212, 7213, 7214, 7215, 7216] : List Nat),
        toRegsOver m1 (toRegsOver m0 regs) r = toRegsOver m0 regs r) := by
    have hle := ctaW_succ_le_false hp hg
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [Paths2.path_entry_587]; pcc_mma [hcur0, hS0.2.1]
      simp only [scmp, addi, ctaW, r32, i32, PTX.compare, truncBits_idem] at hle; erw [hle]
      pcc_mma []
    · exact startRegs_over hst0
    · exact postBcast_over hpb0
    · intro r hr
      exact toRegsOver_of_fresh (List.all_eq_true.mp (by
        simp only [List.map_cons, List.map_nil]; decide) r hr)
  obtain ⟨m1, hex1, hst1, hpb1, hfr1⟩ := hx1b
  obtain ⟨p2, htbl2, hcore2, t', hex2, hat'⟩ := scanExit2_exec hst1 hpb1
    ((hfr1 7139 (by simp)).trans ((hfr0 7139 (by simp)).trans h7139))
    ((hfr1 7149 (by simp)).trans ((hfr0 7149 (by simp)).trans h7149))
    ((hfr1 7212 (by simp)).trans ((hfr0 7212 (by simp)).trans h7212))
    ((hfr1 7213 (by simp)).trans ((hfr0 7213 (by simp)).trans h7213))
    ((hfr1 7214 (by simp)).trans ((hfr0 7214 (by simp)).trans h7214))
    ((hfr1 7215 (by simp)).trans hgx0) ((hfr1 7216 (by simp)).trans hcur0)
  refine ⟨(Paths2.path_entry_574 ++ Paths2.path_entry_587) ++ p2,
    appT (appT Paths2.path_entry_574_ok Paths2.path_entry_587_ok) htbl2,
    by simp only [corePath, List.all_append, Bool.and_eq_true] at hcore2 ⊢
       exact ⟨by decide, hcore2⟩, t', ?_, hat'⟩
  rw [hregs, execPath_append _ _ _ _ ((execPath_append _ _ _ _ hex0).trans hex1)]; exact hex2

private theorem loopHead2_exec_skip {p : Params} {L : Launch} {g : Nat}
    {s : Site} {v : V} {grp acc : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨2696, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨2696, regs, cf, 0, [], none⟩)
    (h337 : regs 337 = some (.pred (skipFirst p L g)))
    (h7139 : regs 7139 = some (.bits 32 (headsW p)))
    (h7149 : regs 7149 = some (.bits 32 (paramW p.batch)))
    (h1196 : regs 1196 = some (.bits 32 (addi (ctaW L g) 1)))
    (h7210 : regs 7210 = some (.bits 32 acc))
    (h7215 : regs 7215 = some (.bits 32 grp))
    (hgef : scmp .ge .s (addi grp 31) (batchOf p true) = false)
    (hgt : scmp .gt .s (reqOf L g grp) (batchOf p true) = true) :
    ∃ path, checkCodeTable kernel path ∧ corePath path = true ∧
      ∃ t', execPath [] L g path ⟨2696, regs, cf, 0, [], none⟩ = some t' ∧
        AtD p L g (loopHead p L g true ⟨s, v⟩ grp acc) t' := by
  have hregs : (⟨2696, regs, cf, 0, [], none⟩ : TState) =
      ⟨2696, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := by
    have h := hpb.2.1; rw [dstReg_s2 (pc := 1934) (r := 1180)] at h; exact h
  simp only [loopHead, hgef, Bool.false_eq_true, ↓reduceIte, loopOf]
  refine ⟨Paths2.path_entry_574 ++ Paths2.path_entry_575 ++ Paths2.path_entry_577,
    appT (appT Paths2.path_entry_574_ok Paths2.path_entry_575_ok) Paths2.path_entry_577_ok,
    by decide, ?_⟩
  simp only [hgt, ↓reduceIte]
  rw [hregs]; apply Exists.intro; constructor
  · dsimp only [Paths2.path_entry_574, Paths2.path_entry_575, Paths2.path_entry_577,
      List.cons_append, List.nil_append]
    pcc_mma [h7215, h7149, h1196]
    simp only [scmp, batchOf, paramW, addi, r32, i32, PTX.compare, ge_iff_le, ↓reduceIte,
      truncBits_idem] at hgef
    rw [hgef]
    pcc_mma [h1180, h7149]
    simp only [scmp, reqOf, batchOf, paramW, add32, addi, r32, i32, PTX.compare, gt_iff_lt,
      ↓reduceIte, truncBits_idem] at hgt
    rw [hgt]
    pcc_mma [h1180]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dstReg_s2 (pc := 1947) (r := 337)]; pf [h337]
    · rw [dstReg_s2 (pc := 1959) (r := 7139)]; pf [h7139]
    · rw [dstReg_s2 (pc := 2647) (r := 7149)]; pf [h7149]
    · rw [dstReg_s2 (pc := 2693) (r := 1196)]; pf [h1196]
    · rw [dstReg_s2 (pc := 2701) (r := 1198)]; ppo [reqOf, add32, addi, r32, i32]
    · rw [dstReg_s2 (pc := 2695) (r := 7210)]; pf [h7210]
    · rw [dstReg_s2 (pc := 2691) (r := 7215)]; ppo [min32, batchOf, addi, r32, i32]
    · rw [dstReg_s2 (pc := 2707) (r := 7211)]; ppo [i32]
    · rw [dstReg_s2 (pc := 2708) (r := 422)]; ppo [scmpi, r32, i32]

private theorem loopHead2_exec_read {p : Params} {L : Launch} {g : Nat}
    {s : Site} {v : V} {grp acc : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨2696, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨2696, regs, cf, 0, [], none⟩)
    (h337 : regs 337 = some (.pred (skipFirst p L g)))
    (h7139 : regs 7139 = some (.bits 32 (headsW p)))
    (h7149 : regs 7149 = some (.bits 32 (paramW p.batch)))
    (h1196 : regs 1196 = some (.bits 32 (addi (ctaW L g) 1)))
    (h7210 : regs 7210 = some (.bits 32 acc))
    (h7215 : regs 7215 = some (.bits 32 grp))
    (hgef : scmp .ge .s (addi grp 31) (batchOf p true) = false)
    (hgtf : scmp .gt .s (reqOf L g grp) (batchOf p true) = false) :
    ∃ path, checkCodeTable kernel path ∧ corePath path = true ∧
      ∃ t', execPath [] L g path ⟨2696, regs, cf, 0, [], none⟩ = some t' ∧
        AtD p L g (loopHead p L g true ⟨s, v⟩ grp acc) t' := by
  have hregs : (⟨2696, regs, cf, 0, [], none⟩ : TState) =
      ⟨2696, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  have hS := startRegs_val hst; dsimp only at hS
  have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := by
    have h := hpb.2.1; rw [dstReg_s2 (pc := 1934) (r := 1180)] at h; exact h
  simp only [loopHead, hgef, Bool.false_eq_true, ↓reduceIte, loopOf]
  refine ⟨Paths2.path_entry_574 ++ Paths2.path_entry_575 ++ Paths2.path_entry_576,
    appT (appT Paths2.path_entry_574_ok Paths2.path_entry_575_ok) Paths2.path_entry_576_ok,
    by decide, ?_⟩
  simp only [hgtf, Bool.false_eq_true, ↓reduceIte]
  rw [hregs]; apply Exists.intro; constructor
  · dsimp only [Paths2.path_entry_574, Paths2.path_entry_575, Paths2.path_entry_576,
      List.cons_append, List.nil_append]
    pcc_mma [h7215, h7149, h1196]
    simp only [scmp, batchOf, paramW, addi, r32, i32, PTX.compare, ge_iff_le, ↓reduceIte,
      truncBits_idem] at hgef
    rw [hgef]
    pcc_mma [h1180, h7149]
    simp only [scmp, reqOf, batchOf, paramW, add32, addi, r32, i32, PTX.compare, gt_iff_lt,
      ↓reduceIte, truncBits_idem] at hgtf
    rw [hgtf]
    pcc_mma [hS.2.2.2.2.2.2.1, b64]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dstReg_s2 (pc := 1947) (r := 337)]; pf [h337]
    · rw [dstReg_s2 (pc := 1959) (r := 7139)]; pf [h7139]
    · rw [dstReg_s2 (pc := 2647) (r := 7149)]; pf [h7149]
    · rw [dstReg_s2 (pc := 2693) (r := 1196)]; pf [h1196]
    · rw [dstReg_s2 (pc := 2701) (r := 1198)]; ppo [reqOf, add32, addi, r32, i32]
    · rw [dstReg_s2 (pc := 2695) (r := 7210)]; pf [h7210]
    · rw [dstReg_s2 (pc := 2691) (r := 7215)]; ppo [min32, batchOf, addi, r32, i32]
    · rw [dstReg_s2 (pc := 2706) (r := 7886)]
      ppo [addrS, reqOf, add32, addi, b64, r32, i32]

private theorem loopHead2_exec {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {s : Site} {v : V} {grp acc : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨2696, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨2696, regs, cf, 0, [], none⟩)
    (h337 : regs 337 = some (.pred (skipFirst p L g)))
    (h7139 : regs 7139 = some (.bits 32 (headsW p)))
    (h7149 : regs 7149 = some (.bits 32 (paramW p.batch)))
    (h1196 : regs 1196 = some (.bits 32 (addi (ctaW L g) 1)))
    (h7210 : regs 7210 = some (.bits 32 acc))
    (h7212 : regs 7212 = some (.bits 32 v.sc.tl))
    (h7213 : regs 7213 = some (.bits 32 (prefixD L g v.sc)))
    (h7214 : regs 7214 = some (.bits 32 v.sc.tot))
    (h7215 : regs 7215 = some (.bits 32 grp)) :
    ∃ path, checkCodeTable kernel path ∧ corePath path = true ∧
      ∃ t', execPath [] L g path ⟨2696, regs, cf, 0, [], none⟩ = some t' ∧
        AtD p L g (loopHead p L g true ⟨s, v⟩ grp acc) t' := by
  by_cases hge : scmp .ge .s (addi grp 31) (batchOf p true) = true
  · exact loopHead2_exec_end hp hg hst hpb h7139 h7149 h1196 h7212 h7213 h7214 h7215 hge
  · have hgef := Bool.eq_false_iff.mpr hge
    by_cases hgt : scmp .gt .s (reqOf L g grp) (batchOf p true) = true
    · exact loopHead2_exec_skip hst hpb h337 h7139 h7149 h1196 h7210 h7215 hgef hgt
    · exact loopHead2_exec_read hst hpb h337 h7139 h7149 h1196 h7210 h7215
        hgef (Bool.eq_false_iff.mpr hgt)

private theorem stepAt_word_second {p : Params} {L : Launch} {g : Nat} (v : V) :
    SAt (code p L g) ⟨.word .second, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_load_40, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, h337, h7139, h7149, -⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_40)
  obtain ⟨_, bs, he, hu⟩ := fires_load32_cont (.inl ⟨rfl, rfl⟩) rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f =>
    simp only [hrb] at hu; subst hu
    exact mkFault (by simp [succ, he, hrb]) rfl
  | ok val =>
    simp only [hrb] at hu; subst hu
    cases val with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        refine mkHere (d' := scAt ⟨.word .second, v⟩ (.down .second) fun c => { c with w := x })
          (by simp [succ, he, hrb, word32]) ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact startRegs_frame hst fun r hr => by
            simp only [PTX.next, setReg, Function.update_apply]
            have : r ≠ 7209 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            simp [this]
        · exact postBcast_frame hpb fun r hr => by
            simp only [setReg, Function.update_apply]
            have : r ≠ 7209 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                decide
            simp [this]
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢
          simp only [PTX.next, setReg, Function.update_apply, show (337 : Nat) ≠ 7209 by decide,
            ↓reduceIte]; exact h337
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢
          simp only [PTX.next, setReg, Function.update_apply, show (7139 : Nat) ≠ 7209 by decide,
            ↓reduceIte]; exact h7139
        · rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149 ⊢
          simp only [PTX.next, setReg, Function.update_apply, show (7149 : Nat) ≠ 7209 by decide,
            ↓reduceIte]; exact h7149
        · rw [dstReg_s2 (pc := 2653) (r := 7209)]
          simp only [PTX.next, setReg, Function.update_apply, ↓reduceIte]
      · exact mkStop (by simp [succ, he, hrb, word32, h32])
    | _ => exact mkStop (by simp [succ, he, hrb, word32])

private theorem stepAt_down_second {p : Params} {L : Launch} {g : Nat} (v : V) :
    SAt (code p L g) ⟨.down .second, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_shfl_258, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, h337, h7139, h7149, h7209⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_258)
  obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
  cases recv with
  | bits bw x =>
    by_cases h32 : bw = 32
    · subst h32
      rw [dstReg_s2 (pc := 1947) (r := 337)] at h337; dsimp only at h337
      rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139; dsimp only at h7139
      rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149; dsimp only at h7149
      rw [dstReg_s2 (pc := 2653) (r := 7209)] at h7209; dsimp only at h7209
      have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := by
        have h := hpb.2.1; rw [dstReg_s2 (pc := 1934) (r := 1180)] at h; exact h
      by_cases hsk : skipFirst p L g = true
      · refine mkStep (d' := scAt ⟨.down .second, v⟩ (.up .second 0) fun c =>
            { c with dn := x, tl := tlOf p L g .second c x })
          (by simp [succ, he, word32])
          (appT Paths2.path_entry_564_ok Paths2.path_entry_566_ok) (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_564, Paths2.path_entry_566, List.cons_append,
            List.nil_append]
          pcc_mma [h7209, h337, hsk, h1180]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s2 (pc := 1947) (r := 337)]; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)]; pf [h7139]
          · rw [dstReg_s2 (pc := 2647) (r := 7149)]; pf [h7149]
          · rw [dstReg_s2 (pc := 2656) (r := 7212)]; ppo [tlOf, hsk, sel, i32]
          · rw [dstReg_s2 (pc := 2668) (r := 414)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2669) (r := 415)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2670) (r := 416)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2671) (r := 417)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2672) (r := 418)]; ppo [scmpi, r32, i32]
      · have hskf : skipFirst p L g = false := Bool.eq_false_iff.mpr hsk
        refine mkStep (d' := scAt ⟨.down .second, v⟩ (.up .second 0) fun c =>
            { c with dn := x, tl := tlOf p L g .second c x })
          (by simp [succ, he, word32])
          (appT (appT Paths2.path_entry_564_ok Paths2.path_entry_565_ok) Paths2.path_entry_566_ok)
          (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc]
        have hx1 : ∃ m1, execPath [] L g Paths2.path_entry_564
            ⟨2655, toRegsOver [(2633, .bits 32 x)] regs, cf, 0, [], none⟩ =
            some ⟨2658, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            toRegsOver m1 regs 1195 = some (.bits 32 (sub32 x v.sc.w)) ∧
            StartRegs p L g ⟨2658, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            PostBcastRegs L g v ⟨2658, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            (∀ r ∈ ([337, 7139, 7149, 1180] : List Nat), toRegsOver m1 regs r = regs r) := by
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [Paths2.path_entry_564]; pcc_mma [h7209, h337, hskf]
          · ppo [sub32, r32]
          · exact startRegs_over hst
          · exact postBcast_over hpb
          · intro r hr
            exact toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [List.map_cons, List.map_nil]; decide) r hr)
        obtain ⟨m1, hex1, h1195, hst1, hpb1, hfr1⟩ := hx1
        have hx2 : ∃ m2, execPath [] L g Paths2.path_entry_565
            ⟨2658, toRegsOver [] (toRegsOver m1 regs), cf, 0, [], none⟩ =
            some ⟨2668, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ ∧
            toRegsOver m2 (toRegsOver m1 regs) 7212 = some (.bits 32 (tilesOf x v.sc.w)) ∧
            StartRegs p L g ⟨2668, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ ∧
            PostBcastRegs L g v ⟨2668, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ ∧
            (∀ r ∈ ([337, 7139, 7149, 1180] : List Nat),
              toRegsOver m2 (toRegsOver m1 regs) r = toRegsOver m1 regs r) := by
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [Paths2.path_entry_565]; pcc_mma [h1195]
          · ppo [tilesOf, add32, sub32, shrs, shru, andi, scmpi, scmp, r32, i32,
              show min 31 32 = 31 by decide, show min 24 32 = 24 by decide,
              show min 8 32 = 8 by decide]
          · exact startRegs_over hst1
          · exact postBcast_over hpb1
          · intro r hr
            exact toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [List.map_cons, List.map_nil]; decide) r hr)
        obtain ⟨m2, hex2, h7212_2, hst2, hpb2, hfr2⟩ := hx2
        have h1180_2 : toRegsOver m2 (toRegsOver m1 regs) 1180 = some (.bits 32 (laneW L g)) :=
          (hfr2 1180 (by simp)).trans ((hfr1 1180 (by simp)).trans h1180)
        simp only [List.append_assoc]
        erw [execPath_append _ _ _ _ hex1, execPath_append _ _ _ _ hex2]
        have hregs2 : (⟨2668, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ : TState) =
            ⟨2668, toRegsOver [] (toRegsOver m2 (toRegsOver m1 regs)), cf, 0, [], none⟩ := rfl
        rw [hregs2]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_566]; pcc_mma [h1180_2]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst2, postBcast_over hpb2,
            ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s2 (pc := 1947) (r := 337)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 337 (by simp)).trans ((hfr1 337 (by simp)).trans h337))
          · rw [dstReg_s2 (pc := 1959) (r := 7139)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 7139 (by simp)).trans ((hfr1 7139 (by simp)).trans h7139))
          · rw [dstReg_s2 (pc := 2647) (r := 7149)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 7149 (by simp)).trans ((hfr1 7149 (by simp)).trans h7149))
          · rw [dstReg_s2 (pc := 2656) (r := 7212)]
            simp only [tlOf, hskf, sel, Bool.false_eq_true, ↓reduceIte]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              h7212_2
          · rw [dstReg_s2 (pc := 2668) (r := 414)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2669) (r := 415)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2670) (r := 416)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2671) (r := 417)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2672) (r := 418)]; ppo [scmpi, r32, i32]
    · exact mkStop (by simp [succ, he, word32, h32])
  | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_up_second {p : Params} {L : Launch} {g : Nat} (j : Fin 5) (v : V) :
    SAt (code p L g) ⟨.up .second j, v⟩ := by
  fin_cases j
  · refine ⟨fun _ => ⟨_, Shard2.code_shfl_259, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
      h337, h7139, h7149, h7212, ⟨hp0, hp1, hp2, hp3, hp4⟩, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_259)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        rw [dstReg_s2 (pc := 2656) (r := 7212)] at h7212; dsimp only at h7212
        rw [dstReg_s2 (pc := 2672) (r := 418)] at hp4; dsimp only at hp4
        refine mkStep (d' := scAt ⟨.up .second 0, v⟩ (.up .second 1) fun c => { c with u1 := x })
          (by simp [succ, he, word32]) Paths2.path_entry_567_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_567]; pcc_mma [hp4, h7212]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
            fun _ => ?_, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149 ⊢; pf [h7149]
          · rw [dstReg_s2 (pc := 2656) (r := 7212)]; pf [h7212]
          · rw [dstReg_s2 (pc := 2668) (r := 414)] at hp0 ⊢; pf [hp0]
          · rw [dstReg_s2 (pc := 2669) (r := 415)] at hp1 ⊢; pf [hp1]
          · rw [dstReg_s2 (pc := 2670) (r := 416)] at hp2 ⊢; pf [hp2]
          · rw [dstReg_s2 (pc := 2671) (r := 417)] at hp3 ⊢; pf [hp3]
          · rw [dstReg_s2 (pc := 2672) (r := 418)]; pf [hp4]
          · rw [dstReg_s2 (pc := 2675) (r := 2642)]
            ppo [partialAt, ps1, add32, sel, scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])
  · refine ⟨fun _ => ⟨_, Shard2.code_shfl_260, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
      h337, h7139, h7149, h7212, ⟨hp0, hp1, hp2, hp3, hp4⟩, hq1, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_260)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        have h2642 := hq1 rfl; rw [dstReg_s2 (pc := 2675) (r := 2642)] at h2642; dsimp only at h2642
        rw [dstReg_s2 (pc := 2671) (r := 417)] at hp3; dsimp only at hp3
        refine mkStep (d' := scAt ⟨.up .second 1, v⟩ (.up .second 2) fun c => { c with u2 := x })
          (by simp [succ, he, word32]) Paths2.path_entry_568_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.mul_one, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_568]; pcc_mma [hp3, h2642]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
            fun h => by omega, fun _ => ?_, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149 ⊢; pf [h7149]
          · rw [dstReg_s2 (pc := 2656) (r := 7212)] at h7212 ⊢; pf [h7212]
          · rw [dstReg_s2 (pc := 2668) (r := 414)] at hp0 ⊢; pf [hp0]
          · rw [dstReg_s2 (pc := 2669) (r := 415)] at hp1 ⊢; pf [hp1]
          · rw [dstReg_s2 (pc := 2670) (r := 416)] at hp2 ⊢; pf [hp2]
          · rw [dstReg_s2 (pc := 2671) (r := 417)]; pf [hp3]
          · rw [dstReg_s2 (pc := 2672) (r := 418)] at hp4 ⊢; pf [hp4]
          · rw [dstReg_s2 (pc := 2678) (r := 2645)]
            ppo [partialAt, psk, add32, sel, scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])
  · refine ⟨fun _ => ⟨_, Shard2.code_shfl_261, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
      h337, h7139, h7149, h7212, ⟨hp0, hp1, hp2, hp3, hp4⟩, -, hq2, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_261)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        have h2645 := hq2 rfl; rw [dstReg_s2 (pc := 2678) (r := 2645)] at h2645; dsimp only at h2645
        rw [dstReg_s2 (pc := 2670) (r := 416)] at hp2; dsimp only at hp2
        refine mkStep (d' := scAt ⟨.up .second 2, v⟩ (.up .second 3) fun c => { c with u4 := x })
          (by simp [succ, he, word32]) Paths2.path_entry_569_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.reduceMul, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_569]; pcc_mma [hp2, h2645]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
            fun h => by omega, fun h => by omega, fun _ => ?_,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149 ⊢; pf [h7149]
          · rw [dstReg_s2 (pc := 2656) (r := 7212)] at h7212 ⊢; pf [h7212]
          · rw [dstReg_s2 (pc := 2668) (r := 414)] at hp0 ⊢; pf [hp0]
          · rw [dstReg_s2 (pc := 2669) (r := 415)] at hp1 ⊢; pf [hp1]
          · rw [dstReg_s2 (pc := 2670) (r := 416)]; pf [hp2]
          · rw [dstReg_s2 (pc := 2671) (r := 417)] at hp3 ⊢; pf [hp3]
          · rw [dstReg_s2 (pc := 2672) (r := 418)] at hp4 ⊢; pf [hp4]
          · rw [dstReg_s2 (pc := 2681) (r := 2648)]
            ppo [partialAt, psk, add32, sel, scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])
  · refine ⟨fun _ => ⟨_, Shard2.code_shfl_262, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
      h337, h7139, h7149, h7212, ⟨hp0, hp1, hp2, hp3, hp4⟩, -, -, hq3, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_262)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        have h2648 := hq3 rfl; rw [dstReg_s2 (pc := 2681) (r := 2648)] at h2648; dsimp only at h2648
        rw [dstReg_s2 (pc := 2669) (r := 415)] at hp1; dsimp only at hp1
        refine mkStep (d' := scAt ⟨.up .second 3, v⟩ (.up .second 4) fun c => { c with u8 := x })
          (by simp [succ, he, word32]) Paths2.path_entry_570_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.reduceMul, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_570]; pcc_mma [hp1, h2648]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => ?_, fun h => by omega⟩
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149 ⊢; pf [h7149]
          · rw [dstReg_s2 (pc := 2656) (r := 7212)] at h7212 ⊢; pf [h7212]
          · rw [dstReg_s2 (pc := 2668) (r := 414)] at hp0 ⊢; pf [hp0]
          · rw [dstReg_s2 (pc := 2669) (r := 415)]; pf [hp1]
          · rw [dstReg_s2 (pc := 2670) (r := 416)] at hp2 ⊢; pf [hp2]
          · rw [dstReg_s2 (pc := 2671) (r := 417)] at hp3 ⊢; pf [hp3]
          · rw [dstReg_s2 (pc := 2672) (r := 418)] at hp4 ⊢; pf [hp4]
          · rw [dstReg_s2 (pc := 2684) (r := 2651)]
            ppo [partialAt, psk, add32, sel, scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])
  · refine ⟨fun _ => ⟨_, Shard2.code_shfl_263, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
      h337, h7139, h7149, h7212, ⟨hp0, -⟩, -, -, -, hq4, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_263)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        have h2651 := hq4 rfl; rw [dstReg_s2 (pc := 2684) (r := 2651)] at h2651; dsimp only at h2651
        rw [dstReg_s2 (pc := 2668) (r := 414)] at hp0; dsimp only at hp0
        refine mkStep (d' := scAt ⟨.up .second 4, v⟩ (.total .second) fun c => { c with u16 := x })
          (by simp [succ, he, word32]) Paths2.path_entry_571_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.reduceMul, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_571]; pcc_mma [hp0, h2651]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149 ⊢; pf [h7149]
          · rw [dstReg_s2 (pc := 2656) (r := 7212)] at h7212 ⊢; pf [h7212]
          · rw [dstReg_s2 (pc := 2687) (r := 7213)]
            ppo [prefixD, prefixOf, partialAt, psk, add32, sel, scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_total_second {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) : SAt (code p L g) ⟨.total .second, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_shfl_264, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, h337, h7139, h7149, h7212, h7213⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_264)
  obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
  cases recv with
  | bits bw x =>
    by_cases h32 : bw = 32
    · subst h32
      have hS := startRegs_val hst; dsimp only at hS
      rw [dstReg_s2 (pc := 1947) (r := 337)] at h337; dsimp only at h337
      rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139; dsimp only at h7139
      rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149; dsimp only at h7149
      rw [dstReg_s2 (pc := 2656) (r := 7212)] at h7212; dsimp only at h7212
      rw [dstReg_s2 (pc := 2687) (r := 7213)] at h7213; dsimp only at h7213
      let v' : V := { v with sc := { v.sc with tot := x } }
      by_cases hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
      · have hx1 : ∃ m1, execPath [] L g Paths2.path_entry_572
            ⟨2689, toRegsOver [(7214, .bits 32 x)] regs, cf, 0, [], none⟩ =
            some ⟨2750, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            StartRegs p L g ⟨2750, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            PostBcastRegs L g v' ⟨2750, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            toRegsOver m1 regs 7214 = some (.bits 32 x) ∧
            toRegsOver m1 regs 7215 = some (.bits 32 (i32 0)) ∧
            toRegsOver m1 regs 7216 = some (.bits 32 (mul32 x (headsW p))) ∧
            (∀ r ∈ ([7139, 7149, 7212, 7213] : List Nat),
              toRegsOver m1 regs r = regs r) := by
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [Paths2.path_entry_572]; pcc_mma [h7139, hS.2.1]
            simp only [scmp, mul32, headsW, paramW, r32, PTX.compare, gt_iff_lt,
              truncBits_idem] at hgt; erw [hgt]
            pcc_mma []
          · exact startRegs_over hst
          · exact postBcast_over hpb
          · ppo []
          · ppo [i32]
          · ppo [mul32, r32]
          · intro r hr
            exact toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [List.map_cons, List.map_nil]; decide) r hr)
        obtain ⟨m1, hex1, hst1, hpb1, h7214_1, h7215_1, h7216_1, hfr1⟩ := hx1
        obtain ⟨p2, htbl2, hcore2, t', hex2, hat'⟩ := scanExit2_exec (s := .total .second)
          hst1 hpb1 ((hfr1 7139 (by simp)).trans h7139) ((hfr1 7149 (by simp)).trans h7149)
          ((hfr1 7212 (by simp)).trans h7212) ((hfr1 7213 (by simp)).trans h7213)
          h7214_1 h7215_1 h7216_1
        refine mkStep (d' := afterTotal p L g .second ⟨.total .second, v⟩ x)
          (by simp [succ, he, word32]) (appT Paths2.path_entry_572_ok htbl2)
          (by simp only [corePath, List.all_append, Bool.and_eq_true] at hcore2 ⊢
              exact ⟨by decide, hcore2⟩) ?_
        rw [nxs rfl]; dsimp only [Site.pc]; rw [execPath_append _ _ _ _ hex1]
        simp only [afterTotal, scanLate, hgt, ↓reduceIte]
        exact ⟨t', hex2, hat'⟩
      · have hgtf : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false :=
          Bool.eq_false_iff.mpr hgt
        have hx1 : ∃ m1, execPath [] L g (Paths2.path_entry_572 ++ Paths2.path_entry_573)
            ⟨2689, toRegsOver [(7214, .bits 32 x)] regs, cf, 0, [], none⟩ =
            some ⟨2696, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            StartRegs p L g ⟨2696, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            PostBcastRegs L g v' ⟨2696, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            toRegsOver m1 regs 1196 = some (.bits 32 (addi (ctaW L g) 1)) ∧
            toRegsOver m1 regs 7210 = some (.bits 32 (mul32 x (headsW p))) ∧
            toRegsOver m1 regs 7214 = some (.bits 32 x) ∧
            toRegsOver m1 regs 7215 = some (.bits 32 (i32 0)) ∧
            (∀ r ∈ ([337, 7139, 7149, 7212, 7213] : List Nat),
              toRegsOver m1 regs r = regs r) := by
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [Paths2.path_entry_572, Paths2.path_entry_573, List.cons_append,
              List.nil_append]
            pcc_mma [h7139, hS.2.1]
            simp only [scmp, mul32, headsW, paramW, r32, PTX.compare, gt_iff_lt,
              truncBits_idem] at hgtf; erw [hgtf]
            pcc_mma [hS.2.1]
          · exact startRegs_over hst
          · exact postBcast_over hpb
          · ppo [addi, ctaW, r32, i32]
          · ppo [mul32, r32]
          · ppo []
          · ppo [i32]
          · intro r hr
            exact toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [List.map_cons, List.map_nil]; decide) r hr)
        obtain ⟨m1, hex1, hst1, hpb1, h1196_1, h7210_1, h7214_1, h7215_1, hfr1⟩ := hx1
        obtain ⟨p2, htbl2, hcore2, t', hex2, hat'⟩ := loopHead2_exec hp hg (s := .total .second)
          hst1 hpb1 ((hfr1 337 (by simp)).trans h337) ((hfr1 7139 (by simp)).trans h7139)
          ((hfr1 7149 (by simp)).trans h7149) h1196_1 h7210_1
          ((hfr1 7212 (by simp)).trans h7212) ((hfr1 7213 (by simp)).trans h7213) h7214_1 h7215_1
        refine mkStep (d' := afterTotal p L g .second ⟨.total .second, v⟩ x)
          (by simp [succ, he, word32])
          (appT (appT Paths2.path_entry_572_ok Paths2.path_entry_573_ok) htbl2)
          (by simp only [corePath, List.all_append, Bool.and_eq_true] at hcore2 ⊢
              exact ⟨by decide, hcore2⟩) ?_
        rw [nxs rfl]; dsimp only [Site.pc]; rw [execPath_append _ _ _ _ hex1]
        simp only [afterTotal, scanLate, hgtf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨t', hex2, hat'⟩
    · exact mkStop (by simp [succ, he, word32, h32])
  | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_word_loop2 {p : Params} {L : Launch} {g : Nat} (v : V) :
    SAt (code p L g) ⟨.word .loop2, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_load_41, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
    h337, h7139, h7149, h1196, h1198, h7210, h7215, -⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_41)
  obtain ⟨_, bs, he, hu⟩ := fires_load32_cont (.inl ⟨rfl, rfl⟩) rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f =>
    simp only [hrb] at hu; subst hu
    exact mkFault (by simp [succ, he, hrb]) rfl
  | ok val =>
    simp only [hrb] at hu; subst hu
    cases val with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := by
          have h := hpb.2.1; rw [dstReg_s2 (pc := 1934) (r := 1180)] at h; exact h
        refine mkStep (d' := scAt ⟨.word .loop2, v⟩ (.down .loop2) fun c => { c with w := x })
          (by simp [succ, he, hrb, word32]) Paths2.path_entry_577_ok (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_577]; pcc_mma [h1180]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
          · rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149 ⊢; pf [h7149]
          · rw [dstReg_s2 (pc := 2693) (r := 1196)] at h1196 ⊢; pf [h1196]
          · rw [dstReg_s2 (pc := 2701) (r := 1198)] at h1198 ⊢; pf [h1198]
          · rw [dstReg_s2 (pc := 2695) (r := 7210)] at h7210 ⊢; pf [h7210]
          · rw [dstReg_s2 (pc := 2691) (r := 7215)] at h7215 ⊢; pf [h7215]
          · rw [dstReg_s2 (pc := 2707) (r := 7211)]; ppo []
          · rw [dstReg_s2 (pc := 2708) (r := 422)]; ppo [scmpi, r32, i32]
      · exact mkStop (by simp [succ, he, hrb, word32, h32])
    | _ => exact mkStop (by simp [succ, he, hrb, word32])

private theorem stepAt_down_loop2 {p : Params} {L : Launch} {g : Nat} (v : V) :
    SAt (code p L g) ⟨.down .loop2, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_shfl_265, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
    h337, h7139, h7149, h1196, h1198, h7210, h7215, h7211, h422⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_265)
  obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
  cases recv with
  | bits bw x =>
    by_cases h32 : bw = 32
    · subst h32
      rw [dstReg_s2 (pc := 1947) (r := 337)] at h337; dsimp only at h337
      rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139; dsimp only at h7139
      rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149; dsimp only at h7149
      rw [dstReg_s2 (pc := 2693) (r := 1196)] at h1196; dsimp only at h1196
      rw [dstReg_s2 (pc := 2701) (r := 1198)] at h1198; dsimp only at h1198
      rw [dstReg_s2 (pc := 2695) (r := 7210)] at h7210; dsimp only at h7210
      rw [dstReg_s2 (pc := 2691) (r := 7215)] at h7215; dsimp only at h7215
      rw [dstReg_s2 (pc := 2707) (r := 7211)] at h7211; dsimp only at h7211
      rw [dstReg_s2 (pc := 2708) (r := 422)] at h422; dsimp only at h422
      have h1180 : regs 1180 = some (.bits 32 (laneW L g)) := by
        have h := hpb.2.1; rw [dstReg_s2 (pc := 1934) (r := 1180)] at h; exact h
      by_cases hsk : skipLoop p L g true v.sc.grp = true
      · refine mkStep (d' := scAt ⟨.down .loop2, v⟩ (.up .loop2 0) fun c =>
            { c with dn := x, tl := tlOf p L g .loop2 c x })
          (by simp [succ, he, word32])
          (appT Paths2.path_entry_578_ok Paths2.path_entry_580_ok) (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_578, Paths2.path_entry_580, List.cons_append,
            List.nil_append]
          pcc_mma [h7211, h1198, h7149, h422]
          simp only [skipLoop, scmpi, scmp, batchOf, paramW, r32, i32, PTX.compare, ge_iff_le,
            ↓reduceIte, truncBits_idem] at hsk; erw [hsk]
          pcc_mma [h1180]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s2 (pc := 1947) (r := 337)]; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)]; pf [h7139]
          · rw [dstReg_s2 (pc := 2647) (r := 7149)]; pf [h7149]
          · rw [dstReg_s2 (pc := 2693) (r := 1196)]; pf [h1196]
          · rw [dstReg_s2 (pc := 2701) (r := 1198)]; pf [h1198]
          · rw [dstReg_s2 (pc := 2695) (r := 7210)]; pf [h7210]
          · rw [dstReg_s2 (pc := 2691) (r := 7215)]; pf [h7215]
          · rw [dstReg_s2 (pc := 2656) (r := 7212)]; ppo [tlOf, hsk, sel, i32]
          · rw [dstReg_s2 (pc := 2725) (r := 428)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2726) (r := 429)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2727) (r := 430)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2728) (r := 431)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2729) (r := 432)]; ppo [scmpi, r32, i32]
      · have hskf : skipLoop p L g true v.sc.grp = false := Bool.eq_false_iff.mpr hsk
        refine mkStep (d' := scAt ⟨.down .loop2, v⟩ (.up .loop2 0) fun c =>
            { c with dn := x, tl := tlOf p L g .loop2 c x })
          (by simp [succ, he, word32])
          (appT (appT Paths2.path_entry_578_ok Paths2.path_entry_579_ok) Paths2.path_entry_580_ok)
          (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc]
        have hx1 : ∃ m1, execPath [] L g Paths2.path_entry_578
            ⟨2710, toRegsOver [(2654, .bits 32 x)] regs, cf, 0, [], none⟩ =
            some ⟨2715, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            toRegsOver m1 regs 1199 = some (.bits 32 (sub32 x v.sc.w)) ∧
            StartRegs p L g ⟨2715, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            PostBcastRegs L g v ⟨2715, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            (∀ r ∈ ([337, 7139, 7149, 1196, 1198, 7210, 7215, 1180] : List Nat),
              toRegsOver m1 regs r = regs r) := by
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [Paths2.path_entry_578]; pcc_mma [h7211, h1198, h7149, h422]
            simp only [skipLoop, scmpi, scmp, batchOf, paramW, r32, i32, PTX.compare, ge_iff_le,
              ↓reduceIte, truncBits_idem] at hskf; erw [hskf]
            pcc_mma []
          · ppo [sub32, r32]
          · exact startRegs_over hst
          · exact postBcast_over hpb
          · intro r hr
            exact toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [List.map_cons, List.map_nil]; decide) r hr)
        obtain ⟨m1, hex1, h1199, hst1, hpb1, hfr1⟩ := hx1
        have hx2 : ∃ m2, execPath [] L g Paths2.path_entry_579
            ⟨2715, toRegsOver [] (toRegsOver m1 regs), cf, 0, [], none⟩ =
            some ⟨2725, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ ∧
            toRegsOver m2 (toRegsOver m1 regs) 7212 = some (.bits 32 (tilesOf x v.sc.w)) ∧
            StartRegs p L g ⟨2725, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ ∧
            PostBcastRegs L g v ⟨2725, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ ∧
            (∀ r ∈ ([337, 7139, 7149, 1196, 1198, 7210, 7215, 1180] : List Nat),
              toRegsOver m2 (toRegsOver m1 regs) r = toRegsOver m1 regs r) := by
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [Paths2.path_entry_579]; pcc_mma [h1199]
          · ppo [tilesOf, add32, sub32, shrs, shru, andi, scmpi, scmp, r32, i32,
              show min 31 32 = 31 by decide, show min 24 32 = 24 by decide,
              show min 8 32 = 8 by decide]
          · exact startRegs_over hst1
          · exact postBcast_over hpb1
          · intro r hr
            exact toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [List.map_cons, List.map_nil]; decide) r hr)
        obtain ⟨m2, hex2, h7212_2, hst2, hpb2, hfr2⟩ := hx2
        have h1180_2 : toRegsOver m2 (toRegsOver m1 regs) 1180 = some (.bits 32 (laneW L g)) :=
          (hfr2 1180 (by simp)).trans ((hfr1 1180 (by simp)).trans h1180)
        simp only [List.append_assoc]
        erw [execPath_append _ _ _ _ hex1, execPath_append _ _ _ _ hex2]
        have hregs2 : (⟨2725, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ : TState) =
            ⟨2725, toRegsOver [] (toRegsOver m2 (toRegsOver m1 regs)), cf, 0, [], none⟩ := rfl
        rw [hregs2]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_580]; pcc_mma [h1180_2]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst2, postBcast_over hpb2,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
            fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by omega, fun h => by omega⟩
          · rw [dstReg_s2 (pc := 1947) (r := 337)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 337 (by simp)).trans ((hfr1 337 (by simp)).trans h337))
          · rw [dstReg_s2 (pc := 1959) (r := 7139)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 7139 (by simp)).trans ((hfr1 7139 (by simp)).trans h7139))
          · rw [dstReg_s2 (pc := 2647) (r := 7149)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 7149 (by simp)).trans ((hfr1 7149 (by simp)).trans h7149))
          · rw [dstReg_s2 (pc := 2693) (r := 1196)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 1196 (by simp)).trans ((hfr1 1196 (by simp)).trans h1196))
          · rw [dstReg_s2 (pc := 2701) (r := 1198)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 1198 (by simp)).trans ((hfr1 1198 (by simp)).trans h1198))
          · rw [dstReg_s2 (pc := 2695) (r := 7210)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 7210 (by simp)).trans ((hfr1 7210 (by simp)).trans h7210))
          · rw [dstReg_s2 (pc := 2691) (r := 7215)]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              ((hfr2 7215 (by simp)).trans ((hfr1 7215 (by simp)).trans h7215))
          · rw [dstReg_s2 (pc := 2656) (r := 7212)]
            simp only [tlOf, hskf, sel, Bool.false_eq_true, ↓reduceIte]
            exact (toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide)).trans
              h7212_2
          · rw [dstReg_s2 (pc := 2725) (r := 428)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2726) (r := 429)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2727) (r := 430)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2728) (r := 431)]; ppo [scmpi, r32, i32]
          · rw [dstReg_s2 (pc := 2729) (r := 432)]; ppo [scmpi, r32, i32]
    · exact mkStop (by simp [succ, he, word32, h32])
  | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_up_loop2_0 {p : Params} {L : Launch} {g : Nat} (v : V) :
    SAt (code p L g) ⟨.up .loop2 0, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_shfl_266, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
    h337, h7139, h7149, h1196, h1198, h7210, h7215, h7212, ⟨hp0, hp1, hp2, hp3, hp4⟩, -⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_266)
  obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
  cases recv with
  | bits bw x =>
    by_cases h32 : bw = 32
    · subst h32
      rw [dstReg_s2 (pc := 2656) (r := 7212)] at h7212; dsimp only at h7212
      rw [dstReg_s2 (pc := 2729) (r := 432)] at hp4; dsimp only at hp4
      refine mkStep (d' := scAt ⟨.up .loop2 0, v⟩ (.up .loop2 1) fun c => { c with u1 := x })
        (by simp [succ, he, word32]) Paths2.path_entry_581_ok (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceAdd]; apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_581]; pcc_mma [hp4, h7212]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
          fun _ => ?_, fun h => by omega, fun h => by omega,
          fun h => by omega, fun h => by omega⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
        · rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149 ⊢; pf [h7149]
        · rw [dstReg_s2 (pc := 2693) (r := 1196)] at h1196 ⊢; pf [h1196]
        · rw [dstReg_s2 (pc := 2701) (r := 1198)] at h1198 ⊢; pf [h1198]
        · rw [dstReg_s2 (pc := 2695) (r := 7210)] at h7210 ⊢; pf [h7210]
        · rw [dstReg_s2 (pc := 2691) (r := 7215)] at h7215 ⊢; pf [h7215]
        · rw [dstReg_s2 (pc := 2656) (r := 7212)]; pf [h7212]
        · rw [dstReg_s2 (pc := 2725) (r := 428)] at hp0 ⊢; pf [hp0]
        · rw [dstReg_s2 (pc := 2726) (r := 429)] at hp1 ⊢; pf [hp1]
        · rw [dstReg_s2 (pc := 2727) (r := 430)] at hp2 ⊢; pf [hp2]
        · rw [dstReg_s2 (pc := 2728) (r := 431)] at hp3 ⊢; pf [hp3]
        · rw [dstReg_s2 (pc := 2729) (r := 432)]; pf [hp4]
        · rw [dstReg_s2 (pc := 2732) (r := 2663)]
          ppo [partialAt, ps1, add32, sel, scmpi, r32, i32]
    · exact mkStop (by simp [succ, he, word32, h32])
  | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_up_loop2_1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    SAt (code p L g) ⟨.up .loop2 1, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_shfl_267, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
    h337, h7139, h7149, h1196, h1198, h7210, h7215, h7212, ⟨hp0, hp1, hp2, hp3, hp4⟩,
    hq1, -⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_267)
  obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
  cases recv with
  | bits bw x =>
    by_cases h32 : bw = 32
    · subst h32
      have h2663 := hq1 rfl; rw [dstReg_s2 (pc := 2732) (r := 2663)] at h2663; dsimp only at h2663
      rw [dstReg_s2 (pc := 2728) (r := 431)] at hp3; dsimp only at hp3
      refine mkStep (d' := scAt ⟨.up .loop2 1, v⟩ (.up .loop2 2) fun c => { c with u2 := x })
        (by simp [succ, he, word32]) Paths2.path_entry_582_ok (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [Nat.mul_one, Nat.reduceAdd]; apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_582]; pcc_mma [hp3, h2663]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
          fun h => by omega, fun _ => ?_, fun h => by omega,
          fun h => by omega, fun h => by omega⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
        · rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149 ⊢; pf [h7149]
        · rw [dstReg_s2 (pc := 2693) (r := 1196)] at h1196 ⊢; pf [h1196]
        · rw [dstReg_s2 (pc := 2701) (r := 1198)] at h1198 ⊢; pf [h1198]
        · rw [dstReg_s2 (pc := 2695) (r := 7210)] at h7210 ⊢; pf [h7210]
        · rw [dstReg_s2 (pc := 2691) (r := 7215)] at h7215 ⊢; pf [h7215]
        · rw [dstReg_s2 (pc := 2656) (r := 7212)] at h7212 ⊢; pf [h7212]
        · rw [dstReg_s2 (pc := 2725) (r := 428)] at hp0 ⊢; pf [hp0]
        · rw [dstReg_s2 (pc := 2726) (r := 429)] at hp1 ⊢; pf [hp1]
        · rw [dstReg_s2 (pc := 2727) (r := 430)] at hp2 ⊢; pf [hp2]
        · rw [dstReg_s2 (pc := 2728) (r := 431)]; pf [hp3]
        · rw [dstReg_s2 (pc := 2729) (r := 432)] at hp4 ⊢; pf [hp4]
        · rw [dstReg_s2 (pc := 2735) (r := 2666)]
          ppo [partialAt, psk, add32, sel, scmpi, r32, i32]
    · exact mkStop (by simp [succ, he, word32, h32])
  | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_up_loop2_2 {p : Params} {L : Launch} {g : Nat} (v : V) :
    SAt (code p L g) ⟨.up .loop2 2, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_shfl_268, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
    h337, h7139, h7149, h1196, h1198, h7210, h7215, h7212, ⟨hp0, hp1, hp2, hp3, hp4⟩,
    -, hq2, -⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_268)
  obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
  cases recv with
  | bits bw x =>
    by_cases h32 : bw = 32
    · subst h32
      have h2666 := hq2 rfl; rw [dstReg_s2 (pc := 2735) (r := 2666)] at h2666; dsimp only at h2666
      rw [dstReg_s2 (pc := 2727) (r := 430)] at hp2; dsimp only at hp2
      refine mkStep (d' := scAt ⟨.up .loop2 2, v⟩ (.up .loop2 3) fun c => { c with u4 := x })
        (by simp [succ, he, word32]) Paths2.path_entry_583_ok (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [Nat.reduceMul, Nat.reduceAdd]; apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_583]; pcc_mma [hp2, h2666]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
          fun h => by omega, fun h => by omega, fun _ => ?_,
          fun h => by omega, fun h => by omega⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
        · rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149 ⊢; pf [h7149]
        · rw [dstReg_s2 (pc := 2693) (r := 1196)] at h1196 ⊢; pf [h1196]
        · rw [dstReg_s2 (pc := 2701) (r := 1198)] at h1198 ⊢; pf [h1198]
        · rw [dstReg_s2 (pc := 2695) (r := 7210)] at h7210 ⊢; pf [h7210]
        · rw [dstReg_s2 (pc := 2691) (r := 7215)] at h7215 ⊢; pf [h7215]
        · rw [dstReg_s2 (pc := 2656) (r := 7212)] at h7212 ⊢; pf [h7212]
        · rw [dstReg_s2 (pc := 2725) (r := 428)] at hp0 ⊢; pf [hp0]
        · rw [dstReg_s2 (pc := 2726) (r := 429)] at hp1 ⊢; pf [hp1]
        · rw [dstReg_s2 (pc := 2727) (r := 430)]; pf [hp2]
        · rw [dstReg_s2 (pc := 2728) (r := 431)] at hp3 ⊢; pf [hp3]
        · rw [dstReg_s2 (pc := 2729) (r := 432)] at hp4 ⊢; pf [hp4]
        · rw [dstReg_s2 (pc := 2738) (r := 2669)]
          ppo [partialAt, psk, add32, sel, scmpi, r32, i32]
    · exact mkStop (by simp [succ, he, word32, h32])
  | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_up_loop2_3 {p : Params} {L : Launch} {g : Nat} (v : V) :
    SAt (code p L g) ⟨.up .loop2 3, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_shfl_269, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
    h337, h7139, h7149, h1196, h1198, h7210, h7215, h7212, ⟨hp0, hp1, hp2, hp3, hp4⟩,
    -, -, hq3, -⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_269)
  obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
  cases recv with
  | bits bw x =>
    by_cases h32 : bw = 32
    · subst h32
      have h2669 := hq3 rfl; rw [dstReg_s2 (pc := 2738) (r := 2669)] at h2669; dsimp only at h2669
      rw [dstReg_s2 (pc := 2726) (r := 429)] at hp1; dsimp only at hp1
      refine mkStep (d' := scAt ⟨.up .loop2 3, v⟩ (.up .loop2 4) fun c => { c with u8 := x })
        (by simp [succ, he, word32]) Paths2.path_entry_584_ok (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
      apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_584]; pcc_mma [hp1, h2669]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
          fun h => by omega, fun h => by omega, fun h => by omega,
          fun _ => ?_, fun h => by omega⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
        · rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149 ⊢; pf [h7149]
        · rw [dstReg_s2 (pc := 2693) (r := 1196)] at h1196 ⊢; pf [h1196]
        · rw [dstReg_s2 (pc := 2701) (r := 1198)] at h1198 ⊢; pf [h1198]
        · rw [dstReg_s2 (pc := 2695) (r := 7210)] at h7210 ⊢; pf [h7210]
        · rw [dstReg_s2 (pc := 2691) (r := 7215)] at h7215 ⊢; pf [h7215]
        · rw [dstReg_s2 (pc := 2656) (r := 7212)] at h7212 ⊢; pf [h7212]
        · rw [dstReg_s2 (pc := 2725) (r := 428)] at hp0 ⊢; pf [hp0]
        · rw [dstReg_s2 (pc := 2726) (r := 429)]; pf [hp1]
        · rw [dstReg_s2 (pc := 2727) (r := 430)] at hp2 ⊢; pf [hp2]
        · rw [dstReg_s2 (pc := 2728) (r := 431)] at hp3 ⊢; pf [hp3]
        · rw [dstReg_s2 (pc := 2729) (r := 432)] at hp4 ⊢; pf [hp4]
        · rw [dstReg_s2 (pc := 2741) (r := 2672)]
          ppo [partialAt, psk, add32, sel, scmpi, r32, i32]
    · exact mkStop (by simp [succ, he, word32, h32])
  | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_up_loop2_4 {p : Params} {L : Launch} {g : Nat} (v : V) :
    SAt (code p L g) ⟨.up .loop2 4, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_shfl_270, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
    h337, h7139, h7149, h1196, h1198, h7210, h7215, h7212, ⟨hp0, -⟩, -, -, -, hq4, -⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_270)
  obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
  cases recv with
  | bits bw x =>
    by_cases h32 : bw = 32
    · subst h32
      have h2672 := hq4 rfl; rw [dstReg_s2 (pc := 2741) (r := 2672)] at h2672; dsimp only at h2672
      rw [dstReg_s2 (pc := 2725) (r := 428)] at hp0; dsimp only at hp0
      refine mkStep (d' := scAt ⟨.up .loop2 4, v⟩ (.total .loop2) fun c => { c with u16 := x })
        (by simp [succ, he, word32]) Paths2.path_entry_585_ok (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
      apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_585]; pcc_mma [hp0, h2672]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139 ⊢; pf [h7139]
        · rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149 ⊢; pf [h7149]
        · rw [dstReg_s2 (pc := 2693) (r := 1196)] at h1196 ⊢; pf [h1196]
        · rw [dstReg_s2 (pc := 2701) (r := 1198)] at h1198 ⊢; pf [h1198]
        · rw [dstReg_s2 (pc := 2695) (r := 7210)] at h7210 ⊢; pf [h7210]
        · rw [dstReg_s2 (pc := 2691) (r := 7215)] at h7215 ⊢; pf [h7215]
        · rw [dstReg_s2 (pc := 2656) (r := 7212)] at h7212 ⊢; pf [h7212]
        · rw [dstReg_s2 (pc := 2744) (r := 7213)]
          ppo [prefixD, prefixOf, partialAt, psk, add32, sel, scmpi, r32, i32]
    · exact mkStop (by simp [succ, he, word32, h32])
  | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_up_loop2 {p : Params} {L : Launch} {g : Nat} (j : Fin 5) (v : V) :
    SAt (code p L g) ⟨.up .loop2 j, v⟩ := by
  fin_cases j
  · exact stepAt_up_loop2_0 v
  · exact stepAt_up_loop2_1 v
  · exact stepAt_up_loop2_2 v
  · exact stepAt_up_loop2_3 v
  · exact stepAt_up_loop2_4 v

private theorem stepAt_total_loop2 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) : SAt (code p L g) ⟨.total .loop2, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_shfl_271, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
    h337, h7139, h7149, h1196, -, h7210, h7215, h7212, h7213⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_271)
  obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
  cases recv with
  | bits bw x =>
    by_cases h32 : bw = 32
    · subst h32
      have hS := startRegs_val hst; dsimp only at hS
      rw [dstReg_s2 (pc := 1947) (r := 337)] at h337; dsimp only at h337
      rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139; dsimp only at h7139
      rw [dstReg_s2 (pc := 2647) (r := 7149)] at h7149; dsimp only at h7149
      rw [dstReg_s2 (pc := 2693) (r := 1196)] at h1196; dsimp only at h1196
      rw [dstReg_s2 (pc := 2695) (r := 7210)] at h7210; dsimp only at h7210
      rw [dstReg_s2 (pc := 2691) (r := 7215)] at h7215; dsimp only at h7215
      rw [dstReg_s2 (pc := 2656) (r := 7212)] at h7212; dsimp only at h7212
      rw [dstReg_s2 (pc := 2744) (r := 7213)] at h7213; dsimp only at h7213
      let v' : V := { v with sc := { v.sc with tot := x } }
      by_cases hle : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true
      · have hx1 : ∃ m1, execPath [] L g (Paths2.path_entry_586 ++ Paths2.path_entry_587)
            ⟨2746, toRegsOver [(7214, .bits 32 x)] regs, cf, 0, [], none⟩ =
            some ⟨2696, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            StartRegs p L g ⟨2696, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            PostBcastRegs L g v' ⟨2696, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            toRegsOver m1 regs 7210 = some (.bits 32 (mad32 x (headsW p) v.sc.acc)) ∧
            toRegsOver m1 regs 7214 = some (.bits 32 x) ∧
            (∀ r ∈ ([337, 7139, 7149, 1196, 7212, 7213, 7215] : List Nat),
              toRegsOver m1 regs r = regs r) := by
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [Paths2.path_entry_586, Paths2.path_entry_587, List.cons_append,
              List.nil_append]
            pcc_mma [h7139, h7210, hS.2.1]
            simp only [scmp, mad32, headsW, paramW, r32, PTX.compare, truncBits_idem] at hle
            erw [hle]
            pcc_mma []
          · exact startRegs_over hst
          · exact postBcast_over hpb
          · ppo [mad32, r32]
          · ppo []
          · intro r hr
            exact toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [List.map_cons, List.map_nil]; decide) r hr)
        obtain ⟨m1, hex1, hst1, hpb1, h7210_1, h7214_1, hfr1⟩ := hx1
        obtain ⟨p2, htbl2, hcore2, t', hex2, hat'⟩ := loopHead2_exec hp hg (s := .total .loop2)
          hst1 hpb1 ((hfr1 337 (by simp)).trans h337) ((hfr1 7139 (by simp)).trans h7139)
          ((hfr1 7149 (by simp)).trans h7149) ((hfr1 1196 (by simp)).trans h1196) h7210_1
          ((hfr1 7212 (by simp)).trans h7212) ((hfr1 7213 (by simp)).trans h7213) h7214_1
          ((hfr1 7215 (by simp)).trans h7215)
        refine mkStep (d' := afterTotal p L g .loop2 ⟨.total .loop2, v⟩ x)
          (by simp [succ, he, word32])
          (appT (appT Paths2.path_entry_586_ok Paths2.path_entry_587_ok) htbl2)
          (by simp only [corePath, List.all_append, Bool.and_eq_true] at hcore2 ⊢
              exact ⟨by decide, hcore2⟩) ?_
        rw [nxs rfl]; dsimp only [Site.pc]; rw [execPath_append _ _ _ _ hex1]
        simp only [afterTotal, scanLate, hle, ↓reduceIte]
        exact ⟨t', hex2, hat'⟩
      · have hlef : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = false :=
          Bool.eq_false_iff.mpr hle
        have hx1 : ∃ m1, execPath [] L g (Paths2.path_entry_586 ++ Paths2.path_entry_587)
            ⟨2746, toRegsOver [(7214, .bits 32 x)] regs, cf, 0, [], none⟩ =
            some ⟨2750, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            StartRegs p L g ⟨2750, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            PostBcastRegs L g v' ⟨2750, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
            toRegsOver m1 regs 7214 = some (.bits 32 x) ∧
            toRegsOver m1 regs 7216 = some (.bits 32 (mad32 x (headsW p) v.sc.acc)) ∧
            (∀ r ∈ ([7139, 7149, 7212, 7213, 7215] : List Nat),
              toRegsOver m1 regs r = regs r) := by
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [Paths2.path_entry_586, Paths2.path_entry_587, List.cons_append,
              List.nil_append]
            pcc_mma [h7139, h7210, hS.2.1]
            simp only [scmp, mad32, headsW, paramW, r32, PTX.compare, truncBits_idem] at hlef
            erw [hlef]
            pcc_mma []
          · exact startRegs_over hst
          · exact postBcast_over hpb
          · ppo []
          · ppo [mad32, r32]
          · intro r hr
            exact toRegsOver_of_fresh (List.all_eq_true.mp (by
              simp only [List.map_cons, List.map_nil]; decide) r hr)
        obtain ⟨m1, hex1, hst1, hpb1, h7214_1, h7216_1, hfr1⟩ := hx1
        obtain ⟨p2, htbl2, hcore2, t', hex2, hat'⟩ := scanExit2_exec (s := .total .loop2)
          hst1 hpb1 ((hfr1 7139 (by simp)).trans h7139) ((hfr1 7149 (by simp)).trans h7149)
          ((hfr1 7212 (by simp)).trans h7212) ((hfr1 7213 (by simp)).trans h7213)
          h7214_1 ((hfr1 7215 (by simp)).trans h7215) h7216_1
        refine mkStep (d' := afterTotal p L g .loop2 ⟨.total .loop2, v⟩ x)
          (by simp [succ, he, word32])
          (appT (appT Paths2.path_entry_586_ok Paths2.path_entry_587_ok) htbl2)
          (by simp only [corePath, List.all_append, Bool.and_eq_true] at hcore2 ⊢
              exact ⟨by decide, hcore2⟩) ?_
        rw [nxs rfl]; dsimp only [Site.pc]; rw [execPath_append _ _ _ _ hex1]
        simp only [afterTotal, scanLate, hlef, Bool.false_eq_true, ↓reduceIte]
        exact ⟨t', hex2, hat'⟩
    · exact mkStop (by simp [succ, he, word32, h32])
  | _ => exact mkStop (by simp [succ, he, word32])

/-! ## 14. Selection (`vote`, `pre`, `tiles`), `stepAt`, and `stepAt_M` -/

private theorem stepAt_vote {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (late : Bool) (v : V) : SAt (code p L g) ⟨.vote late, v⟩ := by
  have hblk32 : L.block % 32 = 0 := by rw [hp.block]
  have hm : ∀ (t : TState), readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) :=
    fun _ => by pcc_close [readBits, truncBits, pure, Except.pure]
  cases late with
  | false =>
    refine ⟨fun _ => ⟨_, Shard2.code_vote_2, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, h337, h7139, h1186, h7196, h7197, h7199, h362⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    rw [dstReg_s2 (pc := 2049) (r := 362)] at h362; dsimp only at h362
    obtain ⟨b, he, hu⟩ := site_vote hc Shard2.code_vote_2 (hm _) (by decide) hblk32 h362 hf
    obtain rfl := Option.some.inj hu
    rw [dstReg_s2 (pc := 1947) (r := 337)] at h337; dsimp only at h337
    rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139; dsimp only at h7139
    rw [dstReg_s2 (pc := 2047) (r := 1186)] at h1186; dsimp only at h1186
    rw [dstReg_s2 (pc := 1946) (r := 7196)] at h7196; dsimp only at h7196
    rw [dstReg_s2 (pc := 1979) (r := 7197)] at h7197; dsimp only at h7197
    rw [dstReg_s2 (pc := 1983) (r := 7199)] at h7199; dsimp only at h7199
    let bal : BitVec 64 := BitVec.ofNat 64 b.toNat
    have hbal : BitVec.setWidth 64 b = bal :=
      BitVec.eq_of_toNat_eq (by simp [bal, BitVec.toNat_setWidth])
    have hp19 := param19_val hp
    have hp22 := param22_val hp
    by_cases h0 : scmpi .eq .b bal 0 = true
    · refine mkStep (d' := scAt ⟨.vote false, v⟩ (.tiles false) fun c =>
          { c with bal := bal, pv := i32 0 })
        (by simp [succ, he, hbal, h0])
        (appT Paths2.path_entry_456_ok Paths2.path_entry_459_ok) (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd]; apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_456, Paths2.path_entry_459, List.cons_append, List.nil_append]
        pcc_mma [h7199]
        simp only [scmpi, r32, i32, PTX.compare, bal] at h0; erw [h0]
        pcc_mma [hp22, hp19]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)]; pf [h337]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)]; pf [h7139]
        · rw [dstReg_s2 (pc := 2047) (r := 1186)]; pf [h1186]
        · rw [dstReg_s2 (pc := 1946) (r := 7196)]; pf [h7196]
        · rw [dstReg_s2 (pc := 1979) (r := 7197)]; pf [h7197]
        · rw [dstReg_s2 (pc := 2051) (r := 1187)]; ppo [popc, r32]
        · rw [dstReg_s2 (pc := 2052) (r := 7203)]; ppo [chosen, add32, popc, r32]
        · rw [dstReg_s2 (pc := 2054) (r := 7201)]; ppo [i32]
        · rw [dstReg_s2 (pc := 2060) (r := 7148)]; ppo [paramW, r32]
        · rw [dstReg_s2 (pc := 2059) (r := 7156)]; ppo [paramW, r32]
    · have h0f : scmpi .eq .b bal 0 = false := Bool.eq_false_iff.mpr h0
      refine mkStep (d' := scAt ⟨.vote false, v⟩ (.pre false) fun c => { c with bal := bal })
        (by simp [succ, he, hbal, h0f])
        (appT Paths2.path_entry_456_ok Paths2.path_entry_457_ok) (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd]; apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_456, Paths2.path_entry_457, List.cons_append, List.nil_append]
        pcc_mma [h7199]
        simp only [scmpi, r32, i32, PTX.compare, bal] at h0f; erw [h0f]
        pcc_mma []
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 1947) (r := 337)]; pf [h337]
        · rw [dstReg_s2 (pc := 1959) (r := 7139)]; pf [h7139]
        · rw [dstReg_s2 (pc := 2047) (r := 1186)]; pf [h1186]
        · rw [dstReg_s2 (pc := 1946) (r := 7196)]; pf [h7196]
        · rw [dstReg_s2 (pc := 1979) (r := 7197)]; pf [h7197]
        · rw [dstReg_s2 (pc := 2051) (r := 1187)]; ppo [popc, r32]
        · rw [dstReg_s2 (pc := 2056) (r := 2501)]; ppo [addi, popc, r32, i32]
        · rw [dstReg_s2 (pc := 2052) (r := 7203)]; ppo [chosen, add32, popc, r32]
  | true =>
    refine ⟨fun _ => ⟨_, Shard2.code_vote_3, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, h7212, h7213, h435⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    rw [dstReg_s2 (pc := 2755) (r := 435)] at h435; dsimp only at h435
    obtain ⟨b, he, hu⟩ := site_vote hc Shard2.code_vote_3 (hm _) (by decide) hblk32 h435 hf
    obtain rfl := Option.some.inj hu
    rw [dstReg_s2 (pc := 2656) (r := 7212)] at h7212; dsimp only at h7212
    rw [dstReg_s2 (pc := 2687) (r := 7213)] at h7213; dsimp only at h7213
    let bal : BitVec 64 := BitVec.ofNat 64 b.toNat
    have hbal : BitVec.setWidth 64 b = bal :=
      BitVec.eq_of_toNat_eq (by simp [bal, BitVec.toNat_setWidth])
    by_cases h0 : scmpi .eq .b bal 0 = true
    · refine mkStep (d' := scAt ⟨.vote true, v⟩ (.tiles true) fun c =>
          { c with bal := bal, pv := i32 0 })
        (by simp [succ, he, hbal, h0]) Paths2.path_entry_590_ok (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [↓reduceIte, Nat.reduceAdd]; apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_590]; pcc_mma []
        simp only [scmpi, r32, i32, PTX.compare, bal] at h0; erw [h0]
        pcc_mma []
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 2656) (r := 7212)]; pf [h7212]
        · rw [dstReg_s2 (pc := 2687) (r := 7213)]; pf [h7213]
        · rw [dstReg_s2 (pc := 2757) (r := 1200)]; ppo [popc, r32]
    · have h0f : scmpi .eq .b bal 0 = false := Bool.eq_false_iff.mpr h0
      refine mkStep (d' := scAt ⟨.vote true, v⟩ (.pre true) fun c => { c with bal := bal })
        (by simp [succ, he, hbal, h0f])
        (appT Paths2.path_entry_590_ok Paths2.path_entry_591_ok) (by decide) ?_
      rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [↓reduceIte, Nat.reduceAdd]; apply Exists.intro; constructor
      · dsimp only [Paths2.path_entry_590, Paths2.path_entry_591, List.cons_append, List.nil_append]
        pcc_mma []
        simp only [scmpi, r32, i32, PTX.compare, bal] at h0f; erw [h0f]
        pcc_mma []
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb, ?_, ?_, ?_, ?_⟩
        · rw [dstReg_s2 (pc := 2656) (r := 7212)]; pf [h7212]
        · rw [dstReg_s2 (pc := 2687) (r := 7213)]; pf [h7213]
        · rw [dstReg_s2 (pc := 2757) (r := 1200)]; ppo [popc, r32]
        · rw [dstReg_s2 (pc := 2760) (r := 2679)]; ppo [addi, popc, r32, i32]

private theorem stepAt_pre {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (late : Bool) (v : V) : SAt (code p L g) ⟨.pre late, v⟩ := by
  cases late with
  | false =>
    refine ⟨fun _ => ⟨_, Shard2.code_shfl_242, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
      h337, h7139, h1186, h7196, h7197, h1187, -, h7203⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_242)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139; dsimp only at h7139
        have hp19 := param19_val hp
        have hp22 := param22_val hp
        refine mkStep (d' := scAt ⟨.pre false, v⟩ (.tiles false) fun c =>
            { c with pv := mul32 x (headsW p) })
          (by simp [succ, he, word32])
          (appT Paths2.path_entry_458_ok Paths2.path_entry_459_ok) (by decide) ?_
        rw [nxs rfl]; dsimp only [Site.pc, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd]; apply Exists.intro; constructor
        · dsimp only [Paths2.path_entry_458, Paths2.path_entry_459, List.cons_append,
            List.nil_append]
          pcc_mma [h7139, hp22, hp19]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, postBcast_over hpb,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstReg_s2 (pc := 1947) (r := 337)] at h337 ⊢; pf [h337]
          · rw [dstReg_s2 (pc := 1959) (r := 7139)]; pf [h7139]
          · rw [dstReg_s2 (pc := 2047) (r := 1186)] at h1186 ⊢; pf [h1186]
          · rw [dstReg_s2 (pc := 1946) (r := 7196)] at h7196 ⊢; pf [h7196]
          · rw [dstReg_s2 (pc := 1979) (r := 7197)] at h7197 ⊢; pf [h7197]
          · rw [dstReg_s2 (pc := 2051) (r := 1187)] at h1187 ⊢; pf [h1187]
          · rw [dstReg_s2 (pc := 2052) (r := 7203)] at h7203 ⊢; pf [h7203]
          · rw [dstReg_s2 (pc := 2054) (r := 7201)]; ppo [mul32, r32]
          · rw [dstReg_s2 (pc := 2060) (r := 7148)]; ppo [paramW, r32]
          · rw [dstReg_s2 (pc := 2059) (r := 7156)]; ppo [paramW, r32]
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])
  | true =>
    refine ⟨fun _ => ⟨_, Shard2.code_shfl_272, rfl, rfl⟩, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, h7212, h7213, h1200, -⟩ := hat
    simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_272)
    obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
    cases recv with
    | bits bw x =>
      by_cases h32 : bw = 32
      · subst h32
        refine mkHere (d' := scAt ⟨.pre true, v⟩ (.tiles true) fun c => c)
          (by simp [succ, he, word32]) ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · exact startRegs_frame hst fun r hr => by
            simp only [PTX.next, setReg, Function.update_apply]
            have : r ≠ 2680 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            simp [this]
        · exact postBcast_frame hpb fun r hr => by
            simp only [setReg, Function.update_apply]
            have : r ≠ 2680 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                decide
            simp [this]
        · rw [dstReg_s2 (pc := 2656) (r := 7212)] at h7212 ⊢
          simp only [PTX.next, setReg, Function.update_apply, show (7212 : Nat) ≠ 2680 by decide,
            ↓reduceIte]; exact h7212
        · rw [dstReg_s2 (pc := 2687) (r := 7213)] at h7213 ⊢
          simp only [PTX.next, setReg, Function.update_apply, show (7213 : Nat) ≠ 2680 by decide,
            ↓reduceIte]; exact h7213
        · rw [dstReg_s2 (pc := 2757) (r := 1200)] at h1200 ⊢
          simp only [PTX.next, setReg, Function.update_apply, show (1200 : Nat) ≠ 2680 by decide,
            ↓reduceIte]; exact h1200
      · exact mkStop (by simp [succ, he, word32, h32])
    | _ => exact mkStop (by simp [succ, he, word32])

private theorem stepAt_tiles_true {p : Params} {L : Launch} {g : Nat} (v : V) :
    SAt (code p L g) ⟨.tiles true, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_shfl_273, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb, -⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_273)
  obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
  cases recv with
  | bits bw x =>
    by_cases h32 : bw = 32
    · subst h32
      refine mkHere (d' := scAt ⟨.tiles true, v⟩ (.relinq true) fun c => c)
        (by simp [succ, he]) ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
      · exact startRegs_frame hst fun r hr => by
          simp only [PTX.next, setReg, Function.update_apply]
          have : r ≠ 2681 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          simp [this]
      · have hta := hpb.1; dsimp only [SiteRegs, scAt]
        rw [dstReg_s1 (pc := 1911) (r := 1179)] at hta ⊢
        simp only [PTX.next, setReg, Function.update_apply, show (1179 : Nat) ≠ 2681 by decide,
          ↓reduceIte]; exact hta
    · exact mkStop (by simp [succ, he, h32])
  | _ => exact mkStop (by simp [succ, he])

private theorem exec_div32_ok {L : Launch} {g pc dst s1 s2 : Nat} {x y : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (h1 : regs s1 = some (.bits 32 x)) (h2 : regs s2 = some (.bits 32 y))
    (hok : divOk x y = true) :
    execInstr [] L g ⟨none, .int ⟨.div, .int .s 32, false, [some dst], [.reg s1, .reg s2]⟩⟩
      ⟨pc, regs, cf, 0, [], none⟩ =
    some ⟨pc + 1, toRegsOver [(dst, .bits 32 (sdiv x y))] regs, cf, 0, [], none⟩ := by
  have hrule : (Op.int ⟨.div, .int .s 32, false, [some dst], [.reg s1, .reg s2]⟩).rule =
      some .threadInt := rfl
  apply execInstr_unguarded rfl
    (by simp [Op.isLocal, Op.varyingSregs, List.filterMap, Opnd.varying?, List.isEmpty])
  simp only [execLocalA, List.findSome?, execLocalRule, execLocal, hrule,
    execInt, intResult, DType.width, DType.intLanes?, readBits, readReg,
    h1, h2, bind, Except.bind, pure, Except.pure, PTX.next, setReg, sdiv, divQAux, r32]
  simp only [divOk, divOkAux, r32] at hok
  cases hd : intDiv .s 32 (truncBits 32 x) (truncBits 32 y) with
  | error e => simp [hd] at hok
  | ok q =>
    simp only [Except.ok.injEq, TState.mk.injEq, true_and, and_true]
    funext r; simp only [Function.update_apply, toRegsOver_cons, toRegsOver_nil, beq_iff_eq]

private theorem exec_div32_ub {L : Launch} {g pc dst s1 s2 : Nat} {x y : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hpc : pc < 6059)
    (hc : kernel.code[pc]? =
      some ⟨none, .int ⟨.div, .int .s 32, false, [some dst], [.reg s1, .reg s2]⟩⟩)
    (h1 : regs s1 = some (.bits 32 x)) (h2 : regs s2 = some (.bits 32 y))
    (hbad : divOk x y = false) :
    UbEnd kernel Assumptions.all L g ⟨pc, regs, cf, 0, [], none⟩ := by
  have hrule : (Op.int ⟨.div, .int .s 32, false, [some dst], [.reg s1, .reg s2]⟩).rule =
      some .threadInt := rfl
  have hloc : (Op.int ⟨.div, .int .s 32, false, [some dst], [.reg s1,
    .reg s2]⟩).isLocal = true := by
    simp [Op.isLocal, Op.varyingSregs, List.filterMap, Opnd.varying?, List.isEmpty]
  have herr : ∃ e, execLocalA Assumptions.all L g ⟨pc, regs, cf, 0, [], none⟩
      (.int ⟨.div, .int .s 32, false, [some dst], [.reg s1, .reg s2]⟩) = .error e := by
    rw [execLocalA_lt6059 (.inl hpc) rfl]
    simp only [execLocalA, List.findSome?, execLocalRule, execLocal, hrule,
      execInt, intResult, DType.width, DType.intLanes?, readBits, readReg,
      h1, h2, bind, Except.bind, pure, Except.pure]
    simp only [divOk, divOkAux, r32] at hbad
    cases hd : intDiv .s 32 (truncBits 32 x) (truncBits 32 y) with
    | ok q => simp [hd] at hbad
    | error e => exact ⟨e, rfl⟩
  obtain ⟨e, herr⟩ := herr
  have hout : execInstrOutcome Assumptions.all L g
      ⟨none, .int ⟨.div, .int .s 32, false, [some dst], [.reg s1, .reg s2]⟩⟩
      ⟨pc, regs, cf, 0, [], none⟩ = some (.ub e) := by
    simp [execInstrOutcome, guardHolds, pure, Except.pure, hloc, herr]
  exact ⟨_, _, .refl, out_of_execInstrOutcome_ub hc rfl hout⟩

private theorem ubEnd_of_path {L : Launch} {g : Nat} {path : List (Nat × Instr)} {u t : TState}
    (ht : checkCodeTable kernel path) (hc : corePath path = true)
    (hx : execPath [] L g path u = some t) (hub : UbEnd kernel Assumptions.all L g t) :
    UbEnd kernel Assumptions.all L g u := by
  obtain ⟨u', f, hrt, hout⟩ := hub
  exact ⟨u', f,
    (V5.Core.run_rtg (runPath_generic ht ((execPath_all_eq_nil hc).trans hx))).trans hrt,
    hout⟩

private abbrev p460_1a : List (Nat × Instr) := Paths2.path_entry_460.take 9
private abbrev p460_1b : List (Nat × Instr) := (Paths2.path_entry_460.drop 9).take 8
private abbrev p460_d1 : List (Nat × Instr) := (Paths2.path_entry_460.drop 17).take 1
private abbrev p460_2a : List (Nat × Instr) := (Paths2.path_entry_460.drop 18).take 7
private abbrev p460_2b : List (Nat × Instr) := (Paths2.path_entry_460.drop 25).take 7
private abbrev p460_d2 : List (Nat × Instr) := (Paths2.path_entry_460.drop 32).take 1
private abbrev p460_3a : List (Nat × Instr) := (Paths2.path_entry_460.drop 33).take 6
private abbrev p460_3b : List (Nat × Instr) := Paths2.path_entry_460.drop 39

private theorem p460_split :
    Paths2.path_entry_460 =
      p460_1a ++ (p460_1b ++ (p460_d1 ++ (p460_2a ++ (p460_2b ++
        (p460_d2 ++ (p460_3a ++ p460_3b)))))) := rfl

private theorem p460_pre1_tbl : checkCodeTable kernel (p460_1a ++ p460_1b) := by
  have h := congrArg (List.take 17) Paths2.path_entry_460_ok
  simp only [← List.map_take] at h
  exact h

private theorem p460_pre2_tbl :
    checkCodeTable kernel (p460_1a ++ (p460_1b ++ (p460_d1 ++ (p460_2a ++ p460_2b)))) := by
  have h := congrArg (List.take 32) Paths2.path_entry_460_ok
  simp only [← List.map_take] at h
  exact h

private theorem code_div1 :
    kernel.code[2079]? =
      some ⟨none, .int ⟨.div, .int .s 32, false, [some 2517], [.reg 2505, .reg 2516]⟩⟩ := by
  have h := congrArg (·[17]?) Paths2.path_entry_460_ok
  simp only [Paths2.path_entry_460, List.getElem?_map, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h
  exact h

private theorem code_div2 :
    kernel.code[2094]? =
      some ⟨none, .int ⟨.div, .int .s 32, false, [some 2528], [.reg 2523, .reg 2527]⟩⟩ := by
  have h := congrArg (·[32]?) Paths2.path_entry_460_ok
  simp only [Paths2.path_entry_460, List.getElem?_map, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h
  exact h

private theorem tiles_seg1 {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g ⟨2062, regs, cf, 0, [], none⟩)
    (hpb : PostBcastRegs L g v ⟨2062, regs, cf, 0, [], none⟩)
    (h7139 : regs 7139 = some (.bits 32 (headsW p)))
    (h1186 : regs 1186 = some (.bits 32 (sub32 v.sc.cur (mul32 v.sc.tot (headsW p)))))
    (h7201 : regs 7201 = some (.bits 32 v.sc.pv))
    (h7156 : regs 7156 = some (.bits 32 (paramW 800))) :
    let c' : SchedD := { v.sc with nt := x }
    let heads := headsW p
    let k := paramW 800
    let r1446 := shl x 8
    let r1454 := sel (scmp .gt .s (shrs r1446 3) k) (sel (scmp .gt .s (shrs r1446 4) k)
      (sel (scmp .gt .s (shrs r1446 5) k) (sel (scmp .gt .s (shrs r1446 6) k) (i32 1) (i32 2))
        (i32 4)) (i32 8)) (i32 16)
    let r1455 := min32 r1454 heads
    ∃ regs1, execPath [] L g (p460_1a ++ p460_1b)
      ⟨2062, toRegsOver [(2503, .bits 32 x)] regs, cf, 0, [], none⟩ =
      some ⟨2079, regs1, cf, 0, [], none⟩ ∧
      StartRegs p L g ⟨2079, regs1, cf, 0, [], none⟩ ∧
      PostBcastRegs L g { v with sc := c' } ⟨2079, regs1, cf, 0, [], none⟩ ∧
      regs1 2503 = some (.bits 32 x) ∧
      regs1 2505 = some (.bits 32 (coords p L g c').n1) ∧
      regs1 2515 = some (.bits 32 r1455) ∧
      regs1 2516 = some (.bits 32 (coords p L g c').d1) ∧
      (∀ r ∈ ([337, 7139, 7203, 7148] : List Nat), regs1 r = regs r) := by
  have hS := startRegs_val hst; dsimp only at hS
  have hx1a : ∃ m1, execPath [] L g p460_1a
      ⟨2062, toRegsOver [(2503, .bits 32 x)] regs, cf, 0, [], none⟩ =
      some ⟨2071, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
      StartRegs p L g ⟨2071, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
      PostBcastRegs L g { v with sc := { v.sc with nt := x } }
        ⟨2071, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
      toRegsOver m1 regs 2503 = some (.bits 32 x) ∧
      toRegsOver m1 regs 2505 = some (.bits 32 (coords p L g { v.sc with nt := x }).n1) ∧
      toRegsOver m1 regs 2506 = some (.bits 32 (shl x 8)) ∧
      toRegsOver m1 regs 364 = some (.pred (scmp .gt .s (shrs (shl x 8) 3) (paramW 800))) ∧
      toRegsOver m1 regs 365 = some (.pred (scmp .gt .s (shrs (shl x 8) 4) (paramW 800))) ∧
      toRegsOver m1 regs 366 = some (.pred (scmp .gt .s (shrs (shl x 8) 5) (paramW 800))) ∧
      (∀ r ∈ ([337, 7139, 7203, 7148, 7156] : List Nat), toRegsOver m1 regs r = regs r) := by
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [p460_1a, Paths2.path_entry_460]; pcc_mma [h1186, h7201, hS.2.1, h7156]
    · exact startRegs_over hst
    · exact postBcast_over hpb
    · ppo []
    · ppo [coords, sub32, add32, r32]
    · ppo [shl, r32, i32, show min 8 32 = 8 by decide]
    · ppo [scmp, shrs, shl, r32, i32, show min 8 32 = 8 by decide, show min 3 32 = 3 by decide]
    · ppo [scmp, shrs, shl, r32, i32, show min 8 32 = 8 by decide, show min 4 32 = 4 by decide]
    · ppo [scmp, shrs, shl, r32, i32, show min 8 32 = 8 by decide, show min 5 32 = 5 by decide]
    · intro r hr
      exact toRegsOver_of_fresh (List.all_eq_true.mp (by
        simp only [List.map_cons, List.map_nil]; decide) r hr)
  obtain ⟨m1, hex1a, hst1, hpb1, h2503_1, h2505_1, h2506_1, h364, h365, h366, hfr1⟩ := hx1a
  have h7139_1 : toRegsOver m1 regs 7139 = some (.bits 32 (headsW p)) :=
    (hfr1 7139 (by simp)).trans h7139
  have h7156_1 : toRegsOver m1 regs 7156 = some (.bits 32 (paramW 800)) :=
    (hfr1 7156 (by simp)).trans h7156
  have hx1b : ∃ m2, execPath [] L g p460_1b
      ⟨2071, toRegsOver [] (toRegsOver m1 regs), cf, 0, [], none⟩ =
      some ⟨2079, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ ∧
      StartRegs p L g ⟨2079, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ ∧
      PostBcastRegs L g { v with sc := { v.sc with nt := x } }
        ⟨2079, toRegsOver m2 (toRegsOver m1 regs), cf, 0, [], none⟩ ∧
      toRegsOver m2 (toRegsOver m1 regs) 2515 = some (.bits 32
        (min32 (sel (scmp .gt .s (shrs (shl x 8) 3) (paramW 800))
          (sel (scmp .gt .s (shrs (shl x 8) 4) (paramW 800))
            (sel (scmp .gt .s (shrs (shl x 8) 5) (paramW 800))
              (sel (scmp .gt .s (shrs (shl x 8) 6) (paramW 800)) (i32 1) (i32 2))
              (i32 4)) (i32 8)) (i32 16)) (headsW p))) ∧
      toRegsOver m2 (toRegsOver m1 regs) 2516 =
        some (.bits 32 (coords p L g { v.sc with nt := x }).d1) ∧
      (∀ r ∈ ([2503, 2505, 337, 7139, 7203, 7148] : List Nat),
        toRegsOver m2 (toRegsOver m1 regs) r = toRegsOver m1 regs r) := by
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [p460_1b, Paths2.path_entry_460]
      pcc_mma [h2506_1, h7156_1, h364, h365, h366, h7139_1, h2503_1]
    · exact startRegs_over hst1
    · exact postBcast_over hpb1
    · ppo [min32, sel, scmp, shrs, shl, r32, i32, show min 6 32 = 6 by decide]
    · ppo [coords, mul32, min32, sel, scmp, shrs, shl, r32, i32, show min 6 32 = 6 by decide]
    · intro r hr
      exact toRegsOver_of_fresh (List.all_eq_true.mp (by
        simp only [List.map_cons, List.map_nil]; decide) r hr)
  obtain ⟨m2, hex1b, hst2, hpb2, h2515, h2516, hfr2⟩ := hx1b
  refine ⟨toRegsOver m2 (toRegsOver m1 regs), (execPath_append _ _ _ _ hex1a).trans hex1b, hst2,
    hpb2,
    (hfr2 2503 (by simp)).trans h2503_1, (hfr2 2505 (by simp)).trans h2505_1, h2515, h2516,
    fun r hr => (hfr2 r (by simp at hr ⊢; tauto)).trans (hfr1 r (by simp at hr ⊢; tauto))⟩

private theorem tiles_seg2 {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {regs1 : Nat → Option Value} {cf : Option Bool}
    (hst1 : StartRegs p L g ⟨2079, regs1, cf, 0, [], none⟩)
    (hpb1 : PostBcastRegs L g { v with sc := { v.sc with nt := x } } ⟨2079, regs1, cf, 0, [], none⟩)
    (h7139 : regs1 7139 = some (.bits 32 (headsW p)))
    (h2505 : regs1 2505 = some (.bits 32 (coords p L g { v.sc with nt := x }).n1))
    (h2515 : regs1 2515 = some (.bits 32
      (min32 (sel (scmp .gt .s (shrs (shl x 8) 3) (paramW 800))
        (sel (scmp .gt .s (shrs (shl x 8) 4) (paramW 800))
          (sel (scmp .gt .s (shrs (shl x 8) 5) (paramW 800))
            (sel (scmp .gt .s (shrs (shl x 8) 6) (paramW 800)) (i32 1) (i32 2))
            (i32 4)) (i32 8)) (i32 16)) (headsW p))))
    (h2516 : regs1 2516 = some (.bits 32 (coords p L g { v.sc with nt := x }).d1))
    (hok1 : divOk (coords p L g { v.sc with nt := x }).n1
      (coords p L g { v.sc with nt := x }).d1 = true) :
    let c' : SchedD := { v.sc with nt := x }
    ∃ regs2, execPath [] L g (p460_d1 ++ (p460_2a ++ p460_2b))
      ⟨2079, regs1, cf, 0, [], none⟩ = some ⟨2094, regs2, cf, 0, [], none⟩ ∧
      StartRegs p L g ⟨2094, regs2, cf, 0, [], none⟩ ∧
      PostBcastRegs L g { v with sc := c' } ⟨2094, regs2, cf, 0, [], none⟩ ∧
      regs2 2523 = some (.bits 32 (coords p L g c').n2) ∧
      regs2 2527 = some (.bits 32 (coords p L g c').d2) ∧
      (∀ r ∈ ([2503, 337, 7139, 7203, 7148] : List Nat), regs2 r = regs1 r) := by
  let c' : SchedD := { v.sc with nt := x }
  have hd1 : execPath [] L g p460_d1 ⟨2079, regs1, cf, 0, [], none⟩ =
      some ⟨2080, toRegsOver [(2517, .bits 32 (sdiv (coords p L g c').n1 (coords p L g c').d1))]
        regs1, cf, 0, [], none⟩ := by
    dsimp only [p460_d1, Paths2.path_entry_460, List.drop, List.take]
    simp only [execPath, ↓reduceIte, exec_div32_ok h2505 h2516 hok1, Option.bind_some]; rfl
  have hx2a : ∃ m2a, execPath [] L g p460_2a
      ⟨2080, toRegsOver [(2517, .bits 32 (sdiv (coords p L g c').n1 (coords p L g c').d1))] regs1,
        cf, 0, [], none⟩ =
      some ⟨2087, toRegsOver m2a regs1, cf, 0, [], none⟩ ∧
      StartRegs p L g ⟨2087, toRegsOver m2a regs1, cf, 0, [], none⟩ ∧
      PostBcastRegs L g { v with sc := c' } ⟨2087, toRegsOver m2a regs1, cf, 0, [], none⟩ ∧
      toRegsOver m2a regs1 2521 =
        some (.bits 32 (fdiv (coords p L g c').n1 (coords p L g c').d1)) ∧
      (∀ r ∈ ([2503, 2505, 2515, 2516, 337, 7139, 7203, 7148] : List Nat),
        toRegsOver m2a regs1 r = regs1 r) := by
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [p460_2a, Paths2.path_entry_460]; pcc_mma [h2505, h2516]
    · exact startRegs_over hst1
    · exact postBcast_over hpb1
    · ppo [fdiv, add32, sel, scmp, scmpi, mul32, xor32, r32, i32]
    · intro r hr
      exact toRegsOver_of_fresh (List.all_eq_true.mp (by
        simp only [List.map_cons, List.map_nil]; decide) r hr)
  obtain ⟨m2a, hex2a, hst2a, hpb2a, h2521, hfr2a⟩ := hx2a
  have h2505_a : toRegsOver m2a regs1 2505 = some (.bits 32 (coords p L g c').n1) :=
    (hfr2a 2505 (by simp)).trans h2505
  have h2515_a : toRegsOver m2a regs1 2515 = _ := (hfr2a 2515 (by simp)).trans h2515
  have h2516_a : toRegsOver m2a regs1 2516 = some (.bits 32 (coords p L g c').d1) :=
    (hfr2a 2516 (by simp)).trans h2516
  have h7139_a : toRegsOver m2a regs1 7139 = some (.bits 32 (headsW p)) :=
    (hfr2a 7139 (by simp)).trans h7139
  have hx2b : ∃ m2b, execPath [] L g p460_2b
      ⟨2087, toRegsOver [] (toRegsOver m2a regs1), cf, 0, [], none⟩ =
      some ⟨2094, toRegsOver m2b (toRegsOver m2a regs1), cf, 0, [], none⟩ ∧
      StartRegs p L g ⟨2094, toRegsOver m2b (toRegsOver m2a regs1), cf, 0, [], none⟩ ∧
      PostBcastRegs L g { v with sc := c' }
        ⟨2094, toRegsOver m2b (toRegsOver m2a regs1), cf, 0, [], none⟩ ∧
      toRegsOver m2b (toRegsOver m2a regs1) 2523 = some (.bits 32 (coords p L g c').n2) ∧
      toRegsOver m2b (toRegsOver m2a regs1) 2527 = some (.bits 32 (coords p L g c').d2) ∧
      (∀ r ∈ ([2503, 337, 7139, 7203, 7148] : List Nat),
        toRegsOver m2b (toRegsOver m2a regs1) r = toRegsOver m2a regs1 r) := by
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [p460_2b, Paths2.path_entry_460]
      pcc_mma [h2521, h2505_a, h2515_a, h2516_a, h7139_a]
    · exact startRegs_over hst2a
    · exact postBcast_over hpb2a
    · ppo [coords, sub32, mul32, r32]
    · ppo [coords, sel, scmp, add32, sub32, mul32, r32]
    · intro r hr
      exact toRegsOver_of_fresh (List.all_eq_true.mp (by
        simp only [List.map_cons, List.map_nil]; decide) r hr)
  obtain ⟨m2b, hex2b, hst2b, hpb2b, h2523, h2527, hfr2b⟩ := hx2b
  refine ⟨toRegsOver m2b (toRegsOver m2a regs1),
    (execPath_append _ _ _ _ hd1).trans ((execPath_append _ _ _ _ hex2a).trans hex2b),
    hst2b, hpb2b, h2523, h2527,
    fun r hr => (hfr2b r (by simp at hr ⊢; tauto)).trans (hfr2a r (by simp at hr ⊢; tauto))⟩

private theorem tiles_seg3 {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {regs2 : Nat → Option Value} {cf : Option Bool}
    (hst2 : StartRegs p L g ⟨2094, regs2, cf, 0, [], none⟩)
    (hpb2 : PostBcastRegs L g { v with sc := { v.sc with nt := x } } ⟨2094, regs2, cf, 0, [], none⟩)
    (h2503 : regs2 2503 = some (.bits 32 x))
    (h2523 : regs2 2523 = some (.bits 32 (coords p L g { v.sc with nt := x }).n2))
    (h2527 : regs2 2527 = some (.bits 32 (coords p L g { v.sc with nt := x }).d2))
    (h7203 : regs2 7203 = some (.bits 32 (chosen { v.sc with nt := x })))
    (h7148 : regs2 7148 = some (.bits 32 (paramW p.batch)))
    (hok2 : divOk (coords p L g { v.sc with nt := x }).n2
      (coords p L g { v.sc with nt := x }).d2 = true) :
    let c' : SchedD := { v.sc with nt := x }
    ∃ regs3, execPath [] L g (p460_d2 ++ (p460_3a ++ p460_3b))
      ⟨2094, regs2, cf, 0, [], none⟩ = some ⟨2106, regs3, cf, 0, [], none⟩ ∧
      StartRegs p L g ⟨2106, regs3, cf, 0, [], none⟩ ∧
      PostBcastRegs L g { v with sc := c' } ⟨2106, regs3, cf, 0, [], none⟩ ∧
      regs3 781 = some (.pred (scmp .lt .s (chosen c') (paramW p.batch))) ∧
      regs3 7202 = some (.bits 32 (coords p L g c').row) ∧
      (∀ r ∈ ([337, 7139, 7203] : List Nat), regs3 r = regs2 r) := by
  let c' : SchedD := { v.sc with nt := x }
  have hd2 : execPath [] L g p460_d2 ⟨2094, regs2, cf, 0, [], none⟩ =
      some ⟨2095, toRegsOver [(2528, .bits 32 (sdiv (coords p L g c').n2 (coords p L g c').d2))]
        regs2, cf, 0, [], none⟩ := by
    dsimp only [p460_d2, Paths2.path_entry_460, List.drop, List.take]
    simp only [execPath, ↓reduceIte, exec_div32_ok h2523 h2527 hok2, Option.bind_some]; rfl
  have hx3a : ∃ m3a, execPath [] L g p460_3a
      ⟨2095, toRegsOver [(2528, .bits 32 (sdiv (coords p L g c').n2 (coords p L g c').d2))] regs2,
        cf, 0, [], none⟩ =
      some ⟨2101, toRegsOver m3a regs2, cf, 0, [], none⟩ ∧
      StartRegs p L g ⟨2101, toRegsOver m3a regs2, cf, 0, [], none⟩ ∧
      PostBcastRegs L g { v with sc := c' } ⟨2101, toRegsOver m3a regs2, cf, 0, [], none⟩ ∧
      toRegsOver m3a regs2 2528 =
        some (.bits 32 (sdiv (coords p L g c').n2 (coords p L g c').d2)) ∧
      toRegsOver m3a regs2 2531 = some (.bits 32
        (sel (scmp .eq .b (coords p L g c').n2
          (mul32 (coords p L g c').d2 (sdiv (coords p L g c').n2 (coords p L g c').d2)) ||
          scmpi .gt .s (xor32 (coords p L g c').d2 (coords p L g c').n2) (-1))
          (i32 (-1)) (i32 0))) ∧
      (∀ r ∈ ([2503, 337, 7139, 7203, 7148] : List Nat),
        toRegsOver m3a regs2 r = regs2 r) := by
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [p460_3a, Paths2.path_entry_460]; pcc_mma [h2523, h2527]
    · exact startRegs_over hst2
    · exact postBcast_over hpb2
    · ppo []
    · ppo [sel, scmp, scmpi, mul32, xor32, r32, i32]
    · intro r hr
      exact toRegsOver_of_fresh (List.all_eq_true.mp (by
        simp only [List.map_cons, List.map_nil]; decide) r hr)
  obtain ⟨m3a, hex3a, hst3a, hpb3a, h2528_a, h2531_a, hfr3a⟩ := hx3a
  have h2503_a : toRegsOver m3a regs2 2503 = some (.bits 32 x) :=
    (hfr3a 2503 (by simp)).trans h2503
  have h7203_a : toRegsOver m3a regs2 7203 = some (.bits 32 (chosen c')) :=
    (hfr3a 7203 (by simp)).trans h7203
  have h7148_a : toRegsOver m3a regs2 7148 = some (.bits 32 (paramW p.batch)) :=
    (hfr3a 7148 (by simp)).trans h7148
  have hx3b : ∃ m3b, execPath [] L g p460_3b
      ⟨2101, toRegsOver [] (toRegsOver m3a regs2), cf, 0, [], none⟩ =
      some ⟨2106, toRegsOver m3b (toRegsOver m3a regs2), cf, 0, [], none⟩ ∧
      StartRegs p L g ⟨2106, toRegsOver m3b (toRegsOver m3a regs2), cf, 0, [], none⟩ ∧
      PostBcastRegs L g { v with sc := c' }
        ⟨2106, toRegsOver m3b (toRegsOver m3a regs2), cf, 0, [], none⟩ ∧
      toRegsOver m3b (toRegsOver m3a regs2) 781 =
        some (.pred (scmp .lt .s (chosen c') (paramW p.batch))) ∧
      toRegsOver m3b (toRegsOver m3a regs2) 7202 = some (.bits 32 (coords p L g c').row) ∧
      (∀ r ∈ ([337, 7139, 7203] : List Nat),
        toRegsOver m3b (toRegsOver m3a regs2) r = toRegsOver m3a regs2 r) := by
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [p460_3b, Paths2.path_entry_460]
      pcc_mma [h2503_a, h2528_a, h2531_a, h7203_a, h7148_a]
    · exact startRegs_over hst3a
    · exact postBcast_over hpb3a
    · ppo [scmp, r32]
    · ppo [coords, addi, shl, add32, sub32, r32, i32, show min 8 32 = 8 by decide]
    · intro r hr
      exact toRegsOver_of_fresh (List.all_eq_true.mp (by
        simp only [List.map_cons, List.map_nil]; decide) r hr)
  obtain ⟨m3b, hex3b, hst3b, hpb3b, h781, h7202, hfr3b⟩ := hx3b
  refine ⟨toRegsOver m3b (toRegsOver m3a regs2),
    (execPath_append _ _ _ _ hd2).trans ((execPath_append _ _ _ _ hex3a).trans hex3b),
    hst3b, hpb3b, h781, h7202,
    fun r hr => (hfr3b r (by simp at hr ⊢; tauto)).trans (hfr3a r (by simp at hr ⊢; tauto))⟩

private theorem stepAt_tiles_false {p : Params} {L : Launch} {g : Nat} (v : V) :
    SAt (code p L g) ⟨.tiles false, v⟩ := by
  refine ⟨fun _ => ⟨_, Shard2.code_shfl_243, rfl, rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hpb,
    h337, h7139, h1186, -, -, -, h7203, h7201, h7148, h7156⟩ := hat
  simp only at hpc hflt hsub hacc; subst hpc hflt hsub hacc
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_shfl_243)
  obtain ⟨_, _, _, recv, _, he, rfl⟩ := fires_shfl_cont hf
  cases recv with
  | bits bw x =>
    by_cases h32 : bw = 32
    · subst h32
      rw [dstReg_s2 (pc := 1947) (r := 337)] at h337; dsimp only at h337
      rw [dstReg_s2 (pc := 1959) (r := 7139)] at h7139; dsimp only at h7139
      rw [dstReg_s2 (pc := 2047) (r := 1186)] at h1186; dsimp only at h1186
      rw [dstReg_s2 (pc := 2052) (r := 7203)] at h7203; dsimp only at h7203
      rw [dstReg_s2 (pc := 2054) (r := 7201)] at h7201; dsimp only at h7201
      rw [dstReg_s2 (pc := 2060) (r := 7148)] at h7148; dsimp only at h7148
      rw [dstReg_s2 (pc := 2059) (r := 7156)] at h7156; dsimp only at h7156
      let c' : SchedD := { v.sc with nt := x }
      let v' : V := { v with sc := c' }
      obtain ⟨regs1, hex1, hst1, hpb1, h2503_1, h2505_1, h2515_1, h2516_1, hfr1⟩ :=
        tiles_seg1 (x := x) hst hpb h7139 h1186 h7201 h7156
      by_cases hok1 : divOk (coords p L g c').n1 (coords p L g c').d1 = true
      · obtain ⟨regs2, hex2, hst2, hpb2, h2523_2, h2527_2, hfr2⟩ :=
          tiles_seg2 hst1 hpb1 ((hfr1 7139 (by simp)).trans h7139) h2505_1 h2515_1 h2516_1 hok1
        by_cases hok2 : divOk (coords p L g c').n2 (coords p L g c').d2 = true
        · have h7203_2 : regs2 7203 = some (.bits 32 (chosen c')) :=
            (hfr2 7203 (by simp)).trans ((hfr1 7203 (by simp)).trans h7203)
          have h7148_2 : regs2 7148 = some (.bits 32 (paramW p.batch)) :=
            (hfr2 7148 (by simp)).trans ((hfr1 7148 (by simp)).trans h7148)
          obtain ⟨regs3, hex3, hst3, hpb3, h781_3, h7202_3, hfr3⟩ :=
            tiles_seg3 hst2 hpb2 ((hfr2 2503 (by simp)).trans h2503_1) h2523_2 h2527_2
              h7203_2 h7148_2 hok2
          have hex460 : execPath [] L g Paths2.path_entry_460
              ⟨2062, toRegsOver [(2503, .bits 32 x)] regs, cf, 0, [], none⟩ =
              some ⟨2106, regs3, cf, 0, [], none⟩ := by
            rw [p460_split, ← List.append_assoc]
            refine (execPath_append _ _ _ _ hex1).trans ?_
            rw [← List.append_assoc, ← List.append_assoc]
            exact (execPath_append _ _ _ _ (by simpa only [List.append_assoc] using hex2)).trans
              hex3
          have hS3 := startRegs_val hst3; dsimp only at hS3
          have hregs3 : (⟨2106, regs3, cf, 0, [], none⟩ : TState) =
              ⟨2106, toRegsOver [] regs3, cf, 0, [], none⟩ := rfl
          by_cases hlt : scmp .lt .s (chosen c') (paramW p.batch) = true
          · refine mkStep (d' := ⟨.q0, v'⟩)
              (by simp [succ, he, afterTiles, c', v', hok1, hok2, hlt])
              (appT (appT Paths2.path_entry_460_ok Paths2.path_entry_461_ok)
                Paths2.path_entry_462_ok)
              (by decide) ?_
            rw [nxs rfl]
            simp only [Site.pc, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, List.append_assoc]
            rw [execPath_append _ _ _ _ hex460, hregs3]
            have h337_3 : regs3 337 = some (.pred (skipFirst p L g)) :=
              (hfr3 337 (by simp)).trans ((hfr2 337 (by simp)).trans
                ((hfr1 337 (by simp)).trans h337))
            have h7139_3 : regs3 7139 = some (.bits 32 (headsW p)) :=
              (hfr3 7139 (by simp)).trans ((hfr2 7139 (by simp)).trans
                ((hfr1 7139 (by simp)).trans h7139))
            have h7203_3 : regs3 7203 = some (.bits 32 (chosen c')) :=
              (hfr3 7203 (by simp)).trans h7203_2
            have h781_t : regs3 781 = some (.pred true) := by simpa only [c', hlt] using h781_3
            apply Exists.intro; constructor
            · dsimp only [Paths2.path_entry_461, Paths2.path_entry_462, List.cons_append,
                List.nil_append]
              pcc_mma [hS3.2.2.2.1, h781_t, b32, h7203_3, hS3.2.2.2.2.2.1, b64]
            · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst3, postBcast_over hpb3,
                ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [dstReg_s2 (pc := 1947) (r := 337)]; pf [h337_3]
              · rw [dstReg_s2 (pc := 1959) (r := 7139)]; pf [h7139_3]
              · rw [dstReg_s2 (pc := 2109) (r := 1188)]; ppo [sbi, b32, addi, sbW, r32, i32]
              · rw [dstReg_s2 (pc := 2106) (r := 2562)]; ppo [sbi, b32, addi, sbW, r32, i32]
              · rw [dstReg_s2 (pc := 2105) (r := 7202)]; pf [h7202_3]
              · rw [dstReg_s2 (pc := 2110) (r := 7880)]; ppo [wideS, r32, i32]
              · rw [dstReg_s2 (pc := 2111) (r := 7881)]; ppo [addrS, b64, r32, i32]
          · have hltf : scmp .lt .s (chosen c') (paramW p.batch) = false :=
              Bool.eq_false_iff.mpr hlt
            refine mkStep (d' := ⟨.relinq false, v'⟩)
              (by simp [succ, he, afterTiles, c', v', hok1, hok2, hltf])
              (appT Paths2.path_entry_460_ok Paths2.path_entry_461_ok) (by decide) ?_
            rw [nxs rfl]; simp only [Site.pc, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd]
            rw [execPath_append _ _ _ _ hex460, hregs3]
            have h781_f : regs3 781 = some (.pred false) := by simpa only [c', hltf] using h781_3
            apply Exists.intro; constructor
            · dsimp only [Paths2.path_entry_461]
              pcc_mma [hS3.2.2.2.1, h781_f, b32]
            · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst3, ?_⟩
              have hta := hpb3.1; dsimp only [SiteRegs, scAt]
              rw [dstReg_s1 (pc := 1911) (r := 1179)] at hta ⊢; pf [hta]
        · have hbad2 : divOk (coords p L g c').n2 (coords p L g c').d2 = false :=
            Bool.eq_false_iff.mpr hok2
          refine mkDead (by simp [succ, he, afterTiles, c', hok1, hbad2]) ?_
          have hcore2 : corePath (p460_1a ++ (p460_1b ++ (p460_d1 ++ (p460_2a ++ p460_2b)))) =
              true := by decide
          have hex12 : execPath [] L g (p460_1a ++ (p460_1b ++ (p460_d1 ++ (p460_2a ++ p460_2b))))
              (PTX.next (setReg ⟨2061, regs, cf, 0, [], none⟩ 2503 (.bits 32 x))) =
              some ⟨2094, regs2, cf, 0, [], none⟩ := by
            rw [nxs rfl]; dsimp only [Site.pc]; rw [← List.append_assoc]
            exact (execPath_append _ _ _ _ hex1).trans hex2
          exact ubEnd_of_path p460_pre2_tbl hcore2 hex12
            (exec_div32_ub (by decide) code_div2 h2523_2 h2527_2 hbad2)
      · have hbad1 : divOk (coords p L g c').n1 (coords p L g c').d1 = false :=
          Bool.eq_false_iff.mpr hok1
        refine mkDead (by simp [succ, he, afterTiles, c', hbad1]) ?_
        have hcore1 : corePath (p460_1a ++ p460_1b) = true := by decide
        exact ubEnd_of_path p460_pre1_tbl hcore1
          (by rw [nxs rfl]; dsimp only [Site.pc]; exact hex1)
          (exec_div32_ub (by decide) code_div1 h2505_1 h2516_1 hbad1)
    · exact mkStop (by simp [succ, he, h32])
  | _ => exact mkStop (by simp [succ, he])

/-- (strict) **Main step theorem (`code.StepAt`)** for all 174 sites of the MMA warp. -/
private theorem stepAtS {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : D) : SAt (code p L g) d := by
  obtain ⟨site, v⟩ := d
  cases site with
  | bar1 => exact stepAt_early ⟨.bar1, v⟩ (.inl rfl)
  | ldAlloc => exact stepAt_early ⟨.ldAlloc, v⟩ (.inr rfl)
  | bcast => exact stepAt_bcast hp v
  | word k =>
    cases k with
    | first => exact stepAt_word_first v
    | loop => exact stepAt_word_loop v
    | second => exact stepAt_word_second v
    | loop2 => exact stepAt_word_loop2 v
  | down k =>
    cases k with
    | first => exact stepAt_down_first hp v
    | loop => exact stepAt_down_loop v
    | second => exact stepAt_down_second v
    | loop2 => exact stepAt_down_loop2 v
  | up k j =>
    cases k with
    | first => exact stepAt_up_first j v
    | loop => exact stepAt_up_loop j v
    | second => exact stepAt_up_second j v
    | loop2 => exact stepAt_up_loop2 j v
  | total k =>
    cases k with
    | first => exact stepAt_total_first hp hg v
    | loop => exact stepAt_total_loop hp hg v
    | second => exact stepAt_total_second hp hg v
    | loop2 => exact stepAt_total_loop2 hp hg v
  | vote late => exact stepAt_vote hp late v
  | pre late => exact stepAt_pre hp late v
  | tiles late =>
    cases late with
    | false => exact stepAt_tiles_false v
    | true => exact stepAt_tiles_true v
  | q0 => exact stepAt_req ⟨.q0, v⟩ (.inl rfl)
  | q1 => exact stepAt_req ⟨.q1, v⟩ (.inr rfl)
  | uk => exact stepAt_uk v
  | wt k => exact stepAt_wt k v
  | sh k => exact stepAt_sh k v
  | eq b => exact stepAt_eq b v
  | qk b j => exact stepAt_qk b j v
  | ep b => exact stepAt_ep b v
  | pv b j => exact stepAt_pv b j v
  | mw b ld => exact stepAt_mw b ld v
  | ce c => exact stepAt_ce hp c v
  | cm c => exact stepAt_cm hp c v
  | relinq l => exact stepAt_end hp ⟨.relinq l, v⟩ (.inl ⟨l, rfl⟩)
  | bar2 l => exact stepAt_end hp ⟨.bar2 l, v⟩ (.inr (.inl ⟨l, rfl⟩))
  | dealloc l => exact stepAt_end hp ⟨.dealloc l, v⟩ (.inr (.inr (.inl ⟨l, rfl⟩)))
  | exit l => exact stepAt_end hp ⟨.exit l, v⟩ (.inr (.inr (.inr ⟨l, rfl⟩)))

/-- **Main step theorem (`code.StepAt`)** for all 174 sites of the MMA warp. -/
theorem stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : D) : (code p L g).StepAt d :=
  (stepAtS hp hg d).stepAt

/-- **Complete MMA warp step theorem (`M.StepAt`)**, gluing `S` and `code` via
`SiteMachine.branch_steps`. -/
theorem stepAt_M {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : (M p L g).D) : (M p L g).StepAt d :=
  SiteMachine.branch_steps (fun d hx => stepAt_S hp d hx) (fun _ d => stepAt hp hg d) handoff d

/-- **The MMA warp's steps are strict** at every state that is not the start machine's exit. -/
theorem stepFor_M {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : (M p L g).D) (e : Event) : (M p L g).StepFor d e := by
  rcases d with d | ⟨i, d⟩
  · have h : (M p L g).StepFor (.inl d) e := fun {_ _} =>
      SiteMachine.branch_inl_stepFor (fun hx => (stepAtS_S hp d hx).stepFor e) handoff
    exact @h
  · have h : (M p L g).StepFor (.inr ⟨i, d⟩) e := fun {_ _} =>
      SiteMachine.branch_inr_stepFor (P := S p L g) (R := fun _ : Unit => code p L g)
        (exit := Start.exit) (i := i) ((stepAtS hp hg d).stepFor e)
    exact @h

/-! ## 15. No undefined behaviour at the MMA warp's aligned sites -/

private theorem nu_smLoc_al {L : Launch} {g : Nat} {x : BitVec 64} {off : Int}
    (hx : x.toNat % 8 = 0) (ho : off % 8 = 0) : (smLoc L g x off).addr % 8 = 0 := by
  simp only [smLoc, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

private theorem nu_sbW_al {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    (sbW L).toNat % 8 = 0 := by
  have h := hp.shared
  simp only [sbW, BitVec.toNat_ofNat]
  omega

private theorem nu_addi_al {x : BitVec 64} {n : Int} (hx : x.toNat % 8 = 0) (hn : n % 8 = 0) :
    (addi x n).toNat % 8 = 0 := by
  simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

private theorem nu_slotAddr_al {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m)
    (s : BitVec 64) : (slotAddr L s).toNat % 8 = 0 := by
  have h0 := nu_sbW_al hp
  have h3 : (BitVec.ofInt 64 3).toNat = 3 := rfl
  simp only [slotAddr, add32, shl, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    h3] at h0 ⊢
  simp only [Nat.reduceMod, Nat.reducePow, ge_iff_le, Nat.reduceLeDiff, ↓reduceIte,
    BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- A wait on an 8-aligned barrier is no undefined behaviour. -/
private theorem nu_wait {L : Launch} {g pc p base par : Nat} {off : Int} {acq : Bool}
    {sc : MbarScope} {t : TState} {e : Event} {o : Option TState} {x q : BitVec 64}
    (hA : Assumptions.all.any (·.clusterScopeMbar t.pc) = false)
    (hb : t.regs base = some (.bits 32 x)) (hq : t.regs par = some (.bits 32 q))
    (hal : (smLoc L g x off).addr % 8 = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarWait p base off (.reg par) acq sc))
      e o) :
    ∀ f, e.kind ≠ .ub f := by
  simp only [eventTmpl, widenMbarScope, hA, Bool.false_eq_true, ↓reduceIte, tmaTmpl, mbarLoc,
    effAddr, sharedEffAddr, readReg, hb, hq, readBits, bind, Except.bind, pure, Except.pure,
    ofExec] at hf
  split_ifs at hf with hal'
  · obtain ⟨ok, h, -⟩ := hf
    intro f hk
    rw [h] at hk
    cases hk
  · exact absurd hal hal'

/-- An election with the full member mask is no undefined behaviour. -/
private theorem nu_elect {L : Launch} {g pc : Nat} {dst : Option Nat} {pr : Nat}
    {t : TState} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.elect, none, [dst, some pr], [], some (.imm (-1))⟩)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  simp only [eventTmpl, warpTmpl, WarpInstr.rule, electTmpl, hm] at hf
  split_ifs at hf with hmem
  · simp only [Fires] at hf
    obtain ⟨inst, ld, h, -⟩ := hf
    intro f hk
    rw [h] at hk
    cases hk
  · exfalso
    apply hmem
    have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    refine ⟨hl, ?_⟩
    rw [BitVec.toNat_ofNat, show (2 ^ 32 - 1) % 2 ^ 64 = 2 ^ 32 - 1 by norm_num,
      Nat.testBit_two_pow_sub_one]
    simpa using hl

/-- A 32-bit global load from a 4-aligned address is no undefined behaviour. -/
private theorem nu_load {L : Launch} {g pc dst base : Nat} {off : Int}
    {t : TState} {e : Event} {o : Option TState} {x : BitVec 64}
    (hsub : t.sub = 0) (hb : t.regs base = some (.bits 64 x))
    (hal : (truncBits 64 x + BitVec.ofInt 64 off).toNat % 4 = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem ⟨.load, some .global, .weak, none,
      .int .b 32, 1, .same, false, false, ⟨none, none, none, none, none⟩,
      ⟨.reg base 64, off⟩, [some dst], [], false⟩)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  change Fires pc (loadTmpl Assumptions.all L g t .global false 32 [dst] base off) e o at hf
  simp only [loadTmpl, effAddr, readBits, readReg, hb, elemAcc, hsub,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    List.length_cons, List.length_nil, Loc.at, Nat.mul_zero, Nat.add_zero,
    Nat.reduceDiv, Nat.zero_add, Nat.mul_one, show (4 = 0) = False from by decide,
    false_or] at hf
  split_ifs at hf with hmis
  · exact absurd hal hmis
  · simp only [Fires] at hf
    obtain ⟨bs, -, h, -⟩ := hf
    intro f hk
    rw [h] at hk
    cases hk


/-- A one-CTA commit of a thread of the launch to a barrier of its CTA resolves. -/
private theorem nu_resolves {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (addr : Nat) :
    TcCommit.resolve L .one (g / L.block) ⟨.shared, g / L.block, addr⟩
      (BitVec.ofNat 16 (2 ^ L.rankOfCta (g / L.block))) ≠ none := by
  have hBlock : 0 < L.block := by rw [hp.block]; decide
  have hCta := (Nat.div_lt_iff_lt_mul hBlock).2 (show g < L.grid * L.block from hg)
  have hOne := hp.cluster.2.2
  simp [TcCommit.resolve, hp.launch.1, hCta, Launch.oneDim_rankOfCta hOne,
    Launch.oneDim_clusterOfCta hOne, Launch.oneDim_clusterSizeOf hOne, hp.cluster.1, Nat.mod_one]

/-- A commit of a thread of the launch to an 8-aligned barrier is no undefined behaviour. -/
private theorem nu_commit {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {pc base : Nat} {off : Int} {t : TState} {e : Event}
    {o : Option TState} {x : BitVec 64} (hb : t.regs base = some (.bits 32 x))
    (hal : (smLoc L g x off).addr % 8 = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcCommit .one base off none)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  simp only [eventTmpl, tcCommitTmpl, ofExec, bind, Except.bind, pure, Except.pure, hg,
    ↓reduceIte, mbarClusterLoc, sharedEffAddr, readBits, readReg, hb] at hf
  split_ifs at hf with hal'
  · cases hr : TcCommit.resolve L .one (g / L.block)
        ⟨.shared, g / L.block, (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat⟩
        (BitVec.ofNat 16 (2 ^ L.rankOfCta (g / L.block))) with
    | none => exact absurd hr (nu_resolves hp hg _)
    | some s =>
      simp only [hr, Fires] at hf
      intro f hk
      rw [hf.1] at hk
      cases hk
  · exact absurd hal hal'

private theorem nu_addrU_al {base : Nat} (hb : base % 4 = 0) (i : BitVec 64) :
    (truncBits 64 (vbits (addrU base i)) + BitVec.ofInt 64 0).toNat % 4 = 0 := by
  have h4 : (i32 4).toNat = 4 := rfl
  simp only [vbits, h4]
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

private theorem nu_mul4 (z : Int) : ((z * 4) % 2 ^ 64).toNat % 4 = 0 := by
  have h1 : 0 ≤ (z * 4) % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have h2 : ((((z * 4) % 2 ^ 64).toNat : Nat) : Int) = (z * 4) % 2 ^ 64 := Int.toNat_of_nonneg h1
  omega

private theorem nu_addrS_al {base : Nat} (hb : base % 4 = 0) (i : BitVec 64) {off : Int}
    (ho : off % 4 = 0) :
    (truncBits 64 (vbits (addrS base i)) + BitVec.ofInt 64 off).toNat % 4 = 0 := by
  have h4 : toSigned 32 (i32 4) = 4 := by decide
  have hm := nu_mul4 (toSigned 32 (r32 i))
  have ho' : 0 ≤ off % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have ho2 : (((off % 2 ^ 64).toNat : Nat) : Int) = off % 2 ^ 64 := Int.toNat_of_nonneg ho'
  simp only [vbits, h4]
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt] at hm ⊢
  omega

/-- A wait on a barrier whose word and offset are multiples of 8. -/
private theorem nu_wait8 {L : Launch} {g pc p base par : Nat} {off : Int} {acq : Bool}
    {sc : MbarScope} {t : TState} {e : Event} {o : Option TState} {x q : BitVec 64}
    (hA : Assumptions.all.any (·.clusterScopeMbar t.pc) = false)
    (hb : t.regs base = some (.bits 32 x)) (hq : t.regs par = some (.bits 32 q))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarWait p base off (.reg par) acq sc))
      e o) (hx : x.toNat % 8 = 0) (ho : off % 8 = 0) :
    ∀ f, e.kind ≠ .ub f :=
  nu_wait hA hb hq (nu_smLoc_al hx ho) hf

/-- A commit to a barrier whose word and offset are multiples of 8. -/
private theorem nu_commit8 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {pc base : Nat} {off : Int} {t : TState} {e : Event}
    {o : Option TState} {x : BitVec 64} (hb : t.regs base = some (.bits 32 x))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcCommit .one base off none)) e o)
    (hx : x.toNat % 8 = 0) (ho : off % 8 = 0) : ∀ f, e.kind ≠ .ub f :=
  nu_commit hp hg hb (nu_smLoc_al hx ho) hf

set_option hygiene false in
/-- An 8-aligned barrier word of the MMA warp's tables (`h0`: the shared base's, `hp`). -/
local macro "nu_al8" : tactic => `(tactic| first
  | with_reducible exact h0
  | with_reducible exact nu_addi_al h0 (by decide)
  | with_reducible exact nu_slotAddr_al hp _
  | with_reducible exact nu_addi_al (nu_slotAddr_al hp _) (by decide)
  | (simp only [BitVec.toNat_ofNat]; omega))

private theorem nu_reads {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : (∃ k, d.site = .word k) ∨ d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk) :
    ∀ f, e.kind ≠ .ub f := by
  obtain ⟨-, -, hsub, -, -, hreg⟩ := hat
  have hcq : p.cuQBase % 4 = 0 := hp.alignment.2.2.2.2.2.2.2.2.1
  have huk : p.usedKBase % 4 = 0 := hp.alignment.2.2.2.2.2.2.2.2.2.1
  obtain ⟨site, v⟩ := d
  dsimp only at hs
  rcases hs with ⟨k, rfl⟩ | rfl | rfl | rfl
  · cases k with
    | first =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_35)
      have ha := hreg.2.2; rw [dstReg_s2 (pc := 1939) (r := 7877)] at ha
      exact nu_load hsub ha (nu_addrU_al hcq _) hf
    | loop =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_36)
      have ha := hreg.2.2.2.2.2.2.2.2; rw [dstReg_s2 (pc := 1998) (r := 7879)] at ha
      exact nu_load hsub ha (nu_addrS_al hcq _ (by decide)) hf
    | second =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_40)
      have ha := hreg.2.2.2.2; rw [dstReg_s2 (pc := 2652) (r := 7884)] at ha
      exact nu_load hsub ha (nu_addrU_al hcq _) hf
    | loop2 =>
      obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_41)
      have ha := hreg.2.2.2.2.2.2.2.2; rw [dstReg_s2 (pc := 2706) (r := 7886)] at ha
      exact nu_load hsub ha (nu_addrS_al hcq _ (by decide)) hf
  · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_37)
    have ha := hreg.2.2.2.2.2.2.2; rw [dstReg_s2 (pc := 2111) (r := 7881)] at ha
    exact nu_load hsub ha (nu_addrS_al hcq _ (by decide)) hf
  · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_38)
    have ha := hreg.2.2.2.2.2.2.2.1; rw [dstReg_s2 (pc := 2111) (r := 7881)] at ha
    exact nu_load hsub ha (nu_addrS_al hcq _ (by decide)) hf
  · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_load_39)
    have ha := hreg.2.2.2.2.2.2.2; rw [dstReg_s2 (pc := 2115) (r := 7882)] at ha
    exact nu_load hsub ha (nu_addrS_al huk _ (by decide)) hf

private theorem nu_waits {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : (∃ k, d.site = .wt k) ∨ (∃ b ld, d.site = .mw b ld)) :
    ∀ f, e.kind ≠ .ub f := by
  obtain ⟨hpc, hflt, hsub, hacc, hst, hreg⟩ := hat
  have hS := startRegs_val hst
  have h0 := nu_sbW_al hp
  have hsh := hp.shared
  obtain ⟨site, v⟩ := d
  dsimp only at hs
  rcases hs with ⟨k, rfl⟩ | ⟨b, ld, rfl⟩
  · have hcode := unroll_code wtSiteSpec_ok (List.mem_finRange k) (List.mem_singleton.mpr rfl)
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    have hsl := nu_slotAddr_al hp
    fin_cases k <;> dsimp only [wtAddr, wtPar, Fin.reduceFinMk] at hf ⊢
    · exact nu_wait8 (no_cluster_mbar _) hS.2.2.2.1
        (by rw [← dstReg_s2 (pc := 2140) (r := 2536)]; exact hreg.2.2) hf (by nu_al8)
        (by decide)
    · exact nu_wait8 (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2144) (r := 2537)]; exact hreg.2.2.2)
        (by rw [← dstReg_s2 (pc := 2140) (r := 2536)]; exact hreg.2.2.1) hf (by nu_al8)
        (by decide)
    · exact nu_wait8 (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2106) (r := 2562)]; exact hreg.2.1.2.2.2.2)
        (by rw [← dstReg_s2 (pc := 2209) (r := 2563)]; exact hreg.2.2.2.2) hf (by nu_al8)
        (by decide)
    · exact nu_wait8 (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2293) (r := 2568)]; exact hreg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2283) (r := 7208)]; exact hreg.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hf
        (by nu_al8) (by decide)
    · exact nu_wait8 (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2275) (r := 2610)]; exact hreg.2.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.2.2.2.2.2.2.2.2.2.1) hf
        (by nu_al8) (by decide)
    · exact nu_wait8 (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2351) (r := 2571)]; exact hreg.2.2.2.2.2.2)
        (by rw [← dstReg_s2 (pc := 2348) (r := 2572)]; exact hreg.2.2.2.2.1) hf (by nu_al8)
        (by decide)
    · exact nu_wait8 (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2277) (r := 2615)]; exact hreg.2.1.2.2.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.1.2.2.2.2.2.2.2.2.2.1) hf
        (by nu_al8) (by decide)
    · exact nu_wait8 (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2544) (r := 2609)]; exact hreg.2.2.2)
        (by rw [← dstReg_s2 (pc := 2283) (r := 7208)]; exact hreg.2.1.2.2.2.2.2.2.2.2.2) hf
        (by nu_al8) (by decide)
    · exact nu_wait8 (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2275) (r := 2610)]; exact hreg.2.1.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.1.2.2.2.2.2.2.1) hf
        (by nu_al8) (by decide)
    · exact nu_wait8 (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2277) (r := 2615)]; exact hreg.2.1.2.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.1.2.2.2.2.2.2.1) hf
        (by nu_al8) (by decide)
  · have hcode := unroll_code mwSiteSpec_ok (List.mem_finRange b) (List.mem_singleton.mpr rfl)
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    fin_cases b <;> dsimp only [mwAddr, Fin.reduceFinMk] at hf ⊢
    · exact nu_wait8 (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2276) (r := 2614)]; exact hreg.2.1.2.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.1.2.2.2.2.2.2.2.2.2.1) hf
        (by nu_al8) (by decide)
    · exact nu_wait8 (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2278) (r := 2618)]; exact hreg.2.1.2.2.2.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.1.2.2.2.2.2.2.2.2.2.1) hf
        (by nu_al8) (by decide)
    · exact nu_wait8 (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2276) (r := 2614)]; exact hreg.2.1.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.1.2.2.2.2.2.2.1) hf
        (by nu_al8) (by decide)
    · exact nu_wait8 (no_cluster_mbar _)
        (by rw [← dstReg_s2 (pc := 2278) (r := 2618)]; exact hreg.2.1.2.2.2.2.2.1)
        (by rw [← dstReg_s2 (pc := 2281) (r := 7205)]; exact hreg.2.1.2.2.2.2.2.2.1) hf
        (by nu_al8) (by decide)

private theorem nu_commits {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) (hg : g < L.threads)
    (hs : ∃ c, d.site = .cm c) : ∀ f, e.kind ≠ .ub f := by
  obtain ⟨hpc, hflt, hsub, hacc, hst, hreg⟩ := hat
  have hS := startRegs_val hst
  have h0 := nu_sbW_al hp
  have hsh := hp.shared
  obtain ⟨site, v⟩ := d
  dsimp only at hs
  obtain ⟨c, rfl⟩ := hs
  have hcode := unroll_code cmSiteSpec_ok (List.mem_finRange c) (List.mem_singleton.mpr rfl)
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hsl := nu_slotAddr_al hp
  fin_cases c <;> dsimp only [cmAddr, cmOff, Fin.reduceFinMk] at hf ⊢
  · exact nu_commit8 hp hg
      (by rw [← dstReg_s2 (pc := 2109) (r := 1188)]; exact hreg.2.1.2.2.1) hf (by nu_al8)
      (by decide)
  · exact nu_commit8 hp hg hS.2.2.2.1 hf (by nu_al8) (by decide)
  · exact nu_commit8 hp hg hS.2.2.2.1 hf (by nu_al8) (by decide)
  · exact nu_commit8 hp hg
      (by rw [← dstReg_s2 (pc := 2109) (r := 1188)]; exact hreg.2.1.2.2.1) hf (by nu_al8)
      (by decide)
  · exact nu_commit8 hp hg
      (by rw [← dstReg_s2 (pc := 2292) (r :=
        1191)]; exact hreg.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hf (by nu_al8) (by decide)
  · exact nu_commit8 hp hg
      (by rw [← dstReg_s2 (pc := 2285) (r := 1190)]; exact hreg.2.1.2.2.2.2.2.2.2.1) hf
      (by nu_al8) (by decide)
  · exact nu_commit8 hp hg
      (by rw [← dstReg_s2 (pc := 2350) (r := 1193)]; exact hreg.2.2.2.2) hf (by nu_al8)
      (by decide)
  · exact nu_commit8 hp hg hS.2.2.2.1 hf (by nu_al8) (by decide)
  · exact nu_commit8 hp hg hS.2.2.2.1 hf (by nu_al8) (by decide)
  · exact nu_commit8 hp hg
      (by rw [← dstReg_s2 (pc := 2543) (r := 1194)]; exact hreg.2.2) hf (by nu_al8)
      (by decide)
  · exact nu_commit8 hp hg hS.2.2.2.2.1 hf (by nu_al8) (by decide)
  · exact nu_commit8 hp hg hS.2.2.2.1 hf (by nu_al8) (by decide)

private theorem nu_elects {L : Launch} {g : Nat}
    {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : (∃ b, d.site = .eq b) ∨ (∃ b, d.site = .ep b) ∨ (∃ c, d.site = .ce c)) :
    ∀ f, e.kind ≠ .ub f := by
  obtain ⟨site, v⟩ := d
  dsimp only at hs
  rcases hs with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨c, rfl⟩
  · have hcode := unroll_code eqSiteSpec_ok (List.mem_finRange b) (List.mem_singleton.mpr rfl)
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    exact nu_elect hf
  · have hcode := unroll_code epSiteSpec_ok (List.mem_finRange b) (List.mem_singleton.mpr rfl)
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    exact nu_elect hf
  · have hcode := unroll_code ceSiteSpec_ok (List.mem_finRange c) (List.mem_singleton.mpr rfl)
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    exact nu_elect hf


/-- **The aligned sites of the MMA warp fire no undefined behaviour**: its scheduler and request
reads (4-aligned words of the launch's cu_q and used-K arrays), its polls and commits (8-aligned
barriers of its CTA, which a one-CTA commit resolves) and its elections (full member mask). -/
theorem site_noUb_al {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : (∃ k, d.site = .word k) ∨ d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk ∨
      (∃ k, d.site = .wt k) ∨ (∃ b ld, d.site = .mw b ld) ∨ (∃ c, d.site = .cm c) ∨
      (∃ b, d.site = .eq b) ∨ (∃ b, d.site = .ep b) ∨ (∃ c, d.site = .ce c)) :
    ∀ f, e.kind ≠ .ub f := by
  rcases hs with h | h | h | h | h | h | h | h | h | h
  · exact nu_reads hp hat hc hf (.inl h)
  · exact nu_reads hp hat hc hf (.inr (.inl h))
  · exact nu_reads hp hat hc hf (.inr (.inr (.inl h)))
  · exact nu_reads hp hat hc hf (.inr (.inr (.inr h)))
  · exact nu_waits hp hat hc hf (.inl h)
  · exact nu_waits hp hat hc hf (.inr h)
  · exact nu_commits hp hat hc hf hg h
  · exact nu_elects hc hf (.inl h)
  · exact nu_elects hc hf (.inr (.inl h))
  · exact nu_elects hc hf (.inr (.inr h))

/-- **The deallocation fires no undefined behaviour** when the allocation word the lane read is
a 32-bit word. -/
theorem dealloc_noUb {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) {l : Bool}
    (hs : d.site = .dealloc l) (hta : ∃ x, d.v.ta = .bits 32 x) :
    ∀ f, e.kind ≠ .ub f := by
  have hblk32 : L.block % 32 = 0 := by rw [hp.block]
  obtain ⟨-, -, -, -, -, hreg⟩ := hat
  obtain ⟨site, v⟩ := d
  dsimp only at hs hta
  subst hs
  obtain ⟨hta', h512⟩ := hreg
  rw [dstReg_s1 (pc := 1911) (r := 1179)] at hta'
  rw [dstReg_s2 (pc := 2765) (r := 2682)] at h512
  obtain ⟨x, hx⟩ := hta
  rw [hx] at hta'
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_tc_14)
  have ha : readBits L g t 32 (.reg 1179) = .ok (truncBits 32 x) := by
    simp [readBits, readReg, hta', bind, Except.bind, pure, Except.pure]
  have hn : readBits L g t 32 (.reg 2682) = .ok (i32 512) := by
    simp [readBits, readReg, h512, w32, i32, truncBits, bind, Except.bind, pure, Except.pure]
  obtain ⟨he, -⟩ := site_tc_dealloc hc Shard2.code_tc_14 hblk32 ha hn (by decide) hf
  intro f hk
  rw [he] at hk
  cases hk

end
end PTX.Kernels.TmlFa4Fwd.Proof.Mma
