-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Kernels.TmlFa4Fwd.Proof.Cert.Paths5

import Kernels.TmlFa4Fwd.Proof.Cert.Paths3

public import Kernels.TmlFa4Fwd.Proof.Ref.Loader
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
public import Kernels.TmlFa4Fwd.Data.Shard0Code
import Kernels.TmlFa4Fwd.Proof.Cert.Paths0
import Kernels.TmlFa4Fwd.Proof.Cert.Shard1
public import Kernels.TmlFa4Fwd.Data.Shard1Code
import Kernels.TmlFa4Fwd.Proof.Cert.Paths1
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Domain.LocalMem
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.Step.Combinators
import Tactics.PccClose
import Mathlib.Tactic.FinCases
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.UnrollCheck
public import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5Base

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (Scan)
open Cert
noncomputable section
set_option maxRecDepth 4096
local macro "sA_ep_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply sA_execPath_ite_true; on_goal 1 =>
               (simp_all [sA_mod32_mod64, sA_trunc32_idem, sA_toSigned32_mod, sA_toSigned32_trunc,
                  ge_iff_le, sA_natCast_ne, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))
           | (apply sA_execPath_ite_false; on_goal 1 =>
               (simp_all [sA_mod32_mod64, sA_trunc32_idem, sA_toSigned32_mod, sA_toSigned32_trunc,
                  ge_iff_le, sA_natCast_ne, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))))
      | (apply sA_execPath_cons_selp
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil,
             Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
             Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (try simp only [PTX.V5.Tactics.reduceInsReg]))
      | (apply sA_execPath_cons_ldparam
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 => rfl)
         (on_goal 1 => rfl)
         (on_goal 1 => rfl)
         (on_goal 1 => rfl)
         (on_goal 1 => rfl)
         (on_goal 1 => first | assumption | (simp only [$ts,*]; done))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

local macro "sA_ep" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try simp only [Site.pc,
      Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMul] at *
    try simp only [skipFirst, skipLoop, reqOf, batchOf, scmp, scmpi, PTX.compare, addi, add32,
      laneW, paramW, ctaW, headsW, r32, i32, b32, w32, pcc_arith, BitVec.toNat_ofNat,
      Nat.mod_mod, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast] at *
    try rw [execPath_core_eq (by decide +kernel)]
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat sA_ep_step [$ts,*])
    try rfl))


local macro "sA_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    (repeat sA_ep_step [$ts,*])
    try rfl))

/-- Close the `SiteRegs` residue of a scan postcondition. -/
local macro "sA_post" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    pcc_post [pcc_arith, Nat.mod_mod, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Int.reduceSub,
      sA_not_le_32_24, sA_not_ge_24_32, sA_min_31_32, sA_min_8_32, sA_min_beq_max,
      sA_trunc32_idem, Nat.cast_inj, Int.ofNat_inj, sA_natCast_ne, Int.ofNat_lt,
      Int.ofNat_le, Bool.false_eq_true, ↓reduceIte,
      b32, b64, w32, ctaW, laneW, paramW, headsW, addrU, addrS,
      r32, i32, add32, addi, sub32, mul32, mad32, min32, shrs, shru, shl, andi, xor32,
      not32, popc, scmp, scmpi, sel, ps1, psk, prefixOf, prefixD, partialAt,
      tilesOf, skipFirst, reqOf, skipLoop, tlOf, batchOf, chosen, votePred, $ts,*]
    all_goals (first
      | rfl
      | (simp_all [Option.some.injEq, Value.pred.injEq, skipFirst, skipLoop, scmp, scmpi,
           PTX.compare, laneW, paramW, ctaW, headsW, addi, reqOf, batchOf, r32, i32, pcc_arith,
           BitVec.toNat_ofNat, Nat.mod_mod, sA_mod32_mod64, sA_trunc32_idem, sA_toSigned32_mod,
           sA_toSigned32_trunc, ge_iff_le, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast,
           sA_natCast_ne, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true,
           Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff, Bool.false_eq_true,
           ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt]
         (try grind)
         done))))

local macro "sA_regs" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [WordAddrRegs, sA_regs0, sA_regs1, sA_regs2, sA_regs3] $[$loc]?)


/-- Close a `tl` register goal after a `tilesOf` computation over an abstracted difference. -/
local macro "sA_tl" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, sel, tilesOf, Bool.false_eq_true,
      ↓reduceIte, Fin.val_zero, Fin.isValue, $ts,*]
    simp only [w32, add32, shrs, shru, andi, scmpi, scmp, PTX.compare, r32, i32,
      PTX.V5.Core.truncBits_idem, ge_iff_le, gt_iff_lt]
    rfl))

/-- Close a `tl` register goal on the skip branch (`tl = 0`). -/
local macro "sA_tl0" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, sel, ↓reduceIte, Fin.val_zero, Fin.isValue,
      $ts,*]))

private theorem sA_param17 : param 17 =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
    ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
    ptrbf16gmemalign16o1i64div8_0_param_17" := by
  have h : toString (17 : Nat) = "17" := by
    rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
    simp only [show (17 / 10 : Nat) = 1 by decide, show (17 % 10 : Nat) = 7 by decide,
      Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 7) (by decide),
      Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_seven.mpr rfl]
    rfl
  unfold param; rw [h]; rfl

private theorem sA_lParam17 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads) := by
  rw [← sA_param17]; exact (hp.values (17, p.heads) (by simp [Params.scalarWords])).2
private theorem sA_fires_load32_cont {L : Launch} {g pc d r bw : Nat} {off : Int} {a : MemAccess}
    {t u : TState} {e : Event} {bv : BitVec 64}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u))
    (hsub : t.sub = 0) (hacc : t.acc = []) (hr : t.regs r = some (.bits 64 bv))
    (hrule : a.rule = some .threadAccess := by rfl)
    (hsp : a.locSpace? = some .global := by rfl)
    (hbase : a.addr.base = .reg r bw := by rfl)
    (hkind : a.kind = .load := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hoff : a.addr.off = off := by rfl)
    (hd : a.regs = [d] := by rfl)
    (hw : a.elem.width = 32 := by rfl) :
    ∃ bs, e.kind = .rd (wordAcc (truncBits 64 bv + BitVec.ofInt 64 off).toNat) bs ∧
      (match rebuild 3 bs with
       | .ok v => u = PTX.next (setReg t d v)
       | .error f => u = { t with fault := some f }) := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hrule hsp hbase hkind hsem, hnc, hoff, hd] at hf
  simp only [loadTmpl, hsub, bind, Except.bind, pure, Except.pure,
    effAddr, elemAcc, readBits, readReg, hr, hw, Nat.reduceDiv, List.length_singleton,
    Nat.mul_zero, Nat.mul_one, Bool.false_eq_true, ↓reduceIte,
    show ¬((4 : Nat) = 0) by decide, false_or] at hf
  by_cases hal : (truncBits 64 bv + BitVec.ofInt 64 off).toNat % 4 ≠ 0
  · rw [sA_if_pos hal] at hf
    simp only [Fires] at hf
    cases hf.2
  · rw [sA_if_neg hal] at hf
    simp only [Fires] at hf
    obtain ⟨bs, -, he, hu⟩ := hf
    refine ⟨bs, by rw [he]; rfl, ?_⟩
    cases hrb : rebuild 3 bs with
    | ok v =>
      simp only [afterLoad, hrb, hsub, hacc, List.nil_append, List.length_singleton,
        Nat.zero_add, Nat.lt_irrefl, ↓reduceIte, setRegs, setReg, Option.some.injEq] at hu
      rcases t with ⟨tpc, tregs, tcf, tsub, tacc, tflt⟩
      simp only at hsub hacc hu ⊢; subst hsub; subst hacc; exact hu
    | error f =>
      simp only [afterLoad, hrb, Option.some.injEq] at hu
      exact hu

private theorem sA_execPath_next {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next t) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  cases t; cases hf; rfl

private theorem sA_start_over {p : Params} {L : Launch} {g w pc' sub : Nat} {t : TState}
    {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : StartRegs p L g w t)
    (hf : startRegList.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    StartRegs p L g w ⟨pc', toRegsOver m t.regs, cf, sub, acc, none⟩ :=
  startRegs_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)


private theorem sA_skipFirst_eq {p : Params} {L : Launch} {g : Nat} : skipFirst p L g =
    !(decide (((truncBits 32 (BitVec.ofNat 64 (laneOf L g))).toNat : Int) ≠
        ((truncBits 32 (BitVec.ofInt 64 31)).toNat : Int)) &&
      decide (toSigned 32 (truncBits 32 (BitVec.ofNat 64 (laneOf L g))) <
        toSigned 32 (truncBits 32 (BitVec.ofNat 64 p.batch)))) := by
  simp only [skipFirst, scmpi, scmp, PTX.compare, laneW, r32, i32, PTX.V5.Core.truncBits_idem]

private theorem sA_skipLoop_eq {p : Params} {L : Launch} {g : Nat} {late : Bool} {grp : BitVec 64} :
    skipLoop p L g late grp =
      (decide (((truncBits 32 (BitVec.ofNat 64 (laneOf L g))).toNat : Int) =
          ((i32 31).toNat : Int)) ||
        decide (toSigned 32 (truncBits 32 (BitVec.ofNat 64 p.batch)) ≤
          toSigned 32 (truncBits 32 (truncBits 32 (r32 grp + i32 31) +
            truncBits 32 (BitVec.ofNat 64 (laneOf L g)))))) := by
  cases late <;>
  simp only [skipLoop, scmpi, scmp, PTX.compare, laneW, reqOf, batchOf, paramW, add32, addi, r32,
    PTX.V5.Core.truncBits_idem, ge_iff_le, Bool.false_eq_true, ↓reduceIte]

theorem stepAt_setmax {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.setmax, v, k⟩ := by
  refine sAt_of_post Shard0.code_setMaxReg_0 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, h178⟩ := hat
  simp only [SiteRegs] at h178
  sA_regs at h178
  simp only [Site.pc] at hpc
  simp only [accOf] at hacc
  obtain ⟨inst, he, hu⟩ := site_set_max_reg Shard0.code_setMaxReg_0 Shard0.code_setMaxReg_0
    (by decide) hf
  obtain rfl := Option.some.inj hu
  by_cases hgt : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = true
  · refine .lands (C := code p L g w)
      (d' := D.mk' (.down .first) { v with sc := { v.sc with w := i32 0 } })
      (by simp [code, succ, passStart, hgt]) Paths0.path_entry_47_ok ?_
    dsimp only [Lands]
    rw [sA_execPath_next hflt]
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · dsimp only [Paths0.path_entry_47]
      sA_ep [hpc, hsub, hacc, h178, hgt, sregValue]
    · refine ⟨rfl, rfl, rfl, rfl, sA_start_over hst, ?_⟩
      refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_⟩
      all_goals sA_regs
      all_goals sA_post [h178]
  · have hgt' : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = false := by simpa using hgt
    have h19 := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    simp only [rStart_eq] at h19
    refine .lands (C := code p L g w) (d' := D.mk' (.word .first) v)
      (by simp [code, succ, passStart, hgt'])
      (Step.checkCodeTable_append Paths0.path_entry_47_ok Paths0.path_entry_48_ok) ?_
    dsimp only [Lands]
    rw [sA_execPath_next hflt]
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · dsimp only [Paths0.path_entry_47, Paths0.path_entry_48, List.append]
      sA_ep [hpc, hsub, hacc, h178, hgt', h19, sregValue]
    · refine ⟨rfl, rfl, rfl, rfl, sA_start_over hst, ?_⟩
      refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_⟩
      all_goals sA_regs
      all_goals sA_post [h178, h19]

private theorem sA_word_first {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.word .first, v, k⟩ := by
  refine sAt_of_post Shard0.code_load_0 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, ⟨hlane, h178⟩, -, haddr⟩ := hat
  simp only [WordAddrRegs] at haddr
  sA_regs at hlane h178 haddr
  simp only [accOf] at hacc
  dsimp only [Shard0.instr_load_0] at hf
  obtain ⟨bs, he, hcont⟩ := sA_fires_load32_cont hf (by simpa using hsub) hacc haddr
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok val =>
    rw [hrb] at hcont; subst hcont
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .here (C := code p L g w)
          (d' := D.mk' (.down .first) { v with sc := { v.sc with w := x } })
          (by simp [code, succ, he, hrb, word32]) ?_ (.inl rfl)
        refine ⟨by simp only [PTX.next, setReg, hpc, Site.pc],
          by simp [PTX.next, setReg, hflt], by simp [PTX.next, setReg, hsub],
          by simp [PTX.next, setReg, hacc, accOf],
          startRegs_frame hst (fun r hr => by
            simp only [PTX.next, setReg, Function.update]
            have : r ≠ 7159 := by revert hr r; decide +kernel
            simp [this]), ?_⟩
        refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_⟩
        all_goals sA_regs
        all_goals sA_post [hlane, h178, PTX.next, setReg, Function.update]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])

private theorem sA_word_second {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.word .second, v, k⟩ := by
  refine sAt_of_post Shard1.code_load_32 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, ⟨hlane, h1744, h193⟩, hring, haddr⟩ := hat
  obtain ⟨hslot, hpar⟩ := hring rfl
  simp only [WordAddrRegs] at haddr
  sA_regs at hlane h1744 h193 haddr hslot hpar
  simp only [accOf] at hacc
  dsimp only [Shard1.instr_load_32] at hf
  obtain ⟨bs, he, hcont⟩ := sA_fires_load32_cont hf (by simpa using hsub) hacc haddr
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok val =>
    rw [hrb] at hcont; subst hcont
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .here (C := code p L g w)
          (d' := D.mk' (.down .second) { v with sc := { v.sc with w := x } })
          (by simp [code, succ, he, hrb, word32]) ?_ (.inl rfl)
        refine ⟨by simp only [PTX.next, setReg, hpc, Site.pc],
          by simp [PTX.next, setReg, hflt], by simp [PTX.next, setReg, hsub],
          by simp [PTX.next, setReg, hacc, accOf],
          startRegs_frame hst (fun r hr => by
            simp only [PTX.next, setReg, Function.update]
            have : r ≠ 7184 := by revert hr r; decide +kernel
            simp [this]), ?_⟩
        refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_⟩
        all_goals sA_regs
        all_goals sA_post [hlane, h1744, h193, hslot, hpar, PTX.next, setReg, Function.update]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])

private theorem sA_word_loop {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.word .loop, v, k⟩ := by
  refine sAt_of_post Shard1.code_load_1 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -,
    haddr⟩ := hat
  simp only [WordAddrRegs] at haddr
  sA_regs at hlane h178 h205 h231 h239 h233 h229 h193 haddr
  simp only [Site.pc] at hpc
  simp only [accOf] at hacc
  dsimp only [Shard1.instr_load_1] at hf
  obtain ⟨bs, he, hcont⟩ := sA_fires_load32_cont hf (by simpa using hsub) hacc haddr
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok val =>
    rw [hrb] at hcont; subst hcont
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (C := code p L g w)
          (d' := D.mk' (.down .loop) { v with sc := { v.sc with w := x } })
          (by simp [code, succ, he, hrb, word32]) Paths1.path_entry_62_ok ?_
        dsimp only [Lands]
        rw [sA_execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · dsimp only [Paths1.path_entry_62]
          sA_run [hpc, hsub, hacc, hlane]
        · refine ⟨rfl, rfl, rfl, rfl, sA_start_over hst, ?_⟩
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_⟩
          all_goals sA_regs
          all_goals sA_post [hlane, h178, h205, h231, h239, h233, h229, h193]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])

private theorem sA_word_loop2 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.word .loop2, v, k⟩ := by
  refine sAt_of_post Shard1.code_load_33 rfl rfl ?_
  intro t e u hat hinv hf
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨hpc, hflt, hsub, hacc, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring,
    haddr⟩ := hat
  obtain ⟨hslot, hpar⟩ := hring rfl
  simp only [WordAddrRegs] at haddr
  sA_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 haddr hslot hpar
  simp only [Site.pc] at hpc
  simp only [accOf] at hacc
  dsimp only [Shard1.instr_load_33] at hf
  obtain ⟨bs, he, hcont⟩ := sA_fires_load32_cont hf (by simpa using hsub) hacc haddr
  cases hrb : rebuild 3 bs with
  | error f =>
    rw [hrb] at hcont
    exact .fault (by simp [code, succ, he, hrb]) (by rw [hcont])
  | ok val =>
    rw [hrb] at hcont; subst hcont
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (C := code p L g w)
          (d' := D.mk' (.down .loop2) { v with sc := { v.sc with w := x } })
          (by simp [code, succ, he, hrb, word32]) Paths1.path_entry_393_ok ?_
        dsimp only [Lands]
        rw [sA_execPath_next_setReg hflt]
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · dsimp only [Paths1.path_entry_393]
          sA_run [hpc, hsub, hacc, hlane]
        · refine ⟨rfl, rfl, rfl, rfl, sA_start_over hst, ?_⟩
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_⟩
          all_goals sA_regs
          all_goals sA_post [hlane, h1744, h1765, h1791, h1799, h1793, h1789, hslot, hpar]
      · exact .stop (by simp [code, succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [code, succ, he, hrb, word32])

theorem stepAt_word {p : Params} {L : Launch} {g w : Nat} {sc : Scan} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.word sc, v, k⟩ := by
  cases sc
  · exact sA_word_first
  · exact sA_word_loop
  · exact sA_word_second
  · exact sA_word_loop2

private theorem sA_down_first_sk {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨187, regs, cf, 0, [], none⟩)
    (hp17 : L.params
      "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads))
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h178 : regs 7170 = some (b32 p.batch))
    (hw : regs 7159 = some (w32 v.sc.w))
    (hsk : skipFirst p L g = true) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .first 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .first v.sc x } })
      ⟨187 + 1, toRegsOver [(1707, w32 x)] regs, cf, 0, [], none⟩ := by
  have hsk' := hsk
  rw [sA_skipFirst_eq] at hsk'
  refine ⟨Paths0.path_entry_49 ++ Paths1.path_entry_51,
    Step.checkCodeTable_append Paths0.path_entry_49_ok Paths1.path_entry_51_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths0.path_entry_49, Paths1.path_entry_51, List.append]
    sA_run [hw, hlane, h178, hsk', hp17]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide),
      ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h178]
    · sA_post [hp17]
    · sA_tl0 [hsk]
    · sA_tl0 [hsk]
    · sA_post [hsk]

private theorem sA_down_first_ns1 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨187, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h178 : regs 7170 = some (b32 p.batch))
    (hw : regs 7159 = some (w32 v.sc.w))
    (hsk : skipFirst p L g = false) :
    ∃ t1, execPath Assumptions.all L g Paths0.path_entry_49
      ⟨187 + 1, toRegsOver [(1707, w32 x)] regs, cf, 0, [], none⟩ = some t1 ∧
      t1.pc = 195 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      StartRegs p L g w t1 ∧
      t1.regs 1073 = some (w32 (laneW L g)) ∧
      t1.regs 7170 = some (b32 p.batch) ∧
      t1.regs 64 = some (.pred false) ∧
      t1.regs 1074 = some (w32 (sub32 x v.sc.w)) := by
  have hsk' := hsk
  rw [sA_skipFirst_eq] at hsk'
  apply Exists.intro; constructor
  · dsimp only [Paths0.path_entry_49]
    sA_run [hw, hlane, h178, hsk']
  refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_, ?_, ?_, ?_⟩
  · sA_post [hlane]
  · sA_post [h178]
  · sA_post [hsk']
  · sA_post [hw]

private theorem sA_down_first_ns2 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {t1 : TState}
    (hp17 : L.params
      "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads))
    (hpc : t1.pc = 195) (hflt : t1.fault = none) (hsub : t1.sub = 0) (hacc : t1.acc = [])
    (hst : StartRegs p L g w t1)
    (hlane : t1.regs 1073 = some (w32 (laneW L g)))
    (h178 : t1.regs 7170 = some (b32 p.batch))
    (h64 : t1.regs 64 = some (.pred false))
    (hr : t1.regs 1074 = some (w32 (sub32 x v.sc.w)))
    (hsk : skipFirst p L g = false) :
    Lands (code p L g w) (Paths1.path_entry_50 ++ Paths1.path_entry_51)
      (D.mk' (.up .first 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .first v.sc x } }) t1 := by
  rcases t1 with ⟨tpc, regs, cf, sub, acc, fault⟩
  simp only at hpc hflt hsub hacc hlane h178 h64 hr
  subst hpc hflt hsub hacc
  generalize hrr : sub32 x v.sc.w = r at hr
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths1.path_entry_50, Paths1.path_entry_51, List.append]
    rw [← toRegsOver_nil_eq regs]
    sA_run [hr, hlane, hp17]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide),
      ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h178]
    · sA_post [hp17]
    · sA_tl [hsk, hrr]
    · sA_tl [hsk, hrr]
    · sA_post [h64, hsk]

private theorem sA_down_first_ns {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨187, regs, cf, 0, [], none⟩)
    (hp17 : L.params
      "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads))
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h178 : regs 7170 = some (b32 p.batch))
    (hw : regs 7159 = some (w32 v.sc.w))
    (hsk : skipFirst p L g = false) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .first 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .first v.sc x } })
      ⟨187 + 1, toRegsOver [(1707, w32 x)] regs, cf, 0, [], none⟩ := by
  obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hst1,
    hlane, h178, h64, hr⟩ :=
    sA_down_first_ns1 (x := x) hst hlane h178 hw hsk
  obtain ⟨t2, hx2, hat2, hinv2⟩ :=
    sA_down_first_ns2 hp17 hpc1 hflt1 hsub1 hacc1 hst1
      hlane h178 h64 hr hsk
  refine ⟨Paths0.path_entry_49 ++ (Paths1.path_entry_50 ++ Paths1.path_entry_51),
    Step.checkCodeTable_append Paths0.path_entry_49_ok
      (Step.checkCodeTable_append Paths1.path_entry_50_ok Paths1.path_entry_51_ok),
    t2, ?_, hat2, hinv2⟩
  rw [execPath_append, hx1, Option.bind_some]; exact hx2

private theorem sA_down_loop_sk {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨247, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h178 : regs 7170 = some (b32 p.batch))
    (h205 : regs 7136 = some (w32 (headsW p)))
    (h231 : regs 1075 = some (w32 (addi (ctaW L g) 1)))
    (h239 : regs 1077 = some (w32 (reqOf L g v.sc.grp)))
    (h233 : regs 7160 = some (w32 v.sc.acc))
    (h229 : regs 7165 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p false))))
    (h193 : regs 64 = some (.pred (skipFirst p L g)))
    (hw : regs 7161 = some (w32 v.sc.w))
    (h31 : regs 76 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g false v.sc.grp = true) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .loop 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop v.sc x } })
      ⟨247 + 1, toRegsOver [(1728, w32 x)] regs, cf, 0, [], none⟩ := by
  have hsk' := hsk
  rw [sA_skipLoop_eq] at hsk'
  refine ⟨Paths1.path_entry_63 ++ Paths1.path_entry_65,
    Step.checkCodeTable_append Paths1.path_entry_63_ok Paths1.path_entry_65_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths1.path_entry_63, Paths1.path_entry_65, List.append]
    sA_run [hw, hlane, h178, h239, h31, hsk']
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h178]
    · sA_post [h205]
    · sA_post [h231]
    · sA_post [h239]
    · sA_post [h233]
    · sA_post [h229]
    · sA_post [h193]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_tl0 [hsk]
    · sA_tl0 [hsk]

private theorem sA_down_loop_ns1 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨247, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h178 : regs 7170 = some (b32 p.batch))
    (h205 : regs 7136 = some (w32 (headsW p)))
    (h231 : regs 1075 = some (w32 (addi (ctaW L g) 1)))
    (h239 : regs 1077 = some (w32 (reqOf L g v.sc.grp)))
    (h233 : regs 7160 = some (w32 v.sc.acc))
    (h229 : regs 7165 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p false))))
    (h193 : regs 64 = some (.pred (skipFirst p L g)))
    (hw : regs 7161 = some (w32 v.sc.w))
    (h31 : regs 76 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g false v.sc.grp = false) :
    ∃ t1, execPath Assumptions.all L g Paths1.path_entry_63
      ⟨247 + 1, toRegsOver [(1728, w32 x)] regs, cf, 0, [], none⟩ = some t1 ∧
      t1.pc = 253 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      StartRegs p L g w t1 ∧
      t1.regs 1073 = some (w32 (laneW L g)) ∧
      t1.regs 7170 = some (b32 p.batch) ∧
      t1.regs 7136 = some (w32 (headsW p)) ∧
      t1.regs 1075 = some (w32 (addi (ctaW L g) 1)) ∧
      t1.regs 1077 = some (w32 (reqOf L g v.sc.grp)) ∧
      t1.regs 7160 = some (w32 v.sc.acc) ∧
      t1.regs 7165 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p false))) ∧
      t1.regs 64 = some (.pred (skipFirst p L g)) ∧
      t1.regs 1078 = some (w32 (sub32 x v.sc.w)) := by
  have hsk' := hsk
  rw [sA_skipLoop_eq] at hsk'
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_63]
    sA_run [hw, hlane, h178, h239, h31, hsk']
  refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · sA_post [hlane]
  · sA_post [h178]
  · sA_post [h205]
  · sA_post [h231]
  · sA_post [h239]
  · sA_post [h233]
  · sA_post [h229]
  · sA_post [h193]
  · sA_post [hw]

private theorem sA_down_loop_ns2 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {t1 : TState}
    (hpc : t1.pc = 253) (hflt : t1.fault = none) (hsub : t1.sub = 0) (hacc : t1.acc = [])
    (hst : StartRegs p L g w t1)
    (hlane : t1.regs 1073 = some (w32 (laneW L g)))
    (h178 : t1.regs 7170 = some (b32 p.batch))
    (h205 : t1.regs 7136 = some (w32 (headsW p)))
    (h231 : t1.regs 1075 = some (w32 (addi (ctaW L g) 1)))
    (h239 : t1.regs 1077 = some (w32 (reqOf L g v.sc.grp)))
    (h233 : t1.regs 7160 = some (w32 v.sc.acc))
    (h229 : t1.regs 7165 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p false))))
    (h193 : t1.regs 64 = some (.pred (skipFirst p L g)))
    (hr : t1.regs 1078 = some (w32 (sub32 x v.sc.w)))
    (hsk : skipLoop p L g false v.sc.grp = false) :
    Lands (code p L g w) (Paths1.path_entry_64 ++ Paths1.path_entry_65)
      (D.mk' (.up .loop 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop v.sc x } }) t1 := by
  rcases t1 with ⟨tpc, regs, cf, sub, acc, fault⟩
  simp only at hpc hflt hsub hacc hlane h178 h205 h231 h239 h233 h229 h193 hr
  subst hpc hflt hsub hacc
  generalize hrr : sub32 x v.sc.w = r at hr
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths1.path_entry_64, Paths1.path_entry_65, List.append]
    rw [← toRegsOver_nil_eq regs]
    sA_run [hr, hlane]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h178]
    · sA_post [h205]
    · sA_post [h231]
    · sA_post [h239]
    · sA_post [h233]
    · sA_post [h229]
    · sA_post [h193]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_tl [hsk, hrr]
    · sA_tl [hsk, hrr]

private theorem sA_down_loop_ns {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨247, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h178 : regs 7170 = some (b32 p.batch))
    (h205 : regs 7136 = some (w32 (headsW p)))
    (h231 : regs 1075 = some (w32 (addi (ctaW L g) 1)))
    (h239 : regs 1077 = some (w32 (reqOf L g v.sc.grp)))
    (h233 : regs 7160 = some (w32 v.sc.acc))
    (h229 : regs 7165 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p false))))
    (h193 : regs 64 = some (.pred (skipFirst p L g)))
    (hw : regs 7161 = some (w32 v.sc.w))
    (h31 : regs 76 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g false v.sc.grp = false) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .loop 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop v.sc x } })
      ⟨247 + 1, toRegsOver [(1728, w32 x)] regs, cf, 0, [], none⟩ := by
  obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hst1,
    hlane, h178, h205, h231, h239, h233, h229, h193, hr⟩ :=
    sA_down_loop_ns1 (x := x) hst hlane h178 h205 h231 h239 h233 h229 h193 hw h31 hsk
  obtain ⟨t2, hx2, hat2, hinv2⟩ :=
    sA_down_loop_ns2 hpc1 hflt1 hsub1 hacc1 hst1
      hlane h178 h205 h231 h239 h233 h229 h193 hr hsk
  refine ⟨Paths1.path_entry_63 ++ (Paths1.path_entry_64 ++ Paths1.path_entry_65),
    Step.checkCodeTable_append Paths1.path_entry_63_ok
      (Step.checkCodeTable_append Paths1.path_entry_64_ok Paths1.path_entry_65_ok),
    t2, ?_, hat2, hinv2⟩
  rw [execPath_append, hx1, Option.bind_some]; exact hx2

private theorem sA_down_second_sk {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1751, regs, cf, 0, [], none⟩)
    (hp17 : L.params
      "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads))
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h1744 : regs 7145 = some (w32 (paramW p.batch)))
    (h193 : regs 64 = some (.pred (skipFirst p L g)))
    (hslot : regs 7179 = some (w32 v.slot))
    (hpar : regs 7180 = some (w32 v.par))
    (hw : regs 7184 = some (w32 v.sc.w))
    (hsk : skipFirst p L g = true) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .second 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .second v.sc x } })
      ⟨1751 + 1, toRegsOver [(2239, w32 x)] regs, cf, 0, [], none⟩ := by
  have hsk' := hsk
  rw [sA_skipFirst_eq] at hsk'
  refine ⟨Paths1.path_entry_380 ++ Paths1.path_entry_382,
    Step.checkCodeTable_append Paths1.path_entry_380_ok Paths1.path_entry_382_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths1.path_entry_380, Paths1.path_entry_382, List.append]
    sA_run [hw, hlane, h193, hsk', hp17]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h1744]
    · sA_post [h193]
    · sA_post [hslot]
    · sA_post [hpar]
    · sA_post [hp17]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_tl0 [hsk]
    · sA_tl0 [hsk]

private theorem sA_down_second_ns1 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1751, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h1744 : regs 7145 = some (w32 (paramW p.batch)))
    (h193 : regs 64 = some (.pred (skipFirst p L g)))
    (hslot : regs 7179 = some (w32 v.slot))
    (hpar : regs 7180 = some (w32 v.par))
    (hw : regs 7184 = some (w32 v.sc.w))
    (hsk : skipFirst p L g = false) :
    ∃ t1, execPath Assumptions.all L g Paths1.path_entry_380
      ⟨1751 + 1, toRegsOver [(2239, w32 x)] regs, cf, 0, [], none⟩ = some t1 ∧
      t1.pc = 1755 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      StartRegs p L g w t1 ∧
      t1.regs 1073 = some (w32 (laneW L g)) ∧
      t1.regs 7145 = some (w32 (paramW p.batch)) ∧
      t1.regs 64 = some (.pred (skipFirst p L g)) ∧
      t1.regs 7179 = some (w32 v.slot) ∧
      t1.regs 7180 = some (w32 v.par) ∧
      t1.regs 1172 = some (w32 (sub32 x v.sc.w)) := by
  have hsk' := hsk
  rw [sA_skipFirst_eq] at hsk'
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_380]
    sA_run [hw, hlane, h193, hsk']
  refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · sA_post [hlane]
  · sA_post [h1744]
  · sA_post [h193]
  · sA_post [hslot]
  · sA_post [hpar]
  · sA_post [hw]

private theorem sA_down_second_ns2 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {t1 : TState}
    (hp17 : L.params
      "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads))
    (hpc : t1.pc = 1755) (hflt : t1.fault = none) (hsub : t1.sub = 0) (hacc : t1.acc = [])
    (hst : StartRegs p L g w t1)
    (hlane : t1.regs 1073 = some (w32 (laneW L g)))
    (h1744 : t1.regs 7145 = some (w32 (paramW p.batch)))
    (h193 : t1.regs 64 = some (.pred (skipFirst p L g)))
    (hslot : t1.regs 7179 = some (w32 v.slot))
    (hpar : t1.regs 7180 = some (w32 v.par))
    (hr : t1.regs 1172 = some (w32 (sub32 x v.sc.w)))
    (hsk : skipFirst p L g = false) :
    Lands (code p L g w) (Paths1.path_entry_381 ++ Paths1.path_entry_382)
      (D.mk' (.up .second 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .second v.sc x } }) t1 := by
  rcases t1 with ⟨tpc, regs, cf, sub, acc, fault⟩
  simp only at hpc hflt hsub hacc hlane h1744 h193 hslot hpar hr
  subst hpc hflt hsub hacc
  generalize hrr : sub32 x v.sc.w = r at hr
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths1.path_entry_381, Paths1.path_entry_382, List.append]
    rw [← toRegsOver_nil_eq regs]
    sA_run [hr, hlane, hp17]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h1744]
    · sA_post [h193]
    · sA_post [hslot]
    · sA_post [hpar]
    · sA_post [hp17]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_tl [hsk, hrr]
    · sA_tl [hsk, hrr]

private theorem sA_down_second_ns {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1751, regs, cf, 0, [], none⟩)
    (hp17 : L.params
      "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensor\
      ptrbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads))
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h1744 : regs 7145 = some (w32 (paramW p.batch)))
    (h193 : regs 64 = some (.pred (skipFirst p L g)))
    (hslot : regs 7179 = some (w32 v.slot))
    (hpar : regs 7180 = some (w32 v.par))
    (hw : regs 7184 = some (w32 v.sc.w))
    (hsk : skipFirst p L g = false) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .second 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .second v.sc x } })
      ⟨1751 + 1, toRegsOver [(2239, w32 x)] regs, cf, 0, [], none⟩ := by
  obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hst1,
    hlane, h1744, h193, hslot, hpar, hr⟩ :=
    sA_down_second_ns1 (x := x) hst hlane h1744 h193 hslot hpar hw hsk
  obtain ⟨t2, hx2, hat2, hinv2⟩ :=
    sA_down_second_ns2 hp17 hpc1 hflt1 hsub1 hacc1 hst1
      hlane h1744 h193 hslot hpar hr hsk
  refine ⟨Paths1.path_entry_380 ++ (Paths1.path_entry_381 ++ Paths1.path_entry_382),
    Step.checkCodeTable_append Paths1.path_entry_380_ok
      (Step.checkCodeTable_append Paths1.path_entry_381_ok Paths1.path_entry_382_ok),
    t2, ?_, hat2, hinv2⟩
  rw [execPath_append, hx1, Option.bind_some]; exact hx2

private theorem sA_down_loop2_sk {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1807, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h1744 : regs 7145 = some (w32 (paramW p.batch)))
    (h1765 : regs 7137 = some (w32 (headsW p)))
    (h1791 : regs 1173 = some (w32 (addi (ctaW L g) 1)))
    (h1799 : regs 1175 = some (w32 (reqOf L g v.sc.grp)))
    (h1793 : regs 7185 = some (w32 v.sc.acc))
    (h1789 : regs 7190 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p true))))
    (hslot : regs 7179 = some (w32 v.slot))
    (hpar : regs 7180 = some (w32 v.par))
    (hw : regs 7186 = some (w32 v.sc.w))
    (h31 : regs 243 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g true v.sc.grp = true) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .loop2 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop2 v.sc x } })
      ⟨1807 + 1, toRegsOver [(2260, w32 x)] regs, cf, 0, [], none⟩ := by
  have hsk' := hsk
  rw [sA_skipLoop_eq] at hsk'
  refine ⟨Paths1.path_entry_394 ++ Paths1.path_entry_396,
    Step.checkCodeTable_append Paths1.path_entry_394_ok Paths1.path_entry_396_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths1.path_entry_394, Paths1.path_entry_396, List.append]
    sA_run [hw, hlane, h1744, h1799, h31, hsk']
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h1744]
    · sA_post [h1765]
    · sA_post [h1791]
    · sA_post [h1799]
    · sA_post [h1793]
    · sA_post [h1789]
    · sA_post [hslot]
    · sA_post [hpar]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_tl0 [hsk]
    · sA_tl0 [hsk]

private theorem sA_down_loop2_ns1 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1807, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h1744 : regs 7145 = some (w32 (paramW p.batch)))
    (h1765 : regs 7137 = some (w32 (headsW p)))
    (h1791 : regs 1173 = some (w32 (addi (ctaW L g) 1)))
    (h1799 : regs 1175 = some (w32 (reqOf L g v.sc.grp)))
    (h1793 : regs 7185 = some (w32 v.sc.acc))
    (h1789 : regs 7190 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p true))))
    (hslot : regs 7179 = some (w32 v.slot))
    (hpar : regs 7180 = some (w32 v.par))
    (hw : regs 7186 = some (w32 v.sc.w))
    (h31 : regs 243 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g true v.sc.grp = false) :
    ∃ t1, execPath Assumptions.all L g Paths1.path_entry_394
      ⟨1807 + 1, toRegsOver [(2260, w32 x)] regs, cf, 0, [], none⟩ = some t1 ∧
      t1.pc = 1813 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      StartRegs p L g w t1 ∧
      t1.regs 1073 = some (w32 (laneW L g)) ∧
      t1.regs 7145 = some (w32 (paramW p.batch)) ∧
      t1.regs 7137 = some (w32 (headsW p)) ∧
      t1.regs 1173 = some (w32 (addi (ctaW L g) 1)) ∧
      t1.regs 1175 = some (w32 (reqOf L g v.sc.grp)) ∧
      t1.regs 7185 = some (w32 v.sc.acc) ∧
      t1.regs 7190 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p true))) ∧
      t1.regs 7179 = some (w32 v.slot) ∧
      t1.regs 7180 = some (w32 v.par) ∧
      t1.regs 1176 = some (w32 (sub32 x v.sc.w)) := by
  have hsk' := hsk
  rw [sA_skipLoop_eq] at hsk'
  apply Exists.intro; constructor
  · dsimp only [Paths1.path_entry_394]
    sA_run [hw, hlane, h1744, h1799, h31, hsk']
  refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · sA_post [hlane]
  · sA_post [h1744]
  · sA_post [h1765]
  · sA_post [h1791]
  · sA_post [h1799]
  · sA_post [h1793]
  · sA_post [h1789]
  · sA_post [hslot]
  · sA_post [hpar]
  · sA_post [hw]

private theorem sA_down_loop2_ns2 {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {t1 : TState}
    (hpc : t1.pc = 1813) (hflt : t1.fault = none) (hsub : t1.sub = 0) (hacc : t1.acc = [])
    (hst : StartRegs p L g w t1)
    (hlane : t1.regs 1073 = some (w32 (laneW L g)))
    (h1744 : t1.regs 7145 = some (w32 (paramW p.batch)))
    (h1765 : t1.regs 7137 = some (w32 (headsW p)))
    (h1791 : t1.regs 1173 = some (w32 (addi (ctaW L g) 1)))
    (h1799 : t1.regs 1175 = some (w32 (reqOf L g v.sc.grp)))
    (h1793 : t1.regs 7185 = some (w32 v.sc.acc))
    (h1789 : t1.regs 7190 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p true))))
    (hslot : t1.regs 7179 = some (w32 v.slot))
    (hpar : t1.regs 7180 = some (w32 v.par))
    (hr : t1.regs 1176 = some (w32 (sub32 x v.sc.w)))
    (hsk : skipLoop p L g true v.sc.grp = false) :
    Lands (code p L g w) (Paths1.path_entry_395 ++ Paths1.path_entry_396)
      (D.mk' (.up .loop2 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop2 v.sc x } }) t1 := by
  rcases t1 with ⟨tpc, regs, cf, sub, acc, fault⟩
  simp only at hpc hflt hsub hacc hlane h1744 h1765 h1791 h1799 h1793 h1789 hslot hpar hr
  subst hpc hflt hsub hacc
  generalize hrr : sub32 x v.sc.w = r at hr
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · dsimp only [Paths1.path_entry_395, Paths1.path_entry_396, List.append]
    rw [← toRegsOver_nil_eq regs]
    sA_run [hr, hlane]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    clear hst
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sA_regs
    · sA_post [hlane]
    · sA_post [h1744]
    · sA_post [h1765]
    · sA_post [h1791]
    · sA_post [h1799]
    · sA_post [h1793]
    · sA_post [h1789]
    · sA_post [hslot]
    · sA_post [hpar]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_post [hlane]
    · sA_tl [hsk, hrr]
    · sA_tl [hsk, hrr]

private theorem sA_down_loop2_ns {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1807, regs, cf, 0, [], none⟩)
    (hlane : regs 1073 = some (w32 (laneW L g)))
    (h1744 : regs 7145 = some (w32 (paramW p.batch)))
    (h1765 : regs 7137 = some (w32 (headsW p)))
    (h1791 : regs 1173 = some (w32 (addi (ctaW L g) 1)))
    (h1799 : regs 1175 = some (w32 (reqOf L g v.sc.grp)))
    (h1793 : regs 7185 = some (w32 v.sc.acc))
    (h1789 : regs 7190 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p true))))
    (hslot : regs 7179 = some (w32 v.slot))
    (hpar : regs 7180 = some (w32 v.par))
    (hw : regs 7186 = some (w32 v.sc.w))
    (h31 : regs 243 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g true v.sc.grp = false) :
    ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path
      (D.mk' (.up .loop2 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop2 v.sc x } })
      ⟨1807 + 1, toRegsOver [(2260, w32 x)] regs, cf, 0, [], none⟩ := by
  obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hst1,
    hlane, h1744, h1765, h1791, h1799, h1793, h1789, hslot, hpar, hr⟩ :=
    sA_down_loop2_ns1 (x := x) hst hlane h1744 h1765 h1791 h1799 h1793 h1789 hslot hpar hw h31 hsk
  obtain ⟨t2, hx2, hat2, hinv2⟩ :=
    sA_down_loop2_ns2 hpc1 hflt1 hsub1 hacc1 hst1
      hlane h1744 h1765 h1791 h1799 h1793 h1789 hslot hpar hr hsk
  refine ⟨Paths1.path_entry_394 ++ (Paths1.path_entry_395 ++ Paths1.path_entry_396),
    Step.checkCodeTable_append Paths1.path_entry_394_ok
      (Step.checkCodeTable_append Paths1.path_entry_395_ok Paths1.path_entry_396_ok),
    t2, ?_, hat2, hinv2⟩
  rw [execPath_append, hx1, Option.bind_some]; exact hx2

private theorem sA_down_first {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.down .first, v, k⟩ := by
  have hp17 := sA_lParam17 hp
  have hc : kernel.code[187]? = some ⟨none, .warp ⟨.shfl .down, some (.int .b 32), [some 1707],
      [.reg 7159, .imm ((1 : Nat) : Int), .imm ((31 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard0.code_shfl_3
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.down .first, v, k⟩ ⟨187, .shfl .down a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .first 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .first v.sc x } }) := by
    intros; rfl
  refine sA_shfl_site hp (val := v.sc.w) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, hu⟩ := hat
    sA_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178⟩, -, hw⟩ := hat
    sA_regs at hlane h178 hw
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 hw
    subst hflt hsub hacc
    have hpc : tpc = 187 := hpc
    subst hpc
    cases hsk : skipFirst p L g
    · exact sA_down_first_ns hst hp17 hlane h178 hw hsk
    · exact sA_down_first_sk hst hp17 hlane h178 hw hsk

private theorem sA_down_loop {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.down .loop, v, k⟩ := by
  have hc : kernel.code[247]? = some ⟨none, .warp ⟨.shfl .down, some (.int .b 32), [some 1728],
      [.reg 7161, .imm ((1 : Nat) : Int), .imm ((31 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_10
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.down .loop, v, k⟩ ⟨247, .shfl .down a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop v.sc x } }) := by
    intros; rfl
  refine sA_shfl_site hp (val := v.sc.w) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, hu, -⟩ := hat
    sA_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -,
      hw, h31⟩ := hat
    sA_regs at hlane h178 h205 h231 h239 h233 h229 h193 hw h31
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 h231 h239 h233 h229 h193 hw h31
    subst hflt hsub hacc
    have hpc : tpc = 247 := hpc
    subst hpc
    cases hsk : skipLoop p L g false v.sc.grp
    · exact sA_down_loop_ns hst hlane h178 h205 h231 h239 h233 h229 h193 hw h31 hsk
    · exact sA_down_loop_sk hst hlane h178 h205 h231 h239 h233 h229 h193 hw h31 hsk

private theorem sA_down_second {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.down .second, v, k⟩ := by
  have hp17 := sA_lParam17 hp
  have hc : kernel.code[1751]? = some ⟨none, .warp ⟨.shfl .down, some (.int .b 32), [some 2239],
      [.reg 7184, .imm ((1 : Nat) : Int), .imm ((31 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_211
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.down .second, v, k⟩ ⟨1751, .shfl .down a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .second 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .second v.sc x } }) := by
    intros; rfl
  refine sA_shfl_site hp (val := v.sc.w) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, hu⟩ := hat
    sA_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h193⟩, hring, hw⟩ := hat
    obtain ⟨hslot, hpar⟩ := hring rfl
    sA_regs at hlane h1744 h193 hslot hpar hw
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h193 hslot hpar hw
    subst hflt hsub hacc
    have hpc : tpc = 1751 := hpc
    subst hpc
    cases hsk : skipFirst p L g
    · exact sA_down_second_ns hst hp17 hlane h1744 h193 hslot hpar hw hsk
    · exact sA_down_second_sk hst hp17 hlane h1744 h193 hslot hpar hw hsk

private theorem sA_down_loop2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.down .loop2, v, k⟩ := by
  have hc : kernel.code[1807]? = some ⟨none, .warp ⟨.shfl .down, some (.int .b 32), [some 2260],
      [.reg 7186, .imm ((1 : Nat) : Int), .imm ((31 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_218
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.down .loop2, v, k⟩ ⟨1807, .shfl .down a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop2 0)
        { v with sc := { v.sc with dn := x, tl := tlOf p L g .loop2 v.sc x } }) := by
    intros; rfl
  refine sA_shfl_site hp (val := v.sc.w) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, hu, -⟩ := hat
    sA_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring,
      hw, h31⟩ := hat
    obtain ⟨hslot, hpar⟩ := hring rfl
    sA_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 hslot hpar hw h31
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h1765 h1791 h1799 h1793 h1789 hslot hpar hw h31
    subst hflt hsub hacc
    have hpc : tpc = 1807 := hpc
    subst hpc
    cases hsk : skipLoop p L g true v.sc.grp
    · exact sA_down_loop2_ns hst hlane h1744 h1765 h1791 h1799 h1793 h1789 hslot hpar hw h31 hsk
    · exact sA_down_loop2_sk hst hlane h1744 h1765 h1791 h1799 h1793 h1789 hslot hpar hw h31 hsk

theorem stepAt_down {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {sc : Scan} {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.down sc, v, k⟩ := by
  cases sc
  · exact sA_down_first hp
  · exact sA_down_loop hp
  · exact sA_down_second hp
  · exact sA_down_loop2 hp


/-! ### scan `up` / `total` -/

private theorem sB_regs0 :
    dstRegAt 180 = 1073 ∧ dstRegAt 178 = 7170 ∧ dstRegAt 193 = 64 ∧ dstRegAt 185 = 7511 ∧
    dstRegAt 205 = 7136 ∧ dstRegAt 231 = 1075 ∧ dstRegAt 239 = 1077 ∧ dstRegAt 233 = 7160 ∧
    dstRegAt 229 = 7165 ∧ dstRegAt 244 = 7513 ∧ dstRegAt 1744 = 7145 ∧ dstRegAt 1749 = 7858 ∧
    dstRegAt 1765 = 7137 ∧ dstRegAt 1791 = 1173 ∧ dstRegAt 1799 = 1175 ∧ dstRegAt 1793 = 7185 ∧
    dstRegAt 1789 = 7190 ∧ dstRegAt 1804 = 7860 := by
  decide +kernel

private theorem sB_regs1 :
    dstRegAt 182 = 7159 ∧ dstRegAt 241 = 7161 ∧ dstRegAt 246 = 76 ∧ dstRegAt 1746 = 7184 ∧
    dstRegAt 1801 = 7186 ∧ dstRegAt 1806 = 243 ∧ dstRegAt 192 = 7162 ∧ dstRegAt 209 = 1716 ∧
    dstRegAt 213 = 1719 ∧ dstRegAt 217 = 1722 ∧ dstRegAt 221 = 1725 ∧ dstRegAt 225 = 7163 ∧
    dstRegAt 263 = 82 ∧ dstRegAt 264 = 83 ∧ dstRegAt 265 = 84 ∧ dstRegAt 266 = 85 ∧
    dstRegAt 267 = 86 ∧ dstRegAt 270 = 1737 := by
  decide +kernel

private theorem sB_regs2 :
    dstRegAt 273 = 1740 ∧ dstRegAt 276 = 1743 ∧ dstRegAt 279 = 1746 ∧ dstRegAt 1766 = 235 ∧
    dstRegAt 1767 = 236 ∧ dstRegAt 1768 = 237 ∧ dstRegAt 1769 = 238 ∧ dstRegAt 1770 = 239 ∧
    dstRegAt 1753 = 7187 ∧ dstRegAt 1773 = 2248 ∧ dstRegAt 1776 = 2251 ∧ dstRegAt 1779 = 2254 ∧
    dstRegAt 1782 = 2257 ∧ dstRegAt 1785 = 7188 ∧ dstRegAt 1823 = 249 ∧ dstRegAt 1824 = 250 ∧
    dstRegAt 1825 = 251 ∧ dstRegAt 1826 = 252 := by
  decide +kernel

private theorem sB_regs3 :
    dstRegAt 1827 = 253 ∧ dstRegAt 1830 = 2269 ∧ dstRegAt 1833 = 2272 ∧ dstRegAt 1836 = 2275 ∧
    dstRegAt 1839 = 2278 ∧ dstRegAt 371 = 7179 ∧ dstRegAt 374 = 7180 ∧ dstRegAt 296 = 89 ∧
    dstRegAt 294 = 1079 ∧ dstRegAt 372 = 7192 ∧ dstRegAt 1854 = 256 ∧ dstRegAt 1862 = 258 ∧
    mbarAddrAt 1866 = 2288 := by
  decide +kernel

private theorem sB_execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (setReg t r v)) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

/-- Generic full-mask `shfl.sync.b32` scan site with immediate lane/clamp operands. -/
private theorem sB_shfl_site {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {s : Site} {v : V} {k : Fin 2} {pc d r : Nat} {mode : ShflMode} {b c : Nat}
    {val : BitVec 64} {F : BitVec 64 → D}
    (hpc : s.pc = pc) (hmid : ¬ s.midOk k)
    (hcode : kernel.code[pc]? = some ⟨none, .warp ⟨.shfl mode, some (.int .b 32), [some d],
      [.reg r, .imm (b : Int), .imm (c : Int)], some (.imm (-1))⟩⟩)
    (hb : b < 2 ^ 32) (hc : c < 2 ^ 32)
    (hr : ∀ t, AtD p L g w ⟨s, v, k⟩ t → t.regs r = some (w32 val))
    (hnext : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨s, v, k⟩ ⟨pc, .shfl mode a bb cc recv ok⟩ = word32 recv F)
    (hpost : ∀ t (x : BitVec 64), AtD p L g w ⟨s, v, k⟩ t → k = 0 → t.sub = 0 → t.acc = [] →
      ∃ path, checkCodeTable kernel path ∧ Lands (code p L g w) path (F x)
        ⟨t.pc + 1, toRegsOver [(d, w32 x)] t.regs, t.cf, t.sub, t.acc, none⟩) :
    SAt (code p L g w) ⟨s, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hck : kernel.code[(code p L g w).pc ⟨s, v, k⟩]? = some ⟨none, .warp ⟨.shfl mode,
      some (.int .b 32), [some d], [.reg r, .imm (b : Int), .imm (c : Int)],
      some (.imm (-1))⟩⟩ := by simpa [code, hpc] using hcode
  refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv hmid
  have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
  have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
  have ha : readValue L g t 32 (.reg r) = .ok (w32 val) := by
    simp [readValue, readReg, hr t hat, pure, Except.pure]
  have hmask : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) hck hck hmask (by decide) hb32 ha rfl
    (readBits_imm hb) (readBits_imm hc) hf
  obtain rfl := Option.some.inj hu
  have hn := hnext (w32 val) (BitVec.ofNat 64 b).toNat (BitVec.ofNat 64 c).toNat recv ok
  rw [← hpc] at hn
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      obtain ⟨path, ht, t', hx, hat', hinv'⟩ := hpost t x hat hk0 hsub hacc
      refine PostS.lands (path := path) (d' := F x) (by rw [he]; exact hn) ht ⟨t', ?_, hat',
          hinv'⟩
      simp only [sB_execPath_next_setReg hat.2.1]
      exact hx
    · exact PostS.stop (by rw [he, hn]; simp [word32, hbw])
  | _ => exact PostS.stop (by rw [he, hn]; simp [word32])


private theorem sB_execInstr_selp_b32 {L : Launch} {g d p : Nat} {a b : Opnd} {t : TState}
    {c : Bool} {va vb : BitVec 64}
    (hf : t.fault = none)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg t p = .ok (.pred c))
    (ha : readValue L g t 32 a = .ok (.bits 32 va))
    (hb : readValue L g t 32 b = .ok (.bits 32 vb)) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (if c = true then va else vb)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil, execLocal_selp (by rfl)]
  simp only [execMove, hp, bind, Except.bind]
  cases c <;> simp [DType.width, ha, hb, Value.bytes, pure, Except.pure]

private theorem sB_execInstr_selp_b32_mk {L : Launch} {g pc sub d p : Nat} {a b : Opnd}
    {m : List (Nat × Value)} {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value}
    {c : Bool} {va vb : BitVec 64}
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok (.bits 32 va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok (.bits 32 vb)) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ =
      some ⟨pc + 1, toRegsOver (insReg d (.bits 32 (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ := by
  rw [sB_execInstr_selp_b32 rfl hloc hp ha hb]
  simp only [PTX.next, setReg_mk_toRegsOver]

private theorem sB_execPath_cons_selp {L : Launch} {g pc pc0 sub d p : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {c : Bool} {va vb : BitVec 64}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok (.bits 32 va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok (.bits 32 vb))
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' :=
  (execPath_cons_some hpc (sB_execInstr_selp_b32_mk hloc hp ha hb)).trans hrest

private theorem sB_if_pos {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem sB_if_neg {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private theorem sB_natCast_ne (a b : Nat) : ((a : Int) ≠ (b : Int)) ↔ (a ≠ b) :=
  not_congr Int.ofNat_inj

private theorem sB_mod32_mod64 (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 :=
  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

private theorem sB_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  simp [truncBits]

private theorem sB_execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sB_if_pos hc]; exact h

private theorem sB_execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  rw [sB_if_neg hc]; exact h

private theorem sB_toSigned32_mod (n : Nat) :
    toSigned 32 (BitVec.ofNat 64 (n % 4294967296)) = toSigned 32 (BitVec.ofNat 64 n) := by
  simp only [toSigned, BitVec.toNat_ofNat, Nat.reducePow, sB_mod32_mod64]
  have h : n % 18446744073709551616 % 4294967296 = n % 4294967296 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  simp only [Nat.mod_mod, h]

private theorem sB_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, Nat.reducePow, sB_mod32_mod64, Nat.mod_mod]

private theorem sB_not_le_32_24 : ¬(32 ≤ 24) := by decide
private theorem sB_not_ge_24_32 : ¬(24 ≥ 32) := by decide
private theorem sB_min_3_32 : min 3 32 = 3 := rfl
private theorem sB_min_4_32 : min 4 32 = 4 := rfl
private theorem sB_min_5_32 : min 5 32 = 5 := rfl
private theorem sB_min_6_32 : min 6 32 = 6 := rfl
private theorem sB_min_31_32 : min 31 32 = 31 := rfl
private theorem sB_min_8_32 : min 8 32 = 8 := rfl
private theorem sB_min_beq_max : (IntOp.min false == IntOp.max false) = false := rfl
private theorem sB_trunc32_ite (c : Prop) [Decidable c] (a b : BitVec 64) :
    truncBits 32 (if c then a else b) = if c then truncBits 32 a else truncBits 32 b := by
  split_ifs <;> rfl

local macro "sB_ep_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply sB_execPath_ite_true; on_goal 1 =>
               (simp_all [sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod, sB_toSigned32_trunc,
                  ge_iff_le, sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))
           | (apply sB_execPath_ite_false; on_goal 1 =>
               (simp_all [sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod, sB_toSigned32_trunc,
                  ge_iff_le, sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))))
      | (apply sB_execPath_cons_selp
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil,
             Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
             Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))


local macro "sB_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    (repeat sB_ep_step [$ts,*])
    try rfl))

/-- Close the `SiteRegs` residue of a scan postcondition. -/
local macro "sB_post" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    pcc_post [pcc_arith, Nat.mod_mod, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Int.reduceSub,
      sB_not_le_32_24, sB_not_ge_24_32, sB_min_31_32, sB_min_8_32, sB_min_beq_max,
      sB_trunc32_idem, Nat.cast_inj, Int.ofNat_inj, sB_natCast_ne, Int.ofNat_lt,
      Int.ofNat_le, Bool.false_eq_true, ↓reduceIte,
      b32, b64, w32, ctaW, laneW, paramW, headsW, addrU, addrS,
      r32, i32, add32, addi, sub32, mul32, mad32, min32, shrs, shru, shl, andi, xor32,
      not32, popc, scmp, scmpi, sel, ps1, psk, prefixOf, prefixD, partialAt,
      tilesOf, skipFirst, reqOf, skipLoop, tlOf, batchOf, chosen, votePred, $ts,*]
    all_goals (first
      | rfl
      | (simp_all [Option.some.injEq, Value.pred.injEq, skipFirst, skipLoop, scmp, scmpi,
           PTX.compare, laneW, paramW, ctaW, headsW, addi, reqOf, batchOf, r32, i32, pcc_arith,
           BitVec.toNat_ofNat, Nat.mod_mod, sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod,
           sB_toSigned32_trunc, ge_iff_le, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast,
           sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true,
           Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff, Bool.false_eq_true,
           ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt]
         (try grind)
         done))))

local macro "sB_regs" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [sB_regs0, sB_regs1, sB_regs2, sB_regs3] $[$loc]?)


private theorem sB_cta_succ_le {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) :
    scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false := by
  have hb := hp.block
  have hgr := hp.grid
  have hc : g / L.block < 2 ^ 31 - 1 := by
    have hth : g < L.grid * L.block := hg
    have : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
    omega
  simp only [scmp, addi, r32, i32, ctaW, truncBits, PTX.compare, toSigned, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt, Launch.oneDim_ctaidOf hp.cluster.2.2, Dim3.get]
  generalize g / L.block = c at hc ⊢
  have h1 : (1 % ((2 ^ 64 : ℕ) : ℤ)).toNat = 1 := by norm_num
  rw [h1]
  have hc' : c < 2 ^ 31 := by omega
  simp only [Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show c + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c + 1 < 2 ^ 32 by omega),
    show (1 : Nat) % 2 ^ 32 = 1 from rfl, show (1 : Nat) % 2 ^ 64 = 1 from rfl,
    show 2 ^ (32 - 1) = 2 ^ 31 from rfl, show c < 2 ^ 31 from hc', show c + 1 < 2 ^ 31 by omega,
    ite_true]
  simp

private theorem sB_regs4 :
    dstRegAt 226 = 7164 ∧ dstRegAt 283 = 7164 ∧ dstRegAt 1786 = 7189 ∧ dstRegAt 1843 = 7189 ∧
    dstRegAt 35 = 1062 ∧ dstRegAt 174 = 1072 ∧ dstRegAt 25 = 2535 ∧ dstRegAt 19 = 7506 ∧
    dstRegAt 1856 = 1177 ∧ mbarAddrAt 1866 = 2288 ∧ dstRegAt 26 = 1061 ∧ dstRegAt 4 = 1663 := by
  decide +kernel


local macro "sB_D" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [afterTotal, scanLate, scanExit, loopHead, loopOf, D.ite, batchOf,
    Bool.false_eq_true, ↓reduceIte, $ts,*])

local macro "sB_normr" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [batchOf, Bool.false_eq_true, ↓reduceIte, mul32, mad32, r32, headsW,
    paramW, ctaW, i32, addi, min32, reqOf, laneW] $[$loc]?)

local macro "sB_ep_step2" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    "[" cs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply sB_execPath_ite_true; on_goal 1 =>
               (simp only [sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod,
               sB_toSigned32_trunc, ge_iff_le, sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true',
               Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true,
               Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
               decide_eq_false_iff_not, Int.not_lt, Int.not_le, $cs,*]; done))
           | (apply sB_execPath_ite_false; on_goal 1 =>
               (simp only [sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod,
               sB_toSigned32_trunc, ge_iff_le, sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true',
               Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true,
               Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
               decide_eq_false_iff_not, Int.not_lt, Int.not_le, $cs,*]; done))
           | (apply sB_execPath_ite_true; on_goal 1 =>
               (simp_all [sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod,
               sB_toSigned32_trunc, ge_iff_le, sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true',
               Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true,
               Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
               decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))
           | (apply sB_execPath_ite_false; on_goal 1 =>
               (simp_all [sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod,
               sB_toSigned32_trunc, ge_iff_le, sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true',
               Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true,
               Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
               decide_eq_false_iff_not, Int.not_lt, Int.not_le]
                (try grind)
                done))))
      | (apply sB_execPath_cons_selp
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil,
             Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
             Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))


local macro "sB_run2" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    "[" cs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    (repeat sB_ep_step2 [$ts,*] [$cs,*])
    try rfl))

local macro "sB_cnorm" " at " h:ident : tactic =>
  `(tactic| (
    simp only [scmp, PTX.compare, mul32, mad32, r32, headsW, paramW, ctaW, i32, addi,
      min32, reqOf, laneW] at $h:ident
    try simp only [sB_mod32_mod64, sB_trunc32_idem, sB_toSigned32_mod,
      sB_toSigned32_trunc, ge_iff_le, sB_natCast_ne, Int.ofNat_inj, Bool.not_eq_true',
      Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true,
      Bool.or_eq_false_iff, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      decide_eq_false_iff_not, Int.not_lt, Int.not_le] at $h:ident))


private theorem sB_comp {p : Params} {L : Launch} {g w : Nat} {P1 : List (Nat × Instr)} {d : D}
    {u t1 : TState} (hc1 : checkCodeTable kernel P1)
    (hx1 : execPath Assumptions.all L g P1 u = some t1)
    (h2 : ∃ P2, checkCodeTable kernel P2 ∧ Lands (code p L g w) P2 d t1) :
    ∃ P, checkCodeTable kernel P ∧ Lands (code p L g w) P d u := by
  obtain ⟨P2, hc2, t', hx2, ha, hi⟩ := h2
  refine ⟨P1 ++ P2, Step.checkCodeTable_append hc1 hc2, t', ?_, ha, hi⟩
  rw [execPath_append, hx1, Option.bind_some, hx2]

/-- Registers live at the first-pass scan exit point (pc 288). -/
private abbrev sB_At288 (p : Params) (L : Launch) (g w : Nat) (gx cur tot pre tl : BitVec 64)
    (regs : Nat → Option Value) (cf : Option Bool) : Prop :=
  StartRegs p L g w ⟨288, regs, cf, 0, [], none⟩ ∧
  regs 7165 = some (w32 gx) ∧ regs 7166 = some (w32 cur) ∧ regs 7164 = some (w32 tot) ∧
  regs 7163 = some (w32 pre) ∧ regs 7162 = some (w32 tl) ∧
  regs 7136 = some (w32 (headsW p)) ∧ regs 1073 = some (w32 (laneW L g)) ∧
  regs 64 = some (.pred (skipFirst p L g)) ∧ regs 7170 = some (b32 p.batch)

/-- Registers live at the first-pass loop head (pc 234). -/
private abbrev sB_At234 (p : Params) (L : Launch) (g w : Nat) (grp acc tot pre tl : BitVec 64)
    (regs : Nat → Option Value) (cf : Option Bool) : Prop :=
  StartRegs p L g w ⟨234, regs, cf, 0, [], none⟩ ∧
  regs 7165 = some (w32 grp) ∧ regs 7160 = some (w32 acc) ∧ regs 7164 = some (w32 tot) ∧
  regs 7163 = some (w32 pre) ∧ regs 7162 = some (w32 tl) ∧
  regs 7136 = some (w32 (headsW p)) ∧ regs 1073 = some (w32 (laneW L g)) ∧
  regs 64 = some (.pred (skipFirst p L g)) ∧ regs 7170 = some (b32 p.batch) ∧
  regs 1075 = some (w32 (addi (ctaW L g) 1))

/-- Registers live at the second-pass scan exit point (pc 1848). -/
private abbrev sB_At1848 (p : Params) (L : Launch) (g w : Nat) (gx cur tot pre tl s q : BitVec 64)
    (regs : Nat → Option Value) (cf : Option Bool) : Prop :=
  StartRegs p L g w ⟨1848, regs, cf, 0, [], none⟩ ∧
  regs 7190 = some (w32 gx) ∧ regs 7191 = some (w32 cur) ∧ regs 7189 = some (w32 tot) ∧
  regs 7188 = some (w32 pre) ∧ regs 7187 = some (w32 tl) ∧
  regs 7137 = some (w32 (headsW p)) ∧ regs 1073 = some (w32 (laneW L g)) ∧
  regs 7145 = some (w32 (paramW p.batch)) ∧ regs 7179 = some (w32 s) ∧ regs 7180 = some (w32 q)

/-- Registers live at the second-pass loop head (pc 1794). -/
private abbrev sB_At1794 (p : Params) (L : Launch) (g w : Nat) (grp acc tot pre tl s q : BitVec 64)
    (regs : Nat → Option Value) (cf : Option Bool) : Prop :=
  StartRegs p L g w ⟨1794, regs, cf, 0, [], none⟩ ∧
  regs 7190 = some (w32 grp) ∧ regs 7185 = some (w32 acc) ∧ regs 7189 = some (w32 tot) ∧
  regs 7188 = some (w32 pre) ∧ regs 7187 = some (w32 tl) ∧
  regs 7137 = some (w32 (headsW p)) ∧ regs 1073 = some (w32 (laneW L g)) ∧
  regs 7145 = some (w32 (paramW p.batch)) ∧ regs 7179 = some (w32 s) ∧
  regs 7180 = some (w32 q) ∧ regs 1173 = some (w32 (addi (ctaW L g) 1))

/-- Hide a hypothesis from `simp_all`. -/
private def sB_Keep (P : Prop) : Prop := P

private theorem sB_exec_app {L : Launch} {g : Nat} {A B : List (Nat × Instr)} {u t1 t2 : TState}
    (h1 : execPath Assumptions.all L g A u = some t1)
    (h2 : execPath Assumptions.all L g B t1 = some t2) :
    execPath Assumptions.all L g (A ++ B) u = some t2 := by
  rw [execPath_append, h1, Option.bind_some, h2]

private theorem sB_up_first0 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .first 0, v, k⟩ := by
  have hc : kernel.code[206]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1714],
      [.reg 7162, .imm ((1 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_4
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .first 0, v, k⟩ ⟨206, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .first 1) { v with sc := { v.sc with u1 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 0) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, hu, -, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178⟩, -, h205, hval, htl, h193⟩ := hat
    sB_regs at hlane h178 h205 htl h193 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 htl h193 hval
    subst hflt hsub hacc
    have hpc : tpc = 206 := hpc
    have hval : regs 7162 = some (w32 (partialAt L g v.sc 0)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_52, Paths1.path_entry_52_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_52]
      sB_run [hval, hlane, h178, h205, htl, h193]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, htl, h193]

private theorem sB_up_first1 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .first 1, v, k⟩ := by
  have hc : kernel.code[210]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1717],
      [.reg 1716, .imm ((2 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_5
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .first 1, v, k⟩ ⟨210, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .first 2) { v with sc := { v.sc with u2 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 1) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, hu, -, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178⟩, -, h205, hval, htl, h193⟩ := hat
    sB_regs at hlane h178 h205 htl h193 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 htl h193 hval
    subst hflt hsub hacc
    have hpc : tpc = 210 := hpc
    have hval : regs 1716 = some (w32 (partialAt L g v.sc 1)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_53, Paths1.path_entry_53_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_53]
      sB_run [hval, hlane, h178, h205, htl, h193]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, htl, h193]

private theorem sB_up_first2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .first 2, v, k⟩ := by
  have hc : kernel.code[214]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1720],
      [.reg 1719, .imm ((4 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_6
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .first 2, v, k⟩ ⟨214, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .first 3) { v with sc := { v.sc with u4 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 2) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, hu, -, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178⟩, -, h205, hval, htl, h193⟩ := hat
    sB_regs at hlane h178 h205 htl h193 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 htl h193 hval
    subst hflt hsub hacc
    have hpc : tpc = 214 := hpc
    have hval : regs 1719 = some (w32 (partialAt L g v.sc 2)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_54, Paths1.path_entry_54_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_54]
      sB_run [hval, hlane, h178, h205, htl, h193]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, htl, h193]

private theorem sB_up_first3 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .first 3, v, k⟩ := by
  have hc : kernel.code[218]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1723],
      [.reg 1722, .imm ((8 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_7
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .first 3, v, k⟩ ⟨218, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .first 4) { v with sc := { v.sc with u8 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 3) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, hu, -, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178⟩, -, h205, hval, htl, h193⟩ := hat
    sB_regs at hlane h178 h205 htl h193 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 htl h193 hval
    subst hflt hsub hacc
    have hpc : tpc = 218 := hpc
    have hval : regs 1722 = some (w32 (partialAt L g v.sc 3)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_55, Paths1.path_entry_55_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_55]
      sB_run [hval, hlane, h178, h205, htl, h193]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, htl, h193]

private theorem sB_up_first4 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .first 4, v, k⟩ := by
  have hc : kernel.code[222]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1726],
      [.reg 1725, .imm ((16 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_8
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .first 4, v, k⟩ ⟨222, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.total .first) { v with sc := { v.sc with u16 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 4) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, hu, -, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178⟩, -, h205, hval, htl, h193⟩ := hat
    sB_regs at hlane h178 h205 htl h193 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 htl h193 hval
    subst hflt hsub hacc
    have hpc : tpc = 222 := hpc
    have hval : regs 1725 = some (w32 (partialAt L g v.sc 4)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_56, Paths1.path_entry_56_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_56]
      sB_run [hval, hlane, h178, h205, htl, h193]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, htl, h193]

private theorem sB_up_loop0 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop 0, v, k⟩ := by
  have hc : kernel.code[268]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1735],
      [.reg 7162, .imm ((1 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_11
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop 0, v, k⟩ ⟨268, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop 1) { v with sc := { v.sc with u1 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 0) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -, p263, p264,
        p265, p266, p267, hval, htl⟩ := hat
    sB_regs at hlane h178 h205 h231 h239 h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 h231 h239
    simp only at h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    subst hflt hsub hacc
    have hpc : tpc = 268 := hpc
    have hval : regs 7162 = some (w32 (partialAt L g v.sc 0)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_66, Paths1.path_entry_66_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_66]
      sB_run [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265, p266, p267,
          htl]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_, ?_,
          ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265,
          p266, p267, htl]

private theorem sB_up_loop1 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop 1, v, k⟩ := by
  have hc : kernel.code[271]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1738],
      [.reg 1737, .imm ((2 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_12
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop 1, v, k⟩ ⟨271, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop 2) { v with sc := { v.sc with u2 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 1) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -, p263, p264,
        p265, p266, p267, hval, htl⟩ := hat
    sB_regs at hlane h178 h205 h231 h239 h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 h231 h239
    simp only at h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    subst hflt hsub hacc
    have hpc : tpc = 271 := hpc
    have hval : regs 1737 = some (w32 (partialAt L g v.sc 1)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_67, Paths1.path_entry_67_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_67]
      sB_run [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265, p266, p267,
          htl]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_, ?_,
          ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265,
          p266, p267, htl]

private theorem sB_up_loop2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop 2, v, k⟩ := by
  have hc : kernel.code[274]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1741],
      [.reg 1740, .imm ((4 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_13
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop 2, v, k⟩ ⟨274, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop 3) { v with sc := { v.sc with u4 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 2) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -, p263, p264,
        p265, p266, p267, hval, htl⟩ := hat
    sB_regs at hlane h178 h205 h231 h239 h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 h231 h239
    simp only at h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    subst hflt hsub hacc
    have hpc : tpc = 274 := hpc
    have hval : regs 1740 = some (w32 (partialAt L g v.sc 2)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_68, Paths1.path_entry_68_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_68]
      sB_run [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265, p266, p267,
          htl]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_, ?_,
          ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265,
          p266, p267, htl]

private theorem sB_up_loop3 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop 3, v, k⟩ := by
  have hc : kernel.code[277]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1744],
      [.reg 1743, .imm ((8 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_14
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop 3, v, k⟩ ⟨277, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop 4) { v with sc := { v.sc with u8 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 3) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -, p263, p264,
        p265, p266, p267, hval, htl⟩ := hat
    sB_regs at hlane h178 h205 h231 h239 h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 h231 h239
    simp only at h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    subst hflt hsub hacc
    have hpc : tpc = 277 := hpc
    have hval : regs 1743 = some (w32 (partialAt L g v.sc 3)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_69, Paths1.path_entry_69_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_69]
      sB_run [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265, p266, p267,
          htl]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_, ?_,
          ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265,
          p266, p267, htl]

private theorem sB_up_loop4 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop 4, v, k⟩ := by
  have hc : kernel.code[280]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 1747],
      [.reg 1746, .imm ((16 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_15
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop 4, v, k⟩ ⟨280, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.total .loop) { v with sc := { v.sc with u16 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 4) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -, p263, p264,
        p265, p266, p267, hval, htl⟩ := hat
    sB_regs at hlane h178 h205 h231 h239 h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h178 h205 h231 h239
    simp only at h233 h229 h193 p263 p264 p265 p266 p267 htl hval
    subst hflt hsub hacc
    have hpc : tpc = 280 := hpc
    have hval : regs 1746 = some (w32 (partialAt L g v.sc 4)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_70, Paths1.path_entry_70_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_70]
      sB_run [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265, p266, p267,
          htl]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_, ?_, ?_, ?_,
          ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h178, h205, h231, h239, h233, h229, h193, p263, p264, p265,
          p266, p267, htl]

private theorem sB_up_second0 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .second 0, v, k⟩ := by
  have hc : kernel.code[1771]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2246],
      [.reg 7187, .imm ((1 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_212
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .second 0, v, k⟩ ⟨1771, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .second 1) { v with sc := { v.sc with u1 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 0) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h193⟩, hring, h1765, p1766, p1767, p1768, p1769,
        p1770, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h193 h1765 p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h193 h1765
    simp only at p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1771 := hpc
    have hval : regs 7187 = some (w32 (partialAt L g v.sc 0)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_383, Paths1.path_entry_383_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_383]
      sB_run [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl,
          hr1, hr2]

private theorem sB_up_second1 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .second 1, v, k⟩ := by
  have hc : kernel.code[1774]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2249],
      [.reg 2248, .imm ((2 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_213
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .second 1, v, k⟩ ⟨1774, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .second 2) { v with sc := { v.sc with u2 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 1) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h193⟩, hring, h1765, p1766, p1767, p1768, p1769,
        p1770, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h193 h1765 p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h193 h1765
    simp only at p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1774 := hpc
    have hval : regs 2248 = some (w32 (partialAt L g v.sc 1)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_384, Paths1.path_entry_384_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_384]
      sB_run [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl,
          hr1, hr2]

private theorem sB_up_second2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .second 2, v, k⟩ := by
  have hc : kernel.code[1777]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2252],
      [.reg 2251, .imm ((4 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_214
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .second 2, v, k⟩ ⟨1777, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .second 3) { v with sc := { v.sc with u4 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 2) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h193⟩, hring, h1765, p1766, p1767, p1768, p1769,
        p1770, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h193 h1765 p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h193 h1765
    simp only at p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1777 := hpc
    have hval : regs 2251 = some (w32 (partialAt L g v.sc 2)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_385, Paths1.path_entry_385_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_385]
      sB_run [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl,
          hr1, hr2]

private theorem sB_up_second3 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .second 3, v, k⟩ := by
  have hc : kernel.code[1780]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2255],
      [.reg 2254, .imm ((8 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_215
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .second 3, v, k⟩ ⟨1780, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .second 4) { v with sc := { v.sc with u8 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 3) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h193⟩, hring, h1765, p1766, p1767, p1768, p1769,
        p1770, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h193 h1765 p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h193 h1765
    simp only at p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1780 := hpc
    have hval : regs 2254 = some (w32 (partialAt L g v.sc 3)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_386, Paths1.path_entry_386_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_386]
      sB_run [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl,
          hr1, hr2]

private theorem sB_up_second4 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .second 4, v, k⟩ := by
  have hc : kernel.code[1783]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2258],
      [.reg 2257, .imm ((16 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_216
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .second 4, v, k⟩ ⟨1783, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.total .second) { v with sc := { v.sc with u16 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 4) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h193⟩, hring, h1765, p1766, p1767, p1768, p1769,
        p1770, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h193 h1765 p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h193 h1765
    simp only at p1766 p1767 p1768 p1769 p1770 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1783 := hpc
    have hval : regs 2257 = some (w32 (partialAt L g v.sc 4)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_387, Paths1.path_entry_387_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_387]
      sB_run [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h193, h1765, p1766, p1767, p1768, p1769, p1770, htl,
          hr1, hr2]

private theorem sB_up_loop20 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop2 0, v, k⟩ := by
  have hc : kernel.code[1828]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2267],
      [.reg 7187, .imm ((1 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_219
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop2 0, v, k⟩ ⟨1828, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop2 1) { v with sc := { v.sc with u1 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 0) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring, p1823,
        p1824, p1825, p1826, p1827, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 p1823
    sB_regs at p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h1765 h1791 h1799 h1793
    simp only at h1789 p1823 p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1828 := hpc
    have hval : regs 7187 = some (w32 (partialAt L g v.sc 0)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_397, Paths1.path_entry_397_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_397]
      sB_run [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824, p1825, p1826,
          p1827, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824,
          p1825, p1826, p1827, htl, hr1, hr2]

private theorem sB_up_loop21 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop2 1, v, k⟩ := by
  have hc : kernel.code[1831]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2270],
      [.reg 2269, .imm ((2 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_220
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop2 1, v, k⟩ ⟨1831, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop2 2) { v with sc := { v.sc with u2 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 1) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring, p1823,
        p1824, p1825, p1826, p1827, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 p1823
    sB_regs at p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h1765 h1791 h1799 h1793
    simp only at h1789 p1823 p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1831 := hpc
    have hval : regs 2269 = some (w32 (partialAt L g v.sc 1)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_398, Paths1.path_entry_398_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_398]
      sB_run [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824, p1825, p1826,
          p1827, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824,
          p1825, p1826, p1827, htl, hr1, hr2]

private theorem sB_up_loop22 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop2 2, v, k⟩ := by
  have hc : kernel.code[1834]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2273],
      [.reg 2272, .imm ((4 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_221
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop2 2, v, k⟩ ⟨1834, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop2 3) { v with sc := { v.sc with u4 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 2) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring, p1823,
        p1824, p1825, p1826, p1827, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 p1823
    sB_regs at p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h1765 h1791 h1799 h1793
    simp only at h1789 p1823 p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1834 := hpc
    have hval : regs 2272 = some (w32 (partialAt L g v.sc 2)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_399, Paths1.path_entry_399_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_399]
      sB_run [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824, p1825, p1826,
          p1827, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824,
          p1825, p1826, p1827, htl, hr1, hr2]

private theorem sB_up_loop23 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop2 3, v, k⟩ := by
  have hc : kernel.code[1837]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2276],
      [.reg 2275, .imm ((8 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_222
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop2 3, v, k⟩ ⟨1837, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.up .loop2 4) { v with sc := { v.sc with u8 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 3) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring, p1823,
        p1824, p1825, p1826, p1827, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 p1823
    sB_regs at p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h1765 h1791 h1799 h1793
    simp only at h1789 p1823 p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1837 := hpc
    have hval : regs 2275 = some (w32 (partialAt L g v.sc 3)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_400, Paths1.path_entry_400_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_400]
      sB_run [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824, p1825, p1826,
          p1827, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824,
          p1825, p1826, p1827, htl, hr1, hr2]

private theorem sB_up_loop24 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {v : V} {k : Fin 2} : SAt (code p L g w) ⟨.up .loop2 4, v, k⟩ := by
  have hc : kernel.code[1840]? = some ⟨none, .warp ⟨.shfl .up, some (.int .b 32), [some 2279],
      [.reg 2278, .imm ((16 : Nat) : Int), .imm ((0 : Nat) : Int)], some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_223
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.up .loop2 4, v, k⟩ ⟨1840, .shfl .up a bb cc recv ok⟩ =
      word32 recv (fun x => D.mk' (.total .loop2) { v with sc := { v.sc with u16 := x } }) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 4) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := hat
    sB_regs at hu; exact hu
  · intro t x hat _ hsub hacc
    obtain ⟨hpc, hflt, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring, p1823,
        p1824, p1825, p1826, p1827, hval, htl⟩ := hat
    obtain ⟨hr1, hr2⟩ := hring rfl
    sB_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 p1823
    sB_regs at p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    simp only at hpc hflt hsub hacc hlane h1744 h1765 h1791 h1799 h1793
    simp only at h1789 p1823 p1824 p1825 p1826 p1827 htl hr1 hr2 hval
    subst hflt hsub hacc
    have hpc : tpc = 1840 := hpc
    have hval : regs 2278 = some (w32 (partialAt L g v.sc 4)) := hval
    subst hpc
    refine ⟨Paths1.path_entry_401, Paths1.path_entry_401_ok, ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
    · dsimp only [Paths1.path_entry_401]
      sB_run [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824, p1825, p1826,
          p1827, htl, hr1, hr2]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sB_regs
      all_goals sB_post [hval, hlane, h1744, h1765, h1791, h1799, h1793, h1789, p1823, p1824,
          p1825, p1826, p1827, htl, hr1, hr2]

theorem stepAt_up {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {sc : Scan} {j : Fin 5} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.up sc j, v, k⟩ := by
  cases sc <;> fin_cases j
  · exact sB_up_first0 hp
  · exact sB_up_first1 hp
  · exact sB_up_first2 hp
  · exact sB_up_first3 hp
  · exact sB_up_first4 hp
  · exact sB_up_loop0 hp
  · exact sB_up_loop1 hp
  · exact sB_up_loop2 hp
  · exact sB_up_loop3 hp
  · exact sB_up_loop4 hp
  · exact sB_up_second0 hp
  · exact sB_up_second1 hp
  · exact sB_up_second2 hp
  · exact sB_up_second3 hp
  · exact sB_up_second4 hp
  · exact sB_up_loop20 hp
  · exact sB_up_loop21 hp
  · exact sB_up_loop22 hp
  · exact sB_up_loop23 hp
  · exact sB_up_loop24 hp


private theorem sB_seg_x355_e {p : Params} {L : Launch} {g w : Nat}
    {gx cur tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At288 p L g w gx cur tot pre tl regs cf)
    (hc : scmp .ge .s gx (BitVec.ofNat 64 p.batch) = true) :
    ∃ r1, execPath Assumptions.all L g Paths1.path_entry_73 ⟨288, regs, cf, 0, [], none⟩ =
      some ⟨355, r1, cf, 0, [], none⟩ ∧ StartRegs p L g w ⟨355, r1, cf, 0, [], none⟩ ∧
      r1 771 = some (.pred false) := by
  obtain ⟨hst, hgx, -, -, -, -, -, -, -, hbat⟩ := hat
  have hc' := hc
  sB_cnorm at hc'
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    dsimp only [Paths1.path_entry_73]
    sB_run2 [hgx, hbat, hc'] [hc']
  · exact startRegs_over hst
  · sB_post []

private theorem sB_seg_r80 {p : Params} {L : Launch} {g w : Nat}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨355, regs, cf, 0, [], none⟩) (h771 : regs 771 = some (.pred false)) :
    ∃ r1, execPath Assumptions.all L g Paths1.path_entry_80 ⟨355, regs, cf, 0, [], none⟩ =
      some ⟨1862, r1, cf, 0, [], none⟩ ∧ StartRegs p L g w ⟨1862, r1, cf, 0, [], none⟩ ∧
      r1 7179 = some (w32 (i32 0)) ∧ r1 7180 = some (w32 (i32 1)) ∧
      r1 7192 = some (w32 (i32 1)) := by
  obtain ⟨h1061, h1062, -, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1663 h2535
  apply Exists.intro; refine ⟨?_, ?_⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    dsimp only [Paths1.path_entry_80]
    sB_run2 [h1061, h1062, h1663, h2535, h771] []
  · clear h1061 h1663 h771
    refine ⟨startRegs_over hst, ?_, ?_, ?_⟩
    all_goals sB_post []

private theorem sB_seg_dw0 {p : Params} {L : Launch} {g w : Nat} {V : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨1862, regs, cf, 0, [], none⟩)
    (hs : regs 7179 = some (w32 (i32 0))) (hq : regs 7180 = some (w32 (i32 1)))
    (hqp : regs 7192 = some (w32 (i32 1))) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.dw 0) (drain0 V)) ⟨1862, regs, cf, 0, [], none⟩ := by
  obtain ⟨-, h1062, -, -, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -⟩ := id hst
  simp only [sB_regs4] at h1062 h2535
  refine ⟨Paths1.path_entry_408, Paths1.path_entry_408_ok, ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    dsimp only [Paths1.path_entry_408]
    sB_run2 [h1062, h2535, hs, hq, hqp] []
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_regs
    all_goals sB_post [h1062, h2535, hs, hq, hqp, emptyAt, sbW, drain0]

private theorem sB_seg_dw_e {p : Params} {L : Launch} {g w : Nat} {V : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hst : StartRegs p L g w ⟨355, regs, cf, 0, [], none⟩) (h771 : regs 771 = some (.pred false)) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.dw 0) (drain0 V)) ⟨355, regs, cf, 0, [], none⟩ := by
  obtain ⟨r1, hx, hst1, hs, hq, hqp⟩ := sB_seg_r80 hst h771
  exact sB_comp Paths1.path_entry_80_ok hx (sB_seg_dw0 hst1 hs hq hqp)

private theorem sB_seg_xd_e {p : Params} {L : Launch} {g w : Nat} {V : V}
    {gx cur tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At288 p L g w gx cur tot pre tl regs cf)
    (hc : scmp .ge .s gx (BitVec.ofNat 64 p.batch) = true) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.dw 0) (drain0 V)) ⟨288, regs, cf, 0, [], none⟩ := by
  obtain ⟨r1, hx, hst, h771⟩ := sB_seg_x355_e hat hc
  exact sB_comp Paths1.path_entry_73_ok hx (sB_seg_dw_e hst h771)

private theorem sB_seg_xv_e {p : Params} {L : Launch} {g w : Nat} {V : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At288 p L g w V.sc.gx V.sc.cur V.sc.tot (prefixD L g V.sc) V.sc.tl regs cf)
    (hc : ¬scmp .ge .s V.sc.gx (BitVec.ofNat 64 p.batch) = true) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.vote false) V) ⟨288, regs, cf, 0, [], none⟩ := by
  obtain ⟨hst, hgx, hcur, htot, hpre, htl, hhd, hlane, h193, hbat⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  refine ⟨Paths1.path_entry_73 ++ Paths1.path_entry_74,
      (Step.checkCodeTable_append Paths1.path_entry_73_ok Paths1.path_entry_74_ok), ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · dsimp only [Paths1.path_entry_73]
      sB_run2 [hgx, hcur, htot, hpre, htl, hhd, hlane, h193, hbat, h1061, h1062, h1072, h1663,
          h2535, h7506, hc']
        [hc']
    · dsimp only [Paths1.path_entry_74]
      sB_run2 [hgx, hcur, htot, hpre, htl, hhd, hlane, h193, hbat, h1061, h1062, h1072, h1663,
          h2535, h7506, hc']
        [hc']
  · clear hc hc'
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_regs
    all_goals sB_post [hgx, hcur, htot, hpre, htl, hhd, hlane, h193, hbat, h1061, h1062, h1072,
        h1663, h2535, h7506]

private theorem sB_seg_hx_e {p : Params} {L : Launch} {g w : Nat}
    {grp acc tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At234 p L g w grp acc tot pre tl regs cf)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hc : scmp .ge .s (addi grp 31) (BitVec.ofNat 64 p.batch) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_59 ++ Paths1.path_entry_72) ⟨234, regs,
        cf, 0, [], none⟩ =
      some ⟨288, r1, cf, 0, [],
          none⟩ ∧ sB_At288 p L g w (min32 (addi grp 31) (BitVec.ofNat 64 p.batch)) (addi (ctaW L
              g) 1) tot pre tl r1 cf := by
  obtain ⟨hst, hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  have hle' := hle
  sB_cnorm at hle'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · dsimp only [Paths1.path_entry_59]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hle']
        [hc', hle']
    · dsimp only [Paths1.path_entry_72]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hle']
        [hc', hle']
  · clear hc hc' hle hle'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062,
        h1072, h1663, h2535, h7506]

private theorem sB_seg_hd_e {p : Params} {L : Launch} {g w : Nat} {V : V}
    {tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At234 p L g w V.sc.grp V.sc.acc tot pre tl regs cf)
    (hc : ¬scmp .ge .s (addi V.sc.grp 31) (BitVec.ofNat 64 p.batch) = true)
    (hc2 : scmp .gt .s (reqOf L g V.sc.grp) (BitVec.ofNat 64 p.batch) = true) (hw0 : V.sc.w = i32
        0) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.down .loop) V)
        ⟨234, regs, cf, 0, [], none⟩ := by
  obtain ⟨hst, hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  have hc2' := hc2
  sB_cnorm at hc2'
  refine ⟨Paths1.path_entry_59 ++ Paths1.path_entry_60 ++ Paths1.path_entry_62,
      (Step.checkCodeTable_append (Step.checkCodeTable_append Paths1.path_entry_59_ok
          Paths1.path_entry_60_ok) Paths1.path_entry_62_ok), ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · apply sB_exec_app
      · dsimp only [Paths1.path_entry_59]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
      · dsimp only [Paths1.path_entry_60]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
    · dsimp only [Paths1.path_entry_62]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hc2']
        [hc', hc2']
  · clear hc hc' hc2 hc2'
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_, ?_⟩
    all_goals sB_regs
    all_goals (try rw [hw0])
    all_goals sB_post [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062,
        h1072, h1663, h2535, h7506, WordAddrRegs]

private theorem sB_seg_hw_e {p : Params} {L : Launch} {g w : Nat} {V : V}
    {tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At234 p L g w V.sc.grp V.sc.acc tot pre tl regs cf)
    (hc : ¬scmp .ge .s (addi V.sc.grp 31) (BitVec.ofNat 64 p.batch) = true)
    (hc2 : ¬scmp .gt .s (reqOf L g V.sc.grp) (BitVec.ofNat 64 p.batch) = true) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.word .loop) V)
        ⟨234, regs, cf, 0, [], none⟩ := by
  obtain ⟨hst, hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  have hc2' := hc2
  sB_cnorm at hc2'
  refine ⟨Paths1.path_entry_59 ++ Paths1.path_entry_60 ++ Paths1.path_entry_61,
      (Step.checkCodeTable_append (Step.checkCodeTable_append Paths1.path_entry_59_ok
          Paths1.path_entry_60_ok) Paths1.path_entry_61_ok), ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · apply sB_exec_app
      · dsimp only [Paths1.path_entry_59]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
      · dsimp only [Paths1.path_entry_60]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
    · dsimp only [Paths1.path_entry_61]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hc2']
        [hc', hc2']
  · clear hc hc' hc2 hc2'
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by decide), ?_⟩
    all_goals sB_regs
    all_goals sB_post [hgrp, hacc, htot, hpre, htl, hhd, hlane, h193, hbat, hc1, h1061, h1062,
        h1072, h1663, h2535, h7506, WordAddrRegs]

private theorem sB_seg_xd_l {p : Params} {L : Launch} {g w : Nat} {V : V}
    {gx cur tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At1848 p L g w gx cur tot pre tl V.slot V.par regs cf)
    (hc : scmp .ge .s gx (paramW p.batch) = true) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.dw 0) { V with qp := i32 0 }) ⟨1848, regs, cf, 0, [],
          none⟩ := by
  obtain ⟨hst, hgx, hcur, htot, hpre, htl, hhd, hlane, hbat, hs, hq⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  refine ⟨Paths1.path_entry_404 ++ Paths1.path_entry_408,
      (Step.checkCodeTable_append Paths1.path_entry_404_ok Paths1.path_entry_408_ok), ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · dsimp only [Paths1.path_entry_404]
      sB_run2 [hgx, hcur, htot, hpre, htl, hhd, hlane, hbat, hs, hq, h1061, h1062, h1072, h1663,
          h2535, h7506, hc']
        [hc']
    · dsimp only [Paths1.path_entry_408]
      sB_run2 [hgx, hcur, htot, hpre, htl, hhd, hlane, hbat, hs, hq, h1061, h1062, h1072, h1663,
          h2535, h7506, hc']
        [hc']
  · clear hc hc' hgx hcur htot hpre htl hhd hlane hbat h1061 h1072 h1663 h7506
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_regs
    all_goals sB_post [h1062, h2535, hs, hq, emptyAt, sbW, drain0]

private theorem sB_seg_xv_l {p : Params} {L : Launch} {g w : Nat} {V : V}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At1848 p L g w V.sc.gx V.sc.cur V.sc.tot (prefixD L g V.sc) V.sc.tl V.slot V.par
        regs cf)
    (hc : ¬scmp .ge .s V.sc.gx (paramW p.batch) = true) (hq0 : V.qp = i32 0) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.vote true) V) ⟨1848, regs, cf, 0, [], none⟩ := by
  obtain ⟨hst, hgx, hcur, htot, hpre, htl, hhd, hlane, hbat, hs, hq⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  refine ⟨Paths1.path_entry_404 ++ Paths1.path_entry_405,
      (Step.checkCodeTable_append Paths1.path_entry_404_ok Paths1.path_entry_405_ok), ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · dsimp only [Paths1.path_entry_404]
      sB_run2 [hgx, hcur, htot, hpre, htl, hhd, hlane, hbat, hs, hq, h1061, h1062, h1072, h1663,
          h2535, h7506, hc']
        [hc']
    · dsimp only [Paths1.path_entry_405]
      sB_run2 [hgx, hcur, htot, hpre, htl, hhd, hlane, hbat, hs, hq, h1061, h1062, h1072, h1663,
          h2535, h7506, hc']
        [hc']
  · clear hc hc'
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals sB_regs
    all_goals (try rw [hq0])
    all_goals sB_post [hgx, hcur, htot, hpre, htl, hhd, hlane, hbat, hs, hq, h1061, h1062, h1072,
        h1663, h2535, h7506]

private theorem sB_seg_hx_l {p : Params} {L : Launch} {g w : Nat} {s q : BitVec 64}
    {grp acc tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At1794 p L g w grp acc tot pre tl s q regs cf)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hc : scmp .ge .s (addi grp 31) (paramW p.batch) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_390 ++ Paths1.path_entry_403) ⟨1794,
        regs, cf, 0, [], none⟩ =
      some ⟨1848, r1, cf, 0, [],
          none⟩ ∧ sB_At1848 p L g w (min32 (addi grp 31) (paramW p.batch)) (addi (ctaW L g) 1) tot
              pre tl s q r1 cf := by
  obtain ⟨hst, hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  have hle' := hle
  sB_cnorm at hle'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · dsimp only [Paths1.path_entry_390]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hle']
        [hc', hle']
    · dsimp only [Paths1.path_entry_403]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hle']
        [hc', hle']
  · clear hc hc' hle hle'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062,
        h1072, h1663, h2535, h7506]

private theorem sB_seg_hd_l {p : Params} {L : Launch} {g w : Nat} {V : V}
    {tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At1794 p L g w V.sc.grp V.sc.acc tot pre tl V.slot V.par regs cf)
    (hc : ¬scmp .ge .s (addi V.sc.grp 31) (paramW p.batch) = true)
    (hc2 : scmp .gt .s (reqOf L g V.sc.grp) (paramW p.batch) = true) (hw0 : V.sc.w = i32 0) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.down .loop2) V)
        ⟨1794, regs, cf, 0, [], none⟩ := by
  obtain ⟨hst, hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  have hc2' := hc2
  sB_cnorm at hc2'
  refine ⟨Paths1.path_entry_390 ++ Paths1.path_entry_391 ++ Paths1.path_entry_393,
      (Step.checkCodeTable_append (Step.checkCodeTable_append Paths1.path_entry_390_ok
          Paths1.path_entry_391_ok) Paths1.path_entry_393_ok), ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · apply sB_exec_app
      · dsimp only [Paths1.path_entry_390]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
      · dsimp only [Paths1.path_entry_391]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
    · dsimp only [Paths1.path_entry_393]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hc2']
        [hc', hc2']
  · clear hc hc' hc2 hc2'
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_, ?_⟩
    all_goals sB_regs
    all_goals (try rw [hw0])
    all_goals sB_post [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062,
        h1072, h1663, h2535, h7506, WordAddrRegs]

private theorem sB_seg_hw_l {p : Params} {L : Launch} {g w : Nat} {V : V}
    {tot pre tl : BitVec 64} {regs : Nat → Option Value} {cf : Option Bool}
    (hat : sB_At1794 p L g w V.sc.grp V.sc.acc tot pre tl V.slot V.par regs cf)
    (hc : ¬scmp .ge .s (addi V.sc.grp 31) (paramW p.batch) = true)
    (hc2 : ¬scmp .gt .s (reqOf L g V.sc.grp) (paramW p.batch) = true) :
    ∃ P, checkCodeTable kernel P ∧
      Lands (code p L g w) P (D.mk' (.word .loop2) V)
        ⟨1794, regs, cf, 0, [], none⟩ := by
  obtain ⟨hst, hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  have hc' := hc
  sB_cnorm at hc'
  have hc2' := hc2
  sB_cnorm at hc2'
  refine ⟨Paths1.path_entry_390 ++ Paths1.path_entry_391 ++ Paths1.path_entry_392,
      (Step.checkCodeTable_append (Step.checkCodeTable_append Paths1.path_entry_390_ok
          Paths1.path_entry_391_ok) Paths1.path_entry_392_ok), ?_⟩
  apply Exists.intro; refine ⟨?_, ?_, Or.inl rfl⟩
  · rw [show regs = toRegsOver [] regs from rfl]
    apply sB_exec_app
    · apply sB_exec_app
      · dsimp only [Paths1.path_entry_390]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
      · dsimp only [Paths1.path_entry_391]
        sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
            h1663, h2535, h7506, hc', hc2']
          [hc', hc2']
    · dsimp only [Paths1.path_entry_392]
      sB_run2 [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062, h1072,
          h1663, h2535, h7506, hc', hc2']
        [hc', hc2']
  · clear hc hc' hc2 hc2'
    refine ⟨rfl, rfl, rfl, rfl, startRegs_over hst, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩, ?_⟩
    all_goals sB_regs
    all_goals sB_post [hgrp, hacc, htot, hpre, htl, hhd, hlane, hbat, hs, hq, hc1, h1061, h1062,
        h1072, h1663, h2535, h7506, WordAddrRegs]

private theorem sB_pre_first_x {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_57)
      ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨288, r1, cf, 0, [],
          none⟩ ∧ sB_At288 p L g w (i32 0) (mul32 x (headsW p)) x (partialAt L g v.sc 5) v.sc.tl
              r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h178⟩, -, h205, hval, htl, h193⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h178 h205 hval htl h193
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · dsimp only [Paths1.path_entry_57]
    sB_run2 [hlane, h178, h205, hval, htl, h193, h1061, h1062, h1072, h1663, h2535, h7506, h1']
      [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h178, h205, hval, htl, h193, h1061, h1062, h1072, h1663, h2535, h7506]


private theorem sB_pre_first_h {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_57 ++ Paths1.path_entry_58)
      ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨234, r1, cf, 0, [],
          none⟩ ∧ sB_At234 p L g w (i32 0) (mul32 x (headsW p)) x (partialAt L g v.sc 5) v.sc.tl
              r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h178⟩, -, h205, hval, htl, h193⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h178 h205 hval htl h193
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · apply sB_exec_app
    · dsimp only [Paths1.path_entry_57]
      sB_run2 [hlane, h178, h205, hval, htl, h193, h1061, h1062, h1072, h1663, h2535, h7506, h1']
        [h1']
    · dsimp only [Paths1.path_entry_58]
      sB_run2 [hlane, h178, h205, hval, htl, h193, h1061, h1062, h1072, h1663, h2535, h7506, h1']
        [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h178, h205, hval, htl, h193, h1061, h1062, h1072, h1663, h2535, h7506]


private theorem sB_pre_loop_x {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (h1 : ¬scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_71 ++ Paths1.path_entry_72)
      ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨288, r1, cf, 0, [],
          none⟩ ∧ sB_At288 p L g w (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) (mad32 x
              (headsW p) v.sc.acc) x (partialAt L g v.sc 5) v.sc.tl r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -, p263, p264, p265,
      p266, p267, hval, htl⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h178 h205 h231 h239 h233 h229 h193 hval htl
  sB_normr at h229 h239 h231 h233
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · apply sB_exec_app
    · dsimp only [Paths1.path_entry_71]
      sB_run2 [hlane, h178, h205, h231, h239, h233, h229, h193, hval, htl, h1061, h1062, h1072,
          h1663, h2535, h7506, h1']
        [h1']
    · dsimp only [Paths1.path_entry_72]
      sB_run2 [hlane, h178, h205, h231, h239, h233, h229, h193, hval, htl, h1061, h1062, h1072,
          h1663, h2535, h7506, h1']
        [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h178, h205, h231, h239, h233, h229, h193, hval, htl, h1061, h1062,
        h1072, h1663, h2535, h7506]


private theorem sB_pre_loop_h {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_71 ++ Paths1.path_entry_72)
      ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨234, r1, cf, 0, [],
          none⟩ ∧ sB_At234 p L g w (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) (mad32 x
              (headsW p) v.sc.acc) x (partialAt L g v.sc 5) v.sc.tl r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h178, h205, h231, h239, h233, h229, h193⟩, -, p263, p264, p265,
      p266, p267, hval, htl⟩ := hat
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h178 h205 h231 h239 h233 h229 h193 hval htl
  sB_normr at h229 h239 h231 h233
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · apply sB_exec_app
    · dsimp only [Paths1.path_entry_71]
      sB_run2 [hlane, h178, h205, h231, h239, h233, h229, h193, hval, htl, h1061, h1062, h1072,
          h1663, h2535, h7506, h1']
        [h1']
    · dsimp only [Paths1.path_entry_72]
      sB_run2 [hlane, h178, h205, h231, h239, h233, h229, h193, hval, htl, h1061, h1062, h1072,
          h1663, h2535, h7506, h1']
        [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h178, h205, h231, h239, h233, h229, h193, hval, htl, h1061, h1062,
        h1072, h1663, h2535, h7506]


private theorem sB_pre_second_x {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_388)
      ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨1848, r1, cf, 0, [],
          none⟩ ∧ sB_At1848 p L g w (i32 0) (mul32 x (headsW p)) x (partialAt L g v.sc 5) v.sc.tl
              v.slot v.par r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h1744, h193⟩, hring, h1765, p1766, p1767, p1768, p1769, p1770,
      hval, htl⟩ := hat
  obtain ⟨hr1, hr2⟩ := hring rfl
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h1744 h193 h1765 hval htl hr1 hr2
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · dsimp only [Paths1.path_entry_388]
    sB_run2 [hlane, h1744, h193, h1765, hval, htl, hr1, hr2, h1061, h1062, h1072, h1663, h2535,
        h7506, h1']
      [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h1744, h193, h1765, hval, htl, hr1, hr2, h1061, h1062, h1072, h1663,
        h2535, h7506]


private theorem sB_pre_second_h {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_388 ++ Paths1.path_entry_389)
      ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨1794, r1, cf, 0, [],
          none⟩ ∧ sB_At1794 p L g w (i32 0) (mul32 x (headsW p)) x (partialAt L g v.sc 5) v.sc.tl
              v.slot v.par r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h1744, h193⟩, hring, h1765, p1766, p1767, p1768, p1769, p1770,
      hval, htl⟩ := hat
  obtain ⟨hr1, hr2⟩ := hring rfl
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h1744 h193 h1765 hval htl hr1 hr2
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · apply sB_exec_app
    · dsimp only [Paths1.path_entry_388]
      sB_run2 [hlane, h1744, h193, h1765, hval, htl, hr1, hr2, h1061, h1062, h1072, h1663, h2535,
          h7506, h1']
        [h1']
    · dsimp only [Paths1.path_entry_389]
      sB_run2 [hlane, h1744, h193, h1765, hval, htl, hr1, hr2, h1061, h1062, h1072, h1663, h2535,
          h7506, h1']
        [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h1744, h193, h1765, hval, htl, hr1, hr2, h1061, h1062, h1072, h1663,
        h2535, h7506]


private theorem sB_pre_loop2_x {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (h1 : ¬scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_402 ++ Paths1.path_entry_403)
      ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨1848, r1, cf, 0, [],
          none⟩ ∧ sB_At1848 p L g w (min32 (addi v.sc.grp 31) (paramW p.batch)) (mad32 x (headsW
              p) v.sc.acc) x (partialAt L g v.sc 5) v.sc.tl v.slot v.par r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring, p1823, p1824,
      p1825, p1826, p1827, hval, htl⟩ := hat
  obtain ⟨hr1, hr2⟩ := hring rfl
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 hval htl hr1 hr2
  sB_normr at h1789 h1799 h1791 h1793
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · apply sB_exec_app
    · dsimp only [Paths1.path_entry_402]
      sB_run2 [hlane, h1744, h1765, h1791, h1799, h1793, h1789, hval, htl, hr1, hr2, h1061, h1062,
          h1072, h1663, h2535, h7506, h1']
        [h1']
    · dsimp only [Paths1.path_entry_403]
      sB_run2 [hlane, h1744, h1765, h1791, h1799, h1793, h1789, hval, htl, hr1, hr2, h1061, h1062,
          h1072, h1663, h2535, h7506, h1']
        [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h1744, h1765, h1791, h1799, h1793, h1789, hval, htl, hr1, hr2,
        h1061, h1062, h1072, h1663, h2535, h7506]


private theorem sB_pre_loop2_h {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true) :
    ∃ r1, execPath Assumptions.all L g (Paths1.path_entry_402 ++ Paths1.path_entry_403)
      ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ =
      some ⟨1794, r1, cf, 0, [],
          none⟩ ∧ sB_At1794 p L g w (min32 (addi v.sc.grp 31) (paramW p.batch)) (mad32 x (headsW
              p) v.sc.acc) x (partialAt L g v.sc 5) v.sc.tl v.slot v.par r1 cf := by
  obtain ⟨-, -, -, -, hst, ⟨hlane, h1744, h1765, h1791, h1799, h1793, h1789⟩, hring, p1823, p1824,
      p1825, p1826, p1827, hval, htl⟩ := hat
  obtain ⟨hr1, hr2⟩ := hring rfl
  obtain ⟨h1061, h1062, h1072, h1663, h2535, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h7506⟩ := id hst
  simp only [sB_regs4] at h1061 h1062 h1072 h1663 h2535 h7506
  sB_regs at hlane h1744 h1765 h1791 h1799 h1793 h1789 hval htl hr1 hr2
  sB_normr at h1789 h1799 h1791 h1793
  have h1' := h1
  sB_cnorm at h1'
  apply Exists.intro; refine ⟨?_, ?_⟩
  · apply sB_exec_app
    · dsimp only [Paths1.path_entry_402]
      sB_run2 [hlane, h1744, h1765, h1791, h1799, h1793, h1789, hval, htl, hr1, hr2, h1061, h1062,
          h1072, h1663, h2535, h7506, h1']
        [h1']
    · dsimp only [Paths1.path_entry_403]
      sB_run2 [hlane, h1744, h1765, h1791, h1799, h1793, h1789, hval, htl, hr1, hr2, h1061, h1062,
          h1072, h1663, h2535, h7506, h1']
        [h1']
  · clear h1 h1'
    refine ⟨startRegs_over hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sB_post [hlane, h1744, h1765, h1791, h1799, h1793, h1789, hval, htl, hr1, hr2,
        h1061, h1062, h1072, h1663, h2535, h7506]


private theorem sB_tot_first_xd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (i32 0) (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .first ⟨.total .first, v, 0⟩ x)
        ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_first_x hat h1
  exact sB_comp Paths1.path_entry_57_ok hx1
    (sB_seg_xd_e hA h2)


private theorem sB_tot_first_xv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (i32 0) (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .first ⟨.total .first, v, 0⟩ x)
        ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_first_x hat h1
  exact sB_comp Paths1.path_entry_57_ok hx1
    (sB_seg_xv_e hA h2)


private theorem sB_tot_first_hxd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (i32 0) 31) (BitVec.ofNat 64 p.batch) = true)
    (h3 : scmp .ge .s (min32 (addi (i32 0) 31) (BitVec.ofNat 64 p.batch)) (BitVec.ofNat 64
        p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .first ⟨.total .first, v, 0⟩ x)
        ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_first_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_e hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_57_ok Paths1.path_entry_58_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_59_ok Paths1.path_entry_72_ok) hx2
        (sB_seg_xd_e hB h3))


private theorem sB_tot_first_hxv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (i32 0) 31) (BitVec.ofNat 64 p.batch) = true)
    (h3 : ¬scmp .ge .s (min32 (addi (i32 0) 31) (BitVec.ofNat 64 p.batch)) (BitVec.ofNat 64
        p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .first ⟨.total .first, v, 0⟩ x)
        ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_first_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_e hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_57_ok Paths1.path_entry_58_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_59_ok Paths1.path_entry_72_ok) hx2
        (sB_seg_xv_e hB h3))


private theorem sB_tot_first_hd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (i32 0) 31) (BitVec.ofNat 64 p.batch) = true)
    (h3 : scmp .gt .s (reqOf L g (i32 0)) (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .first ⟨.total .first, v, 0⟩ x)
        ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_first_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_57_ok Paths1.path_entry_58_ok) hx1
    (sB_seg_hd_e hA h2 h3 rfl)


private theorem sB_tot_first_hw {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .first, v, 0⟩ ⟨226, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (i32 0) 31) (BitVec.ofNat 64 p.batch) = true)
    (h3 : ¬scmp .gt .s (reqOf L g (i32 0)) (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .first ⟨.total .first, v, 0⟩ x)
        ⟨226 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_first_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_57_ok Paths1.path_entry_58_ok) hx1
    (sB_seg_hw_e hA h2 h3)


private theorem sB_tot_loop_xd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : scmp .ge .s (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) (BitVec.ofNat 64
        p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop ⟨.total .loop, v, 0⟩ x)
        ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop_x hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_71_ok Paths1.path_entry_72_ok) hx1
    (sB_seg_xd_e hA h2)


private theorem sB_tot_loop_xv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) (BitVec.ofNat 64
        p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop ⟨.total .loop, v, 0⟩ x)
        ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop_x hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_71_ok Paths1.path_entry_72_ok) hx1
    (sB_seg_xv_e hA h2)


private theorem sB_tot_loop_hxd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) 31) (BitVec.ofNat
        64 p.batch) = true)
    (h3 : scmp .ge .s (min32 (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) 31)
        (BitVec.ofNat 64 p.batch)) (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop ⟨.total .loop, v, 0⟩ x)
        ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_e hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_71_ok Paths1.path_entry_72_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_59_ok Paths1.path_entry_72_ok) hx2
        (sB_seg_xd_e hB h3))


private theorem sB_tot_loop_hxv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) 31) (BitVec.ofNat
        64 p.batch) = true)
    (h3 : ¬scmp .ge .s (min32 (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) 31)
        (BitVec.ofNat 64 p.batch)) (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop ⟨.total .loop, v, 0⟩ x)
        ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_e hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_71_ok Paths1.path_entry_72_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_59_ok Paths1.path_entry_72_ok) hx2
        (sB_seg_xv_e hB h3))


private theorem sB_tot_loop_hd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) 31)
        (BitVec.ofNat 64 p.batch) = true)
    (h3 : scmp .gt .s (reqOf L g (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)))
        (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop ⟨.total .loop, v, 0⟩ x)
        ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_71_ok Paths1.path_entry_72_ok) hx1
    (sB_seg_hd_e hA h2 h3 rfl)


private theorem sB_tot_loop_hw {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop, v, 0⟩ ⟨283, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) 31)
        (BitVec.ofNat 64 p.batch) = true)
    (h3 : ¬scmp .gt .s (reqOf L g (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)))
        (BitVec.ofNat 64 p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop ⟨.total .loop, v, 0⟩ x)
        ⟨283 + 1, toRegsOver [(7164, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_71_ok Paths1.path_entry_72_ok) hx1
    (sB_seg_hw_e hA h2 h3)


private theorem sB_tot_second_xd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (i32 0) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .second ⟨.total .second, v, 0⟩ x)
        ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_second_x hat h1
  exact sB_comp Paths1.path_entry_388_ok hx1
    (sB_seg_xd_l hA h2)


private theorem sB_tot_second_xv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (i32 0) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .second ⟨.total .second, v, 0⟩ x)
        ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_second_x hat h1
  exact sB_comp Paths1.path_entry_388_ok hx1
    (sB_seg_xv_l hA h2 rfl)


private theorem sB_tot_second_hxd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (i32 0) 31) (paramW p.batch) = true)
    (h3 : scmp .ge .s (min32 (addi (i32 0) 31) (paramW p.batch)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .second ⟨.total .second, v, 0⟩ x)
        ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_second_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_l hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_388_ok Paths1.path_entry_389_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_390_ok Paths1.path_entry_403_ok) hx2
        (sB_seg_xd_l hB h3))


private theorem sB_tot_second_hxv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (i32 0) 31) (paramW p.batch) = true)
    (h3 : ¬scmp .ge .s (min32 (addi (i32 0) 31) (paramW p.batch)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .second ⟨.total .second, v, 0⟩ x)
        ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_second_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_l hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_388_ok Paths1.path_entry_389_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_390_ok Paths1.path_entry_403_ok) hx2
        (sB_seg_xv_l hB h3 rfl))


private theorem sB_tot_second_hd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (i32 0) 31) (paramW p.batch) = true)
    (h3 : scmp .gt .s (reqOf L g (i32 0)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .second ⟨.total .second, v, 0⟩ x)
        ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_second_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_388_ok Paths1.path_entry_389_ok) hx1
    (sB_seg_hd_l hA h2 h3 rfl)


private theorem sB_tot_second_hw {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .second, v, 0⟩ ⟨1786, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (i32 0) 31) (paramW p.batch) = true)
    (h3 : ¬scmp .gt .s (reqOf L g (i32 0)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .second ⟨.total .second, v, 0⟩ x)
        ⟨1786 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_second_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_388_ok Paths1.path_entry_389_ok) hx1
    (sB_seg_hw_l hA h2 h3)


private theorem sB_tot_loop2_xd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : scmp .ge .s (min32 (addi v.sc.grp 31) (paramW p.batch)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x)
        ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop2_x hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_402_ok Paths1.path_entry_403_ok) hx1
    (sB_seg_xd_l hA h2)


private theorem sB_tot_loop2_xv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : ¬scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (min32 (addi v.sc.grp 31) (paramW p.batch)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x)
        ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop2_x hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_402_ok Paths1.path_entry_403_ok) hx1
    (sB_seg_xv_l hA h2 rfl)


private theorem sB_tot_loop2_hxd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31) (paramW p.batch) = true)
    (h3 : scmp .ge .s (min32 (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31) (paramW
        p.batch)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x)
        ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop2_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_l hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_402_ok Paths1.path_entry_403_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_390_ok Paths1.path_entry_403_ok) hx2
        (sB_seg_xd_l hB h3))


private theorem sB_tot_loop2_hxv {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31) (paramW p.batch) = true)
    (h3 : ¬scmp .ge .s (min32 (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31) (paramW
        p.batch)) (paramW p.batch) = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x)
        ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop2_h hat h1
  obtain ⟨r2, hx2, hB⟩ := sB_seg_hx_l hA hle h2
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_402_ok Paths1.path_entry_403_ok) hx1
    (sB_comp (Step.checkCodeTable_append Paths1.path_entry_390_ok Paths1.path_entry_403_ok) hx2
        (sB_seg_xv_l hB h3 rfl))


private theorem sB_tot_loop2_hd {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31) (paramW p.batch) =
        true)
    (h3 : scmp .gt .s (reqOf L g (min32 (addi v.sc.grp 31) (paramW p.batch))) (paramW p.batch) =
        true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x)
        ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop2_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_402_ok Paths1.path_entry_403_ok) hx1
    (sB_seg_hd_l hA h2 h3 rfl)


private theorem sB_tot_loop2_hw {p : Params} {L : Launch} {g w : Nat} {v : V} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hat : AtD p L g w ⟨.total .loop2, v, 0⟩ ⟨1843, regs, cf, 0, [], none⟩)
    (_hle : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31) (paramW p.batch) =
        true)
    (h3 : ¬scmp .gt .s (reqOf L g (min32 (addi v.sc.grp 31) (paramW p.batch))) (paramW p.batch) =
        true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g w) path (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩ x)
        ⟨1843 + 1, toRegsOver [(7189, w32 x)] regs, cf, 0, [], none⟩ := by
  sB_D [h1, h2, h3]
  obtain ⟨r1, hx1, hA⟩ := sB_pre_loop2_h hat h1
  exact sB_comp (Step.checkCodeTable_append Paths1.path_entry_402_ok Paths1.path_entry_403_ok) hx1
    (sB_seg_hw_l hA h2 h3)


private theorem sB_total_first {p : Params} {L : Launch} {m : Mem0} {g w : Nat}
    (hp : Pre p L m) (hg : g < L.threads) {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.total .first, v, k⟩ := by
  have hc : kernel.code[226]? = some ⟨none, .warp ⟨.shfl .idx, some (.int .b 32),
      [some 7164], [.reg 7163, .imm ((31 : Nat) : Int), .imm ((31 : Nat) : Int)],
      some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_9
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.total .first, v, k⟩ ⟨226, .shfl .idx a bb cc recv ok⟩ =
      word32 recv (afterTotal p L g .first ⟨.total .first, v, k⟩) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 5) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, ⟨-, -⟩, -, -, hval, -, -⟩ := hat
    sB_regs at hval; exact hval
  · intro t x hat hk0 hsub hacc
    have hle := sB_cta_succ_le hp hg
    subst hk0
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    obtain ⟨hpc, hflt, -⟩ := id hat
    simp only at hpc hflt hsub hacc
    have hpc : tpc = 226 := hpc
    subst hpc hflt hsub hacc
    by_cases h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
    · by_cases h2 : scmp .ge .s (i32 0) (BitVec.ofNat 64 p.batch) = true
      · exact sB_tot_first_xd hat hle h1 h2
      · exact sB_tot_first_xv hat hle h1 h2
    · by_cases h2 : scmp .ge .s (addi (i32 0) 31) (BitVec.ofNat 64 p.batch) = true
      · by_cases h3 : scmp .ge .s (min32 (addi (i32 0) 31) (BitVec.ofNat 64 p.batch))
          (BitVec.ofNat 64 p.batch) = true
        · exact sB_tot_first_hxd hat hle h1 h2 h3
        · exact sB_tot_first_hxv hat hle h1 h2 h3
      · by_cases h3 : scmp .gt .s (reqOf L g (i32 0)) (BitVec.ofNat 64 p.batch) = true
        · exact sB_tot_first_hd hat hle h1 h2 h3
        · exact sB_tot_first_hw hat hle h1 h2 h3


private theorem sB_total_loop {p : Params} {L : Launch} {m : Mem0} {g w : Nat}
    (hp : Pre p L m) (hg : g < L.threads) {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.total .loop, v, k⟩ := by
  have hc : kernel.code[283]? = some ⟨none, .warp ⟨.shfl .idx, some (.int .b 32),
      [some 7164], [.reg 7163, .imm ((31 : Nat) : Int), .imm ((31 : Nat) : Int)],
      some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_16
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.total .loop, v, k⟩ ⟨283, .shfl .idx a bb cc recv ok⟩ =
      word32 recv (afterTotal p L g .loop ⟨.total .loop, v, k⟩) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 5) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -⟩, -, -, -, -, -, -, hval, -⟩ := hat
    sB_regs at hval; exact hval
  · intro t x hat hk0 hsub hacc
    have hle := sB_cta_succ_le hp hg
    subst hk0
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    obtain ⟨hpc, hflt, -⟩ := id hat
    simp only at hpc hflt hsub hacc
    have hpc : tpc = 283 := hpc
    subst hpc hflt hsub hacc
    by_cases h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true
    · by_cases h2 : scmp .ge .s (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) 31)
        (BitVec.ofNat 64 p.batch) = true
      · by_cases h3 : scmp .ge .s (min32 (addi (min32 (addi v.sc.grp 31) (BitVec.ofNat 64
          p.batch)) 31) (BitVec.ofNat 64 p.batch)) (BitVec.ofNat 64 p.batch) = true
        · exact sB_tot_loop_hxd hat hle h1 h2 h3
        · exact sB_tot_loop_hxv hat hle h1 h2 h3
      · by_cases h3 : scmp .gt .s (reqOf L g (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)))
          (BitVec.ofNat 64 p.batch) = true
        · exact sB_tot_loop_hd hat hle h1 h2 h3
        · exact sB_tot_loop_hw hat hle h1 h2 h3
    · by_cases h2 : scmp .ge .s (min32 (addi v.sc.grp 31) (BitVec.ofNat 64 p.batch)) (BitVec.ofNat
        64 p.batch) = true
      · exact sB_tot_loop_xd hat hle h1 h2
      · exact sB_tot_loop_xv hat hle h1 h2


private theorem sB_total_second {p : Params} {L : Launch} {m : Mem0} {g w : Nat}
    (hp : Pre p L m) (hg : g < L.threads) {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.total .second, v, k⟩ := by
  have hc : kernel.code[1786]? = some ⟨none, .warp ⟨.shfl .idx, some (.int .b 32),
      [some 7189], [.reg 7188, .imm ((31 : Nat) : Int), .imm ((31 : Nat) : Int)],
      some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_217
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.total .second, v, k⟩ ⟨1786, .shfl .idx a bb cc recv ok⟩ =
      word32 recv (afterTotal p L g .second ⟨.total .second, v, k⟩) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 5) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, ⟨-, -, -⟩, -, -, -, -, -, -, -, hval, -⟩ := hat
    sB_regs at hval; exact hval
  · intro t x hat hk0 hsub hacc
    have hle := sB_cta_succ_le hp hg
    subst hk0
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    obtain ⟨hpc, hflt, -⟩ := id hat
    simp only at hpc hflt hsub hacc
    have hpc : tpc = 1786 := hpc
    subst hpc hflt hsub hacc
    by_cases h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
    · by_cases h2 : scmp .ge .s (i32 0) (paramW p.batch) = true
      · exact sB_tot_second_xd hat hle h1 h2
      · exact sB_tot_second_xv hat hle h1 h2
    · by_cases h2 : scmp .ge .s (addi (i32 0) 31) (paramW p.batch) = true
      · by_cases h3 : scmp .ge .s (min32 (addi (i32 0) 31) (paramW p.batch)) (paramW p.batch) = true
        · exact sB_tot_second_hxd hat hle h1 h2 h3
        · exact sB_tot_second_hxv hat hle h1 h2 h3
      · by_cases h3 : scmp .gt .s (reqOf L g (i32 0)) (paramW p.batch) = true
        · exact sB_tot_second_hd hat hle h1 h2 h3
        · exact sB_tot_second_hw hat hle h1 h2 h3


private theorem sB_total_loop2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat}
    (hp : Pre p L m) (hg : g < L.threads) {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.total .loop2, v, k⟩ := by
  have hc : kernel.code[1843]? = some ⟨none, .warp ⟨.shfl .idx, some (.int .b 32),
      [some 7189], [.reg 7188, .imm ((31 : Nat) : Int), .imm ((31 : Nat) : Int)],
      some (.imm (-1))⟩⟩ :=
    Shard1.code_shfl_224
  have hn : ∀ (a : Value) (bb cc : Nat) (recv : Value) (ok : Bool),
      (code p L g w).next ⟨.total .loop2, v, k⟩ ⟨1843, .shfl .idx a bb cc recv ok⟩ =
      word32 recv (afterTotal p L g .loop2 ⟨.total .loop2, v, k⟩) := by
    intros; rfl
  refine sB_shfl_site hp (val := partialAt L g v.sc 5) rfl (by simp [Site.midOk]) hc
    (by decide) (by decide) ?_ hn ?_
  · intro t hat
    obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -⟩, -, -, -, -, -, -, hval, -⟩ := hat
    sB_regs at hval; exact hval
  · intro t x hat hk0 hsub hacc
    have hle := sB_cta_succ_le hp hg
    subst hk0
    rcases t with ⟨tpc, regs, cf, sub, acc, fault⟩
    obtain ⟨hpc, hflt, -⟩ := id hat
    simp only at hpc hflt hsub hacc
    have hpc : tpc = 1843 := hpc
    subst hpc hflt hsub hacc
    by_cases h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true
    · by_cases h2 : scmp .ge .s (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31) (paramW
        p.batch) = true
      · by_cases h3 : scmp .ge .s (min32 (addi (min32 (addi v.sc.grp 31) (paramW p.batch)) 31)
          (paramW p.batch)) (paramW p.batch) = true
        · exact sB_tot_loop2_hxd hat hle h1 h2 h3
        · exact sB_tot_loop2_hxv hat hle h1 h2 h3
      · by_cases h3 : scmp .gt .s (reqOf L g (min32 (addi v.sc.grp 31) (paramW p.batch))) (paramW
          p.batch) = true
        · exact sB_tot_loop2_hd hat hle h1 h2 h3
        · exact sB_tot_loop2_hw hat hle h1 h2 h3
    · by_cases h2 : scmp .ge .s (min32 (addi v.sc.grp 31) (paramW p.batch)) (paramW p.batch) = true
      · exact sB_tot_loop2_xd hat hle h1 h2
      · exact sB_tot_loop2_xv hat hle h1 h2


theorem stepAt_total {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {sc : Scan} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.total sc, v, k⟩ := by
  cases sc
  · exact sB_total_first hp hg
  · exact sB_total_loop hp hg
  · exact sB_total_second hp hg
  · exact sB_total_loop2 hp hg



set_option hygiene false in
local macro "sT_fr" : tactic =>
  `(tactic| (simp only [List.map_cons, List.map_nil]; decide +kernel))

local macro "pcc_loader" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    pcc_unroll_run [w32, w64, decide_true, decide_false, $ts,*]))
/-! ### 7.x TMA groups (`tw`, `te`, `ta`, `tc`) and drain (`dw`, `dq`, `de`, `da`) -/

/-! #### Drain (`dw`, `dq`, `de`, `da`) -/

private theorem sT_next_set1 {t : TState} (hf : t.fault = none) (a : Nat) (x : Value) :
    PTX.next (setReg t a x) =
      ⟨t.pc + 1, toRegsOver (insReg a x []) t.regs, t.cf, t.sub, t.acc, none⟩ := by
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  simp only at hf; subst hf
  have h0 : regs = toRegsOver [] regs := by funext r; rfl
  simp only [PTX.next, setReg]
  conv => lhs; rw [h0]
  rw [update_toRegsOver]

/-- A spin-wait site `sp: mbarWait; @!pOk bra sp+3; bra sp`: on failure the thread re-enters the
same site; on success it runs the trailing path supplied by `hok`. -/
private theorem sT_wait_post {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} {k : Fin 2}
    {sp pOk rAd rPr : Nat}
    (hs : s.pc = sp) (hmid : ¬ s.midOk k)
    (hck : kernel.code[sp]? = some ⟨none, .mbarWait pOk rAd 0 (.reg rPr) true .cta⟩)
    (hb1 : kernel.code[sp + 1]? = some ⟨some (pOk, false), .bra (sp + 3) true⟩)
    (hb2 : kernel.code[sp + 2]? = some ⟨none, .bra sp true⟩)
    (hlt : sp + 3 < 1907)
    (hbar : ∀ t, AtD p L g w ⟨s, v, 0⟩ t → ∃ a q, mbarLoc L g t rAd 0 = .ok (smLoc L g a 0) ∧
      readBits L g t 32 (.reg rPr) = .ok (truncBits 32 q))
    (hnxF : ∀ m q sc, (code p L g w).next ⟨s, v, 0⟩ ⟨sp, .wait m q false true sc⟩ =
      some (some ⟨s, v, 0⟩))
    (hfail : ∀ t t', AtD p L g w ⟨s, v, 0⟩ t → t'.pc = sp → t'.fault = none → t'.sub = 0 →
      t'.acc = [] → (∀ r, r ≠ pOk → t'.regs r = t.regs r) → AtD p L g w ⟨s, v, 0⟩ t')
    (hok : ∀ t, AtD p L g w ⟨s, v, 0⟩ t → ∀ m q sc,
      PostS (code p L g w) ⟨s, v, 0⟩ ⟨sp, .wait m q true true sc⟩
        (PTX.next (setReg t pOk (.pred true)))) :
    SAt (code p L g w) ⟨s, v, k⟩ := by
  have hck' : kernel.code[(code p L g w).pc ⟨s, v, k⟩]? =
      some ⟨none, .mbarWait pOk rAd 0 (.reg rPr) true .cta⟩ := by
    simpa [code, hs] using hck
  refine sAt_of_post (hcode := hck') rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv hmid
  subst hk0
  have hsub : t.sub = 0 := hat.2.2.1
  have hacc : t.acc = [] := by simpa [accOf] using hat.2.2.2.1
  have htp : t.pc = sp := hat.1.trans hs
  obtain ⟨a, q, hml, hqp⟩ := hbar t hat
  obtain ⟨ok, sc', he, ho⟩ := site_mbar_wait_at hck' hck' hml hqp hf
  obtain rfl := Option.some.inj ho.symm
  subst he
  rw [show (code p L g w).pc ⟨s, v, 0⟩ = sp from hs]
  cases ok
  · have hn := hnxF (smLoc L g a 0) ((truncBits 32 q).toNat % 2) sc'
    let t0 := PTX.next (setReg t pOk (.pred false))
    have htbl : checkCodeTable kernel
        [(sp + 1, ⟨some (pOk, false), .bra (sp + 3) true⟩), (sp + 2, ⟨none, .bra sp true⟩)] :=
      checkCodeTable_cons hb1 (checkCodeTable_cons hb2 checkCodeTable_nil)
    have hgd : guardHolds t0 (some (pOk, false)) = .ok false := by
      simp [guardHolds, readReg, t0, next_regs, setReg_regs_eq,
        bind, Except.bind, pure, Except.pure]
    have hexec : execPath Assumptions.all L g
        [(sp + 1, ⟨some (pOk, false), .bra (sp + 3) true⟩), (sp + 2, ⟨none, .bra sp true⟩)] t0 =
        some { PTX.next t0 with pc := sp } :=
      execPath_cons_guard_false (by simp [t0, PTX.next, setReg, htp]) hat.2.1
        (by simp [t0, PTX.next, setReg, hsub]) (by simp [t0, PTX.next, setReg, hacc]) hgd
        (execPath_one_bra_taken (by simp [t0, PTX.next, setReg, htp]) hat.2.1 (by omega)
          (by simp [guardHolds, pure, Except.pure]))
    refine PostS.lands (d' := (⟨s, v, 0⟩ : D)) hn htbl ⟨_, hexec, ?_, .inl rfl⟩
    exact hfail t _ hat rfl (by simp [t0, PTX.next, setReg, hat.2.1])
      (by simp [t0, PTX.next, setReg, hsub]) (by simp [t0, PTX.next, setReg, hacc])
      (fun r hr => setReg_regs_ne hr)
  · exact hok t hat _ _ _

private theorem sT_wait_gen {p : Params} {L : Launch} {g w : Nat} {s : Site} {v : V} {k : Fin 2}
    {sp pOk rAd rPr : Nat} {dOk : D}
    (hs : s.pc = sp) (hmid : ¬ s.midOk k)
    (hck : kernel.code[sp]? = some ⟨none, .mbarWait pOk rAd 0 (.reg rPr) true .cta⟩)
    (hb1 : kernel.code[sp + 1]? = some ⟨some (pOk, false), .bra (sp + 3) true⟩)
    (hb2 : kernel.code[sp + 2]? = some ⟨none, .bra sp true⟩)
    (hlt : sp + 3 < 1907)
    (hbar : ∀ t, AtD p L g w ⟨s, v, 0⟩ t → ∃ a q, mbarLoc L g t rAd 0 = .ok (smLoc L g a 0) ∧
      readBits L g t 32 (.reg rPr) = .ok (truncBits 32 q))
    (hnxF : ∀ m q sc, (code p L g w).next ⟨s, v, 0⟩ ⟨sp, .wait m q false true sc⟩ =
      some (some ⟨s, v, 0⟩))
    (hnxT : ∀ m q sc, (code p L g w).next ⟨s, v, 0⟩ ⟨sp, .wait m q true true sc⟩ =
      some (some dOk))
    (hfail : ∀ t t', AtD p L g w ⟨s, v, 0⟩ t → t'.pc = sp → t'.fault = none → t'.sub = 0 →
      t'.acc = [] → (∀ r, r ≠ pOk → t'.regs r = t.regs r) → AtD p L g w ⟨s, v, 0⟩ t')
    (hok : ∀ t, AtD p L g w ⟨s, v, 0⟩ t → ∃ path, checkCodeTable kernel path ∧
      Step.Lands (code p L g w) ((sp + 1, ⟨some (pOk, false), .bra (sp + 3) true⟩) :: path) dOk
        (PTX.next (setReg t pOk (.pred true)))) :
    SAt (code p L g w) ⟨s, v, k⟩ :=
  sT_wait_post hs hmid hck hb1 hb2 hlt hbar hnxF hfail fun t hat _ _ _ => by
    obtain ⟨path, hpath, hl⟩ := hok t hat
    exact PostS.lands (hnxT _ _ _) (checkCodeTable_cons hb1 hpath) hl

private theorem sT_scmp3 (s : BitVec 64) : scmpi .eq .b (addi s 1) 3 =
    decide (((truncBits 32 (truncBits 32 s + truncBits 32 (BitVec.ofInt 64 1))).toNat : Int) =
      ((truncBits 32 (BitVec.ofInt 64 3)).toNat : Int)) := by
  simp only [scmpi, compare, addi, r32, i32, truncBits_idem]

set_option hygiene false in
local macro "sT_val" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [toRegsOver, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    simp only [nslot, npar, emptyAt, sel, sT_scmp3, addi, add32, shl, xor32, r32, i32,
      truncBits_idem, decide_true, decide_false, ↓reduceIte, Option.some.injEq,
      Value.bits.injEq, true_and, Bool.false_eq_true, ge_iff_le, sbW, $ts,*]))

theorem sT_dw0 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.dw 0, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  refine sT_wait_gen (sp := 1866) (pOk := 9619) (rAd := 2288) (rPr := 7180)
    (dOk := D.mk' (.dw 1) v) rfl (by simp [Site.midOk])
    (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (by decide)
    (fun t hat => ?_) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun t t' hat hpc hft hsub hacc hr => ?_)
    (fun t hat => ⟨Paths1.path_entry_411, Paths1.path_entry_411_ok, ?_⟩)
  · obtain ⟨-, -, -, -, -, -, -, ha, -, hq⟩ := hat
    refine ⟨_, _, mbarLoc_mod8 (show t.regs 2288 = _ from ha)
      (wrapAddr32_mod8 (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) (by decide)),
      readBits_of_reg (show t.regs 7180 = _ from hq)⟩
  · obtain ⟨-, -, -, -, hst, h1, h2, h3, h4, h5⟩ := hat
    exact ⟨hpc, hft, hsub, hacc,
      startRegs_frame hst fun r hr' => hr r (by rintro rfl; simp [startRegList] at hr'),
      (hr _ (by decide +kernel)).trans h1, (hr _ (by decide +kernel)).trans h2,
      (hr _ (by decide +kernel)).trans h3, (hr _ (by decide +kernel)).trans h4,
      (hr _ (by decide +kernel)).trans h5⟩
  · obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    replace hpc : pc = 1866 := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    obtain ⟨h258, h7192, h2288, h7179, h7180⟩ := hsr
    simp only [sT_dwR] at h258 h7192 h2288 h7179 h7180
    rw [sT_next_set1 rfl]
    by_cases hc : ((truncBits 32 (truncBits 32 v.slot + truncBits 32 (BitVec.ofInt 64 1))).toNat
        : Int) = ((truncBits 32 (BitVec.ofInt 64 3)).toNat : Int)
    · apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · dsimp only [Paths1.path_entry_411]
        pcc_loader [hS, h7179, h7180, hc]
      · refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), ?_, ?_, ?_, ?_, ?_⟩
        · rw [sT_dwR.1]; exact (toRegsOver_of_fresh (by sT_fr)).trans h258
        · rw [sT_dwR.2.1]; exact (toRegsOver_of_fresh (by sT_fr)).trans h7192
        · rw [sT_dwR.2.2.2.2.2.1]; sT_val [hc]
        · rw [sT_dwR.2.2.2.2.2.2.1]; sT_val [hc]
        · rw [sT_dwR.2.2.2.2.2.2.2.1]; sT_val [hc]
    · apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · dsimp only [Paths1.path_entry_411]
        pcc_loader [hS, h7179, h7180, hc]
      · refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), ?_, ?_, ?_, ?_, ?_⟩
        · rw [sT_dwR.1]; exact (toRegsOver_of_fresh (by sT_fr)).trans h258
        · rw [sT_dwR.2.1]; exact (toRegsOver_of_fresh (by sT_fr)).trans h7192
        · rw [sT_dwR.2.2.2.2.2.1]; sT_val [hc]
        · rw [sT_dwR.2.2.2.2.2.2.1]; sT_val [hc]
        · rw [sT_dwR.2.2.2.2.2.2.2.1]; sT_val [hc]

theorem sT_dw1 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.dw 1, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  refine sT_wait_gen (sp := 1877) (pOk := 9620) (rAd := 2289) (rPr := 2290)
    (dOk := D.mk' (.dw 2) v) rfl (by simp [Site.midOk])
    (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (by decide)
    (fun t hat => ?_) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun t t' hat hpc hft hsub hacc hr => ?_)
    (fun t hat => ⟨Paths1.path_entry_414, Paths1.path_entry_414_ok, ?_⟩)
  · obtain ⟨-, -, -, -, -, -, -, ha, hq, -⟩ := hat
    refine ⟨_, _, mbarLoc_mod8 (show t.regs 2289 = _ from ha)
      (wrapAddr32_mod8 (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) (by decide)),
      readBits_of_reg (show t.regs 2290 = _ from hq)⟩
  · obtain ⟨-, -, -, -, hst, h1, h2, h3, h4, h5⟩ := hat
    exact ⟨hpc, hft, hsub, hacc,
      startRegs_frame hst fun r hr' => hr r (by rintro rfl; simp [startRegList] at hr'),
      (hr _ (by decide +kernel)).trans h1, (hr _ (by decide +kernel)).trans h2,
      (hr _ (by decide +kernel)).trans h3, (hr _ (by decide +kernel)).trans h4,
      (hr _ (by decide +kernel)).trans h5⟩
  · obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    replace hpc : pc = 1877 := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    obtain ⟨h258, h7192, -, h2290, h2296⟩ := hsr
    simp only [sT_dwR] at h258 h7192 h2290 h2296
    generalize hs1 : nslot v.slot = s1 at h2296
    generalize hq1 : npar v.slot v.par = q1 at h2290
    rw [sT_next_set1 rfl]
    by_cases hc : ((truncBits 32 (truncBits 32 s1 + truncBits 32 (BitVec.ofInt 64 1))).toNat
        : Int) = ((truncBits 32 (BitVec.ofInt 64 3)).toNat : Int)
    all_goals
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · dsimp only [Paths1.path_entry_414]
        pcc_loader [hS, h2290, h2296, hc]
      · refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), ?_, ?_, ?_, ?_⟩
        · rw [sT_dwR.1]; exact (toRegsOver_of_fresh (by sT_fr)).trans h258
        · rw [sT_dwR.2.1]; exact (toRegsOver_of_fresh (by sT_fr)).trans h7192
        · rw [sT_dwR.2.2.2.2.2.2.2.2.1, hs1]; sT_val [hc]
        · rw [sT_dwR.2.2.2.2.2.2.2.2.2.1, hs1, hq1]; sT_val [hc]

private theorem sT_execPath_core2 {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    (hall : path.all (fun p => decide (p.1 ∉ Assumptions.swExp2Sites) &&
      Assumptions.coreOp p.2.op) = true) :
    execPath Assumptions.all L g path t = execPath [] L g path t := by
  induction path generalizing t with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [execPath]
    by_cases hpc : t.pc = hd.1
    · rw [ite_eq_left hpc, ite_eq_left hpc]
      have hloc : execInstr Assumptions.all L g hd.2 t = execInstr [] L g hd.2 t := by
        unfold execInstr
        cases t.fault with
        | some _ => rfl
        | none =>
          cases guardHolds t hd.2.guard with
          | error _ => rfl
          | ok b =>
            cases b with
            | false => rfl
            | true =>
              simp only
              split
              · rw [Assumptions.execLocalA_all_eq_numeric,
                  Assumptions.execLocalA_eq_nil (hpc ▸ hall.1.1) hall.1.2]
              · rfl
      rw [hloc]
      cases execInstr [] L g hd.2 t with
      | none => rfl
      | some u => exact ih hall.2
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hpc),
        ite_eq_right_iff.mpr (fun h => absurd h hpc)]

/-- The loader's shared exit tail `1901 → … → 9205` (warps 14 and 15). -/
private abbrev sT_exitPath : List (Nat × Instr) :=
  Paths1.path_entry_423 ++ Paths1.path_entry_424 ++ Paths3.path_entry_672 ++
    Paths5.path_entry_852

private theorem sT_exitPath_ok : checkCodeTable kernel sT_exitPath :=
  Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
    Paths1.path_entry_423_ok Paths1.path_entry_424_ok) Paths3.path_entry_672_ok)
    Paths5.path_entry_852_ok

private theorem sT_exit_atD {p : Params} {L : Launch} {g w : Nat} {v : V}
    {regs : Nat → Option Value}
    {cf : Option Bool} {pc : Nat} {m : List (Nat × Value)}
    (hst : StartRegs p L g w ⟨pc, regs, cf, 0, [], none⟩)
    (hf : startRegList.all (freshFrom (m.map Prod.fst)) = true) :
    AtD p L g w (D.mk' .exit v) ⟨9205, toRegsOver m regs, cf, 0, [], none⟩ :=
  ⟨rfl, rfl, rfl, rfl, sT_start_over hst hf, trivial⟩

theorem sT_dw2 {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.dw 2, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  have hb1 : kernel.code[1889]? = some ⟨some (9621, false), .bra 1891 true⟩ :=
    s01_code (by kernel_rfl)
  refine sT_wait_post (sp := 1888) (pOk := 9621) (rAd := 2291) (rPr := 2292)
    rfl (by simp [Site.midOk])
    (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (by decide)
    (fun t hat => ?_) (fun _ _ _ => by simp [code, succ])
    (fun t t' hat hpc hft hsub hacc hr => ?_) (fun t hat _ _ _ => ?_)
  · obtain ⟨-, -, -, -, -, -, -, ha, hq⟩ := hat
    refine ⟨_, _, mbarLoc_mod8 (show t.regs 2291 = _ from ha)
      (wrapAddr32_mod8 (addi_mod8 (add32_mod8 hsb (shl3_mod8 _)) (by decide)) (by decide)),
      readBits_of_reg (show t.regs 2292 = _ from hq)⟩
  · obtain ⟨-, -, -, -, hst, h1, h2, h3, h4⟩ := hat
    exact ⟨hpc, hft, hsub, hacc,
      startRegs_frame hst fun r hr' => hr r (by rintro rfl; simp [startRegList] at hr'),
      (hr _ (by decide +kernel)).trans h1, (hr _ (by decide +kernel)).trans h2,
      (hr _ (by decide +kernel)).trans h3, (hr _ (by decide +kernel)).trans h4⟩
  · obtain ⟨hpc, hft, hsub, hacc, hst, hsr⟩ := hat
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    replace hpc : pc = 1888 := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    obtain ⟨h258, h7192, -, -⟩ := hsr
    simp only [sT_dwR] at h258 h7192
    rw [sT_next_set1 rfl]
    cases hn : not14 w
    · rw [hn] at h258
      refine PostS.lands (d' := D.mk' .dq v) (by simp [code, succ, dwNext, hn])
        (checkCodeTable_cons hb1
          (Step.checkCodeTable_append Paths1.path_entry_417_ok Paths1.path_entry_418_ok)) ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · dsimp only [Paths1.path_entry_417, Paths1.path_entry_418, List.cons_append,
          List.nil_append]
        pcc_loader [hS, h258]
      · exact ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr),
          by rw [show mbarAddrAt 1893 = 2305 from sT_dwR.2.2.2.2.2.2.2.2.2.2.1]; rfl,
          by rw [sT_dwR.2.1]; exact (toRegsOver_of_fresh (by sT_fr)).trans h7192⟩
    · by_cases hw : w = 14 ∨ w = 15
      · rcases hw with rfl | rfl
        · exact absurd hn (by decide)
        refine PostS.lands (d' := D.mk' .exit v) (by simp [code, succ, toExit, hn])
          (checkCodeTable_cons hb1
            (Step.checkCodeTable_append Paths1.path_entry_417_ok sT_exitPath_ok)) ?_
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · rw [sT_execPath_core2 (by decide +kernel)]
          dsimp only [Paths1.path_entry_417, sT_exitPath, Paths1.path_entry_423,
            Paths1.path_entry_424, Paths3.path_entry_672, Paths5.path_entry_852,
            List.cons_append, List.nil_append]
          pcc_loader [hS, h258]
        · exact sT_exit_atD hst (by sT_fr)
      · exact PostS.stop (by simp [code, succ, toExit, hn, hw])

theorem sT_dq {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m) {v : V}
    {k : Fin 2} : SAt (code p L g w) ⟨.dq, v, k⟩ := by
  have hsb := sbW_mod8 hp.shared.1
  refine sT_wait_gen (sp := 1893) (pOk := 9622) (rAd := 2305) (rPr := 7192)
    (dOk := D.mk' .de v) rfl (by simp [Site.midOk])
    (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (s01_code (by kernel_rfl)) (by decide)
    (fun t hat => ?_) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun t t' hat hpc hft hsub hacc hr => ?_)
    (fun t hat => ⟨[], checkCodeTable_nil, ?_⟩)
  · obtain ⟨-, -, -, -, -, ha, hq⟩ := hat
    exact ⟨_, _, mbarLoc_mod8 (show t.regs 2305 = _ from ha)
      (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg (show t.regs 7192 = _ from hq)⟩
  · obtain ⟨-, -, -, -, hst, h1, h2⟩ := hat
    exact ⟨hpc, hft, hsub, hacc,
      startRegs_frame hst fun r hr' => hr r (by rintro rfl; simp [startRegList] at hr'),
      (hr _ (by decide +kernel)).trans h1, (hr _ (by decide +kernel)).trans h2⟩
  · obtain ⟨hpc, hft, hsub, hacc, hst, -⟩ := hat
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    replace hpc : pc = 1893 := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    rw [sT_next_set1 rfl]
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · pcc_loader []
    · exact ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), trivial⟩

theorem sT_de {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.de, v, k⟩ := by
  have hck : kernel.code[(Site.de).pc]? = some ⟨none, .warp ⟨.elect, none,
      [some 2306, some 261], [], some (.imm (-1))⟩⟩ := s01_code (by kernel_rfl)
  refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain ⟨inst, ld, he, hu⟩ := site_elect hck hck sT_mask_bits sT_elect_member hf
  obtain rfl := Option.some.inj hu.symm
  subst he
  obtain ⟨hpc, hft, hsub, hacc, hst, -⟩ := hat
  rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
  replace hpc : pc = 1896 := hpc
  replace hsub : sub = 0 := hsub
  replace hacc : acc = [] := hacc
  simp only at hft; subst hpc hsub hacc hft
  have hS := hst
  simp only [StartRegs, rStart_eq] at hS
  rw [sT_next_set2 rfl]
  by_cases hl : laneOf L g = ld
  · have hlb : (laneOf L g == ld) = true := by simpa using hl
    refine PostS.lands (d' := D.mk' .da v) (by simp [code, succ, hl])
      (Step.checkCodeTable_append Paths1.path_entry_421_ok Paths1.path_entry_422_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · dsimp only [Paths1.path_entry_421, Paths1.path_entry_422, List.cons_append,
        List.nil_append]
      pcc_loader [hlb]
    · exact ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr),
        show _ = _ by rw [show mbarTxAt 1900 = 2307 from sT_dwR.2.2.2.2.2.2.2.2.2.2.2]; rfl⟩
  · have hlb : (laneOf L g == ld) = false := by simpa using hl
    by_cases hw : w = 14 ∨ w = 15
    swap
    · exact PostS.stop (by simp [code, succ, hl, toExit, hw])
    refine PostS.lands (d' := D.mk' .exit v) (by simp [code, succ, hl, toExit, hw])
      (Step.checkCodeTable_append Paths1.path_entry_421_ok sT_exitPath_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [sT_execPath_core2 (by decide +kernel)]
      dsimp only [Paths1.path_entry_421, sT_exitPath, Paths1.path_entry_423,
        Paths1.path_entry_424, Paths3.path_entry_672, Paths5.path_entry_852, List.cons_append,
        List.nil_append]
      rcases hw with rfl | rfl <;> pcc_loader [hlb, hS]
    · exact sT_exit_atD hst (by sT_fr)

theorem sT_da {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.da, v, k⟩ := by
  refine sAt_of_post (hcode := Shard1.code_mbarArrive_7) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain rfl := sT_arrive_cont hf
  obtain ⟨hpc, hft, hsub, hacc, hst0, -⟩ := hat
  rcases t with ⟨pc, regs0, cf, sub, acc, fault⟩
  replace hpc : pc = 1900 := hpc
  replace hsub : sub = 0 := hsub
  replace hacc : acc = [] := hacc
  simp only at hft; subst hpc hsub hacc hft
  have hst := sT_start_upd (st := 7861) (by decide +kernel) hst0
  simp only [PTX.next, mbarStateDest]
  generalize Function.update regs0 7861 none = regs at hst
  have hS := hst
  simp only [StartRegs, rStart_eq] at hS
  rw [show (⟨1900 + 1, regs, cf, 0, [], none⟩ : TState) =
    ⟨1900 + 1, toRegsOver [] regs, cf, 0, [], none⟩ from rfl]
  by_cases hw : w = 14 ∨ w = 15
  swap
  · exact PostS.stop (by simp [code, succ, toExit, hw])
  refine PostS.lands (d' := D.mk' .exit v) (by simp [code, succ, toExit, hw])
    sT_exitPath_ok ?_
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · rw [sT_execPath_core2 (by decide +kernel)]
    dsimp only [sT_exitPath, Paths1.path_entry_423, Paths1.path_entry_424,
      Paths3.path_entry_672, Paths5.path_entry_852, List.cons_append, List.nil_append]
    rcases hw with rfl | rfl <;> pcc_loader [hS]
  · exact sT_exit_atD hst (by sT_fr)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader
