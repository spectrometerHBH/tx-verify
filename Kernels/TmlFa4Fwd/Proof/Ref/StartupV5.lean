-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.TmlFa4Fwd.Proof.Ref.Startup
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Init.Data.Nat.ToString
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
import Kernels.TmlFa4Fwd.Proof.Cert.Paths0
import Kernels.TmlFa4Fwd.Proof.Cert.Paths1
import Kernels.TmlFa4Fwd.Proof.Cert.Paths2
import Kernels.TmlFa4Fwd.Proof.Cert.Paths3
import Kernels.TmlFa4Fwd.Proof.Cert.Paths5
import Kernels.TmlFa4Fwd.Proof.Cert.Paths6
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.Step.Combinators
import Tactics.PccClose
import Mathlib.Tactic.FinCases

public section

/-! # Pure-PCC v5.3 startup thread refinement (`Ref/StartupV5.lean`)

Proves `start_atD` (ABI prefix pcs 0..24), `stepAt` (all 56 non-exit sites of Startup), and
`shape` (`Ev` event shapes) over `Cert.Shard0`, `Cert.Paths0`, and the 5 role-dispatch paths,
with zero `Lemmas/Flow` imports and zero external `public_rdeps`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Startup
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open Cert Cert.Shard0 Cert.Paths0

noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Assumption transparency for local Core instructions -/

private theorem execLocalA_core {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : t.pc ∉ Assumptions.swExp2Sites) (hop : Assumptions.coreOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  rw [Assumptions.execLocalA_all_eq_numeric, Assumptions.execLocalA_eq_nil hpc hop]
  rfl

private theorem execPath_core_eq {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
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
              · rw [execLocalA_core (hpc ▸ hall.1.1) hall.1.2]; rfl
              · rfl
      rw [hloc]
      cases execInstr [] L g hd.2 t with
      | none => rfl
      | some u => exact ih hall.2
    · rw [ite_eq_right hpc, ite_eq_right hpc]

private theorem trunc32_cast (n : Nat) :
    truncBits 32 (↑n : BitVec 64) = BitVec.ofNat 64 (n % 2 ^ 32) := by
  simp only [truncBits]
  congr 1
  exact Nat.mod_mod_of_dvd n (by decide)

local macro "pcc_startup" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    pcc_unroll_run [w32, decide_true, decide_false, $ts,*]))

/-! ## 2. Semantic register anchor equalities -/

private theorem rAbi_eq :
    dstRegAt 0 = 1 ∧ dstRegAt 1 = 7495 ∧ dstRegAt 2 = 7494 ∧ dstRegAt 3 = 7493 ∧
    dstRegAt 4 = 1663 ∧ dst1RegAt 4 = 1664 ∧ dstRegAt 5 = 7492 ∧ dstRegAt 6 = 7499 ∧
    dstRegAt 7 = 7498 ∧ dstRegAt 8 = 7497 ∧ dstRegAt 9 = 7496 ∧ dstRegAt 10 = 7501 ∧
    dstRegAt 11 = 7500 ∧ dstRegAt 12 = 7502 ∧ dstRegAt 13 = 7503 ∧ dstRegAt 14 = 7505 ∧
    dstRegAt 15 = 7504 ∧ dstRegAt 16 = 7291 ∧ dstRegAt 17 = 7290 ∧ dstRegAt 18 = 7289 ∧
    dstRegAt 19 = 7506 ∧ dstRegAt 20 = 7292 ∧ dstRegAt 21 = 7293 ∧ dstRegAt 22 = 7294 ∧
    dstRegAt 23 = 7295 ∧ dstRegAt 24 = 1665 := by
  (repeat' apply And.intro) <;> kernel_rfl

private theorem rStartup_eq :
    dstRegAt 25 = 2535 ∧ dstRegAt 26 = 1061 ∧ dstRegAt 33 = 1672 ∧
    dstRegAt 34 = 1673 ∧ dstRegAt 35 = 1062 ∧ dstRegAt 52 = 1063 ∧
    dstRegAt 54 = 1064 ∧ dstRegAt 69 = 1065 ∧ dstRegAt 71 = 1066 ∧
    dstRegAt 86 = 1067 ∧ dstRegAt 88 = 1068 ∧ dstRegAt 102 = 6495 ∧
    dstRegAt 131 = 2390 ∧ dstRegAt 133 = 1069 ∧ dstRegAt 147 = 1070 ∧
    dstRegAt 149 = 6497 ∧ dstRegAt 164 = 1071 ∧ dstRegAt 174 = 1072 ∧
    dstRegAt 178 = 7170 ∧ dstRegAt 1901 = 1178 ∧ dstRegAt 1906 = 7203 ∧
    dstRegAt 2768 = 7228 ∧ dstRegAt 3101 = 7247 ∧ dstRegAt 7745 = 7277 := by
  (repeat' apply And.intro) <;> kernel_rfl

/-! ## 3. Parameter-object helpers for the ABI prefix and dispatch -/

private theorem abiRegs_frame {p : Params} {L : Launch} {t t' : TState}
    (h : AbiRegs p L t) (heq : ∀ r ∈ ([1, 7495, 7494, 7493, 1663, 1664, 7492, 7499, 7498, 7497,
      7496, 7501, 7500, 7502, 7503, 7505, 7504, 7291, 7290, 7289, 7506, 7292, 7293, 7294,
      7295, 1665] : List Nat), t'.regs r = t.regs r) : AbiRegs p L t' := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
        h19, h20, h21, h22, h23, h24, h25⟩ := h
  simp only [AbiRegs, rAbi_eq] at *
  refine ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5,
    (heq _ (by simp)).trans h6, (heq _ (by simp)).trans h7,
    (heq _ (by simp)).trans h8, (heq _ (by simp)).trans h9,
    (heq _ (by simp)).trans h10, (heq _ (by simp)).trans h11,
    (heq _ (by simp)).trans h12, (heq _ (by simp)).trans h13,
    (heq _ (by simp)).trans h14, (heq _ (by simp)).trans h15,
    (heq _ (by simp)).trans h16, (heq _ (by simp)).trans h17,
    (heq _ (by simp)).trans h18, (heq _ (by simp)).trans h19,
    (heq _ (by simp)).trans h20, (heq _ (by simp)).trans h21,
    (heq _ (by simp)).trans h22, (heq _ (by simp)).trans h23,
    (heq _ (by simp)).trans h24, (heq _ (by simp)).trans h25⟩

private theorem abiRegs_over {p : Params} {L : Launch} {pc pc' sub : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : AbiRegs p L ⟨pc, regs, cf, sub, acc, none⟩)
    (hf : ([1, 7495, 7494, 7493, 1663, 1664, 7492, 7499, 7498, 7497, 7496, 7501, 7500, 7502,
      7503, 7505, 7504, 7291, 7290, 7289, 7506, 7292, 7293, 7294, 7295, 1665] : List Nat).all
      (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    AbiRegs p L ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ :=
  abiRegs_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)

private theorem sharedOffs_frame {x1 : BitVec 64} {t t' : TState}
    (h : SharedOffs x1 t)
    (heq : ∀ r ∈ ([1063, 1064, 1065, 1066, 1067, 1068, 6495, 2390, 1069, 1070, 6497, 1071] :
      List Nat), t'.regs r = t.regs r) : SharedOffs x1 t' := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only [SharedOffs, rStartup_eq] at *
  refine ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5,
    (heq _ (by simp)).trans h6, (heq _ (by simp)).trans h7,
    (heq _ (by simp)).trans h8, (heq _ (by simp)).trans h9,
    (heq _ (by simp)).trans h10, (heq _ (by simp)).trans h11⟩

/-! ## 4. Event-site firing lemmas -/

private theorem fires_mbarInit_cont {L : Launch} {g pc r : Nat} {off : Int} {cnt : Opnd}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarInit r off cnt)) e (some u)) :
    (∃ l c, e = ⟨pc, .mbInit l c⟩) ∧ u = PTX.next t := by
  simp only [eventTmpl, tmaTmpl, widenMbarScope, ofExec, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at hf
  cases hm : mbarLoc L g t r off with
  | error f => simp [hm, Fires] at hf
  | ok l =>
    cases hn : readBits L g t 32 cnt with
    | error f => simp [hm, hn, Fires] at hf
    | ok n =>
      simp only [hm, hn] at hf
      by_cases hok : 0 < n.toNat ∧ n.toNat < 2 ^ 20
      · simp only [hok, and_self, ↓reduceIte] at hf
        by_cases hcl : (Assumptions.all.any fun x => x.clusterScopeMbar t.pc) = true
        · simp only [hcl, ↓reduceIte, Fires] at hf
          exact ⟨⟨l, n.toNat, hf.1⟩, Option.some.inj hf.2⟩
        · simp only [hcl, Fires] at hf
          exact ⟨⟨l, n.toNat, hf.1⟩, Option.some.inj hf.2⟩
      · simp only [hok, ↓reduceIte] at hf
        by_cases hcl : (Assumptions.all.any fun x => x.clusterScopeMbar t.pc) = true
        · simp [hcl, Fires] at hf
        · simp [hcl, Fires] at hf

private theorem fires_mbarInit_ev {L : Launch} {g pc r : Nat} {off : Int} {cnt : Opnd}
    {t : TState} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarInit r off cnt)) e o) :
    (∃ l c, e.kind = .mbInit l c) ∨ ∃ f, e.kind = .ub f := by
  simp only [eventTmpl, tmaTmpl, widenMbarScope, ofExec, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at hf
  by_cases hcl : (Assumptions.all.any fun x => x.clusterScopeMbar t.pc) = true <;>
    simp only [hcl, ↓reduceIte] at hf
  all_goals
    cases hm : mbarLoc L g t r off with
    | error f => simp only [hm, Fires] at hf; exact .inr ⟨f, by rw [hf.1]⟩
    | ok l =>
      cases hn : readBits L g t 32 cnt with
      | error f => simp only [hm, hn, Fires] at hf; exact .inr ⟨f, by rw [hf.1]⟩
      | ok n =>
        simp only [hm, hn] at hf
        by_cases hok : 0 < n.toNat ∧ n.toNat < 2 ^ 20
        · simp only [hok, Fires] at hf; exact .inl ⟨l, n.toNat, by rw [hf.1]⟩
        · simp only [hok, Fires] at hf; exact .inr ⟨_, by rw [hf.1]⟩

/-! ## 5. Code-lookup helpers for `elect` and `init` families -/

private def electInstr (j : Fin 16) : Instr :=
  (Shard0.shardCode[electPc j - Shard0.basePc]?).getD Shard0.instr_elect_0

private theorem electInstr_code (j : Fin 16) :
    kernel.code[electPc j]? = some (electInstr j) :=
  shard_code_fin Shard0.shardCode_ok (pc := electPc) (ins := electInstr) (by kernel_rfl) j

private def initInstr (n : Fin 34) : Instr :=
  (Shard0.shardCode[initPc n - Shard0.basePc]?).getD Shard0.instr_mbarInit_0

private theorem initInstr_code (n : Fin 34) :
    kernel.code[initPc n]? = some (initInstr n) :=
  shard_code_fin Shard0.shardCode_ok (pc := initPc) (ins := initInstr) (by kernel_rfl) n

/-! ## 6. Event shape theorem (`Ev`) -/

theorem shape {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev L g d e := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  cases hs : d.site with
  | sh j =>
    simp only [Ev, hs]
    rw [hs] at hc hf
    fin_cases j
    · simp only [Site.pc] at hc hf
      have hva : readValue L g t 32 (.reg 1665) = .ok (b32 L.sharedBase) := by
        have h24 := hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        simp only [rAbi_eq] at h24
        simp [readValue, readReg, h24, pure, Except.pure]
      obtain ⟨r, ok, he, -⟩ :=
        site_shfl_idx (p := none) hc Shard0.code_shfl_0 hm (by decide) hb32
          hva rfl (readBits_imm (n := 0) (by decide)) (readBits_imm (n := 31) (by decide)) hf
      exact ⟨r, ok, by simp [he]⟩
    · simp only [Site.pc] at hc hf
      have hva : readValue L g t 32 (.reg 1672) = .ok (w32 (warpW L g)) := by
        have hreg := hat.2.2.2.2.2
        simp only [SiteRegs, hs, rStartup_eq] at hreg
        simp [readValue, readReg, hreg.2.2, pure, Except.pure]
      obtain ⟨r, ok, he, -⟩ :=
        site_shfl_idx (p := none) hc Shard0.code_shfl_1 hm (by decide) hb32
          hva rfl (readBits_imm (n := 0) (by decide)) (readBits_imm (n := 31) (by decide)) hf
      exact ⟨r, ok, by simp [he]⟩
    · simp only [Site.pc] at hc hf
      have hva : readValue L g t 32 (.reg 1673) = .ok (w32 d.x2) := by
        have hreg := hat.2.2.2.2.2
        simp only [SiteRegs, hs, rStartup_eq] at hreg
        simp [readValue, readReg, hreg.2.2, pure, Except.pure]
      obtain ⟨r, ok, he, -⟩ :=
        site_shfl_idx (p := none) hc Shard0.code_shfl_2 hm (by decide) hb32
          hva rfl (readBits_imm (n := 0) (by decide)) (readBits_imm (n := 31) (by decide)) hf
      exact ⟨r, ok, by simp [he]⟩
  | fence =>
    simp only [Ev, hs]
    rw [hs] at hc hf; simp only [Site.pc] at hc hf
    obtain ⟨he, -⟩ := site_fence_mbar_init hc Shard0.code_fence_0 hf
    simp [he]
  | bar =>
    simp only [Ev, hs]
    rw [hs] at hc hf; simp only [Site.pc] at hc hf
    obtain ⟨he, -⟩ := site_bar_sync hc Shard0.code_bar_0
      (readBits_imm (n := 0) (by decide)) (by decide) hf
    simp [he]
  | elect j =>
    have hcode := electInstr_code j
    have hshape : (List.finRange 16).all (fun k =>
        match electInstr k with
        | ⟨none, .warp ⟨.elect, none, [some _, some _], [], some (.imm (-1))⟩⟩ => true
        | _ => false) = true := by decide +kernel
    have hok := fin_all_of_check hshape j
    simp only [Ev, hs]
    rw [hs] at hc hf; simp only [Site.pc] at hc hf
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    split at hok
    · rename_i dst pr heq
      have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
        simp only [electMember, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 2 ^ 32 - 1 < 2 ^ 64), Nat.testBit_two_pow_sub_one]
        exact ⟨Nat.mod_lt _ (by decide : 0 < 32),
          decide_eq_true (Nat.mod_lt _ (by decide : 0 < 32))⟩
      obtain ⟨inst, ld, he, -⟩ := site_elect hcode (heq ▸ hcode) hm hmem hf
      exact .inl ⟨inst, ld, by simp [he, Site.pc]⟩
    · contradiction
  | init n =>
    have hcode := initInstr_code n
    have hshape : (List.finRange 34).all (fun k =>
        match initInstr k with
        | ⟨none, .mbarInit _ _ (.reg _)⟩ => true
        | _ => false) = true := by decide +kernel
    have hok := fin_all_of_check hshape n
    simp only [Ev, hs]
    rw [hs] at hc hf; simp only [Site.pc] at hc hf
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    split at hok
    · rename_i r off cnt heq
      rw [heq] at hf
      exact fires_mbarInit_ev hf
    · contradiction
  | enter _ => simp only [Ev, hs]

/-! ## 7. ABI prefix (`start_atD`, pcs 0..24) -/

private theorem paramWord {L : Launch} {name : String} : ∀ {n x off : Nat},
    x < 256 ^ n →
    (∀ k < n, L.paramBytes name (off + k) = some (leByte x k)) →
    paramNat L name off n = x
  | 0, x, _, hx, _ => by simp only [pow_zero] at hx; simp [paramNat, show x = 0 by omega]
  | n + 1, x, off, hx, h => by
    have h0 : L.paramBytes name off = some (leByte x 0) := by simpa using h 0 (by omega)
    have hx' : x / 256 < 256 ^ n := (Nat.div_lt_iff_lt_mul (by decide)).2 (by
      simpa only [pow_succ] using hx)
    have h' : ∀ k < n, L.paramBytes name (off + 1 + k) = some (leByte (x / 256) k) := by
      intro k hk
      rw [show off + 1 + k = off + (k + 1) by omega, h (k + 1) (by omega)]
      simp only [leByte, Nat.div_div_eq_div_mul, pow_succ']
    simp only [paramNat, h0, Option.getD_some, paramWord hx' h', leByte,
      pow_zero, Nat.div_one, BitVec.toNat_ofNat]
    exact Nat.mod_add_div x 256

private theorem objectWord {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m)
    {i off bytes value : Nat} (h : (i, off, bytes, value) ∈ p.objectWords) :
    ParamSupplied L (param i) off bytes ∧ paramNat L (param i) off bytes = value := by
  obtain ⟨hb, hr⟩ := hp.objectBytes i off bytes value h
  exact ⟨fun k hk => ⟨leByte value k, hr k hk⟩, paramWord hb hr⟩

private theorem execLocalA_eq_core {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : t.pc < 179) (hop : Assumptions.coreOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  apply execLocalA_core _ hop
  intro hmem
  have hlt : ∀ pc ∈ Assumptions.swExp2Sites, 179 ≤ pc := by decide
  exact Nat.not_lt.mpr (hlt t.pc hmem) hpc

private theorem run_lands {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    {P : TState → Prop} (hc : checkCodeTable kernel path)
    (h : ∃ t', execPath Assumptions.all L g path t = some t' ∧ P t') :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧ P t' := by
  obtain ⟨t', hx, hp⟩ := h
  exact ⟨t', run_rtg (runPath_generic hc hx), hp⟩

private theorem kernelName : kernel.name =
    "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object_at__tenso\
    r000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16o1i64div8_\
    0" := rfl

private theorem dec1 : toString (1 : Nat) = "1" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by decide), Nat.digitChar_eq_one.mpr rfl]; rfl
private theorem dec2 : toString (2 : Nat) = "2" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by decide), Nat.digitChar_eq_two.mpr rfl]; rfl
private theorem dec4 : toString (4 : Nat) = "4" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by decide), Nat.digitChar_eq_four.mpr rfl]; rfl
private theorem dec5 : toString (5 : Nat) = "5" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by decide), Nat.digitChar_eq_five.mpr rfl]; rfl
private theorem dec6 : toString (6 : Nat) = "6" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by decide), Nat.digitChar_eq_six.mpr rfl]; rfl
private theorem dec7 : toString (7 : Nat) = "7" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by decide), Nat.digitChar_eq_seven.mpr rfl]; rfl
private theorem dec9 : toString (9 : Nat) = "9" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by decide), Nat.digitChar_eq_nine.mpr rfl]; rfl
private theorem dec10 : toString (10 : Nat) = "10" := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
  simp only [show (10 / 10 : Nat) = 1 by decide, show (10 % 10 : Nat) = 0 by decide,
    Nat.repr_of_lt (n := 0) (by decide), Nat.repr_of_lt (n := 1) (by decide),
    Nat.digitChar_eq_zero.mpr rfl, Nat.digitChar_eq_one.mpr rfl]; rfl
private theorem dec11 : toString (11 : Nat) = "11" := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
  simp only [show (11 / 10 : Nat) = 1 by decide, show (11 % 10 : Nat) = 1 by decide,
    Nat.repr_of_lt (n := 1) (by decide), Nat.digitChar_eq_one.mpr rfl]; rfl
private theorem dec19 : toString (19 : Nat) = "19" := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
  simp only [show (19 / 10 : Nat) = 1 by decide, show (19 % 10 : Nat) = 9 by decide,
    Nat.repr_of_lt (n := 1) (by decide), Nat.repr_of_lt (n := 9) (by decide),
    Nat.digitChar_eq_one.mpr rfl, Nat.digitChar_eq_nine.mpr rfl]; rfl
private theorem dec24 : toString (24 : Nat) = "24" := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr (by decide)]
  simp only [show (24 / 10 : Nat) = 2 by decide, show (24 % 10 : Nat) = 4 by decide,
    Nat.repr_of_lt (n := 2) (by decide), Nat.repr_of_lt (n := 4) (by decide),
    Nat.digitChar_eq_two.mpr rfl, Nat.digitChar_eq_four.mpr rfl]; rfl

private theorem lpo64 {L : Launch} {p : String} {t : TState} {off d val : Nat}
    (h : ParamSupplied L p off 8 ∧ paramNat L p off 8 = val) :
    loadParamObject L 64 64 p t off [d] = .ok (setReg t d (b64 val)) := by
  rw [loadParamObject_one (w := 64) (dw := 64) (by simpa using h.1)]
  simp [show (64 : Nat) / 8 = 8 by decide, h.2, paramElem, b64]

private theorem lpo32_2 {L : Launch} {p : String} {t : TState} {off d1 d2 v1 v2 : Nat}
    (hs : ParamSupplied L p off 8) (h1 : paramNat L p off 4 = v1)
    (h2 : paramNat L p (off + 4) 4 = v2) :
    loadParamObject L 32 32 p t off [d1, d2] =
      .ok (setReg (setReg t d1 (b32 v1)) d2 (b32 v2)) := by
  rw [loadParamObject_two (w := 32) (dw := 32) (by simpa using hs)]
  simp [show (32 : Nat) / 8 = 4 by decide, h1, h2, paramElem, b32]

/-- The ABI prefix (pcs 0..24) reaches `sh 0` (pc 25) with all 26 `AbiRegs`. -/
theorem start_atD {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    ∃ t, Relation.ReflTransGen (Tau kernel Assumptions.all L g) {} t ∧
      AtD p L g ⟨.sh 0, 0, 0, 0⟩ t ∧ True := by
  have h1_40 := objectWord hp (i := 1) (off := 40) (bytes := 8) (value := p.kLayout.pageStride)
    (by simp [Params.objectWords])
  have h1_32 := objectWord hp (i := 1) (off := 32) (bytes := 8) (value := p.kLayout.headStride)
    (by simp [Params.objectWords])
  have h1_24 := objectWord hp (i := 1) (off := 24) (bytes := 8) (value := p.kLayout.rowStride)
    (by simp [Params.objectWords])
  have h1_8 := objectWord hp (i := 1) (off := 8) (bytes := 4) (value := 16)
    (by simp [Params.objectWords])
  have h1_12 := objectWord hp (i := 1) (off := 12) (bytes := 4) (value := p.kvHeads)
    (by simp [Params.objectWords])
  have h1_0 := objectWord hp (i := 1) (off := 0) (bytes := 8) (value := p.kLayout.base)
    (by simp [Params.objectWords])
  have h2_40 := objectWord hp (i := 2) (off := 40) (bytes := 8) (value := p.vLayout.pageStride)
    (by simp [Params.objectWords])
  have h2_32 := objectWord hp (i := 2) (off := 32) (bytes := 8) (value := p.vLayout.headStride)
    (by simp [Params.objectWords])
  have h2_24 := objectWord hp (i := 2) (off := 24) (bytes := 8) (value := p.vLayout.rowStride)
    (by simp [Params.objectWords])
  have h2_0 := objectWord hp (i := 2) (off := 0) (bytes := 8) (value := p.vLayout.base)
    (by simp [Params.objectWords])
  have h4_16 := objectWord hp (i := 4) (off := 16) (bytes := 8) (value := p.lseStride)
    (by simp [Params.objectWords])
  have h4_0 := objectWord hp (i := 4) (off := 0) (bytes := 8) (value := p.lseBase)
    (by simp [Params.objectWords])
  have h5_0 := objectWord hp (i := 5) (off := 0) (bytes := 8) (value := p.cuQBase)
    (by simp [Params.objectWords])
  have h6_0 := objectWord hp (i := 6) (off := 0) (bytes := 8) (value := p.usedKBase)
    (by simp [Params.objectWords])
  have h7_16 := objectWord hp (i := 7) (off := 16) (bytes := 8) (value := p.pageTableStride)
    (by simp [Params.objectWords])
  have h7_0 := objectWord hp (i := 7) (off := 0) (bytes := 8) (value := p.pageTableBase)
    (by simp [Params.objectWords])
  have h24_0 := objectWord hp (i := 24) (off := 0) (bytes := 8) (value := p.cuQBase)
    (by simp [Params.objectWords])
  have hsb : L.sharedBase < 2 ^ 32 := by have := hp.shared.2.1; omega
  have hlb : L.localBase < 2 ^ 64 := by have := hp.localMemory.2.1; omega
  have hlb0 : L.localBase + 0 < 2 ^ 64 := by have := hp.localMemory.2.1; omega
  have hlb32 : L.localBase + 32 < 2 ^ 64 := by have := hp.localMemory.2.1; omega
  have hlb64 : L.localBase + 64 < 2 ^ 64 := by have := hp.localMemory.2.1; omega
  have hlb96 : L.localBase + 96 < 2 ^ 64 := by have := hp.localMemory.2.1; omega
  have h1_8_12 : ParamSupplied L (param 1) 8 8 := by
    intro k hk
    by_cases hk' : k < 4
    · exact h1_8.1 k hk'
    · simpa only [show 12 + (k - 4) = 8 + k by omega] using h1_12.1 (k - 4) (by omega)
  have hp1 : param 1 = "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwa\
rdSm100_object_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
16gmemalign16o1i64div8_0_param_1" := by simp only [param, kernelName, dec1]; rfl
  have hp2 : param 2 = "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwa\
rdSm100_object_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
16gmemalign16o1i64div8_0_param_2" := by simp only [param, kernelName, dec2]; rfl
  have hp4 : param 4 = "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwa\
rdSm100_object_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
16gmemalign16o1i64div8_0_param_4" := by simp only [param, kernelName, dec4]; rfl
  have hp5 : param 5 = "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwa\
rdSm100_object_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
16gmemalign16o1i64div8_0_param_5" := by simp only [param, kernelName, dec5]; rfl
  have hp6 : param 6 = "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwa\
rdSm100_object_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
16gmemalign16o1i64div8_0_param_6" := by simp only [param, kernelName, dec6]; rfl
  have hp7 : param 7 = "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwa\
rdSm100_object_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
16gmemalign16o1i64div8_0_param_7" := by simp only [param, kernelName, dec7]; rfl
  have hp9 : param 9 = "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwa\
rdSm100_object_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
16gmemalign16o1i64div8_0_param_9" := by simp only [param, kernelName, dec9]; rfl
  have hp10 : param 10 = "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionFor\
wardSm100_object_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptr\
bf16gmemalign16o1i64div8_0_param_10" := by simp only [param, kernelName, dec10]; rfl
  have hp11 : param 11 = "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionFor\
wardSm100_object_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptr\
bf16gmemalign16o1i64div8_0_param_11" := by simp only [param, kernelName, dec11]; rfl
  have hp24 : param 24 = "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionFor\
wardSm100_object_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptr\
bf16gmemalign16o1i64div8_0_param_24" := by simp only [param, kernelName, dec24]; rfl
  rw [hp1] at h1_40 h1_32 h1_24 h1_8 h1_12 h1_0 h1_8_12
  rw [hp2] at h2_40 h2_32 h2_24 h2_0
  rw [hp4] at h4_16 h4_0
  rw [hp5] at h5_0
  rw [hp6] at h6_0
  rw [hp7] at h7_16 h7_0
  rw [hp24] at h24_0
  apply run_lands Paths0.path_entry_0_ok
  apply Exists.intro
  constructor
  · dsimp only [Paths0.path_entry_0]
    pcc_startup [execLocalA_eq_core, Functor.map, Except.map,
      Int.toNat_zero, Int.toNat_natCast, exec_truncBits_64,
      show (40 : Int).toNat = 40 by decide, show (32 : Int).toNat = 32 by decide,
      show (24 : Int).toNat = 24 by decide, show (16 : Int).toNat = 16 by decide,
      show (8 : Int).toNat = 8 by decide,
      lpo64 h1_40, lpo64 h1_32, lpo64 h1_24, lpo32_2 h1_8_12 h1_8.2 h1_12.2, lpo64 h1_0,
      lpo64 h2_40, lpo64 h2_32, lpo64 h2_24, lpo64 h2_0,
      lpo64 h4_16, lpo64 h4_0, lpo64 h5_0, lpo64 h6_0,
      lpo64 h7_16, lpo64 h7_0, lpo64 h24_0,
      pcc_arith, b32, b64]
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, trivial⟩, trivial⟩
    unfold AbiRegs
    simp only [rAbi_eq, hp9, hp10, hp11]
    pcc_post [pcc_arith, b32, b64, Nat.add_zero]

/-! ## 8. Startup `StepAt` (all 56 non-exit sites) -/

private theorem execPath_append {L : Launch} {g : Nat} {p1 p2 : List (Nat × Instr)}
    {t t1 t2 : TState}
    (h1 : execPath Assumptions.all L g p1 t = some t1)
    (h2 : execPath Assumptions.all L g p2 t1 = some t2) :
    execPath Assumptions.all L g (p1 ++ p2) t = some t2 := by
  induction p1 generalizing t with
  | nil => simp only [execPath, Option.some.injEq] at h1; subst h1; exact h2
  | cons hd tl ih =>
    simp only [List.cons_append, execPath] at h1 ⊢
    split at h1
    · rename_i hpc
      rw [ite_eq_left hpc]
      cases hstep : execInstr Assumptions.all L g hd.2 t with
      | none => simp [hstep] at h1
      | some u =>
        simp only [hstep] at h1 ⊢
        exact ih h1
    · cases h1

private theorem shfl_stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {pc dreg sreg : Nat} (sv : Value) (hbytes : sv.bytes = 4)
    (hpc : d.site.pc = pc)
    (hcode : kernel.code[pc]? = some ⟨none, .warp
      { kind := .shfl .idx, ty := some (.int .b 32), dsts := [some dreg],
        srcs := [.reg sreg, .imm 0, .imm 31], mask := some (.imm (-1)) }⟩)
    (hval : ∀ t, AtD p L g d t → t.regs sreg = some sv)
    (hpost : ∀ t r ok, AtD p L g d t →
      Step.Post (code p L g).toInline d ⟨pc, .shfl .idx sv 0 31 r ok⟩
        (PTX.next (setReg t dreg r))) :
    (code p L g).toInline.StepAt d := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm : ∀ t, readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := fun t => by
    pcc_close [readBits, truncBits, pure, Except.pure]
  refine stepAt_of_post (hcode := by change kernel.code[d.site.pc]? = _; rw [hpc]; exact hcode)
    rfl rfl fun {t e u} hat _ hf => ?_
  change Fires d.site.pc _ _ _ at hf
  rw [hpc] at hf
  have hva : readValue L g t 32 (.reg sreg) = .ok sv := by
    simp [readValue, readReg, hval t hat, pure, Except.pure]
  obtain ⟨r, ok, he, ho⟩ := site_shfl_idx (p := none) hcode hcode (hm t) (by decide) hb32
    hva hbytes (readBits_imm (n := 0) (by decide)) (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj ho.symm
  rw [he]
  exact hpost t r ok hat

private theorem stepAt_sh0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} (hs : d.site = .sh 0) : (code p L g).toInline.StepAt d := by
  obtain ⟨s, x1, x2, x3⟩ := d; simp only at hs; subst hs
  refine shfl_stepAt hp (b32 L.sharedBase) rfl rfl Shard0.code_shfl_0
    (fun t hat => ?_) (fun t r ok hat => ?_)
  · have h24 := hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    simp only [rAbi_eq] at h24; exact h24
  · cases r with
    | bits w x =>
      by_cases hw : w = 32
      · subst hw
        refine Step.Post.lands (path := Paths0.path_entry_1) rfl Paths0.path_entry_1_ok ?_
        have hpc : t.pc = 25 := hat.1
        have hf : t.fault = none := hat.2.1
        have hsub : t.sub = 0 := hat.2.2.1
        have hacc : t.acc = [] := hat.2.2.2.1
        cases t; simp only at hpc hf hsub hacc; subst hpc hf hsub hacc
        apply Exists.intro; constructor
        · dsimp only [Paths0.path_entry_1]
          pcc_startup [execLocalA_eq_core, PTX.next, setReg, sregValue]
        · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, trivial⟩
          · exact abiRegs_frame hat.2.2.2.2.1 fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl <;> pcc_frame [Function.update]
          · simp only [SiteRegs, rStartup_eq, w32, warpW, sreg, mad32, shru, r32, i32]
            pcc_post [Function.update, pcc_arith, show ¬(5 ≥ 32) by decide, ↓reduceIte]
      · exact Step.Post.stop (by simp [code, succ, word32, hw])
    | _ => exact Step.Post.stop (by simp [code, succ, word32])

private theorem stepAt_sh1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} (hs : d.site = .sh 1) : (code p L g).toInline.StepAt d := by
  obtain ⟨s, x1, x2, x3⟩ := d; simp only at hs; subst hs
  refine shfl_stepAt hp (w32 (warpW L g)) rfl rfl Shard0.code_shfl_1 (fun t hat => ?_)
    (fun t r ok hat => ?_)
  · have hr := hat.2.2.2.2.2; simp only [SiteRegs, rStartup_eq] at hr; exact hr.2.2
  · cases r with
    | bits w x =>
      by_cases hw : w = 32
      · subst hw
        refine Step.Post.here rfl ?_ trivial
        have hpc : t.pc = 34 := hat.1
        have hf : t.fault = none := hat.2.1
        have hsub : t.sub = 0 := hat.2.2.1
        have hacc : t.acc = [] := hat.2.2.2.1
        have hr := hat.2.2.2.2.2; simp only [SiteRegs, rStartup_eq] at hr
        refine ⟨by simp [PTX.next, setReg, hpc, Site.pc], hf, hsub, hacc, ?_, ?_⟩
        · exact abiRegs_frame hat.2.2.2.2.1 fun r hr' => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
            rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl <;> simp [PTX.next, setReg, Function.update]
        · simp only [SiteRegs, rStartup_eq, PTX.next, setReg, Function.update]
          exact ⟨by simpa using hr.1, by simpa using hr.2.1, rfl⟩
      · exact Step.Post.stop (by simp [code, succ, word32, hw])
    | _ => exact Step.Post.stop (by simp [code, succ, word32])

private theorem stepAt_fence {p : Params} {L : Launch} {g : Nat}
    {d : D} (hs : d.site = .fence) : (code p L g).toInline.StepAt d := by
  obtain ⟨s, x1, x2, x3⟩ := d; simp only at hs; subst hs
  refine stepAt_of_post (hcode := Shard0.code_fence_0) rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨he, ho⟩ := site_fence_mbar_init Shard0.code_fence_0 Shard0.code_fence_0 hf
  obtain rfl := Option.some.inj ho.symm
  refine Step.Post.here rfl ?_ trivial
  exact ⟨by simp [PTX.next, hat.1, Site.pc],
    hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, hat.2.2.2.2.2⟩

/-- Dispatch helper: parameter 19 (`p.batch`) load from `Pre.values`. -/
private theorem param19_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16\
      gmemalign16o1i64div8_0_param_19" = some p.batch := by
  have h := (hp.values (19, p.batch) (by simp [Params.scalarWords])).2
  have hp19 : param 19 = "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionFor\
wardSm100_object_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptr\
bf16gmemalign16o1i64div8_0_param_19" := by simp only [param, kernelName, dec19]; rfl
  rwa [hp19] at h

private theorem execLocalA_batch_core {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : t.pc ∈ ([174, 175, 176, 177, 178, 1901, 1902, 1903, 1904, 1905, 1906, 2768,
      3099, 3100, 3101, 7742, 7743, 7744, 7745] : List Nat))
    (hop : Assumptions.coreOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  apply execLocalA_core _ hop
  intro hmem
  have hdisj : ∀ pc ∈ ([174, 175, 176, 177, 178, 1901, 1902, 1903, 1904, 1905, 1906, 2768,
      3099, 3100, 3101, 7742, 7743, 7744, 7745] : List Nat),
      pc ∉ Assumptions.swExp2Sites := by decide
  exact hdisj t.pc hpc hmem

private theorem stepAt_bar_loader {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {x1 x2 x3 : BitVec 64} {t1 : TState} (hpc : t1.pc = 174) (hfl : t1.fault = none)
    (habi : AbiRegs p L t1) (hr : SiteRegs p L g ⟨.bar, x1, x2, x3⟩ t1)
    (hc1 : scmpi .ne .b (andi x3 (-2)) 14 = false) :
    Step.Post (code p L g).toInline ⟨.bar, x1, x2, x3⟩ ⟨pc_bar_0, .bar (0#64).toNat⟩ t1 := by
  simp only [SiteRegs, rStartup_eq] at hr
  have hp19 := param19_eq hp
  refine Step.Post.lands (path := Paths0.path_entry_45 ++ Paths0.path_entry_46)
    (by simp [code, succ, enterOf, hc1]; rfl)
    (Step.checkCodeTable_append Paths0.path_entry_45_ok Paths0.path_entry_46_ok) ?_
  apply Exists.intro; constructor
  · dsimp only [Paths0.path_entry_45, Paths0.path_entry_46, List.cons_append, List.nil_append]
    rw [PTX.V5.Cert.execPath_over hfl]
    have hc1' := hc1
    simp only [scmpi, andi, r32, i32, PTX.compare, decide_eq_false_iff_not] at hc1'
    pcc_startup [hpc, hfl, hr.1, hr.2.1, hr.2.2.1, hp19, sregValue, eq_false hc1']
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, trivial⟩
    · exact abiRegs_frame habi fun r hrm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
        rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;> pcc_frame []
    · simp only [SiteRegs, rStartup_eq, w32, sreg, ctaX]
      refine ⟨by pcc_frame [hr.1], by pcc_frame [hr.2.1], by pcc_frame [hr.2.2.1],
        by pcc_post [pcc_arith], sharedOffs_frame hr.2.2.2 fun r hrm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
          rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl <;> pcc_frame [],
        by pcc_post [pcc_arith, trunc32_cast]⟩

private theorem stepAt_bar_epilogue {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {x1 x2 x3 : BitVec 64} {t1 : TState} (hpc : t1.pc = 174) (hfl : t1.fault = none)
    (hsub : t1.sub = 0) (hacc : t1.acc = []) (habi : AbiRegs p L t1)
    (hr : SiteRegs p L g ⟨.bar, x1, x2, x3⟩ t1)
    (hc1 : scmpi .ne .b (andi x3 (-2)) 14 = true) (hc2 : scmpi .eq .b x3 13 = true) :
    Step.Post (code p L g).toInline ⟨.bar, x1, x2, x3⟩ ⟨pc_bar_0, .bar (0#64).toNat⟩ t1 := by
  simp only [SiteRegs, rStartup_eq] at hr
  have hp19 := param19_eq hp
  refine Step.Post.lands
    (path := Paths0.path_entry_45 ++ Paths1.path_entry_423 ++ Paths2.path_entry_594)
    (by simp [code, succ, enterOf, hc1, hc2]; rfl)
    (Step.checkCodeTable_append (Step.checkCodeTable_append Paths0.path_entry_45_ok
      Paths1.path_entry_423_ok) Paths2.path_entry_594_ok) ?_
  apply Exists.intro; constructor
  · dsimp only [Paths0.path_entry_45, Paths1.path_entry_423, Paths2.path_entry_594,
      List.cons_append, List.nil_append]
    rw [PTX.V5.Cert.execPath_over hfl]
    have hc1' := hc1; have hc2' := hc2
    simp only [scmpi, andi, r32, i32, PTX.compare, decide_eq_true_eq] at hc1' hc2'
    pcc_startup [hpc, hfl, hr.1, hr.2.1, hr.2.2.1, hp19, sregValue,
      eq_true hc1', eq_true hc2']
  · refine ⟨⟨rfl, rfl, hsub, hacc, ?_, ?_⟩, trivial⟩
    · exact abiRegs_frame habi fun r hrm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
        rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;> pcc_frame []
    · simp only [SiteRegs, rStartup_eq, w32, sreg, ctaX, addi, r32, i32]
      refine ⟨by pcc_frame [hr.1], by pcc_frame [hr.2.1], by pcc_frame [hr.2.2.1],
        by pcc_post [pcc_arith], sharedOffs_frame hr.2.2.2 fun r hrm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
          rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl <;> pcc_frame [],
        by pcc_post [pcc_arith, trunc32_cast], by pcc_post [pcc_arith, trunc32_cast]⟩

private theorem stepAt_bar_mma {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {x1 x2 x3 : BitVec 64} {t1 : TState} (hpc : t1.pc = 174) (hfl : t1.fault = none)
    (habi : AbiRegs p L t1) (hr : SiteRegs p L g ⟨.bar, x1, x2, x3⟩ t1)
    (hc1 : scmpi .ne .b (andi x3 (-2)) 14 = true) (hc2 : scmpi .eq .b x3 13 = false)
    (hc3 : scmpi .ne .b x3 12 = false) :
    Step.Post (code p L g).toInline ⟨.bar, x1, x2, x3⟩ ⟨pc_bar_0, .bar (0#64).toNat⟩ t1 := by
  simp only [SiteRegs, rStartup_eq] at hr
  have hp19 := param19_eq hp
  refine Step.Post.lands
    (path := Paths0.path_entry_45 ++ Paths1.path_entry_423 ++ Paths1.path_entry_424 ++
      Paths1.path_entry_425)
    (by simp [code, succ, enterOf, hc1, hc2, hc3]; rfl)
    (Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
      Paths0.path_entry_45_ok Paths1.path_entry_423_ok) Paths1.path_entry_424_ok)
      Paths1.path_entry_425_ok) ?_
  apply Exists.intro; constructor
  · dsimp only [Paths0.path_entry_45, Paths1.path_entry_423, Paths1.path_entry_424,
      Paths1.path_entry_425, List.cons_append, List.nil_append]
    rw [PTX.V5.Cert.execPath_over hfl]
    have hc1' := hc1; have hc2' := hc2; have hc3' := hc3
    simp only [scmpi, andi, r32, i32, PTX.compare, decide_eq_true_eq] at hc1'
    simp only [scmpi, r32, i32, PTX.compare, decide_eq_false_iff_not] at hc2' hc3'
    pcc_startup [hpc, hfl, hr.1, hr.2.1, hr.2.2.1, hp19, sregValue,
      eq_true hc1', eq_false hc2', eq_false hc3']
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, trivial⟩
    · exact abiRegs_frame habi fun r hrm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
        rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;> pcc_frame []
    · simp only [SiteRegs, rStartup_eq, w32, sreg, ctaX, addi, r32, i32]
      refine ⟨by pcc_frame [hr.1], by pcc_frame [hr.2.1], by pcc_frame [hr.2.2.1],
        by pcc_post [pcc_arith], sharedOffs_frame hr.2.2.2 fun r hrm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
          rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl <;> pcc_frame [],
        by pcc_post [pcc_arith, trunc32_cast], by pcc_post [pcc_arith, trunc32_cast]⟩

private theorem stepAt_bar_softmax {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {x1 x2 x3 : BitVec 64} {t1 : TState} (hpc : t1.pc = 174) (hfl : t1.fault = none)
    (habi : AbiRegs p L t1) (hr : SiteRegs p L g ⟨.bar, x1, x2, x3⟩ t1)
    (hc1 : scmpi .ne .b (andi x3 (-2)) 14 = true) (hc2 : scmpi .eq .b x3 13 = false)
    (hc3 : scmpi .ne .b x3 12 = true) (hc4 : scmpi .gt .s x3 7 = false) :
    Step.Post (code p L g).toInline ⟨.bar, x1, x2, x3⟩ ⟨pc_bar_0, .bar (0#64).toNat⟩ t1 := by
  simp only [SiteRegs, rStartup_eq] at hr
  have hp19 := param19_eq hp
  refine Step.Post.lands
    (path := Paths0.path_entry_45 ++ Paths1.path_entry_423 ++ Paths1.path_entry_424 ++
      Paths3.path_entry_672 ++ Paths3.path_entry_673)
    (by simp [code, succ, enterOf, hc1, hc2, hc3, hc4]; rfl)
    (Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
      (Step.checkCodeTable_append Paths0.path_entry_45_ok Paths1.path_entry_423_ok)
      Paths1.path_entry_424_ok) Paths3.path_entry_672_ok) Paths3.path_entry_673_ok) ?_
  apply Exists.intro; constructor
  · dsimp only [Paths0.path_entry_45, Paths1.path_entry_423, Paths1.path_entry_424,
      Paths3.path_entry_672, Paths3.path_entry_673, List.cons_append, List.nil_append]
    rw [PTX.V5.Cert.execPath_over hfl]
    have hc1' := hc1; have hc2' := hc2; have hc3' := hc3; have hc4' := hc4
    simp only [scmpi, andi, r32, i32, PTX.compare, decide_eq_true_eq] at hc1' hc3'
    simp only [scmpi, r32, i32, PTX.compare, decide_eq_false_iff_not] at hc2' hc4'
    pcc_startup [hpc, hfl, hr.1, hr.2.1, hr.2.2.1, hp19, sregValue,
      eq_true hc1', eq_false hc2', eq_true hc3', eq_false hc4']
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, trivial⟩
    · exact abiRegs_frame habi fun r hrm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
        rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;> pcc_frame []
    · simp only [SiteRegs, rStartup_eq, w32, sreg, ctaX, addi, r32, i32]
      refine ⟨by pcc_frame [hr.1], by pcc_frame [hr.2.1], by pcc_frame [hr.2.2.1],
        by pcc_post [pcc_arith], sharedOffs_frame hr.2.2.2 fun r hrm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
          rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl <;> pcc_frame [],
        by pcc_post [pcc_arith, trunc32_cast], by pcc_post [pcc_arith, trunc32_cast]⟩

private theorem stepAt_bar_corr {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {x1 x2 x3 : BitVec 64} {t1 : TState} (hpc : t1.pc = 174) (hfl : t1.fault = none)
    (habi : AbiRegs p L t1) (hr : SiteRegs p L g ⟨.bar, x1, x2, x3⟩ t1)
    (hc1 : scmpi .ne .b (andi x3 (-2)) 14 = true) (hc2 : scmpi .eq .b x3 13 = false)
    (hc3 : scmpi .ne .b x3 12 = true) (hc4 : scmpi .gt .s x3 7 = true)
    (hc5 : scmpi .ne .b (andi x3 (-4)) 8 = false) :
    Step.Post (code p L g).toInline ⟨.bar, x1, x2, x3⟩ ⟨pc_bar_0, .bar (0#64).toNat⟩ t1 := by
  simp only [SiteRegs, rStartup_eq] at hr
  have hp19 := param19_eq hp
  refine Step.Post.lands
    (path := Paths0.path_entry_45 ++ Paths1.path_entry_423 ++ Paths1.path_entry_424 ++
      Paths3.path_entry_672 ++ Paths5.path_entry_852 ++ Paths6.path_entry_853)
    (by simp [code, succ, enterOf, hc1, hc2, hc3, hc4, hc5]; rfl)
    (Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
      (Step.checkCodeTable_append (Step.checkCodeTable_append Paths0.path_entry_45_ok
        Paths1.path_entry_423_ok) Paths1.path_entry_424_ok) Paths3.path_entry_672_ok)
      Paths5.path_entry_852_ok) Paths6.path_entry_853_ok) ?_
  apply Exists.intro; constructor
  · dsimp only [Paths0.path_entry_45, Paths1.path_entry_423, Paths1.path_entry_424,
      Paths3.path_entry_672, Paths5.path_entry_852, Paths6.path_entry_853,
      List.cons_append, List.nil_append]
    rw [PTX.V5.Cert.execPath_over hfl]
    have hc1' := hc1; have hc2' := hc2; have hc3' := hc3; have hc4' := hc4; have hc5' := hc5
    simp only [scmpi, andi, r32, i32, PTX.compare, decide_eq_true_eq] at hc1' hc3' hc4'
    simp only [scmpi, andi, r32, i32, PTX.compare, decide_eq_false_iff_not] at hc2' hc5'
    pcc_startup [hpc, hfl, hr.1, hr.2.1, hr.2.2.1, hp19, sregValue,
      eq_true hc1', eq_false hc2', eq_true hc3', eq_true hc4', eq_false hc5']
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, trivial⟩
    · exact abiRegs_frame habi fun r hrm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
        rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;> pcc_frame []
    · simp only [SiteRegs, rStartup_eq, w32, sreg, ctaX, addi, r32, i32]
      refine ⟨by pcc_frame [hr.1], by pcc_frame [hr.2.1], by pcc_frame [hr.2.2.1],
        by pcc_post [pcc_arith], sharedOffs_frame hr.2.2.2 fun r hrm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
          rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl <;> pcc_frame [],
        by pcc_post [pcc_arith, trunc32_cast], by pcc_post [pcc_arith, trunc32_cast]⟩

private theorem stepAt_bar_done {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {x1 x2 x3 : BitVec 64} {t1 : TState} (hpc : t1.pc = 174) (hfl : t1.fault = none)
    (habi : AbiRegs p L t1) (hr : SiteRegs p L g ⟨.bar, x1, x2, x3⟩ t1)
    (hc1 : scmpi .ne .b (andi x3 (-2)) 14 = true) (hc2 : scmpi .eq .b x3 13 = false)
    (hc3 : scmpi .ne .b x3 12 = true) (hc4 : scmpi .gt .s x3 7 = true)
    (hc5 : scmpi .ne .b (andi x3 (-4)) 8 = true) :
    Step.Post (code p L g).toInline ⟨.bar, x1, x2, x3⟩ ⟨pc_bar_0, .bar (0#64).toNat⟩ t1 := by
  simp only [SiteRegs, rStartup_eq] at hr
  have hp19 := param19_eq hp
  refine Step.Post.lands
    (path := Paths0.path_entry_45 ++ Paths1.path_entry_423 ++ Paths1.path_entry_424 ++
      Paths3.path_entry_672 ++ Paths5.path_entry_852)
    (by simp [code, succ, enterOf, hc1, hc2, hc3, hc4, hc5]; rfl)
    (Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
      (Step.checkCodeTable_append Paths0.path_entry_45_ok Paths1.path_entry_423_ok)
      Paths1.path_entry_424_ok) Paths3.path_entry_672_ok) Paths5.path_entry_852_ok) ?_
  apply Exists.intro; constructor
  · dsimp only [Paths0.path_entry_45, Paths1.path_entry_423, Paths1.path_entry_424,
      Paths3.path_entry_672, Paths5.path_entry_852, List.cons_append, List.nil_append]
    rw [PTX.V5.Cert.execPath_over hfl]
    have hc1' := hc1; have hc2' := hc2; have hc3' := hc3; have hc4' := hc4; have hc5' := hc5
    simp only [scmpi, andi, r32, i32, PTX.compare, decide_eq_true_eq] at hc1' hc3' hc4' hc5'
    simp only [scmpi, r32, i32, PTX.compare, decide_eq_false_iff_not] at hc2'
    pcc_startup [hpc, hfl, hr.1, hr.2.1, hr.2.2.1, hp19, sregValue,
      eq_true hc1', eq_false hc2', eq_true hc3', eq_true hc4', eq_true hc5']
  · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, trivial⟩
    · exact abiRegs_frame habi fun r hrm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
        rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;> pcc_frame []
    · simp only [SiteRegs, rStartup_eq, w32, sreg, ctaX, addi, r32, i32]
      refine ⟨by pcc_frame [hr.1], by pcc_frame [hr.2.1], by pcc_frame [hr.2.2.1],
        by pcc_post [pcc_arith], sharedOffs_frame hr.2.2.2 fun r hrm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
          rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl <;> pcc_frame [],
        by pcc_post [pcc_arith, trunc32_cast]⟩

private theorem stepAt_bar {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} (hs : d.site = .bar) : (code p L g).toInline.StepAt d := by
  obtain ⟨s, x1, x2, x3⟩ := d; simp only at hs; subst hs
  refine stepAt_of_post (hcode := Shard0.code_bar_0) rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨he, ho⟩ := site_bar_sync Shard0.code_bar_0 Shard0.code_bar_0
    (readBits_imm (n := 0) (by decide)) (by decide) hf
  obtain rfl := Option.some.inj ho.symm
  rw [he]
  have hpc : (PTX.next t).pc = 174 := by rw [PTX.next, hat.1]; rfl
  have hfl : (PTX.next t).fault = none := hat.2.1
  have hsub : (PTX.next t).sub = 0 := hat.2.2.1
  have hacc : (PTX.next t).acc = [] := hat.2.2.2.1
  have habi : AbiRegs p L (PTX.next t) := hat.2.2.2.2.1
  have hr : SiteRegs p L g ⟨.bar, x1, x2, x3⟩ (PTX.next t) := hat.2.2.2.2.2
  cases hc1 : scmpi .ne .b (andi x3 (-2)) 14 with
  | false => exact stepAt_bar_loader hp hpc hfl habi hr hc1
  | true =>
    cases hc2 : scmpi .eq .b x3 13 with
    | true => exact stepAt_bar_epilogue hp hpc hfl hsub hacc habi hr hc1 hc2
    | false =>
      cases hc3 : scmpi .ne .b x3 12 with
      | false => exact stepAt_bar_mma hp hpc hfl habi hr hc1 hc2 hc3
      | true =>
        cases hc4 : scmpi .gt .s x3 7 with
        | false => exact stepAt_bar_softmax hp hpc hfl habi hr hc1 hc2 hc3 hc4
        | true =>
          cases hc5 : scmpi .ne .b (andi x3 (-4)) 8 with
          | false => exact stepAt_bar_corr hp hpc hfl habi hr hc1 hc2 hc3 hc4 hc5
          | true => exact stepAt_bar_done hp hpc hfl habi hr hc1 hc2 hc3 hc4 hc5

/-! ### Warp-0 prefetch (pcs 36..46) and `stepAt_sh2` -/

private theorem execLocal_prefetch_map {p : Params} {L : Launch} {m : Mem0} {g r i a : Nat}
    {t : TState} (hp : Pre p L m)
    (hi : (i, a) ∈ [(9, p.qMapAddress), (10, p.oMapAddress), (11, p.biasMapAddress)])
    (hr : t.regs r = some (.ptr 64 true (.param (param i)) 0)) :
    execLocal L g t (.prefetchTensorMap true 64 (.reg r)) = .ok (PTX.next t) := by
  have hm : L.paramObjects (param i) = some (mapParam i, a) ∧
      a % 64 = 0 ∧ a + 128 ≤ 2 ^ 64 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨h1, h2, h3, -⟩ := hp.maps 9 p.qMapAddress ⟨2, p.qMap⟩ (by simp)
      exact ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2, h3, -⟩ := hp.maps 10 p.oMapAddress ⟨3, p.oMap⟩ (by simp)
      exact ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2, h3, -⟩ := hp.maps 11 p.biasMapAddress ⟨2, p.biasMap⟩ (by simp)
      exact ⟨h1, h2, h3⟩
  exact execLocal_prefetchTensorMap_reg hr (Or.inr rfl) hm.1
    rfl (by simp [mapParam, ParamObjectDecl.bytes]) (by simp [mapParam])
    (by simpa [mapParam] using hm.2.1) (by simpa [mapParam, ParamObjectDecl.bytes] using hm.2.2)

private theorem stepAt_sh2 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} (hs : d.site = .sh 2) : (code p L g).toInline.StepAt d := by
  obtain ⟨s, x1, x2, x3⟩ := d; simp only at hs; subst hs
  refine shfl_stepAt hp (w32 x2) rfl rfl Shard0.code_shfl_2 (fun t hat => ?_)
    (fun t r ok hat => ?_)
  · have hr := hat.2.2.2.2.2; simp only [SiteRegs, rStartup_eq] at hr; exact hr.2.2
  · cases r with
    | bits w x =>
      by_cases hw : w = 32
      · subst hw
        have hpc1 : (PTX.next (setReg t 1062 (.bits 32 x))).pc = 36 := by
          simp [setReg, PTX.next, hat.1]; rfl
        have hfl1 : (PTX.next (setReg t 1062 (.bits 32 x))).fault = none := hat.2.1
        have hsub1 : (PTX.next (setReg t 1062 (.bits 32 x))).sub = 0 := hat.2.2.1
        have hacc1 : (PTX.next (setReg t 1062 (.bits 32 x))).acc = [] := hat.2.2.2.1
        have hr := hat.2.2.2.2.2; simp only [SiteRegs, rStartup_eq] at hr
        have hx1' : (PTX.next (setReg t 1062 (.bits 32 x))).regs 2535 = some (w32 x1) := by
          simp [setReg, PTX.next, Function.update, hr.1]
        have htid' : (PTX.next (setReg t 1062 (.bits 32 x))).regs 1061 =
            some (w32 (sreg ((L.tidOf g).get .x))) := by
          simp [setReg, PTX.next, Function.update, hr.2.1]
        have hx3' : (PTX.next (setReg t 1062 (.bits 32 x))).regs 1062 = some (.bits 32 x) := by
          simp [setReg, PTX.next, Function.update]
        have habi1 : AbiRegs p L (PTX.next (setReg t 1062 (.bits 32 x))) :=
          abiRegs_frame hat.2.2.2.2.1 fun r hrm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
            rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl <;> simp [setReg, PTX.next, Function.update]
        generalize PTX.next (setReg t 1062 (.bits 32 x)) = t1
          at hpc1 hfl1 hsub1 hacc1 hx1' htid' hx3' habi1 ⊢
        cases hne : scmpi .ne .b x 0 with
        | true =>
          let pf := Paths0.path_entry_2 ++ Paths0.path_entry_4 ++ Paths0.path_entry_7 ++
            Paths0.path_entry_12 ++ Paths0.path_entry_17 ++ Paths0.path_entry_22 ++
            Paths0.path_entry_27 ++ Paths0.path_entry_32 ++ Paths0.path_entry_37 ++
            Paths0.path_entry_42
          have hpf : checkCodeTable kernel pf :=
            Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
              (Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
                (Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
                  Paths0.path_entry_2_ok Paths0.path_entry_4_ok) Paths0.path_entry_7_ok)
                  Paths0.path_entry_12_ok) Paths0.path_entry_17_ok) Paths0.path_entry_22_ok)
                Paths0.path_entry_27_ok) Paths0.path_entry_32_ok) Paths0.path_entry_37_ok)
              Paths0.path_entry_42_ok
          refine Step.Post.lands (path := pf) (by simp [code, succ, word32, hne]; rfl) hpf ?_
          have hne' := hne; simp only [scmpi, r32, i32, PTX.compare, decide_eq_true_eq] at hne'
          apply Exists.intro; constructor
          · dsimp only [pf, Paths0.path_entry_2, Paths0.path_entry_4, Paths0.path_entry_7,
              Paths0.path_entry_12, Paths0.path_entry_17, Paths0.path_entry_22,
              Paths0.path_entry_27, Paths0.path_entry_32, Paths0.path_entry_37,
              Paths0.path_entry_42, List.cons_append, List.nil_append]
            rw [PTX.V5.Cert.execPath_over hfl1]
            pcc_startup [hpc1, hfl1, hx1', hx3', eq_true hne']
          · refine ⟨⟨rfl, rfl, hsub1, hacc1, ?_, ?_⟩, trivial⟩
            · exact abiRegs_frame habi1 fun r hrm => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
                rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl <;> pcc_frame []
            · simp only [SiteRegs, SharedOffs, rStartup_eq, w32, addi, r32, i32]
              pcc_post [pcc_arith, hx1', htid', hx3']
        | false =>
          let pf := Paths0.path_entry_2 ++ Paths0.path_entry_3 ++ Paths0.path_entry_4
          have hpf : checkCodeTable kernel pf :=
            Step.checkCodeTable_append (Step.checkCodeTable_append Paths0.path_entry_2_ok
              Paths0.path_entry_3_ok) Paths0.path_entry_4_ok
          refine Step.Post.lands (path := pf) (by simp [code, succ, word32, hne]; rfl) hpf ?_
          have h17 := habi1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have h18 := habi1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have h19 := habi1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          simp only [rAbi_eq] at h17 h18 h19
          have hne' := hne
          simp only [scmpi, r32, i32, PTX.compare, decide_eq_false_iff_not] at hne'
          apply Exists.intro; constructor
          · dsimp only [pf, Paths0.path_entry_2, Paths0.path_entry_3, Paths0.path_entry_4,
              List.cons_append, List.nil_append]
            rw [execPath_core_eq (by decide +kernel), PTX.V5.Cert.execPath_over hfl1]
            pcc_unroll_step [w32, decide_true, decide_false, hpc1, hfl1, hx3', eq_false hne']
            pcc_unroll_step [w32, decide_true, decide_false, hpc1, hfl1, hx3', eq_false hne']
            pcc_unroll_step [w32, decide_true, decide_false, h17]
            apply PTX.V5.Cert.execPath_step rfl
            · apply PTX.V5.Cert.execInstr_unguarded rfl rfl
              exact execLocal_prefetch_map hp (i := 9) (a := p.qMapAddress) (by simp) rfl
            pcc_unroll_step [w32, decide_true, decide_false, h18]
            apply PTX.V5.Cert.execPath_step rfl
            · apply PTX.V5.Cert.execInstr_unguarded rfl rfl
              exact execLocal_prefetch_map hp (i := 10) (a := p.oMapAddress) (by simp) rfl
            pcc_unroll_step [w32, decide_true, decide_false, h19]
            apply PTX.V5.Cert.execPath_step rfl
            · apply PTX.V5.Cert.execInstr_unguarded rfl rfl
              exact execLocal_prefetch_map hp (i := 11) (a := p.biasMapAddress) (by simp) rfl
            pcc_unroll_run [w32, decide_true, decide_false, hx3', eq_false hne']
          · refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, trivial⟩
            · exact abiRegs_frame habi1 fun r hrm => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
                rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl <;> pcc_frame []
            · simp only [SiteRegs, rStartup_eq, w32]
              refine ⟨by pcc_frame [hx1'], by pcc_frame [htid'],
                by pcc_post [hx3'], fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                fun h => by omega⟩
      · exact Step.Post.stop (by simp [code, succ, word32, hw])
    | _ => exact Step.Post.stop (by simp [code, succ, word32])

/-! ### `elect` and `init` families (`lands_afterBlock`, `stepAt_elect`, `stepAt_init`) -/

/-- The 2-instruction `not.pred; @p bra` path after `elect j`. -/
private def electNotPath : Fin 16 → List (Nat × Instr)
  | ⟨0, _⟩ => Paths0.path_entry_5 | ⟨1, _⟩ => Paths0.path_entry_8
  | ⟨2, _⟩ => Paths0.path_entry_10 | ⟨3, _⟩ => Paths0.path_entry_13
  | ⟨4, _⟩ => Paths0.path_entry_15 | ⟨5, _⟩ => Paths0.path_entry_18
  | ⟨6, _⟩ => Paths0.path_entry_20 | ⟨7, _⟩ => Paths0.path_entry_23
  | ⟨8, _⟩ => Paths0.path_entry_25 | ⟨9, _⟩ => Paths0.path_entry_28
  | ⟨10, _⟩ => Paths0.path_entry_30 | ⟨11, _⟩ => Paths0.path_entry_33
  | ⟨12, _⟩ => Paths0.path_entry_35 | ⟨13, _⟩ => Paths0.path_entry_38
  | ⟨14, _⟩ => Paths0.path_entry_40 | ⟨15, _⟩ => Paths0.path_entry_43
  | ⟨n + 16, h⟩ => absurd h (by omega)

private theorem electNotPath_ok (j : Fin 16) : checkCodeTable kernel (electNotPath j) := by
  fin_cases j
  · exact Paths0.path_entry_5_ok
  · exact Paths0.path_entry_8_ok
  · exact Paths0.path_entry_10_ok
  · exact Paths0.path_entry_13_ok
  · exact Paths0.path_entry_15_ok
  · exact Paths0.path_entry_18_ok
  · exact Paths0.path_entry_20_ok
  · exact Paths0.path_entry_23_ok
  · exact Paths0.path_entry_25_ok
  · exact Paths0.path_entry_28_ok
  · exact Paths0.path_entry_30_ok
  · exact Paths0.path_entry_33_ok
  · exact Paths0.path_entry_35_ok
  · exact Paths0.path_entry_38_ok
  · exact Paths0.path_entry_40_ok
  · exact Paths0.path_entry_43_ok

/-- The 1-instruction `mov.b32 %cnt, C` path before `firstInit j`. -/
private def electMovPath : Fin 16 → List (Nat × Instr)
  | ⟨0, _⟩ => Paths0.path_entry_6 | ⟨1, _⟩ => Paths0.path_entry_9
  | ⟨2, _⟩ => Paths0.path_entry_11 | ⟨3, _⟩ => Paths0.path_entry_14
  | ⟨4, _⟩ => Paths0.path_entry_16 | ⟨5, _⟩ => Paths0.path_entry_19
  | ⟨6, _⟩ => Paths0.path_entry_21 | ⟨7, _⟩ => Paths0.path_entry_24
  | ⟨8, _⟩ => Paths0.path_entry_26 | ⟨9, _⟩ => Paths0.path_entry_29
  | ⟨10, _⟩ => Paths0.path_entry_31 | ⟨11, _⟩ => Paths0.path_entry_34
  | ⟨12, _⟩ => Paths0.path_entry_36 | ⟨13, _⟩ => Paths0.path_entry_39
  | ⟨14, _⟩ => Paths0.path_entry_41 | ⟨15, _⟩ => Paths0.path_entry_44
  | ⟨n + 16, h⟩ => absurd h (by omega)

private theorem electMovPath_ok (j : Fin 16) : checkCodeTable kernel (electMovPath j) := by
  fin_cases j
  · exact Paths0.path_entry_6_ok
  · exact Paths0.path_entry_9_ok
  · exact Paths0.path_entry_11_ok
  · exact Paths0.path_entry_14_ok
  · exact Paths0.path_entry_16_ok
  · exact Paths0.path_entry_19_ok
  · exact Paths0.path_entry_21_ok
  · exact Paths0.path_entry_24_ok
  · exact Paths0.path_entry_26_ok
  · exact Paths0.path_entry_29_ok
  · exact Paths0.path_entry_31_ok
  · exact Paths0.path_entry_34_ok
  · exact Paths0.path_entry_36_ok
  · exact Paths0.path_entry_39_ok
  · exact Paths0.path_entry_41_ok
  · exact Paths0.path_entry_44_ok

/-- Checkpoint path after even block `j` when `x3 = 0` (falls through to `elect (j+1)`). -/
private def evenCheckPath : Fin 16 → List (Nat × Instr)
  | ⟨0, _⟩ => Paths0.path_entry_7 | ⟨2, _⟩ => Paths0.path_entry_12
  | ⟨4, _⟩ => Paths0.path_entry_17 | ⟨6, _⟩ => Paths0.path_entry_22
  | ⟨8, _⟩ => Paths0.path_entry_27 | ⟨10, _⟩ => Paths0.path_entry_32
  | ⟨12, _⟩ => Paths0.path_entry_37 | ⟨14, _⟩ => Paths0.path_entry_42
  | _ => []

private theorem evenCheckPath_ok (j : Fin 16) : checkCodeTable kernel (evenCheckPath j) := by
  fin_cases j
  all_goals first
    | exact checkCodeTable_nil
    | exact Paths0.path_entry_7_ok | exact Paths0.path_entry_12_ok
    | exact Paths0.path_entry_17_ok | exact Paths0.path_entry_22_ok
    | exact Paths0.path_entry_27_ok | exact Paths0.path_entry_32_ok
    | exact Paths0.path_entry_37_ok | exact Paths0.path_entry_42_ok

/-- Suffix of checkpoint paths from even block `j` to `fence` (pc 172) when `x3 ≠ 0`. -/
private def toFencePath : Fin 16 → List (Nat × Instr)
  | ⟨0, _⟩ => Paths0.path_entry_7 ++ Paths0.path_entry_12 ++ Paths0.path_entry_17 ++
      Paths0.path_entry_22 ++ Paths0.path_entry_27 ++ Paths0.path_entry_32 ++
      Paths0.path_entry_37 ++ Paths0.path_entry_42
  | ⟨2, _⟩ => Paths0.path_entry_12 ++ Paths0.path_entry_17 ++ Paths0.path_entry_22 ++
      Paths0.path_entry_27 ++ Paths0.path_entry_32 ++ Paths0.path_entry_37 ++ Paths0.path_entry_42
  | ⟨4, _⟩ => Paths0.path_entry_17 ++ Paths0.path_entry_22 ++ Paths0.path_entry_27 ++
      Paths0.path_entry_32 ++ Paths0.path_entry_37 ++ Paths0.path_entry_42
  | ⟨6, _⟩ => Paths0.path_entry_22 ++ Paths0.path_entry_27 ++ Paths0.path_entry_32 ++
      Paths0.path_entry_37 ++ Paths0.path_entry_42
  | ⟨8, _⟩ => Paths0.path_entry_27 ++ Paths0.path_entry_32 ++ Paths0.path_entry_37 ++
      Paths0.path_entry_42
  | ⟨10, _⟩ => Paths0.path_entry_32 ++ Paths0.path_entry_37 ++ Paths0.path_entry_42
  | ⟨12, _⟩ => Paths0.path_entry_37 ++ Paths0.path_entry_42
  | ⟨14, _⟩ => Paths0.path_entry_42
  | _ => []

private theorem toFencePath_ok (j : Fin 16) : checkCodeTable kernel (toFencePath j) := by
  fin_cases j
  all_goals first
    | exact checkCodeTable_nil
    | exact Paths0.path_entry_42_ok
    | exact Step.checkCodeTable_append Paths0.path_entry_37_ok Paths0.path_entry_42_ok
    | exact Step.checkCodeTable_append (Step.checkCodeTable_append Paths0.path_entry_32_ok
        Paths0.path_entry_37_ok) Paths0.path_entry_42_ok
    | exact Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
        Paths0.path_entry_27_ok Paths0.path_entry_32_ok) Paths0.path_entry_37_ok)
        Paths0.path_entry_42_ok
    | exact Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
        (Step.checkCodeTable_append Paths0.path_entry_22_ok Paths0.path_entry_27_ok)
        Paths0.path_entry_32_ok) Paths0.path_entry_37_ok) Paths0.path_entry_42_ok
    | exact Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
        (Step.checkCodeTable_append (Step.checkCodeTable_append Paths0.path_entry_17_ok
          Paths0.path_entry_22_ok) Paths0.path_entry_27_ok) Paths0.path_entry_32_ok)
        Paths0.path_entry_37_ok) Paths0.path_entry_42_ok
    | exact Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
        (Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
          Paths0.path_entry_12_ok Paths0.path_entry_17_ok) Paths0.path_entry_22_ok)
          Paths0.path_entry_27_ok) Paths0.path_entry_32_ok) Paths0.path_entry_37_ok)
        Paths0.path_entry_42_ok
    | exact Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
        (Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
          (Step.checkCodeTable_append Paths0.path_entry_7_ok Paths0.path_entry_12_ok)
          Paths0.path_entry_17_ok) Paths0.path_entry_22_ok) Paths0.path_entry_27_ok)
          Paths0.path_entry_32_ok) Paths0.path_entry_37_ok) Paths0.path_entry_42_ok

/-- PC right after block `j` finishes (target of `elect j`'s skip branch and `init`'s last PC+1). -/
private def blockEndPc : Fin 16 → Nat
  | ⟨0, _⟩ => 52 | ⟨1, _⟩ => 62 | ⟨2, _⟩ => 69 | ⟨3, _⟩ => 80
  | ⟨4, _⟩ => 86 | ⟨5, _⟩ => 96 | ⟨6, _⟩ => 102 | ⟨7, _⟩ => 111
  | ⟨8, _⟩ => 117 | ⟨9, _⟩ => 125 | ⟨10, _⟩ => 131 | ⟨11, _⟩ => 141
  | ⟨12, _⟩ => 147 | ⟨13, _⟩ => 157 | ⟨14, _⟩ => 163 | ⟨15, _⟩ => 172
  | ⟨n + 16, h⟩ => absurd h (by omega)

private theorem abiRegs_frame_toRegsOver {p : Params} {L : Launch} {t : TState}
    {pc sub : Nat} {cf : Option Bool} {acc : List Value} {fl : Option Fault}
    {ms : List (Nat × Value)} (h : AbiRegs p L t)
    (hfr : ([1, 7495, 7494, 7493, 1663, 1664, 7492, 7499, 7498, 7497, 7496, 7501, 7500,
      7502, 7503, 7505, 7504, 7291, 7290, 7289, 7506, 7292, 7293, 7294, 7295, 1665] : List Nat).all
      (fun r => (ms.map Prod.fst).all (fun k => k != r)) = true) :
    AbiRegs p L ⟨pc, toRegsOver ms t.regs, cf, sub, acc, fl⟩ :=
  abiRegs_frame h fun r hr => by
    have hall := List.all_eq_true.mp hfr r hr
    clear hfr
    show toRegsOver ms t.regs r = t.regs r
    induction ms with
    | nil => rfl
    | cons kv tl ih =>
      obtain ⟨k, v⟩ := kv
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true, bne_iff_ne] at hall
      rw [PTX.V5.Cert.toRegsOver_cons_of_ne (PTX.V5.Cert.nat_beq_false_of_ne (Ne.symm hall.1))]
      exact ih hall.2

private theorem lands_afterBlock_zero_odd {p : Params} {L : Launch} {g : Nat} (j : Fin 16)
    (hodd : j.val % 2 = 1) {x1 x2 x3 : BitVec 64} {t : TState}
    (hpc : t.pc = blockEndPc j) (hfl : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (habi : AbiRegs p L t)
    (hx1 : t.regs (dstRegAt 25) = some (w32 x1))
    (htid : t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))))
    (hx3 : t.regs (dstRegAt 35) = some (w32 x3))
    (ho1 : j.val ≥ 1 → t.regs (dstRegAt 52) = some (w32 (addi x1 32)) ∧
                       t.regs (dstRegAt 54) = some (w32 (addi x1 16)))
    (ho3 : j.val ≥ 3 → t.regs (dstRegAt 69) = some (w32 (addi x1 80)) ∧
                       t.regs (dstRegAt 71) = some (w32 (addi x1 56)))
    (ho5 : j.val ≥ 5 → t.regs (dstRegAt 86) = some (w32 (addi x1 112)) ∧
                       t.regs (dstRegAt 88) = some (w32 (addi x1 96)))
    (ho7 : j.val ≥ 7 → t.regs (dstRegAt 102) = some (w32 (addi x1 144)))
    (ho11 : j.val ≥ 11 → t.regs (dstRegAt 131) = some (w32 (addi x1 208)) ∧
                         t.regs (dstRegAt 133) = some (w32 (addi x1 192)))
    (ho13 : j.val ≥ 13 → t.regs (dstRegAt 147) = some (w32 (addi x1 320)) ∧
                         t.regs (dstRegAt 149) = some (w32 (addi x1 224)))
    (ho15 : j.val ≥ 15 → t.regs (dstRegAt 164) = some (w32 (addi x1 336)))
    (hne : scmpi .ne .b x3 0 = false) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g) path (afterBlock ⟨.elect j, x1, x2, x3⟩ j) t := by
  refine ⟨[], checkCodeTable_nil, t, rfl, ⟨?_, hfl, hsub, hacc, habi, ?_⟩, trivial⟩
  · fin_cases j <;> simp at hodd <;>
      simp [afterBlock, hne, afterSite, Site.pc, electPc, blockEndPc] at hpc ⊢ <;> exact hpc
  · fin_cases j <;> simp at hodd <;> (
      simp only [afterBlock, hne, Bool.false_eq_true, ↓reduceIte, afterSite, SiteRegs, SharedOffs]
      dsimp only at ho1 ho3 ho5 ho7 ho11 ho13 ho15 ⊢
      first
        | exact ⟨hx1, htid, hx3, (ho1 (by omega)).1, (ho1 (by omega)).2, (ho3 (by omega)).1,
            (ho3 (by omega)).2, (ho5 (by omega)).1, (ho5 (by omega)).2, ho7 (by omega),
            (ho11 (by omega)).1, (ho11 (by omega)).2, (ho13 (by omega)).1, (ho13 (by omega)).2,
            ho15 (by omega)⟩
        | exact ⟨hx1, htid, hx3, fun h => ho1 (by omega), fun h => ho3 (by omega),
            fun h => ho5 (by omega), fun h => ho7 (by omega), fun h => ho11 (by omega),
            fun h => ho13 (by omega), fun h => ho15 (by omega)⟩)

private theorem lands_afterBlock_zero_even_lo {p : Params} {L : Launch} {g : Nat} (j : Fin 16)
    (heven : j.val % 2 = 0) (hlo : j.val < 8) {x1 x2 x3 : BitVec 64} {t : TState}
    (hpc : t.pc = blockEndPc j) (hfl : t.fault = none) (habi : AbiRegs p L t)
    (hx1 : t.regs (dstRegAt 25) = some (w32 x1))
    (htid : t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))))
    (hx3 : t.regs (dstRegAt 35) = some (w32 x3))
    (ho1 : j.val ≥ 1 → t.regs (dstRegAt 52) = some (w32 (addi x1 32)) ∧
                       t.regs (dstRegAt 54) = some (w32 (addi x1 16)))
    (ho3 : j.val ≥ 3 → t.regs (dstRegAt 69) = some (w32 (addi x1 80)) ∧
                       t.regs (dstRegAt 71) = some (w32 (addi x1 56)))
    (ho5 : j.val ≥ 5 → t.regs (dstRegAt 86) = some (w32 (addi x1 112)) ∧
                       t.regs (dstRegAt 88) = some (w32 (addi x1 96)))
    (hne : scmpi .ne .b x3 0 = false) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g) path (afterBlock ⟨.elect j, x1, x2, x3⟩ j) t := by
  simp only [rStartup_eq] at hx1 htid hx3 ho1 ho3 ho5
  refine ⟨evenCheckPath j, evenCheckPath_ok j, ?_⟩
  have hne' := hne
  simp only [scmpi, r32, i32, PTX.compare, decide_eq_false_iff_not] at hne'
  fin_cases j <;> try (simp at heven hlo)
  all_goals
    simp only [blockEndPc] at hpc
    apply Exists.intro; constructor
    · dsimp only [evenCheckPath, Paths0.path_entry_7, Paths0.path_entry_12, Paths0.path_entry_17,
        Paths0.path_entry_22]
      pcc_startup [hpc, hfl, hx1, hx3, eq_false hne']
    · refine ⟨⟨(by simp [afterBlock, hne, afterSite, Site.pc, electPc]), rfl, rfl, rfl,
        abiRegs_frame_toRegsOver habi (by simp only [List.map_cons, List.map_nil]; decide),
        (by simp only [afterBlock, hne, Bool.false_eq_true, ↓reduceIte, afterSite, SiteRegs,
          rStartup_eq, w32, addi, r32, i32]
            try specialize ho1 (by decide)
            try specialize ho3 (by decide)
            try specialize ho5 (by decide)
            repeat' (first | (intro h; try omega) | apply And.intro)
            all_goals pcc_post [pcc_arith, w32, addi, r32, i32, hx1, htid, hx3, ho1, ho3, ho5])⟩,
        trivial⟩

private theorem lands_afterBlock_zero_even_hi {p : Params} {L : Launch} {g : Nat} (j : Fin 16)
    (heven : j.val % 2 = 0) (hhi : j.val ≥ 8) {x1 x2 x3 : BitVec 64} {t : TState}
    (hpc : t.pc = blockEndPc j) (hfl : t.fault = none) (habi : AbiRegs p L t)
    (hx1 : t.regs (dstRegAt 25) = some (w32 x1))
    (htid : t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))))
    (hx3 : t.regs (dstRegAt 35) = some (w32 x3))
    (ho1 : j.val ≥ 1 → t.regs (dstRegAt 52) = some (w32 (addi x1 32)) ∧
                       t.regs (dstRegAt 54) = some (w32 (addi x1 16)))
    (ho3 : j.val ≥ 3 → t.regs (dstRegAt 69) = some (w32 (addi x1 80)) ∧
                       t.regs (dstRegAt 71) = some (w32 (addi x1 56)))
    (ho5 : j.val ≥ 5 → t.regs (dstRegAt 86) = some (w32 (addi x1 112)) ∧
                       t.regs (dstRegAt 88) = some (w32 (addi x1 96)))
    (ho7 : j.val ≥ 7 → t.regs (dstRegAt 102) = some (w32 (addi x1 144)))
    (ho11 : j.val ≥ 11 → t.regs (dstRegAt 131) = some (w32 (addi x1 208)) ∧
                         t.regs (dstRegAt 133) = some (w32 (addi x1 192)))
    (ho13 : j.val ≥ 13 → t.regs (dstRegAt 147) = some (w32 (addi x1 320)) ∧
                         t.regs (dstRegAt 149) = some (w32 (addi x1 224)))
    (hne : scmpi .ne .b x3 0 = false) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g) path (afterBlock ⟨.elect j, x1, x2, x3⟩ j) t := by
  simp only [rStartup_eq] at hx1 htid hx3 ho1 ho3 ho5 ho7 ho11 ho13
  refine ⟨evenCheckPath j, evenCheckPath_ok j, ?_⟩
  have hne' := hne
  simp only [scmpi, r32, i32, PTX.compare, decide_eq_false_iff_not] at hne'
  fin_cases j <;> try (simp at heven hhi)
  all_goals
    simp only [blockEndPc] at hpc
    apply Exists.intro; constructor
    · dsimp only [evenCheckPath, Paths0.path_entry_27, Paths0.path_entry_32, Paths0.path_entry_37,
        Paths0.path_entry_42]
      pcc_startup [hpc, hfl, hx1, hx3, eq_false hne']
    · refine ⟨⟨(by simp [afterBlock, hne, afterSite, Site.pc, electPc]), rfl, rfl, rfl,
        abiRegs_frame_toRegsOver habi (by simp only [List.map_cons, List.map_nil]; decide),
        (by simp only [afterBlock, hne, Bool.false_eq_true, ↓reduceIte, afterSite, SiteRegs,
          rStartup_eq, w32, addi, r32, i32]
            try specialize ho1 (by decide)
            try specialize ho3 (by decide)
            try specialize ho5 (by decide)
            try specialize ho7 (by decide)
            try specialize ho11 (by decide)
            try specialize ho13 (by decide)
            repeat' (first | (intro h; try omega) | apply And.intro)
            all_goals pcc_post [pcc_arith, w32, addi, r32, i32,
              hx1, htid, hx3, ho1, ho3, ho5, ho7, ho11, ho13])⟩,
        trivial⟩

private theorem lands_afterBlock_nonzero_odd {p : Params} {L : Launch} {g : Nat} (j : Fin 16)
    (hodd : j.val % 2 = 1) {x1 x2 x3 : BitVec 64} {t : TState}
    (hpc : t.pc = blockEndPc j) (hfl : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (habi : AbiRegs p L t)
    (hx1 : t.regs (dstRegAt 25) = some (w32 x1))
    (htid : t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))))
    (hx3 : t.regs (dstRegAt 35) = some (w32 x3))
    (ho1 : j.val ≥ 1 → t.regs (dstRegAt 52) = some (w32 (addi x1 32)) ∧
                       t.regs (dstRegAt 54) = some (w32 (addi x1 16)))
    (ho3 : j.val ≥ 3 → t.regs (dstRegAt 69) = some (w32 (addi x1 80)) ∧
                       t.regs (dstRegAt 71) = some (w32 (addi x1 56)))
    (ho5 : j.val ≥ 5 → t.regs (dstRegAt 86) = some (w32 (addi x1 112)) ∧
                       t.regs (dstRegAt 88) = some (w32 (addi x1 96)))
    (ho7 : j.val ≥ 7 → t.regs (dstRegAt 102) = some (w32 (addi x1 144)))
    (ho11 : j.val ≥ 11 → t.regs (dstRegAt 131) = some (w32 (addi x1 208)) ∧
                         t.regs (dstRegAt 133) = some (w32 (addi x1 192)))
    (ho13 : j.val ≥ 13 → t.regs (dstRegAt 147) = some (w32 (addi x1 320)) ∧
                         t.regs (dstRegAt 149) = some (w32 (addi x1 224)))
    (ho15 : j.val ≥ 15 → t.regs (dstRegAt 164) = some (w32 (addi x1 336)))
    (hne : scmpi .ne .b x3 0 = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g) path (afterBlock ⟨.elect j, x1, x2, x3⟩ j) t := by
  refine ⟨[], checkCodeTable_nil, t, rfl, ⟨?_, hfl, hsub, hacc, habi, ?_⟩, trivial⟩
  · fin_cases j <;> simp at hodd <;>
      simp [afterBlock, hne, nonzeroSite, Site.pc, electPc, blockEndPc] at hpc ⊢ <;> exact hpc
  · fin_cases j <;> simp at hodd <;> (
      simp only [afterBlock, hne, ↓reduceIte, nonzeroSite, SiteRegs, SharedOffs]
      dsimp only at ho1 ho3 ho5 ho7 ho11 ho13 ho15 ⊢
      first
        | exact ⟨hx1, htid, hx3, (ho1 (by omega)).1, (ho1 (by omega)).2, (ho3 (by omega)).1,
            (ho3 (by omega)).2, (ho5 (by omega)).1, (ho5 (by omega)).2, ho7 (by omega),
            (ho11 (by omega)).1, (ho11 (by omega)).2, (ho13 (by omega)).1, (ho13 (by omega)).2,
            ho15 (by omega)⟩
        | exact ⟨hx1, htid, hx3, fun h => ho1 (by omega), fun h => ho3 (by omega),
            fun h => ho5 (by omega), fun h => ho7 (by omega), fun h => ho11 (by omega),
            fun h => ho13 (by omega), fun h => ho15 (by omega)⟩)

private theorem lands_afterBlock_nonzero_0 {p : Params} {L : Launch} {g : Nat}
    {x1 x2 x3 : BitVec 64} {t : TState}
    (hpc : t.pc = blockEndPc 0) (hfl : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (habi : AbiRegs p L t)
    (hx1 : t.regs (dstRegAt 25) = some (w32 x1))
    (htid : t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))))
    (hx3 : t.regs (dstRegAt 35) = some (w32 x3))
    (hne : scmpi .ne .b x3 0 = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g) path (afterBlock ⟨.elect 0, x1, x2, x3⟩ 0) t := by
  simp only [rStartup_eq] at hx1 htid hx3
  refine ⟨toFencePath 0, toFencePath_ok 0, ?_⟩
  have hne' := hne
  simp only [scmpi, r32, i32, PTX.compare, decide_eq_true_eq] at hne'
  simp only [blockEndPc] at hpc
  apply Exists.intro; constructor
  · dsimp only [toFencePath, Paths0.path_entry_7, Paths0.path_entry_12, Paths0.path_entry_17,
      Paths0.path_entry_22, Paths0.path_entry_27, Paths0.path_entry_32, Paths0.path_entry_37,
      Paths0.path_entry_42, List.cons_append, List.nil_append]
    pcc_startup [hpc, hfl, hx1, hx3, eq_true hne']
  · refine ⟨⟨(by simp [afterBlock, hne, nonzeroSite, Site.pc]), rfl, hsub, hacc,
      abiRegs_frame_toRegsOver habi (by simp only [List.map_cons, List.map_nil]; decide),
      (by simp only [afterBlock, hne, ↓reduceIte, nonzeroSite, SiteRegs, SharedOffs,
        rStartup_eq, w32, addi, r32, i32]
          pcc_post [pcc_arith, hx1, htid, hx3])⟩,
      trivial⟩

private theorem lands_afterBlock_nonzero_2 {p : Params} {L : Launch} {g : Nat}
    {x1 x2 x3 : BitVec 64} {t : TState}
    (hpc : t.pc = blockEndPc 2) (hfl : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (habi : AbiRegs p L t)
    (hx1 : t.regs (dstRegAt 25) = some (w32 x1))
    (htid : t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))))
    (hx3 : t.regs (dstRegAt 35) = some (w32 x3))
    (ho1 : t.regs (dstRegAt 52) = some (w32 (addi x1 32)) ∧
           t.regs (dstRegAt 54) = some (w32 (addi x1 16)))
    (hne : scmpi .ne .b x3 0 = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g) path (afterBlock ⟨.elect 2, x1, x2, x3⟩ 2) t := by
  simp only [rStartup_eq] at hx1 htid hx3 ho1
  refine ⟨toFencePath 2, toFencePath_ok 2, ?_⟩
  have hne' := hne
  simp only [scmpi, r32, i32, PTX.compare, decide_eq_true_eq] at hne'
  simp only [blockEndPc] at hpc
  apply Exists.intro; constructor
  · dsimp only [toFencePath, Paths0.path_entry_12, Paths0.path_entry_17,
      Paths0.path_entry_22, Paths0.path_entry_27, Paths0.path_entry_32, Paths0.path_entry_37,
      Paths0.path_entry_42, List.cons_append, List.nil_append]
    pcc_startup [hpc, hfl, hx1, hx3, eq_true hne']
  · refine ⟨⟨(by simp [afterBlock, hne, nonzeroSite, Site.pc]), rfl, hsub, hacc,
      abiRegs_frame_toRegsOver habi (by simp only [List.map_cons, List.map_nil]; decide),
      (by simp only [afterBlock, hne, ↓reduceIte, nonzeroSite, SiteRegs, SharedOffs,
        rStartup_eq, w32, addi, r32, i32]
          pcc_post [pcc_arith, w32, addi, r32, i32, hx1, htid, hx3, ho1])⟩,
      trivial⟩

private theorem lands_afterBlock_nonzero_46 {p : Params} {L : Launch} {g : Nat} (j : Fin 16)
    (heven : j.val % 2 = 0) (hlo : 4 ≤ j.val ∧ j.val < 8) {x1 x2 x3 : BitVec 64} {t : TState}
    (hpc : t.pc = blockEndPc j) (hfl : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (habi : AbiRegs p L t)
    (hx1 : t.regs (dstRegAt 25) = some (w32 x1))
    (htid : t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))))
    (hx3 : t.regs (dstRegAt 35) = some (w32 x3))
    (ho1 : j.val ≥ 1 → t.regs (dstRegAt 52) = some (w32 (addi x1 32)) ∧
                       t.regs (dstRegAt 54) = some (w32 (addi x1 16)))
    (ho3 : j.val ≥ 3 → t.regs (dstRegAt 69) = some (w32 (addi x1 80)) ∧
                       t.regs (dstRegAt 71) = some (w32 (addi x1 56)))
    (ho5 : j.val ≥ 5 → t.regs (dstRegAt 86) = some (w32 (addi x1 112)) ∧
                       t.regs (dstRegAt 88) = some (w32 (addi x1 96)))
    (hne : scmpi .ne .b x3 0 = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g) path (afterBlock ⟨.elect j, x1, x2, x3⟩ j) t := by
  simp only [rStartup_eq] at hx1 htid hx3 ho1 ho3 ho5
  refine ⟨toFencePath j, toFencePath_ok j, ?_⟩
  have hne' := hne
  simp only [scmpi, r32, i32, PTX.compare, decide_eq_true_eq] at hne'
  fin_cases j <;> try (simp at heven hlo)
  all_goals
    simp only [blockEndPc] at hpc
    apply Exists.intro; constructor
    · dsimp only [toFencePath, Paths0.path_entry_17, Paths0.path_entry_22, Paths0.path_entry_27,
        Paths0.path_entry_32, Paths0.path_entry_37, Paths0.path_entry_42,
        List.cons_append, List.nil_append]
      pcc_startup [hpc, hfl, hx1, hx3, eq_true hne']
    · refine ⟨⟨(by simp [afterBlock, hne, nonzeroSite, Site.pc]), rfl, hsub, hacc,
        abiRegs_frame_toRegsOver habi (by simp only [List.map_cons, List.map_nil]; decide),
        (by simp only [afterBlock, hne, ↓reduceIte, nonzeroSite, SiteRegs, SharedOffs,
          rStartup_eq, w32, addi, r32, i32]
            try specialize ho1 (by decide)
            try specialize ho3 (by decide)
            try specialize ho5 (by decide)
            pcc_post [pcc_arith, hx1, htid, hx3, ho1, ho3, ho5])⟩,
        trivial⟩

private theorem lands_afterBlock_nonzero_810 {p : Params} {L : Launch} {g : Nat} (j : Fin 16)
    (heven : j.val % 2 = 0) (hhi : 8 ≤ j.val ∧ j.val < 12) {x1 x2 x3 : BitVec 64} {t : TState}
    (hpc : t.pc = blockEndPc j) (hfl : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (habi : AbiRegs p L t)
    (hx1 : t.regs (dstRegAt 25) = some (w32 x1))
    (htid : t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))))
    (hx3 : t.regs (dstRegAt 35) = some (w32 x3))
    (ho1 : j.val ≥ 1 → t.regs (dstRegAt 52) = some (w32 (addi x1 32)) ∧
                       t.regs (dstRegAt 54) = some (w32 (addi x1 16)))
    (ho3 : j.val ≥ 3 → t.regs (dstRegAt 69) = some (w32 (addi x1 80)) ∧
                       t.regs (dstRegAt 71) = some (w32 (addi x1 56)))
    (ho5 : j.val ≥ 5 → t.regs (dstRegAt 86) = some (w32 (addi x1 112)) ∧
                       t.regs (dstRegAt 88) = some (w32 (addi x1 96)))
    (ho7 : j.val ≥ 7 → t.regs (dstRegAt 102) = some (w32 (addi x1 144)))
    (hne : scmpi .ne .b x3 0 = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g) path (afterBlock ⟨.elect j, x1, x2, x3⟩ j) t := by
  simp only [rStartup_eq] at hx1 htid hx3 ho1 ho3 ho5 ho7
  refine ⟨toFencePath j, toFencePath_ok j, ?_⟩
  have hne' := hne
  simp only [scmpi, r32, i32, PTX.compare, decide_eq_true_eq] at hne'
  fin_cases j <;> try (simp at heven hhi)
  all_goals
    simp only [blockEndPc] at hpc
    apply Exists.intro; constructor
    · dsimp only [toFencePath, Paths0.path_entry_27, Paths0.path_entry_32, Paths0.path_entry_37,
        Paths0.path_entry_42, List.cons_append, List.nil_append]
      pcc_startup [hpc, hfl, hx1, hx3, eq_true hne']
    · refine ⟨⟨(by simp [afterBlock, hne, nonzeroSite, Site.pc]), rfl, hsub, hacc,
        abiRegs_frame_toRegsOver habi (by simp only [List.map_cons, List.map_nil]; decide),
        (by simp only [afterBlock, hne, ↓reduceIte, nonzeroSite, SiteRegs, SharedOffs,
          rStartup_eq, w32, addi, r32, i32]
            try specialize ho1 (by decide)
            try specialize ho3 (by decide)
            try specialize ho5 (by decide)
            try specialize ho7 (by decide)
            pcc_post [pcc_arith, hx1, htid, hx3, ho1, ho3, ho5, ho7])⟩,
        trivial⟩

private theorem lands_afterBlock_nonzero_1214 {p : Params} {L : Launch} {g : Nat} (j : Fin 16)
    (heven : j.val % 2 = 0) (hhi : 12 ≤ j.val) {x1 x2 x3 : BitVec 64} {t : TState}
    (hpc : t.pc = blockEndPc j) (hfl : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (habi : AbiRegs p L t)
    (hx1 : t.regs (dstRegAt 25) = some (w32 x1))
    (htid : t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))))
    (hx3 : t.regs (dstRegAt 35) = some (w32 x3))
    (ho1 : j.val ≥ 1 → t.regs (dstRegAt 52) = some (w32 (addi x1 32)) ∧
                       t.regs (dstRegAt 54) = some (w32 (addi x1 16)))
    (ho3 : j.val ≥ 3 → t.regs (dstRegAt 69) = some (w32 (addi x1 80)) ∧
                       t.regs (dstRegAt 71) = some (w32 (addi x1 56)))
    (ho5 : j.val ≥ 5 → t.regs (dstRegAt 86) = some (w32 (addi x1 112)) ∧
                       t.regs (dstRegAt 88) = some (w32 (addi x1 96)))
    (ho7 : j.val ≥ 7 → t.regs (dstRegAt 102) = some (w32 (addi x1 144)))
    (ho11 : j.val ≥ 11 → t.regs (dstRegAt 131) = some (w32 (addi x1 208)) ∧
                         t.regs (dstRegAt 133) = some (w32 (addi x1 192)))
    (ho13 : j.val ≥ 13 → t.regs (dstRegAt 147) = some (w32 (addi x1 320)) ∧
                         t.regs (dstRegAt 149) = some (w32 (addi x1 224)))
    (hne : scmpi .ne .b x3 0 = true) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g) path (afterBlock ⟨.elect j, x1, x2, x3⟩ j) t := by
  simp only [rStartup_eq] at hx1 htid hx3 ho1 ho3 ho5 ho7 ho11 ho13
  refine ⟨toFencePath j, toFencePath_ok j, ?_⟩
  have hne' := hne
  simp only [scmpi, r32, i32, PTX.compare, decide_eq_true_eq] at hne'
  fin_cases j <;> try (simp at heven hhi)
  all_goals
    simp only [blockEndPc] at hpc
    apply Exists.intro; constructor
    · dsimp only [toFencePath, Paths0.path_entry_37, Paths0.path_entry_42,
        List.cons_append, List.nil_append]
      pcc_startup [hpc, hfl, hx1, hx3, eq_true hne']
    · refine ⟨⟨(by simp [afterBlock, hne, nonzeroSite, Site.pc]), rfl, hsub, hacc,
        abiRegs_frame_toRegsOver habi (by simp only [List.map_cons, List.map_nil]; decide),
        (by simp only [afterBlock, hne, ↓reduceIte, nonzeroSite, SiteRegs, SharedOffs,
          rStartup_eq, w32, addi, r32, i32]
            try specialize ho1 (by decide)
            try specialize ho3 (by decide)
            try specialize ho5 (by decide)
            try specialize ho7 (by decide)
            try specialize ho11 (by decide)
            try specialize ho13 (by decide)
            pcc_post [pcc_arith, hx1, htid, hx3, ho1, ho3, ho5, ho7, ho11, ho13])⟩,
        trivial⟩

/-- From `blockEndPc j`, land in `afterBlock d j` (either `afterSite j` or `nonzeroSite j`). -/
private theorem lands_afterBlock {p : Params} {L : Launch} {g : Nat} (j : Fin 16)
    {x1 x2 x3 : BitVec 64} {t : TState}
    (hpc : t.pc = blockEndPc j) (hfl : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (habi : AbiRegs p L t)
    (hx1 : t.regs (dstRegAt 25) = some (w32 x1))
    (htid : t.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))))
    (hx3 : t.regs (dstRegAt 35) = some (w32 x3))
    (ho1 : j.val ≥ 1 → t.regs (dstRegAt 52) = some (w32 (addi x1 32)) ∧
                       t.regs (dstRegAt 54) = some (w32 (addi x1 16)))
    (ho3 : j.val ≥ 3 → t.regs (dstRegAt 69) = some (w32 (addi x1 80)) ∧
                       t.regs (dstRegAt 71) = some (w32 (addi x1 56)))
    (ho5 : j.val ≥ 5 → t.regs (dstRegAt 86) = some (w32 (addi x1 112)) ∧
                       t.regs (dstRegAt 88) = some (w32 (addi x1 96)))
    (ho7 : j.val ≥ 7 → t.regs (dstRegAt 102) = some (w32 (addi x1 144)))
    (ho11 : j.val ≥ 11 → t.regs (dstRegAt 131) = some (w32 (addi x1 208)) ∧
                         t.regs (dstRegAt 133) = some (w32 (addi x1 192)))
    (ho13 : j.val ≥ 13 → t.regs (dstRegAt 147) = some (w32 (addi x1 320)) ∧
                         t.regs (dstRegAt 149) = some (w32 (addi x1 224)))
    (ho15 : j.val ≥ 15 → t.regs (dstRegAt 164) = some (w32 (addi x1 336))) :
    ∃ path, checkCodeTable kernel path ∧
      Lands (code p L g) path (afterBlock ⟨.elect j, x1, x2, x3⟩ j) t := by
  cases hne : scmpi .ne .b x3 0 with
  | false =>
    by_cases hp : j.val % 2 = 0
    · by_cases hlo : j.val < 8
      · exact lands_afterBlock_zero_even_lo j hp hlo hpc hfl habi hx1 htid hx3
          ho1 ho3 ho5 hne
      · exact lands_afterBlock_zero_even_hi j hp (by omega) hpc hfl habi hx1 htid hx3
          ho1 ho3 ho5 ho7 ho11 ho13 hne
    · exact lands_afterBlock_zero_odd j (by omega) hpc hfl hsub hacc habi hx1 htid hx3
        ho1 ho3 ho5 ho7 ho11 ho13 ho15 hne
  | true =>
    by_cases hp : j.val % 2 = 0
    · by_cases h0 : j = 0
      · subst h0; exact lands_afterBlock_nonzero_0 hpc hfl hsub hacc habi hx1 htid hx3 hne
      · by_cases h2 : j = 2
        · subst h2
          exact lands_afterBlock_nonzero_2 hpc hfl hsub hacc habi hx1 htid hx3
            (ho1 (by decide)) hne
        · by_cases h4 : j.val < 8
          · exact lands_afterBlock_nonzero_46 j hp ⟨by omega, h4⟩ hpc hfl hsub hacc habi
              hx1 htid hx3 ho1 ho3 ho5 hne
          · by_cases h8 : j.val < 12
            · exact lands_afterBlock_nonzero_810 j hp ⟨by omega, h8⟩ hpc hfl hsub hacc habi
                hx1 htid hx3 ho1 ho3 ho5 ho7 hne
            · exact lands_afterBlock_nonzero_1214 j hp (by omega) hpc hfl hsub hacc habi
                hx1 htid hx3 ho1 ho3 ho5 ho7 ho11 ho13 hne
    · exact lands_afterBlock_nonzero_odd j (by omega) hpc hfl hsub hacc habi hx1 htid hx3
        ho1 ho3 ho5 ho7 ho11 ho13 ho15 hne

private theorem stepAt_elect_leader_03 {p : Params} {L : Launch} {g : Nat}
    {x1 x2 x3 : BitVec 64} {j : Fin 16} (hlo : j.val < 4) {dst pr ld inst mask : Nat} {t : TState}
    (heq : electInstr j =
      ⟨none, .warp ⟨.elect, none, [some dst, some pr], [], some (.imm (-1))⟩⟩)
    (hat : AtD p L g ⟨.elect j, x1, x2, x3⟩ t) (hld : laneOf L g = ld) :
    Step.Post (code p L g).toInline ⟨.elect j, x1, x2, x3⟩ ⟨electPc j, .elect inst mask ld⟩
      (PTX.next (setReg (setReg t dst (b32 ld)) pr (.pred (decide (laneOf L g = ld))))) := by
  have hpc : t.pc = electPc j := hat.1
  have hfl : t.fault = none := hat.2.1
  have hr := hat.2.2.2.2.2
  simp only [SiteRegs, rStartup_eq] at hr
  refine Step.Post.lands (path := electNotPath j ++ electMovPath j)
    (by simp [code, succ, hld]; rfl)
    (Step.checkCodeTable_append (electNotPath_ok j) (electMovPath_ok j)) ?_
  have hpc1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).pc = electPc j + 1 := by simp [PTX.next, setReg, hpc]
  have hfl1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).fault = none := hfl
  have hpr1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).regs pr = some (.pred true) := by
    simp [PTX.next, setReg, Function.update, hld]
  have hreg : ∀ r, r ≠ pr → r ≠ dst →
      (PTX.next (setReg (setReg t dst (b32 ld)) pr
        (.pred (decide (laneOf L g = ld))))).regs r = t.regs r := by
    intro r h1 h2; simp [PTX.next, setReg, Function.update, h1, h2]
  generalize PTX.next (setReg (setReg t dst (b32 ld)) pr
    (.pred (decide (laneOf L g = ld)))) = t1 at hpc1 hfl1 hpr1 hreg ⊢
  fin_cases j <;> try (simp at hlo)
  all_goals
    simp only [electPc, electInstr, Shard0.shardCode, Shard0.basePc] at hpc1 heq
    injection heq with _ hop; injection hop with hw; injection hw with _ _ hd
    simp only [List.cons.injEq, Option.some.injEq, and_true] at hd
    obtain ⟨hdst, hpr⟩ := hd; subst hdst hpr
    have habi1 : AbiRegs p L t1 := abiRegs_frame hat.2.2.2.2.1 fun r hrm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
      rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> exact hreg _ (by decide) (by decide)
    apply Exists.intro; constructor
    · dsimp only [electNotPath, electMovPath, Paths0.path_entry_5, Paths0.path_entry_6,
        Paths0.path_entry_8, Paths0.path_entry_9, Paths0.path_entry_10, Paths0.path_entry_11,
        Paths0.path_entry_13, Paths0.path_entry_14, List.cons_append, List.nil_append]
      rw [PTX.V5.Cert.execPath_over hfl1]
      pcc_startup [hpc1, hfl1, hpr1]
    · refine ⟨⟨rfl, rfl, rfl, rfl,
          abiRegs_frame_toRegsOver habi1 (by simp only [List.map_cons, List.map_nil]; decide),
          ?_⟩, trivial⟩
      simp only [firstInit, SiteRegs, initPc, initCount, initBaseOff, mbarInitCntAt,
        mbarInitAddrAt, rStartup_eq, w32, addi, r32, i32] at hr ⊢
      rcases hr with ⟨hx1, htid, hx3, ho1, ho3, ho5, ho7, ho11, ho13, ho15⟩
      try specialize ho1 (by decide)
      try specialize ho3 (by decide)
      repeat' (first | (intro h; try omega) | apply And.intro)
      all_goals
        pcc_read_eval []
        try rw [hreg _ (by decide) (by decide)]
        pcc_post [pcc_arith, w32, addi, r32, i32, hx1, htid, hx3, ho1, ho3]

private theorem stepAt_elect_leader_47 {p : Params} {L : Launch} {g : Nat}
    {x1 x2 x3 : BitVec 64} {j : Fin 16} (hlo : 4 ≤ j.val ∧ j.val < 8)
    {dst pr ld inst mask : Nat} {t : TState}
    (heq : electInstr j =
      ⟨none, .warp ⟨.elect, none, [some dst, some pr], [], some (.imm (-1))⟩⟩)
    (hat : AtD p L g ⟨.elect j, x1, x2, x3⟩ t) (hld : laneOf L g = ld) :
    Step.Post (code p L g).toInline ⟨.elect j, x1, x2, x3⟩ ⟨electPc j, .elect inst mask ld⟩
      (PTX.next (setReg (setReg t dst (b32 ld)) pr (.pred (decide (laneOf L g = ld))))) := by
  have hpc : t.pc = electPc j := hat.1
  have hfl : t.fault = none := hat.2.1
  have hr := hat.2.2.2.2.2
  simp only [SiteRegs, rStartup_eq] at hr
  refine Step.Post.lands (path := electNotPath j ++ electMovPath j)
    (by simp [code, succ, hld]; rfl)
    (Step.checkCodeTable_append (electNotPath_ok j) (electMovPath_ok j)) ?_
  have hpc1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).pc = electPc j + 1 := by simp [PTX.next, setReg, hpc]
  have hfl1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).fault = none := hfl
  have hpr1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).regs pr = some (.pred true) := by
    simp [PTX.next, setReg, Function.update, hld]
  have hreg : ∀ r, r ≠ pr → r ≠ dst →
      (PTX.next (setReg (setReg t dst (b32 ld)) pr
        (.pred (decide (laneOf L g = ld))))).regs r = t.regs r := by
    intro r h1 h2; simp [PTX.next, setReg, Function.update, h1, h2]
  generalize PTX.next (setReg (setReg t dst (b32 ld)) pr
    (.pred (decide (laneOf L g = ld)))) = t1 at hpc1 hfl1 hpr1 hreg ⊢
  fin_cases j <;> try (simp at hlo)
  all_goals
    simp only [electPc, electInstr, Shard0.shardCode, Shard0.basePc] at hpc1 heq
    injection heq with _ hop; injection hop with hw; injection hw with _ _ hd
    simp only [List.cons.injEq, Option.some.injEq, and_true] at hd
    obtain ⟨hdst, hpr⟩ := hd; subst hdst hpr
    have habi1 : AbiRegs p L t1 := abiRegs_frame hat.2.2.2.2.1 fun r hrm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
      rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> exact hreg _ (by decide) (by decide)
    apply Exists.intro; constructor
    · dsimp only [electNotPath, electMovPath, Paths0.path_entry_15, Paths0.path_entry_16,
        Paths0.path_entry_18, Paths0.path_entry_19, Paths0.path_entry_20, Paths0.path_entry_21,
        Paths0.path_entry_23, Paths0.path_entry_24, List.cons_append, List.nil_append]
      rw [PTX.V5.Cert.execPath_over hfl1]
      pcc_startup [hpc1, hfl1, hpr1]
    · refine ⟨⟨rfl, rfl, rfl, rfl,
          abiRegs_frame_toRegsOver habi1 (by simp only [List.map_cons, List.map_nil]; decide),
          ?_⟩, trivial⟩
      simp only [firstInit, SiteRegs, initPc, initCount, initBaseOff, mbarInitCntAt,
        mbarInitAddrAt, rStartup_eq, w32, addi, r32, i32] at hr ⊢
      rcases hr with ⟨hx1, htid, hx3, ho1, ho3, ho5, ho7, ho11, ho13, ho15⟩
      try specialize ho1 (by decide)
      try specialize ho3 (by decide)
      try specialize ho5 (by decide)
      try specialize ho7 (by decide)
      repeat' (first | (intro h; try omega) | apply And.intro)
      all_goals
        pcc_read_eval []
        try rw [hreg _ (by decide) (by decide)]
        pcc_post [pcc_arith, w32, addi, r32, i32, hx1, htid, hx3, ho1, ho3, ho5, ho7]

private theorem stepAt_elect_leader_811 {p : Params} {L : Launch} {g : Nat}
    {x1 x2 x3 : BitVec 64} {j : Fin 16} (hhi : 8 ≤ j.val ∧ j.val < 12)
    {dst pr ld inst mask : Nat} {t : TState}
    (heq : electInstr j =
      ⟨none, .warp ⟨.elect, none, [some dst, some pr], [], some (.imm (-1))⟩⟩)
    (hat : AtD p L g ⟨.elect j, x1, x2, x3⟩ t) (hld : laneOf L g = ld) :
    Step.Post (code p L g).toInline ⟨.elect j, x1, x2, x3⟩ ⟨electPc j, .elect inst mask ld⟩
      (PTX.next (setReg (setReg t dst (b32 ld)) pr (.pred (decide (laneOf L g = ld))))) := by
  have hpc : t.pc = electPc j := hat.1
  have hfl : t.fault = none := hat.2.1
  have hr := hat.2.2.2.2.2
  simp only [SiteRegs, rStartup_eq] at hr
  refine Step.Post.lands (path := electNotPath j ++ electMovPath j)
    (by simp [code, succ, hld]; rfl)
    (Step.checkCodeTable_append (electNotPath_ok j) (electMovPath_ok j)) ?_
  have hpc1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).pc = electPc j + 1 := by simp [PTX.next, setReg, hpc]
  have hfl1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).fault = none := hfl
  have hpr1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).regs pr = some (.pred true) := by
    simp [PTX.next, setReg, Function.update, hld]
  have hreg : ∀ r, r ≠ pr → r ≠ dst →
      (PTX.next (setReg (setReg t dst (b32 ld)) pr
        (.pred (decide (laneOf L g = ld))))).regs r = t.regs r := by
    intro r h1 h2; simp [PTX.next, setReg, Function.update, h1, h2]
  generalize PTX.next (setReg (setReg t dst (b32 ld)) pr
    (.pred (decide (laneOf L g = ld)))) = t1 at hpc1 hfl1 hpr1 hreg ⊢
  fin_cases j <;> try (simp at hhi)
  all_goals
    simp only [electPc, electInstr, Shard0.shardCode, Shard0.basePc] at hpc1 heq
    injection heq with _ hop; injection hop with hw; injection hw with _ _ hd
    simp only [List.cons.injEq, Option.some.injEq, and_true] at hd
    obtain ⟨hdst, hpr⟩ := hd; subst hdst hpr
    have habi1 : AbiRegs p L t1 := abiRegs_frame hat.2.2.2.2.1 fun r hrm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
      rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> exact hreg _ (by decide) (by decide)
    apply Exists.intro; constructor
    · dsimp only [electNotPath, electMovPath, Paths0.path_entry_25, Paths0.path_entry_26,
        Paths0.path_entry_28, Paths0.path_entry_29, Paths0.path_entry_30, Paths0.path_entry_31,
        Paths0.path_entry_33, Paths0.path_entry_34, List.cons_append, List.nil_append]
      rw [PTX.V5.Cert.execPath_over hfl1]
      pcc_startup [hpc1, hfl1, hpr1]
    · refine ⟨⟨rfl, rfl, rfl, rfl,
          abiRegs_frame_toRegsOver habi1 (by simp only [List.map_cons, List.map_nil]; decide),
          ?_⟩, trivial⟩
      simp only [firstInit, SiteRegs, initPc, initCount, initBaseOff, mbarInitCntAt,
        mbarInitAddrAt, rStartup_eq, w32, addi, r32, i32] at hr ⊢
      rcases hr with ⟨hx1, htid, hx3, ho1, ho3, ho5, ho7, ho11, ho13, ho15⟩
      try specialize ho1 (by decide)
      try specialize ho3 (by decide)
      try specialize ho5 (by decide)
      try specialize ho7 (by decide)
      try specialize ho11 (by decide)
      repeat' (first | (intro h; try omega) | apply And.intro)
      all_goals
        pcc_read_eval []
        try rw [hreg _ (by decide) (by decide)]
        pcc_post [pcc_arith, w32, addi, r32, i32, hx1, htid, hx3, ho1, ho3, ho5, ho7, ho11]

private theorem stepAt_elect_leader_1215 {p : Params} {L : Launch} {g : Nat}
    {x1 x2 x3 : BitVec 64} {j : Fin 16} (hhi : 12 ≤ j.val)
    {dst pr ld inst mask : Nat} {t : TState}
    (heq : electInstr j =
      ⟨none, .warp ⟨.elect, none, [some dst, some pr], [], some (.imm (-1))⟩⟩)
    (hat : AtD p L g ⟨.elect j, x1, x2, x3⟩ t) (hld : laneOf L g = ld) :
    Step.Post (code p L g).toInline ⟨.elect j, x1, x2, x3⟩ ⟨electPc j, .elect inst mask ld⟩
      (PTX.next (setReg (setReg t dst (b32 ld)) pr (.pred (decide (laneOf L g = ld))))) := by
  have hpc : t.pc = electPc j := hat.1
  have hfl : t.fault = none := hat.2.1
  have hr := hat.2.2.2.2.2
  simp only [SiteRegs, rStartup_eq] at hr
  refine Step.Post.lands (path := electNotPath j ++ electMovPath j)
    (by simp [code, succ, hld]; rfl)
    (Step.checkCodeTable_append (electNotPath_ok j) (electMovPath_ok j)) ?_
  have hpc1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).pc = electPc j + 1 := by simp [PTX.next, setReg, hpc]
  have hfl1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).fault = none := hfl
  have hpr1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).regs pr = some (.pred true) := by
    simp [PTX.next, setReg, Function.update, hld]
  have hreg : ∀ r, r ≠ pr → r ≠ dst →
      (PTX.next (setReg (setReg t dst (b32 ld)) pr
        (.pred (decide (laneOf L g = ld))))).regs r = t.regs r := by
    intro r h1 h2; simp [PTX.next, setReg, Function.update, h1, h2]
  generalize PTX.next (setReg (setReg t dst (b32 ld)) pr
    (.pred (decide (laneOf L g = ld)))) = t1 at hpc1 hfl1 hpr1 hreg ⊢
  fin_cases j <;> try (simp at hhi)
  all_goals
    simp only [electPc, electInstr, Shard0.shardCode, Shard0.basePc] at hpc1 heq
    injection heq with _ hop; injection hop with hw; injection hw with _ _ hd
    simp only [List.cons.injEq, Option.some.injEq, and_true] at hd
    obtain ⟨hdst, hpr⟩ := hd; subst hdst hpr
    have habi1 : AbiRegs p L t1 := abiRegs_frame hat.2.2.2.2.1 fun r hrm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
      rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> exact hreg _ (by decide) (by decide)
    apply Exists.intro; constructor
    · dsimp only [electNotPath, electMovPath, Paths0.path_entry_35, Paths0.path_entry_36,
        Paths0.path_entry_38, Paths0.path_entry_39, Paths0.path_entry_40, Paths0.path_entry_41,
        Paths0.path_entry_43, Paths0.path_entry_44, List.cons_append, List.nil_append]
      rw [PTX.V5.Cert.execPath_over hfl1]
      pcc_startup [hpc1, hfl1, hpr1]
    · refine ⟨⟨rfl, rfl, rfl, rfl,
          abiRegs_frame_toRegsOver habi1 (by simp only [List.map_cons, List.map_nil]; decide),
          ?_⟩, trivial⟩
      simp only [firstInit, SiteRegs, initPc, initCount, initBaseOff, mbarInitCntAt,
        mbarInitAddrAt, rStartup_eq, w32, addi, r32, i32] at hr ⊢
      rcases hr with ⟨hx1, htid, hx3, ho1, ho3, ho5, ho7, ho11, ho13, ho15⟩
      try specialize ho1 (by decide)
      try specialize ho3 (by decide)
      try specialize ho5 (by decide)
      try specialize ho7 (by decide)
      try specialize ho11 (by decide)
      try specialize ho13 (by decide)
      try specialize ho15 (by decide)
      repeat' (first | (intro h; try omega) | apply And.intro)
      all_goals
        pcc_read_eval []
        try rw [hreg _ (by decide) (by decide)]
        pcc_post [pcc_arith, w32, addi, r32, i32,
          hx1, htid, hx3, ho1, ho3, ho5, ho7, ho11, ho13, ho15]

private theorem stepAt_elect_leader {p : Params} {L : Launch} {g : Nat}
    {x1 x2 x3 : BitVec 64} {j : Fin 16} {dst pr ld inst mask : Nat} {t : TState}
    (heq : electInstr j =
      ⟨none, .warp ⟨.elect, none, [some dst, some pr], [], some (.imm (-1))⟩⟩)
    (hat : AtD p L g ⟨.elect j, x1, x2, x3⟩ t) (hld : laneOf L g = ld) :
    Step.Post (code p L g).toInline ⟨.elect j, x1, x2, x3⟩ ⟨electPc j, .elect inst mask ld⟩
      (PTX.next (setReg (setReg t dst (b32 ld)) pr (.pred (decide (laneOf L g = ld))))) := by
  by_cases h4 : j.val < 4
  · exact stepAt_elect_leader_03 h4 heq hat hld
  · by_cases h8 : j.val < 8
    · exact stepAt_elect_leader_47 ⟨by omega, h8⟩ heq hat hld
    · by_cases h12 : j.val < 12
      · exact stepAt_elect_leader_811 ⟨by omega, h12⟩ heq hat hld
      · exact stepAt_elect_leader_1215 (by omega) heq hat hld

private theorem stepAt_elect_nonleader_step {p : Params} {L : Launch} {g : Nat}
    {x1 x2 x3 : BitVec 64} {j : Fin 16} (hlo : j.val < 8) {dst pr ld : Nat} {t : TState}
    (heq : electInstr j =
      ⟨none, .warp ⟨.elect, none, [some dst, some pr], [], some (.imm (-1))⟩⟩)
    (hat : AtD p L g ⟨.elect j, x1, x2, x3⟩ t) (hld : laneOf L g ≠ ld) :
    ∃ t1, execPath Assumptions.all L g (electNotPath j)
      (PTX.next (setReg (setReg t dst (b32 ld)) pr (.pred (decide (laneOf L g = ld))))) =
      some t1 ∧ t1.pc = blockEndPc j ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      AbiRegs p L t1 ∧
      t1.regs (dstRegAt 25) = some (w32 x1) ∧
      t1.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))) ∧
      t1.regs (dstRegAt 35) = some (w32 x3) ∧
      (j.val ≥ 1 → t1.regs (dstRegAt 52) = some (w32 (addi x1 32)) ∧
                   t1.regs (dstRegAt 54) = some (w32 (addi x1 16))) ∧
      (j.val ≥ 3 → t1.regs (dstRegAt 69) = some (w32 (addi x1 80)) ∧
                   t1.regs (dstRegAt 71) = some (w32 (addi x1 56))) ∧
      (j.val ≥ 5 → t1.regs (dstRegAt 86) = some (w32 (addi x1 112)) ∧
                   t1.regs (dstRegAt 88) = some (w32 (addi x1 96))) ∧
      (j.val ≥ 7 → t1.regs (dstRegAt 102) = some (w32 (addi x1 144))) ∧
      (j.val ≥ 11 → t1.regs (dstRegAt 131) = some (w32 (addi x1 208)) ∧
                    t1.regs (dstRegAt 133) = some (w32 (addi x1 192))) ∧
      (j.val ≥ 13 → t1.regs (dstRegAt 147) = some (w32 (addi x1 320)) ∧
                    t1.regs (dstRegAt 149) = some (w32 (addi x1 224))) ∧
      (j.val ≥ 15 → t1.regs (dstRegAt 164) = some (w32 (addi x1 336))) := by
  have hpc : t.pc = electPc j := hat.1
  have hfl : t.fault = none := hat.2.1
  have hsub : t.sub = 0 := hat.2.2.1
  have hacc : t.acc = [] := hat.2.2.2.1
  have hr := hat.2.2.2.2.2; simp only [SiteRegs, rStartup_eq] at hr
  have hpc1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).pc = electPc j + 1 := by simp [PTX.next, setReg, hpc]
  have hfl1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).fault = none := hfl
  have hsub1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).sub = 0 := hsub
  have hacc1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).acc = [] := hacc
  have hpr1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).regs pr = some (.pred false) := by
    simp [PTX.next, setReg, Function.update, hld]
  have hreg : ∀ r, r ≠ pr → r ≠ dst →
      (PTX.next (setReg (setReg t dst (b32 ld)) pr
        (.pred (decide (laneOf L g = ld))))).regs r = t.regs r := by
    intro r h1 h2; simp [PTX.next, setReg, Function.update, h1, h2]
  generalize PTX.next (setReg (setReg t dst (b32 ld)) pr
    (.pred (decide (laneOf L g = ld)))) = t1 at hpc1 hfl1 hsub1 hacc1 hpr1 hreg ⊢
  fin_cases j <;> try (simp at hlo)
  all_goals
    simp only [electPc, electInstr, Shard0.shardCode, Shard0.basePc] at hpc1 heq
    injection heq with _ hop; injection hop with hw; injection hw with _ _ hd
    simp only [List.cons.injEq, Option.some.injEq, and_true] at hd
    obtain ⟨hdst, hpr⟩ := hd; subst hdst hpr
    have habi1 : AbiRegs p L t1 := abiRegs_frame hat.2.2.2.2.1 fun r hrm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
      rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> exact hreg _ (by decide) (by decide)
    apply Exists.intro; constructor
    · dsimp only [electNotPath, Paths0.path_entry_5, Paths0.path_entry_8,
        Paths0.path_entry_10, Paths0.path_entry_13, Paths0.path_entry_15,
        Paths0.path_entry_18, Paths0.path_entry_20, Paths0.path_entry_23]
      rw [PTX.V5.Cert.execPath_over hfl1]
      pcc_startup [hpc1, hfl1, hpr1]
    · refine ⟨rfl, rfl, hsub1, hacc1,
          abiRegs_frame_toRegsOver habi1 (by simp only [List.map_cons, List.map_nil]; decide),
          ?_⟩
      simp only [rStartup_eq] at hr ⊢
      rcases hr with ⟨hx1, htid, hx3, ho1, ho3, ho5, ho7, ho11, ho13, ho15⟩
      try specialize ho1 (by decide)
      try specialize ho3 (by decide)
      try specialize ho5 (by decide)
      try specialize ho7 (by decide)
      repeat' (first | (intro h; try omega) | apply And.intro)
      all_goals
        pcc_read_eval []
        try rw [hreg _ (by decide) (by decide)]
        pcc_post [pcc_arith, hx1, htid, hx3, ho1, ho3, ho5, ho7]

private theorem stepAt_elect_nonleader_step_811 {p : Params} {L : Launch} {g : Nat}
    {x1 x2 x3 : BitVec 64} {j : Fin 16} (hhi : 8 ≤ j.val ∧ j.val < 12) {dst pr ld : Nat}
    {t : TState}
    (heq : electInstr j =
      ⟨none, .warp ⟨.elect, none, [some dst, some pr], [], some (.imm (-1))⟩⟩)
    (hat : AtD p L g ⟨.elect j, x1, x2, x3⟩ t) (hld : laneOf L g ≠ ld) :
    ∃ t1, execPath Assumptions.all L g (electNotPath j)
      (PTX.next (setReg (setReg t dst (b32 ld)) pr (.pred (decide (laneOf L g = ld))))) =
      some t1 ∧ t1.pc = blockEndPc j ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      AbiRegs p L t1 ∧
      t1.regs (dstRegAt 25) = some (w32 x1) ∧
      t1.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))) ∧
      t1.regs (dstRegAt 35) = some (w32 x3) ∧
      (j.val ≥ 1 → t1.regs (dstRegAt 52) = some (w32 (addi x1 32)) ∧
                   t1.regs (dstRegAt 54) = some (w32 (addi x1 16))) ∧
      (j.val ≥ 3 → t1.regs (dstRegAt 69) = some (w32 (addi x1 80)) ∧
                   t1.regs (dstRegAt 71) = some (w32 (addi x1 56))) ∧
      (j.val ≥ 5 → t1.regs (dstRegAt 86) = some (w32 (addi x1 112)) ∧
                   t1.regs (dstRegAt 88) = some (w32 (addi x1 96))) ∧
      (j.val ≥ 7 → t1.regs (dstRegAt 102) = some (w32 (addi x1 144))) ∧
      (j.val ≥ 11 → t1.regs (dstRegAt 131) = some (w32 (addi x1 208)) ∧
                    t1.regs (dstRegAt 133) = some (w32 (addi x1 192))) ∧
      (j.val ≥ 13 → t1.regs (dstRegAt 147) = some (w32 (addi x1 320)) ∧
                    t1.regs (dstRegAt 149) = some (w32 (addi x1 224))) ∧
      (j.val ≥ 15 → t1.regs (dstRegAt 164) = some (w32 (addi x1 336))) := by
  have hpc : t.pc = electPc j := hat.1
  have hfl : t.fault = none := hat.2.1
  have hsub : t.sub = 0 := hat.2.2.1
  have hacc : t.acc = [] := hat.2.2.2.1
  have hr := hat.2.2.2.2.2; simp only [SiteRegs, rStartup_eq] at hr
  have hpc1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).pc = electPc j + 1 := by simp [PTX.next, setReg, hpc]
  have hfl1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).fault = none := hfl
  have hsub1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).sub = 0 := hsub
  have hacc1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).acc = [] := hacc
  have hpr1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).regs pr = some (.pred false) := by
    simp [PTX.next, setReg, Function.update, hld]
  have hreg : ∀ r, r ≠ pr → r ≠ dst →
      (PTX.next (setReg (setReg t dst (b32 ld)) pr
        (.pred (decide (laneOf L g = ld))))).regs r = t.regs r := by
    intro r h1 h2; simp [PTX.next, setReg, Function.update, h1, h2]
  generalize PTX.next (setReg (setReg t dst (b32 ld)) pr
    (.pred (decide (laneOf L g = ld)))) = t1 at hpc1 hfl1 hsub1 hacc1 hpr1 hreg ⊢
  fin_cases j <;> try (simp at hhi)
  all_goals
    simp only [electPc, electInstr, Shard0.shardCode, Shard0.basePc] at hpc1 heq
    injection heq with _ hop; injection hop with hw; injection hw with _ _ hd
    simp only [List.cons.injEq, Option.some.injEq, and_true] at hd
    obtain ⟨hdst, hpr⟩ := hd; subst hdst hpr
    have habi1 : AbiRegs p L t1 := abiRegs_frame hat.2.2.2.2.1 fun r hrm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
      rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> exact hreg _ (by decide) (by decide)
    apply Exists.intro; constructor
    · dsimp only [electNotPath, Paths0.path_entry_25, Paths0.path_entry_28,
        Paths0.path_entry_30, Paths0.path_entry_33]
      rw [PTX.V5.Cert.execPath_over hfl1]
      pcc_startup [hpc1, hfl1, hpr1]
    · refine ⟨rfl, rfl, hsub1, hacc1,
          abiRegs_frame_toRegsOver habi1 (by simp only [List.map_cons, List.map_nil]; decide),
          ?_⟩
      simp only [rStartup_eq] at hr ⊢
      rcases hr with ⟨hx1, htid, hx3, ho1, ho3, ho5, ho7, ho11, ho13, ho15⟩
      try specialize ho1 (by decide)
      try specialize ho3 (by decide)
      try specialize ho5 (by decide)
      try specialize ho7 (by decide)
      try specialize ho11 (by decide)
      repeat' (first | (intro h; try omega) | apply And.intro)
      all_goals
        pcc_read_eval []
        try rw [hreg _ (by decide) (by decide)]
        pcc_post [pcc_arith, hx1, htid, hx3, ho1, ho3, ho5, ho7, ho11]

private theorem stepAt_elect_nonleader_step_1215 {p : Params} {L : Launch} {g : Nat}
    {x1 x2 x3 : BitVec 64} {j : Fin 16} (hhi : 12 ≤ j.val) {dst pr ld : Nat} {t : TState}
    (heq : electInstr j =
      ⟨none, .warp ⟨.elect, none, [some dst, some pr], [], some (.imm (-1))⟩⟩)
    (hat : AtD p L g ⟨.elect j, x1, x2, x3⟩ t) (hld : laneOf L g ≠ ld) :
    ∃ t1, execPath Assumptions.all L g (electNotPath j)
      (PTX.next (setReg (setReg t dst (b32 ld)) pr (.pred (decide (laneOf L g = ld))))) =
      some t1 ∧ t1.pc = blockEndPc j ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      AbiRegs p L t1 ∧
      t1.regs (dstRegAt 25) = some (w32 x1) ∧
      t1.regs (dstRegAt 26) = some (w32 (sreg ((L.tidOf g).get .x))) ∧
      t1.regs (dstRegAt 35) = some (w32 x3) ∧
      (j.val ≥ 1 → t1.regs (dstRegAt 52) = some (w32 (addi x1 32)) ∧
                   t1.regs (dstRegAt 54) = some (w32 (addi x1 16))) ∧
      (j.val ≥ 3 → t1.regs (dstRegAt 69) = some (w32 (addi x1 80)) ∧
                   t1.regs (dstRegAt 71) = some (w32 (addi x1 56))) ∧
      (j.val ≥ 5 → t1.regs (dstRegAt 86) = some (w32 (addi x1 112)) ∧
                   t1.regs (dstRegAt 88) = some (w32 (addi x1 96))) ∧
      (j.val ≥ 7 → t1.regs (dstRegAt 102) = some (w32 (addi x1 144))) ∧
      (j.val ≥ 11 → t1.regs (dstRegAt 131) = some (w32 (addi x1 208)) ∧
                    t1.regs (dstRegAt 133) = some (w32 (addi x1 192))) ∧
      (j.val ≥ 13 → t1.regs (dstRegAt 147) = some (w32 (addi x1 320)) ∧
                    t1.regs (dstRegAt 149) = some (w32 (addi x1 224))) ∧
      (j.val ≥ 15 → t1.regs (dstRegAt 164) = some (w32 (addi x1 336))) := by
  have hpc : t.pc = electPc j := hat.1
  have hfl : t.fault = none := hat.2.1
  have hsub : t.sub = 0 := hat.2.2.1
  have hacc : t.acc = [] := hat.2.2.2.1
  have hr := hat.2.2.2.2.2; simp only [SiteRegs, rStartup_eq] at hr
  have hpc1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).pc = electPc j + 1 := by simp [PTX.next, setReg, hpc]
  have hfl1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).fault = none := hfl
  have hsub1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).sub = 0 := hsub
  have hacc1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).acc = [] := hacc
  have hpr1 : (PTX.next (setReg (setReg t dst (b32 ld)) pr
      (.pred (decide (laneOf L g = ld))))).regs pr = some (.pred false) := by
    simp [PTX.next, setReg, Function.update, hld]
  have hreg : ∀ r, r ≠ pr → r ≠ dst →
      (PTX.next (setReg (setReg t dst (b32 ld)) pr
        (.pred (decide (laneOf L g = ld))))).regs r = t.regs r := by
    intro r h1 h2; simp [PTX.next, setReg, Function.update, h1, h2]
  generalize PTX.next (setReg (setReg t dst (b32 ld)) pr
    (.pred (decide (laneOf L g = ld)))) = t1 at hpc1 hfl1 hsub1 hacc1 hpr1 hreg ⊢
  fin_cases j <;> try (simp at hhi)
  all_goals
    simp only [electPc, electInstr, Shard0.shardCode, Shard0.basePc] at hpc1 heq
    injection heq with _ hop; injection hop with hw; injection hw with _ _ hd
    simp only [List.cons.injEq, Option.some.injEq, and_true] at hd
    obtain ⟨hdst, hpr⟩ := hd; subst hdst hpr
    have habi1 : AbiRegs p L t1 := abiRegs_frame hat.2.2.2.2.1 fun r hrm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
      rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> exact hreg _ (by decide) (by decide)
    apply Exists.intro; constructor
    · dsimp only [electNotPath, Paths0.path_entry_35, Paths0.path_entry_38,
        Paths0.path_entry_40, Paths0.path_entry_43]
      rw [PTX.V5.Cert.execPath_over hfl1]
      pcc_startup [hpc1, hfl1, hpr1]
    · refine ⟨rfl, rfl, hsub1, hacc1,
          abiRegs_frame_toRegsOver habi1 (by simp only [List.map_cons, List.map_nil]; decide),
          ?_⟩
      simp only [rStartup_eq] at hr ⊢
      rcases hr with ⟨hx1, htid, hx3, ho1, ho3, ho5, ho7, ho11, ho13, ho15⟩
      try specialize ho1 (by decide)
      try specialize ho3 (by decide)
      try specialize ho5 (by decide)
      try specialize ho7 (by decide)
      try specialize ho11 (by decide)
      try specialize ho13 (by decide)
      try specialize ho15 (by decide)
      repeat' (first | (intro h; try omega) | apply And.intro)
      all_goals
        pcc_read_eval []
        try rw [hreg _ (by decide) (by decide)]
        pcc_post [pcc_arith, hx1, htid, hx3, ho1, ho3, ho5, ho7, ho11, ho13, ho15]

private theorem stepAt_elect_nonleader {p : Params} {L : Launch} {g : Nat}
    {x1 x2 x3 : BitVec 64} {j : Fin 16} {dst pr ld inst mask : Nat} {t : TState}
    (heq : electInstr j =
      ⟨none, .warp ⟨.elect, none, [some dst, some pr], [], some (.imm (-1))⟩⟩)
    (hat : AtD p L g ⟨.elect j, x1, x2, x3⟩ t) (hld : laneOf L g ≠ ld) :
    Step.Post (code p L g).toInline ⟨.elect j, x1, x2, x3⟩ ⟨electPc j, .elect inst mask ld⟩
      (PTX.next (setReg (setReg t dst (b32 ld)) pr (.pred (decide (laneOf L g = ld))))) := by
  have hstep :=
    if hlo : j.val < 8 then stepAt_elect_nonleader_step hlo heq hat hld
    else if h12 : j.val < 12 then stepAt_elect_nonleader_step_811 ⟨by omega, h12⟩ heq hat hld
    else stepAt_elect_nonleader_step_1215 (by omega) heq hat hld
  obtain ⟨t1, ht1, hpc1, hfl1, hsub1, hacc1, habi1, hx1', htid', hx3', ho1, ho3, ho5, ho7,
    ho11, ho13, ho15⟩ := hstep
  obtain ⟨p2, hp2, t2, ht2, hat2, hinv2⟩ := lands_afterBlock j hpc1 hfl1 hsub1 hacc1 habi1
    hx1' htid' hx3' ho1 ho3 ho5 ho7 ho11 ho13 ho15
  exact Step.Post.lands (path := electNotPath j ++ p2) (by simp [code, succ, hld]; rfl)
    (Step.checkCodeTable_append (electNotPath_ok j) hp2)
    ⟨t2, execPath_append ht1 ht2, hat2, hinv2⟩

private theorem stepAt_elect {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {d : D} {j : Fin 16} (hs : d.site = .elect j) : (code p L g).toInline.StepAt d := by
  obtain ⟨s, x1, x2, x3⟩ := d; simp only at hs; subst hs
  have hcode := electInstr_code j
  have hshape : (List.finRange 16).all (fun k =>
      match electInstr k with
      | ⟨none, .warp ⟨.elect, none, [some _, some _], [], some (.imm (-1))⟩⟩ => true
      | _ => false) = true := by decide +kernel
  have hok := fin_all_of_check hshape j
  split at hok
  · rename_i dst pr heq
    have hc : kernel.code[electPc j]? =
        some ⟨none, .warp ⟨.elect, none, [some dst, some pr], [], some (.imm (-1))⟩⟩ :=
      heq ▸ hcode
    refine stepAt_of_post (hcode := hc) rfl rfl fun {t e u} hat _ hf => ?_
    have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
      pcc_close [readBits, truncBits, pure, Except.pure]
    have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
      simp only [electMember, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 2 ^ 32 - 1 < 2 ^ 64), Nat.testBit_two_pow_sub_one]
      exact ⟨Nat.mod_lt _ (by decide : 0 < 32),
        decide_eq_true (Nat.mod_lt _ (by decide : 0 < 32))⟩
    obtain ⟨inst, ld, he, ho⟩ := site_elect hc hc hm hmem hf
    obtain rfl := Option.some.inj ho.symm
    rw [he]
    by_cases hld : laneOf L g = ld
    · exact stepAt_elect_leader heq hat hld
    · exact stepAt_elect_nonleader heq hat hld
  · contradiction

private theorem initSucc_init_ok (n n' : Fin 34) (h : initSucc n = .init n') :
    initPc n + 1 = initPc n' ∧
    mbarInitCntAt (initPc n') = mbarInitCntAt (initPc n) ∧
    initCount n' = initCount n ∧
    initBaseOff n' = none ∧
    (n'.val ≥ 2 → n.val ≥ 2) ∧ (n'.val ≥ 7 → n.val ≥ 7) ∧
    (n'.val ≥ 12 → n.val ≥ 12) ∧ (n'.val ≥ 16 → n.val ≥ 16) ∧
    (n'.val ≥ 24 → n.val ≥ 24) ∧ (n'.val ≥ 28 → n.val ≥ 28) ∧
    (n'.val ≥ 32 → n.val ≥ 32) := by
  have hall : (List.finRange 34).all (fun k =>
      match initSucc k with
      | .init k' =>
        decide (initPc k + 1 = initPc k' ∧
          mbarInitCntAt (initPc k') = mbarInitCntAt (initPc k) ∧
          initCount k' = initCount k ∧
          initBaseOff k' = none ∧
          (k'.val ≥ 2 → k.val ≥ 2) ∧ (k'.val ≥ 7 → k.val ≥ 7) ∧
          (k'.val ≥ 12 → k.val ≥ 12) ∧ (k'.val ≥ 16 → k.val ≥ 16) ∧
          (k'.val ≥ 24 → k.val ≥ 24) ∧ (k'.val ≥ 28 → k.val ≥ 28) ∧
          (k'.val ≥ 32 → k.val ≥ 32))
      | _ => true) = true := by decide
  have hk := List.all_eq_true.mp hall n (List.mem_finRange n)
  rw [h] at hk
  exact of_decide_eq_true hk

private theorem initSucc_elect_ok (n : Fin 34) (j : Fin 16) (h : initSucc n = .elect j) :
    initPc n + 1 = blockEndPc j ∧
    (j.val ≥ 1 → n.val ≥ 2) ∧ (j.val ≥ 3 → n.val ≥ 7) ∧
    (j.val ≥ 5 → n.val ≥ 12) ∧ (j.val ≥ 7 → n.val ≥ 16) ∧
    (j.val ≥ 11 → n.val ≥ 24) ∧ (j.val ≥ 13 → n.val ≥ 28) ∧
    (j.val ≥ 15 → n.val ≥ 32) := by
  have hall : (List.finRange 34).all (fun k =>
      match initSucc k with
      | .elect j' =>
        decide (initPc k + 1 = blockEndPc j' ∧
          (j'.val ≥ 1 → k.val ≥ 2) ∧ (j'.val ≥ 3 → k.val ≥ 7) ∧
          (j'.val ≥ 5 → k.val ≥ 12) ∧ (j'.val ≥ 7 → k.val ≥ 16) ∧
          (j'.val ≥ 11 → k.val ≥ 24) ∧ (j'.val ≥ 13 → k.val ≥ 28) ∧
          (j'.val ≥ 15 → k.val ≥ 32))
      | _ => true) = true := by decide
  have hk := List.all_eq_true.mp hall n (List.mem_finRange n)
  rw [h] at hk
  exact of_decide_eq_true hk

private theorem initSucc_valid (n : Fin 34) :
    (∃ n', initSucc n = .init n') ∨ (∃ j, initSucc n = .elect j) := by
  have hall : (List.finRange 34).all (fun k =>
      match initSucc k with | .init _ => true | .elect _ => true | _ => false) = true := by decide
  have hk := List.all_eq_true.mp hall n (List.mem_finRange n)
  cases hsu : initSucc n with
  | init n' => exact .inl ⟨n', rfl⟩
  | elect j => exact .inr ⟨j, rfl⟩
  | _ => simp [hsu] at hk

private theorem stepAt_init {p : Params} {L : Launch} {g : Nat}
    {d : D} {n : Fin 34} (hs : d.site = .init n) : (code p L g).toInline.StepAt d := by
  obtain ⟨s, x1, x2, x3⟩ := d; simp only at hs; subst hs
  have hcode := initInstr_code n
  have hshape : (List.finRange 34).all (fun k =>
      match initInstr k with
      | ⟨none, .mbarInit _ _ (.reg _)⟩ => true
      | _ => false) = true := by decide +kernel
  have hok := fin_all_of_check hshape n
  split at hok
  · rename_i r off cnt heq
    have hc : kernel.code[initPc n]? = some ⟨none, .mbarInit r off (.reg cnt)⟩ := heq ▸ hcode
    refine stepAt_of_post (hcode := hc) rfl rfl fun {t e u} hat _ hf => ?_
    obtain ⟨-, rfl⟩ := fires_mbarInit_cont hf
    have hpc : t.pc = initPc n := hat.1
    have hfl : t.fault = none := hat.2.1
    have hsub : t.sub = 0 := hat.2.2.1
    have hacc : t.acc = [] := hat.2.2.2.1
    have hr := hat.2.2.2.2.2
    simp only [SiteRegs] at hr
    rcases initSucc_valid n with ⟨n', hsu⟩ | ⟨j, hsu⟩
    · obtain ⟨hpc', hcnt, hcval, hoff, h2, h7, h12, h16, h24, h28, h32⟩ :=
        initSucc_init_ok n n' hsu
      refine Step.Post.here (by simp [code, succ, hsu]; rfl)
        ⟨by simp [PTX.next, hpc, Site.pc, hpc'], hfl, hsub, hacc, hat.2.2.2.2.1, ?_⟩ trivial
      simp only [SiteRegs]
      refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_, by rw [hoff]; trivial,
        fun h => hr.2.2.2.2.2.1 (h2 h), fun h => hr.2.2.2.2.2.2.1 (h7 h),
        fun h => hr.2.2.2.2.2.2.2.1 (h12 h), fun h => hr.2.2.2.2.2.2.2.2.1 (h16 h),
        fun h => hr.2.2.2.2.2.2.2.2.2.1 (h24 h),
        fun h => hr.2.2.2.2.2.2.2.2.2.2.1 (h28 h),
        fun h => hr.2.2.2.2.2.2.2.2.2.2.2 (h32 h)⟩
      rw [hcnt, hcval]; exact hr.2.2.2.1
    · obtain ⟨hpc', hge1, hge3, hge5, hge7, hge11, hge13, hge15⟩ := initSucc_elect_ok n j hsu
      obtain ⟨p2, hp2, hlands⟩ := lands_afterBlock (t := PTX.next t) j
        (show (PTX.next t).pc = blockEndPc j by simp [PTX.next, hpc, hpc'])
        hfl hsub hacc hat.2.2.2.2.1 hr.1 hr.2.1 hr.2.2.1
        (fun h => hr.2.2.2.2.2.1 (hge1 h)) (fun h => hr.2.2.2.2.2.2.1 (hge3 h))
        (fun h => hr.2.2.2.2.2.2.2.1 (hge5 h)) (fun h => hr.2.2.2.2.2.2.2.2.1 (hge7 h))
        (fun h => hr.2.2.2.2.2.2.2.2.2.1 (hge11 h))
        (fun h => hr.2.2.2.2.2.2.2.2.2.2.1 (hge13 h))
        (fun h => hr.2.2.2.2.2.2.2.2.2.2.2 (hge15 h))
      exact Step.Post.lands (path := p2) (by simp [code, succ, hsu]; rfl) hp2 hlands
  · contradiction

/-! ## 9. Strict steps and site safety (for `LocalUb.NoUb`) -/

/-- The shape of the `mbarrier.init` instructions: the count register, the base register (the
shared base or an offset of it) and the offsets. -/
private theorem initTable : (List.finRange 34).all (fun n =>
    match initInstr n with
    | ⟨none, .mbarInit r off (.reg c)⟩ =>
      c == mbarInitCntAt (initPc n) &&
      (match initBaseOff n with
       | none => r == dstRegAt 25 && decide (0 ≤ off ∧ off < 352 ∧ off % 8 = 0)
       | some o => r == mbarInitAddrAt (initPc n) && off == 0 &&
           decide (0 ≤ o ∧ o < 352 ∧ o % 8 = 0)) &&
      decide (0 < (truncBits 32 (i32 (initCount n))).toNat ∧
        (truncBits 32 (i32 (initCount n))).toNat < 2 ^ 20)
    | _ => false) = true := by decide +kernel

private theorem mbarLoc_sb {L : Launch} {g : Nat} {t : TState} {r : Nat} {c : Nat} {off : Int}
    (hs : L.sharedBase % 1024 = 0) (hsb : L.sharedBase + 232448 ≤ 2 ^ 18) (ho : 0 ≤ off)
    (hoc : c + off.toNat < 1024) (h8 : (c + off.toNat) % 8 = 0)
    (hr : t.regs r = some (w32 (BitVec.ofNat 64 (L.sharedBase + c)))) :
    ∃ l, mbarLoc L g t r off = .ok l := by
  have hv : (truncBits 32 (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + c)) +
      BitVec.ofInt 64 off)).toNat = L.sharedBase + (c + off.toNat) := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    omega
  have h8' : (L.sharedBase + (c + off.toNat)) % 8 = 0 := by omega
  exact ⟨⟨.shared, g / L.block, L.sharedBase + (c + off.toNat)⟩, by
    simp only [mbarLoc, effAddr, sharedEffAddr, readReg, hr, w32, readBits, hv, h8',
      bind, Except.bind, pure, Except.pure, ↓reduceIte]⟩

private theorem fires_mbarInit_noUb {L : Launch} {g pc r : Nat} {off : Int} {cnt : Opnd}
    {t : TState} {e : Event} {o : Option TState} {l : Loc} {n : BitVec 64}
    (hm : mbarLoc L g t r off = .ok l) (hn : readBits L g t 32 cnt = .ok n)
    (hok : 0 < n.toNat ∧ n.toNat < 2 ^ 20)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarInit r off cnt)) e o) (f : Fault) :
    e.kind ≠ .ub f := by
  simp only [eventTmpl, tmaTmpl, widenMbarScope, ofExec, bind, Except.bind, pure, Except.pure,
    hm, hn, hok, and_self, ↓reduceIte] at hf
  by_cases hcl : (Assumptions.all.any fun x => x.clusterScopeMbar t.pc) = true <;>
    simp only [hcl, ↓reduceIte, Fires] at hf <;> rw [hf.1] <;> simp

/-- **No startup site fires undefined behaviour** from a concrete state of the site, once the
shared base is the first shuffled word. -/
theorem site_noUb {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD p L g d t) (hne : ∀ r, d.site ≠ .enter r)
    (hx1 : d.site ≠ .sh 0 → d.x1 = BitVec.ofNat 64 L.sharedBase)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) (f : Fault) :
    e.kind ≠ .ub f := by
  have hE := shape hp hat hc hf
  cases hs : d.site with
  | sh j =>
    simp only [Ev, hs] at hE
    fin_cases j <;> obtain ⟨_, _, hk⟩ := hE <;> rw [hk] <;> simp
  | fence => simp only [Ev, hs] at hE; rw [hE]; simp
  | bar => simp only [Ev, hs] at hE; rw [hE]; simp
  | enter r => exact absurd hs (hne r)
  | elect j =>
    have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
      pcc_close [readBits, truncBits, pure, Except.pure]
    have hcode := electInstr_code j
    have hshape : (List.finRange 16).all (fun k =>
        match electInstr k with
        | ⟨none, .warp ⟨.elect, none, [some _, some _], [], some (.imm (-1))⟩⟩ => true
        | _ => false) = true := by decide +kernel
    have hok := fin_all_of_check hshape j
    rw [hs] at hc hf; simp only [Site.pc] at hc hf
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    split at hok
    · rename_i dst pr heq
      have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
        simp only [electMember, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 2 ^ 32 - 1 < 2 ^ 64), Nat.testBit_two_pow_sub_one]
        exact ⟨Nat.mod_lt _ (by decide : 0 < 32),
          decide_eq_true (Nat.mod_lt _ (by decide : 0 < 32))⟩
      obtain ⟨inst, ld, he, -⟩ := site_elect hcode (heq ▸ hcode) hm hmem hf
      rw [he]; simp
    · contradiction
  | init n =>
    have hsh := hp.shared
    have hx : d.x1 = BitVec.ofNat 64 L.sharedBase := hx1 (by rw [hs]; simp)
    have hcode := initInstr_code n
    have hok := fin_all_of_check initTable n
    rw [hs] at hc hf; simp only [Site.pc] at hc hf
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    have hr := hat.2.2.2.2.2
    simp only [SiteRegs, hs] at hr
    obtain ⟨h25, -, -, hcnt, hbase, -⟩ := hr
    split at hok
    · rename_i r off c heq
      rw [heq] at hf
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      obtain ⟨⟨rfl, hb⟩, hcv⟩ := hok
      have hn : readBits L g t 32 (.reg (mbarInitCntAt (initPc n))) =
          .ok (truncBits 32 (i32 (initCount n))) := by
        simp [readBits, readReg, hcnt, w32, bind, Except.bind, pure, Except.pure]
      revert hb hbase
      cases hbo : initBaseOff n with
      | none =>
        intro _ hb
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
        obtain ⟨rfl, ho0, ho1, ho8⟩ := hb
        rw [hx] at h25
        obtain ⟨l, hl⟩ := mbarLoc_sb (g := g) (t := t) (c := 0) hsh.1 hsh.2.1 ho0
          (by omega) (by omega) (by simpa using h25)
        exact fires_mbarInit_noUb hl hn hcv hf f
      | some o =>
        intro hbase hb
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb hbase
        obtain ⟨⟨rfl, rfl⟩, ho0, ho1, ho8⟩ := hb
        have hv : addi d.x1 o = BitVec.ofNat 64 (L.sharedBase + o.toNat) := by
          rw [hx]
          have := addi_W (a := L.sharedBase) (n := o.toNat) (by omega) (by omega)
          rw [show ((o.toNat : Nat) : Int) = o by omega] at this
          exact this
        simp only [hv] at hbase
        obtain ⟨l, hl⟩ := mbarLoc_sb (g := g) (t := t) (c := o.toNat) (off := 0) hsh.1 hsh.2.1
          le_rfl (by omega) (by omega) hbase
        exact fires_mbarInit_noUb hl hn hcv hf f
    · contradiction

/-- The strict step obligations of the non-exit states (`.inline` mode). -/
private theorem stepAtI {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} (hne : ∀ r, d.site ≠ .enter r) : (code p L g).toInline.StepAt d := by
  cases hs : d.site with
  | sh j =>
    fin_cases j
    · exact stepAt_sh0 hp hs
    · exact stepAt_sh1 hp hs
    · exact stepAt_sh2 hp hs
  | elect j => exact stepAt_elect hp hs
  | init n => exact stepAt_init hs
  | fence => exact stepAt_fence hs
  | bar => exact stepAt_bar hp hs
  | enter r => exact (hne r hs).elim

/-- Every non-exit state of the startup site machine satisfies its V5 step obligation. -/
theorem stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} (hne : ∀ r, d.site ≠ .enter r) : (code p L g).StepAt d :=
  (stepAtI hp hne).toDeferred

/-- **The startup's steps are strict** at its non-exit states. -/
theorem stepFor {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : D} (hne : ∀ r, d.site ≠ .enter r) (e : Event) : (code p L g).StepFor d e :=
  (stepAtI hp hne).stepFor e

end
end PTX.Kernels.TmlFa4Fwd.Proof.Startup
