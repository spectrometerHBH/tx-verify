-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.PrologueDef
public import Lemmas.V5.Machine
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths0
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths1
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths2
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths7
import Mathlib.Tactic.IntervalCases
import Kernels.FlashAttn4Fwd.Proof.Cert.Regs
import Lemmas.V5.Arith
import Lemmas.V5.Domain.Trace
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.Step.Combinators
import Tactics.PccClose

public section

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Prologue
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert
open Cert Cert.Paths0

noncomputable section
set_option maxRecDepth 8192

/-- The segment sites of the kernel's assumptions. -/
abbrev segPcs : List Nat := Assumptions.swExp2Sites ++ (Assumptions.peerBitSites ++ [])

private instance asms_plain : PlainNonFloatOffSeg asms segPcs := by
  unfold asms Assumptions.all Assumptions.idealArith Assumptions.clusterMbar Assumptions.approx
    Assumptions.swExp2 Assumptions.peerBit Assumptions.tcLd Assumptions.commitOrder
    Assumptions.pollAgree
  infer_instance

/-- Away from the segment sites, a plain local step is Core's. -/
private theorem local_core {L : Launch} {g : Nat} {t : TState} {op : Op} (hpc : t.pc ∉ segPcs)
    (hnf : Assumption.FloatForm.ofOp op = none) (hna : Assumption.ApproxForm.ofOp op = none) :
    execLocalA asms L g t op = execLocal L g t op :=
  execLocalA_eq_execLocal_of_not_mem hnf hna hpc

/-- Evaluate a concrete, non-float certified path under `asms`. -/
macro "fa_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try pcc_over_init)
    repeat
      apply execPath_step
      · first | rfl | (simp only [PTX.next, setReg, PTX.skip, $ts,*]; done)
      · first
        | apply execInstr_unguarded rfl rfl
          rw [local_core (by dsimp only; decide) (by rfl) (by rfl)]
          pcc_local_eval_sym [$ts,*]
          done
        | apply execInstr_guarded_skip_mk
          pcc_read_eval [$ts,*]
          done
        | apply execInstr_guarded_take rfl
          · pcc_read_eval [$ts,*]
            done
          · rfl
          · rw [local_core (by dsimp only; decide) (by rfl) (by rfl)]
            pcc_local_eval_sym [$ts,*]
            done
    try rfl))

/-- Spell a parameter name `param i` as the literal the decoded code carries. -/
macro "lit_param" h:ident : tactic =>
  `(tactic| simp only [param, kernel, Decoded.kernel, Decoded.metadata, String.reduceAppend]
    at $h:ident)

/-- A certified path from `t` to a state satisfying `Q`, as local steps. -/
private theorem run_lands {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    {Q : TState → Prop} (hc : checkCodeTable kernel path)
    (h : ∃ u, execPath asms L g path t = some u ∧ Q u) :
    ∃ u, Relation.ReflTransGen (Tau kernel asms L g) t u ∧ Q u := by
  obtain ⟨u, hu, hq⟩ := h
  exact ⟨u, run_rtg (runPath_generic hc hu), hq⟩

theorem start_atD {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0) :
    ∃ t, Relation.ReflTransGen (Tau kernel asms L g) {} t ∧ AtD L g ⟨.shfl0⟩ t := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have h0 := supplied_sk hpre
  have h1 := supplied_block hpre (off := 8) (n := 2) (by decide)
  have h2 := supplied_block hpre (off := 4) (n := 4) (by decide)
  have h3 := supplied_block hpre (off := 0) (n := 4) (by decide)
  have h4 := supplied_head hpre (off := 8) (n := 2) (by decide)
  have h5 := supplied_head hpre (off := 4) (n := 4) (by decide)
  have h6 := supplied_head hpre (off := 0) (n := 4) (by decide)
  lit_param h0; lit_param h1; lit_param h2; lit_param h3; lit_param h4; lit_param h5; lit_param h6
  apply run_lands path_entry_to_shfl_0_ok
  dsimp only [path_entry_to_shfl_0, path_entry_0]
  rw [init_tstate_toRegs]
  apply Exists.intro
  constructor
  · fa_run [Int.reduceToNat, Int.toNat_zero, Int.toNat_natCast, Functor.map, Except.map,
      loadParamObject_one (w := 32) (dw := 32) h0, loadParamObject_two (w := 8) (dw := 16) h1,
      loadParamObject_one (w := 32) (dw := 32) h2, loadParamObject_one (w := 32) (dw := 32) h3,
      loadParamObject_two (w := 8) (dw := 16) h4, loadParamObject_one (w := 32) (dw := 32) h5,
      loadParamObject_one (w := 32) (dw := 32) h6]
  · simp only [AtD, Regs, ParamRegs, param, kernel, Decoded.kernel, Decoded.metadata,
      String.reduceAppend]
    and_intros
    all_goals first | trivial | pcc_read_eval [paramElem, sb, skOf, divWord, divShift]
    all_goals pcc_norm [b32]

/-! ### Register overlays

Each site's registers as an association list (`regsL`), in the order of `Regs`: a state at a
site is rewritten to the overlay of its list on its register file, so the certified paths read
every fact by evaluation. -/

@[expose] def paramsL (L : Launch) : List (Nat × Value) :=
  [(rSk, b32 (skOf L)), (rNb, b32 (divWord L "11" 0)), (rNbMul, b32 (divWord L "11" 1)),
   (rH, b32 (divWord L "12" 0)), (rHMul, b32 (divWord L "12" 1)),
   (rNbS1, .bits 16 (BitVec.ofNat 64 (divShift L "11" 0))),
   (rNbS2, .bits 16 (BitVec.ofNat 64 (divShift L "11" 1))),
   (rHS1, .bits 16 (BitVec.ofNat 64 (divShift L "12" 0))),
   (rHS2, .bits 16 (BitVec.ofNat 64 (divShift L "12" 1))),
   (rMapO, .ptr 64 false (.param (param "7")) 0), (rMapV, .ptr 64 false (.param (param "6")) 0),
   (rMapK, .ptr 64 false (.param (param "5")) 0), (rMapQ, .ptr 64 false (.param (param "4")) 0)]

@[expose] def commonL (L : Launch) (g : Nat) : List (Nat × Value) :=
  paramsL L ++ [(rSmem, sb L 0), (rWarp, b32 (warpOf L g)), (rPar, b32 (ctaOf L g % 2)),
    (rBar320, sb L 320)]

@[expose] def rankedL (L : Launch) (g : Nat) : List (Nat × Value) :=
  commonL L g ++ [(rBar16, sb L 16), (rRank, b32 (rankOf L g)),
    (rMask, .bits 16 (BitVec.ofNat 64 3))]

@[expose] def stageL (L : Launch) (g : Nat) (k : Nat) : List (Nat × Value) :=
  match k with
  | 0 | 1 => commonL L g
  | 2 => commonL L g ++ [(rBar16, sb L 16)]
  | 3 => rankedL L g ++ [(rRankSum, b32 (rankOf L g)), (rRankEven, b32 0)]
  | 4 => rankedL L g ++ [(rRankSum, b32 (rankOf L g)), (rRankEven, b32 0), (rBar128, sb L 128)]
  | 5 => rankedL L g ++ [(rRankSum, b32 (rankOf L g)), (rRankEven, b32 0), (rBar128, sb L 128),
    (rBar144, sb L 144)]
  | 6 => rankedL L g ++ [(rBar128, sb L 128), (rBar160, sb L 160), (rLead, b32 0)]
  | 7 => rankedL L g ++ [(rBar128, sb L 128), (rBar160, sb L 160), (rLead, b32 0),
    (rBar192, sb L 192)]
  | 8 => rankedL L g ++ [(rBar128, sb L 128), (rBar160, sb L 160), (rLead, b32 0),
    (rBar192, sb L 192), (rBar256, sb L 256), (rBar240, sb L 240)]
  | _ => rankedL L g ++ [(rBar128, sb L 128), (rBar160, sb L 160), (rLead, b32 0),
    (rBar192, sb L 192), (rBar256, sb L 256), (rBar240, sb L 240), (rBar272, sb L 272)]

@[expose] def regsL (L : Launch) (g : Nat) : Site → List (Nat × Value)
  | .shfl0 => paramsL L ++ [(rSmemSym, sb L 0)]
  | .shfl1 => paramsL L ++ [(rSmem, sb L 0), (rWarpTid, b32 (warpOf L g))]
  | .shfl2 => paramsL L ++ [(rSmem, sb L 0), (rWarpBc, b32 (warpOf L g))]
  | .elect12 => commonL L g
  | .init320 => commonL L g ++ [(rCnt320, b32 32)]
  | .fence0 => commonL L g ++ [(pFence0, .pred (decide (warpOf L g ≠ 0)))]
  | .elect e => stageL L g (electStage e)
  | .init j => stageL L g (electStage (groupOf j)) ++
    [(rInitCnt (groupOf j), b32 (FBar.ofInit j).count)]
  | .shfl3 => commonL L g ++ [(rBar16, sb L 16), (pShfl3, .pred (decide (warpOf L g ≠ 0))),
    (rRankSrc, b32 (rankOf L g))]
  | .fence1 | .clArrive | .clWait => stageL L g 9

private theorem holds_append {R : Nat → Option Value} :
    ∀ {a b : List (Nat × Value)}, Holds R (a ++ b) ↔ Holds R a ∧ Holds R b
  | [], _ => by simp [Holds]
  | (r, v) :: a, b => by
    simp only [List.cons_append, Holds, holds_append, and_assoc]

private theorem params_iff {L : Launch} {t : TState} :
    ParamRegs L t ↔ Holds t.regs (paramsL L) := by
  simp only [ParamRegs, paramsL, Holds, and_true]

private theorem common_iff {L : Launch} {g : Nat} {t : TState} :
    Common L g t ↔ Holds t.regs (commonL L g) := by
  simp only [Common, commonL, holds_append, params_iff, Holds, and_true]

private theorem ranked_iff {L : Launch} {g : Nat} {t : TState} :
    Ranked L g t ↔ Holds t.regs (rankedL L g) := by
  simp only [Ranked, rankedL, holds_append, common_iff, Holds, and_true]

private theorem stage_iff {L : Launch} {g : Nat} {t : TState} (k : Nat) :
    Stage L g k t ↔ Holds t.regs (stageL L g k) := by
  match k with
  | 0 | 1 => exact common_iff
  | 2 => simp only [Stage, stageL, holds_append, common_iff, Holds, and_true]
  | 3 | 4 | 5 | 6 | 7 | 8 => simp only [Stage, stageL, holds_append, ranked_iff, Holds, and_true]
  | k + 9 => simp only [Stage, stageL, holds_append, ranked_iff, Holds, and_true]

private theorem regs_iff {L : Launch} {g : Nat} {t : TState} (s : Site) :
    Regs L g s t ↔ Holds t.regs (regsL L g s) := by
  cases s <;> simp only [Regs, regsL, holds_append, params_iff, common_iff, stage_iff, Holds,
    and_true]

/-- A state at site `s` as the overlay of the site's registers on its register file. -/
private theorem atD_over {L : Launch} {g : Nat} {s : Site} {t : TState} (h : AtD L g ⟨s⟩ t) :
    t = ⟨s.pc, toRegsOver (regsL L g s) t.regs, t.cf, 0, [], none⟩ := by
  obtain ⟨hpc, hs, ha, hf, hr⟩ := h
  rw [toRegsOver_eq_of_holds ((regs_iff s).1 hr)]
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hs ha hf
  subst hpc hs ha hf
  rfl

/-! ### Events -/

private theorem readBits_full {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 4294967295) := rfl

/-- A full-warp `shfl.sync.idx.b32 d, src, 0, 31` of a 32-bit value. -/
private theorem shfl_event {P : Params} {L : Launch} {mem0 : Mem0} {g pc d src : Nat}
    {t u : TState} {ins : Instr} {e : Event} {v : Value} (hpre : Pre P L mem0)
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .warp ⟨WarpKind.shfl ShflMode.idx,
      some (DType.int IType.b 32), [some d], [.reg src, .imm 0, .imm 31], some (.imm (-1))⟩⟩)
    (hv : t.regs src = some v) (hb : v.bytes = 4)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e (some u)) :
    ∃ recv ok, e = ⟨pc, .shfl .idx v 0 31 recv ok⟩ ∧ u = PTX.next (setReg t d recv) := by
  obtain ⟨recv, ok, he, hu⟩ := site_shfl_idx (p := none) hc hcode readBits_full (by decide)
    (by rw [hpre.block]) (by simp [readValue, readReg, hv, pure, Except.pure]) hb
    (readBits_imm (n := 0) (by decide)) (readBits_imm (n := 31) (by decide)) hf
  exact ⟨recv, ok, he, Option.some.inj hu⟩

/-- A full-mask `elect.sync dst|p, -1`. -/
private theorem elect_event {L : Launch} {g pc dst p : Nat} {t u : TState} {ins : Instr}
    {e : Event} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? =
      some ⟨none, .warp ⟨.elect, none, [some dst, some p], [], some (.imm (-1))⟩⟩)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e (some u)) :
    ∃ inst leader, e = ⟨pc, .elect 4294967295 inst leader⟩ ∧
      u = PTX.next (setReg (setReg t dst (.bits 32 (BitVec.ofNat 64 leader))) p
        (.pred (laneOf L g == leader))) := by
  have hbit : ∀ k < 32, electMember 4294967295 k := by decide +kernel
  obtain ⟨inst, leader, he, hu⟩ := site_elect hc hcode readBits_full
    (hbit _ (Nat.mod_lt _ (by decide))) hf
  exact ⟨inst, leader, he, Option.some.inj hu⟩

/-- An `mbarrier.init` that continues advances. -/
private theorem init_cont {L : Launch} {g pc r : Nat} {off : Int} {c : Opnd} {t u : TState}
    {e : Event} (hf : Fires pc (eventTmpl asms L g t (.mbarInit r off c)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, tmaTmpl, widenMbarScope, bind, Except.bind, pure, Except.pure] at hf
  generalize mbarLoc L g t r off = x at hf
  generalize readBits L g t 32 c = y at hf
  cases x with
  | error f => split at hf <;> simp_all [Fires, ofExec]
  | ok m =>
    cases y with
    | error f => split at hf <;> simp_all [Fires, ofExec]
    | ok n =>
      by_cases hn : 0 < n.toNat ∧ n.toNat < 2 ^ 20
      · simp only [hn, and_self, ↓reduceIte, ofExec] at hf
        split at hf <;> exact Option.some.inj hf.2
      · simp only [hn, ↓reduceIte] at hf
        split at hf <;> simp_all [Fires, ofExec, throw, throwThe, MonadExceptOf.throw]

/-- A site whose event continues at the next instruction. -/
private theorem advance_cont {L : Launch} {g pc : Nat} {op : Op} {t u : TState} {e : Event}
    (hop : op = .fenceMbarInit ∨ ∃ c, op = .cluster c)
    (hf : Fires pc (eventTmpl asms L g t op) e (some u)) : u = PTX.next t := by
  rcases hop with rfl | ⟨c, rfl⟩
  · simp only [eventTmpl, tmaTmpl, widenMbarScope] at hf
    split at hf <;> exact Option.some.inj hf.2
  · exact Option.some.inj hf.2

/-- What a prologue event owes. -/
abbrev Step4 (L : Launch) (g : Nat) (d : D) (u : TState) (e : Event) : Prop :=
  next L g d e = some none ∨
  (∃ d' t', next L g d e = some (some (.inl d')) ∧
    Relation.ReflTransGen (Tau kernel asms L g) u t' ∧ AtD L g d' t' ∧ Inv L g d') ∨
  (∃ k t', next L g d e = some (some (.inr k)) ∧ k = RoleKind.ofWarp (warpOf L g) ∧
    Relation.ReflTransGen (Tau kernel asms L g) u t' ∧ Entry L g k t') ∨
  (next L g d e = none ∧ Core.Machine.Dead (K := kernel) (A := asms) (L := L) (g := g) u)

private theorem step_inl {L : Launch} {g : Nat} {d d' : D} {u : TState} {e : Event}
    (hn : next L g d e = some (some (.inl d'))) (hi : Inv L g d')
    (hr : ∃ t', Relation.ReflTransGen (Tau kernel asms L g) u t' ∧ AtD L g d' t') :
    Step4 L g d u e :=
  let ⟨t', hr, ha⟩ := hr
  .inr (.inl ⟨d', t', hn, hr, ha, hi⟩)

private theorem inv_of {L : Launch} {g : Nat} {p : D} (h0 : ∀ e, p.site ≠ .elect e)
    (h1 : ∀ j, p.site ≠ .init j) (h2 : p.site ≠ .elect12) (h3 : p.site ≠ .init320) :
    Inv L g p :=
  ⟨fun h => by rcases h with ⟨e, he⟩ | ⟨j, hj⟩ <;> simp_all,
    fun h => by rcases h with h | h <;> simp_all⟩

private theorem inv0 {L : Launch} {g : Nat} {p : D} (hw : warpOf L g = 0)
    (h2 : p.site ≠ .elect12) (h3 : p.site ≠ .init320) : Inv L g p :=
  ⟨fun _ => hw, fun h => by rcases h with h | h <;> simp_all⟩

private abbrev appT := @Step.checkCodeTable_append

/-- Close the registers of a site at an overlay state. -/
macro "fa_atd" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [AtD, Regs, Stage, Common, Ranked, ParamRegs, ne_eq, not_false_eq_true,
      decide_true, decide_false, $ts,*]
    and_intros
    all_goals first
      | rfl
      | (pcc_read_eval [b32, sb, $ts,*]; done)
      | (pcc_read_eval [b32, sb, $ts,*]; pcc_norm [b32, sb, ite_false, ite_true, Nat.zero_add,
          Nat.add_zero, $ts,*]; done)
      | (pcc_read_eval [b32, sb, $ts,*]; try pcc_norm [b32, sb, $ts,*])))

set_option hygiene false in
/-- The launch facts the prologue's paths use. -/
macro "fa_prep" : tactic => `(tactic| (
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hw16 := warpOf_lt hpre g
  have hm32 : warpOf L g % 4294967296 = warpOf L g := Nat.mod_eq_of_lt (by omega)
  have hm64 : warpOf L g % 18446744073709551616 = warpOf L g := Nat.mod_eq_of_lt (by omega)
  have hQ := hpre.paramQ
  have hK := hpre.paramK
  have hV := hpre.paramV
  have hO := hpre.paramO
  obtain ⟨a1, a2, a3, a4⟩ := hpre.mapAlignment
  obtain ⟨b1, b2, b3, b4⟩ := hpre.mapRange
  simp only [Nat.reducePow] at b1 b2 b3 b4))

set_option hygiene false in
/-- Run a certified path from an overlay state and close the target site's registers. -/
macro "fa_land" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  apply Exists.intro
  constructor
  · fa_run [pcc_arith, hQ, hK, hV, hO, mapParam, a1, a2, a3, a4, b1, b2, b3, b4, or_true,
      true_or, and_self, ite_true, ite_false, ParamObjectDecl.bytes, Nat.reducePow,
      BitVec.toNat_ofNat, Nat.reduceMod, hm32, hm64, not_false_eq_true, decide_true,
      decide_false, Nat.zero_mod, ne_eq, Int.natCast_inj, Nat.cast_zero, Nat.cast_ofNat,
      Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, $ts,*]
  · fa_atd [ctaOf, Nat.and_one_is_mod, Launch.oneDim_ctaidOf hpre.oneDimLaunch.1, Dim3.get,
      Nat.mod_mod_of_dvd _ (by decide : (2 : Nat) ∣ 4294967296), $ts,*]))

/-- Rewrite a state at a site to its overlay, and the event's continuation to an overlay. -/
macro "fa_over" h:ident : tactic => `(tactic| (
  rw [atD_over $h]
  simp only [regsL, stageL, rankedL, commonL, paramsL, List.cons_append, List.nil_append,
    List.append_assoc, setReg_mk_toRegsOver, next_mk]))

private theorem step_shfl0 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (h : AtD L g ⟨.shfl0⟩ t)
    (hc : kernel.code[Site.shfl0.pc]? = some ins)
    (hf : Fires Site.shfl0.pc (eventTmpl asms L g t ins.op) e (some u)) :
    Step4 L g ⟨.shfl0⟩ u e := by
  fa_prep
  obtain ⟨recv, ok, rfl, rfl⟩ := shfl_event hpre hc Shard0.code_shfl_0 h.2.2.2.2.2 rfl hf
  cases recv
  case bits wd v =>
    by_cases hv : wd = 32 ∧ v = BitVec.ofNat 64 L.sharedBase
    · obtain ⟨rfl, rfl⟩ := hv
      refine step_inl (d' := ⟨.shfl1⟩) (by simp [next])
        (inv_of (by simp) (by simp) (by simp) (by simp)) ?_
      fa_over h
      apply run_lands path_shfl_0_to_shfl_1_ok
      dsimp only [path_shfl_0_to_shfl_1, path_entry_1]
      fa_land [hpre.block, warpOf, Nat.shiftRight_eq_div_pow]
    · exact .inl (by simp [next, hv])
  all_goals exact .inl (by simp [next])

private theorem step_shfl1 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (h : AtD L g ⟨.shfl1⟩ t)
    (hc : kernel.code[Site.shfl1.pc]? = some ins)
    (hf : Fires Site.shfl1.pc (eventTmpl asms L g t ins.op) e (some u)) :
    Step4 L g ⟨.shfl1⟩ u e := by
  obtain ⟨recv, ok, rfl, rfl⟩ := shfl_event hpre hc Shard0.code_shfl_1 h.2.2.2.2.2.2 rfl hf
  cases recv
  case bits wd v =>
    by_cases hv : wd = 32 ∧ v = BitVec.ofNat 64 (warpOf L g)
    · obtain ⟨rfl, rfl⟩ := hv
      refine step_inl (d' := ⟨.shfl2⟩) (by simp [next])
        (inv_of (by simp) (by simp) (by simp) (by simp)) ?_
      fa_over h
      apply run_lands Step.checkCodeTable_nil
      exact ⟨_, rfl, by fa_atd []⟩
    · exact .inl (by simp [next, hv])
  all_goals exact .inl (by simp [next])

private theorem step_shfl2 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (h : AtD L g ⟨.shfl2⟩ t)
    (hc : kernel.code[Site.shfl2.pc]? = some ins)
    (hf : Fires Site.shfl2.pc (eventTmpl asms L g t ins.op) e (some u)) :
    Step4 L g ⟨.shfl2⟩ u e := by
  fa_prep
  obtain ⟨recv, ok, rfl, rfl⟩ := shfl_event hpre hc Shard0.code_shfl_2 h.2.2.2.2.2.2 rfl hf
  cases recv
  case bits wd v =>
    by_cases hv : wd = 32 ∧ v = BitVec.ofNat 64 (warpOf L g)
    · obtain ⟨rfl, rfl⟩ := hv
      fa_over h
      by_cases hw0 : warpOf L g = 0
      · refine step_inl (d' := ⟨.fence0⟩) (by simp [next, hw0])
          (inv_of (by simp) (by simp) (by simp) (by simp)) ?_
        apply run_lands (appT path_shfl_2_branch_ok (appT path_entry_3_ok
          (appT path_entry_branch_ok path_mbarInit_0_to_fence_0_ok)))
        dsimp only [path_shfl_2_branch, path_entry_2, path_entry_3, path_entry_branch, path_entry_4,
          path_mbarInit_0_to_fence_0, path_entry_7, List.cons_append, List.nil_append]
        fa_land [hw0]
      have hz0 : ¬ ((warpOf L g : Int) = 0) := by omega
      by_cases h12 : warpOf L g = 12
      · refine step_inl (d' := ⟨.elect12⟩) (by simp [next, h12])
          ⟨fun h => (by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h), fun _ => h12⟩ ?_
        apply run_lands (appT path_shfl_2_branch_ok path_entry_branch_ok)
        dsimp only [path_shfl_2_branch, path_entry_2, path_entry_branch, path_entry_4,
          List.cons_append, List.nil_append]
        fa_land [hw0, hz0, h12]
      · have hz12 : ¬ ((warpOf L g : Int) = 12) := by omega
        refine step_inl (d' := ⟨.fence0⟩) (by simp [next, h12])
          (inv_of (by simp) (by simp) (by simp) (by simp)) ?_
        apply run_lands (appT path_shfl_2_branch_ok (appT path_entry_branch_ok
          path_mbarInit_0_to_fence_0_ok))
        dsimp only [path_shfl_2_branch, path_entry_2, path_entry_branch, path_entry_4,
          path_mbarInit_0_to_fence_0, path_entry_7, List.cons_append, List.nil_append]
        fa_land [hw0, h12, hz0, hz12]
    · exact .inl (by simp [next, hv])
  all_goals exact .inl (by simp [next])

private theorem step_elect12 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hi : Inv L g ⟨.elect12⟩)
    (h : AtD L g ⟨.elect12⟩ t) (hc : kernel.code[Site.elect12.pc]? = some ins)
    (hf : Fires Site.elect12.pc (eventTmpl asms L g t ins.op) e (some u)) :
    Step4 L g ⟨.elect12⟩ u e := by
  fa_prep
  have hw12 := hi.warp12 (.inl rfl)
  obtain ⟨inst, ld, rfl, rfl⟩ := elect_event hc Shard0.code_elect_0 hf
  fa_over h
  by_cases hl : laneOf L g = ld
  · have hb : (laneOf L g == ld) = true := beq_iff_eq.mpr hl
    refine step_inl (d' := ⟨.init320⟩) (by simp [next, hl])
      ⟨fun h => (by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h), fun _ => hw12⟩ ?_
    apply run_lands (appT path_elect_0_branch_ok path_elect_0_fall_to_mbarInit_0_ok)
    dsimp only [path_elect_0_branch, path_entry_5, path_elect_0_fall_to_mbarInit_0, path_entry_6,
      List.cons_append, List.nil_append]
    fa_land [hb]
  · have hb : (laneOf L g == ld) = false := beq_eq_false_iff_ne.mpr hl
    refine step_inl (d' := ⟨.fence0⟩) (by simp [next, hl])
      (inv_of (by simp) (by simp) (by simp) (by simp)) ?_
    apply run_lands (appT path_elect_0_branch_ok path_mbarInit_0_to_fence_0_ok)
    dsimp only [path_elect_0_branch, path_entry_5, path_mbarInit_0_to_fence_0, path_entry_7,
      List.cons_append, List.nil_append]
    have hz0 : ¬ ((warpOf L g : Int) = 0) := by omega
    fa_land [hb, hw12]

private theorem step_init320 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hi : Inv L g ⟨.init320⟩)
    (h : AtD L g ⟨.init320⟩ t) (hc : kernel.code[Site.init320.pc]? = some ins)
    (hf : Fires Site.init320.pc (eventTmpl asms L g t ins.op) e (some u)) :
    Step4 L g ⟨.init320⟩ u e := by
  fa_prep
  have hw12 := hi.warp12 (.inr rfl)
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_0)
  obtain rfl := init_cont hf
  fa_over h
  refine step_inl (d' := ⟨.fence0⟩) (by simp [next])
    (inv_of (by simp) (by simp) (by simp) (by simp)) ?_
  apply run_lands path_mbarInit_0_to_fence_0_ok
  dsimp only [path_mbarInit_0_to_fence_0, path_entry_7]
  fa_land [hw12]

private theorem step_fence0 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (h : AtD L g ⟨.fence0⟩ t) (hc : kernel.code[Site.fence0.pc]? = some ins)
    (hf : Fires Site.fence0.pc (eventTmpl asms L g t ins.op) e (some u)) :
    Step4 L g ⟨.fence0⟩ u e := by
  fa_prep
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_fence_0)
  obtain rfl := advance_cont (.inl rfl) hf
  fa_over h
  by_cases hw0 : warpOf L g = 0
  · refine step_inl (d' := ⟨.elect 0⟩) (by simp [next, hw0])
      (inv0 hw0 (by simp) (by simp)) ?_
    apply run_lands path_fence_0_branch_ok
    dsimp only [path_fence_0_branch, path_entry_8]
    fa_land [hw0]
  · refine step_inl (d' := ⟨.shfl3⟩) (by simp [next, hw0])
      (inv_of (by simp) (by simp) (by simp) (by simp)) ?_
    apply run_lands (appT path_fence_0_branch_ok (appT path_mbarInit_2_branch_ok
      path_mbarInit_4_to_shfl_3_ok))
    dsimp only [path_fence_0_branch, path_entry_8, path_mbarInit_2_branch, path_entry_11,
      path_mbarInit_4_to_shfl_3, path_entry_14, List.cons_append, List.nil_append]
    have hz0 : ¬ ((warpOf L g : Int) = 0) := by omega
    fa_land [hw0, hz0, PTX.V5.Arith.sreg_clusterCtarank hpre.oneDimLaunch.1, rankOf,
      Launch.oneDim_rankOfCta hpre.oneDimLaunch.1, hpre.cluster]

private theorem rank_cases {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    (g : Nat) : rankOf L g = 0 ∨ rankOf L g = 1 := by
  rw [rankOf_eq hpre]
  omega

/-! ### The join blocks

Between warp 0's election groups every warp runs a short block (the next barrier address, the
test `warp ≠ 0`, its branch): warp 0 falls through to its next election, the others jump to the
next block. `Join pc k` is a thread at such a block with the registers of stage `k`. -/

/-- A thread at `pc` with the registers of stage `k`. -/
def Join (L : Launch) (g : Nat) (pc k : Nat) (t : TState) : Prop :=
  t.pc = pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Stage L g k t

private theorem join_over {L : Launch} {g pc k : Nat} {t : TState} (h : Join L g pc k t) :
    t = ⟨pc, toRegsOver (stageL L g k) t.regs, t.cf, 0, [], none⟩ := by
  obtain ⟨hpc, hs, ha, hf, hr⟩ := h
  rw [toRegsOver_eq_of_holds ((stage_iff k).1 hr)]
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hs ha hf
  subst hpc hs ha hf
  rfl

/-- Rewrite a thread at a join block to its overlay. -/
macro "fa_join" h:ident : tactic => `(tactic| (
  rw [join_over $h]
  simp only [stageL, rankedL, commonL, paramsL, List.cons_append, List.nil_append,
    List.append_assoc]))

/-- The outcome of a join block: warp 0 reaches `pc0` and the other warps `pc1`, at stage `k`. -/
abbrev JoinTo (L : Launch) (g : Nat) (t : TState) (pc0 pc1 k : Nat) : Prop :=
  (warpOf L g = 0 →
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ Join L g pc0 k t') ∧
  (warpOf L g ≠ 0 →
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ Join L g pc1 k t')

set_option hygiene false in
/-- Prove a `JoinTo` over one certified block. -/
macro "fa_joinTo" h:ident pok:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]"
    "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  fa_prep
  fa_join $h
  constructor
  · intro hw0
    apply run_lands $pok
    dsimp only [$ds,*]
    fa_land [Join, hw0, $ts,*]
  · intro hw0
    have hz0 : ¬ ((warpOf L g : Int) = 0) := by omega
    apply run_lands $pok
    dsimp only [$ds,*]
    fa_land [Join, hw0, hz0, $ts,*]))

private theorem join_85 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 85 3 t) : JoinTo L g t 88 104 4 := by
  fa_joinTo h path_mbarInit_10_branch_ok [path_mbarInit_10_branch, path_entry_18] []

private theorem join_52 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 52 1 t) : JoinTo L g t 55 61 2 := by
  fa_joinTo h path_mbarInit_2_branch_ok [path_mbarInit_2_branch, path_entry_11] []

private theorem join_104 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 104 4 t) : JoinTo L g t 107 113 5 := by
  fa_joinTo h path_mbarInit_18_branch_ok [path_mbarInit_18_branch, path_entry_23] []

private theorem join_129 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 129 6 t) : JoinTo L g t 132 144 7 := by
  fa_joinTo h path_mbarInit_22_branch_ok [path_mbarInit_22_branch, path_entry_29] []

private theorem join_144 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 144 7 t) : JoinTo L g t 146 158 7 := by
  fa_joinTo h path_mbarInit_26_branch_ok [path_mbarInit_26_branch, path_entry_34] []

private theorem join_158 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 158 7 t) : JoinTo L g t 162 174 8 := by
  fa_joinTo h path_mbarInit_30_branch_ok [path_mbarInit_30_branch, path_entry_39] []

private theorem join_174 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 174 8 t) : JoinTo L g t 177 183 9 := by
  fa_joinTo h path_mbarInit_34_branch_ok [path_mbarInit_34_branch, path_entry_44] []

private theorem join_113_w0 {P : Params} {L : Launch} {mem0 : Mem0} {g r : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 113 5 t) (hr : rankOf L g = r) (hr2 : r = 0 ∨ r = 1)
    (hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ Join L g 123 6 t' := by
  fa_prep
  fa_join h
  apply run_lands path_mbarInit_20_branch_ok
  dsimp only [path_mbarInit_20_branch, path_entry_26]
  rcases hr2 with rfl | rfl <;> fa_land [Join, hw0, hr]

private theorem join_113_w {P : Params} {L : Launch} {mem0 : Mem0} {g r : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 113 5 t) (hr : rankOf L g = r) (hr2 : r = 0 ∨ r = 1)
    (hw0 : warpOf L g ≠ 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ Join L g 129 6 t' := by
  fa_prep
  fa_join h
  have hz0 : ¬ ((warpOf L g : Int) = 0) := by omega
  apply run_lands path_mbarInit_20_branch_ok
  dsimp only [path_mbarInit_20_branch, path_entry_26]
  rcases hr2 with rfl | rfl <;> fa_land [Join, hw0, hz0, hr]

private theorem join_113 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 113 5 t) : JoinTo L g t 123 129 6 :=
  ⟨join_113_w0 hpre h rfl (rank_cases hpre g), join_113_w hpre h rfl (rank_cases hpre g)⟩

private theorem shfl3_w0 {P : Params} {L : Launch} {mem0 : Mem0} {g r : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.shfl3⟩ t) (hr : rankOf L g = r) (hr2 : r = 0 ∨ r = 1)
    (hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg t rRank (.bits 32 (BitVec.ofNat 64 (rankOf L g))))) t' ∧
      Join L g 75 3 t' := by
  fa_prep
  fa_over h
  apply run_lands path_shfl_3_branch_ok
  dsimp only [path_shfl_3_branch, path_entry_15]
  rcases hr2 with rfl | rfl <;> fa_land [Join, hw0, hr]

private theorem shfl3_w {P : Params} {L : Launch} {mem0 : Mem0} {g r : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.shfl3⟩ t) (hr : rankOf L g = r) (hr2 : r = 0 ∨ r = 1)
    (hw0 : warpOf L g ≠ 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg t rRank (.bits 32 (BitVec.ofNat 64 (rankOf L g))))) t' ∧
      Join L g 85 3 t' := by
  fa_prep
  fa_over h
  have hz0 : ¬ ((warpOf L g : Int) = 0) := by omega
  apply run_lands path_shfl_3_branch_ok
  dsimp only [path_shfl_3_branch, path_entry_15]
  rcases hr2 with rfl | rfl <;> fa_land [Join, hw0, hz0, hr]

/-- The warps other than warp 0 pass every election group to the second fence. -/
private theorem join_rest {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 85 3 t) (hw0 : warpOf L g ≠ 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ Join L g 183 9 t' := by
  obtain ⟨t1, r1, h1⟩ := (join_85 hpre h).2 hw0
  obtain ⟨t2, r2, h2⟩ := (join_104 hpre h1).2 hw0
  obtain ⟨t3, r3, h3⟩ := (join_113 hpre h2).2 hw0
  obtain ⟨t4, r4, h4⟩ := (join_129 hpre h3).2 hw0
  obtain ⟨t5, r5, h5⟩ := (join_144 hpre h4).2 hw0
  obtain ⟨t6, r6, h6⟩ := (join_158 hpre h5).2 hw0
  obtain ⟨t7, r7, h7⟩ := (join_174 hpre h6).2 hw0
  exact ⟨t7, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans r7))))), h7⟩

private theorem step_shfl3 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (h : AtD L g ⟨.shfl3⟩ t)
    (hc : kernel.code[Site.shfl3.pc]? = some ins)
    (hf : Fires Site.shfl3.pc (eventTmpl asms L g t ins.op) e (some u)) :
    Step4 L g ⟨.shfl3⟩ u e := by
  obtain ⟨recv, ok, rfl, rfl⟩ :=
    shfl_event hpre hc Shard0.code_shfl_3 h.2.2.2.2.2.2.2 rfl hf
  cases recv
  case bits wd v =>
    by_cases hv : wd = 32 ∧ v = BitVec.ofNat 64 (rankOf L g)
    · obtain ⟨rfl, rfl⟩ := hv
      by_cases hw0 : warpOf L g = 0
      · exact step_inl (d' := ⟨.elect 2⟩) (by simp [next, hw0]) (inv0 hw0 (by simp) (by simp))
          (shfl3_w0 hpre h rfl (rank_cases hpre g) hw0)
      · obtain ⟨t1, r1, h1⟩ := shfl3_w hpre h rfl (rank_cases hpre g) hw0
        obtain ⟨t2, r2, h2⟩ := join_rest hpre h1 hw0
        exact step_inl (d' := ⟨.fence1⟩) (by simp [next, hw0])
          (inv_of (by simp) (by simp) (by simp) (by simp)) ⟨t2, r1.trans r2, h2⟩
    · exact .inl (by simp [next, hv])
  all_goals exact .inl (by simp [next])


/-! ### Warp 0's elections and initializations

Election `e`'s leader runs to the first initialization of its group, the other lanes to the
site after the group (through a join block when there is one); an initialization continues at
the next of its group, or at the site after the group. -/

/-- A thread at an initialization of warp 0: at `pc`, with the registers of stage `k` and the
group's count `c` in `r`. -/
def InitAt (L : Launch) (g : Nat) (pc k r c : Nat) (t : TState) : Prop :=
  t.pc = pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Stage L g k t ∧
    t.regs r = some (b32 c)

private theorem atD_init {L : Launch} {g : Nat} {j : Fin 36} {pc k r c : Nat} {t : TState}
    (hpc : (Site.init j).pc = pc) (hk : electStage (groupOf j) = k)
    (hr : rInitCnt (groupOf j) = r) (hc : (FBar.ofInit j).count = c)
    (h : InitAt L g pc k r c t) : AtD L g ⟨.init j⟩ t := by
  subst hpc hk hr hc
  exact h

private theorem atD_elect {L : Launch} {g : Nat} {e : Fin 14} {pc k : Nat} {t : TState}
    (hpc : (Site.elect e).pc = pc) (hk : electStage e = k) (h : Join L g pc k t) :
    AtD L g ⟨.elect e⟩ t := by
  subst hpc hk
  exact h

/-- The stage registers depend on the register file only. -/
private theorem stage_regs {L : Launch} {g k : Nat} {t t' : TState} (hr : t'.regs = t.regs)
    (h : Stage L g k t) : Stage L g k t' :=
  (stage_iff k).2 (hr ▸ (stage_iff k).1 h)

/-- Warp 0 after its second group: the test before the rank broadcast. -/
private theorem join_61 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 61 2 t) (hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨.shfl3⟩ t' := by
  fa_prep
  fa_join h
  apply run_lands path_mbarInit_4_to_shfl_3_ok
  dsimp only [path_mbarInit_4_to_shfl_3, path_entry_14]
  fa_land [hw0, PTX.V5.Arith.sreg_clusterCtarank hpre.oneDimLaunch.1, rankOf,
    Launch.oneDim_rankOfCta hpre.oneDimLaunch.1, hpre.cluster]

private theorem afterGroup_ne :
    ∀ e : Fin 14, afterGroup e ≠ .elect12 ∧ afterGroup e ≠ .init320 := by
  intro e
  unfold afterGroup
  split_ifs <;> simp

private theorem initNext_ne :
    ∀ j : Fin 36, initNext j ≠ .elect12 ∧ initNext j ≠ .init320 := by
  intro j
  unfold initNext afterGroup
  split_ifs <;> simp

/-- An election of warp 0, from its two continuations. -/
private theorem elect_gen {L : Launch} {g : Nat} {e : Fin 14} {dst p : Nat} {t u : TState}
    {ev : Event} {ins : Instr} (hc : kernel.code[(Site.elect e).pc]? = some ins)
    (hcode : kernel.code[(Site.elect e).pc]? =
      some ⟨none, .warp ⟨.elect, none, [some dst, some p], [], some (.imm (-1))⟩⟩)
    (hf : Fires (Site.elect e).pc (eventTmpl asms L g t ins.op) ev (some u))
    (hw0 : warpOf L g = 0)
    (hlead : ∀ x, ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t dst x) p (.pred true))) t' ∧
      AtD L g ⟨.init (groupStart e)⟩ t')
    (hskip : ∀ x, ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t dst x) p (.pred false))) t' ∧ AtD L g ⟨afterGroup e⟩ t') :
    Step4 L g ⟨.elect e⟩ u ev := by
  have hn : ∀ m i l, next L g ⟨.elect e⟩ ⟨(Site.elect e).pc, .elect m i l⟩ =
      some (some (.inl ⟨if laneOf L g = l then .init (groupStart e) else afterGroup e⟩)) :=
    fun _ _ _ => rfl
  obtain ⟨inst, ld, rfl, rfl⟩ := elect_event hc hcode hf
  by_cases hl : laneOf L g = ld
  · rw [beq_iff_eq.mpr hl]
    exact step_inl (by simp only [hn, hl, ↓reduceIte]) (inv0 hw0 (by simp) (by simp)) (hlead _)
  · rw [beq_eq_false_iff_ne.mpr hl]
    exact step_inl (by rw [hn]; split <;> first | exact absurd ‹_› hl | rfl)
      (inv0 hw0 (afterGroup_ne e).1 (afterGroup_ne e).2)
      (hskip _)

private theorem after_0 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 52 1 t) (hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨.elect 1⟩ t' := by
  obtain ⟨t1, r1, h1⟩ := (join_52 hpre h).1 hw0
  exact ⟨t1, r1, atD_elect (by decide) (by decide) h1⟩
private theorem lead_0 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 0⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 683 x) 6 (.pred true))) t' ∧
      AtD L g ⟨.init (groupStart 0)⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 683 x) 6 (.pred true))) t' ∧
      InitAt L g 50 1 684 1 t' by
    obtain ⟨t', hr, ht⟩ := this
    exact ⟨t', hr, atD_init (by decide) (by decide) (by decide) (by decide) ht⟩
  fa_prep
  fa_over h
  apply run_lands (appT path_elect_1_branch_ok path_elect_1_fall_to_mbarInit_1_ok)
  dsimp only [path_elect_1_branch, path_entry_9, path_elect_1_fall_to_mbarInit_1,
    path_entry_10, List.cons_append, List.nil_append]
  fa_land [InitAt, hw0]

private theorem skip_0 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 0⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 683 x) 6 (.pred false))) t' ∧
      AtD L g ⟨afterGroup 0⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 683 x) 6 (.pred false))) t' ∧
      Join L g 52 1 t' by
    obtain ⟨t1, r1, h1⟩ := this
    obtain ⟨t2, r2, h2⟩ := after_0 hpre h1 hw0
    exact ⟨t2, r1.trans r2, h2⟩
  fa_prep
  fa_over h
  apply run_lands path_elect_1_branch_ok
  dsimp only [path_elect_1_branch, path_entry_9]
  fa_land [Join, hw0]
private theorem after_1 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 61 2 t) (hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨.shfl3⟩ t' := by
  exact join_61 hpre h hw0
private theorem lead_1 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 1⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 685 x) 9 (.pred true))) t' ∧
      AtD L g ⟨.init (groupStart 1)⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 685 x) 9 (.pred true))) t' ∧
      InitAt L g 59 2 686 1 t' by
    obtain ⟨t', hr, ht⟩ := this
    exact ⟨t', hr, atD_init (by decide) (by decide) (by decide) (by decide) ht⟩
  fa_prep
  fa_over h
  apply run_lands (appT path_elect_2_branch_ok path_elect_2_fall_to_mbarInit_3_ok)
  dsimp only [path_elect_2_branch, path_entry_12, path_elect_2_fall_to_mbarInit_3,
    path_entry_13, List.cons_append, List.nil_append]
  fa_land [InitAt, hw0]

private theorem skip_1 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 1⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 685 x) 9 (.pred false))) t' ∧
      AtD L g ⟨afterGroup 1⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 685 x) 9 (.pred false))) t' ∧
      Join L g 61 2 t' by
    obtain ⟨t1, r1, h1⟩ := this
    obtain ⟨t2, r2, h2⟩ := after_1 hpre h1 hw0
    exact ⟨t2, r1.trans r2, h2⟩
  fa_prep
  fa_over h
  apply run_lands path_elect_2_branch_ok
  dsimp only [path_elect_2_branch, path_entry_12]
  fa_land [Join, hw0]
private theorem after_2 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 85 3 t) (hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨.elect 3⟩ t' := by
  obtain ⟨t1, r1, h1⟩ := (join_85 hpre h).1 hw0
  exact ⟨t1, r1, atD_elect (by decide) (by decide) h1⟩
private theorem lead_2 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 2⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 697 x) 12 (.pred true))) t' ∧
      AtD L g ⟨.init (groupStart 2)⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 697 x) 12 (.pred true))) t' ∧
      InitAt L g 79 3 698 1 t' by
    obtain ⟨t', hr, ht⟩ := this
    exact ⟨t', hr, atD_init (by decide) (by decide) (by decide) (by decide) ht⟩
  fa_prep
  fa_over h
  apply run_lands (appT path_elect_3_branch_ok path_elect_3_fall_to_mbarInit_5_ok)
  dsimp only [path_elect_3_branch, path_entry_16, path_elect_3_fall_to_mbarInit_5,
    path_entry_17, List.cons_append, List.nil_append]
  fa_land [InitAt, hw0]

private theorem skip_2 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 2⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 697 x) 12 (.pred false))) t' ∧
      AtD L g ⟨afterGroup 2⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 697 x) 12 (.pred false))) t' ∧
      Join L g 85 3 t' by
    obtain ⟨t1, r1, h1⟩ := this
    obtain ⟨t2, r2, h2⟩ := after_2 hpre h1 hw0
    exact ⟨t2, r1.trans r2, h2⟩
  fa_prep
  fa_over h
  apply run_lands path_elect_3_branch_ok
  dsimp only [path_elect_3_branch, path_entry_16]
  fa_land [Join, hw0]
private theorem after_3 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (_hpre : Pre P L mem0) (h : Join L g 98 4 t) (_hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨.elect 4⟩ t' := by
  exact ⟨t, .refl, atD_elect (by decide) (by decide) h⟩
private theorem lead_3 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 3⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 699 x) 15 (.pred true))) t' ∧
      AtD L g ⟨.init (groupStart 3)⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 699 x) 15 (.pred true))) t' ∧
      InitAt L g 92 4 700 1 t' by
    obtain ⟨t', hr, ht⟩ := this
    exact ⟨t', hr, atD_init (by decide) (by decide) (by decide) (by decide) ht⟩
  fa_prep
  fa_over h
  apply run_lands (appT path_elect_4_branch_ok path_elect_4_fall_to_mbarInit_11_ok)
  dsimp only [path_elect_4_branch, path_entry_19, path_elect_4_fall_to_mbarInit_11,
    path_entry_20, List.cons_append, List.nil_append]
  fa_land [InitAt, hw0]

private theorem skip_3 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 3⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 699 x) 15 (.pred false))) t' ∧
      AtD L g ⟨afterGroup 3⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 699 x) 15 (.pred false))) t' ∧
      Join L g 98 4 t' by
    obtain ⟨t1, r1, h1⟩ := this
    obtain ⟨t2, r2, h2⟩ := after_3 hpre h1 hw0
    exact ⟨t2, r1.trans r2, h2⟩
  fa_prep
  fa_over h
  apply run_lands path_elect_4_branch_ok
  dsimp only [path_elect_4_branch, path_entry_19]
  fa_land [Join, hw0]
private theorem after_4 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 104 4 t) (hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨.elect 5⟩ t' := by
  obtain ⟨t1, r1, h1⟩ := (join_104 hpre h).1 hw0
  exact ⟨t1, r1, atD_elect (by decide) (by decide) h1⟩
private theorem lead_4 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 4⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 701 x) 17 (.pred true))) t' ∧
      AtD L g ⟨.init (groupStart 4)⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 701 x) 17 (.pred true))) t' ∧
      InitAt L g 102 4 702 1 t' by
    obtain ⟨t', hr, ht⟩ := this
    exact ⟨t', hr, atD_init (by decide) (by decide) (by decide) (by decide) ht⟩
  fa_prep
  fa_over h
  apply run_lands (appT path_elect_5_branch_ok path_elect_5_fall_to_mbarInit_17_ok)
  dsimp only [path_elect_5_branch, path_entry_21, path_elect_5_fall_to_mbarInit_17,
    path_entry_22, List.cons_append, List.nil_append]
  fa_land [InitAt, hw0]

private theorem skip_4 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 4⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 701 x) 17 (.pred false))) t' ∧
      AtD L g ⟨afterGroup 4⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 701 x) 17 (.pred false))) t' ∧
      Join L g 104 4 t' by
    obtain ⟨t1, r1, h1⟩ := this
    obtain ⟨t2, r2, h2⟩ := after_4 hpre h1 hw0
    exact ⟨t2, r1.trans r2, h2⟩
  fa_prep
  fa_over h
  apply run_lands path_elect_5_branch_ok
  dsimp only [path_elect_5_branch, path_entry_21]
  fa_land [Join, hw0]
private theorem after_5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 113 5 t) (hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨.elect 6⟩ t' := by
  obtain ⟨t1, r1, h1⟩ := (join_113 hpre h).1 hw0
  exact ⟨t1, r1, atD_elect (by decide) (by decide) h1⟩
private theorem lead_5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 5⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 703 x) 20 (.pred true))) t' ∧
      AtD L g ⟨.init (groupStart 5)⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 703 x) 20 (.pred true))) t' ∧
      InitAt L g 111 5 704 512 t' by
    obtain ⟨t', hr, ht⟩ := this
    exact ⟨t', hr, atD_init (by decide) (by decide) (by decide) (by decide) ht⟩
  fa_prep
  fa_over h
  apply run_lands (appT path_elect_6_branch_ok path_elect_6_fall_to_mbarInit_19_ok)
  dsimp only [path_elect_6_branch, path_entry_24, path_elect_6_fall_to_mbarInit_19,
    path_entry_25, List.cons_append, List.nil_append]
  fa_land [InitAt, hw0]

private theorem skip_5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 5⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 703 x) 20 (.pred false))) t' ∧
      AtD L g ⟨afterGroup 5⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 703 x) 20 (.pred false))) t' ∧
      Join L g 113 5 t' by
    obtain ⟨t1, r1, h1⟩ := this
    obtain ⟨t2, r2, h2⟩ := after_5 hpre h1 hw0
    exact ⟨t2, r1.trans r2, h2⟩
  fa_prep
  fa_over h
  apply run_lands path_elect_6_branch_ok
  dsimp only [path_elect_6_branch, path_entry_24]
  fa_land [Join, hw0]
private theorem after_6 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 129 6 t) (hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨.elect 7⟩ t' := by
  obtain ⟨t1, r1, h1⟩ := (join_129 hpre h).1 hw0
  exact ⟨t1, r1, atD_elect (by decide) (by decide) h1⟩
private theorem lead_6 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 6⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 708 x) 26 (.pred true))) t' ∧
      AtD L g ⟨.init (groupStart 6)⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 708 x) 26 (.pred true))) t' ∧
      InitAt L g 127 6 709 8 t' by
    obtain ⟨t', hr, ht⟩ := this
    exact ⟨t', hr, atD_init (by decide) (by decide) (by decide) (by decide) ht⟩
  fa_prep
  fa_over h
  apply run_lands (appT path_elect_7_branch_ok path_elect_7_fall_to_mbarInit_21_ok)
  dsimp only [path_elect_7_branch, path_entry_27, path_elect_7_fall_to_mbarInit_21,
    path_entry_28, List.cons_append, List.nil_append]
  fa_land [InitAt, hw0]

private theorem skip_6 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 6⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 708 x) 26 (.pred false))) t' ∧
      AtD L g ⟨afterGroup 6⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 708 x) 26 (.pred false))) t' ∧
      Join L g 129 6 t' by
    obtain ⟨t1, r1, h1⟩ := this
    obtain ⟨t2, r2, h2⟩ := after_6 hpre h1 hw0
    exact ⟨t2, r1.trans r2, h2⟩
  fa_prep
  fa_over h
  apply run_lands path_elect_7_branch_ok
  dsimp only [path_elect_7_branch, path_entry_27]
  fa_land [Join, hw0]
private theorem after_7 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (_hpre : Pre P L mem0) (h : Join L g 138 7 t) (_hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨.elect 8⟩ t' := by
  exact ⟨t, .refl, atD_elect (by decide) (by decide) h⟩
private theorem lead_7 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 7⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 710 x) 29 (.pred true))) t' ∧
      AtD L g ⟨.init (groupStart 7)⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 710 x) 29 (.pred true))) t' ∧
      InitAt L g 136 7 711 1 t' by
    obtain ⟨t', hr, ht⟩ := this
    exact ⟨t', hr, atD_init (by decide) (by decide) (by decide) (by decide) ht⟩
  fa_prep
  fa_over h
  apply run_lands (appT path_elect_8_branch_ok path_elect_8_fall_to_mbarInit_23_ok)
  dsimp only [path_elect_8_branch, path_entry_30, path_elect_8_fall_to_mbarInit_23,
    path_entry_31, List.cons_append, List.nil_append]
  fa_land [InitAt, hw0]

private theorem skip_7 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 7⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 710 x) 29 (.pred false))) t' ∧
      AtD L g ⟨afterGroup 7⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 710 x) 29 (.pred false))) t' ∧
      Join L g 138 7 t' by
    obtain ⟨t1, r1, h1⟩ := this
    obtain ⟨t2, r2, h2⟩ := after_7 hpre h1 hw0
    exact ⟨t2, r1.trans r2, h2⟩
  fa_prep
  fa_over h
  apply run_lands path_elect_8_branch_ok
  dsimp only [path_elect_8_branch, path_entry_30]
  fa_land [Join, hw0]
private theorem after_8 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 144 7 t) (hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨.elect 9⟩ t' := by
  obtain ⟨t1, r1, h1⟩ := (join_144 hpre h).1 hw0
  exact ⟨t1, r1, atD_elect (by decide) (by decide) h1⟩
private theorem lead_8 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 8⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 712 x) 31 (.pred true))) t' ∧
      AtD L g ⟨.init (groupStart 8)⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 712 x) 31 (.pred true))) t' ∧
      InitAt L g 142 7 713 1 t' by
    obtain ⟨t', hr, ht⟩ := this
    exact ⟨t', hr, atD_init (by decide) (by decide) (by decide) (by decide) ht⟩
  fa_prep
  fa_over h
  apply run_lands (appT path_elect_9_branch_ok path_elect_9_fall_to_mbarInit_25_ok)
  dsimp only [path_elect_9_branch, path_entry_32, path_elect_9_fall_to_mbarInit_25,
    path_entry_33, List.cons_append, List.nil_append]
  fa_land [InitAt, hw0]

private theorem skip_8 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 8⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 712 x) 31 (.pred false))) t' ∧
      AtD L g ⟨afterGroup 8⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 712 x) 31 (.pred false))) t' ∧
      Join L g 144 7 t' by
    obtain ⟨t1, r1, h1⟩ := this
    obtain ⟨t2, r2, h2⟩ := after_8 hpre h1 hw0
    exact ⟨t2, r1.trans r2, h2⟩
  fa_prep
  fa_over h
  apply run_lands path_elect_9_branch_ok
  dsimp only [path_elect_9_branch, path_entry_32]
  fa_land [Join, hw0]
private theorem after_9 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (_hpre : Pre P L mem0) (h : Join L g 152 7 t) (_hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨.elect 10⟩ t' := by
  exact ⟨t, .refl, atD_elect (by decide) (by decide) h⟩
private theorem lead_9 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 9⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 714 x) 34 (.pred true))) t' ∧
      AtD L g ⟨.init (groupStart 9)⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 714 x) 34 (.pred true))) t' ∧
      InitAt L g 150 7 715 256 t' by
    obtain ⟨t', hr, ht⟩ := this
    exact ⟨t', hr, atD_init (by decide) (by decide) (by decide) (by decide) ht⟩
  fa_prep
  fa_over h
  apply run_lands (appT path_elect_10_branch_ok path_elect_10_fall_to_mbarInit_27_ok)
  dsimp only [path_elect_10_branch, path_entry_35, path_elect_10_fall_to_mbarInit_27,
    path_entry_36, List.cons_append, List.nil_append]
  fa_land [InitAt, hw0]

private theorem skip_9 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 9⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 714 x) 34 (.pred false))) t' ∧
      AtD L g ⟨afterGroup 9⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 714 x) 34 (.pred false))) t' ∧
      Join L g 152 7 t' by
    obtain ⟨t1, r1, h1⟩ := this
    obtain ⟨t2, r2, h2⟩ := after_9 hpre h1 hw0
    exact ⟨t2, r1.trans r2, h2⟩
  fa_prep
  fa_over h
  apply run_lands path_elect_10_branch_ok
  dsimp only [path_elect_10_branch, path_entry_35]
  fa_land [Join, hw0]
private theorem after_10 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 158 7 t) (hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨.elect 11⟩ t' := by
  obtain ⟨t1, r1, h1⟩ := (join_158 hpre h).1 hw0
  exact ⟨t1, r1, atD_elect (by decide) (by decide) h1⟩
private theorem lead_10 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 10⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 716 x) 36 (.pred true))) t' ∧
      AtD L g ⟨.init (groupStart 10)⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 716 x) 36 (.pred true))) t' ∧
      InitAt L g 156 7 717 128 t' by
    obtain ⟨t', hr, ht⟩ := this
    exact ⟨t', hr, atD_init (by decide) (by decide) (by decide) (by decide) ht⟩
  fa_prep
  fa_over h
  apply run_lands (appT path_elect_11_branch_ok path_elect_11_fall_to_mbarInit_29_ok)
  dsimp only [path_elect_11_branch, path_entry_37, path_elect_11_fall_to_mbarInit_29,
    path_entry_38, List.cons_append, List.nil_append]
  fa_land [InitAt, hw0]

private theorem skip_10 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 10⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 716 x) 36 (.pred false))) t' ∧
      AtD L g ⟨afterGroup 10⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 716 x) 36 (.pred false))) t' ∧
      Join L g 158 7 t' by
    obtain ⟨t1, r1, h1⟩ := this
    obtain ⟨t2, r2, h2⟩ := after_10 hpre h1 hw0
    exact ⟨t2, r1.trans r2, h2⟩
  fa_prep
  fa_over h
  apply run_lands path_elect_11_branch_ok
  dsimp only [path_elect_11_branch, path_entry_37]
  fa_land [Join, hw0]
private theorem after_11 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (_hpre : Pre P L mem0) (h : Join L g 168 8 t) (_hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨.elect 12⟩ t' := by
  exact ⟨t, .refl, atD_elect (by decide) (by decide) h⟩
private theorem lead_11 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 11⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 718 x) 39 (.pred true))) t' ∧
      AtD L g ⟨.init (groupStart 11)⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 718 x) 39 (.pred true))) t' ∧
      InitAt L g 166 8 719 128 t' by
    obtain ⟨t', hr, ht⟩ := this
    exact ⟨t', hr, atD_init (by decide) (by decide) (by decide) (by decide) ht⟩
  fa_prep
  fa_over h
  apply run_lands (appT path_elect_12_branch_ok path_elect_12_fall_to_mbarInit_31_ok)
  dsimp only [path_elect_12_branch, path_entry_40, path_elect_12_fall_to_mbarInit_31,
    path_entry_41, List.cons_append, List.nil_append]
  fa_land [InitAt, hw0]

private theorem skip_11 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 11⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 718 x) 39 (.pred false))) t' ∧
      AtD L g ⟨afterGroup 11⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 718 x) 39 (.pred false))) t' ∧
      Join L g 168 8 t' by
    obtain ⟨t1, r1, h1⟩ := this
    obtain ⟨t2, r2, h2⟩ := after_11 hpre h1 hw0
    exact ⟨t2, r1.trans r2, h2⟩
  fa_prep
  fa_over h
  apply run_lands path_elect_12_branch_ok
  dsimp only [path_elect_12_branch, path_entry_40]
  fa_land [Join, hw0]
private theorem after_12 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : Join L g 174 8 t) (hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨.elect 13⟩ t' := by
  obtain ⟨t1, r1, h1⟩ := (join_174 hpre h).1 hw0
  exact ⟨t1, r1, atD_elect (by decide) (by decide) h1⟩
private theorem lead_12 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 12⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 720 x) 41 (.pred true))) t' ∧
      AtD L g ⟨.init (groupStart 12)⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 720 x) 41 (.pred true))) t' ∧
      InitAt L g 172 8 721 128 t' by
    obtain ⟨t', hr, ht⟩ := this
    exact ⟨t', hr, atD_init (by decide) (by decide) (by decide) (by decide) ht⟩
  fa_prep
  fa_over h
  apply run_lands (appT path_elect_13_branch_ok path_elect_13_fall_to_mbarInit_33_ok)
  dsimp only [path_elect_13_branch, path_entry_42, path_elect_13_fall_to_mbarInit_33,
    path_entry_43, List.cons_append, List.nil_append]
  fa_land [InitAt, hw0]

private theorem skip_12 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 12⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 720 x) 41 (.pred false))) t' ∧
      AtD L g ⟨afterGroup 12⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 720 x) 41 (.pred false))) t' ∧
      Join L g 174 8 t' by
    obtain ⟨t1, r1, h1⟩ := this
    obtain ⟨t2, r2, h2⟩ := after_12 hpre h1 hw0
    exact ⟨t2, r1.trans r2, h2⟩
  fa_prep
  fa_over h
  apply run_lands path_elect_13_branch_ok
  dsimp only [path_elect_13_branch, path_entry_42]
  fa_land [Join, hw0]
private theorem after_13 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (_hpre : Pre P L mem0) (h : Join L g 183 9 t) (_hw0 : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨.fence1⟩ t' := by
  exact ⟨t, .refl, h⟩
private theorem lead_13 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 13⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 722 x) 44 (.pred true))) t' ∧
      AtD L g ⟨.init (groupStart 13)⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 722 x) 44 (.pred true))) t' ∧
      InitAt L g 181 9 723 32 t' by
    obtain ⟨t', hr, ht⟩ := this
    exact ⟨t', hr, atD_init (by decide) (by decide) (by decide) (by decide) ht⟩
  fa_prep
  fa_over h
  apply run_lands (appT path_elect_14_branch_ok path_elect_14_fall_to_mbarInit_35_ok)
  dsimp only [path_elect_14_branch, path_entry_45, path_elect_14_fall_to_mbarInit_35,
    path_entry_46, List.cons_append, List.nil_append]
  fa_land [InitAt, hw0]

private theorem skip_13 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.elect 13⟩ t) (hw0 : warpOf L g = 0) (x : Value) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 722 x) 44 (.pred false))) t' ∧
      AtD L g ⟨afterGroup 13⟩ t' := by
  suffices ∃ t', Relation.ReflTransGen (Tau kernel asms L g)
      (PTX.next (setReg (setReg t 722 x) 44 (.pred false))) t' ∧
      Join L g 183 9 t' by
    obtain ⟨t1, r1, h1⟩ := this
    obtain ⟨t2, r2, h2⟩ := after_13 hpre h1 hw0
    exact ⟨t2, r1.trans r2, h2⟩
  fa_prep
  fa_over h
  apply run_lands path_elect_14_branch_ok
  dsimp only [path_elect_14_branch, path_entry_45]
  fa_land [Join, hw0]
/-- The site after warp 0's group `e`, where its last initialization continues. -/
private def afterPc (e : Fin 14) : Nat :=
  [52, 61, 85, 98, 104, 113, 129, 138, 144, 152, 158, 168, 174, 183].getD e.val 0

private theorem after {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (e : Fin 14) (hw0 : warpOf L g = 0)
    (h : Join L g (afterPc e) (electStage e) t) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) t t' ∧ AtD L g ⟨afterGroup e⟩ t' := by
  obtain ⟨k, hk⟩ := e
  match k, hk with
  | 0, _ => exact after_0 hpre h hw0
  | 1, _ => exact after_1 hpre h hw0
  | 2, _ => exact after_2 hpre h hw0
  | 3, _ => exact after_3 hpre h hw0
  | 4, _ => exact after_4 hpre h hw0
  | 5, _ => exact after_5 hpre h hw0
  | 6, _ => exact after_6 hpre h hw0
  | 7, _ => exact after_7 hpre h hw0
  | 8, _ => exact after_8 hpre h hw0
  | 9, _ => exact after_9 hpre h hw0
  | 10, _ => exact after_10 hpre h hw0
  | 11, _ => exact after_11 hpre h hw0
  | 12, _ => exact after_12 hpre h hw0
  | 13, _ => exact after_13 hpre h hw0
  | k + 14, hk => omega

/-- Warp 0's election `e`. -/
private theorem step_elect {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState}
    {ev : Event} {ins : Instr} (hpre : Pre P L mem0) (e : Fin 14) (hi : Inv L g ⟨.elect e⟩)
    (h : AtD L g ⟨.elect e⟩ t) (hc : kernel.code[(Site.elect e).pc]? = some ins)
    (hf : Fires (Site.elect e).pc (eventTmpl asms L g t ins.op) ev (some u)) :
    Step4 L g ⟨.elect e⟩ u ev := by
  have hw0 := hi.warp0 (.inl ⟨e, rfl⟩)
  obtain ⟨k, hk⟩ := e
  match k, hk with
  | 0, _ => exact elect_gen hc Shard0.code_elect_1 hf hw0 (lead_0 hpre h hw0)
              (skip_0 hpre h hw0)
  | 1, _ => exact elect_gen hc Shard0.code_elect_2 hf hw0 (lead_1 hpre h hw0)
              (skip_1 hpre h hw0)
  | 2, _ => exact elect_gen hc Shard0.code_elect_3 hf hw0 (lead_2 hpre h hw0)
              (skip_2 hpre h hw0)
  | 3, _ => exact elect_gen hc Shard0.code_elect_4 hf hw0 (lead_3 hpre h hw0)
              (skip_3 hpre h hw0)
  | 4, _ => exact elect_gen hc Shard0.code_elect_5 hf hw0 (lead_4 hpre h hw0)
              (skip_4 hpre h hw0)
  | 5, _ => exact elect_gen hc Shard0.code_elect_6 hf hw0 (lead_5 hpre h hw0)
              (skip_5 hpre h hw0)
  | 6, _ => exact elect_gen hc Shard0.code_elect_7 hf hw0 (lead_6 hpre h hw0)
              (skip_6 hpre h hw0)
  | 7, _ => exact elect_gen hc Shard0.code_elect_8 hf hw0 (lead_7 hpre h hw0)
              (skip_7 hpre h hw0)
  | 8, _ => exact elect_gen hc Shard0.code_elect_9 hf hw0 (lead_8 hpre h hw0)
              (skip_8 hpre h hw0)
  | 9, _ => exact elect_gen hc Shard0.code_elect_10 hf hw0 (lead_9 hpre h hw0)
              (skip_9 hpre h hw0)
  | 10, _ => exact elect_gen hc Shard0.code_elect_11 hf hw0 (lead_10 hpre h hw0)
              (skip_10 hpre h hw0)
  | 11, _ => exact elect_gen hc Shard0.code_elect_12 hf hw0 (lead_11 hpre h hw0)
              (skip_11 hpre h hw0)
  | 12, _ => exact elect_gen hc Shard0.code_elect_13 hf hw0 (lead_12 hpre h hw0)
              (skip_12 hpre h hw0)
  | 13, _ => exact elect_gen hc Shard0.code_elect_14 hf hw0 (lead_13 hpre h hw0)
              (skip_13 hpre h hw0)
  | k + 14, hk => omega

private def isInitOp : Op → Bool
  | .mbarInit .. => true
  | _ => false

private theorem init_ops : ∀ j : Fin 36, (kernel.code[(Site.init j).pc]?).map
    (fun ins => decide (ins.guard = none) && isInitOp ins.op) = some true := by
  decide +kernel

private theorem code_init (j : Fin 36) :
    ∃ r off c, kernel.code[(Site.init j).pc]? = some ⟨none, .mbarInit r off c⟩ := by
  have h := init_ops j
  cases hc : kernel.code[(Site.init j).pc]? with
  | none => rw [hc] at h; cases h
  | some ins =>
    rw [hc] at h
    obtain ⟨gd, op⟩ := ins
    simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h2⟩ := h
    cases op <;> simp [isInitOp] at h2
    exact ⟨_, _, _, rfl⟩

/-- The condition of `initNext`: initialization `j` is not its group's last. -/
private abbrev InGroup (j : Fin 36) : Prop :=
  j.val + 1 < 36 ∧ j.val + 1 < (groupStart (groupOf j)).val + groupSize (groupOf j)

private theorem init_last : ∀ j : Fin 36, ¬ InGroup j →
    (Site.init j).pc + 1 = afterPc (groupOf j) := by
  decide +kernel

private theorem init_mid : ∀ j : Fin 36, ∀ h : InGroup j,
    (Site.init ⟨j.val + 1, h.1⟩).pc = (Site.init j).pc + 1 ∧
      groupOf ⟨j.val + 1, h.1⟩ = groupOf j ∧
      (FBar.ofInit ⟨j.val + 1, h.1⟩).count = (FBar.ofInit j).count := by
  decide +kernel

/-- Warp 0's initialization `j`. -/
private theorem step_init {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (j : Fin 36) (hi : Inv L g ⟨.init j⟩)
    (h : AtD L g ⟨.init j⟩ t) (hc : kernel.code[(Site.init j).pc]? = some ins)
    (hf : Fires (Site.init j).pc (eventTmpl asms L g t ins.op) e (some u)) :
    Step4 L g ⟨.init j⟩ u e := by
  have hw0 := hi.warp0 (.inr ⟨j, rfl⟩)
  obtain ⟨r, off, c, hc'⟩ := code_init j
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  obtain rfl := init_cont hf
  refine step_inl (d' := ⟨initNext j⟩) (by simp [next])
    (inv0 hw0 (initNext_ne j).1 (initNext_ne j).2) ?_
  obtain ⟨hpc, hs, ha, hfl, hst, hcnt⟩ := h
  by_cases hin : InGroup j
  · obtain ⟨hp, hgj, hcj⟩ := init_mid j hin
    rw [show initNext j = .init ⟨j.val + 1, hin.1⟩ from
      (dite_eq_left_of_eq_true (eq_true hin)).trans rfl]
    refine ⟨_, .refl, by simp [PTX.next, hpc, hp], hs, ha, hfl, ?_⟩
    simp only [Regs, hgj, hcj]
    exact ⟨stage_regs rfl hst, hcnt⟩
  · rw [show initNext j = afterGroup (groupOf j) from
      (dite_eq_right_of_eq_false (eq_false hin)).trans rfl]
    exact after hpre (groupOf j) hw0
      ⟨by simp [PTX.next, hpc, init_last j hin], hs, ha, hfl, stage_regs rfl hst⟩


/-! ### The second fence, the cluster barrier and the dispatch -/

private theorem step_fence1 {L : Launch} {g : Nat} {t u : TState} {e : Event} {ins : Instr}
    (h : AtD L g ⟨.fence1⟩ t) (hc : kernel.code[Site.fence1.pc]? = some ins)
    (hf : Fires Site.fence1.pc (eventTmpl asms L g t ins.op) e (some u)) :
    Step4 L g ⟨.fence1⟩ u e := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_fence_1)
  obtain rfl := advance_cont (.inl rfl) hf
  obtain ⟨hpc, hs, ha, hfl, hr⟩ := h
  exact step_inl (d' := ⟨.clArrive⟩) (by simp [next])
    (inv_of (by simp) (by simp) (by simp) (by simp))
    ⟨_, .refl, by simp [PTX.next, hpc]; rfl, hs, ha, hfl, stage_regs (k := 9) rfl hr⟩

private theorem step_clArrive {L : Launch} {g : Nat} {t u : TState} {e : Event} {ins : Instr}
    (h : AtD L g ⟨.clArrive⟩ t) (hc : kernel.code[Site.clArrive.pc]? = some ins)
    (hf : Fires Site.clArrive.pc (eventTmpl asms L g t ins.op) e (some u)) :
    Step4 L g ⟨.clArrive⟩ u e := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_bar_0)
  obtain rfl := advance_cont (.inr ⟨_, rfl⟩) hf
  obtain ⟨hpc, hs, ha, hfl, hr⟩ := h
  exact step_inl (d' := ⟨.clWait⟩) (by simp [next])
    (inv_of (by simp) (by simp) (by simp) (by simp))
    ⟨_, .refl, by simp [PTX.next, hpc]; rfl, hs, ha, hfl, stage_regs (k := 9) rfl hr⟩

/-- A thread at a role's entry with the prologue's registers and the item count in `r`. -/
def RoleAt (L : Launch) (g : Nat) (pc r : Nat) (t : TState) : Prop :=
  t.pc = pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Stage L g 9 t ∧
    t.regs rCluster = some (b32 (clusterOf L g)) ∧ t.regs r = some (b32 (totOf L))

private theorem base_of {L : Launch} {g : Nat} {t : TState} (hst : Stage L g 9 t)
    (hcl : t.regs rCluster = some (b32 (clusterOf L g))) :
    Base L g (warpOf L g) (rankOf L g) t := by
  obtain ⟨⟨⟨hp, hsm, hw, hpar, h320⟩, h16, hrk, hmask⟩, h128, h160, hlead, h192, h256,
    h240, h272⟩ := hst
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hp
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hsm, hw, hpar, hrk, hmask, hlead,
    hcl, h16, h128, h160, h192, h240, h256, h272, h320⟩

private theorem entry_of {L : Launch} {g pc r : Nat} {k : RoleKind} {t : TState}
    (hpc : k.entry = pc) (hr : k.totReg = some r) (h : RoleAt L g pc r t) : Entry L g k t := by
  obtain ⟨hp, hs, ha, hf, hst, hcl, htot⟩ := h
  refine ⟨hpc ▸ hp, hs, ha, hf, base_of hst hcl, fun r' hr' => ?_⟩
  rw [hr, Option.some.injEq] at hr'
  exact hr' ▸ htot

/-- A thread at the idle warp's entry with the prologue's registers. -/
def IdleAt (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.pc = RoleKind.idle.entry ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Stage L g 9 t ∧
    t.regs rCluster = some (b32 (clusterOf L g))

private theorem entry_idle {L : Launch} {g : Nat} {t : TState} (h : IdleAt L g t) :
    Entry L g .idle t := by
  obtain ⟨hp, hs, ha, hf, hst, hcl⟩ := h
  exact ⟨hp, hs, ha, hf, base_of hst hcl, fun _ h => by cases h⟩

private theorem mod_cluster {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    (hpre : Pre P L mem0) (hg : g < L.threads) :
    L.clusterOfCta (g / L.block) % 4294967296 = L.clusterOfCta (g / L.block) := by
  have hcl := clusterOf_lt hpre hg
  have hcs := clusters_le hpre
  simp only [clusterOf, ctaOf] at hcl
  exact Nat.mod_eq_of_lt (by omega)

set_option hygiene false in
/-- Run the dispatch from the cluster wait. -/
macro "fa_disp" pok:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  fa_prep
  have hcm := mod_cluster hpre hg
  have htl := totOf_lt hpre
  have hpt := params_tot hpre
  lit_param hpt
  fa_over h
  apply run_lands $pok
  dsimp only [$ds,*, List.cons_append, List.nil_append]
  fa_land [RoleAt, IdleAt, hw, sreg_cluster hpre, hcm, hpt, clusterOf, ctaOf]))

/-- The dispatch's paths: to the loader (`193`), past it (`189`), to the MMA warp (`538`), to
the store warp (`1127`), to the softmax and correction warps (`1203`, `3750`). -/
private abbrev pBar := appT path_bar_1_branch_ok path_entry_48_ok
private abbrev pMma := appT Paths1.path_entry_139_ok Paths1.path_entry_140_ok
private abbrev pStore := appT Paths1.path_entry_139_ok
  (appT Paths2.path_entry_256_ok Paths2.path_entry_257_ok)
private abbrev pSoft := appT Paths1.path_entry_139_ok (appT Paths2.path_entry_256_ok
  (appT Paths2.path_entry_270_ok Paths2.path_entry_271_ok))
private abbrev pCorr := appT Paths1.path_entry_139_ok (appT Paths2.path_entry_256_ok
  (appT Paths2.path_entry_270_ok (appT Paths7.path_entry_319_ok Paths7.path_entry_320_ok)))

private theorem disp_loader {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 14) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.loader.entry 3903 t' := by
  fa_disp (appT path_bar_1_branch_ok path_entry_50_ok) [path_bar_1_branch, path_entry_47,
    path_entry_50]

private theorem disp_idle {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 15) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧ IdleAt L g t' := by
  fa_disp pBar [path_bar_1_branch, path_entry_47, path_entry_48]

private theorem disp_mma {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 12) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.mma.entry 3904 t' := by
  fa_disp (appT pBar pMma) [path_bar_1_branch, path_entry_47, path_entry_48,
    Paths1.path_entry_139, Paths1.path_entry_140]

private theorem disp_store {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 13) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.store.entry 3905 t' := by
  fa_disp (appT pBar pStore) [path_bar_1_branch, path_entry_47, path_entry_48,
    Paths1.path_entry_139, Paths2.path_entry_256, Paths2.path_entry_257]

private theorem disp_0 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.softmax.entry 3906 t' := by
  fa_disp (appT pBar pSoft) [path_bar_1_branch, path_entry_47, path_entry_48,
    Paths1.path_entry_139, Paths2.path_entry_256, Paths2.path_entry_270, Paths2.path_entry_271]

private theorem disp_1 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 1) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.softmax.entry 3906 t' := by
  fa_disp (appT pBar pSoft) [path_bar_1_branch, path_entry_47, path_entry_48,
    Paths1.path_entry_139, Paths2.path_entry_256, Paths2.path_entry_270, Paths2.path_entry_271]

private theorem disp_2 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 2) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.softmax.entry 3906 t' := by
  fa_disp (appT pBar pSoft) [path_bar_1_branch, path_entry_47, path_entry_48,
    Paths1.path_entry_139, Paths2.path_entry_256, Paths2.path_entry_270, Paths2.path_entry_271]

private theorem disp_3 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 3) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.softmax.entry 3906 t' := by
  fa_disp (appT pBar pSoft) [path_bar_1_branch, path_entry_47, path_entry_48,
    Paths1.path_entry_139, Paths2.path_entry_256, Paths2.path_entry_270, Paths2.path_entry_271]

private theorem disp_4 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 4) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.softmax.entry 3906 t' := by
  fa_disp (appT pBar pSoft) [path_bar_1_branch, path_entry_47, path_entry_48,
    Paths1.path_entry_139, Paths2.path_entry_256, Paths2.path_entry_270, Paths2.path_entry_271]

private theorem disp_5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 5) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.softmax.entry 3906 t' := by
  fa_disp (appT pBar pSoft) [path_bar_1_branch, path_entry_47, path_entry_48,
    Paths1.path_entry_139, Paths2.path_entry_256, Paths2.path_entry_270, Paths2.path_entry_271]

private theorem disp_6 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 6) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.softmax.entry 3906 t' := by
  fa_disp (appT pBar pSoft) [path_bar_1_branch, path_entry_47, path_entry_48,
    Paths1.path_entry_139, Paths2.path_entry_256, Paths2.path_entry_270, Paths2.path_entry_271]

private theorem disp_7 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 7) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.softmax.entry 3906 t' := by
  fa_disp (appT pBar pSoft) [path_bar_1_branch, path_entry_47, path_entry_48,
    Paths1.path_entry_139, Paths2.path_entry_256, Paths2.path_entry_270, Paths2.path_entry_271]

private theorem disp_8 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 8) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.corr.entry 3907 t' := by
  fa_disp (appT pBar pCorr) [path_bar_1_branch, path_entry_47, path_entry_48,
    Paths1.path_entry_139, Paths2.path_entry_256, Paths2.path_entry_270, Paths7.path_entry_319,
    Paths7.path_entry_320]

private theorem disp_9 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 9) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.corr.entry 3907 t' := by
  fa_disp (appT pBar pCorr) [path_bar_1_branch, path_entry_47, path_entry_48,
    Paths1.path_entry_139, Paths2.path_entry_256, Paths2.path_entry_270, Paths7.path_entry_319,
    Paths7.path_entry_320]

private theorem disp_10 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 10) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.corr.entry 3907 t' := by
  fa_disp (appT pBar pCorr) [path_bar_1_branch, path_entry_47, path_entry_48,
    Paths1.path_entry_139, Paths2.path_entry_256, Paths2.path_entry_270, Paths7.path_entry_319,
    Paths7.path_entry_320]

private theorem disp_11 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hw : warpOf L g = 11) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.corr.entry 3907 t' := by
  fa_disp (appT pBar pCorr) [path_bar_1_branch, path_entry_47, path_entry_48,
    Paths1.path_entry_139, Paths2.path_entry_256, Paths2.path_entry_270, Paths7.path_entry_319,
    Paths7.path_entry_320]

private theorem disp_softmax {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hlt : warpOf L g < 8) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.softmax.entry 3906 t' := by
  obtain ⟨w, hw⟩ : ∃ w, warpOf L g = w := ⟨_, rfl⟩
  rw [hw] at hlt
  interval_cases w
  · exact disp_0 hpre hg h hw
  · exact disp_1 hpre hg h hw
  · exact disp_2 hpre hg h hw
  · exact disp_3 hpre hg h hw
  · exact disp_4 hpre hg h hw
  · exact disp_5 hpre hg h hw
  · exact disp_6 hpre hg h hw
  · exact disp_7 hpre hg h hw

private theorem disp_corr {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t)
    (hlo : 8 ≤ warpOf L g) (hhi : warpOf L g < 12) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      RoleAt L g RoleKind.corr.entry 3907 t' := by
  obtain ⟨w, hw⟩ : ∃ w, warpOf L g = w := ⟨_, rfl⟩
  rw [hw] at hlo hhi
  interval_cases w
  · exact disp_8 hpre hg h hw
  · exact disp_9 hpre hg h hw
  · exact disp_10 hpre hg h hw
  · exact disp_11 hpre hg h hw

/-- **Routing.** From the cluster wait, local steps reach the entry of the thread's role. -/
private theorem dispatch {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (h : AtD L g ⟨.clWait⟩ t) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      Entry L g (RoleKind.ofWarp (warpOf L g)) t' := by
  have hw16 := warpOf_lt hpre g
  by_cases h14 : warpOf L g = 14
  · obtain ⟨t', r, ht⟩ := disp_loader hpre hg h h14
    exact ⟨t', r, by rw [h14]; exact entry_of rfl rfl ht⟩
  by_cases h15 : warpOf L g = 15
  · obtain ⟨t', r, ht⟩ := disp_idle hpre hg h h15
    exact ⟨t', r, by rw [h15]; exact entry_idle ht⟩
  by_cases h12 : warpOf L g = 12
  · obtain ⟨t', r, ht⟩ := disp_mma hpre hg h h12
    exact ⟨t', r, by rw [h12]; exact entry_of rfl rfl ht⟩
  by_cases h13 : warpOf L g = 13
  · obtain ⟨t', r, ht⟩ := disp_store hpre hg h h13
    exact ⟨t', r, by rw [h13]; exact entry_of rfl rfl ht⟩
  by_cases h8 : warpOf L g < 8
  · obtain ⟨t', r, ht⟩ := disp_softmax hpre hg h h8
    have hk : RoleKind.ofWarp (warpOf L g) = .softmax := by
      simp [RoleKind.ofWarp, h14, h15, h12, h13, h8]
    exact ⟨t', r, by rw [hk]; exact entry_of rfl rfl ht⟩
  · obtain ⟨t', r, ht⟩ := disp_corr hpre hg h (by omega) (by omega)
    have hk : RoleKind.ofWarp (warpOf L g) = .corr := by
      simp [RoleKind.ofWarp, h14, h15, h12, h13, h8]
    exact ⟨t', r, by rw [hk]; exact entry_of rfl rfl ht⟩

/-- The cluster wait, then the dispatch to the thread's role. -/
private theorem step_clWait {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : AtD L g ⟨.clWait⟩ t) (hc : kernel.code[Site.clWait.pc]? = some ins)
    (hf : Fires Site.clWait.pc (eventTmpl asms L g t ins.op) e (some u)) :
    Step4 L g ⟨.clWait⟩ u e := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_bar_1)
  obtain rfl := advance_cont (.inr ⟨_, rfl⟩) hf
  obtain ⟨t', hr, he⟩ := dispatch hpre hg h
  exact .inr (.inr (.inl ⟨_, t', rfl, rfl, hr, he⟩))


/-! ### The events of the prologue's initializations

Each initialization names its barrier and count: `init j` initializes `FBar.ofInit j` and
`init320` the handshake barrier, each in the thread's own CTA and with its count. -/

/-- A shared mbarrier address: a 32-bit register and an offset. -/
theorem mbarLoc_off {L : Launch} {g : Nat} {t : TState} {base a off : Nat}
    (hb : t.regs base = some (b32 a)) (ha : a + off < 2 ^ 32) (h8 : (a + off) % 8 = 0) :
    mbarLoc L g t base (off : Int) = .ok ⟨.shared, g / L.block, a + off⟩ := by
  simp only [mbarLoc, effAddr_shared_off hb ha, bind, Except.bind, h8, ↓reduceIte, pure,
    Except.pure]

/-- An `mbarrier.init` addressed by a 32-bit register and an offset, with its count from a
register, fires the initialization of the thread's own CTA's barrier at that address. -/
theorem fires_mbarInit_reg {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {e : Event}
    {pc base rc a n off : Nat} {o : Option TState}
    (hb : t.regs base = some (b32 a)) (hc : t.regs rc = some (b32 n)) (ha : a + off < 2 ^ 32)
    (h8 : (a + off) % 8 = 0) (hn : 0 < n) (hn' : n < 2 ^ 20)
    (hf : Fires pc (eventTmpl A L g t (.mbarInit base off (.reg rc))) e o) :
    e = ⟨pc, .mbInit ⟨.shared, g / L.block, a + off⟩ n⟩ := by
  have hr : (truncBits 32 (BitVec.ofNat 64 n)).toNat = n := by
    rw [PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  have hrd : readBits L g t 32 (.reg rc) = .ok (truncBits 32 (BitVec.ofNat 64 n)) := by
    simp [readBits, readReg, hc, b32, bind, Except.bind, pure, Except.pure]
  simp only [eventTmpl, tmaTmpl, mbarLoc_off hb ha h8, hrd, hr, bind, Except.bind] at hf
  simp only [show 0 < n ∧ n < 2 ^ 20 from ⟨hn, hn'⟩, pure, Except.pure, ofExec,
    widenMbarScope] at hf
  split at hf <;> exact hf.1

/-- A prologue initialization: the barrier `c + off` bytes above the shared base. -/
theorem init_fire {A : List Assumption} {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {t : TState} {e : Event} {pc base rc off c n : Nat} {o : Option TState}
    (hpre : Pre P L mem0) (hb : t.regs base = some (sb L c)) (hc : t.regs rc = some (b32 n))
    (hn : 0 < n ∧ n < 2 ^ 20) (h8 : (c + off) % 8 = 0) (hlt : c + off < 328)
    (hf : Fires pc (eventTmpl A L g t (.mbarInit base off (.reg rc))) e o) :
    e = ⟨pc, .mbInit ⟨.shared, ctaOf L g, L.sharedBase + (c + off)⟩ n⟩ := by
  have hal := hpre.sharedAlignment
  have hr := hpre.sharedRange
  unfold sharedBytes at hr
  rw [fires_mbarInit_reg hb hc (by omega) (by omega) hn.1 hn.2 hf, Nat.add_assoc]
  rfl

/-- A register a prologue state names, read off its register list. -/
private theorem reg_at {L : Launch} {g : Nat} {s : Site} {t : TState} (h : AtD L g ⟨s⟩ t)
    {r : Nat} {v : Value} (hv : ∀ R, toRegsOver (regsL L g s) R r = some v) :
    t.regs r = some v := by
  rw [← toRegsOver_eq_of_holds ((regs_iff s).1 h.2.2.2.2)]
  exact hv _

private theorem init_event_0 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 0⟩ t)
    (hc : kernel.code[(Site.init 0).pc]? = some ins)
    (hf : Fires (Site.init 0).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 0).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 0)) (FBar.ofInit 0).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_1)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_1 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 1⟩ t)
    (hc : kernel.code[(Site.init 1).pc]? = some ins)
    (hf : Fires (Site.init 1).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 1).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 1)) (FBar.ofInit 1).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_2)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_2 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 2⟩ t)
    (hc : kernel.code[(Site.init 2).pc]? = some ins)
    (hf : Fires (Site.init 2).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 2).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 2)) (FBar.ofInit 2).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_3)
  rw [init_fire (c := 16) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_3 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 3⟩ t)
    (hc : kernel.code[(Site.init 3).pc]? = some ins)
    (hf : Fires (Site.init 3).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 3).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 3)) (FBar.ofInit 3).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_4)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_4 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 4⟩ t)
    (hc : kernel.code[(Site.init 4).pc]? = some ins)
    (hf : Fires (Site.init 4).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 4).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 4)) (FBar.ofInit 4).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_5)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_5 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 5⟩ t)
    (hc : kernel.code[(Site.init 5).pc]? = some ins)
    (hf : Fires (Site.init 5).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 5).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 5)) (FBar.ofInit 5).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_6)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_6 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 6⟩ t)
    (hc : kernel.code[(Site.init 6).pc]? = some ins)
    (hf : Fires (Site.init 6).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 6).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 6)) (FBar.ofInit 6).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_7)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_7 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 7⟩ t)
    (hc : kernel.code[(Site.init 7).pc]? = some ins)
    (hf : Fires (Site.init 7).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 7).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 7)) (FBar.ofInit 7).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_8)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_8 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 8⟩ t)
    (hc : kernel.code[(Site.init 8).pc]? = some ins)
    (hf : Fires (Site.init 8).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 8).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 8)) (FBar.ofInit 8).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_9)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_9 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 9⟩ t)
    (hc : kernel.code[(Site.init 9).pc]? = some ins)
    (hf : Fires (Site.init 9).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 9).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 9)) (FBar.ofInit 9).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_10)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_10 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 10⟩ t)
    (hc : kernel.code[(Site.init 10).pc]? = some ins)
    (hf : Fires (Site.init 10).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 10).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 10)) (FBar.ofInit 10).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_11)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_11 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 11⟩ t)
    (hc : kernel.code[(Site.init 11).pc]? = some ins)
    (hf : Fires (Site.init 11).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 11).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 11)) (FBar.ofInit 11).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_12)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_12 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 12⟩ t)
    (hc : kernel.code[(Site.init 12).pc]? = some ins)
    (hf : Fires (Site.init 12).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 12).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 12)) (FBar.ofInit 12).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_13)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_13 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 13⟩ t)
    (hc : kernel.code[(Site.init 13).pc]? = some ins)
    (hf : Fires (Site.init 13).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 13).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 13)) (FBar.ofInit 13).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_14)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_14 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 14⟩ t)
    (hc : kernel.code[(Site.init 14).pc]? = some ins)
    (hf : Fires (Site.init 14).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 14).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 14)) (FBar.ofInit 14).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_15)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_15 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 15⟩ t)
    (hc : kernel.code[(Site.init 15).pc]? = some ins)
    (hf : Fires (Site.init 15).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 15).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 15)) (FBar.ofInit 15).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_16)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_16 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 16⟩ t)
    (hc : kernel.code[(Site.init 16).pc]? = some ins)
    (hf : Fires (Site.init 16).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 16).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 16)) (FBar.ofInit 16).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_17)
  rw [init_fire (c := 128) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_17 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 17⟩ t)
    (hc : kernel.code[(Site.init 17).pc]? = some ins)
    (hf : Fires (Site.init 17).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 17).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 17)) (FBar.ofInit 17).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_18)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_18 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 18⟩ t)
    (hc : kernel.code[(Site.init 18).pc]? = some ins)
    (hf : Fires (Site.init 18).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 18).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 18)) (FBar.ofInit 18).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_19)
  rw [init_fire (c := 144) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_19 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 19⟩ t)
    (hc : kernel.code[(Site.init 19).pc]? = some ins)
    (hf : Fires (Site.init 19).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 19).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 19)) (FBar.ofInit 19).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_20)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_20 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 20⟩ t)
    (hc : kernel.code[(Site.init 20).pc]? = some ins)
    (hf : Fires (Site.init 20).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 20).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 20)) (FBar.ofInit 20).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_21)
  rw [init_fire (c := 160) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_21 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 21⟩ t)
    (hc : kernel.code[(Site.init 21).pc]? = some ins)
    (hf : Fires (Site.init 21).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 21).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 21)) (FBar.ofInit 21).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_22)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_22 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 22⟩ t)
    (hc : kernel.code[(Site.init 22).pc]? = some ins)
    (hf : Fires (Site.init 22).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 22).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 22)) (FBar.ofInit 22).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_23)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_23 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 23⟩ t)
    (hc : kernel.code[(Site.init 23).pc]? = some ins)
    (hf : Fires (Site.init 23).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 23).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 23)) (FBar.ofInit 23).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_24)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_24 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 24⟩ t)
    (hc : kernel.code[(Site.init 24).pc]? = some ins)
    (hf : Fires (Site.init 24).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 24).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 24)) (FBar.ofInit 24).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_25)
  rw [init_fire (c := 192) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_25 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 25⟩ t)
    (hc : kernel.code[(Site.init 25).pc]? = some ins)
    (hf : Fires (Site.init 25).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 25).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 25)) (FBar.ofInit 25).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_26)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_26 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 26⟩ t)
    (hc : kernel.code[(Site.init 26).pc]? = some ins)
    (hf : Fires (Site.init 26).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 26).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 26)) (FBar.ofInit 26).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_27)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_27 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 27⟩ t)
    (hc : kernel.code[(Site.init 27).pc]? = some ins)
    (hf : Fires (Site.init 27).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 27).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 27)) (FBar.ofInit 27).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_28)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_28 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 28⟩ t)
    (hc : kernel.code[(Site.init 28).pc]? = some ins)
    (hf : Fires (Site.init 28).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 28).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 28)) (FBar.ofInit 28).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_29)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_29 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 29⟩ t)
    (hc : kernel.code[(Site.init 29).pc]? = some ins)
    (hf : Fires (Site.init 29).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 29).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 29)) (FBar.ofInit 29).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_30)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_30 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 30⟩ t)
    (hc : kernel.code[(Site.init 30).pc]? = some ins)
    (hf : Fires (Site.init 30).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 30).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 30)) (FBar.ofInit 30).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_31)
  rw [init_fire (c := 240) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_31 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 31⟩ t)
    (hc : kernel.code[(Site.init 31).pc]? = some ins)
    (hf : Fires (Site.init 31).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 31).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 31)) (FBar.ofInit 31).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_32)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_32 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 32⟩ t)
    (hc : kernel.code[(Site.init 32).pc]? = some ins)
    (hf : Fires (Site.init 32).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 32).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 32)) (FBar.ofInit 32).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_33)
  rw [init_fire (c := 256) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_33 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 33⟩ t)
    (hc : kernel.code[(Site.init 33).pc]? = some ins)
    (hf : Fires (Site.init 33).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 33).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 33)) (FBar.ofInit 33).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_34)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_34 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 34⟩ t)
    (hc : kernel.code[(Site.init 34).pc]? = some ins)
    (hf : Fires (Site.init 34).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 34).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 34)) (FBar.ofInit 34).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_35)
  rw [init_fire (c := 272) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

private theorem init_event_35 {A : List Assumption} {P : Params} {L : Launch}
    {mem0 : Mem0} {g : Nat} {t : TState} {e : Event} {ins : Instr} {o : Option TState}
    (hpre : Pre P L mem0) (h : AtD L g ⟨.init 35⟩ t)
    (hc : kernel.code[(Site.init 35).pc]? = some ins)
    (hf : Fires (Site.init 35).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init 35).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit 35)) (FBar.ofInit 35).count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_36)
  rw [init_fire (c := 0) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

/-- Warp 0's initialization `j` initializes barrier `FBar.ofInit j` of the thread's CTA with its
count. -/
theorem init_event {A : List Assumption} {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {t : TState} {e : Event} {ins : Instr} {o : Option TState} (hpre : Pre P L mem0)
    (j : Fin 36) (h : AtD L g ⟨.init j⟩ t) (hc : kernel.code[(Site.init j).pc]? = some ins)
    (hf : Fires (Site.init j).pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨(Site.init j).pc,
      .mbInit (FBar.loc L (ctaOf L g) (FBar.ofInit j)) (FBar.ofInit j).count⟩ := by
  obtain ⟨k, hk⟩ := j
  match k, hk with
  | 0, _ => exact init_event_0 hpre h hc hf
  | 1, _ => exact init_event_1 hpre h hc hf
  | 2, _ => exact init_event_2 hpre h hc hf
  | 3, _ => exact init_event_3 hpre h hc hf
  | 4, _ => exact init_event_4 hpre h hc hf
  | 5, _ => exact init_event_5 hpre h hc hf
  | 6, _ => exact init_event_6 hpre h hc hf
  | 7, _ => exact init_event_7 hpre h hc hf
  | 8, _ => exact init_event_8 hpre h hc hf
  | 9, _ => exact init_event_9 hpre h hc hf
  | 10, _ => exact init_event_10 hpre h hc hf
  | 11, _ => exact init_event_11 hpre h hc hf
  | 12, _ => exact init_event_12 hpre h hc hf
  | 13, _ => exact init_event_13 hpre h hc hf
  | 14, _ => exact init_event_14 hpre h hc hf
  | 15, _ => exact init_event_15 hpre h hc hf
  | 16, _ => exact init_event_16 hpre h hc hf
  | 17, _ => exact init_event_17 hpre h hc hf
  | 18, _ => exact init_event_18 hpre h hc hf
  | 19, _ => exact init_event_19 hpre h hc hf
  | 20, _ => exact init_event_20 hpre h hc hf
  | 21, _ => exact init_event_21 hpre h hc hf
  | 22, _ => exact init_event_22 hpre h hc hf
  | 23, _ => exact init_event_23 hpre h hc hf
  | 24, _ => exact init_event_24 hpre h hc hf
  | 25, _ => exact init_event_25 hpre h hc hf
  | 26, _ => exact init_event_26 hpre h hc hf
  | 27, _ => exact init_event_27 hpre h hc hf
  | 28, _ => exact init_event_28 hpre h hc hf
  | 29, _ => exact init_event_29 hpre h hc hf
  | 30, _ => exact init_event_30 hpre h hc hf
  | 31, _ => exact init_event_31 hpre h hc hf
  | 32, _ => exact init_event_32 hpre h hc hf
  | 33, _ => exact init_event_33 hpre h hc hf
  | 34, _ => exact init_event_34 hpre h hc hf
  | 35, _ => exact init_event_35 hpre h hc hf
  | k + 36, hk => omega

/-- Warp 12's initialization of the handshake barrier. -/
theorem init320_event {A : List Assumption} {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {t : TState} {e : Event} {ins : Instr} {o : Option TState} (hpre : Pre P L mem0)
    (h : AtD L g ⟨.init320⟩ t) (hc : kernel.code[Site.init320.pc]? = some ins)
    (hf : Fires Site.init320.pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨Site.init320.pc, .mbInit (FBar.loc L (ctaOf L g) .dealloc) FBar.dealloc.count⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarInit_0)
  rw [init_fire (c := 320) hpre (reg_at h fun _ => rfl) (reg_at h fun _ => rfl) (by decide)
    (by decide) (by decide) hf]
  rfl

/-! ### The prologue's obligations -/

private def isEvent (ins : Instr) : Bool := decide (ins.guard = none) && !ins.op.isLocal

private theorem elect_ops : ∀ e : Fin 14,
    (kernel.code[(Site.elect e).pc]?).map isEvent = some true := by
  decide +kernel

private theorem init_evs : ∀ j : Fin 36,
    (kernel.code[(Site.init j).pc]?).map isEvent = some true := by
  decide +kernel

private theorem of_map {pc : Nat} (h : (kernel.code[pc]?).map isEvent = some true) :
    ∃ ins, kernel.code[pc]? = some ins ∧ ins.op.isLocal = false ∧ ins.guard = none := by
  cases hc : kernel.code[pc]? with
  | none => rw [hc] at h; cases h
  | some ins =>
    rw [hc] at h
    simp only [Option.map_some, Option.some.injEq, isEvent, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    exact ⟨ins, rfl, h.2, h.1⟩

/-- Each prologue site is an unguarded event instruction. -/
theorem site_ok (s : Site) :
    ∃ ins, kernel.code[s.pc]? = some ins ∧ ins.op.isLocal = false ∧ ins.guard = none := by
  cases s with
  | shfl0 => exact ⟨_, Shard0.code_shfl_0, rfl, rfl⟩
  | shfl1 => exact ⟨_, Shard0.code_shfl_1, rfl, rfl⟩
  | shfl2 => exact ⟨_, Shard0.code_shfl_2, rfl, rfl⟩
  | elect12 => exact ⟨_, Shard0.code_elect_0, rfl, rfl⟩
  | init320 => exact ⟨_, Shard0.code_mbarInit_0, rfl, rfl⟩
  | fence0 => exact ⟨_, Shard0.code_fence_0, rfl, rfl⟩
  | elect e => exact of_map (elect_ops e)
  | init j => exact of_map (init_evs j)
  | shfl3 => exact ⟨_, Shard0.code_shfl_3, rfl, rfl⟩
  | fence1 => exact ⟨_, Shard0.code_fence_1, rfl, rfl⟩
  | clArrive => exact ⟨_, Shard0.code_bar_0, rfl, rfl⟩
  | clWait => exact ⟨_, Shard0.code_bar_1, rfl, rfl⟩

/-- **Every prologue event steps to its successor**: a pending fault, a prologue state, or the
thread's role at its entry. -/
theorem step {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {d : D} {t u : TState} {e : Event} {ins : Instr} (hi : Inv L g d)
    (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step4 L g d u e := by
  obtain ⟨s⟩ := d
  cases s with
  | shfl0 => exact step_shfl0 hpre h hc hf
  | shfl1 => exact step_shfl1 hpre h hc hf
  | shfl2 => exact step_shfl2 hpre h hc hf
  | elect12 => exact step_elect12 hpre hi h hc hf
  | init320 => exact step_init320 hpre hi h hc hf
  | fence0 => exact step_fence0 hpre h hc hf
  | elect k => exact step_elect hpre k hi h hc hf
  | init j => exact step_init hpre j hi h hc hf
  | shfl3 => exact step_shfl3 hpre h hc hf
  | fence1 => exact step_fence1 h hc hf
  | clArrive => exact step_clArrive h hc hf
  | clWait => exact step_clWait hpre hg h hc hf

/-- **The prologue's start**: local steps from the empty state reach its first shuffle. -/
theorem start {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0) :
    ∃ t, Relation.ReflTransGen (Tau kernel asms L g) {} t ∧ AtD L g ⟨.shfl0⟩ t ∧
      Inv L g ⟨.shfl0⟩ := by
  obtain ⟨t, hr, ht⟩ := start_atD (g := g) hpre
  exact ⟨t, hr, ht, inv_of (by simp) (by simp) (by simp) (by simp)⟩

/-! ### The event classes of the prologue's sites -/

/-- An election with a full mask fires the election, or undefined behaviour. -/
private theorem fires_elect_full {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {d p pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.elect, none, [some d, some p], [],
      some (.imm (-1))⟩)) e o) :
    (∃ inst leader, e = ⟨pc, .elect 4294967295 inst leader⟩) ∨ ∃ f, e = ⟨pc, .ub f⟩ := by
  have hrule : WarpInstr.rule ⟨.elect, none, [some d, some p], [], some (.imm (-1))⟩ =
    some .threadElect := rfl
  simp only [eventTmpl, warpTmpl, hrule, electTmpl, readBits_full] at hf
  split_ifs at hf
  · obtain ⟨inst, leader, rfl, -⟩ := hf
    exact .inl ⟨inst, leader, rfl⟩
  · exact .inr ⟨_, hf.1⟩

private theorem elect_shape (e : Fin 14) : ∃ d p, kernel.code[(Site.elect e).pc]? =
    some ⟨none, .warp ⟨.elect, none, [some d, some p], [], some (.imm (-1))⟩⟩ := by
  obtain ⟨k, hk⟩ := e
  match k, hk with
  | 0, _ => exact ⟨_, _, Shard0.code_elect_1⟩
  | 1, _ => exact ⟨_, _, Shard0.code_elect_2⟩
  | 2, _ => exact ⟨_, _, Shard0.code_elect_3⟩
  | 3, _ => exact ⟨_, _, Shard0.code_elect_4⟩
  | 4, _ => exact ⟨_, _, Shard0.code_elect_5⟩
  | 5, _ => exact ⟨_, _, Shard0.code_elect_6⟩
  | 6, _ => exact ⟨_, _, Shard0.code_elect_7⟩
  | 7, _ => exact ⟨_, _, Shard0.code_elect_8⟩
  | 8, _ => exact ⟨_, _, Shard0.code_elect_9⟩
  | 9, _ => exact ⟨_, _, Shard0.code_elect_10⟩
  | 10, _ => exact ⟨_, _, Shard0.code_elect_11⟩
  | 11, _ => exact ⟨_, _, Shard0.code_elect_12⟩
  | 12, _ => exact ⟨_, _, Shard0.code_elect_13⟩
  | 13, _ => exact ⟨_, _, Shard0.code_elect_14⟩
  | k + 14, hk => omega

/-- **The event of a prologue site**: of the site's kind, or undefined behaviour at a shuffle or
an election, after which the machine does not continue. -/
theorem event_cases {A : List Assumption} {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {p : D} {t : TState} {e : Event} {ins : Instr} {o : Option TState} (hpre : Pre P L mem0)
    (h : AtD L g p t) (hc : kernel.code[p.site.pc]? = some ins)
    (hf : Fires p.site.pc (eventTmpl A L g t ins.op) e o) :
    EvOk L g p.site e.kind ∨ ((∃ f, e.kind = .ub f) ∧ ∀ x, next L g p e ≠ some (some x)) := by
  obtain ⟨s⟩ := p
  have hop := PTX.V5.Domain.eventTmpl_opTmpl (A := A) (L := L) (g := g) (t := t) ins.op
  have hshfl :
      (∃ d src, ins = ⟨none, .warp ⟨WarpKind.shfl ShflMode.idx, some (DType.int IType.b 32),
        [some d], [.reg src, .imm 0, .imm 31], some (.imm (-1))⟩⟩) →
      (∃ md a b c r ok, e.kind = .shfl md a b c r ok) ∨ ∃ f, e.kind = .ub f := by
    rintro ⟨d, src, rfl⟩
    rcases hop with ⟨f, hm⟩ | ⟨md, a, b, c, k, hm⟩ <;> rw [hm] at hf
    · exact .inr ⟨f, by rw [hf.1]⟩
    · obtain ⟨r, ok, rfl, -⟩ := hf
      exact .inl ⟨_, _, _, _, _, _, rfl⟩
  cases s with
  | init j => exact .inl (by rw [init_event hpre j h hc hf]; rfl)
  | init320 => exact .inl (by rw [init320_event hpre h hc hf]; rfl)
  | fence0 =>
    left
    obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_fence_0)
    simp only [eventTmpl, Shard0.instr_fence_0, tmaTmpl, widenMbarScope] at hf
    split at hf <;> (rw [hf.1]; rfl)
  | fence1 =>
    left
    obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_fence_1)
    simp only [eventTmpl, Shard0.instr_fence_1, tmaTmpl, widenMbarScope] at hf
    split at hf <;> (rw [hf.1]; rfl)
  | clArrive =>
    left
    obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_bar_0)
    exact ⟨_, by rw [hf.1]⟩
  | clWait =>
    left
    obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_bar_1)
    exact ⟨_, by rw [hf.1]⟩
  | elect12 =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_elect_0)
    rcases fires_elect_full hf with ⟨i, l, rfl⟩ | ⟨f, rfl⟩
    · exact .inl ⟨i, l, rfl⟩
    · exact .inr ⟨⟨f, rfl⟩, fun x hx => by simp [next] at hx⟩
  | elect k =>
    obtain ⟨d, p, hc'⟩ := elect_shape k
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    rcases fires_elect_full hf with ⟨i, l, rfl⟩ | ⟨f, rfl⟩
    · exact .inl ⟨i, l, rfl⟩
    · exact .inr ⟨⟨f, rfl⟩, fun x hx => by simp [next] at hx⟩
  | shfl0 =>
    rcases hshfl ⟨_, _, Option.some.inj (hc.symm.trans Shard0.code_shfl_0)⟩ with h | ⟨f, hf'⟩
    · exact .inl h
    · exact .inr ⟨⟨f, hf'⟩, fun x hx => by simp [next, hf'] at hx⟩
  | shfl1 =>
    rcases hshfl ⟨_, _, Option.some.inj (hc.symm.trans Shard0.code_shfl_1)⟩ with h | ⟨f, hf'⟩
    · exact .inl h
    · exact .inr ⟨⟨f, hf'⟩, fun x hx => by simp [next, hf'] at hx⟩
  | shfl2 =>
    rcases hshfl ⟨_, _, Option.some.inj (hc.symm.trans Shard0.code_shfl_2)⟩ with h | ⟨f, hf'⟩
    · exact .inl h
    · exact .inr ⟨⟨f, hf'⟩, fun x hx => by simp [next, hf'] at hx⟩
  | shfl3 =>
    rcases hshfl ⟨_, _, Option.some.inj (hc.symm.trans Shard0.code_shfl_3)⟩ with h | ⟨f, hf'⟩
    · exact .inl h
    · exact .inr ⟨⟨f, hf'⟩, fun x hx => by simp [next, hf'] at hx⟩

/-- The event of a prologue site after which the machine continues. -/
theorem event_ok {A : List Assumption} {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {p : D} {t : TState} {e : Event} {ins : Instr} {o : Option TState} {x : D ⊕ RoleKind}
    (hpre : Pre P L mem0) (h : AtD L g p t) (hc : kernel.code[p.site.pc]? = some ins)
    (hf : Fires p.site.pc (eventTmpl A L g t ins.op) e o)
    (hn : next L g p e = some (some x)) : EvOk L g p.site e.kind :=
  (event_cases hpre h hc hf).resolve_right fun hu => hu.2 x hn

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Prologue
