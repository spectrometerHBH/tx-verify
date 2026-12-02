-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5LoadWait
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxDef
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Common
import Lemmas.V5.SiteStep.Sync
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Lemmas.V5.Cert.ShardLookup
import Tactics.PccClose
import Tactics.KernelRfl

import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5ArithCommon
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5StepRegs

public section

/-! # Softmax final score-load waits and row maxima -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step Arith

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-! ## Code and integer pieces over the shards -/


/-- The instruction at `pc` in the shards the softmax arithmetic crosses. -/
private def mxlook (pc : Nat) : Option Instr :=
  if pc < 1536 then shardInstr Cert.Shard2.shardCode 1024 pc
  else if pc < 2048 then shardInstr Cert.Shard3.shardCode 1536 pc
  else if pc < 2560 then shardInstr Cert.Shard4.shardCode 2048 pc
  else if pc < 3072 then shardInstr Cert.Shard5.shardCode 2560 pc
  else if pc < 3584 then shardInstr Cert.Shard6.shardCode 3072 pc
  else shardInstr Cert.Shard7.shardCode 3584 pc

private theorem mxlook_code {pc : Nat} {ins : Instr} (h : mxlook pc = some ins) :
    kernel.code[pc]? = some ins := by
  unfold mxlook at h
  split at h
  · exact shard_code Cert.Shard2.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard3.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard4.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard5.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard6.shardCode_ok h
  · exact shard_code Cert.Shard7.shardCode_ok h

private theorem mx_instrB_op (it : OItem) : OItem.instrB (some ⟨none, it.op⟩) it.op = true := by
  cases it <;> simp [OItem.instrB, OItem.op]

/-- The code of an outcome run, read from the shards. -/
private theorem mx_oCodeB_of : ∀ {pc : Nat} {items : List OItem},
    (List.range items.length).map (fun k => mxlook (pc + k)) =
      items.map (fun it => some ⟨none, it.op⟩) → oCodeB kernel pc items = true
  | _, [], _ => rfl
  | pc, it :: its, h => by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.cons.injEq, Nat.add_zero] at h
    have hc : kernel.code[pc]? = some ⟨none, it.op⟩ := mxlook_code h.1
    simp only [oCodeB, OItem.codeB, hc, mx_instrB_op, Bool.true_and]
    refine mx_oCodeB_of ?_
    rw [← h.2]
    simp only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- The path through the given PCs, from the shards. -/
private def mxpath (pcs : List Nat) : List (Nat × Instr) :=
  pcs.map fun pc => (pc, (mxlook pc).getD ⟨none, .ret⟩)

open Lean Meta in
dsimproc_decl reduceMxPath (mxpath _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

private theorem mxpath_table {pcs : List Nat} (h : (pcs.all fun pc => (mxlook pc).isSome) = true) :
    checkCodeTable kernel (mxpath pcs) := by
  induction pcs with
  | nil => rfl
  | cons pc pcs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h.1
    simp only [mxpath, List.map_cons, checkCodeTable, List.cons.injEq, hi, Option.getD_some]
    exact ⟨mxlook_code hi, ih h.2⟩

/-- The registers the instructions at `pcs` write. -/
private def mxpathW (pcs : List Nat) : List Nat :=
  (mxpath pcs).flatMap fun p => instrWrites p.2

open Lean Meta in
dsimproc_decl reduceMxPathW (mxpathW _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

/-- A piece of a path between register facts. -/
private def MSeg (L : Launch) (g : Nat) (pc : Nat) (pcs : List Nat) (F : List (Nat × Value))
    (stop : Nat) (G : List (Nat × Value)) : Prop :=
  ∀ (regs : Nat → Option Value) (cf : Option Bool), Holds regs F → ∃ t',
    execPath asms L g (mxpath pcs) ⟨pc, regs, cf, 0, [], none⟩ = some t' ∧ t'.pc = stop ∧
      t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧ Holds t'.regs G ∧
      ∀ r, r ∉ mxpathW pcs → r ∉ F.map Prod.fst → t'.regs r = regs r

/-- The normal form of the integer values, split until no `if` remains, then `omega`. -/
local macro "mx_nf" "[" ns:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [PTX.V5.Core.b32, Prologue.sb, Value.bits.injEq, Value.pred.injEq, Option.some.injEq,
        true_and,
        Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Int.reduceNegSucc,
        nf_toNat, nf_ofInt, nf_trunc,
        nf_add, nf_mul, nf_sub, nf_shl, nf_shr, nf_and, nf_or, nf_xor, nf_zero, nf_eq, land_m128,
        land_m4, land_127, land_3, land_lane, lane_field,
        nf_mod64_32, nf_mod32_64, nf_mod16_64, Nat.mod_mod,
        kind_s_beq_s, kind_u_beq_s, kind_b_beq_s, toSigned, PTX.compare, Nat.min_def,
        ← Bool.decide_and, ← Bool.decide_or, decide_eq_decide,
        decide_eq_true_eq, decide_eq_false_iff_not,
        ne_eq, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceDiv, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceGT, Nat.reduceEqDiff,
        Int.reduceMod, Int.reduceToNat, Int.reduceNeg, Int.reducePow, ge_iff_le, ↓reduceIte,
        Bool.false_eq_true, PTX.DType.width, PTX.DType.kind?, Option.getD_some, $ns,*]
  all_goals (repeat' (split_ifs <;> (try simp only [PTX.V5.Core.b32, Prologue.sb,
    Value.bits.injEq, Value.pred.injEq, Option.some.injEq,
        true_and,
        Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Int.reduceNegSucc,
        nf_toNat, nf_ofInt, nf_trunc,
        nf_add, nf_mul, nf_sub, nf_shl, nf_shr, nf_and, nf_or, nf_xor, nf_zero, nf_eq, land_m128,
        land_m4, land_127, land_3, land_lane, lane_field,
        nf_mod64_32, nf_mod32_64, nf_mod16_64, Nat.mod_mod,
        kind_s_beq_s, kind_u_beq_s, kind_b_beq_s, toSigned, PTX.compare, Nat.min_def,
        ← Bool.decide_and, ← Bool.decide_or, decide_eq_decide,
        decide_eq_true_eq, decide_eq_false_iff_not,
        ne_eq, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceDiv, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceGT, Nat.reduceEqDiff,
        Int.reduceMod, Int.reduceToNat, Int.reduceNeg, Int.reducePow, ge_iff_le, ↓reduceIte,
        Bool.false_eq_true, PTX.DType.width, PTX.DType.kind?, Option.getD_some, $ns,*] at *)))
  all_goals (try simp (disch := omega) only [or_lo7, or_hi8])
  all_goals (try simp (disch := omega) only [Nat.mod_eq_of_lt])
  all_goals omega))

/-- Prove a piece by evaluation (`seg_run` of the softmax steps, over the shards). -/
local macro "mx_seg_run" " [" ts:Lean.Parser.Tactic.simpLemma,* "]"
    " [" ns:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro regs cf hF
  rw [← toRegsOver_eq_of_holds hF]
  refine ⟨?tt, ?run, ?pc, ?sub, ?acc, ?flt, ?holds, ?frame⟩
  case run =>
    simp only [reduceMxPath]
    pcc_unroll_run [$ts,*]
  case pc => rfl
  case sub => rfl
  case acc => rfl
  case flt => rfl
  case holds =>
    simp only [Holds, and_true, List.cons_append, List.nil_append]
    try and_intros
    all_goals (try dsimp only [TState.regs])
    all_goals sm_read [$ts,*]
    all_goals first | with_reducible rfl | mx_nf [$ns,*]
  case frame =>
    intro r hr hrF
    simp only [reduceMxPathW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hr hrF
    try dsimp only [TState.regs]
    try simp only [PTX.next, PTX.V5.Cert.setReg_mk_toRegsOver, PTX.V5.Tactics.reduceInsReg,
      PTX.V5.Cert.next_mk, PTX.V5.Cert.skip_mk]
    all_goals simp only [PTX.V5.Cert.toRegsOver_cons, PTX.V5.Cert.toRegsOver_nil]
    all_goals simp (disch := omega) only [beq_eq_false_iff_ne.mpr, Bool.false_eq_true,
      ↓reduceIte]))

/-- A piece between constant facts, closed by evaluation. -/
local macro "mx_seg_cst" : tactic => `(tactic| (
  intro regs cf hF
  rw [← toRegsOver_eq_of_holds hF]
  refine ⟨?tt, ?run, ?pc, ?sub, ?acc, ?flt, ?holds, ?frame⟩
  case run =>
    simp only [reduceMxPath]
    pcc_unroll_run []
  case pc => rfl
  case sub => rfl
  case acc => rfl
  case flt => rfl
  case holds =>
    simp only [Holds, and_true, List.cons_append, List.nil_append]
    try and_intros
    all_goals (try dsimp only [TState.regs])
    all_goals sm_read []
    all_goals first | with_reducible rfl | decide
  case frame =>
    intro r hr hrF
    simp only [reduceMxPathW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hr hrF
    try dsimp only [TState.regs]
    try simp only [PTX.next, PTX.V5.Cert.setReg_mk_toRegsOver, PTX.V5.Tactics.reduceInsReg,
      PTX.V5.Cert.next_mk, PTX.V5.Cert.skip_mk]
    all_goals simp only [PTX.V5.Cert.toRegsOver_cons, PTX.V5.Cert.toRegsOver_nil]
    all_goals simp (disch := omega) only [beq_eq_false_iff_ne.mpr, Bool.false_eq_true,
      ↓reduceIte]))

/-- A piece from a concrete state, as local steps. -/
private theorem mseg_steps {pc stop : Nat} {pcs : List Nat} {F G : List (Nat × Value)}
    (h : MSeg L g pc pcs F stop G) (ht : (pcs.all fun pc => (mxlook pc).isSome) = true)
    {t : TState} (hpc : t.pc = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hf : t.fault = none)
    (hF : Holds t.regs F) : ∃ t', run kernel asms L g (mxpath pcs).length t = some t' ∧
      t'.pc = stop ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧ Holds t'.regs G ∧
      ∀ r, r ∉ mxpathW pcs → r ∉ F.map Prod.fst → t'.regs r = t.regs r := by
  obtain ⟨pc0, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hsub hacc hf hF
  subst hpc hsub hacc hf
  obtain ⟨t', e, h1⟩ := h regs cf hF
  exact ⟨t', runPath_generic (mxpath_table ht) e, h1⟩


private theorem mx_mem_of_lookup : ∀ {l : List (Nat × Value)} {r : Nat} {v : Value},
    l.lookup r = some v → (r, v) ∈ l
  | [], _, _, h => by simp at h
  | (k, w) :: l, r, v, h => by
    by_cases hk : r = k
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · simp only [List.lookup, beq_false_of_ne hk] at h
      exact List.mem_cons_of_mem _ (mx_mem_of_lookup h)

/-! ## Generic helpers -/

private theorem mx_cast {n n' pc stop stop' : Nat} {dom dom' W : List Nat} {V V' : Nat → Value}
    {C : Prop} (h : StepsTo kernel asms L g n pc stop dom V dom' W V' C) (hn : n = n')
    (hs : stop = stop') : StepsTo kernel asms L g n' pc stop' dom V dom' W V' C := by
  subst hn hs; exact h

private theorem mx_agree {D dom : List Nat} {f f' : Nat → Value}
    (h1 : D.all (dom.contains ·) = true)
    (h2 : D.map f = D.map f') : ∀ r ∈ D, r ∈ dom ∧ f r = f' r := by
  intro r hr
  refine ⟨by simpa using List.all_eq_true.mp h1 r hr, ?_⟩
  induction D with
  | nil => exact absurd hr List.not_mem_nil
  | cons a D ih =>
    simp only [List.map_cons, List.cons.injEq] at h2
    simp only [List.all_cons, Bool.and_eq_true] at h1
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h2.1
    · exact ih h1.2 h2.2 hr

private theorem mx_range {pc n : Nat}
    (h : (List.range n).all (fun k => !Correction.segPcs.contains (pc + k)) = true) :
    ∀ k < n, pc + k ∉ Correction.segPcs := by
  intro k hk
  simpa using List.all_eq_true.mp h k (List.mem_range.mpr hk)

private theorem mx_codeB_of {pc : Nat} (it : RItem)
    (h : kernel.code[pc]? = some ⟨none, it.op⟩) :
    it.codeB kernel pc = true := by
  cases it with
  | fmax d a b c => cases c <;> simp [RItem.codeB, h, RItem.op, maxOp]
  | _ => simp [RItem.codeB, h, RItem.op]

private theorem mx_rCodeB_of : ∀ {pc : Nat} {items : List RItem},
    (List.range items.length).map (fun k => mxlook (pc + k)) =
      items.map (fun it => some ⟨none, it.op⟩) → rCodeB kernel pc items = true
  | _, [], _ => rfl
  | pc, it :: its, h => by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.cons.injEq, Nat.add_zero] at h
    simp only [rCodeB, mx_codeB_of it (mxlook_code h.1), Bool.true_and]
    refine mx_rCodeB_of ?_
    rw [← h.2]
    simp only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- A read run away from the segment sites as a stretch. -/
private theorem mx_rrun {pc : Nat} {dom : List Nat} {V : Nat → Value} {items : List RItem}
    (hc : (List.range items.length).map (fun k => mxlook (pc + k)) =
      items.map (fun it => some ⟨none, it.op⟩))
    (hrd : rReadsB dom items = true) (hq : rReq V items = true)
    (hvb : rVaryingB items = true)
    (hs : (List.range items.length).all (fun k => !Correction.segPcs.contains (pc + k)) = true) :
    StepsTo kernel asms L g items.length pc (pc + items.length) dom V (rWrites items ++ dom)
      (rWrites items) (rFinal V items) (rCond V items) :=
  stepsTo_rrun (mx_rCodeB_of hc) hrd hq hvb
    (fun it _ hm _ _ _ => asms_localRule_none (it.floatForm_none hm) it.approxForm_none)
    (fun k hk => segFreePc_of (mx_range hs k hk))
    (fun k hk s hs' => (ideal_decline (mx_range hs k hk) (by decide) s hs').1)
    (fun k hk s hs' => (ideal_decline (mx_range hs k hk) (by decide) s hs').2)

open Classical in
/-- A stretch, then local steps from its end to a state of the successor. -/
private theorem mx_postR {d d' : D} {e : Event} {u : TState} {n pc stop : Nat}
    {dom dom' W : List Nat} {V V' : Nat → Value} {C : Prop}
    (hs : StepsTo kernel asms L g n pc stop dom V dom' W V' C)
    (hpc : u.pc = pc) (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none)
    (hd : ∀ r ∈ dom, u.regs r = some (V r))
    (hnext : next L g d e = if C then some (some d') else none)
    (hat : ∀ t' : TState, t'.pc = stop → t'.sub = 0 → t'.acc = [] → t'.fault = none →
      (∀ r, r ∉ W → t'.regs r = u.regs r) → (∀ r ∈ dom', t'.regs r = some (V' r)) →
      C → ∃ t'', Relation.ReflTransGen (Tau kernel asms L g) t' t'' ∧ AtD L g d' t'')
    (hi : C → Inv L g d') : PostR L g d e u := by
  have h := hs u hpc hsub hacc hf hd
  by_cases hC : C
  · obtain ⟨t', hr, h1, h2, h3, h4, h5, h6⟩ := h.1 hC
    obtain ⟨t'', hr', hat'⟩ := hat t' h1 h2 h3 h4 h5 h6 hC
    exact .inl ⟨d', t'', by rw [hnext]; simp [hC], (run_rtg hr).trans hr', hat', hi hC⟩
  · exact .inr ⟨by rw [hnext]; simp [hC], h.2 hC⟩

private theorem mx_regsHold_of {t t' : TState} {l l0 G : List (Nat × Value)} {W : List Nat}
    (h0 : RegsHold t l0) (hG : Holds t'.regs G)
    (hfr : ∀ r, r ∉ W → t'.regs r = t.regs r)
    (hl : ∀ x ∈ l, x ∈ G ∨ (x.1 ∉ W ∧ x ∈ l0)) : RegsHold t' l := by
  refine regsHold_iff'.mpr fun x hx => ?_
  rcases hl x hx with h | ⟨h1, h2⟩
  · exact holds_mem hG h
  · rw [hfr _ h1]; exact regsHold_iff'.mp h0 x h2

private theorem mx_dom_frame {t t' : TState} {dom X Y : List Nat} {V : Nat → Value}
    (hd : ∀ r ∈ dom, t.regs r = some (V r))
    (hfr : ∀ r, r ∉ X → r ∉ Y → t'.regs r = t.regs r)
    (hx : dom.all (fun r => !X.contains r && !Y.contains r) = true) :
    ∀ r ∈ dom, t'.regs r = some (V r) := by
  intro r hr
  have := List.all_eq_true.mp hx r hr
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem,
    decide_eq_false_iff_not] at this
  rw [hfr r this.1 this.2, hd r hr]

private theorem mx_packs_fst (lp : Bool) (c : Fin 4) :
    (List.range 16).map (rPack lp c) = (ldPacks lp c.val).map Prod.fst := by
  rw [← (regs_ld lp c).2, List.map_map]
  rfl

/-! ## A loop tile's last wait (`ldW true 3`) -/

/-- The packs of a loop tile's four loads. -/
private def mx1Packs : List Nat :=
  (ldPacks true 0).map Prod.fst ++ (ldPacks true 1).map Prod.fst ++
    (ldPacks true 2).map Prod.fst ++ (ldPacks true 3).map Prod.fst

private def mx1D0 : List Nat :=
  ldRegs true 3 ++ [3932, 3902] ++ (ldPacks true 0).map Prod.fst ++
    (ldPacks true 1).map Prod.fst ++ (ldPacks true 2).map Prod.fst

private def mx1D1 : List Nat := [3932, 3902] ++ mx1Packs

private def mx1D2 : List Nat := [2386, 3932, 3902] ++ mx1Packs

private abbrev mx1V1 (L : Launch) (g : Nat) (d : D) : Nat → Value :=
  valueEx (valueOf L g d) (packVals (valueEx (valueOf L g d) []) (ldPacks true 3) ++ [])

private abbrev mx1V2 (L : Launch) (g : Nat) (d : D) : Nat → Value :=
  valueEx (valueOf L g d) (exMax1_2926 L d ++
    (packVals (valueEx (valueOf L g d) []) (ldPacks true 3) ++ []))

private theorem mx1_s1 (d : D) : StepsTo kernel asms L g 16 2780 2796 mx1D0 (valueOf L g d) mx1D1
    (oWrites (packItems (ldPacks true 3))) (mx1V1 L g d)
    (packsOk (valueOf L g d) (ldPacks true 3) = true) := by
  have h := stepsTo_orun (K := kernel) (A := asms) (L := L) (g := g) (pc := 2780)
    (dom := mx1D0) (V := valueOf L g d) (items := packItems (ldPacks true 3))
    (mx_oCodeB_of (by kernel_rfl)) (by decide +kernel) (oReq_packs _ _) (by decide +kernel)
    (orules_asms _ _ (by decide +kernel))
  exact mx_cast (h.weaken (mx_agree (by decide +kernel) (by kernel_rfl)) (fun _ h => h)
    (oCond_packs _ _ (by decide +kernel)).symm) (by decide +kernel) (by decide +kernel)

private theorem mx1_s2 (d : D) : StepsTo kernel asms L g 130 2796 2926 mx1D1 (mx1V1 L g d) mx1D2
    (rWrites readsMax1_2796) (mx1V2 L g d) (rCond (mx1V1 L g d) readsMax1_2796) := by
  have h := mx_rrun (L := L) (g := g) (pc := 2796) (dom := mx1D1) (V := mx1V1 L g d)
    (items := readsMax1_2796) (by kernel_rfl) (by decide +kernel) (by kernel_rfl)
    (by decide +kernel) (by decide +kernel)
  exact mx_cast (h.weaken (mx_agree (by decide +kernel) (by kernel_rfl)) (fun _ h => h)
    Iff.rfl) (by decide +kernel) (by decide +kernel)

private theorem mx1_s3 (d : D) : StepsTo kernel asms L g 9 2926 2935 mx1D2 (mx1V2 L g d)
    (oWrites max1T ++ mx1D2) (oWrites max1T) (oFinal (mx1V2 L g d) max1T)
    (oCond (mx1V2 L g d) max1T) :=
  mx_cast (stepsTo_orun (mx_oCodeB_of (by kernel_rfl)) (by decide +kernel) (by kernel_rfl)
    (by decide +kernel) (orules_asms _ _ (by decide +kernel))) (by decide +kernel)
    (by decide +kernel)

/-- A local integer stretch as a stretch of `StepsTo`, its written values on top of `V`. -/
private theorem mx_aseg {pc stop : Nat} {pcs : List Nat} {F G : List (Nat × Value)}
    (h : MSeg L g pc pcs F stop G) (ht : (pcs.all fun pc => (mxlook pc).isSome) = true)
    (hGF : ∀ x ∈ F, x ∈ G) {dom dom' : List Nat} {V : Nat → Value}
    (hF1 : (F.map Prod.fst).all (dom.contains ·) = true)
    (hF2 : (F.map Prod.fst).map V = F.map Prod.snd)
    (hD : dom'.all (fun r => (G.map Prod.fst).contains r ||
      (dom.contains r && !(mxpathW pcs).contains r)) = true) :
    StepsTo kernel asms L g (mxpath pcs).length pc stop dom V dom' (mxpathW pcs)
      (valueEx V G) True := by
  intro t hpc hsub hacc hf hd
  have hFv : ∀ x ∈ F, V x.1 = x.2 := by
    rw [List.map_map] at hF2
    exact List.map_inj_left.mp hF2
  have hFh : Holds t.regs F := by
    refine regsHold_iff.mp (regsHold_iff'.mpr fun x hx => ?_)
    have := List.all_eq_true.mp hF1 x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [hd x.1 (by simpa using this), hFv x hx]
  obtain ⟨t', hr, h1, h2, h3, h4, hG, hfr⟩ := mseg_steps h ht hpc hsub hacc hf hFh
  have hfr' : ∀ r, r ∉ mxpathW pcs → t'.regs r = t.regs r := by
    intro r hr
    by_cases hk : r ∈ F.map Prod.fst
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      rw [holds_mem hG (hGF x hx), holds_mem hFh hx]
    · exact hfr r hr hk
  refine ⟨fun _ => ⟨t', hr, h1, h2, h3, h4, hfr', fun r hr => ?_⟩,
    fun h => absurd trivial h⟩
  have := List.all_eq_true.mp hD r hr
  by_cases hk : r ∈ G.map Prod.fst
  · obtain ⟨v, hv⟩ := lookup_isSome_of_mem hk
    rw [valueEx, hv, Option.getD_some]
    exact holds_mem hG (mx_mem_of_lookup hv)
  · simp only [hk, List.contains_eq_mem, decide_false, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
    rw [valueEx, lookup_none_of_not_mem hk, Option.getD_none, hfr' r this.2]
    exact hd r this.1

/-! ### `ldW true 3`: the stretch -/

private theorem mx1_steps (d : D) : StepsTo kernel asms L g (16 + (130 + 9)) 2780 2935 mx1D0
    (valueOf L g d) (oWrites max1T ++ mx1D2)
    (oWrites (packItems (ldPacks true 3)) ++ (rWrites readsMax1_2796 ++ oWrites max1T))
    (oFinal (mx1V2 L g d) max1T) (Max1Ok L g d) :=
  ((mx1_s1 d).comp ((mx1_s2 d).comp (mx1_s3 d))).weaken (fun _ hr => ⟨hr, rfl⟩)
    (fun _ h => h) Iff.rfl

private theorem mx1_in (d : D) :
    (ldRegs true 3).map (valueOf L g d) = (List.range 32).map (fun j => d.w (32 * 3 + j)) ∧
    valueOf L g d 3932 = d.m ∧ valueOf L g d 3902 = scaleV L ∧
    ((ldPacks true 0).map Prod.fst).map (valueOf L g d) = (List.range 16).map (packV d.w 0) ∧
    ((ldPacks true 1).map Prod.fst).map (valueOf L g d) = (List.range 16).map (packV d.w 1) ∧
    ((ldPacks true 2).map Prod.fst).map (valueOf L g d) = (List.range 16).map (packV d.w 2) :=
  ⟨by kernel_rfl, rfl, rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

private theorem mx1_out (d : D) :
    [512, 513, 2391].map (oFinal (mx1V2 L g d) max1T) = [mNV L d, alphaV L d, mExpV L d] := by
  kernel_rfl

private theorem mx1_packs_out (d : D) :
    ((ldPacks true 0).map Prod.fst).map (oFinal (mx1V2 L g d) max1T) =
      (List.range 16).map (packV d.w 0) ∧
    ((ldPacks true 1).map Prod.fst).map (oFinal (mx1V2 L g d) max1T) =
      (List.range 16).map (packV d.w 1) ∧
    ((ldPacks true 2).map Prod.fst).map (oFinal (mx1V2 L g d) max1T) =
      (List.range 16).map (packV d.w 2) ∧
    ((ldPacks true 3).map Prod.fst).map (oFinal (mx1V2 L g d) max1T) =
      (List.range 16).map (packV d.w 3) :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- The address of the thread's statistics word. -/
private theorem mx1_addr (hpre : Pre P L mem0) :
    MSeg L g 2935 (List.range' 2935 4) [(nRow0, b32 (128 * stOf L g)), (nTid, b32 (tidOf L g)),
      (337, Prologue.sb L 0)] 2939
      [(2395, Prologue.sb L (4 * tidOf L g)), (337, Prologue.sb L 0)] := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  mx_seg_run [] [stOf, tidOf, warpOf, hb]

/-- Close the entries of a successor's table: from the facts of the last piece, or the state's
table by the frame. -/
local macro "mx_cases" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ts,*, baseTbl, totTbl, loopTbl, tripLdTbl, tripTbl, ldAddrTbl_0, stAddrTbl_0,
    List.cons_append, List.nil_append, List.append_assoc, List.forall_mem_cons,
    List.forall_mem_nil, and_true, regs_base, regs_loop, regs_site, regs_addr]
  repeat' apply And.intro
  all_goals first
    | exact fun _ h => absurd h List.not_mem_nil
    | (refine Or.inl ?_; simp; done)
    | (refine Or.inr ⟨?_, ?_⟩
       · decide +kernel
       · simp [$ts,*, baseTbl, totTbl, loopTbl, tripLdTbl, regs_base, regs_loop, regs_site,
          regs_addr, statsIdx, tileIdx, Site.tile0])))

private theorem regTbl_mx1 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.ldW true 3, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.ldW true 3, i, tt, w, m, l⟩ ++
        (tripLdTbl L g ⟨.ldW true 3, i, tt, w, m, l⟩ ++ ldAddrTbl L g true 3 ++
          stAddrTbl L g true 0) := rfl

private theorem regTbl_mxA (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.alphaSt, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.alphaSt, i, tt, w, m, l⟩ ++
        ([(rAlphaAddr, Prologue.sb L (4 * tidOf L g)), (rScaleT, scaleV L)] ++
          tripTbl L ⟨.alphaSt, i, tt, w, m, l⟩ ++
          [(rMExp, mExpV L ⟨.alphaSt, i, tt, w, m, l⟩)] ++ stAddrTbl L g true 0) := rfl

/-- The registers the stretch of `ldW true 3` and the address writes. -/
private def mx1W : List Nat :=
  (oWrites (packItems (ldPacks true 3)) ++ (rWrites readsMax1_2796 ++ oWrites max1T)) ++
    (mxpathW (List.range' 2935 4) ++ [2053, 2054, 337])

/-- The table of `alphaSt`, from the frame. -/
private theorem mx1_regs {t t2 : TState} {i tt : Nat} {w : Nat → Value} {m l : Value}
    (h0 : RegsHold t (regTbl L g ⟨.ldW true 3, i, tt, w, m, l⟩))
    (hG : Holds t2.regs ([(2395, Prologue.sb L (4 * tidOf L g)), (337, Prologue.sb L 0)] ++
      [(512, mNV L ⟨.alphaSt, i, tt, w, m, l⟩), (513, alphaV L ⟨.alphaSt, i, tt, w, m, l⟩),
        (2391, mExpV L ⟨.alphaSt, i, tt, w, m, l⟩)]))
    (hfr : ∀ r, r ∉ mx1W → t2.regs r = t.regs r) :
    RegsHold t2 (regTbl L g ⟨.alphaSt, i, tt, w, m, l⟩) :=
  mx_regsHold_of h0 hG hfr (by mx_cases [regTbl_mxA, regTbl_mx1])

/-- **A loop tile's last wait**: the packs of the last load's words, the row maximum and the
lazy rescale, then the address of the statistics word, to the store of `α`, when the words are
accepted (`Max1Ok`); otherwise the thread is dead. -/
theorem step_ldW3_1 (hpre : Pre P L mem0) (d : D) (hs : d.site = .ldW true 3) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_ldWait (code_ld true 3) (wait_ld true 3) (by simp [Site.sub]) ?_
  intro t hat hi
  have hw8 := hi.warp
  have hfam := atD_fam hat
  rw [FamRegs] at hfam
  obtain ⟨hpack, hword⟩ := hfam
  let d0 : D := ⟨.ldW true 3, i, tt, w, m, l⟩
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩ := mx1_in (L := L) (g := g) d0
  refine mx_postR (d' := ⟨.alphaSt, i, tt, w, m, l⟩) (mx1_steps d0)
    (by simp [PTX.next, atD_pc hat]; rfl) rfl (by simpa [PTX.next] using atD_acc hat)
    (by simpa [PTX.next] using atD_fault hat) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mx1D0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((((hr | rfl | rfl) | hr) | hr) | hr)
    · exact fam_dom (regs_ld true 3).1 hv1 (fun j hj => hword ⟨j, hj⟩) r hr
    · rw [hv2]; exact regv hat 3932 m
    · rw [hv3]; exact regv hat 3902 (scaleV L)
    · exact fam_dom (mx_packs_fst true 0) hv4 (fun j hj => hpack 0 (by decide) ⟨j, hj⟩) r hr
    · exact fam_dom (mx_packs_fst true 1) hv5 (fun j hj => hpack 1 (by decide) ⟨j, hj⟩) r hr
    · exact fam_dom (mx_packs_fst true 2) hv6 (fun j hj => hpack 2 (by decide) ⟨j, hj⟩) r hr
  · simp only [next]
    exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
      waitOk_max1 rfl rfl
  · intro t' h1 h2 h3 h4 hfr hdom _
    have hF : Holds t'.regs [(nRow0, b32 (128 * stOf L g)), (nTid, b32 (tidOf L g)),
        (337, Prologue.sb L 0)] := by
      refine ⟨?_, ?_, ?_, trivial⟩
      · rw [hfr _ (by decide +kernel)]; exact regv hat 2053 (b32 (128 * stOf L g))
      · rw [hfr _ (by decide +kernel)]; exact regv hat 2054 (b32 (tidOf L g))
      · rw [hfr _ (by decide +kernel)]; exact regv hat 337 (Prologue.sb L 0)
    obtain ⟨t2, hr2, h2pc, h2sub, h2acc, h2f, hG, hfr2⟩ :=
      mseg_steps (mx1_addr hpre) (by decide +kernel) h1 h2 h3 h4 hF
    have hd2 := mx_dom_frame (X := mxpathW (List.range' 2935 4))
      (Y := [2053, 2054, 337]) hdom hfr2 (by decide +kernel)
    obtain ⟨o1, o2, o3, o4⟩ := mx1_packs_out (L := L) (g := g) d0
    have ho := mx1_out (L := L) (g := g) d0
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ho
    refine ⟨t2, run_rtg hr2, h2pc, h2sub, h2acc, h2f, mx1_regs (atD_regs hat) ?_ ?_, ?_⟩
    · refine holds_append.mpr ⟨hG, ?_, ?_, ?_, trivial⟩
      · exact (hd2 512 (by decide)).trans (congrArg some ho.1)
      · exact (hd2 513 (by decide)).trans (congrArg some ho.2.1)
      · exact (hd2 2391 (by decide)).trans (congrArg some ho.2.2)
    · intro r hr
      rw [mx1W, List.mem_append, not_or] at hr
      have h2 := hr.2
      rw [List.mem_append, not_or] at h2
      rw [hfr2 r h2.1 h2.2, hfr r hr.1]
      rfl
    · intro c _ k
      rcases fin4_cases c with rfl | rfl | rfl | rfl
      · exact fam_out (mx_packs_fst true 0) o1 (by decide +kernel) hd2 k.val k.isLt
      · exact fam_out (mx_packs_fst true 1) o2 (by decide +kernel) hd2 k.val k.isLt
      · exact fam_out (mx_packs_fst true 2) o3 (by decide +kernel) hd2 k.val k.isLt
      · exact fam_out (mx_packs_fst true 3) o4 (by decide +kernel) hd2 k.val k.isLt
  · intro _
    exact inv_site hi rfl rfl rfl rfl rfl rfl (by simp) (by simp) (by simp)

/-! ## The first tile's last wait (`ldW false 3`) -/

/-- The trip count and the sequence length the column mask reads. -/
private abbrev mx0S (L : Launch) : List (Nat × Value) :=
  [(nTripsM1, b32 (trips L - 1)), (nSk, b32 (skOf L))]

private def mx0Packs : List Nat :=
  (ldPacks false 0).map Prod.fst ++ (ldPacks false 1).map Prod.fst ++
    (ldPacks false 2).map Prod.fst ++ (ldPacks false 3).map Prod.fst

private def mx0D0 : List Nat :=
  ldRegs false 3 ++ [404, 665] ++ (ldPacks false 0).map Prod.fst ++
    (ldPacks false 1).map Prod.fst ++ (ldPacks false 2).map Prod.fst

private def mx0D1 : List Nat := [1008, 1009, 1232] ++ mx0Packs
private def mx0D2 : List Nat := [1009, 1011, 1232] ++ halfRegs.take 32 ++ mx0Packs
private def mx0D3 : List Nat := [1009, 1013, 1232] ++ halfRegs.take 64 ++ mx0Packs
private def mx0D4 : List Nat := [1015] ++ halfRegs.take 96 ++ mx0Packs
private def mx0D5 : List Nat := [3932] ++ halfRegs

/-- The column mask of the first tile: all ones. -/
private theorem mx0_i1g (n : Nat) (hn : n < 2 ^ 24) :
    MSeg L g 1334 (List.range' 1334 7) [(nTripsM1, b32 n), (nSk, b32 (128 * (n + 1)))] 1341
      [(1008, ones32), (1009, ones32), (1232, cols128), (nTripsM1, b32 n),
        (nSk, b32 (128 * (n + 1)))] := by
  mx_seg_run [] []

/-- The column mask of the first tile: all ones. -/
private theorem mx0_i1 (hpre : Pre P L mem0) :
    MSeg L g 1334 (List.range' 1334 7) (mx0S L) 1341
      ([(1008, ones32), (1009, ones32), (1232, cols128)] ++ mx0S L) := by
  have hy : skOf L = 128 * (trips L - 1 + 1) := by
    have := trips_eq hpre; have := hpre.skDiv128; have := hpre.skPos; have := skOf_eq hpre
    omega
  have hn : trips L - 1 < 2 ^ 24 := by have := skOf_eq hpre ▸ hpre.skRange; omega
  have h := mx0_i1g (L := L) (g := g) (trips L - 1) hn
  rw [← hy] at h
  exact h

private theorem mx0_i2 : MSeg L g 1452 (List.range' 1452 3) [(1232, cols128), (1009, ones32)] 1455
    [(1011, ones32), (1009, ones32), (1232, cols128)] := by
  mx_seg_cst

private theorem mx0_i3 : MSeg L g 1566 (List.range' 1566 3) [(1232, cols128), (1009, ones32)] 1569
    [(1013, ones32), (1009, ones32), (1232, cols128)] := by
  mx_seg_cst

private theorem mx0_i4 : MSeg L g 1680 (List.range' 1680 3) [(1232, cols128), (1009, ones32)] 1683
    [(1015, ones32), (1232, cols128), (1009, ones32)] := by
  mx_seg_cst

private abbrev mx0V (L : Launch) (g : Nat) (d : D) (ex : List (Nat × Value)) : Nat → Value :=
  valueEx (valueOf L g d) ex

private theorem mx0_pk (d : D) : packsOk (mx0V L g d (mx0S L)) (ldPacks false 3) =
    packsOk (valueOf L g d) (ldPacks false 3) := by
  kernel_rfl

/-- The packs of the last load and the column mask. -/
private theorem mx0_p1 (hpre : Pre P L mem0) (d : D) : StepsTo kernel asms L g (16 + 7) 1318 1341
    mx0D0 (mx0V L g d (mx0S L)) mx0D1 (oWrites (packItems (ldPacks false 3)) ++
      mxpathW (List.range' 1334 7)) (mx0V L g d (exMax0_1341 L d))
    (packsOk (valueOf L g d) (ldPacks false 3) = true) := by
  have h1 := stepsTo_orun (K := kernel) (A := asms) (L := L) (g := g) (pc := 1318)
    (dom := mx0D0) (V := mx0V L g d (mx0S L)) (items := packItems (ldPacks false 3))
    (mx_oCodeB_of (by kernel_rfl)) (by decide +kernel) (oReq_packs _ _) (by decide +kernel)
    (orules_asms _ _ (by decide +kernel))
  have h2 := mx_aseg (mx0_i1 (g := g) hpre) (by decide +kernel) (by simp)
    (dom := oWrites (packItems (ldPacks false 3)) ++ mx0D0) (dom' := mx0D1)
    (V := oFinal (mx0V L g d (mx0S L)) (packItems (ldPacks false 3)))
    (by simp only [mx0S, List.map_cons, List.map_nil]; decide +kernel) (by kernel_rfl)
    (by simp only [mx0S, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        decide +kernel)
  have hc := oCond_packs (ldPacks false 3) (mx0V L g d (mx0S L)) (by decide +kernel)
  have hp := mx0_pk (L := L) (g := g) d
  exact mx_cast (((mx_cast h1 rfl (stop' := 1334) (by decide +kernel)).comp h2).weaken
    (mx_agree (by decide +kernel) (by kernel_rfl)) (fun _ h => h)
    ⟨fun h => ⟨hc.mpr (hp.trans h), trivial⟩, fun h => hp.symm.trans (hc.mp h.1)⟩)
    (by decide +kernel) rfl

private theorem mx0_p2 (d : D) : StepsTo kernel asms L g (111 + 3) 1341 1455 mx0D1
    (mx0V L g d (exMax0_1341 L d)) mx0D2
    (rWrites readsMax0_1341 ++ mxpathW (List.range' 1452 3)) (mx0V L g d (exMax0_1455 L d))
    (rCond (mx0V L g d (exMax0_1341 L d)) readsMax0_1341) := by
  have h1 := mx_rrun (L := L) (g := g) (pc := 1341) (dom := mx0D1)
    (V := mx0V L g d (exMax0_1341 L d)) (items := readsMax0_1341) (by kernel_rfl)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel) (by decide +kernel)
  have h2 := mx_aseg (mx0_i2 (L := L) (g := g)) (by decide +kernel) (by simp)
    (dom := rWrites readsMax0_1341 ++ mx0D1) (dom' := mx0D2)
    (V := rFinal (mx0V L g d (exMax0_1341 L d)) readsMax0_1341)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel)
  exact mx_cast (((mx_cast h1 rfl (stop' := 1452) (by decide +kernel)).comp h2).weaken
    (mx_agree (by decide +kernel) (by kernel_rfl)) (fun _ h => h)
    ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) (by decide +kernel) rfl

private theorem mx0_p3 (d : D) : StepsTo kernel asms L g (111 + 3) 1455 1569 mx0D2
    (mx0V L g d (exMax0_1455 L d)) mx0D3
    (rWrites readsMax0_1455 ++ mxpathW (List.range' 1566 3)) (mx0V L g d (exMax0_1569 L d))
    (rCond (mx0V L g d (exMax0_1455 L d)) readsMax0_1455) := by
  have h1 := mx_rrun (L := L) (g := g) (pc := 1455) (dom := mx0D2)
    (V := mx0V L g d (exMax0_1455 L d)) (items := readsMax0_1455) (by kernel_rfl)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel) (by decide +kernel)
  have h2 := mx_aseg (mx0_i3 (L := L) (g := g)) (by decide +kernel) (by simp)
    (dom := rWrites readsMax0_1455 ++ mx0D2) (dom' := mx0D3)
    (V := rFinal (mx0V L g d (exMax0_1455 L d)) readsMax0_1455)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel)
  exact mx_cast (((mx_cast h1 rfl (stop' := 1566) (by decide +kernel)).comp h2).weaken
    (mx_agree (by decide +kernel) (by kernel_rfl)) (fun _ h => h)
    ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) (by decide +kernel) rfl

private theorem mx0_p4 (d : D) : StepsTo kernel asms L g (111 + 3) 1569 1683 mx0D3
    (mx0V L g d (exMax0_1569 L d)) mx0D4
    (rWrites readsMax0_1569 ++ mxpathW (List.range' 1680 3)) (mx0V L g d (exMax0_1683 L d))
    (rCond (mx0V L g d (exMax0_1569 L d)) readsMax0_1569) := by
  have h1 := mx_rrun (L := L) (g := g) (pc := 1569) (dom := mx0D3)
    (V := mx0V L g d (exMax0_1569 L d)) (items := readsMax0_1569) (by kernel_rfl)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel) (by decide +kernel)
  have h2 := mx_aseg (mx0_i4 (L := L) (g := g)) (by decide +kernel) (by simp)
    (dom := rWrites readsMax0_1569 ++ mx0D3) (dom' := mx0D4)
    (V := rFinal (mx0V L g d (exMax0_1569 L d)) readsMax0_1569)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel)
  exact mx_cast (((mx_cast h1 rfl (stop' := 1680) (by decide +kernel)).comp h2).weaken
    (mx_agree (by decide +kernel) (by kernel_rfl)) (fun _ h => h)
    ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) (by decide +kernel) rfl

private theorem mx0_p5 (d : D) : StepsTo kernel asms L g 177 1683 1860 mx0D4
    (mx0V L g d (exMax0_1683 L d)) mx0D5 (rWrites readsMax0_1683)
    (mx0V L g d (exMax0_1860 L d ++ exMax0_1683 L d))
    (rCond (mx0V L g d (exMax0_1683 L d)) readsMax0_1683) := by
  have h1 := mx_rrun (L := L) (g := g) (pc := 1683) (dom := mx0D4)
    (V := mx0V L g d (exMax0_1683 L d)) (items := readsMax0_1683) (by kernel_rfl)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel) (by decide +kernel)
  exact mx_cast (h1.weaken (mx_agree (by decide +kernel) (by kernel_rfl)) (fun _ h => h)
    Iff.rfl) (by decide +kernel) (by decide +kernel)

private theorem mx0_p6 (d : D) : StepsTo kernel asms L g 2 1860 1862 mx0D5
    (mx0V L g d (exMax0_1860 L d ++ exMax0_1683 L d)) (oWrites max0T ++ mx0D5) (oWrites max0T)
    (oFinal (mx0V L g d (exMax0_1860 L d ++ exMax0_1683 L d)) max0T)
    (oCond (mx0V L g d (exMax0_1860 L d ++ exMax0_1683 L d)) max0T) :=
  mx_cast (stepsTo_orun (mx_oCodeB_of (by kernel_rfl)) (by decide +kernel) (by kernel_rfl)
    (by decide +kernel) (orules_asms _ _ (by decide +kernel))) (by decide +kernel)
    (by decide +kernel)

/-- The registers the stretch of `ldW false 3` writes. -/
private def mx0W : List Nat :=
  (oWrites (packItems (ldPacks false 3)) ++ mxpathW (List.range' 1334 7)) ++
    ((rWrites readsMax0_1341 ++ mxpathW (List.range' 1452 3)) ++
      ((rWrites readsMax0_1455 ++ mxpathW (List.range' 1566 3)) ++
        ((rWrites readsMax0_1569 ++ mxpathW (List.range' 1680 3)) ++
          (rWrites readsMax0_1683 ++ oWrites max0T))))

private theorem mx0_steps (hpre : Pre P L mem0) (d : D) :
    StepsTo kernel asms L g ((16 + 7) + ((111 + 3) + ((111 + 3) + ((111 + 3) + (177 + 2)))))
      1318 1862 mx0D0 (mx0V L g d (mx0S L)) (oWrites max0T ++ mx0D5) mx0W
      (oFinal (mx0V L g d (exMax0_1860 L d ++ exMax0_1683 L d)) max0T) (Max0Ok L g d) :=
  ((mx0_p1 hpre d).comp ((mx0_p2 d).comp ((mx0_p3 d).comp ((mx0_p4 d).comp
    ((mx0_p5 d).comp (mx0_p6 d)))))).weaken (fun _ hr => ⟨hr, rfl⟩) (fun _ h => h) Iff.rfl

private theorem mx0_in (d : D) :
    (ldRegs false 3).map (mx0V L g d (mx0S L)) =
      (List.range 32).map (fun j => d.w (32 * 3 + j)) ∧
    mx0V L g d (mx0S L) 404 = b32 (trips L - 1) ∧ mx0V L g d (mx0S L) 665 = b32 (skOf L) ∧
    ((ldPacks false 0).map Prod.fst).map (mx0V L g d (mx0S L)) =
      (List.range 16).map (packV d.w 0) ∧
    ((ldPacks false 1).map Prod.fst).map (mx0V L g d (mx0S L)) =
      (List.range 16).map (packV d.w 1) ∧
    ((ldPacks false 2).map Prod.fst).map (mx0V L g d (mx0S L)) =
      (List.range 16).map (packV d.w 2) :=
  ⟨by kernel_rfl, rfl, rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

private theorem mx0_out (d : D) :
    [3932, 1682].map (oFinal (mx0V L g d (exMax0_1860 L d ++ exMax0_1683 L d)) max0T) =
      [rmax0V d.w, mSel (rmax0V d.w)] := by
  kernel_rfl

private theorem mx0_half (d : D) :
    halfRegs.map (oFinal (mx0V L g d (exMax0_1860 L d ++ exMax0_1683 L d)) max0T) =
      (List.range 128).map (half d.w) := by
  kernel_rfl

private theorem regTbl_mx0 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.ldW false 3, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.ldW false 3, i, tt, w, m, l⟩ ++
        (ldAddrTbl L g false 3 ++ stAddrTbl L g false 0) := rfl

private theorem regTbl_mxG (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.gen 0, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.gen 0, i, tt, w, m, l⟩ ++ ([(rMax, m), (rMSel, mSel m)] ++
        stAddrTbl L g false 0) := rfl

/-- The table of the named barrier `gen 0`, from the frame. -/
private theorem mx0_regs {t t2 : TState} {i tt : Nat} {w : Nat → Value} {m l : Value}
    (h0 : RegsHold t (regTbl L g ⟨.ldW false 3, i, tt, w, m, l⟩))
    (hG : Holds t2.regs [(3932, rmax0V w), (1682, mSel (rmax0V w))])
    (hfr : ∀ r, r ∉ mx0W → t2.regs r = t.regs r) :
    RegsHold t2 (regTbl L g ⟨.gen 0, i, tt, half w, rmax0V w, l⟩) :=
  mx_regsHold_of h0 hG hfr (by mx_cases [regTbl_mxG, regTbl_mx0])

/-- **The first tile's last wait**: the packs of the last load's words, the column mask, the
selected halves, the row maximum `rmax0V` and its test against `-∞`, to the named barrier
`gen 0`, when the words are accepted (`Max0Ok`); otherwise the thread is dead. -/
theorem step_ldW3_0 (hpre : Pre P L mem0) (d : D) (hs : d.site = .ldW false 3) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_ldWait (code_ld false 3) (wait_ld false 3) (by simp [Site.sub]) ?_
  intro t hat hi
  have hfam := atD_fam hat
  rw [FamRegs] at hfam
  obtain ⟨hpack, hword⟩ := hfam
  let d0 : D := ⟨.ldW false 3, i, tt, w, m, l⟩
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩ := mx0_in (L := L) (g := g) d0
  refine postR_of_stepsTo (d' := ⟨.gen 0, i, tt, half w, rmax0V w, l⟩) (mx0_steps hpre d0)
    (by simp [PTX.next, atD_pc hat]; rfl) rfl (by simpa [PTX.next] using atD_acc hat)
    (by simpa [PTX.next] using atD_fault hat) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mx0D0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((((hr | rfl | rfl) | hr) | hr) | hr)
    · exact fam_dom (regs_ld false 3).1 hv1 (fun j hj => hword ⟨j, hj⟩) r hr
    · rw [hv2]; exact regv hat 404 (b32 (trips L - 1))
    · rw [hv3]; exact regv hat 665 (b32 (skOf L))
    · exact fam_dom (mx_packs_fst false 0) hv4 (fun j hj => hpack 0 (by decide) ⟨j, hj⟩) r hr
    · exact fam_dom (mx_packs_fst false 1) hv5 (fun j hj => hpack 1 (by decide) ⟨j, hj⟩) r hr
    · exact fam_dom (mx_packs_fst false 2) hv6 (fun j hj => hpack 2 (by decide) ⟨j, hj⟩) r hr
  · simp only [next]
    exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
      waitOk_max0 rfl rfl
  · intro t' h1 h2 h3 h4 hfr hdom _
    have ho := mx0_out (L := L) (g := g) d0
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ho
    refine ⟨by rw [h1]; rfl, h2, h3, h4, mx0_regs (atD_regs hat) ?_ (fun r hr => hfr r hr), ?_⟩
    · exact ⟨(hdom 3932 (by decide)).trans (congrArg some ho.1),
        (hdom 1682 (by decide)).trans (congrArg some ho.2), trivial⟩
    · exact fun j => fam_out regs_fam.1 (mx0_half d0) (by decide +kernel) hdom j.val j.isLt
  · intro _
    exact inv_site hi rfl rfl rfl rfl rfl rfl (by simp) (by simp) (by simp)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
