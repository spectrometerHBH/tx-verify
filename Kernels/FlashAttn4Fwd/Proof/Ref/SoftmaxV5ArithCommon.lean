-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Data.CodeWindows
public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Ops
public import Lemmas.V5.Step.Combinators
public import Lemmas.Arith.CeilDiv
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxDef
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Common
public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOpsRun
import Tactics.KernelRfl
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
public import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Tactics.PccClose

public section

/-! # Shared arithmetic runs and register families -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

namespace Arith

/-! ## 1. Steps that run a stretch -/

/-- What a firing of `d` with continuation `u` must lead to: a successor state reached by local
steps, or no successor and a dead thread. -/
@[expose] def PostR (L : Launch) (g : Nat) (d : D) (e : Event) (u : TState) : Prop :=
  (∃ d' t', next L g d e = some (some d') ∧ Relation.ReflTransGen (Tau kernel asms L g) u t' ∧
      AtD L g d' t' ∧ Inv L g d') ∨
    (next L g d e = none ∧ Core.Machine.Dead (K := kernel) (A := asms) (L := L) (g := g) u)

open Classical in
/-- A stretch from the continuation, accepted exactly when the machine continues. -/
theorem postR_of_stepsTo {d d' : D} {e : Event} {u : TState} {n pc stop : Nat}
    {dom dom' W : List Nat} {V V' : Nat → Value} {C : Prop}
    (hs : StepsTo kernel asms L g n pc stop dom V dom' W V' C)
    (hpc : u.pc = pc) (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none)
    (hd : ∀ r ∈ dom, u.regs r = some (V r))
    (hnext : next L g d e = if C then some (some d') else none)
    (hat : ∀ t' : TState, t'.pc = stop → t'.sub = 0 → t'.acc = [] → t'.fault = none →
      (∀ r, r ∉ W → t'.regs r = u.regs r) → (∀ r ∈ dom', t'.regs r = some (V' r)) →
      C → AtD L g d' t')
    (hi : C → Inv L g d') : PostR L g d e u := by
  have h := hs u hpc hsub hacc hf hd
  by_cases hC : C
  · obtain ⟨t', hr, h1, h2, h3, h4, h5, h6⟩ := h.1 hC
    exact .inl ⟨d', t', by rw [hnext]; simp [hC], run_rtg hr, hat t' h1 h2 h3 h4 h5 h6 hC,
      hi hC⟩
  · exact .inr ⟨by rw [hnext]; simp [hC], h.2 hC⟩

/-- The implicit wait of a load whose firings satisfy `PostR`. -/
theorem stepAt_ldWait {d : D} {ds : List Nat} {ta : Nat}
    (hcode : kernel.code[d.site.pc]? = some ⟨none, .tcLd ds ta .s32x32b none⟩)
    (hw : asms.any (·.tcLdWait d.site.pc) = true) (hsub : d.site.sub ≠ 0)
    (hstep : ∀ {t}, AtD L g d t → Inv L g d →
      PostR L g d ⟨d.site.pc, .tc .waitLd⟩ { PTX.next t with sub := 0 }) :
    (machine L g).StepAt d where
  site := fun _ => ⟨_, hcode, rfl, fun _ _ => rfl⟩
  step := by
    intro t e u ins ha hi hc hf
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    obtain ⟨rfl, rfl⟩ := fires_tcLd_wait (by rw [atD_pc ha]; exact hw)
      (by rw [atD_sub ha]; exact hsub) hf
    rcases hstep ha hi with ⟨d', t', hn, hr, ha', hi'⟩ | ⟨hn, hd⟩
    · exact .inl (.inr ⟨d', t', hn, hr, SiteMachine.good_of_atD (C := machine L g) ha' hi'⟩)
    · exact .inr ⟨hn, hd⟩

/-- The invariant of a successor in the same item and trip, with the same row sum, at a site of
the same kind. -/
theorem inv_site {d d' : D} (hi : Inv L g d) (hi' : d'.i = d.i) (ht : d'.t = d.t)
    (hl : d'.l = d.l) (h1 : d'.site.inItem = d.site.inItem) (h2 : d'.site.tile0 = d.site.tile0)
    (h3 : d'.site.inTrip = d.site.inTrip)
    (h4 : ¬ (d'.site = .statsW 3 ∨ d'.site = .barEnd ∨ d'.site = .exit))
    (h5 : ¬ (d'.site = .setMaxReg ∨ d'.site = .bar0))
    (h6 : ¬ (d'.site = .lSt ∨ d'.site = .gen 2)) :
    Inv L g d' where
  warp := hi.warp
  item h := by rw [hi']; exact hi.item (h1 ▸ h)
  tail h := absurd h h4
  start h := absurd h h5
  tile0 h := by rw [ht]; exact hi.tile0 (h2 ▸ h)
  trip h := by rw [ht]; exact hi.trip (h3 ▸ h)
  last h := absurd h h6
  lBytes := by rw [hl]; exact hi.lBytes

/-- A non-local site whose firings satisfy `PostR`. -/
theorem stepAt_postR {d : D} {ins : Instr} (hcode : kernel.code[d.site.pc]? = some ins)
    (hloc : ins.op.isLocal = false) (hguard : ins.guard = none)
    (hpost : ∀ {t e u}, AtD L g d t → Inv L g d →
      Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u) → PostR L g d e u) :
    (machine L g).StepAt d where
  site := fun _ => ⟨ins, hcode, hloc, fun _ _ => by rw [hguard]; rfl⟩
  step := by
    intro t e u ins' ha hi hc hf
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    rcases hpost ha hi hf with ⟨d', t', hn, hr, ha', hi'⟩ | ⟨hn, hd⟩
    · exact .inl (.inr ⟨d', t', hn, hr, SiteMachine.good_of_atD (C := machine L g) ha' hi'⟩)
    · exact .inr ⟨hn, hd⟩

/-- A family of registers holds its values: read off a list of numbers. -/
theorem fam_dom {t : TState} {n : Nat} {f : Nat → Nat} {regs : List Nat} {vals : Nat → Value}
    {V : Nat → Value} (hl : (List.range n).map f = regs)
    (hv : regs.map V = (List.range n).map vals) (ht : ∀ j < n, t.regs (f j) = some (vals j)) :
    ∀ r ∈ regs, t.regs r = some (V r) := by
  intro r hr
  rw [← hl] at hr
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
  have hj' := List.mem_range.mp hj
  have := congrArg (fun l => l[j]?) hv
  simp only [← hl, List.map_map, List.getElem?_map, List.getElem?_range hj',
    Option.map_some, Option.some.injEq, Function.comp_apply] at this
  rw [this]
  exact ht j hj'

/-- A family of registers a stretch leaves with its values. -/
theorem fam_out {t : TState} {n : Nat} {f : Nat → Nat} {regs dom : List Nat}
    {vals : Nat → Value} {V : Nat → Value} (hl : (List.range n).map f = regs)
    (hv : regs.map V = (List.range n).map vals) (hsub : regs.all (dom.contains ·) = true)
    (hd : ∀ r ∈ dom, t.regs r = some (V r)) : ∀ j < n, t.regs (f j) = some (vals j) := by
  intro j hj
  have hm : f j ∈ regs := hl ▸ List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hdm : f j ∈ dom := by simpa using List.all_eq_true.mp hsub _ hm
  rw [hd _ hdm]
  have := congrArg (fun l => l[j]?) hv
  simp only [← hl, List.map_map, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.some.injEq, Function.comp_apply] at this
  rw [this]

/-! ## 2. The assumptions away from the segment sites -/

theorem floatForm_none_of_approx {op : Op} {f : Assumption.ApproxForm}
    (h : Assumption.ApproxForm.ofOp op = some f) : Assumption.FloatForm.ofOp op = none := by
  cases op with
  | float fi =>
    simp only [Assumption.ApproxForm.ofOp] at h
    split_ifs at h
    rcases hop : fi.op <;> simp [hop] at h <;> simp [Assumption.FloatForm.ofOp, hop]
  | _ => simp [Assumption.ApproxForm.ofOp] at h

theorem approxForm_none_of_float {op : Op} {f : Assumption.FloatForm}
    (h : Assumption.FloatForm.ofOp op = some f) : Assumption.ApproxForm.ofOp op = none := by
  cases hA : Assumption.ApproxForm.ofOp op with
  | none => rfl
  | some f' => rw [floatForm_none_of_approx hA] at h; cases h

theorem segFreePc_of {pc : Nat} (hpc : pc ∉ Correction.segPcs) : SegFreePc asms pc :=
  fun a ha L g t ht => Correction.asms_plain.noSeg a ha L g t (ht ▸ hpc)

/-- The ideal reading of a form the ideal-real assumption names, with its declines left to the
Core rule. -/
theorem ideal_decline {f : Assumption.FloatForm} {pc : Nat} (hpc : pc ∉ Correction.segPcs)
    (hs : f ∈ [.add .f32, .mul .f32, .subRn .f32, .addRnF32x2, .subRnF32x2, .fmaRnF32x2,
        .mulF32x2, .max .f32, .setp .f32, .setpInf .f32, .cvtRnF16x2F32])
    (t : TState) (ht : t.pc = pc) :
    Assumption.IdealAt asms f L g t ∧ DeclineAt asms f L g t := by
  subst ht
  refine ⟨fun op hf e he => ?_, fun op hf he => ?_⟩
  · rw [Correction.local_ideal hpc hf hs (approxForm_none_of_float hf), he]; rfl
  · rw [Correction.local_ideal hpc hf hs (approxForm_none_of_float hf), he]; rfl

/-- `ex2.approx.f32` read as the exact power of two, its declines left to the Core rule. -/
theorem approx_ex2 {pc : Nat} (hpc : pc ∉ Correction.segPcs) (t : TState) (ht : t.pc = pc) :
    ApproxAt asms (.ex2 .f32) L g t ∧ ApproxDeclineAt asms (.ex2 .f32) L g t := by
  subst ht
  have key : ∀ op, Assumption.ApproxForm.ofOp op = some (.ex2 .f32) →
      execLocalA asms L g t op =
        (Assumption.execApproxExact t op).getD (execLocal L g t op) := by
    intro op hna
    rw [(Correction.segFreeAt hpc).exec]
    unfold execLocalRule
    have h1 : Assumptions.idealArith.localRule L g t op = none :=
      Assumption.idealReal_localRule_none fun f h => by
        rw [floatForm_none_of_approx hna] at h; cases h
    have h3 : Assumptions.approx.localRule L g t op = Assumption.execApproxExact t op :=
      Assumption.approxExact_localRule_of hna (by simp)
    simp only [asms, Assumptions.all, List.findSome?_cons, h1, h3]
    cases Assumption.execApproxExact t op <;> rfl
  exact ⟨fun op hf e he => by rw [key op hf, he]; rfl,
    fun op hf he => by rw [key op hf, he]; rfl⟩

/-- No assumption has a local rule for a move or a selection. -/
macro "ar_plain" : tactic => `(tactic|
  exact asms_localRule_none (by simp [OItem.op, Assumption.FloatForm.ofOp])
    (by simp [OItem.op, Assumption.ApproxForm.ofOp]))

/-- Away from the segment sites the assumptions do with every item what `OItem.Rule` says. -/
theorem rule_pc {pc : Nat} (hpc : pc ∉ Correction.segPcs) (it : OItem) :
    ∀ t : TState, t.pc = pc → it.Rule asms L g t := by
  intro t ht
  cases it with
  | movImm => ar_plain
  | mov => ar_plain
  | pack => ar_plain
  | unpack => ar_plain
  | selp => ar_plain
  | fma2 => exact ideal_decline hpc (by decide) t ht
  | add2 => exact ideal_decline hpc (by decide) t ht
  | ex2 => exact approx_ex2 hpc t ht
  | cvt => exact ideal_decline hpc (by decide) t ht
  | mul => exact ideal_decline hpc (by decide) t ht
  | sub => exact ideal_decline hpc (by decide) t ht
  | add => exact ideal_decline hpc (by decide) t ht
  | setp c fz p a k =>
    simp only [OItem.Rule, setpForm]
    split
    · exact ideal_decline hpc (by decide) t ht
    · exact ideal_decline hpc (by decide) t ht

/-- A run away from the segment sites meets `ORules`. -/
theorem orules_asms : ∀ (pc : Nat) (items : List OItem),
    (List.range items.length).all (fun k => !Correction.segPcs.contains (pc + k)) = true →
    ORules asms L g pc items
  | _, [], _ => trivial
  | pc, it :: its, h => by
    have hall := List.all_eq_true.mp h
    have h0 : pc ∉ Correction.segPcs := by
      simpa using hall 0 (List.mem_range.mpr (by simp))
    refine ⟨⟨segFreePc_of h0, rule_pc h0 it⟩, orules_asms (pc + 1) its ?_⟩
    refine List.all_eq_true.mpr fun k hk => ?_
    have := hall (k + 1) (List.mem_range.mpr (by simp at hk ⊢; omega))
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/-! ## 3. Registers of the state -/

theorem regsHold_iff' {t : TState} {l : List (Nat × Value)} :
    RegsHold t l ↔ ∀ x ∈ l, t.regs x.1 = some x.2 := by
  induction l with
  | nil => simp [RegsHold]
  | cons p l ih =>
    obtain ⟨r, v⟩ := p
    simp only [RegsHold, ih, List.mem_cons, forall_eq_or_imp]

/-- The registers of a smaller table, carried by a frame. -/
theorem regsHold_frame {t t' : TState} {l l0 : List (Nat × Value)} (h : RegsHold t l0)
    (hsub : ∀ x ∈ l, x ∈ l0) (hfr : ∀ x ∈ l, t'.regs x.1 = t.regs x.1) : RegsHold t' l :=
  regsHold_iff'.mpr fun x hx => (hfr x hx).trans (regsHold_iff'.mp h x (hsub x hx))

/-- The keys of a table avoid the written registers. -/
theorem keys_frame {t t' : TState} {l : List (Nat × Value)} {W : List Nat}
    (hk : (l.map Prod.fst).all (fun r => !W.contains r) = true)
    (hfr : ∀ r, r ∉ W → t'.regs r = t.regs r) : ∀ x ∈ l, t'.regs x.1 = t.regs x.1 := by
  intro x hx
  refine hfr x.1 fun hm => ?_
  have := List.all_eq_true.mp hk x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)
  simp [hm] at this

/-! ## 4. The packs after a load -/

/-- A register a run does not write keeps its value. -/
theorem oFinal_other {V : Nat → Value} {r : Nat} : ∀ {items : List OItem},
    r ∉ oWrites items → oFinal V items r = V r
  | [], _ => rfl
  | it :: its, h => by
    simp only [oWrites, List.flatMap_cons, List.mem_append, not_or] at h
    rw [oFinal_cons, oFinal_other (items := its) h.2, OItem.upd_other h.1]

/-- The packs of `ps` as an outcome run. -/
@[expose] def packItems (ps : List (Nat × Nat × Nat)) : List OItem :=
  ps.map fun p => .pack p.1 p.2.1 p.2.2

/-- No pack writes a source of a pack. -/
@[expose] def packsDisj (ps : List (Nat × Nat × Nat)) : Bool :=
  ps.all fun p => ps.all fun q => p.1 != q.2.1 && p.1 != q.2.2

theorem oReq_packs : ∀ (ps : List (Nat × Nat × Nat)) (V : Nat → Value),
    oReq V (packItems ps) = true
  | [], _ => rfl
  | _ :: ps, _ => by
    simp only [packItems, List.map_cons, oReq, OItem.req, Bool.true_and]
    exact oReq_packs ps _

theorem packsDisj_cons {p : Nat × Nat × Nat} {ps : List (Nat × Nat × Nat)}
    (h : packsDisj (p :: ps) = true) :
    packsDisj ps = true ∧ ∀ q ∈ ps, p.1 ≠ q.2.1 ∧ p.1 ≠ q.2.2 := by
  simp only [packsDisj, List.all_cons, List.all_eq_true, Bool.and_eq_true, bne_iff_ne,
    ne_eq] at h ⊢
  exact ⟨fun q hq => (h.2 q hq).2, fun q hq => h.1.2 q hq⟩

theorem pack_upd (V : Nat → Value) (d a b : Nat) :
    (OItem.pack d a b).upd V = Function.update V d (joinValue (V a) (V b)) := rfl

theorem packsOk_cons (V : Nat → Value) (p : Nat × Nat × Nat) (ps : List (Nat × Nat × Nat)) :
    packsOk V (p :: ps) = ((V p.2.1).bytes == 4 && (V p.2.2).bytes == 4 && packsOk V ps) := by
  simp [packsOk, List.all_cons]

theorem packsOk_congr {V V' : Nat → Value} : ∀ {ps : List (Nat × Nat × Nat)},
    (∀ q ∈ ps, V q.2.1 = V' q.2.1 ∧ V q.2.2 = V' q.2.2) → packsOk V ps = packsOk V' ps
  | [], _ => rfl
  | q :: ps, h => by
    rw [packsOk_cons, packsOk_cons, (h q (by simp)).1, (h q (by simp)).2,
      packsOk_congr fun q' hq => h q' (by simp [hq])]

/-- **The packs accept their words** exactly when the words have four bytes. -/
theorem oCond_packs : ∀ (ps : List (Nat × Nat × Nat)) (V : Nat → Value),
    packsDisj ps = true → (oCond V (packItems ps) ↔ packsOk V ps = true)
  | [], _, _ => by simp [packItems, packsOk]
  | p :: ps, V, h => by
    obtain ⟨hd, hp⟩ := packsDisj_cons h
    simp only [packItems, List.map_cons, oCond_cons] at ⊢
    rw [← packItems, oCond_packs ps _ hd, pack_upd, packsOk_cons]
    rw [packsOk_congr (V' := V) fun q hq =>
      ⟨Function.update_of_ne (hp q hq).1.symm _ _, Function.update_of_ne (hp q hq).2.symm _ _⟩]
    simp only [OItem.cond, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- **The packs' values**: each destination holds the pack of its words. -/
theorem oFinal_packs : ∀ (ps : List (Nat × Nat × Nat)) (V : Nat → Value),
    packsDisj ps = true → (ps.map Prod.fst).Nodup → ∀ q ∈ ps,
      oFinal V (packItems ps) q.1 = joinValue (V q.2.1) (V q.2.2)
  | [], _, _, _, q, hq => absurd hq List.not_mem_nil
  | p :: ps, V, h, hn, q, hq => by
    obtain ⟨hd, hp⟩ := packsDisj_cons h
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    simp only [packItems, List.map_cons, oFinal_cons]
    rw [← packItems, pack_upd]
    rcases List.mem_cons.mp hq with rfl | hq
    · have hfr : ∀ r, r ∉ oWrites (packItems ps) →
          oFinal (Function.update V q.1 (joinValue (V q.2.1) (V q.2.2))) (packItems ps) r =
            Function.update V q.1 (joinValue (V q.2.1) (V q.2.2)) r := by
        intro r hr
        exact oFinal_other hr
      rw [hfr]
      · simp
      · intro hm
        simp only [oWrites, packItems, List.flatMap_map, List.mem_flatMap, OItem.writes,
          List.mem_singleton] at hm
        obtain ⟨q', hq', he⟩ := hm
        exact hn.1 q' hq' he.symm
    · rw [oFinal_packs ps _ hd hn.2 q hq, Function.update_of_ne (hp q hq).1.symm,
        Function.update_of_ne (hp q hq).2.symm]


/-! ## 5. Code and register names from the shards -/

/-- The instruction at `pc` in the shards the softmax arithmetic crosses. -/
@[expose] def alook (pc : Nat) : Option Instr :=
  if pc < 1536 then shardInstr Decoded.window2 1024 pc
  else if pc < 2048 then shardInstr Decoded.window3 1536 pc
  else if pc < 2560 then shardInstr Decoded.window4 2048 pc
  else if pc < 3072 then shardInstr Decoded.window5 2560 pc
  else if pc < 3584 then shardInstr Decoded.window6 3072 pc
  else shardInstr Decoded.window7 3584 pc

theorem alook_code {pc : Nat} {ins : Instr} (h : alook pc = some ins) :
    kernel.code[pc]? = some ins := by
  unfold alook at h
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

theorem instrB_op (it : OItem) : OItem.instrB (some ⟨none, it.op⟩) it.op = true := by
  cases it <;> simp [OItem.instrB, OItem.op]

/-- The code of an outcome run, read from the shards. -/
theorem oCodeB_of : ∀ {pc : Nat} {items : List OItem},
    (List.range items.length).map (fun k => alook (pc + k)) =
      items.map (fun it => some ⟨none, it.op⟩) → oCodeB kernel pc items = true
  | _, [], _ => rfl
  | pc, it :: its, h => by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.cons.injEq, Nat.add_zero] at h
    have hc : kernel.code[pc]? = some ⟨none, it.op⟩ := alook_code h.1
    simp only [oCodeB, OItem.codeB, hc, instrB_op, Bool.true_and]
    refine oCodeB_of ?_
    rw [← h.2]
    simp only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- The register names of the floating families as numbers. -/
theorem regs_ld : ∀ lp : Bool, ∀ c : Fin 4,
    (List.range 32).map (rWord lp c) = ldRegs lp c.val ∧
    (List.range 16).map (fun i => (rPack lp c i, rWord lp c (30 - 2 * i),
      rWord lp c (31 - 2 * i))) = ldPacks lp c.val := by
  decide +kernel

theorem rWord_eq {lp : Bool} {c : Fin 4} {j : Nat} (hj : j < 32) :
    rWord lp c j = (ldRegs lp c.val).getD j 0 := by
  rw [← (regs_ld lp c).1, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj]
  rfl

theorem ldPacks_get {lp : Bool} {c : Fin 4} {i : Nat} (hi : i < 16) :
    (ldPacks lp c.val).getD i (0, 0, 0) =
      (rPack lp c i, rWord lp c (30 - 2 * i), rWord lp c (31 - 2 * i)) := by
  rw [← (regs_ld lp c).2, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi]
  rfl

theorem ldPacks_mem {lp : Bool} {c : Fin 4} {i : Nat} (hi : i < 16) :
    (rPack lp c i, rWord lp c (30 - 2 * i), rWord lp c (31 - 2 * i)) ∈ ldPacks lp c.val := by
  rw [← (regs_ld lp c).2]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem aLdAddrTbl_1 (L : Launch) (g : Nat) (lp : Bool) : ldAddrTbl L g lp 1 =
    [(rLdAddr lp 1, b32 (tmem L g 32)), (rLdAddr lp 2, b32 (tmem L g 64)),
      (rLdAddr lp 3, b32 (tmem L g 96))] := rfl

theorem aLdAddrTbl_2 (L : Launch) (g : Nat) (lp : Bool) : ldAddrTbl L g lp 2 =
    [(rLdAddr lp 2, b32 (tmem L g 64)), (rLdAddr lp 3, b32 (tmem L g 96))] := rfl

theorem aLdAddrTbl_3 (L : Launch) (g : Nat) (lp : Bool) : ldAddrTbl L g lp 3 =
    [(rLdAddr lp 3, b32 (tmem L g 96))] := rfl

theorem aStAddrTbl_3 (L : Launch) (g : Nat) (lp : Bool) : stAddrTbl L g lp 3 =
    [(rStAddr lp 3, b32 (tmem L g 112))] := rfl

/-- The keys of an explicit register table avoid the listed registers: unfold the table, read
its names as numbers, decide. -/
macro "ar_keys" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ts,*, baseTbl, totTbl, ldAddrTbl_0, aLdAddrTbl_1, aLdAddrTbl_2, aLdAddrTbl_3,
    stAddrTbl_0, aStAddrTbl_3, List.cons_append, List.nil_append, List.append_assoc,
    List.map_cons, List.map_nil, List.map_append, Fin.isValue, Fin.coe_ofNat_eq_mod,
    Nat.reduceMod, Bool.false_eq_true, ↓reduceIte, ite_true]
  simp only [regs_base, regs_loop, regs_site, regs_addr]
  decide +kernel))

/-! ## 7. Chains of pieces: runs and software `exp2` instances -/

/-- The pieces of the softmax arithmetic as stretches. -/
@[expose] def pspec : PieceSpec Piece where
  apply V p := p.apply V
  cond V p := p.cond V
  len := Piece.len
  stop pc p := p.stop pc
  dom dom p := match p with
    | .run items => oWrites items ++ dom
    | .sw m => segDom m .y0 .y1 dom
  writes p := match p with
    | .run items => oWrites items
    | .sw m => segKeys m .y0 .y1 ++ m.shape.writes.map (segReg m)

theorem pspec_chainV : ∀ (ps : List Piece) (V : Nat → Value), pspec.chainV V ps = chainV V ps
  | [], _ => rfl
  | _ :: ps, _ => pspec_chainV ps _

theorem pspec_chainCond : ∀ (ps : List Piece) (V : Nat → Value),
    pspec.chainCond V ps ↔ chainCond V ps
  | [], _ => Iff.rfl
  | _ :: ps, _ => and_congr Iff.rfl (pspec_chainCond ps _)

theorem pspec_chainStop : ∀ (ps : List Piece) (pc : Nat),
    pspec.chainStop pc ps = chainStop pc ps
  | [], _ => rfl
  | _ :: ps, _ => pspec_chainStop ps _

/-- No item of a run reads a predicate (no `selp`, no `setp`). -/
@[expose] def noReq : OItem → Bool
  | .selp .. | .setp .. => false
  | _ => true

theorem oReq_of_noReq : ∀ {items : List OItem} (V : Nat → Value),
    items.all noReq = true → oReq V items = true
  | [], _, _ => rfl
  | it :: its, V, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h1 : it.req V = true := by
      cases it <;> simp_all [noReq, OItem.req]
    simp only [oReq, h1, Bool.true_and]
    exact oReq_of_noReq _ h.2

/-- The decidable facts of a run of a chain. -/
@[expose] def runCheck (pc : Nat) (dom : List Nat) (items : List OItem) : Bool :=
  oReadsB dom items && oLocalB items && items.all noReq &&
  (List.range items.length).all (fun k => !Correction.segPcs.contains (pc + k))

/-- A run of a chain as a stretch. -/
theorem run_ok {pc : Nat} {dom : List Nat} {V : Nat → Value} {items : List OItem}
    (hc : (List.range items.length).map (fun k => alook (pc + k)) =
      items.map (fun it => some ⟨none, it.op⟩)) (hb : runCheck pc dom items = true) :
    StepsTo kernel asms L g (pspec.len (.run items)) pc (pspec.stop pc (.run items)) dom V
      (pspec.dom dom (.run items)) (pspec.writes (.run items)) (pspec.apply V (.run items))
      (pspec.cond V (.run items)) := by
  simp only [runCheck, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb
  exact stepsTo_orun (oCodeB_of hc) h1 (oReq_of_noReq V h3) h2 (orules_asms _ _ h4)

/-- The assumptions before the software `exp2` take no segment. -/
theorem segFree_front (pc : Nat) :
    SegFreePc [Assumptions.idealArith, Assumptions.clusterMbar, Assumptions.approx] pc := by
  intro a ha L g t _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> rfl

theorem asms_split : asms = [Assumptions.idealArith, Assumptions.clusterMbar,
    Assumptions.approx] ++ Assumptions.swExp2 :: [Assumptions.peerBit, Assumptions.tcLd,
    Assumptions.commitOrder, Assumptions.pollAgree] := rfl

/-- The instruction at `pc` is a local one (from the shards). -/
@[expose] def localAt (pc : Nat) : Bool :=
  match alook pc with
  | some ⟨none, op⟩ => op.isLocal
  | _ => false

theorem localAt_spec {pc : Nat} (h : localAt pc = true) :
    ∃ op, kernel.code[pc]? = some ⟨none, op⟩ ∧ op.isLocal = true := by
  unfold localAt at h
  split at h
  · rename_i op hc
    exact ⟨op, alook_code hc, h⟩
  · cases h

/-- The decidable facts of a software `exp2` instance of a chain. -/
@[expose] def swCheck (pc : Nat) (dom : List Nat) (m : Assumption.SegMatch Assumption.CuteSlot) :
    Bool :=
  localAt pc && Assumptions.swExp2Sites.contains pc && m.shape.io == [(.x0, .y0), (.x1, .y1)] &&
  dom.contains (segReg m .x0) && dom.contains (segReg m .x1) &&
  decide (segKeys m .y0 .y1).Nodup

/-- A software `exp2` instance of a chain as a stretch. -/
theorem sw_ok {pc : Nat} {dom : List Nat} {V : Nat → Value}
    {m : Assumption.SegMatch Assumption.CuteSlot}
    (hm : Assumption.cuteExp2.matchAt kernel pc = some m) (hb : swCheck pc dom m = true)
    (hcst : m.shape.defines = true ∨ ((∀ p ∈ m.shape.consts, segReg m p.1 ∈ dom) ∧
      m.shape.consts.map (fun p => V (segReg m p.1)) = m.shape.consts.map Prod.snd)) :
    StepsTo kernel asms L g (pspec.len (.sw m)) pc (pspec.stop pc (.sw m)) dom V
      (pspec.dom dom (.sw m)) (pspec.writes (.sw m)) (pspec.apply V (.sw m))
      (pspec.cond V (.sw m)) := by
  simp only [swCheck, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem,
    decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hb
  obtain ⟨op, hc, hl⟩ := localAt_spec h0
  rw [asms_split]
  exact stepsTo_segTwo hc hl (by simpa using h1) hm h2 hcst h3 h4 h5 (segFree_front pc)

/-- The software `exp2` instances match their templates. -/
theorem sw_matches : [2121, 2152, 2179, 2200, 2227, 2248, 2301, 2322, 2349, 2370, 2397, 2418,
    3136, 3167, 3194, 3215, 3242, 3263, 3316, 3337, 3364, 3385, 3412, 3433].map
      (Assumption.cuteExp2.matchAt kernel) =
    [some m2121, some m2152, some m2179, some m2200, some m2227, some m2248, some m2301,
      some m2322, some m2349, some m2370, some m2397, some m2418, some m3136, some m3167,
      some m3194, some m3215, some m3242, some m3263, some m3316, some m3337, some m3364,
      some m3385, some m3412, some m3433] := by
  kernel_rfl


/-! ## 8. The register names of the floating families as numbers -/

/-- The first tile's selected halves as numbers. -/
@[expose] def halfRegs : List Nat :=
  [1237, 1239, 1243, 1245, 1249, 1251, 1255, 1257, 1261, 1263, 1267, 1269, 1273, 1275, 1279, 1281,
   1285, 1287, 1291, 1293, 1297, 1299, 1303, 1305, 1309, 1311, 1315, 1317, 1321, 1323, 1327, 1328,
   1333, 1335, 1339, 1341, 1345, 1347, 1351, 1353, 1357, 1359, 1363, 1365, 1369, 1371, 1375, 1377,
   1381, 1383, 1387, 1389, 1393, 1395, 1399, 1401, 1405, 1407, 1411, 1413, 1417, 1419, 1423, 1424,
   1429, 1431, 1435, 1437, 1441, 1443, 1447, 1449, 1453, 1455, 1459, 1461, 1465, 1467, 1471, 1473,
   1477, 1479, 1483, 1485, 1489, 1491, 1495, 1497, 1501, 1503, 1507, 1509, 1513, 1515, 1519, 1520,
   1525, 1527, 1531, 1533, 1537, 1539, 1543, 1545, 1549, 1551, 1555, 1557, 1561, 1563, 1567, 1569,
   1573, 1575, 1579, 1581, 1585, 1587, 1591, 1593, 1597, 1599, 1603, 1605, 1609, 1611, 1615, 1616]

/-- The probabilities as numbers. -/
@[expose] def probRegs : Bool → List Nat
  | false =>
    [408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426,
     427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445,
     1018, 1021, 1024, 1027, 446, 447, 448, 449, 450, 451, 1030, 1033, 1036, 1039, 452, 453, 454,
     455, 456, 457, 1042, 1045, 1048, 1051, 458, 459, 460, 461, 462, 463, 464, 465, 1054, 1057,
     1060, 1063, 466, 467, 468, 469, 470, 471, 1066, 1069, 1072, 1075, 472, 473, 474, 475, 476,
     477, 1078, 1081, 1084, 1087, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490,
     491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509,
     510, 511]
  | true =>
    [514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532,
     533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551,
     1981, 1984, 1987, 1990, 552, 553, 554, 555, 556, 557, 1993, 1996, 1999, 2002, 558, 559, 560,
     561, 562, 563, 2005, 2008, 2011, 2014, 564, 565, 566, 567, 568, 569, 570, 571, 2017, 2020,
     2023, 2026, 572, 573, 574, 575, 576, 577, 2029, 2032, 2035, 2038, 578, 579, 580, 581, 582,
     583, 2041, 2044, 2047, 2050, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596,
     597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615,
     616, 617]

/-- The sources of store `c` as numbers. -/
@[expose] def stRegs : Bool → Nat → List Nat
  | false, 0 =>
    [1921, 1922, 1919, 1920, 1917, 1918, 1915, 1916, 1913, 1914, 1911, 1912, 1909, 1910, 1907, 1908]
  | false, 1 =>
    [1937, 1938, 1931, 1932, 1929, 1930, 1935, 1936, 1923, 1924, 1933, 1934, 1927, 1928, 1925, 1926]
  | false, 2 =>
    [1953, 1954, 1947, 1948, 1945, 1946, 1951, 1952, 1939, 1940, 1949, 1950, 1943, 1944, 1941, 1942]
  | false, 3 =>
    [1970, 1971, 1968, 1969, 1966, 1967, 1964, 1965, 1962, 1963, 1960, 1961, 1958, 1959, 1956, 1957]
  | true, 0 =>
    [2634, 2635, 2632, 2633, 2630, 2631, 2628, 2629, 2626, 2627, 2624, 2625, 2622, 2623, 2620, 2621]
  | true, 1 =>
    [2650, 2651, 2644, 2645, 2642, 2643, 2648, 2649, 2636, 2637, 2646, 2647, 2640, 2641, 2638, 2639]
  | true, 2 =>
    [2666, 2667, 2660, 2661, 2658, 2659, 2664, 2665, 2652, 2653, 2662, 2663, 2656, 2657, 2654, 2655]
  | true, 3 =>
    [2683, 2684, 2681, 2682, 2679, 2680, 2677, 2678, 2675, 2676, 2673, 2674, 2671, 2672, 2669, 2670]
  | _, _ => []

/-- The packs split into the sources of store `c` as numbers. -/
@[expose] def cvtRegs : Bool → Nat → List Nat
  | false, 1 => [4297, 4293, 4294, 4298, 4292, 4299, 4295, 4296]
  | false, 2 => [4347, 4343, 4344, 4348, 4342, 4349, 4345, 4346]
  | false, 3 => [4350, 4351, 4352, 4353, 4354, 4355, 4356, 4357]
  | true, 1 => [4615, 4611, 4612, 4616, 4610, 4617, 4613, 4614]
  | true, 2 => [4665, 4661, 4662, 4666, 4660, 4667, 4663, 4664]
  | true, 3 => [4668, 4669, 4670, 4671, 4672, 4673, 4674, 4675]
  | _, _ => []

theorem regs_fam : (List.range 128).map rHalf = halfRegs ∧
    (List.range 128).map (rProb false) = probRegs false ∧
    (List.range 128).map (rProb true) = probRegs true ∧
    (∀ lp : Bool, ∀ c : Fin 4, (List.range 16).map (rSt lp c) = stRegs lp c.val) ∧
    (∀ lp : Bool, ∀ c : Fin 4, 0 < c.val →
      (List.range 8).map (rCvt lp c) = cvtRegs lp c.val) := by
  decide +kernel

end Arith

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
