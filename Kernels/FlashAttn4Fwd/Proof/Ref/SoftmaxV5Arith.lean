-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Ops
public import Lemmas.V5.Step.Combinators
public import Lemmas.Arith.CeilDiv
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxDef
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5
public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOpsRun
import Tactics.KernelRfl
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Tactics.PccClose

public section

/-! # The softmax warps' arithmetic sites (V5)

The sites of the softmax site machine whose step runs a floating stretch: the implicit waits of
the score loads (`ldW`: the packs of the loaded words, after the last load the row maximum), the
named barriers before the exponentials (`gen 0`, `gen 1`) and the statistics polls ending a tile
(`statsW 1`, `statsW 2`: the row sum). Each step fires the site's event, then runs the local
stretch (`StepsTo`, `ValueOpsRun`) from the registers of the state (`regTbl` and the floating
families) to the successor's, or the thread is dead where the stretch faults. -/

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
def alook (pc : Nat) : Option Instr :=
  if pc < 1536 then shardInstr Cert.Shard2.shardCode 1024 pc
  else if pc < 2048 then shardInstr Cert.Shard3.shardCode 1536 pc
  else if pc < 2560 then shardInstr Cert.Shard4.shardCode 2048 pc
  else if pc < 3072 then shardInstr Cert.Shard5.shardCode 2560 pc
  else if pc < 3584 then shardInstr Cert.Shard6.shardCode 3072 pc
  else shardInstr Cert.Shard7.shardCode 3584 pc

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

/-! ## 6. The waits of the first three loads of a tile -/

/-- The decidable facts of the wait of load `c` (`c < 3`) and the packs after it, to load
`c'`. -/
@[expose] def ldwCheck (lp : Bool) (c c' : Fin 4) : Bool :=
  oReadsB (ldRegs lp c.val) (packItems (ldPacks lp c.val)) &&
  oLocalB (packItems (ldPacks lp c.val)) &&
  (List.range (packItems (ldPacks lp c.val)).length).all
    (fun k => !Correction.segPcs.contains ((Site.ldW lp c).pc + 1 + k)) &&
  packsDisj (ldPacks lp c.val) && decide ((ldPacks lp c.val).map Prod.fst).Nodup &&
  (ldPacks lp c.val).length == 16 &&
  (List.finRange 4).all (fun c'' => !decide (c''.val < c.val) ||
    ((ldPacks lp c''.val).map Prod.fst).all fun r =>
      !(oWrites (packItems (ldPacks lp c.val))).contains r) &&
  (Site.ld lp c').pc == (Site.ldW lp c).pc + 1 + 16 && c'.val == c.val + 1

theorem ldwCheck_spec {lp : Bool} {c c' : Fin 4} (h : ldwCheck lp c c' = true) :
    oReadsB (ldRegs lp c.val) (packItems (ldPacks lp c.val)) = true ∧
    oLocalB (packItems (ldPacks lp c.val)) = true ∧
    (List.range (packItems (ldPacks lp c.val)).length).all
      (fun k => !Correction.segPcs.contains ((Site.ldW lp c).pc + 1 + k)) = true ∧
    packsDisj (ldPacks lp c.val) = true ∧ ((ldPacks lp c.val).map Prod.fst).Nodup ∧
    (ldPacks lp c.val).length = 16 ∧
    (∀ c'' : Fin 4, c''.val < c.val → ∀ i < 16,
      rPack lp c'' i ∉ oWrites (packItems (ldPacks lp c.val))) ∧
    (Site.ld lp c').pc = (Site.ldW lp c).pc + 1 + 16 ∧ c'.val = c.val + 1 := by
  simp only [ldwCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun c'' hc i hi => ?_, h8, h9⟩
  have := List.all_eq_true.mp h7 c'' (List.mem_finRange _)
  simp only [hc, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true,
    List.mem_map, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem,
    decide_eq_false_iff_not] at this
  exact this _ ⟨_, ldPacks_mem hi, rfl⟩

/-- The table of a load site's registers. -/
theorem regTbl_ld (lp : Bool) (c : Fin 4) (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.ld lp c, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.ld lp 0, i, tt, w, m, l⟩ ++
        ((if lp then tripLdTbl L g ⟨.ld lp 0, i, tt, w, m, l⟩ else []) ++
          ldAddrTbl L g lp c.val ++ stAddrTbl L g lp 0) := by
  cases lp <;> simp [regTbl, siteTbl, loopTbl, tileIdx, statsIdx, Site.tile0, tripLdTbl]

theorem regTbl_ldW (lp : Bool) (c : Fin 4) (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.ldW lp c, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.ld lp 0, i, tt, w, m, l⟩ ++
        ((if lp then tripLdTbl L g ⟨.ld lp 0, i, tt, w, m, l⟩ else []) ++
          ldAddrTbl L g lp c.val ++ stAddrTbl L g lp 0) := by
  cases lp <;> simp [regTbl, siteTbl, loopTbl, tileIdx, statsIdx, Site.tile0, tripLdTbl]

theorem ldAddrTbl_mono {lp : Bool} {c c' : Nat} (h : c ≤ c') {x : Nat × Value}
    (hx : x ∈ ldAddrTbl L g lp c') : x ∈ ldAddrTbl L g lp c := by
  simp only [ldAddrTbl, List.mem_filterMap, List.mem_finRange, true_and,
    Option.ite_none_right_eq_some, Option.some.injEq] at hx ⊢
  obtain ⟨k, hk, rfl⟩ := hx
  exact ⟨k, by omega, rfl⟩

theorem regTbl_ld_sub {lp : Bool} {c c' : Fin 4} (h : c.val ≤ c'.val) {i tt : Nat}
    {w : Nat → Value} {m l : Value} :
    ∀ x ∈ regTbl L g ⟨.ld lp c', i, tt, w, m, l⟩,
      x ∈ regTbl L g ⟨.ldW lp c, i, tt, w, m, l⟩ := by
  intro x hx
  rw [regTbl_ld] at hx
  rw [regTbl_ldW]
  simp only [List.mem_append] at hx ⊢
  rcases hx with hx | (hx | hx) | hx
  · exact .inl hx
  · exact .inr (.inl (.inl hx))
  · exact .inr (.inl (.inr (ldAddrTbl_mono h hx)))
  · exact .inr (.inr hx)

/-- **The wait of load `c < 3`**: the packs of its words reach load `c'` when the words have
four bytes (`WaitOk`); otherwise the thread is dead. -/
theorem step_ldW_lt (lp : Bool) (c c' : Fin 4) (hc : c.val < 3) (hk : ldwCheck lp c c' = true)
    (hcode : (List.range (packItems (ldPacks lp c.val)).length).map
      (fun k => alook ((Site.ldW lp c).pc + 1 + k)) =
        (packItems (ldPacks lp c.val)).map (fun it => some ⟨none, it.op⟩))
    (haf : ∀ d, afterLoad lp c d = { d with site := .ld lp c' })
    (hval : ∀ d : D, (List.range 32).map (fun j => valueOf L g d ((ldRegs lp c.val).getD j 0)) =
      (List.range 32).map (fun j => d.w (32 * c.val + j)))
    (hkeys : ∀ d : D, ((regTbl L g { d with site := .ld lp c' }).map Prod.fst).all
      (fun r => !(oWrites (packItems (ldPacks lp c.val))).contains r) = true)
    (d : D) (hs : d.site = .ldW lp c) : (machine L g).StepAt d := by
  obtain ⟨hor, hol, hfree, hdisj, hnd, hlen, hfr, hpc', hc'⟩ := ldwCheck_spec hk
  have hpc : d.site.pc = (Site.ld lp c).pc := by rw [hs]; cases lp <;> rfl
  have hval' : ∀ j < 32, valueOf L g d (rWord lp c j) = d.w (32 * c.val + j) := by
    intro j hj
    have := congrArg (fun l => l.getD j (b32 0)) (hval d)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some] at this
    rw [rWord_eq hj, List.getD_eq_getElem?_getD]
    exact this
  refine stepAt_ldWait (by rw [hpc]; exact code_ld lp c) (by rw [hpc]; exact wait_ld lp c)
    (by rw [hs]; simp [Site.sub]) ?_
  intro t hat hi
  have hfam := atD_fam hat
  rw [FamRegs, hs] at hfam
  obtain ⟨hpack, hword⟩ := hfam
  refine postR_of_stepsTo (d' := { d with site := .ld lp c' })
    (stepsTo_orun (L := L) (g := g) (pc := (Site.ldW lp c).pc + 1) (dom := ldRegs lp c.val)
      (V := valueOf L g d) (oCodeB_of hcode) hor (oReq_packs _ _) hol
      (orules_asms _ _ hfree))
    (by simp [PTX.next, atD_pc hat, hpc]; cases lp <;> rfl) rfl
    (by simpa [PTX.next] using atD_acc hat)
    (by simpa [PTX.next] using atD_fault hat) ?_ ?_ ?_ ?_
  · intro r hr
    rw [← (regs_ld lp c).1] at hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have hj' := List.mem_range.mp hj
    rw [hval' j hj']
    exact hword ⟨j, hj'⟩
  · have hiff : WaitOk L g lp c d ↔ oCond (valueOf L g d) (packItems (ldPacks lp c.val)) := by
      rw [waitOk_lt hc, valueEx_nil, oCond_packs _ _ hdisj]
    simp only [next, hs, haf]
    exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _ hiff
      rfl rfl
  · intro t' h1 h2 h3 h4 hfr' hdom _
    obtain ⟨s, i, tt, w, m, l⟩ := d
    simp only at hs; subst hs
    refine ⟨by rw [h1, hpc']; simp [packItems, hlen], h2, h3, h4, ?_, ?_⟩
    · exact regsHold_frame (atD_regs hat) (regTbl_ld_sub (by omega))
        (keys_frame (hkeys _) fun r hr => hfr' r hr)
    · show PackRegs lp c'.val _ t'
      intro c'' hc'' k
      rcases Nat.lt_or_ge c''.val c.val with hlt | hge
      · rw [hfr' _ (hfr c'' hlt k.val k.isLt)]
        exact hpack c'' hlt k
      · obtain rfl : c'' = c := Fin.ext (by omega)
        have hmem := ldPacks_mem (lp := lp) (c := c'') k.isLt
        have hw' : rPack lp c'' k.val ∈ oWrites (packItems (ldPacks lp c''.val)) := by
          simp only [oWrites, packItems, List.flatMap_map, List.mem_flatMap, OItem.writes,
            List.mem_singleton]
          exact ⟨_, hmem, rfl⟩
        rw [hdom _ (List.mem_append_left _ hw'), oFinal_packs _ _ hdisj hnd _ hmem,
          hval' _ (by omega), hval' _ (by omega)]
        simp only [packV]
        congr 3 <;> omega
  · intro _
    exact inv_site hi rfl rfl rfl (by rw [hs]; cases lp <;> rfl) (by rw [hs]; cases lp <;> rfl)
      (by rw [hs]; cases lp <;> rfl) (by simp) (by simp) (by simp)

/-- The waits of the first three loads of each tile. -/
theorem step_ldW_lt_all (lp : Bool) (c : Fin 4) (hc : c.val < 3) (d : D)
    (hs : d.site = .ldW lp c) : (machine L g).StepAt d := by
  cases lp <;> rcases fin4_cases c with rfl | rfl | rfl | rfl
  · exact step_ldW_lt false 0 1 hc (by decide +kernel) (by kernel_rfl) (fun _ => rfl)
      (fun _ => by kernel_rfl) (fun d => by ar_keys [regTbl_ld, loopTbl, tripLdTbl]) d hs
  · exact step_ldW_lt false 1 2 hc (by decide +kernel) (by kernel_rfl) (fun _ => rfl)
      (fun _ => by kernel_rfl) (fun d => by ar_keys [regTbl_ld, loopTbl, tripLdTbl]) d hs
  · exact step_ldW_lt false 2 3 hc (by decide +kernel) (by kernel_rfl) (fun _ => rfl)
      (fun _ => by kernel_rfl) (fun d => by ar_keys [regTbl_ld, loopTbl, tripLdTbl]) d hs
  · exact absurd hc (by decide)
  · exact step_ldW_lt true 0 1 hc (by decide +kernel) (by kernel_rfl) (fun _ => rfl)
      (fun _ => by kernel_rfl) (fun d => by ar_keys [regTbl_ld, loopTbl, tripLdTbl]) d hs
  · exact step_ldW_lt true 1 2 hc (by decide +kernel) (by kernel_rfl) (fun _ => rfl)
      (fun _ => by kernel_rfl) (fun d => by ar_keys [regTbl_ld, loopTbl, tripLdTbl]) d hs
  · exact step_ldW_lt true 2 3 hc (by decide +kernel) (by kernel_rfl) (fun _ => rfl)
      (fun _ => by kernel_rfl) (fun d => by ar_keys [regTbl_ld, loopTbl, tripLdTbl]) d hs
  · exact absurd hc (by decide)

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

/-! ## 9. The first tile's exponentials -/

/-- The registers the first tile's exponentials read. -/
@[expose] def exp0Dom : List Nat := [3901, 1682, 4109] ++ halfRegs

theorem exp0A_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g 1863 exp0Dom V exp0A :=
  ⟨run_ok (by kernel_rfl) (by decide +kernel), trivial⟩

theorem sw_match_list : Assumption.cuteExp2.matchAt kernel 2121 = some m2121 ∧
    Assumption.cuteExp2.matchAt kernel 2152 = some m2152 ∧
    Assumption.cuteExp2.matchAt kernel 2179 = some m2179 ∧
    Assumption.cuteExp2.matchAt kernel 2200 = some m2200 ∧
    Assumption.cuteExp2.matchAt kernel 2227 = some m2227 ∧
    Assumption.cuteExp2.matchAt kernel 2248 = some m2248 ∧
    Assumption.cuteExp2.matchAt kernel 2301 = some m2301 ∧
    Assumption.cuteExp2.matchAt kernel 2322 = some m2322 ∧
    Assumption.cuteExp2.matchAt kernel 2349 = some m2349 ∧
    Assumption.cuteExp2.matchAt kernel 2370 = some m2370 ∧
    Assumption.cuteExp2.matchAt kernel 2397 = some m2397 ∧
    Assumption.cuteExp2.matchAt kernel 2418 = some m2418 ∧
    Assumption.cuteExp2.matchAt kernel 3136 = some m3136 ∧
    Assumption.cuteExp2.matchAt kernel 3167 = some m3167 ∧
    Assumption.cuteExp2.matchAt kernel 3194 = some m3194 ∧
    Assumption.cuteExp2.matchAt kernel 3215 = some m3215 ∧
    Assumption.cuteExp2.matchAt kernel 3242 = some m3242 ∧
    Assumption.cuteExp2.matchAt kernel 3263 = some m3263 ∧
    Assumption.cuteExp2.matchAt kernel 3316 = some m3316 ∧
    Assumption.cuteExp2.matchAt kernel 3337 = some m3337 ∧
    Assumption.cuteExp2.matchAt kernel 3364 = some m3364 ∧
    Assumption.cuteExp2.matchAt kernel 3385 = some m3385 ∧
    Assumption.cuteExp2.matchAt kernel 3412 = some m3412 ∧
    Assumption.cuteExp2.matchAt kernel 3433 = some m3433 := by
  have h := sw_matches
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact h

theorem exp0B_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop 1863 exp0A) (pspec.chainDom exp0Dom exp0A) (pspec.chainV V exp0A) exp0B := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := sw_match_list
  exact ⟨sw_ok h1 (by decide +kernel) (.inl rfl),
    sw_ok h2 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h3 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h4 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h5 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h6 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩), trivial⟩

theorem exp0C1_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop 1863 exp0A) exp0B)
    (pspec.chainDom (pspec.chainDom exp0Dom exp0A) exp0B)
    (pspec.chainV (pspec.chainV V exp0A) exp0B) (exp0C.take 4) := by
  obtain ⟨-, -, -, -, -, -, h1, h2, -⟩ := sw_match_list
  exact ⟨run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h1 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h2 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel), trivial⟩

theorem exp0C2_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop (pspec.chainStop 1863 exp0A) exp0B) (exp0C.take 4))
    (pspec.chainDom (pspec.chainDom (pspec.chainDom exp0Dom exp0A) exp0B) (exp0C.take 4))
    (pspec.chainV (pspec.chainV (pspec.chainV V exp0A) exp0B) (exp0C.take 4))
    (exp0C.drop 4) := by
  obtain ⟨-, -, -, -, -, -, -, -, h3, h4, h5, h6, -⟩ := sw_match_list
  exact ⟨sw_ok h3 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h4 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h5 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h6 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩), trivial⟩

theorem exp0C_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop 1863 exp0A) exp0B)
    (pspec.chainDom (pspec.chainDom exp0Dom exp0A) exp0B)
    (pspec.chainV (pspec.chainV V exp0A) exp0B) exp0C := by
  rw [← List.take_append_drop 4 exp0C]
  exact pspec.chainOk_append _ _ _ _ _ (exp0C1_ok V) (exp0C2_ok V)

theorem exp0D_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop (pspec.chainStop 1863 exp0A) exp0B) exp0C)
    (pspec.chainDom (pspec.chainDom (pspec.chainDom exp0Dom exp0A) exp0B) exp0C)
    (pspec.chainV (pspec.chainV (pspec.chainV V exp0A) exp0B) exp0C) exp0D :=
  ⟨run_ok (by kernel_rfl) (by decide +kernel), trivial⟩

theorem exp0_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g 1863 exp0Dom V exp0Pieces :=
  pspec.chainOk_append _ _ _ _ _ (exp0A_ok V) (pspec.chainOk_append _ _ _ _ _ (exp0B_ok _)
    (pspec.chainOk_append _ _ _ _ _ (exp0C_ok _) (exp0D_ok _)))

theorem exp0_probs (d : D) : (probRegs false).map (chainV (valueOf L g d) exp0Pieces) =
    (List.range 128).map (p0V L d) := by
  kernel_rfl

theorem exp0_st (d : D) : (stRegs false 0).map (chainV (valueOf L g d) exp0Pieces) =
    (List.range 16).map (stV L false d 0) := by
  kernel_rfl

theorem exp0_cvt (d : D) :
    (cvtRegs false 1).map (chainV (valueOf L g d) exp0Pieces) =
      (List.range 8).map (fun m => cvtPackV L false d (8 * 1 + m)) ∧
    (cvtRegs false 2).map (chainV (valueOf L g d) exp0Pieces) =
      (List.range 8).map (fun m => cvtPackV L false d (8 * 2 + m)) ∧
    (cvtRegs false 3).map (chainV (valueOf L g d) exp0Pieces) =
      (List.range 8).map (fun m => cvtPackV L false d (8 * 3 + m)) :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

theorem exp0_in (d : D) : halfRegs.map (valueOf L g d) = (List.range 128).map d.w ∧
    valueOf L g d 3901 = scaleV L ∧ valueOf L g d 1682 = mSel d.m ∧
    valueOf L g d 4109 = joinValue (scaleV L) (scaleV L) :=
  ⟨by kernel_rfl, rfl, rfl, rfl⟩

/-- The decidable facts of the end of the first tile's exponentials. -/
theorem exp0_end : pspec.chainStop 1863 exp0Pieces = (Site.pst false 0).pc ∧
    (probRegs false).all ((pspec.chainDom exp0Dom exp0Pieces).contains ·) = true ∧
    (stRegs false 0).all ((pspec.chainDom exp0Dom exp0Pieces).contains ·) = true ∧
    (cvtRegs false 1 ++ cvtRegs false 2 ++ cvtRegs false 3).all
      ((pspec.chainDom exp0Dom exp0Pieces).contains ·) = true := by
  decide +kernel

theorem cvt_sub {l1 l2 l3 dom : List Nat}
    (h : (l1 ++ l2 ++ l3).all (dom.contains ·) = true) :
    l1.all (dom.contains ·) = true ∧ l2.all (dom.contains ·) = true ∧
      l3.all (dom.contains ·) = true := by
  simp only [List.all_append, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩


/-! ## 9b. A loop tile's exponentials -/

/-- The registers a loop tile's exponentials read. -/
@[expose] def exp1Dom : List Nat :=
  [3902, 2391] ++ (ldPacks true 0).map Prod.fst ++ (ldPacks true 1).map Prod.fst ++
    (ldPacks true 2).map Prod.fst ++ (ldPacks true 3).map Prod.fst

theorem exp1A_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g 2941 exp1Dom V exp1A :=
  ⟨run_ok (by kernel_rfl) (by decide +kernel), trivial⟩

theorem exp1B_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop 2941 exp1A) (pspec.chainDom exp1Dom exp1A) (pspec.chainV V exp1A) exp1B := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4, h5, h6, -⟩ := sw_match_list
  exact ⟨sw_ok h1 (by decide +kernel) (.inl rfl),
    sw_ok h2 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h3 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h4 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h5 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h6 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩), trivial⟩

theorem exp1C1_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop 2941 exp1A) exp1B)
    (pspec.chainDom (pspec.chainDom exp1Dom exp1A) exp1B)
    (pspec.chainV (pspec.chainV V exp1A) exp1B) (exp1C.take 4) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ := sw_match_list
  exact ⟨run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h1 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h2 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel), trivial⟩

theorem exp1C2_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop (pspec.chainStop 2941 exp1A) exp1B) (exp1C.take 4))
    (pspec.chainDom (pspec.chainDom (pspec.chainDom exp1Dom exp1A) exp1B) (exp1C.take 4))
    (pspec.chainV (pspec.chainV (pspec.chainV V exp1A) exp1B) (exp1C.take 4))
    (exp1C.drop 4) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h3, h4, h5, h6⟩ :=
    sw_match_list
  exact ⟨sw_ok h3 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h4 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h5 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h6 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩), trivial⟩

theorem exp1C_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop 2941 exp1A) exp1B)
    (pspec.chainDom (pspec.chainDom exp1Dom exp1A) exp1B)
    (pspec.chainV (pspec.chainV V exp1A) exp1B) exp1C := by
  rw [← List.take_append_drop 4 exp1C]
  exact pspec.chainOk_append _ _ _ _ _ (exp1C1_ok V) (exp1C2_ok V)

theorem exp1D_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop (pspec.chainStop 2941 exp1A) exp1B) exp1C)
    (pspec.chainDom (pspec.chainDom (pspec.chainDom exp1Dom exp1A) exp1B) exp1C)
    (pspec.chainV (pspec.chainV (pspec.chainV V exp1A) exp1B) exp1C) exp1D :=
  ⟨run_ok (by kernel_rfl) (by decide +kernel), trivial⟩

theorem exp1_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g 2941 exp1Dom V exp1Pieces :=
  pspec.chainOk_append _ _ _ _ _ (exp1A_ok V) (pspec.chainOk_append _ _ _ _ _ (exp1B_ok _)
    (pspec.chainOk_append _ _ _ _ _ (exp1C_ok _) (exp1D_ok _)))

theorem exp1_probs (d : D) : (probRegs true).map (chainV (valueOf L g d) exp1Pieces) =
    (List.range 128).map (p1V L d) := by
  kernel_rfl

theorem exp1_st (d : D) : (stRegs true 0).map (chainV (valueOf L g d) exp1Pieces) =
    (List.range 16).map (stV L true d 0) := by
  kernel_rfl

theorem exp1_cvt (d : D) :
    (cvtRegs true 1).map (chainV (valueOf L g d) exp1Pieces) =
      (List.range 8).map (fun m => cvtPackV L true d (8 * 1 + m)) ∧
    (cvtRegs true 2).map (chainV (valueOf L g d) exp1Pieces) =
      (List.range 8).map (fun m => cvtPackV L true d (8 * 2 + m)) ∧
    (cvtRegs true 3).map (chainV (valueOf L g d) exp1Pieces) =
      (List.range 8).map (fun m => cvtPackV L true d (8 * 3 + m)) :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

theorem exp1_in (d : D) :
    ((ldPacks true 0).map Prod.fst).map (valueOf L g d) = (List.range 16).map (packV d.w 0) ∧
    ((ldPacks true 1).map Prod.fst).map (valueOf L g d) = (List.range 16).map (packV d.w 1) ∧
    ((ldPacks true 2).map Prod.fst).map (valueOf L g d) = (List.range 16).map (packV d.w 2) ∧
    ((ldPacks true 3).map Prod.fst).map (valueOf L g d) = (List.range 16).map (packV d.w 3) ∧
    valueOf L g d 3902 = scaleV L ∧ valueOf L g d 2391 = mExpV L d :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, rfl, rfl⟩

/-- The decidable facts of the end of a loop tile's exponentials. -/
theorem exp1_end : pspec.chainStop 2941 exp1Pieces = (Site.pst true 0).pc ∧
    (probRegs true).all ((pspec.chainDom exp1Dom exp1Pieces).contains ·) = true ∧
    (stRegs true 0).all ((pspec.chainDom exp1Dom exp1Pieces).contains ·) = true ∧
    (cvtRegs true 1 ++ cvtRegs true 2 ++ cvtRegs true 3).all
      ((pspec.chainDom exp1Dom exp1Pieces).contains ·) = true := by
  decide +kernel

/-! ## 10. Integer pieces of paths (evaluated) -/

/-- The path through the given PCs, from the shards. -/
@[expose] def apath (pcs : List Nat) : List (Nat × Instr) :=
  pcs.map fun pc => (pc, (alook pc).getD ⟨none, .ret⟩)

open Lean Meta in
dsimproc_decl reduceAPath (apath _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

theorem apath_table {pcs : List Nat} (h : (pcs.all fun pc => (alook pc).isSome) = true) :
    checkCodeTable kernel (apath pcs) := by
  induction pcs with
  | nil => rfl
  | cons pc pcs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h.1
    simp only [apath, List.map_cons, checkCodeTable, List.cons.injEq, hi, Option.getD_some]
    exact ⟨alook_code hi, ih h.2⟩

/-- The registers the instructions at `pcs` write. -/
@[expose] def apathW (pcs : List Nat) : List Nat :=
  (apath pcs).flatMap fun p => instrWrites p.2

open Lean Meta in
dsimproc_decl reduceAPathW (apathW _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

/-- A piece of a path between register facts. -/
@[expose] def ASeg (L : Launch) (g : Nat) (pc : Nat) (pcs : List Nat) (F : List (Nat × Value))
    (stop : Nat) (G : List (Nat × Value)) : Prop :=
  ∀ (regs : Nat → Option Value) (cf : Option Bool), Holds regs F → ∃ t',
    execPath asms L g (apath pcs) ⟨pc, regs, cf, 0, [], none⟩ = some t' ∧ t'.pc = stop ∧
      t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧ Holds t'.regs G ∧
      ∀ r, r ∉ apathW pcs → r ∉ F.map Prod.fst → t'.regs r = regs r

/-- Prove a piece by evaluation (`seg_run` of the softmax steps, over the shards). -/
macro "ar_seg_run" " [" ts:Lean.Parser.Tactic.simpLemma,* "]"
    " [" ns:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro regs cf hF
  rw [← toRegsOver_eq_of_holds hF]
  refine ⟨?tt, ?run, ?pc, ?sub, ?acc, ?flt, ?holds, ?frame⟩
  case run =>
    simp only [reduceAPath]
    pcc_unroll_run [$ts,*]
  case pc => rfl
  case sub => rfl
  case acc => rfl
  case flt => rfl
  case holds =>
    simp only [Holds, and_true]
    try and_intros
    all_goals (try dsimp only [TState.regs])
    all_goals sm_read [$ts,*]
    all_goals first | with_reducible rfl | sm_nf [$ns,*]
  case frame =>
    intro r hr hrF
    simp only [reduceAPathW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hr hrF
    try dsimp only [TState.regs]
    try simp only [PTX.next, PTX.V5.Cert.setReg_mk_toRegsOver, PTX.V5.Tactics.reduceInsReg,
      PTX.V5.Cert.next_mk, PTX.V5.Cert.skip_mk]
    all_goals simp only [PTX.V5.Cert.toRegsOver_cons, PTX.V5.Cert.toRegsOver_nil]
    all_goals simp (disch := omega) only [beq_eq_false_iff_ne.mpr, Bool.false_eq_true,
      ↓reduceIte]))

/-- A piece from a concrete state, as local steps. -/
theorem aseg_steps {pc stop : Nat} {pcs : List Nat} {F G : List (Nat × Value)}
    (h : ASeg L g pc pcs F stop G) (ht : (pcs.all fun pc => (alook pc).isSome) = true)
    {t : TState} (hpc : t.pc = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hf : t.fault = none)
    (hF : Holds t.regs F) : ∃ t', run kernel asms L g (apath pcs).length t = some t' ∧
      t'.pc = stop ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧ Holds t'.regs G ∧
      ∀ r, r ∉ apathW pcs → r ∉ F.map Prod.fst → t'.regs r = t.regs r := by
  obtain ⟨pc0, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hsub hacc hf hF
  subst hpc hsub hacc hf
  obtain ⟨t', e, h1⟩ := h regs cf hF
  exact ⟨t', runPath_generic (apath_table ht) e, h1⟩

theorem apath_append (a b : List Nat) : apath (a ++ b) = apath a ++ apath b :=
  List.map_append ..

theorem apathW_append (a b : List Nat) : apathW (a ++ b) = apathW a ++ apathW b := by
  simp [apathW, apath_append]

theorem ASeg.comp {pc mid stop : Nat} {p q : List Nat} {F G H : List (Nat × Value)}
    (h1 : ASeg L g pc p F mid G) (h2 : ASeg L g mid q G stop H)
    (hG : ∀ r ∈ G.map Prod.fst, r ∉ apathW p → r ∈ F.map Prod.fst) :
    ASeg L g pc (p ++ q) F stop H := by
  intro regs cf hF
  obtain ⟨t1, e1, hpc, hsub, hacc, hf, hG1, fr1⟩ := h1 regs cf hF
  obtain ⟨pc1, regs1, cf1, sub1, acc1, f1⟩ := t1
  simp only at hpc hsub hacc hf; subst hpc hsub hacc hf
  obtain ⟨t2, e2, hpc2, hsub2, hacc2, hf2, hH, fr2⟩ := h2 regs1 cf1 hG1
  refine ⟨t2, by rw [apath_append, execPath_append, e1, Option.bind_some, e2], hpc2, hsub2,
    hacc2, hf2, hH, fun r hr hrF => ?_⟩
  rw [apathW_append, List.mem_append, not_or] at hr
  have hrG : r ∉ G.map Prod.fst := fun hm => hrF (hG r hm hr.1)
  rw [fr2 r hr.2 hrG]; exact fr1 r hr.1 hrF

/-- A piece from more registers, to fewer. -/
theorem ASeg.mono {pc stop : Nat} {p : List Nat} {F F' G G' : List (Nat × Value)}
    (h : ASeg L g pc p F stop G) (hF : ∀ x ∈ F, x ∈ F') (hG : ∀ x ∈ G', x ∈ G) :
    ASeg L g pc p F' stop G' := by
  intro regs cf hF'
  obtain ⟨t', e, h1, h2, h3, h4, hG1, fr⟩ := h regs cf (holds_sub hF' hF)
  refine ⟨t', e, h1, h2, h3, h4, holds_sub hG1 hG, fun r hr hrF => fr r hr fun hm => hrF ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact List.mem_map.mpr ⟨x, hF x hx, rfl⟩

/-- The registers of `G` are written by `p` or held in `F` (checked by the kernel). -/
@[expose] def akeysOk (p : List Nat) (F G : List (Nat × Value)) : Bool :=
  (G.map Prod.fst).all fun r => (apathW p).contains r || (F.map Prod.fst).contains r

theorem akeysOk_spec {p : List Nat} {F G : List (Nat × Value)} (h : akeysOk p F G = true) :
    ∀ r ∈ G.map Prod.fst, r ∉ apathW p → r ∈ F.map Prod.fst := by
  intro r hr hw
  have := List.all_eq_true.mp h r hr
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  exact this.resolve_left hw

/-! ## Register names

The scalar registers the integer pieces below hold, named after the instructions that read or
write them (`SoftmaxDef`: `rTilePar`, `rTrip`, ...; `waitP`; checked by `aregs_eq`). The names
are local notations for the literals, so the pieces' statements keep the literal indices their
users (`SoftmaxV5Steps`) reduce by `omega`. -/

/-- The parities of the score and statistics polls, the trip, `n - 1`, the warp index. -/
local notation "aTilePar" => (3935 : Nat)
local notation "aStatsPar" => (3934 : Nat)
local notation "aTrip" => (3931 : Nat)
local notation "aTripsM1" => (404 : Nat)
local notation "aWarp" => (336 : Nat)
/-- The stage's row base and the thread index. -/
local notation "aRow0" => (2053 : Nat)
local notation "aTid" => (2054 : Nat)
/-- A loop trip's Tensor Memory addresses (loads `0 … 3`, stores `1`, `3`). -/
local notation "aLd0" => (2057 : Nat)
local notation "aLd1" => (2059 : Nat)
local notation "aLd2" => (2060 : Nat)
local notation "aLd3" => (2058 : Nat)
local notation "aSt1" => (2062 : Nat)
local notation "aSt3" => (2061 : Nat)
/-- The tests `n ≤ 1` (after the first tile) and `t + 2 < n` (after a loop tile). -/
local notation "aNoLoop" => (278 : Nat)
local notation "aLoopT" => (286 : Nat)
/-- The results of the statistics polls ending the first tile and a loop tile. -/
local notation "aStats1P" => (5568 : Nat)
local notation "aStats2P" => (5666 : Nat)

private theorem aregs_eq : rTilePar = aTilePar ∧ rStatsPar = aStatsPar ∧ rTrip = aTrip ∧
    rTripsM1 = aTripsM1 ∧ rWarp = aWarp ∧ rRow0 = aRow0 ∧ rTid = aTid ∧
    rLdAddr true 0 = aLd0 ∧ rLdAddr true 1 = aLd1 ∧ rLdAddr true 2 = aLd2 ∧
    rLdAddr true 3 = aLd3 ∧ rStAddr true 1 = aSt1 ∧ rStAddr true 3 = aSt3 ∧
    rNoLoop = aNoLoop ∧ dstAt (Site.pc .lSt - 10) = aLoopT ∧
    waitP (Site.pc (.statsW 1)) = aStats1P ∧ waitP (Site.pc (.statsW 2)) = aStats2P := by
  decide +kernel

theorem xor1 (a : Nat) : a % 2 ^^^ 1 = (a + 1) % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h]
  · have : (0 : Nat) ^^^ 1 = 1 := rfl
    omega
  · have : (1 : Nat) ^^^ 1 = 0 := rfl
    omega

theorem xor1' (a : Nat) : a % 2 % 18446744073709551616 ^^^ 1 = (a + 1) % 2 := by
  rw [Nat.mod_eq_of_lt (a := a % 2) (by omega)]
  exact xor1 a

theorem sw1_a : ASeg L g 2575 [2575] [(aStats1P, .pred true)] 2577 [(aStats1P, .pred true)] := by
  ar_seg_run [] []

theorem xor1'' (a : Nat) : a % 2 % 4294967296 ^^^ 1 = (a + 1) % 2 := by
  rw [Nat.mod_eq_of_lt (a := a % 2) (by omega)]
  exact xor1 a

theorem sw1_b (hT : ¬ trips L ≤ 1) (x : Nat) :
    ASeg L g 2706 [2706, 2707, 2708]
      [(aTilePar, b32 (x % 2)), (aNoLoop, .pred (decide (trips L ≤ 1)))]
      2709 [(aTilePar, b32 ((x + 1) % 2)), (aTrip, b32 0)] := by
  have hd : decide (trips L ≤ 1) = false := by simp [hT]
  simp only [hd]
  ar_seg_run [] [xor1, xor1', xor1'']

/-- One local instruction writing one register, as a piece. -/
theorem aseg_one {pc d : Nat} {op : Op} {F : List (Nat × Value)} {v : Value}
    (hc : alook pc = some ⟨none, op⟩) (hloc : op.isLocal = true)
    (hx : ∀ regs cf, Holds regs F → execLocalA asms L g ⟨pc, regs, cf, 0, [], none⟩ op =
      .ok (PTX.next (setReg ⟨pc, regs, cf, 0, [], none⟩ d v)))
    (hw : apathW [pc] = [d]) (hd : d ∉ F.map Prod.fst) :
    ASeg L g pc [pc] F (pc + 1) ((d, v) :: F) := by
  intro regs cf hF
  refine ⟨PTX.next (setReg ⟨pc, regs, cf, 0, [], none⟩ d v), ?_, rfl, rfl, rfl, rfl,
    ⟨?_, holds_frame hF fun r hr => ?_⟩, fun r hr _ => ?_⟩
  · simp only [apath, List.map, hc, Option.getD_some]
    exact execPath_step rfl (execInstr_unguarded rfl hloc (hx regs cf hF)) rfl
  · simp [PTX.next, setReg]
  · have : r ≠ d := fun h => hd (h ▸ hr)
    simp [PTX.next, setReg, this]
  · rw [hw] at hr
    have : r ≠ d := fun h => hr (by simp [h])
    simp [PTX.next, setReg, this]

/-- The load of the scale parameter, as a piece. -/
theorem aseg_scale (hpre : Pre P L mem0) {pc dd : Nat} {F : List (Nat × Value)} {a : MemAccess}
    (hc : alook pc = some ⟨none, .mem a⟩) (hloc : (Op.mem a).isLocal = true)
    (hb : a.addr.base = .param (param "8") false) (hr : a.regs = [dd]) (hwd : a.elem.width = 32)
    (he : a.ext = .same) (hrule : (Op.mem a).rule = some .threadMove)
    (hs : pc ∉ Correction.segPcs) (hw : apathW [pc] = [dd]) (hd : dd ∉ F.map Prod.fst) :
    ASeg L g pc [pc] F (pc + 1) ((dd, scaleV L) :: F) := by
  obtain ⟨bits, -, hp, -⟩ := hpre.paramScale
  refine aseg_one hc hloc (fun regs cf _ => ?_) hw hd
  rw [Correction.local_core hs rfl rfl]
  simp [execLocal, hrule, execMove, hb, hr, hwd, he, hp, scaleV, MemExt.extendBits, pure,
    Except.pure]

theorem sw_scale (hpre : Pre P L mem0) {F : List (Nat × Value)} (hd : 3902 ∉ F.map Prod.fst) :
    ASeg L g 2709 [2709] F 2710 ((3902, scaleV L) :: F) :=
  aseg_scale hpre (a := scaleLd 3902) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide)
    (by decide +kernel) hd

theorem sw1_t (hT : trips L ≤ 1) (x : Nat) :
    ASeg L g 2706 [2706, 2707] [(aTilePar, b32 (x % 2)), (aNoLoop, .pred (decide (trips L ≤ 1)))]
      3729 [(aTilePar, b32 ((x + 1) % 2))] := by
  have hd : decide (trips L ≤ 1) = true := by simp [hT]
  simp only [hd]
  ar_seg_run [] [xor1, xor1', xor1'']

/-- The loop trip's registers from the stage's row: the score barrier, the row base, the thread
index and the Tensor Memory addresses. -/
theorem loop_tail1 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : 3 < warpOf L g) :
    ASeg L g 2710 (List.range' 2710 15) [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] 2725
      [(1980, Prologue.sb L (128 + 8 * stOf L g)), (aRow0, b32 (128 * stOf L g)),
        (aTid, b32 (tidOf L g)), (aLd0, b32 (tmem L g 0)), (aLd3, b32 (tmem L g 96)),
        (aLd1, b32 (tmem L g 32)), (aLd2, b32 (tmem L g 64)), (aSt3, b32 (tmem L g 112)),
        (aSt1, b32 (tmem L g 80)), (aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  ar_seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, tidOf, h3, hb, ← hwo]

theorem loop_tail0 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : ¬ 3 < warpOf L g) :
    ASeg L g 2710 (List.range' 2710 15) [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] 2725
      [(1980, Prologue.sb L (128 + 8 * stOf L g)), (aRow0, b32 (128 * stOf L g)),
        (aTid, b32 (tidOf L g)), (aLd0, b32 (tmem L g 0)), (aLd3, b32 (tmem L g 96)),
        (aLd1, b32 (tmem L g 32)), (aLd2, b32 (tmem L g 64)), (aSt3, b32 (tmem L g 112)),
        (aSt1, b32 (tmem L g 80)), (aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  ar_seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, tidOf, h3, hb, ← hwo]

/-- The address of the thread's statistics word. -/
theorem lst1 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : 3 < warpOf L g) :
    ASeg L g 3729 (List.range' 3729 7) [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] 3736
      [(2699, Prologue.sb L (4 * tidOf L g)), (aWarp, b32 (warpOf L g)),
        (337, Prologue.sb L 0)] := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  ar_seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, tidOf, h3, hb, ← hwo]

theorem lst0 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : ¬ 3 < warpOf L g) :
    ASeg L g 3729 (List.range' 3729 7) [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] 3736
      [(2699, Prologue.sb L (4 * tidOf L g)), (aWarp, b32 (warpOf L g)),
        (337, Prologue.sb L 0)] := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  ar_seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, tidOf, h3, hb, ← hwo]

/-- A failed statistics poll returns to the poll. -/
theorem sw1_f :
    ASeg L g 2575 [2575, 2576] [(aStats1P, .pred false)] 2574 [(aStats1P, .pred false)] := by
  ar_seg_run [] []

theorem sw2_f :
    ASeg L g 3588 [3588, 3589] [(aStats2P, .pred false)] 3587 [(aStats2P, .pred false)] := by
  ar_seg_run [] []

theorem sw2_a : ASeg L g 3588 [3588] [(aStats2P, .pred true)] 3590 [(aStats2P, .pred true)] := by
  ar_seg_run [] []

/-- After a loop tile's row sum: the parities, the trip and the loop test. -/
theorem sw2_b (x y t n : Nat) (ht : t + 1 < n) (hn : n < 2 ^ 31) :
    ASeg L g 3723 (List.range' 3723 4)
      [(aStatsPar, b32 (x % 2)), (aTrip, b32 t), (aTilePar, b32 (y % 2)), (aTripsM1, b32 (n - 1))]
      3727 [(aStatsPar, b32 ((x + 1) % 2)), (aTrip, b32 (t + 1)),
        (aTilePar, b32 ((y + 1) % 2)), (aLoopT, .pred (decide (t + 2 < n)))] := by
  ar_seg_run [] [xor1, xor1', xor1'']

theorem sw2_c (hT : t + 2 < n) :
    ASeg L g 3728 [3728] [(aLoopT, .pred (decide (t + 2 < n)))] 2709 [] := by
  have hd : decide (t + 2 < n) = true := by simp [hT]
  simp only [hd]
  ar_seg_run [] []

theorem sw2_d (hT : ¬ t + 2 < n) :
    ASeg L g 3728 [3728] [(aLoopT, .pred (decide (t + 2 < n)))] 3729 [] := by
  have hd : decide (t + 2 < n) = false := by simp [hT]
  simp only [hd]
  ar_seg_run [] []

theorem ASeg.widen {pc stop : Nat} {p : List Nat} {F G : List (Nat × Value)}
    (h : ASeg L g pc p F stop G) (H : List (Nat × Value))
    (hH : ((H.map Prod.fst).all fun r => !(apathW p).contains r && !(F.map Prod.fst).contains r)
      = true) :
    ASeg L g pc p (F ++ H) stop (G ++ H) := by
  have hH' : ∀ r ∈ H.map Prod.fst, r ∉ apathW p ∧ r ∉ F.map Prod.fst := by
    intro r hr
    have := List.all_eq_true.mp hH r hr
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem,
      decide_eq_false_iff_not] at this
    exact this
  intro regs cf hFH
  have hF : Holds regs F := holds_sub hFH fun x hx => List.mem_append_left _ hx
  have hH2 : Holds regs H := holds_sub hFH fun x hx => List.mem_append_right _ hx
  obtain ⟨t', e, h1, h2, h3, h4, hG1, fr⟩ := h regs cf hF
  refine ⟨t', e, h1, h2, h3, h4, ?_, fun r hr hrF => fr r hr fun hm => hrF ?_⟩
  · exact holds_append.mpr ⟨hG1, holds_frame hH2 fun r hr => fr r (hH' r hr).1 (hH' r hr).2⟩
  · simp only [List.map_append, List.mem_append]; exact .inl hm

/-- The statistics word's address with the stage's selection. -/
theorem lst (hpre : Pre P L mem0) (hw : warpOf L g < 8) :
    ASeg L g 3729 (List.range' 3729 7) [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] 3736
      [(2699, Prologue.sb L (4 * tidOf L g)), (aWarp, b32 (warpOf L g)),
        (337, Prologue.sb L 0)] :=
  if h3 : 3 < warpOf L g then lst1 hpre hw h3 else lst0 hpre hw h3

theorem loop_tail (hpre : Pre P L mem0) (hw : warpOf L g < 8) :
    ASeg L g 2710 (List.range' 2710 15) [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] 2725
      [(1980, Prologue.sb L (128 + 8 * stOf L g)), (aRow0, b32 (128 * stOf L g)),
        (aTid, b32 (tidOf L g)), (aLd0, b32 (tmem L g 0)), (aLd3, b32 (tmem L g 96)),
        (aLd1, b32 (tmem L g 32)), (aLd2, b32 (tmem L g 64)), (aSt3, b32 (tmem L g 112)),
        (aSt1, b32 (tmem L g 80)), (aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] :=
  if h3 : 3 < warpOf L g then loop_tail1 hpre hw h3 else loop_tail0 hpre hw h3

/-- After the first tile's row sum, to the store of the row sum (`n ≤ 1`). -/
theorem sw1_lst (hpre : Pre P L mem0) (hw : warpOf L g < 8) (hT : trips L ≤ 1) (x : Nat) :
    ASeg L g 2706 ([2706, 2707] ++ List.range' 3729 7)
      ([(aTilePar, b32 (x % 2)), (aNoLoop, .pred (decide (trips L ≤ 1)))] ++
        [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)]) 3736
      ([(2699, Prologue.sb L (4 * tidOf L g)), (aWarp, b32 (warpOf L g)),
        (337, Prologue.sb L 0)] ++ [(aTilePar, b32 ((x + 1) % 2))]) :=
  ((sw1_t hT x).widen _ (by kernel_rfl)).comp
    (((lst hpre hw).widen [(aTilePar, b32 ((x + 1) % 2))] (by kernel_rfl)).mono
      (fun y hy => by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto) fun _ h => h)
    (akeysOk_spec (by kernel_rfl))

/-- After the first tile's row sum, to the first loop trip's score poll (`1 < n`). -/
theorem sw1_loop (hpre : Pre P L mem0) (hw : warpOf L g < 8) (hT : ¬ trips L ≤ 1) (x : Nat) :
    ASeg L g 2706 ([2706, 2707, 2708] ++ [2709] ++ List.range' 2710 15)
      ([(aTilePar, b32 (x % 2)), (aNoLoop, .pred (decide (trips L ≤ 1)))] ++
        [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)]) 2725
      ([(1980, Prologue.sb L (128 + 8 * stOf L g)), (aRow0, b32 (128 * stOf L g)),
        (aTid, b32 (tidOf L g)), (aLd0, b32 (tmem L g 0)), (aLd3, b32 (tmem L g 96)),
        (aLd1, b32 (tmem L g 32)), (aLd2, b32 (tmem L g 64)), (aSt3, b32 (tmem L g 112)),
        (aSt1, b32 (tmem L g 80)), (aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] ++
        [(aTilePar, b32 ((x + 1) % 2)), (aTrip, b32 0), (3902, scaleV L)]) :=
  (((sw1_b hT x).widen _ (by kernel_rfl)).comp (sw_scale hpre (by simp))
    (akeysOk_spec (by kernel_rfl))).comp
    (((loop_tail hpre hw).widen [(aTilePar, b32 ((x + 1) % 2)), (aTrip, b32 0), (3902, scaleV L)]
      (by kernel_rfl)).mono
      (fun y hy => by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto) fun _ h => h)
    (akeysOk_spec (by kernel_rfl))

/-- After a loop tile's row sum and the move of the new maximum, to the next trip's score poll
(`t + 2 < n`). -/
theorem sw2_loop (hpre : Pre P L mem0) (hw : warpOf L g < 8) {t n : Nat} (hT : t + 2 < n)
    (x y : Nat) :
    ASeg L g 3728 ([3728] ++ [2709] ++ List.range' 2710 15)
      ([(aLoopT, .pred (decide (t + 2 < n)))] ++ [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0),
        (aStatsPar, b32 x), (aTrip, b32 (t + 1)), (aTilePar, b32 y)]) 2725
      ([(1980, Prologue.sb L (128 + 8 * stOf L g)), (aRow0, b32 (128 * stOf L g)),
        (aTid, b32 (tidOf L g)), (aLd0, b32 (tmem L g 0)), (aLd3, b32 (tmem L g 96)),
        (aLd1, b32 (tmem L g 32)), (aLd2, b32 (tmem L g 64)), (aSt3, b32 (tmem L g 112)),
        (aSt1, b32 (tmem L g 80)), (aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] ++
        [(aStatsPar, b32 x), (aTrip, b32 (t + 1)), (aTilePar, b32 y), (3902, scaleV L)]) :=
  (((sw2_c hT).widen _ (by kernel_rfl)).comp (sw_scale hpre (by simp))
    (akeysOk_spec (by kernel_rfl))).comp
    (((loop_tail hpre hw).widen [(aStatsPar, b32 x), (aTrip, b32 (t + 1)), (aTilePar, b32 y),
      (3902, scaleV L)] (by kernel_rfl)).mono
      (fun z hz => by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto) fun _ h => h)
    (akeysOk_spec (by kernel_rfl))

/-- After a loop tile's row sum and the move of the new maximum, to the store of the row sum
(the last trip). -/
theorem sw2_lst (hpre : Pre P L mem0) (hw : warpOf L g < 8) {t n : Nat} (hT : ¬ t + 2 < n)
    (x y : Nat) :
    ASeg L g 3728 ([3728] ++ List.range' 3729 7)
      ([(aLoopT, .pred (decide (t + 2 < n)))] ++ [(aWarp, b32 (warpOf L g)), (337, Prologue.sb L 0),
        (aStatsPar, b32 x), (aTrip, b32 (t + 1)), (aTilePar, b32 y)]) 3736
      ([(2699, Prologue.sb L (4 * tidOf L g)), (aWarp, b32 (warpOf L g)),
        (337, Prologue.sb L 0)] ++ [(aStatsPar, b32 x), (aTrip, b32 (t + 1)), (aTilePar, b32 y)]) :=
  ((sw2_d hT).widen _ (by kernel_rfl)).comp
    (((lst hpre hw).widen [(aStatsPar, b32 x), (aTrip, b32 (t + 1)), (aTilePar, b32 y)]
      (by kernel_rfl)).mono
      (fun z hz => by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto) fun _ h => h)
    (akeysOk_spec (by kernel_rfl))

/-! ## 11. The row sums' runs -/

theorem sum0_code : (List.range sum0Items.length).map (fun k => alook (2577 + k)) =
    sum0Items.map (fun it => some ⟨none, it.op⟩) := by
  kernel_rfl

theorem sum1_code : (List.range sum1Items.length).map (fun k => alook (3590 + k)) =
    sum1Items.map (fun it => some ⟨none, it.op⟩) := by
  kernel_rfl

theorem movM_code : (List.range movM.length).map (fun k => alook (3727 + k)) =
    movM.map (fun it => some ⟨none, it.op⟩) := by
  kernel_rfl

theorem sum_checks : runCheck 2577 (probRegs false) sum0Items = true ∧
    runCheck 3590 ([3933, 513] ++ probRegs true) sum1Items = true ∧
    runCheck 3727 [512] movM = true ∧ sum0Items.length = 129 ∧ sum1Items.length = 133 ∧
    (5568 :: 5666 :: oWrites sum0Items ++ oWrites sum1Items ++ oWrites movM).all
      (fun r => !(probRegs false).contains r && !(probRegs true).contains r) = true ∧
    (probRegs false).Nodup ∧ (probRegs true).Nodup := by
  decide +kernel

theorem sum0_vals (d : D) :
    (probRegs false).map (valueOf L g d) = (List.range 128).map (p0V L d) ∧
    oFinal (valueOf L g d) sum0Items 3933 = lsum0V L d :=
  ⟨by kernel_rfl, by kernel_rfl⟩

theorem sum1_vals (d : D) :
    (probRegs true).map (valueOf L g d) = (List.range 128).map (p1V L d) ∧
    oFinal (valueOf L g d) sum1Items 3933 = lsum1V L d ∧ valueOf L g d 3933 = d.l ∧
    valueOf L g d 513 = alphaV L d ∧ valueOf L g d 512 = mNV L d :=
  ⟨by kernel_rfl, by kernel_rfl, rfl, rfl, rfl⟩

/-- The paths of the integer pieces are in the shards. -/
theorem paths_ok : ([2575].all fun pc => (alook pc).isSome) = true ∧
    ([2575, 2576].all fun pc => (alook pc).isSome) = true ∧
    ([3588].all fun pc => (alook pc).isSome) = true ∧
    ([3588, 3589].all fun pc => (alook pc).isSome) = true ∧
    (([2706, 2707] ++ List.range' 3729 7).all fun pc => (alook pc).isSome) = true ∧
    (([2706, 2707, 2708] ++ [2709] ++ List.range' 2710 15).all fun pc => (alook pc).isSome) =
      true ∧
    ((List.range' 3723 4).all fun pc => (alook pc).isSome) = true ∧
    (([3728] ++ [2709] ++ List.range' 2710 15).all fun pc => (alook pc).isSome) = true ∧
    (([3728] ++ List.range' 3729 7).all fun pc => (alook pc).isSome) = true ∧
    apathW [2575] = [] ∧ apathW [2575, 2576] = [] ∧ apathW [3588] = [] ∧
    apathW [3588, 3589] = [] := by
  decide +kernel

/-- The registers the integer pieces write. -/
theorem apathW_vals :
    apathW ([2706, 2707] ++ List.range' 3729 7) =
      [3935, 287, 2694, 2695, 2696, 2697, 2698, 2699] ∧
    apathW ([2706, 2707, 2708] ++ [2709] ++ List.range' 2710 15) = [3935, 3931, 3902, 280, 2053,
      2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062, 332, 2063, 2064, 1980] ∧
    apathW (List.range' 3723 4) = [3934, 3931, 3935, 286] ∧
    apathW ([3728] ++ [2709] ++ List.range' 2710 15) = [3902, 280, 2053, 2054, 2055, 2056, 2057,
      2058, 2059, 2060, 2061, 2062, 332, 2063, 2064, 1980] ∧
    apathW ([3728] ++ List.range' 3729 7) = [287, 2694, 2695, 2696, 2697, 2698, 2699] := by
  decide +kernel


/-- After a loop tile's row sum, keeping the trip count. -/
theorem sw2_b4 (x y t n : Nat) (ht : t + 1 < n) (hn : n < 2 ^ 31) :
    ASeg L g 3723 (List.range' 3723 4)
      [(aStatsPar, b32 (x % 2)), (aTrip, b32 t), (aTilePar, b32 (y % 2)), (aTripsM1, b32 (n - 1))]
      3727 [(aStatsPar, b32 ((x + 1) % 2)), (aTrip, b32 (t + 1)), (aTilePar, b32 ((y + 1) % 2)),
        (aLoopT, .pred (decide (t + 2 < n))), (aTripsM1, b32 (n - 1))] := by
  ar_seg_run [] [xor1, xor1', xor1'']

theorem trips_lt (hpre : Pre P L mem0) : trips L < 2 ^ 31 := by
  have := hpre.skRange
  have := skOf_eq hpre
  rw [trips_eq hpre]
  omega

theorem movM_vals (d : D) : oFinal (valueOf L g d) movM 3932 = mNV L d ∧
    valueOf L g d 512 = mNV L d := ⟨rfl, rfl⟩

theorem movM_checks : runCheck 3727 [512] movM = true ∧ oWrites movM = [3932] ∧
    ([3728] ++ [2709] ++ List.range' 2710 15).all (fun pc => (alook pc).isSome) = true := by
  decide +kernel

end Arith

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
