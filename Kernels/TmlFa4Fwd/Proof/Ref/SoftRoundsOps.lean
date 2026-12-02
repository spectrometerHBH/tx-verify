-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Machine
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftOpsRunBase
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
public import Lemmas.Hw.Register.RegisterFrame
public import Lemmas.V5.Frame
public import Lemmas.V5.Step.TypedBlock
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Cert.TypedRun
public import Lemmas.V5.Core.Values
import Tactics.KernelRfl
import Tactics.PccClose
import Mathlib.Tactic.Ring

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.Proof PTX.Assumption PTX.V5 PTX.V5.Core
noncomputable section
variable {L : Launch} {g : Nat}
/-- **A strict stretch** from `pc` to `stop`: as `StepsTo`, without the dead alternative. -/
@[expose] def StepsToS (L : Launch) (g pc stop : Nat) (dom : List Nat) (V : Nat → Value)
    (dom' W : List Nat) (V' : Nat → Value) : Prop :=
  ∀ t : TState, t.pc = pc → t.sub = 0 → t.acc = [] → t.fault = none →
    (∀ r ∈ dom, t.regs r = some (V r)) →
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧ t'.pc = stop ∧
      t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧ (∀ r, r ∉ W → t'.regs r = t.regs r) ∧
      ∀ r ∈ dom', t'.regs r = some (V' r)
namespace StepsToS
theorem nil (pc : Nat) (dom : List Nat) (V : Nat → Value) :
    StepsToS L g pc pc dom V dom [] V :=
  fun t hpc hsub hacc hf hd => ⟨t, .refl, hpc, hsub, hacc, hf, fun _ _ => rfl, hd⟩
theorem comp {pc mid stop : Nat} {dom dom₁ dom₂ W₁ W₂ : List Nat} {V V₁ V₂ : Nat → Value}
    (h₁ : StepsToS L g pc mid dom V dom₁ W₁ V₁) (h₂ : StepsToS L g mid stop dom₁ V₁ dom₂ W₂ V₂) :
    StepsToS L g pc stop dom V dom₂ (W₁ ++ W₂) V₂ := by
  intro t hpc hsub hacc hf hd
  obtain ⟨t₁, hr₁, hpc₁, hsub₁, hacc₁, hf₁, hfr₁, hd₁⟩ := h₁ t hpc hsub hacc hf hd
  obtain ⟨t₂, hr₂, hpc₂, hsub₂, hacc₂, hf₂, hfr₂, hd₂⟩ := h₂ t₁ hpc₁ hsub₁ hacc₁ hf₁ hd₁
  refine ⟨t₂, hr₁.trans hr₂, hpc₂, hsub₂, hacc₂, hf₂, fun r hr => ?_, hd₂⟩
  simp only [List.mem_append, not_or] at hr
  rw [hfr₂ r hr.2, hfr₁ r hr.1]
end StepsToS
/-- **One value item with an `.ok` outcome** as a strict one-step stretch. -/
theorem item_stepsS {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) {pc : Nat} {op : Op}
    {it : Item} (hop : it.op? = some op) (hc : code pc = some ⟨none, op⟩)
    (hl : op.isLocal = true) (hpc : pc ∉ Assumptions.swExp2Sites) (hs : it.siteOk pc = true)
    {dom : List Nat} (hrd : ∀ r ∈ it.reads, r ∈ dom) {V : Nat → Value} (hq : it.req V = true)
    (hfn : it.FnOk L g pc) (hne : ∀ ws, it ≠ .opq ws) (hok : ∃ ws, it.out V = .ok ws) :
    StepsToS L g pc (pc + 1) dom V (it.dom dom) it.writes (it.upd V) := by
  intro t htp hsub hacc hf hd
  have hk := hcode pc _ hc
  subst htp
  have he := Item.exec it hop (L := L) (g := g) (V := V) hpc hs (fun r hr => hd r (hrd r hr)) hq
    hfn
  have hstep := V5.Step.localStep_or_dead (K := kernel) (A := Assumptions.all) (L := L) (g := g)
    hk rfl hf hl
  rw [he] at hstep
  obtain ⟨ws, hout⟩ := hok
  rw [hout] at hstep
  have hkeys := Item.out_keys hout hne
  have hvals := Item.vals_of_ok hout
  obtain ⟨h1, h2, h3, h4⟩ := foldl_setReg_skel t ws
  have hdom : it.dom dom = it.writes ++ dom := by
    cases it <;> first | rfl | exact absurd rfl (hne _)
  refine ⟨postOf ws t, .single hstep, by simp [postOf, PTX.next, h1], by
    simp [postOf, PTX.next, h2, hsub], by simp [postOf, PTX.next, h3, hacc], by
    simp [postOf, PTX.next, h4, hf], fun r hr => ?_, fun r hr => ?_⟩
  · simp only [postOf, PTX.next]
    rw [foldl_setReg_regs]
    exact foldl_update_other ws (by rw [hkeys]; exact hr)
  · simp only [postOf, PTX.next]
    rw [foldl_setReg_regs, Item.upd, hvals]
    by_cases hw : r ∈ ws.map Prod.fst
    · exact foldl_update_mem ws hw
    · rw [hdom] at hr
      have hr' : r ∈ dom := by
        rcases List.mem_append.mp hr with h | h
        · rw [← hkeys] at h; exact absurd h hw
        · exact h
      rw [foldl_update_other ws hw, foldl_updateV_other ws hw]
      exact hd r hr'
/-- Every item's outcome along the run is `.ok`. -/
@[expose] def RunOkV : (Nat → Value) → List Item → Prop
  | _, [] => True
  | V, it :: its => (∃ ws, it.out V = .ok ws) ∧ RunOkV (it.upd V) its
/-- No opaque item. -/
@[expose] def noOpq : List Item → Bool
  | [] => true
  | .opq _ :: _ => false
  | _ :: its => noOpq its
/-- **A run without opaque items whose outcomes are all `.ok` is strict.** -/
theorem run_stepsS {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) :
    ∀ (items : List Item) (pc : Nat) (dom : List Nat) (V : Nat → Value),
      runOk code pc dom items = true → noOpq items = true → runReq V items = true →
      RunFn L g pc items → RunOkV V items →
      StepsToS L g pc (pc + items.length) dom V (runDom dom items) (runW items) (runV V items)
  | [], pc, dom, V, _, _, _, _, _ => StepsToS.nil pc dom V
  | it :: its, pc, dom, V, hok, hno, hq, hfn, hv => by
    simp only [runOk, runReq, Bool.and_eq_true] at hok hq
    have hne : ∀ ws, it ≠ .opq ws := by
      rintro ws rfl; simp [noOpq] at hno
    have hno' : noOpq its = true := by cases it <;> first | exact absurd rfl (hne _) | exact hno
    have h₁ : StepsToS L g pc (pc + 1) dom V (it.dom dom) it.writes (it.upd V) := by
      have hok1 := hok.1
      cases it
      case opq ws => exact absurd rfl (hne ws)
      all_goals
        simp only [itemOk, Item.op?, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
          List.contains_eq_mem, decide_eq_true_eq] at hok1
        obtain ⟨⟨⟨hpc, hrd⟩, hs⟩, hm, hl⟩ := hok1
        have hpc' : pc ∉ Assumptions.swExp2Sites := by simpa using hpc
        exact item_stepsS hcode rfl (instrB_eq hm) hl hpc' hs hrd hq.1 hfn.1 hne hv.1
    have h₂ := run_stepsS hcode its (pc + 1) (it.dom dom) (it.upd V) hok.2 hno' hq.2 hfn.2 hv.2
    have h := StepsToS.comp h₁ h₂
    rw [show pc + 1 + its.length = pc + (it :: its).length by simp; omega] at h
    exact h
/-- **A software `exp2` instance is strict** where its segment executes (`execSwExp2` is `.ok`
from every state at `pc` holding `V` on `dom`, e.g. by `execSwExp2_ok`). -/
theorem sw_stepsS {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) {pc : Nat} {op : Op}
    (hc : code pc = some ⟨none, op⟩) (hl : op.isLocal = true)
    (hs : Assumptions.swExp2Sites.contains pc = true) {m : SegMatch CuteSlot}
    (hm : cuteExp2.matchAt kernel pc = some m) {dom : List Nat}
    (hin : ∀ p ∈ m.shape.io, segReg m p.1 ∈ dom)
    (hno : (m.shape.io.map fun p => segReg m p.2).Nodup)
    (hnc : (m.shape.consts.map fun p => segReg m p.1).Nodup) {V : Nat → Value}
    (hex : ∀ t : TState, t.pc = pc → (∀ r ∈ dom, t.regs r = some (V r)) →
      ∃ u, Assumptions.execSwExp2 m t = .ok u) :
    StepsToS L g pc m.stop dom V ((Piece.sw m).dom dom) (segW m) (valueEx V (segVals m V)) := by
  intro t htp hsub hacc hf hd
  have hk := hcode pc _ hc
  subst htp
  have hseg := segRule_all (L := L) (g := g) hs hsub hacc hm
  cases he : Assumptions.execSwExp2 m t with
  | error f =>
    obtain ⟨u, hu⟩ := hex t rfl hd
    rw [he] at hu; cases hu
  | ok u =>
    rw [he] at hseg
    have hstep := V5.Step.segStep_or_dead (K := kernel) (A := Assumptions.all) (L := L)
      (g := g) hk rfl hf hl hseg
    unfold Assumptions.execSwExp2 at he
    simp only [bind, Except.bind, pure, Except.pure] at he
    split at he
    all_goals try cases he
    generalize hO : List.mapM (m := Except Fault) _ m.shape.io = O at he
    rcases O with f | outs
    · cases he
    have houts := hO
    simp only [Except.ok.injEq] at he
    subst he
    have hout := sw_outs m.shape.io (fun p hp => hd _ (hin p hp)) outs houts
    subst hout
    refine ⟨_, .single hstep, rfl, rfl, rfl, hf, fun r hr => ?_, fun r hr => ?_⟩
    · simp only [segW, segKeys, List.mem_append, not_or] at hr
      obtain ⟨⟨h1, h2⟩, h3⟩ := hr
      simp only
      rw [List.foldl_map]
      refine (foldlF_other (k := fun p : CuteSlot × CuteSlot => segReg m p.2)
        (val := fun p => some (Value.float .f32 (swLane (V (segReg m p.1))))) _ h1).trans ?_
      have hw := foldlF_other (R := t.regs) (k := segReg m) (val := fun _ => none) _ h3
      split
      · rename_i hdef
        refine (foldlF_other (k := fun p : CuteSlot × Value => segReg m p.1)
          (val := fun p => some p.2) _ (by simpa [hdef] using h2)).trans hw
      · exact hw
    · have hsk : ∀ x ∈ m.shape.io, ((m.shape.io.map fun io =>
          (segReg m io.2, Value.float .f32 (swLane (V (segReg m io.1)))))).lookup (segReg m x.2) =
          some (.float .f32 (swLane (V (segReg m x.1)))) :=
        fun x hx => lookup_map_mem (k := fun io : CuteSlot × CuteSlot => segReg m io.2)
          (w := fun io => Value.float .f32 (swLane (V (segReg m io.1)))) _ hno x hx
      simp only
      rw [List.foldl_map]
      simp only [Piece.dom, segKeys, List.mem_append, List.mem_map, List.mem_filter] at hr
      by_cases hio : r ∈ m.shape.io.map fun p => segReg m p.2
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hio
        rw [foldlF_mem (k := fun p : CuteSlot × CuteSlot => segReg m p.2)
          (val := fun p => some (Value.float .f32 (swLane (V (segReg m p.1))))) _ hno x hx]
        simp only [valueEx, segVals, lookup_append_some (hsk x hx), Option.getD_some]
      · rw [foldlF_other (k := fun p : CuteSlot × CuteSlot => segReg m p.2)
          (val := fun p => some (Value.float .f32 (swLane (V (segReg m p.1))))) _ hio]
        have hl0 := lookup_map_none (k := fun io : CuteSlot × CuteSlot => segReg m io.2)
          (w := fun io => Value.float .f32 (swLane (V (segReg m io.1)))) _ hio
        simp only [valueEx, segVals, lookup_append_none hl0]
        by_cases hcs : m.shape.defines = true ∧ r ∈ m.shape.consts.map fun p => segReg m p.1
        · obtain ⟨hdef, hcr⟩ := hcs
          obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hcr
          simp only [hdef, ↓reduceIte]
          rw [foldlF_mem (k := fun p : CuteSlot × Value => segReg m p.1)
            (val := fun p => some p.2) _ hnc c hcm,
            lookup_map_mem (k := fun p : CuteSlot × Value => segReg m p.1) (w := Prod.snd) _ hnc
              c hcm]
          rfl
        · have hdom : r ∈ dom ∧ r ∉ segW m := by
            rcases hr with ((⟨x, hx, rfl⟩ | hr) | ⟨hr1, hr2⟩)
            · exact absurd (List.mem_map_of_mem (f := fun p => segReg m p.2) hx) hio
            · split at hr
              · rename_i hdef; exact absurd ⟨hdef, hr⟩ hcs
              · cases hr
            · exact ⟨hr1, by simpa using hr2⟩
          simp only [segW, segKeys, List.mem_append, not_or] at hdom
          obtain ⟨hdm, ⟨-, h2⟩, h3⟩ := hdom
          have hw := foldlF_other (R := t.regs) (k := segReg m) (val := fun _ => none) _ h3
          split
          · rename_i hdef
            have hnc' : r ∉ m.shape.consts.map fun p => segReg m p.1 := fun h => hcs ⟨hdef, h⟩
            rw [foldlF_other (k := fun p : CuteSlot × Value => segReg m p.1)
              (val := fun p => some p.2) _ hnc', hw,
              lookup_map_none (k := fun p : CuteSlot × Value => segReg m p.1) (w := Prod.snd) _
                hnc']
            exact hd r hdm
          · rw [hw]
            simp only [List.lookup]
            exact hd r hdm
/-- The lanes of an instance read FP32 numbers or the FP32 negative infinity. -/
theorem swExp2Lane_ok {v : Value} (h : (∃ x, v = .float .f32 x) ∨
    v = .bits 32 (BitVec.ofNat 64 0xFF800000)) : ∃ x, Assumptions.swExp2Lane v = .ok x := by
  rcases h with ⟨x, rfl⟩ | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨0, Assumptions.swExp2Lane_negInf⟩
/-- **The segment executes** when its constants are defined (or present) and every lane input
reads (`swExp2Lane` is `.ok`). -/
theorem execSwExp2_ok {m : SegMatch CuteSlot} {t : TState}
    (hdef : m.shape.defines = true ∨ ∀ p ∈ m.shape.consts, t.regs (segReg m p.1) = some p.2)
    (hin : ∀ p ∈ m.shape.io, ∃ v, t.regs (segReg m p.1) = some v ∧
      ∃ x, Assumptions.swExp2Lane v = .ok x) :
    ∃ u, Assumptions.execSwExp2 m t = .ok u := by
  have hmap : ∀ (io : List (CuteSlot × CuteSlot)), (∀ p ∈ io, ∃ v,
      t.regs (segReg m p.1) = some v ∧ ∃ x, Assumptions.swExp2Lane v = .ok x) →
      ∃ outs, io.mapM (m := Except Fault) (fun p => do
        let v ← readReg t ((m.reg.lookup p.1).getD 0)
        let w ← Assumptions.swExp2Lane v
        pure ((m.reg.lookup p.2).getD 0, Value.float .f32 w)) = .ok outs := by
    intro io
    induction io with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons p io ih =>
      intro h
      obtain ⟨v, hv, x, hx⟩ := h p (by simp)
      obtain ⟨outs, ho⟩ := ih fun q hq => h q (by simp [hq])
      have hv' : t.regs ((m.reg.lookup p.1).getD 0) = some v := hv
      refine ⟨((m.reg.lookup p.2).getD 0, Value.float .f32 x) :: outs, ?_⟩
      have hr : readReg t ((m.reg.lookup p.1).getD 0) = .ok v := by
        unfold readReg; rw [hv']; rfl
      rw [List.mapM_cons]
      simp only [hr, hx, bind, Except.bind, pure, Except.pure]
      simp only [bind, Except.bind, pure, Except.pure] at ho
      rw [ho]
  obtain ⟨outs, ho⟩ := hmap _ hin
  unfold Assumptions.execSwExp2
  simp only [bind, Except.bind, pure, Except.pure]
  have hc : (m.shape.defines = true ∨ ∀ p ∈ m.shape.consts,
      t.regs ((m.reg.lookup p.1).getD 0) = some p.2) := hdef
  rw [ite_eq_left hc]
  simp only [bind, Except.bind, pure, Except.pure] at ho
  rw [ho]
  exact ⟨_, rfl⟩
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
namespace PTX.V5.Step
open PTX PTX.V5.Core PTX.V5.Cert
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
/-- A prefix of an accepted typed path is accepted with no output tags. -/
theorem check_take {ideal decline : List Assumption.FloatForm}
    {approx : List Assumption.ApproxForm} {rules : List (Nat × TypedLocalRule)}
    {writes : List Nat} {envOut : List (Nat × VTag)} :
    ∀ (n : Nat) {pc : Nat} {env : List (Nat × VTag)} {path : List (Nat × Instr)},
      checkTypedIdealGoWith ideal approx pc env writes path envOut rules decline = true →
      checkTypedIdealGoWith ideal approx pc env writes (path.take n) [] rules decline = true
  | 0, _, _, _, _ => by simp [checkTypedIdealGoWith, envEntails]
  | _ + 1, _, _, [], _ => by simp [checkTypedIdealGoWith, envEntails]
  | n + 1, pc, env, (p, ins) :: rest, h => by
    simp only [List.take_succ_cons]
    unfold checkTypedIdealGoWith at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      split at h
      · simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, check_take n h.2⟩
      · split at h
        · simp only [Bool.and_eq_true] at h ⊢
          exact ⟨h.1, check_take n h.2⟩
        · cases h
    · cases h
end PTX.V5.Step
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.Assumption PTX.V5.Cert PTX.V5.Step
noncomputable section
variable {L : Launch} {g : Nat}
/-- The numeric forms the typed checker reads ideally (and lets Core answer on a decline). -/
abbrev idealT : List FloatForm := Assumptions.arithScope.float
/-- The exact approximate forms. -/
abbrev approxT : List ApproxForm := Assumptions.approxForms
theorem lg2_none {t : TState} (hl : Assumptions.lg2Sites.contains t.pc = false) (op : Op) :
    Assumptions.lg2.localRule L g t op = none := by
  have hl' : t.pc ∉ Assumptions.lg2Sites := by simpa using hl
  simp only [Assumptions.lg2]
  cases Assumptions.lg2Operands op <;> simp [hl', bind, Option.bind]
theorem bf16_none {t : TState} (hw : Assumptions.biasWidenSites.contains t.pc = false)
    (hp : Assumptions.probPackSites.contains t.pc = false) (op : Op) :
    Assumptions.bf16Convert.localRule L g t op = none := by
  have hw' : t.pc ∉ Assumptions.biasWidenSites := by simpa using hw
  have hp' : t.pc ∉ Assumptions.probPackSites := by simpa using hp
  simp only [Assumptions.bf16Convert]
  cases Assumptions.biasWidenOperands op with
  | some x => simp [hw']
  | none =>
    cases Assumptions.probPackOperands op <;> simp [hp', bind, Option.bind]
/-- **The typed checker's per-op obligations hold** for `Assumptions.all` away from the software
`exp2`, `lg2` and BF16-conversion sites. -/
theorem typedOpRules {s : TState} (hs : s.pc ∉ Assumptions.swExp2Sites)
    (hl : Assumptions.lg2Sites.contains s.pc = false)
    (hw : Assumptions.biasWidenSites.contains s.pc = false)
    (hp : Assumptions.probPackSites.contains s.pc = false) (op : Op) :
    TypedOpRules Assumptions.all L g s op idealT idealT approxT := by
  have hE : ∀ op', execLocalA Assumptions.all L g s op' =
      ((Assumptions.idealArith.localRule L g s op').or
        (Assumptions.approx.localRule L g s op')).getD (execLocal L g s op') := by
    intro op'
    rw [execA_eq hs, findSome_numeric, lg2_none hl, bf16_none hw hp, swExp2_localRule]
    cases Assumptions.idealArith.localRule L g s op' <;>
      cases Assumptions.approx.localRule L g s op' <;> rfl
  refine ⟨fun f hf op' hop e he => ?_, fun f hf hop e he => ?_, fun f hf hop hn => ?_,
    fun hf ha => ?_⟩
  · rw [hE]
    have h1 : Assumptions.idealArith.localRule L g s op' = execIdealFloat L g s op' := by
      simp [Assumptions.idealArith, idealReal, hop, hf]
    rw [h1, he]; rfl
  · rw [hE]
    have h1 : Assumptions.idealArith.localRule L g s op = none := by
      simp [Assumptions.idealArith, idealReal, floatForm_none_of_approx hop]
    have h2 : Assumptions.approx.localRule L g s op = execApproxExact s op := by
      simp [Assumptions.approx, approxExact, hop, hf]
    rw [h1, h2, he]; rfl
  · rw [hE]
    have h1 : Assumptions.idealArith.localRule L g s op = none := by
      simp [Assumptions.idealArith, idealReal, hop, hf, hn]
    have hA : ApproxForm.ofOp op = none := by
      cases hA' : ApproxForm.ofOp op with
      | none => rfl
      | some a => rw [floatForm_none_of_approx hA'] at hop; cases hop
    have h2 : Assumptions.approx.localRule L g s op = none := by
      simp [Assumptions.approx, approxExact, hA]
    rw [h1, h2]; rfl
  · rw [hE]
    have h1 : Assumptions.idealArith.localRule L g s op = none := by
      simp [Assumptions.idealArith, idealReal, hf]
    have h2 : Assumptions.approx.localRule L g s op = none := by
      simp [Assumptions.approx, approxExact, ha]
    rw [h1, h2]; rfl
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
namespace PTX.V5.Step
open PTX PTX.V5.Core PTX.V5.Cert
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
/-- **A strict landing**: the local run from `t` reaches pc `stop` with no fault, holding the
tags `env`, and leaves every register outside `W` as `t` held it. -/
@[expose] def LandsS (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat) (t : TState)
    (stop : Nat) (env : List (Nat × VTag)) (W : List Nat) : Prop :=
  ∃ t', Relation.ReflTransGen (Tau K A L g) t t' ∧ t'.pc = stop ∧ t'.fault = none ∧
    EnvTyped env t' ∧ ∀ r, r ∉ W → t'.regs r = t.regs r
/-- A checked typed block lands strictly. -/
theorem lands_of_block {s e : Nat} {envIn envOut : List (Nat × VTag)}
    (block : TypedBlock K A L g s e envIn envOut) {t : TState}
    (hpc : t.pc = s) (hf : t.fault = none) (ht : EnvTyped envIn t)
    (hInv : ∀ n u, n < block.path.length → run K A L g n t = some u → block.siteInv u) :
    LandsS K A L g t e envOut block.writes := by
  obtain ⟨t', hr, hpc', hf', ht', hfr⟩ := block.sound hpc hf ht hInv
  exact ⟨t', run_rtg hr, hpc', hf', ht', hfr⟩
end PTX.V5.Step
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.Assumption
noncomputable section
/-- The FP32 bits of `-∞`. -/
abbrev ninf : Value := .bits 32 (BitVec.ofNat 64 4286578688)
theorem readEReal_ff' (x : ℝ) : readEReal .f32 (.float .f32 x) = some (.ok (x : EReal)) := rfl
theorem readEReal_ninf' : readEReal .f32 ninf = some (.ok ⊥) :=
  PTX.V5.Core.readEReal_negInf
theorem readEReal_b0' :
    readEReal .f32 (.bits 32 (BitVec.ofNat 64 0)) = some (.ok (((0 : ℝ)) : EReal)) := by
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok (.zero false) :=
    classify_bits (fmt := .f32) (by decide) (by decide +kernel)
  simp only [readEReal, hc, readEReal.ofDatum, pure, Except.pure, EReal.coe_zero]
theorem erealValue_bot : erealValue .f32 ⊥ = ninf := by
  simp [erealValue]; rfl
theorem setpE_ne_nn : setpE (.unord .ne) ninf ninf = .ok false := by
  unfold setpE
  simp [idealSetp, fcmpBase, readEReal_ninf', bindRead, erealCompare, pure, Except.pure]
theorem subE_nx {w : Value} {y : ℝ} (hy : readEReal .f32 w = some (.ok (y : EReal))) :
    subE ninf w = .ok ninf := by
  unfold subE
  simp [idealSub, readEReal_ninf', hy, bindRead, addEReal, pure, Except.pure, erealValue_bot]
theorem subE_fx {w : Value} {x y : ℝ} (hy : readEReal .f32 w = some (.ok (y : EReal))) :
    subE (.float .f32 x) w = .ok (.float .f32 (x - y)) := by
  unfold subE
  simp only [idealSub, readEReal_ff', hy, bindRead, addEReal, ← EReal.coe_neg, EReal.coe_ne_top,
    EReal.coe_ne_bot, false_and, or_self, ↓reduceIte, Option.map_some, ← EReal.coe_add,
    erealValue_coe, sub_eq_add_neg, pure, Except.pure]
theorem mulE_sn {w : Value} {σ : ℝ} (hσ : readEReal .f32 w = some (.ok (σ : EReal)))
    (h0 : 0 < σ) : mulE w ninf = .ok ninf := by
  unfold mulE
  have hne : (σ : EReal) ≠ 0 := by exact_mod_cast h0.ne'
  simp [idealMul, hσ, readEReal_ninf', bindRead, mulEReal, hne, EReal.coe_mul_bot_of_pos h0,
    pure, Except.pure, erealValue_bot]
theorem mulE_sx {w : Value} {σ : ℝ} (hσ : readEReal .f32 w = some (.ok (σ : EReal))) (x : ℝ) :
    mulE w (.float .f32 x) = .ok (.float .f32 (σ * x)) := by
  unfold mulE
  simp only [idealMul, hσ, readEReal_ff', bindRead, mulEReal, EReal.coe_ne_top,
    EReal.coe_ne_bot, or_self, and_false, ↓reduceIte, Option.map_some, ← EReal.coe_mul,
    erealValue_coe, pure, Except.pure]
theorem setpE_ge_n (k : Nat) {y : ℝ}
    (hk : readEReal .f32 (.bits 32 (BitVec.ofNat 64 k)) = some (.ok (y : EReal))) :
    setpE (.ord .ge) ninf (.bits 32 (BitVec.ofNat 64 k)) = .ok false := by
  unfold setpE
  simp [idealSetp, fcmpBase, readEReal_ninf', hk, bindRead, erealCompare, pure, Except.pure]
theorem ex2E_n (fz : Bool) : ex2E fz ninf = .ok ((FVal.zero false).toValue .f32) := by
  unfold ex2E
  simp [ex2Val, finiteVal, readEReal_ninf', bindRead]
  have hc : classify .f32 ninf = .ok (.inf true) :=
    classify_bits (fmt := .f32) (by decide) (by decide +kernel)
  cases fz <;>
  simp [coreFloat, hc, floatLane, FloatInstr.lane, FloatInstr.rule, FloatInstr.approx,
    bind, Except.bind, pure, Except.pure, List.mapM, List.mapM.loop, FloatInstr.flushIn,
    FloatInstr.approxTable?, ACls.of, ex2Table, FloatInstr.srcFmt, Layout.flush] <;> rfl
theorem readEReal_m8' :
    readEReal .f32 (.bits 32 (BitVec.ofNat 64 3238002688)) = some (.ok ((-8 : ℝ) : EReal)) := by
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 3238002688)) = .ok (.fin (-8)) :=
    classify_bits (fmt := .f32) (by decide) (by decide +kernel)
  simp only [readEReal, hc, readEReal.ofDatum, pure, Except.pure]
  norm_num
theorem setpE_ne_fn (x : ℝ) : setpE (.unord .ne) (.float .f32 x) ninf = .ok true := by
  unfold setpE
  simp [idealSetp, fcmpBase, readEReal_ff', readEReal_ninf', bindRead, erealCompare, pure,
    Except.pure]
theorem setpE_ge_f (x : ℝ) :
    setpE (.ord .ge) (.float .f32 x) (.bits 32 (BitVec.ofNat 64 3238002688)) =
      .ok (decide (-8 ≤ x)) := by
  unfold setpE
  simp only [idealSetp, fcmpBase, readEReal_ff', readEReal_m8', bindRead, erealCompare, pure,
    Except.pure, EReal.coe_le_coe_iff]
theorem ex2E_f (fz : Bool) (x : ℝ) : ex2E fz (.float .f32 x) = .ok (.float .f32 (Real.rpow 2 x)) :=
  ex2E_fin rfl
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.V5 PTX.V5.Core
theorem lg2_frame {L : Launch} {g : Nat} {t t' : TState} {op : Op}
    (h : Assumptions.lg2.localRule L g t op = some (.ok t')) :
    PTX.Proof.LocalFrame op t t' := by
  simp only [Assumptions.lg2] at h
  cases ho : Assumptions.lg2Operands op with
  | none => simp [ho] at h
  | some p =>
    rcases p with ⟨d, a⟩
    simp only [ho, bind, Option.bind] at h
    split at h
    · cases h
    · cases hr : Assumption.readFinite t .f32 a with
      | none => simp [hr, Assumption.bindRead] at h
      | some ev =>
        cases ev with
        | error f => simp [hr, Assumption.bindRead] at h
        | ok x =>
          simp only [hr, Assumption.bindRead] at h
          split at h
          · simp only [pure, Except.pure, Option.some.injEq, Except.ok.injEq] at h
            subst h
            cases op with
            | float f =>
              simp only [Assumptions.lg2Operands] at ho
              cases hop : f.op <;> simp only [hop] at ho
              all_goals try cases ho
              cases hds : f.dsts with
              | nil => simp [hds] at ho
              | cons d0 ds =>
                cases d0 <;> cases ds <;> simp only [hds] at ho
                all_goals try cases ho
                cases hss : f.srcs with
                | nil => simp [hss] at ho
                | cons s0 ss =>
                  cases s0 <;> cases ss <;> simp only [hss] at ho
                  all_goals try cases ho
                  split at ho
                  · simp only [Option.some.injEq, Prod.mk.injEq] at ho
                    rcases ho with ⟨rfl, rfl⟩
                    refine ⟨.inl rfl, rfl, rfl, rfl, fun r hr' => ?_⟩
                    exact Function.update_of_ne (fun he => hr' (by
                      subst he; simp [PTX.Proof.writesRegs, hds])) _ _
                  · cases ho
            | _ => simp [Assumptions.lg2Operands] at ho
          · cases h
theorem bf16Convert_frame {L : Launch} {g : Nat} {t t' : TState} {op : Op}
    (h : Assumptions.bf16Convert.localRule L g t op = some (.ok t')) :
    PTX.Proof.LocalFrame op t t' := by
  simp only [Assumptions.bf16Convert] at h
  cases hw : Assumptions.biasWidenOperands op with
  | some p =>
    rcases p with ⟨d, a⟩
    simp only [hw] at h
    split at h
    · cases h
    · cases hr : Assumption.readFinite t .bf16 a with
      | none => simp [hr, Assumption.bindRead] at h
      | some ev =>
        cases ev with
        | error f => simp [hr, Assumption.bindRead] at h
        | ok x =>
          simp only [hr, Assumption.bindRead, pure, Except.pure, Option.some.injEq,
            Except.ok.injEq] at h
          subst h
          cases op with
          | cvt c =>
            simp only [Assumptions.biasWidenOperands] at hw
            split at hw
            · split at hw
              · simp only [Option.some.injEq, Prod.mk.injEq] at hw
                rcases hw with ⟨rfl, rfl⟩
                refine ⟨.inl rfl, rfl, rfl, rfl, fun r hr' => ?_⟩
                exact Function.update_of_ne (fun he => hr' (by
                  subst he; simp [PTX.Proof.writesRegs])) _ _
              · cases hw
            · cases hw
          | _ => simp [Assumptions.biasWidenOperands] at hw
  | none =>
    simp only [hw] at h
    cases hp : Assumptions.probPackOperands op with
    | none => simp [hp, bind, Option.bind] at h
    | some p =>
      rcases p with ⟨d, a, b⟩
      simp only [hp, bind, Option.bind] at h
      split at h
      · cases h
      · cases hra : Assumption.readFinite t .f32 a with
        | none => simp [hra, Assumption.bindRead] at h
        | some eva =>
          cases eva with
          | error f => simp [hra, Assumption.bindRead] at h
          | ok x =>
            cases hrb : Assumption.readFinite t .f32 b with
            | none => simp [hra, hrb, Assumption.bindRead] at h
            | some evb =>
              cases evb with
              | error f => simp [hra, hrb, Assumption.bindRead] at h
              | ok y =>
                simp only [hra, hrb, Assumption.bindRead, pure, Except.pure, Option.some.injEq,
                  Except.ok.injEq] at h
                subst h
                cases op with
                | cvt c =>
                  simp only [Assumptions.probPackOperands] at hp
                  split at hp
                  · split at hp
                    · simp only [Option.some.injEq, Prod.mk.injEq] at hp
                      rcases hp with ⟨rfl, rfl, rfl⟩
                      refine ⟨.inl rfl, rfl, rfl, rfl, fun r hr' => ?_⟩
                      exact Function.update_of_ne (fun he => hr' (by
                        subst he; simp [PTX.Proof.writesRegs])) _ _
                    · cases hp
                  · cases hp
                | _ => simp [Assumptions.probPackOperands] at hp
theorem rulesFrame_all : PTX.Proof.RulesFrame Assumptions.all := by
  intro a ha L g t op t' hr
  simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | rfl
  · exact PTX.Proof.idealReal_frame hr
  · exact PTX.Proof.approxExact_frame hr
  · exact lg2_frame hr
  · exact bf16Convert_frame hr
  · simp [Assumptions.swExp2, Assumption.segmentExact] at hr
  · simp [Assumptions.pollAgree, Assumption.pollAgreeAt] at hr
  · simp [Assumptions.commitOrder, Assumption.commitOrderAt] at hr
  · simp [Assumptions.tcLdDataflow, Assumption.tcLdDataflowAt] at hr
  · simp [Assumptions.delayedTmem] at hr
  · simp [Assumptions.inputReadOnly] at hr
theorem segFreePc_of {pc : Nat} (hs : pc ∉ Assumptions.swExp2Sites) :
    SegFreePc Assumptions.all pc := by
  intro a ha L g t hpc
  simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | simp [Assumptions.swExp2, Assumption.segmentExact, hpc, hs]
/-- **A local step off the software `exp2` sites keeps a clean sub-step and accumulator.** -/
theorem tau_subAcc {L : Launch} {g : Nat} {t u : TState} (hs : t.pc ∉ Assumptions.swExp2Sites)
    (h0 : t.sub = 0) (ha : t.acc = []) (h : Tau kernel Assumptions.all L g t u) :
    u.sub = 0 ∧ u.acc = [] := by
  unfold Tau out at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, rfl⟩
      · split at h
        · split at h
          · cases h
            rename_i hex
            have hf := PTX.Proof.execLocalA_frame rulesFrame_all hex (segFreePc_of hs)
            exact ⟨hf.sub.trans h0, hf.acc.trans ha⟩
          · cases h
        · cases h
/-- **A run off the software `exp2` sites keeps a clean sub-step and accumulator.** -/
theorem run_subAcc {L : Launch} {g : Nat} {lo hi : Nat}
    (hs : ∀ pc, lo ≤ pc → pc < hi → pc ∉ Assumptions.swExp2Sites) :
    ∀ (n : Nat) {t u : TState}, lo ≤ t.pc → t.pc + n ≤ hi → t.sub = 0 → t.acc = [] →
      (∀ k v, k ≤ n → run kernel Assumptions.all L g k t = some v → v.pc = t.pc + k) →
      run kernel Assumptions.all L g n t = some u → u.sub = 0 ∧ u.acc = []
  | 0, t, u, _, _, h0, ha, _, h => by
    simp only [run, Option.some.injEq] at h; subst h; exact ⟨h0, ha⟩
  | n + 1, t, u, hlo, hhi, h0, ha, hpcs, h => by
    simp only [run] at h
    cases hst : tauStep kernel Assumptions.all L g t with
    | none => simp [hst] at h
    | some v =>
      simp only [hst, Option.bind_some] at h
      have htau := (tauStep_iff (K := kernel) (A := Assumptions.all) (L := L) (g := g)).mp hst
      obtain ⟨hv0, hva⟩ := tau_subAcc (hs t.pc hlo (by omega)) h0 ha htau
      have hvpc : v.pc = t.pc + 1 := hpcs 1 v (by omega) (by simp [run, hst])
      exact run_subAcc hs n (by omega) (by omega) hv0 hva (fun k w hk hw => by
        have := hpcs (k + 1) w (by omega) (by simp [run, hst, hw])
        omega) h
open PTX.V5.Cert PTX.V5.Step PTX.Assumption
variable {L : Launch} {g : Nat}
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.V5 PTX.V5.Step PTX.V5.Cert
noncomputable section
/-- The pcs of a straight path carry none of the special local rules. -/
@[expose] def sitesOk (lo n : Nat) : Bool :=
  (List.range n).all fun i => decide (lo + i ∉ Assumptions.swExp2Sites) &&
    !Assumptions.lg2Sites.contains (lo + i) && !Assumptions.biasWidenSites.contains (lo + i) &&
    !Assumptions.probPackSites.contains (lo + i)
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof
noncomputable section
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}
/-- **The value machine's steps of role `r` out of its followed states are strict with the
invariant `Q g` carried** (`SiteMachine.StepForQ`). -/
@[expose] def CodeStrictQ (p : Params) (L : Launch) (X : Execution) (r : Role)
    (Q : Nat → TState → Prop) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = r → ∀ j (d : (Thread.role p L g r).D) e d',
    X.get (g, j) = some e →
    V5.Frame.stateAt (Thread.code p L) X g j = some (some (.inr ⟨r, d⟩)) →
    (Thread.role p L g r).next d e = some (some d') →
    (Thread.role p L g r).StepForQ (Q g) (fun _ => True) d e
/-- The invariant holds at every concrete state of every startup site (in particular at the
start and at the hand-off into a role). -/
@[expose] def StartQ (p : Params) (L : Launch) (Q : Nat → TState → Prop) : Prop :=
  ∀ g < L.threads, ∀ (s : Startup.D) t, (Startup.code p L g).AtD s t → Q g t
end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb
namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.CorrStrict
open PTX PTX.V5 PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof
noncomputable section
variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}
/-- **The landing obligation with a carried invariant**: from a concrete state of `d` satisfying
`Q`, every post-event state runs unfaulted to a non-local site instruction whose guard holds, at
a state satisfying `Q`. -/
@[expose] def CorrLandQ (p : Params) (L : Launch) (g : Nat) (Q : TState → Prop)
    (d : Correction.D) (e : Event) : Prop :=
  ∀ {t u : TState} (ins : Instr), (Correction.Data.code p L g).AtD d t →
    (Correction.Data.code p L g).inv d →
    kernel.code[(Correction.Data.code p L g).pc d]? = some ins → Q t →
    Fires ((Correction.Data.code p L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e
      (some u) →
    ∃ t' ins', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ t'.fault = none ∧
      kernel.code[t'.pc]? = some ins' ∧ ins'.op.isLocal = false ∧
      guardHolds t' ins'.guard = .ok true ∧ Q t'
end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.CorrStrict
