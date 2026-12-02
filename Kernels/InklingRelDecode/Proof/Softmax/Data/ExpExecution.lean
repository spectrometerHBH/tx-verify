-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Seg
import Kernels.InklingRelDecode.Proof.Lib.CodeLookup
import Kernels.InklingRelDecode.Proof.Cert.Shard2

/-! ## Softmax.Data.RunAdv -/

section

public section

/-! # A generated run as a step of a register file

A generated run (`Tools/out_gen.py`) is a template over the register values `V` at its start:
from the facts `factsFrom live V` it reaches the explicit facts `fs V`. `segU_adv` moves a state
that knows the registers `K` (their values under `V`) across the run: it knows `keep ins K`, the
registers of `K` the run does not write, with `V`, and the run's facts, as the register file
`valueEx V fs`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (run run_rtg)
open RegisterFacts (at_mono factsFrom factsFrom_keys holds_append holds_factsFrom_mono holds_mem)
open RegisterFacts (holds_of_pointwise lookup_some mem_factsFrom mem_of_lookup valueEx)
open LocalFacts (SegD SegU frameB noJump)
open PTX PTX.Proof

noncomputable section
variable {L : Launch} {g : Nat}

/-- The registers of `K` the instructions do not write. -/
@[expose] def keep (ins : List Instr) (K : List Nat) : List Nat :=
  K.filter fun r => ins.all fun i => !(writesRegs i.op).contains r

theorem frameB_keep {ins : List Instr} (K : List Nat)
    (h : ins.all (fun i => i.op.isLocal && noJump i.op) = true) :
    frameB ins (keep ins K) = true := by
  simp only [frameB, keep, List.all_eq_true, Bool.and_eq_true, List.mem_filter] at h ⊢
  intro i hi
  refine ⟨h i hi, fun r hr => ?_⟩
  simpa using hr.2 i hi

/-- The facts of a run and the facts it keeps are the facts of the changed register file. -/
theorem holds_ex {R : Nat → Option Value} {fs : List (Nat × Value)} {Kf : List Nat}
    {V : Nat → Value} (h : Holds R (fs ++ factsFrom Kf V)) :
    Holds R (factsFrom (Kf ++ fs.map Prod.fst) (valueEx V fs)) := by
  rw [holds_append] at h
  refine holds_of_pointwise fun r hr => ?_
  rcases List.mem_append.mp hr with hk | ho
  · have h1 := holds_mem h.2 (mem_factsFrom hk)
    cases hl : fs.lookup r with
    | none => simp [valueEx, hl, h1]
    | some w =>
      have h2 := holds_mem h.1 (mem_of_lookup hl)
      simp only [valueEx, hl, Option.getD_some]
      exact h2
  · obtain ⟨⟨q, w⟩, hq, rfl⟩ := List.mem_map.mp ho
    cases hl : fs.lookup q with
    | none =>
      obtain ⟨v, hv⟩ := lookup_some (F := fs) (r := q) (List.mem_map.mpr ⟨_, hq, rfl⟩)
      simp [hl] at hv
    | some w' =>
      simp only [valueEx, hl, Option.getD_some]
      exact holds_mem h.1 (mem_of_lookup hl)

/-- A piece that may end dead, as a segment. -/
theorem segU_of_segD' {n a b : Nat} {F G : List (Nat × Value)} {C : Prop}
    (h : SegD kernel Assumptions.all L g n a F b G C) :
    SegU kernel Assumptions.all L g a F b G := by
  intro t ht
  by_cases hc : C
  · obtain ⟨u, hr, hu⟩ := (h t ht).1 hc
    exact .inl ⟨u, run_rtg hr, hu⟩
  · exact .inr ((h t ht).2 hc)

/-- **A generated run on a register file**: a state that knows the registers `K` under `V` reaches
the end of the run knowing the registers it kept and the run's facts, under `valueEx V fs`. -/
theorem segU_adv {n s b : Nat} {V : Nat → Value} {live K : List Nat} {fs : List (Nat × Value)}
    {C : Prop} {ins : List Instr}
    (seg : SegD kernel Assumptions.all L g n s (factsFrom live V) b fs C)
    (hcode : (kernel.code.drop s).take n = ins) (hlen : ins.length = n)
    (hS : ∀ i < n, V5.Core.SegFreePc Assumptions.all (s + i))
    (hlive : live.all (fun r => K.contains r) = true)
    (hl : ins.all (fun i => i.op.isLocal && noJump i.op) = true) :
    SegU kernel Assumptions.all L g s (factsFrom K V) b
      (factsFrom (keep ins K ++ fs.map Prod.fst) (valueEx V fs)) := by
  have h := segU_of_segD' (SegD.frame (H := factsFrom (keep ins K) V) Lib.rulesFrame seg hcode hlen
    (by rw [factsFrom_keys]; exact frameB_keep K hl) hS)
  intro t ht
  obtain ⟨-, -, -, -, hreg⟩ := id ht
  have hF : At t s (factsFrom live V ++ factsFrom (keep ins K) V) := by
    refine at_mono ht (holds_append _ _ _ |>.mpr ⟨holds_factsFrom_mono hreg fun r hr => by
      simpa using List.all_eq_true.mp hlive r hr, ?_⟩)
    exact holds_factsFrom_mono hreg fun r hr => (List.mem_filter.mp hr).1
  rcases h t hF with ⟨u, hr, hu⟩ | hd
  · obtain ⟨-, -, -, -, hur⟩ := id hu
    exact .inl ⟨u, hr, at_mono hu (holds_ex hur)⟩
  · exact .inr hd

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.SwExp -/

section

public section

/-! # A software `exp2` instance on a register file

One generic step for every instance of the kernel's `_gl_ex2_emu` (pcs 1913 + 11 i): from a
register file that knows the input register (a number or `-inf`) the 11 instructions end 11 pcs
later with the output register holding `swY` of the input, the temporaries unknown and every
other known register as before. A `+inf` input is a fault (the thread is dead). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Core (SegFreePc run)
open RegisterFacts (factsFrom holds_mem holds_of_pointwise mem_factsFrom valueEx)
open LocalFacts (Seg run_select)
open PTX PTX.Proof PTX.Assumption

noncomputable section
variable {L : Launch} {g : Nat}

/-- The input register of the instance at `pc`. -/
@[expose] def swX (pc : Nat) : Nat := Assumptions.emuReg (Lib.emuAsg pc) .x
/-- The output register of the instance at `pc`. -/
@[expose] def swR (pc : Nat) : Nat := Assumptions.emuReg (Lib.emuAsg pc) .y

/-- **The output of an instance on its input word**: `2 ^ x` for the extended real `x` it reads
as (`0` for `-inf`). -/
@[expose] def swY (v : Value) : Value :=
  match readEReal .f32 v with
  | some (.ok x) => .float .f32 (if x = ⊥ then 0 else Real.rpow 2 x.toReal)
  | _ => .bits 32 0

/-- The registers known after an instance: those known before but the ones it writes, and the
output. -/
@[expose] def swK (pc : Nat) (K : List Nat) : List Nat :=
  K.filter (fun r => !(Lib.emuW pc).contains r) ++ [swR pc]

/-- The register file after an instance. -/
@[expose] def swV (pc : Nat) (V : Nat → Value) : Nat → Value :=
  valueEx V [(swR pc, swY (V (swX pc)))]

/-- The instance's site checks: the instruction there is unguarded and local, and the template
matches the code. -/
@[expose] def emuSiteOk (pc : Nat) : Bool :=
  (match kernel.code[pc]? with | some ⟨none, op⟩ => op.isLocal | _ => false) &&
    (Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop pc) []).isSome

theorem emuSites_ok : Assumptions.emuSites.all emuSiteOk = true := by decide +kernel

theorem emuSite_code {pc : Nat} (h : emuSiteOk pc = true) :
    ∃ op, kernel.code[pc]? = some ⟨none, op⟩ ∧ op.isLocal = true := by
  simp only [emuSiteOk, Bool.and_eq_true] at h
  rcases hc : kernel.code[pc]? with _ | ⟨_ | _, op⟩ <;> simp [hc] at h
  exact ⟨op, rfl, h.1⟩

theorem ni_read {v : Value} (h : SK.ni.Has v) :
    ∃ x : EReal, readEReal .f32 v = some (.ok x) ∧ x ≠ ⊤ := by
  obtain ⟨x, hx, lx⟩ := SK.lane_of (k := .ni) (by decide) h
  refine ⟨x, hx, ?_⟩
  rcases lx with ⟨r, rfl⟩ | rfl <;> simp

/-- **One instance of the software `exp2`** is one exact step, from a register file that knows
its input as a number or `-inf`. -/
theorem sw_seg {pc : Nat} (hs : Assumptions.emuSites.contains pc = true) {K : List Nat}
    {V : Nat → Value} (hx : swX pc ∈ K) (hn : SK.ni.Has (V (swX pc))) :
    Seg kernel Assumptions.all L g 1 pc (factsFrom K V) (pc + 11)
      (factsFrom (swK pc K) (swV pc V)) := by
  have hok : emuSiteOk pc = true := List.all_eq_true.mp emuSites_ok pc (by simpa using hs)
  obtain ⟨op, hc, hl⟩ := emuSite_code hok
  have hm : Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop pc) [] =
      some (Lib.emuAsg pc) := by
    simp only [emuSiteOk, Bool.and_eq_true] at hok
    cases h : Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop pc) [] with
    | none => simp [h] at hok
    | some a => simp [Lib.emuAsg, h]
  obtain ⟨xv, hxv, hxt⟩ := ni_read hn
  intro t ht
  obtain ⟨hpc, hsub, hacc, hft, hR⟩ := ht
  have hr := holds_mem hR (mem_factsFrom (val := V) hx)
  have hrd : readERealOpnd t .f32 (.reg (Assumptions.emuReg (Lib.emuAsg pc) .x)) =
      some (.ok xv) := by
    simp only [readERealOpnd, readReg, show Assumptions.emuReg (Lib.emuAsg pc) .x = swX pc from rfl,
      hr, pure, Except.pure, hxv]
  let u : TState := { t with
    regs := Function.update (Assumptions.emuWrites.foldl
      (fun rs s => Function.update rs (Assumptions.emuReg (Lib.emuAsg pc) s) none) t.regs)
      (swR pc) (some (swY (V (swX pc)))),
    pc := t.pc + Assumptions.emuBody.length, sub := 0, acc := [] }
  have hsw : swY (V (swX pc)) = .float .f32 (if xv = ⊥ then 0 else Real.rpow 2 xv.toReal) := by
    simp only [swY, hxv]
  have he : Assumptions.execEmu (Lib.emuAsg pc) t = some (.ok u) := by
    simp only [Assumptions.execEmu, bindRead, hrd, hxt, ite_false, hsw, u, swR, pure, Except.pure]
  have hseg : (Assumptions.swExp2 kernel).segmentRule L g t = some (.ok u) := by
    show (if Assumptions.emuSites.contains t.pc ∧ t.sub = 0 ∧ t.acc.isEmpty then
      (Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop t.pc) []).bind
        (Assumptions.execEmu · t) else none) = _
    have hcond : Assumptions.emuSites.contains t.pc ∧ t.sub = 0 ∧ t.acc.isEmpty = true :=
      ⟨hpc ▸ hs, hsub, by simp [hacc]⟩
    simp only [hpc, hm, hs, hsub, hacc, List.isEmpty_nil, and_self, ite_true, Option.bind_some]
    exact he
  have hfree : SegFreePc [Assumptions.idealArith, Assumptions.approx] pc := by
    intro a ha L g t _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rfl
  have hrun := run_select (A₁ := [Assumptions.idealArith, Assumptions.approx])
    (A₂ := Assumptions.all.drop 3) (pc := pc) hc hl ⟨hpc, hsub, hacc, hft, hR⟩ hseg hfree
  refine ⟨u, hrun, ?_⟩
  have hu := Lib.execEmu_spec (u := u) he
  have hyw : swR pc ∈ Lib.emuW pc := by simp [swR, Lib.emuW, Assumptions.emuWrites]
  refine ⟨by simp [hu.1, hpc], rfl, rfl, hft, holds_of_pointwise fun r hr => ?_⟩
  simp only [swK, List.mem_append, List.mem_filter, List.mem_singleton, Bool.not_eq_true'] at hr
  rcases hr with ⟨hrK, hrw'⟩ | rfl
  · have hrw : r ∉ Lib.emuW pc := fun h => by simp [h] at hrw'
    have hne : r ≠ swR pc := fun e => hrw (e ▸ hyw)
    rw [hu.2 r hrw]
    simp only [swV, valueEx, List.lookup, beq_false_of_ne hne, Option.getD_none]
    exact holds_mem hR (mem_factsFrom hrK)
  · simp [swV, valueEx, u, swR]

/-! ### The sixteen instances in a row -/

/-- The first pc of instance `i`. -/
@[expose] def swPc (i : Nat) : Nat := 1913 + 11 * i

/-- The registers known after the first `n` instances. -/
@[expose] def swKs (K : List Nat) : Nat → List Nat
  | 0 => K
  | n + 1 => swK (swPc n) (swKs K n)

/-- The register file after the first `n` instances. -/
@[expose] def swVs (V : Nat → Value) : Nat → Nat → Value
  | 0 => V
  | n + 1 => swV (swPc n) (swVs V n)

/-- No instance reads a register an earlier one writes, and the outputs differ. -/
@[expose] def swDisjoint : Bool :=
  (List.range 16).all fun i => (List.range i).all fun j =>
    swX (swPc i) != swR (swPc j) && !(Lib.emuW (swPc j)).contains (swX (swPc i)) &&
      swR (swPc i) != swR (swPc j)

theorem swDisjoint_ok : swDisjoint = true := by decide +kernel

theorem swPc_site {i : Nat} (h : i < 16) : Assumptions.emuSites.contains (swPc i) = true := by
  simp only [Assumptions.emuSites, List.contains_iff_mem, List.mem_map, List.mem_range, swPc]
  exact ⟨i, h, by omega⟩

private theorem swDis {i j : Nat} (hi : i < 16) (hj : j < i) :
    swX (swPc i) ≠ swR (swPc j) ∧ (Lib.emuW (swPc j)).contains (swX (swPc i)) = false ∧
      swR (swPc i) ≠ swR (swPc j) := by
  have := List.all_eq_true.mp (List.all_eq_true.mp swDisjoint_ok i (by simpa using hi)) j
    (by simpa using hj)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  exact ⟨h1, h2, h3⟩

theorem swDis_xy {i j : Nat} (hi : i < 16) (hj : j < i) : swX (swPc i) ≠ swR (swPc j) := by
  obtain ⟨h, -, -⟩ := swDis hi hj
  exact h

theorem swDis_xw {i j : Nat} (hi : i < 16) (hj : j < i) :
    (Lib.emuW (swPc j)).contains (swX (swPc i)) = false := by
  obtain ⟨-, h, -⟩ := swDis hi hj
  exact h

theorem swDis_yy {i j : Nat} (hi : i < 16) (hj : j < i) : swR (swPc i) ≠ swR (swPc j) := by
  obtain ⟨-, -, h⟩ := swDis hi hj
  exact h

theorem swVs_other {V : Nat → Value} {r : Nat} : ∀ {n : Nat},
    (∀ j < n, r ≠ swR (swPc j)) → swVs V n r = V r
  | 0, _ => rfl
  | n + 1, h => by
    have hn : r ≠ swR (swPc n) := h n (by omega)
    simp only [swVs, swV, valueEx, List.lookup, beq_false_of_ne hn, Option.getD_none]
    exact swVs_other fun j hj => h j (by omega)

theorem swKs_mem {K : List Nat} {r : Nat} : ∀ {n : Nat},
    (∀ j < n, (Lib.emuW (swPc j)).contains r = false) → r ∈ K → r ∈ swKs K n
  | 0, _, h => h
  | n + 1, hw, h => by
    simp only [swKs, swK, List.mem_append, List.mem_filter]
    exact .inl ⟨swKs_mem (fun j hj => hw j (by omega)) h, by
      have := hw n (by omega)
      simpa using this⟩

/-- The output register of instance `i` holds `swY` of its input, once it has run. -/
theorem swVs_out {V : Nat → Value} {i : Nat} : ∀ {n : Nat}, i < n → n ≤ 16 →
    swVs V n (swR (swPc i)) = swY (V (swX (swPc i)))
  | 0, h, _ => absurd h (by omega)
  | n + 1, h, hn => by
    by_cases e : i = n
    · subst e
      have hx : swVs V i (swX (swPc i)) = V (swX (swPc i)) :=
        swVs_other fun j hj => swDis_xy (by omega) hj
      simp only [swVs, swV, valueEx, List.lookup, beq_self_eq_true, Option.getD_some, hx]
    · have hne : swR (swPc i) ≠ swR (swPc n) := (swDis_yy (i := n) (by omega) (by omega)).symm
      simp only [swVs, swV, valueEx, List.lookup, beq_false_of_ne hne, Option.getD_none]
      exact swVs_out (by omega) (by omega)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Run -/

section

public section

/-! # The runs of the first window as steps of a register file

Each certified score-window run of pcs 1299 to 1837 in `WindowValues.lean` supplies a `RunData`.
It records the start, length, register values at each end and success condition. A
`RunData` that checks (`Ok`: the facts are the live registers' values, the code is local, no
assumption takes a segment there) moves a state that knows registers `K` under `V` to one that
knows the registers it kept and the run's facts under `valueEx V (fs1 V)` (`RunData.adv`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (factsFrom valueEx)
open LocalFacts (SegD SegU noJump)
open PTX.V5.Core (b32)
open PTX PTX.Proof

noncomputable section

/-- A generated run: a template over the values at its start. -/
structure RunData where
  s : Nat
  n : Nat
  fs0 : (Nat → Value) → List (Nat × Value)
  fs1 : (Nat → Value) → List (Nat × Value)
  C : (Nat → Value) → Prop
  run : ∀ (L : Launch) (g : Nat) (V : Nat → Value),
    SegD kernel Assumptions.all L g n s (fs0 V) (s + n) (fs1 V) (C V)

namespace RunData

/-- The registers the run reads. -/
@[expose] def live (r : RunData) : List Nat := (r.fs0 fun _ => b32 0).map Prod.fst
/-- The registers the run states at its end. -/
@[expose] def outs (r : RunData) : List Nat := (r.fs1 fun _ => b32 0).map Prod.fst
/-- The instructions of the run. -/
@[expose] def ins (r : RunData) : List Instr := (kernel.code.drop r.s).take r.n
/-- The registers known after the run, from those known before. -/
@[expose] def K' (r : RunData) (K : List Nat) : List Nat := keep r.ins K ++ r.outs
/-- The register file after the run. -/
@[expose] def V' (r : RunData) (V : Nat → Value) : Nat → Value := valueEx V (r.fs1 V)

/-- The run's checks: its facts, its code, and the segments no assumption takes. -/
structure Ok (r : RunData) : Prop where
  h0 : ∀ V, r.fs0 V = factsFrom r.live V
  h1 : ∀ V, (r.fs1 V).map Prod.fst = r.outs
  loc : r.ins.all (fun i => i.op.isLocal && noJump i.op) = true
  len : r.ins.length = r.n
  free : ∀ i < r.n, V5.Core.SegFreePc Assumptions.all (r.s + i)

variable {L : Launch} {g : Nat}

/-- **A run as a step of a register file.** -/
theorem adv (r : RunData) (ok : r.Ok) {K : List Nat} (V : Nat → Value)
    (hl : r.live.all (fun x => K.contains x) = true) :
    SegU kernel Assumptions.all L g r.s (factsFrom K V) (r.s + r.n)
      (factsFrom (r.K' K) (r.V' V)) := by
  have seg := r.run L g V
  rw [ok.h0 V] at seg
  have h := segU_adv (K := K) seg rfl ok.len ok.free hl ok.loc
  rwa [ok.h1 V] at h

end RunData

@[expose] def runP : RunData :=
  ⟨1299, 3, Gen.w1p_facts0, Gen.w1p_facts1, Gen.w1p_cond, Gen.w1p_run⟩
@[expose]
def runA : RunData := ⟨1303, 163, Gen.w1a_facts0, Gen.w1a_facts6, Gen.w1a_cond, Gen.w1a_run⟩
@[expose]
def runB : RunData := ⟨1467, 133, Gen.w1b_facts0, Gen.w1b_facts5, Gen.w1b_cond, Gen.w1b_run⟩
@[expose]
def runC : RunData := ⟨1600, 156, Gen.w1c_facts0, Gen.w1c_facts5, Gen.w1c_cond, Gen.w1c_run⟩
@[expose] def runT : RunData := ⟨1756, 8, Gen.w1t_facts0, Gen.w1t_facts1, Gen.w1t_cond, Gen.w1t_run⟩
@[expose]
def runM : RunData := ⟨1764, 74, Gen.w1m_facts0, Gen.w1m_facts3, Gen.w1m_cond, Gen.w1m_run⟩

private theorem free_of (s n : Nat) (h0 : 1000 ≤ s) (h : s + n ≤ 1913) :
    ∀ i < n, V5.Core.SegFreePc Assumptions.all (s + i) := fun i hi =>
  smSegFree (by simp only [intPc, decide_eq_true_eq]; omega)

theorem runP_ok : runP.Ok := ⟨fun _ => rfl, fun _ => rfl, by decide +kernel, by decide +kernel,
  free_of _ _ (by decide) (by decide)⟩
theorem runA_ok : runA.Ok := ⟨fun _ => rfl, fun _ => rfl, by decide +kernel, by decide +kernel,
  free_of _ _ (by decide) (by decide)⟩
theorem runB_ok : runB.Ok := ⟨fun _ => rfl, fun _ => rfl, by decide +kernel, by decide +kernel,
  free_of _ _ (by decide) (by decide)⟩
theorem runC_ok : runC.Ok := ⟨fun _ => rfl, fun _ => rfl, by decide +kernel, by decide +kernel,
  free_of _ _ (by decide) (by decide)⟩
theorem runT_ok : runT.Ok := ⟨fun _ => rfl, fun _ => rfl, by decide +kernel, by decide +kernel,
  free_of _ _ (by decide) (by decide)⟩
theorem runM_ok : runM.Ok := ⟨fun _ => rfl, fun _ => rfl, by decide +kernel, by decide +kernel,
  free_of _ _ (by decide) (by decide)⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpRun -/

section

public section

/-! # The runs of the exponent window and of the probability pack as steps of a register file

The generated runs of pcs 1847 to 1912 (the maximum used and the 64 shifted scores), 2089 to 2233
(the exponentials, the packs of pairs and the row sum), 949 to 998 and 1000 to 1007 (the pack to
`bf16` pairs), as `RunData` (`Data/W1Run.lean`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof

noncomputable section

@[expose]
def runE1 : RunData := ⟨1847, 66, Gen.ex1_facts0, Gen.ex1_facts3, Gen.ex1_cond, Gen.ex1_run⟩
@[expose]
def runE2 : RunData := ⟨2089, 145, Gen.ex2_facts0, Gen.ex2_facts5, Gen.ex2_cond, Gen.ex2_run⟩
@[expose]
def runK1 : RunData := ⟨951, 48, Gen.pk1_facts0, Gen.pk1_facts2, Gen.pk1_cond, Gen.pk1_run⟩
@[expose]
def runK2 : RunData := ⟨1000, 8, Gen.pk2_facts0, Gen.pk2_facts1, Gen.pk2_cond, Gen.pk2_run⟩

private theorem free_ex (s n : Nat)
    (h : (List.range n).all (fun i => !Assumptions.emuSites.contains (s + i)) = true) :
    ∀ i < n, V5.Core.SegFreePc Assumptions.all (s + i) := by
  intro i hi
  have hf := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  exact segFree (by simpa only [Bool.not_eq_true'] using hf)

theorem runE1_ok : runE1.Ok := ⟨fun _ => rfl, fun _ => rfl, by decide +kernel, by decide +kernel,
  free_ex 1847 66 (by decide +kernel)⟩
theorem runE2_ok : runE2.Ok := ⟨fun _ => rfl, fun _ => rfl, by decide +kernel, by decide +kernel,
  free_ex 2089 145 (by decide +kernel)⟩
theorem runK1_ok : runK1.Ok := ⟨fun _ => rfl, fun _ => rfl, by decide +kernel, by decide +kernel,
  free_ex 951 48 (by decide +kernel)⟩
theorem runK2_ok : runK2.Ok := ⟨fun _ => rfl, fun _ => rfl, by decide +kernel, by decide +kernel,
  free_ex 1000 8 (by decide +kernel)⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Seq -/

section

public section

/-! # The first window on a register file, along its three paths

From the registers the window reads (`kW1`, under any values `V`) the three paths of pcs 1299 to
1837 (skipping the bias at pc 1302, adding it without a mask at pc 1466, or adding it and masking)
reach pc 1838 with the registers `kFin` read under `vFin V`: the value of each is that of the path
the two predicates (`pick96`, `pick97`: the registers `p96` and `p97` of the runs) choose. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (At Holds)
open RegisterFacts (at_mono factsFrom holds_mem holds_of_pointwise mem_factsFrom)
open LocalFacts (SegU)
open PTX PTX.Proof

noncomputable section
variable {L : Launch} {g : Nat}

/-- The registers the window reads: the three launch constants (482, 483, 484), the halves of the
head (1, 2), the round's base and number (1912, 1913), the 32 bias words, the column offsets, the
32 pairs of positions and the 32 pairs of scores. -/
@[expose]
def kW1 : List Nat := [1, 2, 482, 483, 484, 1912, 1913] ++ List.range' 1916 32 ++ [1956, 1960] ++
  List.range' 1961 32 ++ List.range' 2447 32

/-- A predicate register's value as a Boolean. -/
@[expose] def predBool : Value → Bool
  | .pred b => b
  | _ => false

/-- **A conditional branch on a register fact** whose two sides continue under the register's
value: a register that is no predicate faults the branch. -/
theorem bra_split {pc p target c : Nat} {uni : Bool} {K : List Nat} {V : Nat → Value}
    {G : List (Nat × Value)}
    (hc : kernel.code[pc]? = some ⟨some (p, false), .bra target uni⟩) (hp : p ∈ K)
    (hemu : Assumptions.emuSites.contains pc = false)
    (hT : ∀ b, V p = .pred b → b = true → SegU kernel Assumptions.all L g target
      (factsFrom K V) c G)
    (hN : ∀ b, V p = .pred b → b = false → SegU kernel Assumptions.all L g (pc + 1)
      (factsFrom K V) c G) :
    SegU kernel Assumptions.all L g pc (factsFrom K V) c G := by
  intro t ht
  obtain ⟨hP, hS0, hAc, hFl, hR⟩ := ht
  have hc' : kernel.code[t.pc]? = some ⟨some (p, false), .bra target uni⟩ := hP ▸ hc
  have hr := holds_mem hR (mem_factsFrom (val := V) hp)
  cases hv : V p with
  | pred b =>
    have nextSeg : SegU kernel Assumptions.all L g (if b then target else pc + 1)
        (factsFrom K V) c G := by
      cases b
      · exact hN false hv rfl
      · exact hT true hv rfl
    have branch : SegU kernel Assumptions.all L g pc (factsFrom K V)
        (if b then target else pc + 1) (factsFrom K V) := by
      intro s hs
      have hstep := Ref.Softmax.seg_bra (L := L) (g := g) (P := fun R => Holds R (factsFrom K V))
        b hc hemu (fun _ h => hv ▸ holds_mem h (mem_factsFrom (val := V) hp))
      obtain ⟨u, hsu, hu | ⟨f, hf⟩⟩ := hstep s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
      · exact .inl ⟨u, hsu, by simpa [At] using hu⟩
      · exact .inr ⟨u, f, hsu, hf⟩
    exact branch.comp nextSeg t ⟨hP, hS0, hAc, hFl, hR⟩
  | _ =>
    rw [hv] at hr
    exact .inr (V5.Core.Machine.dead_of_ub (f := .typeMismatch)
      (by simp [out, hFl, hc', guardHolds, readReg, hr, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, Except.pure, pure]))

/-- A segment's goal restated for fewer registers whose values are another function's. -/
theorem fin_of {s b : Nat} {F : List (Nat × Value)} {K Kf : List Nat} {W Wf : Nat → Value}
    (h : SegU kernel Assumptions.all L g s F b (factsFrom K W)) (hK : ∀ r ∈ Kf, r ∈ K)
    (hW : ∀ r ∈ Kf, W r = Wf r) : SegU kernel Assumptions.all L g s F b (factsFrom Kf Wf) := by
  intro t ht
  rcases h t ht with ⟨u, hr, hu⟩ | hd
  · obtain ⟨-, -, -, -, hur⟩ := id hu
    refine .inl ⟨u, hr, at_mono hu (holds_of_pointwise fun r hr' => ?_)⟩
    rw [← hW r hr']
    exact holds_mem hur (mem_factsFrom (hK r hr'))
  · exact .inr hd

/-! ### The runs in order -/

/-- The register file after the first run (the predicate of the first branch). -/
@[expose] def vP (V : Nat → Value) : Nat → Value := runP.V' V
@[expose] def pick96 (V : Nat → Value) : Bool := predBool (vP V 96)
@[expose] def vA (V : Nat → Value) : Nat → Value := runA.V' (vP V)
@[expose] def pick97 (V : Nat → Value) : Bool := predBool (vA V 97)
/-- The register file at pc 1838 on the three paths. -/
@[expose] def vS (V : Nat → Value) : Nat → Value := runM.V' (vP V)
@[expose] def vU (V : Nat → Value) : Nat → Value := runM.V' (runT.V' (vA V))
@[expose] def vM (V : Nat → Value) : Nat → Value := runM.V' (runT.V' (runC.V' (runB.V' (vA V))))
/-- **The register file at pc 1838**: the path the two predicates choose. -/
@[expose] def vFin (V : Nat → Value) (r : Nat) : Value :=
  if pick96 V then vS V r else if pick97 V then vU V r else vM V r

@[expose] def kP : List Nat := runP.K' kW1
@[expose] def kA : List Nat := runA.K' kP
@[expose] def kS : List Nat := runM.K' kP
@[expose] def kU : List Nat := runM.K' (runT.K' kA)
@[expose] def kK : List Nat := runM.K' (runT.K' (runC.K' (runB.K' kA)))
/-- The registers every path knows at pc 1838. -/
@[expose] def kFin : List Nat := kS.filter fun r => kU.contains r && kK.contains r

theorem fin_sub : (∀ r ∈ kFin, r ∈ kS) ∧ (∀ r ∈ kFin, r ∈ kU) ∧ (∀ r ∈ kFin, r ∈ kK) := by
  simp only [kFin, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem]
  exact ⟨fun r h => h.1, fun r h => h.2.1, fun r h => h.2.2⟩

/-- **The first window on a register file**: from the registers it reads to pc 1838, along the
path the predicates of the file choose. -/
theorem w1_fin (V : Nat → Value) :
    SegU kernel Assumptions.all L g 1299 (factsFrom kW1 V) 1838 (factsFrom kFin (vFin V)) := by
  obtain ⟨sS, sU, sK⟩ := fin_sub
  have hp := runP.adv (L := L) (g := g) (K := kW1) runP_ok V (by decide +kernel)
  refine hp.comp (bra_split (code_at% 1302) (p := 96) (K := kP) (by decide +kernel)
    (by decide) (fun b hb ht => ?_) (fun b hb hf => ?_))
  · have e : pick96 V = true := by simp [pick96, vP, hb, ht, predBool]
    exact fin_of (runM.adv (L := L) (g := g) (K := kP) runM_ok (vP V) (by decide +kernel)) sS
      (fun r _ => by simp [vFin, e, vS])
  · have e : pick96 V = false := by simp [pick96, vP, hb, hf, predBool]
    have ha := runA.adv (L := L) (g := g) (K := kP) runA_ok (vP V) (by decide +kernel)
    refine ha.comp (bra_split (code_at% 1466) (p := 97) (K := kA) (by decide +kernel)
      (by decide) (fun b hb' ht' => ?_) (fun b hb' hf' => ?_))
    · have e' : pick97 V = true := by simp [pick97, vA, hb', ht', predBool]
      exact fin_of ((runT.adv (L := L) (g := g) (K := kA) runT_ok (vA V) (by decide +kernel)).comp
        (runM.adv (L := L) (g := g) (K := runT.K' kA) runM_ok _ (by decide +kernel))) sU
        (fun r _ => by simp [vFin, e, e', vU])
    · have e' : pick97 V = false := by simp [pick97, vA, hb', hf', predBool]
      exact fin_of ((runB.adv (L := L) (g := g) (K := kA) runB_ok (vA V) (by decide +kernel)).comp
        ((runC.adv (L := L) (g := g) (K := runB.K' kA) runC_ok _ (by decide +kernel)).comp
        ((runT.adv (L := L) (g := g) (K := runC.K' (runB.K' kA)) runT_ok _ (by decide +kernel)).comp
        (runM.adv (L := L) (g := g) (K := runT.K' (runC.K' (runB.K' kA))) runM_ok _
          (by decide +kernel))))) sK
        (fun r _ => by simp [vFin, e, e', vM])

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end
