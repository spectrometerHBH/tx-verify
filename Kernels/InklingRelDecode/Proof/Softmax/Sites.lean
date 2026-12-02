-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Assumption.IdealReal
public import Kernels.InklingRelDecode.Proof.Ref.Softmax
public import Kernels.InklingRelDecode.Proof.Contracts
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
public import Kernels.InklingRelDecode.Proof.Softmax.Data.WindowValues
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Lemmas.V5.Machine
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Words
import Tactics.KernelRfl
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Core.Values

/-! ## Softmax.Data.Decline -/

section

public section

/-! # The ideal-real rule does not decline an arithmetic instruction on numbers

The scalar `add`, `sub` and `mul` of two operands decline (`execIdealFloat` is `none`) only on a
NaN operand, on `inf - inf` or on `0 * inf`: when both operands read as extended reals the sum or
product is defined. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Assumption

/-- A floating instruction of the given operation and lane count on `.f32`, with one destination
and two sources. -/
@[expose] def arith2 (op : FOp) (lanes : Nat) (f : FloatInstr) (a b : Opnd) : Bool :=
  f.op == op && f.ty.lanes == lanes && f.ty.fmt == .f32 && f.dsts.map Option.isSome == [true] &&
    f.srcs == [a, b]

private theorem arith2_parts {op lanes f a b} (h : arith2 op lanes f a b = true) :
    f.op = op ∧ f.ty.lanes = lanes ∧ f.ty.fmt = .f32 ∧ (∃ d, f.dsts = [some d]) ∧
      f.srcs = [a, b] := by
  simp only [arith2, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, h5⟩
  rcases hd : f.dsts with _ | ⟨_ | d, _ | ⟨_, _⟩⟩ <;> simp_all

/-- **A scalar product of two operands that read as extended reals is not declined** when it is
defined. -/
theorem ideal_mul1 {L : Launch} {g : Nat} {t : TState} {f : FloatInstr} {a b : Opnd} {x y : EReal}
    (h : arith2 .mul 1 f a b = true) (hx : readERealOpnd t .f32 a = some (.ok x))
    (hy : readERealOpnd t .f32 b = some (.ok y)) (hm : mulEReal x y ≠ none) :
    execIdealFloat L g t (.float f) ≠ none := by
  obtain ⟨h1, h2, h3, ⟨d, hd⟩, h5⟩ := arith2_parts h
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hm
  simp [execIdealFloat, h1, h2, h3, hd, h5, bindRead, hx, hy, hz]

/-- **A scalar sum of two operands that read as extended reals is not declined** when it is
defined. -/
theorem ideal_add1 {L : Launch} {g : Nat} {t : TState} {f : FloatInstr} {a b : Opnd} {x y : EReal}
    (h : arith2 .add 1 f a b = true) (hx : readERealOpnd t .f32 a = some (.ok x))
    (hy : readERealOpnd t .f32 b = some (.ok y)) (hm : addEReal x y ≠ none) :
    execIdealFloat L g t (.float f) ≠ none := by
  obtain ⟨h1, h2, h3, ⟨d, hd⟩, h5⟩ := arith2_parts h
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hm
  simp [execIdealFloat, h1, h2, h3, hd, h5, bindRead, hx, hy, hz]

/-- **A scalar difference of two operands that read as extended reals is not declined** when it
is defined. -/
theorem ideal_sub1 {L : Launch} {g : Nat} {t : TState} {f : FloatInstr} {a b : Opnd} {x y : EReal}
    (h : arith2 .sub 1 f a b = true) (hx : readERealOpnd t .f32 a = some (.ok x))
    (hy : readERealOpnd t .f32 b = some (.ok y)) (hm : addEReal x (-y) ≠ none) :
    execIdealFloat L g t (.float f) ≠ none := by
  obtain ⟨h1, h2, h3, ⟨d, hd⟩, h5⟩ := arith2_parts h
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hm
  simp [execIdealFloat, h1, h2, h3, hd, h5, bindRead, hx, hy, hz]

/-- **A packed sum of two pairs that read as extended reals is not declined** when both lanes are
defined. -/
theorem ideal_add2 {L : Launch} {g : Nat} {t : TState} {f : FloatInstr} {a b : Opnd}
    {x0 x1 y0 y1 : EReal} (h : arith2 .add 2 f a b = true)
    (hx : readERealPair L g t a = some (.ok (x0, x1)))
    (hy : readERealPair L g t b = some (.ok (y0, y1))) (h0 : addEReal x0 y0 ≠ none)
    (h1 : addEReal x1 y1 ≠ none) : execIdealFloat L g t (.float f) ≠ none := by
  obtain ⟨h1', h2, h3, ⟨d, hd⟩, h5⟩ := arith2_parts h
  obtain ⟨z0, hz0⟩ := Option.ne_none_iff_exists'.1 h0
  obtain ⟨z1, hz1⟩ := Option.ne_none_iff_exists'.1 h1
  simp [execIdealFloat, h1', h2, hd, h5, bindRead, hx, hy, hz0, hz1]

/-- **A packed product of two pairs that read as extended reals is not declined** when both lanes
are defined. -/
theorem ideal_mul2 {L : Launch} {g : Nat} {t : TState} {f : FloatInstr} {a b : Opnd}
    {x0 x1 y0 y1 : EReal} (h : arith2 .mul 2 f a b = true)
    (hx : readERealPair L g t a = some (.ok (x0, x1)))
    (hy : readERealPair L g t b = some (.ok (y0, y1))) (h0 : mulEReal x0 y0 ≠ none)
    (h1 : mulEReal x1 y1 ≠ none) : execIdealFloat L g t (.float f) ≠ none := by
  obtain ⟨h1', h2, h3, ⟨d, hd⟩, h5⟩ := arith2_parts h
  obtain ⟨z0, hz0⟩ := Option.ne_none_iff_exists'.1 h0
  obtain ⟨z1, hz1⟩ := Option.ne_none_iff_exists'.1 h1
  simp [execIdealFloat, h1', h2, hd, h5, bindRead, hx, hy, hz0, hz1]

/-- The product of two real numbers is defined. -/
theorem mulEReal_real (r s : ℝ) : mulEReal (r : EReal) (s : EReal) ≠ none := by
  simp [mulEReal, EReal.coe_ne_top, EReal.coe_ne_bot, EReal.coe_eq_zero]

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Sites -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX

-- The pc of each site is the native machine's (`Ref.Softmax.Site.pc`).
namespace Site
export Ref.Softmax.Site (pc)
end Site

/-- Decoded instruction order includes the backward branch into the P-store block,
and the first epilogue poll as the hand-off site. -/
@[expose] def allSites : List Site :=
  [.setMaxReg,.bar0] ++ (List.finRange 64).map Site.pre ++
  [.bar20,.tmemSt,.tmemWait,.bar21,.arrive] ++ (List.finRange 64).map Site.nxt ++
  [.waitS,.shfl4,.ldS,.waitLd,.shfl5,.shfl6,.waitO,.bar22,.shfl7,.shfl8,.shfl9,.shfl10,
   .store10,.bar23,.ldL,.shfl11,.shfl12,.ldO,.waitLdO,.bar24,.stO,.waitStO,.epilogue]

theorem sites_nodup : (allSites.map Site.pc).Nodup := by decide +kernel

theorem Site.pc_range (s : Site) : (574 ≤ s.pc ∧ s.pc < 2331) ∨ s = .epilogue := by
  cases s <;> first | exact .inl (by decide) | exact .inr rfl |
    (rename_i j; left; change 574 ≤ _ + 2*j.val ∧ _ + 2*j.val < 2331; omega)

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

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

/-! ## Softmax.Control.Core -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Control
open PTX.V5.Core (b32 b64)
open PTX PTX.Proof

/-- The guards of observable instructions, the block/slot counters and the addresses
of the bias loads, TMEM operations, scratch word and barriers. The final poll also
carries the integer address inputs of the epilogue. Registers 1542 to 1544 carry the
scratch word read at pc 2252, the word its xor-2 neighbour sent and their minimum, the
sent word of shuffle 2255. The other float minima and the 64 score words require no
site facts. -/
@[expose] def ctl (r : Nat) : Bool :=
  r ∈ [3,169,175,177,478,481,483,527,610,666,1532,1533,1534,1536,1538,1540,1542,1543,1544,1611,
    1676,1709,1760,
    1993,2019,2446,2511,2608] ||
  [(85,95),(171,173),(327,331),(462,464),(485,487),(490,491),(496,497),(500,506),
   (532,533),(623,624),(792,798),(801,803),(806,809),(874,875),(940,945),(1912,1913),
   (1956,1959),(2023,2024),(2141,2204),(2206,2274)].any fun (lo,hi) => lo ≤ r && r ≤ hi

noncomputable section

@[expose] def Entry.firstToken (e : Entry) := (Lib.word e.firstWord).toNat
/-- The words past the request's first token. -/
@[expose] def Entry.past (e : Entry) : Nat := (Lib.word e.prior).toNat

@[expose] def u32 (n : Nat) := b32 (n % 2^32)
@[expose] def u64 (n : Nat) := b64 (n % 2^64)
@[expose] def u16 (n : Nat) := Value.bits 16 (BitVec.ofNat 64 n)
export Lib (sx)

/-- The relative bias base after the five wide arithmetic instructions. -/
@[expose] def biasBase (e : Entry) (t : Nat) :=
  (sx (e.firstToken + token t) * sx e.stride * 2 + e.rel +
    ((e.head + headInGroup t) * 1280 % 2^32) * 2 +
    sx (1280 + 2^32 - e.biasOffset) * 2 + t / 16 % 2 * 128) % 2^64

/-- If a tagged pointer survives the integer add, its address space survives too. -/
@[expose] def basePlus (v : Value) (a : Nat) : Value :=
  match v with
  | .ptr _ gen target off => .ptr 32 gen target (BitVec.ofInt 64 ((off.toNat : Int) + a))
  | _ => u32 ((Lib.word v).toNat + a)

@[expose] def scalarValue (e : Entry) (L : Launch) (g i r : Nat) : Value :=
  let t := g % L.block
  let n := e.split + i * e.splits
  let sb := L.sharedBase
  let rowPtr := biasBase e t
  let wide := sx (e.firstToken + token t) * sx e.stride
  let heads := (e.head + headInGroup t) * 1280 % 2^32
  match r with
  | 3 => .pred (decide (t < 32))
  | 85 => .pred (preEnabled e t)
  | 86 => .pred (decide (row t < 60)) | 87 => .pred (tokenFits e t)
  | 88 => .pred (decide (e.nbias ≤ e.split))
  | 89 => .pred (validRow e t && decide (e.nbias ≤ e.split))
  | 90 => .pred (decide (0 < e.blocks ∧ e.blocks < 2^31))
  | 91 => .pred (decide (i = e.limit)) | 92 => .pred (nextEnabled e t i)
  | 93 => .pred (decide (e.nbias ≤ n + e.splits))
  | 94 => .pred (decide (i+1 < e.blocks ∧ e.blocks < 2^31))
  | 95 => .pred (decide (i+1 < e.blocks ∧ e.blocks < 2^31 ∧ e.nbias ≤ n+e.splits))
  | 169 => .pred (decide (i = 0)) | 171 | 172 => .pred true
  | 173 => .pred (decide (e.blocks = 0 ∨ 2^31 ≤ e.blocks))
  | 175 => .pred (validRow e t) | 177 => .pred (decide (t % 128 = 0))
  | 327 => u16 (row t) | 328 => u16 (row t * 43) | 329 => u16 (token t)
  | 330 => u16 (token t * 6) | 331 => u16 (headInGroup t)
  | 462 => b32 t | 463 => e.base | 464 => b32 (t/32)
  | 478 => b32 e.split | 481 => b32 e.qlen | 483 => b32 e.nbias
  | 485 => b32 e.biasOffset | 486 => b32 e.blocks | 487 => b32 e.limit | 490 => b32 e.head
  | 491 => basePlus e.base 256 | 496 => b32 (token t) | 497 => u32 (e.head + headInGroup t)
  | 500 => u32 (sb + t%4*4) | 501 => u32 (e.splits*128) | 502 => u32 (n+e.splits)
  | 503 => u32 ((e.splits+n)*128) | 504 => b32 (i%2) | 505 => u32 (sb+i%2*8)
  | 527 => b32 e.stride | 532 => b32 e.splits | 533 => b32 e.tokens
  | 610 => e.firstWord | 623 => u32 (sb+213312) | 624 => u32 (sb+213328)
  | 666 => u32 sb | 792 => u32 (sb+212992) | 793 => b32 (t%16)
  | 794 => b32 (t/32%4*32) | 795 => b32 (t/32%4*16) | 796 => b32 (row t)
  | 797 => b32 (t*4) | 798 => b32 (t/16%2*64)
  | 801 | 802 => b32 (headInGroup t) | 803 => u32 (e.firstToken+token t)
  | 806 => b32 heads | 807 => u32 (1280+2^32-e.biasOffset)
  | 808 => b32 (t/32%4*4) | 809 => b32 (t%4*4)
  | 874 => u32 (sb+i%2*8+213280) | 875 => b32 (i/2%2) | 940 => b32 i
  | 941 => b32 (i%2*8) | 942 => b32 (i%2*128)
  | 943 => basePlus e.base (i%2*128)
  | 1532 => b32 ((i+1)%2) | 1533 => u32 (sb+212992+t/32%4*4)
  | 1709 => u32 (sb+i%2*8+213296) | 1760 => b32 0
  | 1912 => u32 (n*128) | 1913 => u32 n
  | 1956 => b64 (t/16%2*64) | 1957 => b64 rowPtr | 1958 => u64 (sx e.blocks)
  | 1959 => b64 e.limit | 1993 => b64 (i+1) | 2019 => b64 e.rel
  | 2023 => b64 e.outBase | 2024 => b64 e.lseBase
  | 2206 => u64 wide | 2207 => u64 (wide*2) | 2208 => u64 (wide*2+e.rel)
  | 2209 => u64 (wide*2+e.rel+heads*2)
  | 2210 => u64 (wide*2+e.rel+heads*2+sx (1280+2^32-e.biasOffset)*2)
  | 2446 => b64 i
  | r => if 2141 ≤ r ∧ r ≤ 2204 then u64 (sx (n*128)*2+rowPtr+2*(r-2141))
    else if 2211 ≤ r ∧ r ≤ 2274 then u64 (sx ((e.splits+n)*128)*2+rowPtr+2*(r-2211))
    else b32 0

/-- Exactly five register values depend on the last warp broadcast. -/
@[expose] def valueOf (e : Entry) (L : Launch) (g : Nat) (d : D) (r : Nat) : Value :=
  let b := (Lib.word d.held.base).toNat % 4 * 2^21
  if r = 506 then b32 b
  else if r = 944 then d.held.base
  else if r = 945 then u32 ((Lib.word d.held.base).toNat*2^21)
  else if r = 1542 then d.held.word
  else if r = 1543 then d.held.peer
  else if r = 1544 then Lib.minWord d.held.word d.held.peer
  else if r = 1534 then Lib.minWord d.held.word d.held.peer
  else if r = 1536 then Lib.minWord d.held.word d.held.peer
  else if r = 1538 then Lib.minWord d.held.word d.held.peer
  else if r = 1540 then Lib.minWord d.held.word d.held.peer
  else if r = 1611 then basePlus (basePlus e.base 256) b
  else if r = 1676 then basePlus (basePlus e.base (d.i%2*128)) b
  else scalarValue e L g d.i r

/-- The first token word of an accepted hand-off reads as integer bits. -/
theorem Entry.Ok.firstRegBits {e : Entry} (ok : e.Ok) : (Ref.Mma.wordBits e.firstWord).isSome := by
  have h := ok.firstBits
  cases hv : e.firstWord <;> simp_all [bitsOf, Ref.Mma.wordBits]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

end
end

/-! ## Softmax.Cnt -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

/-- Successful S and O polls, and this thread's P notifications. -/

@[expose] def Cnt.bump (c : Cnt) (ev : Event) : Cnt :=
  ⟨c.s + (V5.okPollAt 1257 ev).toNat,c.o + (V5.okPollAt 2239 ev).toNat,
   c.p + (ev.pc == 1013).toNat⟩

@[expose] def Site.afterS : Site → Bool
  | .setMaxReg | .bar0 | .pre _ | .nxt _ | .waitS | .epilogue => false
  | _ => true

@[expose] def Site.afterO : Site → Bool
  | .bar22 | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .store10 | .bar23 | .ldL | .shfl11
  | .shfl12 | .ldO | .waitLdO | .bar24 | .stO | .waitStO | .bar20 | .tmemSt | .tmemWait
  | .bar21 | .arrive => true
  | _ => false

@[expose] def counts (t : Nat) (d : D) : Cnt :=
  ⟨d.i + d.site.afterS.toNat,if d.site.afterO then d.i else d.i-1,
    if t%128=0 then d.i else 0⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Data.Machine -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

noncomputable section

/-- **The data facts** of a site, with the words of the state. -/
@[expose] def dFS (L : Launch) (s : Site) (v : Vals) : List (Nat × Value) :=
  match s with
  | .setMaxReg | .bar0 => [entryFact L]
  | .pre _ => [entryFact L, (498, scaleW L)]
  | .epilogue => []
  | .waitLdO => Ref.SoftmaxVals.rsFacts0 (rsV L v)
  | .bar24 | .stO => Ref.SoftmaxVals.rsFacts2 (rsV L v)
  | s => [(498, scaleW L), (1914, v.m)] ++ if inRound s then alphaFacts L v else []

theorem dFS_congr (L : Launch) (s : Site) {v w : Vals} (h : v.main w) :
    dFS L s v = dFS L s w := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr : rsV L v = rsV L w := by funext r; simp only [rsV, h1, h2, h3]
  cases s <;> simp only [dFS, alphaFacts, hr, h1, h2]

/-- **The data facts** of a state. -/
@[expose] def dF (L : Launch) (d : D) : List (Nat × Value) := dFS L d.c.site d.v

/-- The data facts are those of the native value machine (`Ref/SoftmaxVals.lean`). -/
theorem dFS_native (L : Launch) (s : Site) (v : Vals) :
    dFS L s v = Ref.SoftmaxVals.dFS L s v := by
  cases s <;> rfl

theorem dF_native (L : Launch) (d : D) : dF L d = Ref.SoftmaxVals.dF L d :=
  dFS_native L _ _

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Measure -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

/-- Execution order within the block, including the backward jump into P publication. -/
@[expose] def Site.position : Site → Nat
  | .nxt j => j.val | .waitS => 64 | .shfl4 => 65 | .ldS => 66 | .waitLd => 67
  | .shfl5 => 68 | .shfl6 => 69 | .waitO => 70 | .bar22 => 71 | .shfl7 => 72
  | .shfl8 => 73 | .shfl9 => 74 | .shfl10 => 75 | .store10 => 76 | .bar23 => 77
  | .ldL => 78 | .shfl11 => 79 | .shfl12 => 80 | .ldO => 81 | .waitLdO => 82
  | .bar24 => 83 | .stO => 84 | .waitStO => 85 | .bar20 => 86 | .tmemSt => 87
  | .tmemWait => 88 | .bar21 => 89 | .arrive => 90 | _ => 0

@[expose] def measure (e : Entry) (d : D) :=
  91*(e.limit-d.i) + match d.site with
    | .setMaxReg => 156 | .bar0 => 155 | .pre j => 154-j.val | .epilogue => 0
    | s => 90-s.position

theorem position_bound (s : Site) : s.position ≤ 90 := by
  cases s <;> simp only [Site.position] <;> omega

theorem measure_bound {e t d} (h : Inv e t d) : measure e d ≤ 91*2^31+156 := by
  have lim := h.entry.limitEq
  have small : e.limit < 2^31 := by split at lim <;> omega
  unfold measure
  generalize d.site = s
  cases s <;> dsimp only <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Nc -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Control
open PTX

/-- No event payload stops an active Softmax fragment. -/
public theorem no_stop {ent L g d e} (live : d.site ≠ .epilogue) :
    next ent L g d e ≠ some none := by
  intro stop
  cases hs : d.site <;> simp only [next,hs] at stop
  all_goals repeat' first | (solve | cases stop) | (solve | simp [hs] at live) | split at stop

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

end

/-! ## Softmax.Publication -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

/-- The prologue has already published the count pair on entry. The second
rendezvous at pc 575 lets the reduction reuse its bytes at pc 2250. -/
@[expose] def publicationPhase : Site → Nat
  | .setMaxReg | .bar0 => 1
  | _ => 2

private theorem site_hit_Publication (s : Site) : s.pc ∈ Lib.barOneSites ↔ s = .bar0 := by
  cases s <;> first | decide | (rename_i j; revert j; decide +kernel)

/-- A continuing softmax step increments the publication phase exactly once. -/
theorem publication_next {entry L g d ev dn}
    (hn : Control.next entry L g d ev = some (some dn)) :
    publicationPhase dn.site = publicationPhase d.site +
      (if d.site.pc ∈ Lib.barOneSites then 1 else 0) := by
  simp only [site_hit_Publication]
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at hn
  all_goals repeat' split at hn
  all_goals cases hn
  all_goals rfl

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Requests -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

/-- Requests before a state: the prologue's, then this role's own at its entry. -/
@[expose] def requestPhase : Site → Nat
  | .setMaxReg => 1
  | _ => 2

private theorem site_hit_Requests (s : Site) : s.pc ∈ Lib.requestPcs ↔ s = .setMaxReg := by
  cases s <;> first | decide | (rename_i j; revert j; decide +kernel)

/-- A continuing softmax step counts the request of its entry. -/
theorem request_next {entry L g d ev dn}
    (hn : Control.next entry L g d ev = some (some dn)) :
    requestPhase dn.site = requestPhase d.site +
      (if d.site.pc ∈ Lib.requestPcs then 1 else 0) := by
  simp only [site_hit_Requests]
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at hn
  all_goals repeat' split at hn
  all_goals cases hn
  all_goals rfl

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.ScratchIteration -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open _root_.PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

@[expose] def needsPrevious : Site → Bool
  | .waitO | .bar22 | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .store10 | .bar23 | .ldL
  | .shfl11 | .shfl12 | .ldO | .waitLdO | .bar24 | .stO | .waitStO => true
  | _ => false

private theorem loop_early (e t i) : needsPrevious (loopSite e t i)=false := by
  unfold loopSite; split_ifs <;> rfl

theorem previous_next {ent L g d ev dn}
    (before : needsPrevious d.site=true → 0<d.i)
    (step : Control.next ent L g d ev=some (some dn)) : needsPrevious dn.site=true → 0<dn.i := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals dsimp only
  all_goals first | exact before | exact fun _ => before rfl | (intro h; cases h; done) |
    (rw [loop_early]; simp) | (intro; omega)

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Ref -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open _root_.PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

/-- The sites of the rescale of the accumulator: from the `o_done` poll to the wait for the
rescale store. -/
@[expose] def Site.late : Site → Bool
  | .waitO | .bar22 | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .store10 | .bar23 | .ldL | .shfl11
  | .shfl12 | .ldO | .waitLdO | .bar24 | .stO | .waitStO => true
  | _ => false

/-- The first iteration goes directly from the reduction to P publication.
Consequently the O poll, and with it every site of the rescale (the load and the store of the
accumulator), can occur only on a later iteration. -/
structure Ref (t : Nat) (d : D) (c : Cnt) : Prop where
  ledger : c = counts t d
  late : d.site.late = true → 0 < d.i

theorem Ref.oWait {t d c} (r : Ref t d c) : d.site = .waitO → 0 < d.i :=
  fun h => r.late (by rw [h]; rfl)

theorem initial_ref (t : Nat) : Ref t {} ⟨0,0,0⟩ :=
  ⟨by simp [counts,Site.afterO,Site.afterS],nofun⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Data.Shape -/

section

public section

/-! # Where the round's sites sit in the control machine's successor

The round's sites (`inRound`) lead to each other and to `bar20` only, `bar20` from the three sites
the words are updated at; the shuffle of pc 1838 leads into the round; the sites before the loop
(`early`) have no successor outside them but the loop's. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

/-- The sites before the loop. -/
@[expose] def early : Site → Bool
  | .setMaxReg | .bar0 | .pre _ => true
  | _ => false

private theorem loop_round (e : Entry) (t i : Nat) : inRound (loopSite e t i) = false := by
  unfold loopSite; split <;> first | rfl | (split <;> rfl)

private theorem loop_early (e : Entry) (t i : Nat) : early (loopSite e t i) = false := by
  unfold loopSite; split <;> first | rfl | (split <;> rfl)

/-- **The successor of a control state** keeps the round's sites together. -/
theorem next_shape {e : Entry} {L : Launch} {g : Nat} {d dn : Control.D} {ev : Event}
    (step : Control.next e L g d ev = some (some dn)) :
    (d.site = .shfl5 → dn.site = .shfl6) ∧
    (d.site ≠ .shfl5 → inRound d.site = false → inRound dn.site = false) ∧
    (inRound d.site = true → inRound dn.site = true ∨
      (dn.site = .bar20 ∧ (d.site = .shfl6 ∨ d.site = .shfl12 ∨ d.site = .waitStO))) ∧
    (early dn.site = true → early d.site = true) := by
  obtain ⟨s, i, v⟩ := d
  cases s <;> simp only [Control.next, advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals dsimp only
  all_goals (try simp only [loop_round, loop_early]); all_goals simp_all [inRound, early]

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.Site -/

section

public section

/-! # Softmax register facts by site

The site determines which data facts are present. The running maximum is preserved across
events that do not update it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.EventFrame Control

noncomputable section

/-- The registers of the data facts of a site. -/
@[expose] def dKeys (s : Site) : List Nat :=
  match s with
  | .setMaxReg | .bar0 => [525]
  | .pre _ => [525, 498]
  | .epilogue => []
  | .waitLdO => (Ref.SoftmaxVals.rsFacts0 fun _ => b32 0).map Prod.fst
  | .bar24 | .stO => (Ref.SoftmaxVals.rsFacts2 fun _ => b32 0).map Prod.fst
  | s => [498, 1914] ++ if inRound s then [1522, 168, 507] else []

theorem dFS_keys (L : Launch) (s : Site) (v : Vals) : (dFS L s v).map Prod.fst = dKeys s := by
  cases s <;> rfl

/-- The sites whose events change a word of the data facts (or, for the preloads, may). -/
@[expose] def plainB : Site → Bool
  | .shfl5 | .shfl6 | .shfl12 | .waitStO | .ldO | .bar0 | .pre _ => false
  | _ => true

/-- The words of the data facts do not change at an event of a plain site. -/
theorem record_main {L : Launch} {d : D} (ev : Event) (z : Site) (h : plainB d.c.site = true) :
    (record L d ev z).main d.v := by
  unfold record
  split <;> simp_all [Vals.main, plainB] <;> split <;> simp

/-- The running maximum does not change at the other sites' events. -/
theorem record_m {L : Launch} {d : D} (ev : Event) (z : Site) (h6 : d.c.site ≠ .shfl6)
    (h12 : d.c.site ≠ .shfl12) (hw : d.c.site ≠ .waitStO) (h0 : d.c.site ≠ .bar0)
    (hp : ∀ j, d.c.site ≠ .pre j) : (record L d ev z).m = d.v.m := by
  unfold record
  split <;> simp_all <;> split <;> simp

/-- ... nor at a preload that does not leave the preloads. -/
theorem record_main_pre {L : Launch} {d : D} (ev : Event) (z : Site) (j : Fin 64)
    (h : d.c.site = .pre j) (hz : ¬loopB z) : (record L d ev z).main d.v := by
  unfold record
  split <;> simp_all [Vals.main, loopB]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.TabGoal -/

section

public section

/-! # Facts by position with jumps, at the first stop

The table's facts hold at the first stop after a state of the region, or the thread is dead
(`goal_tabJ`), given the stop's position; a segment of a generated run is a jump of the table
(`jump_segU`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (Holds)
open PTX.V5.Core (Stops)
open LocalFacts (SegU)
open PhaseFacts (TabAt TabGood evAtB inIvs phi rtg_tableJ tabScan)
open PTX PTX.Proof

noncomputable section
variable {L : Launch} {g : Nat}

/-- **The table's facts hold at the first stop**, or the thread is dead. -/
theorem goal_tabJ {ivs : List (Nat × Nat)} {keys : Nat → List Nat} {post spec : Nat → Bool}
    {V1 V2 : Nat → Value} {F : List (Nat × Value)} {u : TState} {q : Nat}
    (hscan : tabScan kernel ivs keys post spec = true)
    (hS : ∀ pc, inIvs ivs pc = true → spec pc = false → V5.Core.SegFreePc Assumptions.all pc)
    (hjump : ∀ pc, spec pc = true → inIvs ivs pc = true → ∀ t : TState, t.pc = pc →
      t.fault = none → TabAt keys post V1 V2 t →
      (∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t w ∧ t ≠ w ∧
        TabGood kernel ivs keys post V1 V2 w) ∨
        V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t)
    (hu : TabGood kernel ivs keys post V1 V2 u)
    (hstops : (∀ t'', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t'' →
      Stops kernel Assumptions.all L g t'' → t''.pc = q) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u)
    (hconv : ∀ R, Holds R (phi keys post V1 V2 q) → Holds R F) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Holds t'.regs F) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  by_cases hD : V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u
  · exact .inr hD
  refine .inl fun t' hr hs => ?_
  rcases hstops with hst | hd
  · rcases rtg_tableJ Lib.rulesFrame hscan hS hjump hu hr hs with ⟨-, -, -, hh⟩ | hd
    · rw [hst t' hr hs] at hh
      exact hconv _ hh
    · exact absurd hd hD
  · exact absurd hd hD

/-- **A segment of a run is a jump of the table.** -/
theorem jump_segU {ivs : List (Nat × Nat)} {keys : Nat → List Nat} {post : Nat → Bool}
    {V1 V2 : Nat → Value} {s q : Nat} {F G : List (Nat × Value)}
    (h : SegU kernel Assumptions.all L g s F q G) (hne : s ≠ q)
    (hq : (inIvs ivs q || evAtB kernel q) = true)
    (hF : ∀ R, Holds R (phi keys post V1 V2 s) → Holds R F)
    (hG : ∀ R, Holds R G → Holds R (phi keys post V1 V2 q)) :
    ∀ t : TState, t.pc = s → t.fault = none → TabAt keys post V1 V2 t →
      (∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t w ∧ t ≠ w ∧
        TabGood kernel ivs keys post V1 V2 w) ∨
        V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  intro t hpc hf hT
  obtain ⟨hsub, hacc, hH⟩ := hT
  rcases h t ⟨hpc, hsub, hacc, hf, hF _ (hpc ▸ hH)⟩ with ⟨u, hr, hu⟩ | hd
  · obtain ⟨hu1, hu2, hu3, -, hu5⟩ := hu
    refine .inl ⟨u, hr, fun e => hne (by rw [← hpc, e, hu1]), ?_, hu2, hu3, ?_⟩
    · rwa [hu1]
    · rw [hu1]
      exact hG _ hu5
  · exact .inr hd

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.Words -/

section

public section

/-! # The bias words and their packs

The 64 bias words (16 bits) of the preloads (registers 263 to 326) and of the loop's loads
(registers 332 and 334 to 396), and the 32 packs of their pairs (registers 1916 to 1947) that the
first window reads. `wF` is the family of facts of a state: the words loaded so far (`Vals.ld`) and
the packs of the words of the round before (`Vals.cur`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof

noncomputable section

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.MeasureNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

set_option maxRecDepth 100000

private theorem loop_upper (e : Entry) (t i : Nat) (v : Carry) :
    measure e ⟨loopSite e t i,i,v⟩ ≤ 91*(e.limit-i)+90 := by
  unfold loopSite; split_ifs <;> simp only [measure,Site.position] <;> omega

theorem measure_next {e L g d dn ev} (hi : Inv e (g%L.block) d)
    (h : Control.next e L g d ev = some (some dn)) :
    measure e dn + ev.counts.toNat ≤ measure e d := by
  have cnt : ev.counts.toNat ≤ 1 := by cases ev.counts <;> decide
  obtain ⟨s,i,v⟩ := d
  cases s with
  | arrive | bar21 =>
    have lt := hi.loop nofun nofun nofun (fun _ => nofun)
    simp only [Control.next] at h
    repeat' split at h
    all_goals cases h
    all_goals first
      | (apply Nat.le_trans (Nat.add_le_add (loop_upper ..) cnt); simp only [measure,Site.position]
         change i<e.limit at lt; omega)
      | (simp only [measure,Site.position]; omega)
  | pre j =>
    cases h
    by_cases bound : j.val+1<64
    · simp only [dite_eq_left bound,measure]; omega
    · simp only [dite_eq_right bound]
      exact Nat.le_trans (Nat.add_le_add (loop_upper ..) cnt) (by
        change _ ≤ 91*(e.limit-i)+(154-j.val); omega)
  | bar0 =>
    cases h
    by_cases enabled : preEnabled e (g%L.block)
    · simp only [enabled,↓reduceIte,measure]; omega
    · simp only [Bool.not_eq_true] at enabled
      simp only [enabled,Bool.false_eq_true,↓reduceIte]
      exact Nat.le_trans (Nat.add_le_add (loop_upper ..) cnt) (by
        change _ ≤ 91*(e.limit-i)+155; omega)
  | waitS | waitO =>
    obtain ⟨p,k⟩ := ev
    cases k with
    | wait l q ok a sc =>
      cases ok <;> cases h <;> simp [measure,Site.position,Event.counts]
    | _ => cases h
  | epilogue => cases h
  | _ =>
    simp only [Control.next] at h
    repeat' split at h
    all_goals try contradiction
    all_goals cases h
    all_goals simp only [measure,Site.position]
    all_goals omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Time -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

@[expose] def time (d : D) : Nat :=
  match d.site with
  | .setMaxReg => Lib.Slots.enter | .bar0 => Lib.Slots.reuse | .pre j => 293+4*j.val
  | .epilogue => Lib.Slots.finish
  | s => Lib.Slots.softmax d.i+s.position

theorem time_floor (d : D) : 2 ≤ time d := by
  unfold time
  split
  · decide
  · decide
  · exact Nat.le_trans (by decide : 2 ≤ 293) (Nat.le_add_right ..)
  · decide
  · change 2 ≤ 1000 + 400*d.i + 200 + _
    omega

theorem arrive_time (i : Nat) (v : Carry) :
    time ⟨.arrive,i,v⟩ = Lib.Slots.probArrival i := rfl

theorem poll_times (i : Nat) (v : Carry) :
    time ⟨.waitS,i,v⟩ = Lib.Slots.scoreWait i ∧ time ⟨.waitO,i,v⟩ = Lib.Slots.doneWait i := by
  exact ⟨rfl,rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.RegLedger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

theorem reg_ledger (s : Site) :
    Lib.ledgerOk s.pc (publicationPhase s) (requestPhase s) = true := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem request_group (s : Site) (h : s.pc ∈ Lib.requestPcs) : Lib.dataReq s.pc = true := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.ShuffleCount -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open _root_.PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

/-- The sites whose event is a warp shuffle. -/
@[expose] def Site.isShuffle : Site → Bool
  | .shfl4 | .shfl5 | .shfl6 | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .shfl11 | .shfl12 => true
  | _ => false

/-- Shuffles of round `i` done before the site. -/
@[expose] def shflInRound (s : Site) (i : Nat) : Nat :=
  match s with
  | .shfl4 => 0
  | .ldS | .waitLd | .shfl5 => 1
  | .shfl6 => 2
  | .waitO | .bar22 | .shfl7 => 3
  | .shfl8 => 4
  | .shfl9 => 5
  | .shfl10 => 6
  | .store10 | .bar23 | .ldL | .shfl11 => 7
  | .shfl12 => 8
  | .ldO | .waitLdO | .bar24 | .stO | .waitStO | .bar20 | .tmemSt | .tmemWait | .bar21
  | .arrive => if i=0 then 3 else 9
  | _ => 0

/-- The shuffles done since the Softmax handoff. -/
@[expose] def shflCount (d : D) : Nat := Lib.shflBase d.i+shflInRound d.site d.i

private theorem loop_in (e t i) : shflInRound (loopSite e t i) i=0 := by
  unfold loopSite
  split <;> first | rfl | (split <;> rfl)

theorem shfl_next {ent L g d ev dn} (before : needsPrevious d.site=true → 0<d.i)
    (step : Control.next ent L g d ev=some (some dn)) :
    shflCount dn=shflCount d+d.site.isShuffle.toNat := by
  obtain ⟨s,i,v⟩ := d
  have pos : needsPrevious s=true → 0 < i := before
  cases s <;> simp only [Control.next,advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals simp only [shflCount,Site.isShuffle]
  all_goals try rw [loop_in]
  all_goals simp only [shflInRound,Lib.shflBase,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,
    Nat.add_one_ne_zero,ite_false]
  all_goals first | omega | (split <;> omega) | (have := pos rfl; split <;> omega)

set_option maxRecDepth 10000 in
/-- The loop leaves for the epilogue only at its limit. -/
theorem epilogue_limit {ent L g d ev dn}
    (step : Control.next ent L g d ev=some (some dn)) (site : dn.site=.epilogue) :
    dn.i=ent.limit := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first | assumption | (simp at site)

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Ledger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

theorem counts_loop (e : Entry) (t i : Nat) (v : Carry) :
    counts t ⟨loopSite e t i,i,v⟩ = ⟨i,i-1,if t%128=0 then i else 0⟩ := by
  unfold loopSite
  split <;> first | rfl | (split <;> rfl)

/-- Away from the three object sites none of the three counts changes. -/
theorem bump_other (c : Cnt) (ev : Event) (hs : ev.pc ≠ 1257) (ho : ev.pc ≠ 2239)
    (hp : ev.pc ≠ 1013) : c.bump ev = c := by
  have ok (pc : Nat) (hne : ev.pc ≠ pc) : V5.okPollAt pc ev = false := by
    obtain ⟨p,k⟩ := ev
    cases k <;> try rfl
    rename_i _ _ success _ _
    cases success <;> simp_all [V5.okPollAt]
  simp [Cnt.bump,ok _ hs,ok _ ho,beq_eq_false_iff_ne.mpr hp]

theorem bias_other (b : Bool) (j : Fin 64) :
    let p := if b then (Site.pre j).pc else (Site.nxt j).pc
    p ≠ 1257 ∧ p ≠ 2239 ∧ p ≠ 1013 := by
  revert b j; decide +kernel

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Data.Rescale -/

section

public section

/-! # The facts of the rescale window

From the load of the accumulator (pc 2260) to the store of the rescaled words (pc 2328) the data
facts of a state are the generated run's (`Gen/SoftmaxRescale.lean`), as functions of the round's
words and the loaded words (`rsV`). The round's facts are among them. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

noncomputable section
variable {L : Launch}

theorem alphaVal_m (c m mx : Value) : Lib.alphaVal c m mx 1914 = m := by
  simp [Lib.alphaVal, Lib.alphaIn, Function.update]

theorem alphaVal_mx (c m mx : Value) : Lib.alphaVal c m mx 1522 = mx := by
  simp [Lib.alphaVal, Lib.alphaIn, Function.update]

theorem alphaVal_c (c m mx : Value) : Lib.alphaVal c m mx 498 = c := by
  simp [Lib.alphaVal, Lib.alphaIn, Function.update]

/-- The destination registers of the accumulator load (pc 2260). -/
@[expose] def ovRegs : List Nat := (List.range 64).map (1547 + ·)

theorem zip_mem (v : Vals) {vals : List Value} (hl : vals.length = 64) {r : Nat} (h1 : 1547 ≤ r)
    (h2 : r < 1611) : (r, rsV L {v with ov := vals} r) ∈ ovRegs.zip vals := by
  have hr : r - 1547 < 64 := by omega
  rw [List.mem_iff_getElem?]
  refine ⟨r - 1547, ?_⟩
  simp [ovRegs, rsV, h1, h2, hl, hr]

/-- **The facts after the load**: the round's facts and the loaded words. -/
theorem rs0_of_load (v : Vals) {vals : List Value} (hl : vals.length = 64) :
    ∀ x ∈ Ref.SoftmaxVals.rsFacts0 (rsV L {v with ov := vals}),
      x ∈ ([(498, scaleW L), (1914, v.m)] ++ alphaFacts L v) ++ ovRegs.zip vals := by
  intro x hx
  simp only [Ref.SoftmaxVals.rsFacts0, List.mem_map, List.mem_append, List.mem_cons,
    List.mem_range, List.not_mem_nil, or_false] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  rcases hr with ((rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | rfl
  all_goals first
    | exact List.mem_append_right _ (zip_mem v hl (by omega) (by omega))
    | (apply List.mem_append_left
       simp [rsV, alphaFacts, alphaVal_c, alphaVal_m, alphaVal_mx])

/-- The round's facts are among those of the start of the rescale run. -/
theorem round_sub_rs0 (v : Vals) :
    ∀ x ∈ [(498, scaleW L), (1914, v.m)] ++ alphaFacts L v,
      x ∈ Ref.SoftmaxVals.rsFacts0 (rsV L v) := by
  rintro ⟨r, w⟩ hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, alphaFacts,
    Prod.mk.injEq] at hx
  rcases hx with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Ref.SoftmaxVals.rsFacts0, rsV, alphaVal_c, alphaVal_m, alphaVal_mx]

/-- The round's facts are among those of the end of the rescale run. -/
theorem round_sub_rs2 (v : Vals) :
    ∀ x ∈ [(498, scaleW L), (1914, v.m)] ++ alphaFacts L v,
      x ∈ Ref.SoftmaxVals.rsFacts2 (rsV L v) := by
  rintro ⟨r, w⟩ hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, alphaFacts,
    Prod.mk.injEq] at hx
  rcases hx with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Ref.SoftmaxVals.rsFacts2, rsV, alphaVal_c, alphaVal_m, alphaVal_mx]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.Round -/

section

public section

/-! # The words of the rounds, from the shuffles of pc 1838

The running maximum and the round's new maximum of the value machine as functions of the words the
thread's shuffles of pc 1838 sent and received (`roundWords`): the running maximum after the
rounds before is the fold of `mNext` over them. `RoundInv` is what the value state keeps of the
words, and `round_step` that it survives every step of the machine. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Core (b32)
open PTX PTX.Proof Control

noncomputable section

/-- What a value state keeps of the words of the rounds before. -/
@[expose] def RoundInv (L : Launch) (ps : List (Value × Value)) (y : D) : Prop :=
  (early y.c.site = true → ps = []) ∧
  (inRound y.c.site = false → y.v.m = mAfter (scaleW L) ps) ∧
  (inRound y.c.site = true → ∃ ps0 p, ps = ps0 ++ [p] ∧ y.v.m = mAfter (scaleW L) ps0 ∧
    y.v.mx = Lib.mxWord y.v.m p.1 p.2)

theorem round_init (L : Launch) : RoundInv L [] ({} : D) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun h => ?_⟩
  cases h

private theorem site_1838 (s : Site) (h : s.pc = 1838) : s = .shfl5 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem round_early (s : Site) (h : early s = true) : inRound s = false := by
  cases s <;> simp_all [early, inRound]

/-- **The words survive a step.** -/
theorem round_step {e : Entry} {L : Launch} {g : Nat} {ps : List (Value × Value)} {old y : D}
    {ev : Event} (inv : RoundInv L ps old) (hn : succ e L g old ev = some (some y))
    (pc : ev.pc = old.c.site.pc) (kind : old.c.site = .shfl5 → ∃ m a b c r ok,
      ev.kind = .shfl m a b c r ok) : RoundInv L (ps ++ wordOf ev) y := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  obtain ⟨s5, out, inn, back⟩ := next_shape hnc
  obtain ⟨e1, e2, e3⟩ := inv
  by_cases h5 : old.c.site = .shfl5
  · obtain ⟨m, a, b, c, r, ok, hk⟩ := kind h5
    have hpc : ev.pc = 1838 := by rw [pc, h5]; rfl
    obtain ⟨p, k⟩ := ev
    change p = 1838 at hpc
    subst hpc
    change k = _ at hk
    subst hk
    have s6 := s5 h5
    have e2' := e2 (by rw [h5]; rfl)
    refine ⟨fun h => ?_, fun h => ?_, fun _ => ⟨ps, (a, r), rfl, ?_, ?_⟩⟩
    · rw [s6] at h; cases h
    · rw [s6] at h; cases h
    · simpa [record, h5] using e2'
    · simp [record, h5, e2']
  · have w : wordOf ev = [] := by
      obtain ⟨p, k⟩ := ev
      change p = old.c.site.pc at pc
      have : p ≠ 1838 := fun h => h5 (site_1838 _ (pc ▸ h))
      cases k <;> simp [wordOf, this]
    rw [w, List.append_nil]
    by_cases hr : inRound old.c.site = true
    · obtain ⟨ps0, p, hps, hm, hmx⟩ := e3 hr
      rcases inn hr with hr' | ⟨hb, hs⟩
      · have keep : (record L old ev c'.site).m = old.v.m ∧
            (record L old ev c'.site).mx = old.v.mx := by
          have nb : c'.site ≠ .bar20 := fun h => by rw [h] at hr'; cases hr'
          cases hs : old.c.site <;> simp_all [record, inRound]
          split <;> simp_all
        refine ⟨fun h => ?_, fun h => ?_, fun _ => ⟨ps0, p, hps, ?_, ?_⟩⟩
        · rw [e1 (back h)] at hps; simp at hps
        · rw [hr'] at h; cases h
        · exact keep.1.trans hm
        · exact keep.2.trans (hmx.trans (by rw [keep.1]))
      · have upd : (record L old ev c'.site).m = Lib.mNext (scaleW L) old.v.m old.v.mx := by
          rcases hs with hs | hs | hs <;> simp [record, hs, hb]
        refine ⟨fun h => ?_, fun _ => ?_, fun h => ?_⟩
        · rw [hb] at h; cases h
        · rw [upd, hps, mAfter_append]
          simp [hm, hmx]
        · rw [hb] at h; cases h
    · have hr0 : inRound old.c.site = false := by simpa using hr
      have n1 := out h5 hr0
      have back' : early c'.site = true → ps = [] := fun h => e1 (back h)
      refine ⟨back', fun h => ?_, fun h => by rw [n1] at h; cases h⟩
      by_cases hearly : early old.c.site = true
      · have ps0 := e1 hearly
        subst ps0
        have hm : old.v.m = b32 4286578688 := by simpa [mAfter] using e2 hr0
        simp only [mAfter, List.foldl_nil]
        cases hs : old.c.site <;> simp only [early, hs, Bool.false_eq_true] at hearly
        · simp [record, hs, hm]
        · simp only [record, hs]; split <;> simp_all [PTX.V5.Core.b32, V5.Core.b32]
        · simp only [record, hs]; split <;> (try split_ifs) <;>
            simp_all [PTX.V5.Core.b32, V5.Core.b32]
      · have keep : (record L old ev c'.site).m = old.v.m := by
          refine record_m ev _ (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_)
            (fun j h => ?_) <;> simp_all [early, inRound]
        simpa [keep] using e2 hr0

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.WordsTab -/

section

public section

/-! # The bias words by position

On every path from the barrier of pc 575 or the last preload (pc 806) to a loop site (`wtab true`),
and from the barrier of pc 1012 or the arrival of pc 1013 to one (`wtab false`), the thread moves
the defaults into the registers of the loads (the loads may be skipped), packs the words and sets
the defaults of the loop's loads. `wKeys` lists, for each position, the registers whose facts
(`wV1`, and `wV2` once the defaults of the loop's words are set) hold there; `wSpec` the
positions of the moves. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- Record the result of one decoded bias-word operation. -/
@[expose] def WSp.upd (sp : WSp) (V : Nat → Value) (r : Nat) : Value :=
  if r = sp.dst then Ref.Vals.okVal (.bits 32 0) (sp.out V) else V r

/-- Compare the decoded move with the operation selected by the bias table. -/
@[expose] def WSp.codeB (sp : WSp) (pc : Nat) : Bool :=
  match kernel.code[pc]?, sp.op with
  | some ⟨none, .move actual⟩, .move expected => decide (actual = expected)
  | _, _ => false

theorem WSp.code_of {sp : WSp} {pc : Nat} (h : sp.codeB pc = true) :
    kernel.code[pc]? = some ⟨none, sp.op⟩ := by
  unfold WSp.codeB at h
  split at h <;> simp_all

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Producer -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open _root_.PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

@[expose] def beforeArrival (r : Nat) (d : D) := d.i≤r ∧ d.site≠.epilogue

theorem arrival_clock {r d} (h : beforeArrival r d) : time d≤Lib.Slots.probArrival r ∧
    (time d=Lib.Slots.probArrival r → d.site=.arrive ∧ d.i=r) := by
  obtain ⟨s,i,v⟩ := d
  obtain ⟨le,live⟩ := h
  change i≤r at le
  change s≠.epilogue at live
  have last (s : Site) : s.position=90 → s=.arrive := by
    cases s <;> first | decide | (rename_i j; revert j; decide +kernel)
  have bound := position_bound s
  unfold time Lib.Slots.probArrival
  split
  · simp only [Lib.Slots.enter,Lib.Slots.softmax,Lib.Slots.frame]; omega
  · simp only [Lib.Slots.reuse,Lib.Slots.softmax,Lib.Slots.frame]; omega
  · rename_i j _
    have := j.isLt
    simp only [Lib.Slots.softmax,Lib.Slots.frame]; omega
  · contradiction
  · simp only [Lib.Slots.softmax,Lib.Slots.frame,Lib.Slots.stride]
    exact ⟨by omega,fun eq => ⟨last s (by omega),by omega⟩⟩

set_option maxRecDepth 4096 in
theorem before_arrival_step {r g d ev dn} {ent : Entry} {L : Launch}
    (lane : g%L.block=0) (hi : r<ent.limit)
    (h : beforeArrival r d) (absent : d.site=.arrive → d.i≠r)
    (step : Control.next ent L g d ev=some (some dn)) : beforeArrival r dn := by
  obtain ⟨s,i,v⟩ := d
  obtain ⟨le,live⟩ := h
  change i≤r at le
  change s=.arrive → i≠r at absent
  have loop (j : Nat) (small : j≤r) : loopSite ent 0 j ≠ .epilogue := by
    simp [loopSite,show j≠ent.limit by omega]
    split <;> decide
  cases s <;> simp only [Control.next,lane,Nat.zero_mod,ite_true] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals simp only [beforeArrival,advance]
  all_goals try solve | constructor <;> first | exact le | (intro eq; cases eq)
  all_goals try exact ⟨le,loop i le⟩
  have lt := absent rfl
  exact ⟨by omega,loop _ (by omega)⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.RefNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

set_option maxRecDepth 100000

private theorem other_pc (s : Site) (a : s ≠ .waitS) (b : s ≠ .waitO) (c : s ≠ .arrive) :
    s.pc ≠ 1257 ∧ s.pc ≠ 2239 ∧ s.pc ≠ 1013 := by
  cases s <;> first | contradiction | decide | exact bias_other true _ | exact bias_other false _

private theorem loop_not_late (e : Entry) (t i : Nat) : (loopSite e t i).late = false := by
  unfold loopSite; split_ifs <;> rfl

private theorem other {ent : Entry} {L : Launch} {g i : Nat} {s : Site} {v : Carry}
    {ev : Event} {dn : D} (ow : s.late = true → 0 < i)
    (pc : ev.pc = s.pc) (hs : s ≠ .waitS) (ho : s ≠ .waitO) (ha : s ≠ .arrive)
    (hn : Control.next ent L g ⟨s,i,v⟩ ev = some (some dn)) :
    Ref (g%L.block) dn ((counts (g%L.block) ⟨s,i,v⟩).bump ev) := by
  obtain ⟨a,b,c⟩ := other_pc s hs ho ha
  rw [bump_other _ _ (pc ▸ a) (pc ▸ b) (pc ▸ c)]
  cases s <;> try contradiction
  all_goals simp only [Control.next] at hn
  all_goals repeat' split at hn
  all_goals try contradiction
  all_goals cases hn
  all_goals try subst i
  all_goals constructor
  all_goals first
    | rfl | (intro h; cases h; done) | (intro h; change 0 < i; omega)
    | (intro eq; rw [loop_not_late] at eq; cases eq)
    | (intro _; exact ow rfl)
    | (simp only [advance,counts_loop]; rfl)
    | (simp only [advance,counts_loop]; simp_all [counts,Site.afterS,Site.afterO])

theorem ref_next {ent : Entry} {L : Launch} {g : Nat} {d dn : D} {ev : Event} {c : Cnt}
    (inv : Inv ent (g%L.block) d)
    (ref : Ref (g%L.block) d c) (pc : ev.pc = d.site.pc)
    (hn : Control.next ent L g d ev = some (some dn)) :
    Ref (g%L.block) dn (c.bump ev) := by
  obtain ⟨s,i,v⟩ := d
  obtain ⟨rfl,ow⟩ := ref
  by_cases hs : s = .waitS
  · subst s
    obtain ⟨p,k⟩ := ev
    cases pc
    simp only [Control.next] at hn
    split at hn <;> try contradiction
    rename_i _ _ _ ok _ _
    cases ok <;> cases hn <;> constructor <;> first | rfl | (intro h; cases h)
  by_cases ho : s = .waitO
  · subst s
    have positive : 0 < i := ow rfl
    obtain ⟨p,k⟩ := ev
    cases pc
    simp only [Control.next] at hn
    split at hn <;> try contradiction
    rename_i _ _ _ ok _ _
    cases ok <;> cases hn <;> constructor <;> first
      | rfl | (intro h; cases h; done) | exact fun _ => positive |
      (simp [counts,Cnt.bump,Site.afterS,Site.afterO,V5.okPollAt]; omega)
  by_cases ha : s = .arrive
  · subst s
    have lead := inv.lead rfl
    cases hn
    constructor
    · rw [show (advance ent (g%L.block) ⟨.arrive,i,v⟩) =
          ⟨loopSite ent (g%L.block) (i+1),i+1,v⟩ by rfl,counts_loop]
      have noPoll (p : Nat) (h : p ≠ 1013) : V5.okPollAt p ev = false := by
        obtain ⟨_,k⟩ := ev
        cases pc
        cases k <;> try rfl
        rename_i _ _ ok _ _
        cases ok <;> simp_all [V5.okPollAt]; omega
      simp [Cnt.bump,counts,Site.afterS,Site.afterO,noPoll _ (by decide : 1257 ≠ 1013),
        noPoll _ (by decide : 2239 ≠ 1013),lead,pc,Site.pc]
    · intro h
      change (loopSite ent (g%L.block) (i+1)).late = true at h
      rw [loop_not_late] at h
      cases h
  exact other ow pc hs ho ha hn

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Data.Update -/

section

public section

/-! # The round's registers as the rescale run leaves them -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

noncomputable section
variable {L : Launch}

theorem dFS_round {s : Site} (hr : inRound s = true) (v : Vals) (h1 : s ≠ .waitLdO)
    (h2 : s ≠ .bar24) (h3 : s ≠ .stO) :
    dFS L s v = [(498, scaleW L), (1914, v.m)] ++ alphaFacts L v := by
  cases s <;> simp_all [dFS, inRound]

/-- The round's facts are among the facts of every site of the round. -/
theorem round_sub {s : Site} (hr : inRound s = true) (v : Vals) :
    ∀ x ∈ [(498, scaleW L), (1914, v.m)] ++ alphaFacts L v, x ∈ dFS L s v := by
  by_cases h1 : s = .waitLdO
  · subst h1; exact round_sub_rs0 v
  by_cases h2 : s = .bar24 ∨ s = .stO
  · rcases h2 with rfl | rfl <;> exact round_sub_rs2 v
  rw [dFS_round hr v h1 (fun h => h2 (.inl h)) (fun h => h2 (.inr h))]
  exact fun _ h => h

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.WordsOk -/

section

public section

/-! # The checks of the bias words' moves

One Boolean check of the moves of a path (`wOk`), and of the instructions (`wOkC`), each over the
positions of the code up to the loop's loads. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PhaseFacts (evAtB inIvs)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section

/-- The checks of the move at a position, the same for every path. -/
@[expose] def wOkC (pc : Nat) : Bool :=
  match wSpec pc with
  | none => true
  | some sp => intPc pc && sp.codeB pc && (pc == 1122 || wPost (pc + 1) == wPost pc)

/-- The checks of the move at a position of a path. -/
@[expose] def wOk (k : WK) (pc : Nat) : Bool :=
  match wSpec pc with
  | none => true
  | some sp => !inIvs (wIvs k) pc ||
    (sp.srcs.all (· ∈ wKeys k pc) &&
      (wKeys k (pc + 1)).all (fun r => r == sp.dst || (wKeys k pc).contains r) &&
      (inIvs (wIvs k) (pc + 1) || evAtB kernel (pc + 1)) &&
      (pc != 1122 || (wKeys k 1123).all fun r => !(r == 332 || (334 ≤ r && r < 397))))

theorem wokc_all : (List.range 1251).all wOkC = true := by decide +kernel
theorem wok_a : (List.range 1251).all (wOk .a) = true := by decide +kernel
theorem wok_p : (List.range 1251).all (wOk .p) = true := by decide +kernel
theorem wok_b : (List.range 1251).all (wOk .b) = true := by decide +kernel

theorem wok_all : ∀ k, (List.range 1251).all (wOk k) = true
  | .a => wok_a
  | .p => wok_p
  | .b => wok_b

theorem wSpec_lt {pc : Nat} {sp : WSp} (h : wSpec pc = some sp) : pc < 1251 := by
  unfold wSpec at h
  split_ifs at h <;> omega

theorem wok_of (k : WK) {pc : Nat} {sp : WSp} (h : wSpec pc = some sp) :
    wOkC pc = true ∧ wOk k pc = true :=
  ⟨List.all_eq_true.mp wokc_all pc (List.mem_range.mpr (wSpec_lt h)),
    List.all_eq_true.mp (wok_all k) pc (List.mem_range.mpr (wSpec_lt h))⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.WordsScan -/

section

public section

/-! # The bias words' table is consistent with the code

One pass over the code of each path (`tabScan`): outside the moves no instruction writes a fact's
register and the keys only shrink. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PhaseFacts (tabScan)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section

theorem wtab_scan_a : tabScan kernel (wIvs .a) (wKeys .a) wPost wSpecB = true := by
  decide +kernel

theorem wtab_scan_p : tabScan kernel (wIvs .p) (wKeys .p) wPost wSpecB = true := by
  decide +kernel

theorem wtab_scan_b : tabScan kernel (wIvs .b) (wKeys .b) wPost wSpecB = true := by
  decide +kernel

theorem wtab_scan : ∀ k, tabScan kernel (wIvs k) (wKeys k) wPost wSpecB = true
  | .a => wtab_scan_a
  | .p => wtab_scan_p
  | .b => wtab_scan_b

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.Phase -/

section

public section

/-! # The facts of the update crossing by position

On the way from the round to the barrier of pc 999 the thread runs through code the control
machine decides by branches (the first round's skip, the skipped rescale, the end of the O
rescale). The facts are given by position: the round's before pc 949, the new running maximum
from pc 950 to pc 999. The control machine says where the thread stops. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (Holds)
open PTX.V5.Core (Stops)
open RegisterFacts (factsFrom holds_factsFrom_mono holds_mem holds_of_mem holds_of_pointwise)
open RegisterFacts (mem_factsFrom)
open PhaseFacts (TabAt evAtB inIvs phi rtg_table tabScan)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {L : Launch} {g : Nat}

/-- After the update (pcs 950 to 999) the running maximum is the new one. -/
@[expose] def updPost (pc : Nat) : Bool := decide (950 ≤ pc ∧ pc ≤ 999)

@[expose] def updKeys (pc : Nat) : List Nat :=
  if updPost pc then [498, 1914] else [498, 1914, 1522, 168, 507]

@[expose] def updSpec (pc : Nat) : Bool := decide (pc = 949)

/-- The values before the update. -/
@[expose] def updV1 (L : Launch) (m mx : Value) : Nat → Value := Lib.alphaVal (scaleW L) m mx

/-- The values after the update. -/
@[expose] def updV2 (L : Launch) (m mx : Value) (r : Nat) : Value :=
  if r = 1914 then Lib.mNext (scaleW L) m mx else Lib.alphaVal (scaleW L) m mx r

/-- **The update step**: the table's facts of pc 949 give those of pc 950. -/
theorem upd_spec {ivs : List (Nat × Nat)} (hiv : inIvs ivs 950 = true) (m mx : Value) :
    ∀ pc, updSpec pc = true → inIvs ivs pc = true → ∀ t t1 : TState, t.pc = pc →
      TabAt updKeys updPost (updV1 L m mx) (updV2 L m mx) t →
      Tau kernel Assumptions.all L g t t1 →
      ((inIvs ivs t1.pc || evAtB kernel t1.pc) = true ∧
        TabAt updKeys updPost (updV1 L m mx) (updV2 L m mx) t1) ∨
        V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t1 := by
  intro pc hsp _ t t1 hpc hT ht1
  simp only [updSpec, decide_eq_true_eq] at hsp
  subst hsp
  obtain ⟨hsub, hacc, hH⟩ := hT
  have hfault : t.fault = none := by
    unfold Tau out at ht1
    cases hf : t.fault with
    | none => rfl
    | some f => rw [hf] at ht1; cases ht1
  have hpost : updPost 949 = false := by decide
  have hF : Holds t.regs (factsFrom [1914, 1522, 168, 498] (Lib.alphaVal (scaleW L) m mx)) := by
    rw [hpc] at hH
    simp only [phi, hpost, Bool.false_eq_true, ↓reduceIte, updKeys] at hH
    exact holds_factsFrom_mono hH (by decide)
  let c := scaleW L
  obtain ⟨b, hb⟩ := Ref.SoftmaxVals.alphaVal_168 c m mx
  have regPred := holds_mem hF (mem_factsFrom (show 168 ∈ [1914, 1522, 168, 498] by simp))
  have regM := holds_mem hF (mem_factsFrom (show 1914 ∈ [1914, 1522, 168, 498] by simp))
  have regMx := holds_mem hF (mem_factsFrom (show 1522 ∈ [1914, 1522, 168, 498] by simp))
  have regC := holds_mem hF (mem_factsFrom (show 498 ∈ [1914, 1522, 168, 498] by simp))
  rw [hb] at regPred
  rw [alphaVal_m] at regM
  rw [alphaVal_mx] at regMx
  rcases Ref.SoftmaxVals.upd_step (L := L) (g := g) hpc hfault regPred regM regMx with hex | hex
  · exact ((V5.Core.not_tau_of_stops ⟨_, hex.choose_spec⟩) ht1).elim
  · have he : t1 = PTX.next (setReg t 1914 (if b then m else mx)) := by
      exact (Out.tau.inj (ht1.symm.trans hex))
    subst t1
    have hpc' : (PTX.next (setReg t 1914 (if b then m else mx))).pc = 950 := by
      simp [PTX.next, setReg, hpc]
    refine .inl ⟨by rw [hpc']; simp [hiv], by simpa [PTX.next, setReg] using hsub,
      by simpa [PTX.next, setReg] using hacc, ?_⟩
    have hp : updPost 950 = true := by decide
    simp only [hpc', phi, updKeys, hp, ↓reduceIte, factsFrom, List.map_cons, List.map_nil, Holds]
    have hsel : Lib.mNext (scaleW L) m mx = if b then m else mx :=
      Ref.SoftmaxVals.mNext_eq hb
    exact ⟨by simpa [PTX.next, setReg, updV2] using regC,
      by simp [PTX.next, setReg, updV2, hsel], trivial⟩

/-- The table's facts at a position that the machine's data facts follow from. -/
theorem phi_round {s : Site} (hs : s = .waitO ∨ s = .ldO) (v : Vals) {R : Nat → Option Value}
    (h : Holds R (phi updKeys updPost (updV1 L v.m v.mx) (updV2 L v.m v.mx) s.pc)) :
    Holds R (dFS L s v) := by
  rcases hs with rfl | rfl
  all_goals
    refine holds_of_mem fun r x hm => holds_mem h ?_
    simp [dFS, inRound, alphaFacts, phi, updKeys, updPost, updV1, factsFrom, Site.pc,
      alphaVal_c, alphaVal_m, alphaVal_mx] at hm ⊢
    exact hm

theorem phi_bar20 (m mx : Value) (v : Vals) (hv : v.m = Lib.mNext (scaleW L) m mx)
    {R : Nat → Option Value}
    (h : Holds R (phi updKeys updPost (updV1 L m mx) (updV2 L m mx) 999)) :
    Holds R (dFS L .bar20 v) := by
  refine holds_of_mem fun r x hm => holds_mem h ?_
  simp [dFS, inRound, phi, updKeys, updPost, updV2, factsFrom, alphaVal_c, hv] at hm ⊢
  exact hm

/-- **The data step after the event**: the facts by position at the stop the control machine
names (`F`, the facts of the stop's site). -/
theorem goal_tab {ivs : List (Nat × Nat)} {keys : Nat → List Nat} {post spec : Nat → Bool}
    {V1 V2 : Nat → Value} {F : List (Nat × Value)} {u : TState} {q : Nat}
    (hscan : tabScan kernel ivs keys post spec = true)
    (hS : ∀ pc, inIvs ivs pc = true → spec pc = false → V5.Core.SegFreePc Assumptions.all pc)
    (hspec : ∀ pc, spec pc = true → inIvs ivs pc = true → ∀ t t1 : TState, t.pc = pc →
      TabAt keys post V1 V2 t →
      Tau kernel Assumptions.all L g t t1 →
      ((inIvs ivs t1.pc || evAtB kernel t1.pc) = true ∧ TabAt keys post V1 V2 t1) ∨
        V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t1)
    (hu : (inIvs ivs u.pc || evAtB kernel u.pc) = true) (hT : TabAt keys post V1 V2 u)
    (hstops : (∀ t'', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t'' →
      Stops kernel Assumptions.all L g t'' → t''.pc = q) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u)
    (hconv : ∀ R, Holds R (phi keys post V1 V2 q) → Holds R F) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Holds t'.regs F) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  by_cases hD : V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u
  · exact .inr hD
  refine .inl fun t' hr hs => ?_
  rcases hstops with hst | hd
  · rcases rtg_table (g := g) Lib.rulesFrame hscan hS hspec hu hT hr with
      ⟨-, -, -, hh⟩ | hd
    · rw [hst t' hr hs] at hh
      exact hconv _ hh
    · exact absurd hd hD
  · exact absurd hd hD

/-- The round's data facts are the table's before the update. -/
theorem dFS_phi {s : Site} (hs : inRound s = true) (v : Vals) {pc : Nat} (hpc : updPost pc = false)
    {R : Nat → Option Value} (h : Holds R (dFS L s v)) :
    Holds R (phi updKeys updPost (updV1 L v.m v.mx) (updV2 L v.m v.mx) pc) := by
  replace h : Holds R ([(498, scaleW L), (1914, v.m)] ++ alphaFacts L v) :=
    holds_of_mem fun r x hm => holds_mem h (round_sub hs v _ hm)
  refine holds_of_pointwise fun r hr => ?_
  simp only [updKeys, hpc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  simp only [hpc, Bool.false_eq_true, ↓reduceIte, updV1]
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [alphaVal_c]; exact holds_mem h (by simp)
  · rw [alphaVal_m]; exact holds_mem h (by simp)
  · rw [alphaVal_mx]; exact holds_mem h (by simp [alphaFacts])
  · exact holds_mem h (by simp [alphaFacts])
  · exact holds_mem h (by simp [alphaFacts])

/-- The state after an event that keeps the registers of the table. -/
theorem tab_of {t u : TState} {s : Site} (hs : inRound s = true) (v : Vals)
    (hreg : Holds t.regs (dFS L s v)) (hsub : u.sub = 0) (hacc : u.acc = []) {pc : Nat}
    (hpc : u.pc = pc) (hpost : updPost pc = false)
    (hkept : ∀ r ∈ [498, 1914, 1522, 168, 507], u.regs r = t.regs r) :
    TabAt updKeys updPost (updV1 L v.m v.mx) (updV2 L v.m v.mx) u := by
  refine ⟨hsub, hacc, ?_⟩
  rw [hpc]
  have h2 := dFS_phi hs v hpost hreg
  refine holds_of_mem fun r y hm => ?_
  obtain ⟨r', hr', he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  simp only [updKeys, hpost, Bool.false_eq_true, ↓reduceIte] at hr'
  rw [hkept r' hr']
  exact holds_mem h2 hm

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.WordsJump -/

section

public section

/-! # The moves of the bias words as jumps of the table

Each position of `wSpec` is one instruction, an item of a run: its step gives the table's facts
of the next position (`jump_item`), from the Boolean checks `wOk` and the values of `wV1`/`wV2`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Core (run)
open RegisterFacts (holds_mem holds_of_pointwise mem_factsFrom)
open LocalFacts (dead_of_error tau_of_ok)
open PhaseFacts (TabAt TabGood inIvs)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {L : Launch} {g : Nat}

theorem wval {k : WK} {ws : Nat → Value} {pc : Nat} {sp : WSp} (h : wSpec pc = some sp)
    (hws : 679 ≤ pc → pc < 807 → inIvs (wIvs k) pc = true → ∀ i, ws i = dflt)
    (hin : inIvs (wIvs k) pc = true) (hp : pc = 1122 ∨ wPost (pc + 1) = wPost pc)
    (hn : pc ≠ 1122 ∨ ∀ r ∈ wKeys k 1123, ¬(r = 332 ∨ 334 ≤ r ∧ r < 397)) :
    ∀ r ∈ wKeys k (pc + 1), (if wPost (pc + 1) then wV2 ws else wV1 ws) r =
      sp.upd (if wPost pc then wV2 ws else wV1 ws) r := by
  intro r hr
  unfold wSpec at h
  split_ifs at h with h1 h2 h3 h4 h5
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = false := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = false := by simp [wPost]; omega
    simp only [e0, e1, WSp.upd, WSp.out, WSp.dst, Bool.false_eq_true, ↓reduceIte,
      wV1_199, mv16E, dflt_bytes]
    split_ifs with hd
    · have : r = 263 + (pc - 679) / 2 := hd
      subst this
      rw [wV1_pre ws (by omega), hws h1.1 h1.2.1 hin]
      rfl
    · rfl
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = false := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = false := by simp [wPost]; omega
    simp only [e0, e1, WSp.upd, WSp.out, WSp.dst, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hd
    · have : r = 1916 + (pc - 816) := hd
      subst this
      rw [wV1_pack ws (by omega), wV1_pre ws (by omega), show 264 + 2 * (pc - 816) =
        263 + (2 * (pc - 816) + 1) by omega, wV1_pre ws (by omega)]
      rfl
    · rfl
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = false := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = false := by simp [wPost]; omega
    simp only [e0, e1, WSp.upd, WSp.out, WSp.dst, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hd
    · have hm : 1947 - (pc - 1014) = 1916 + (31 - (pc - 1014)) := by omega
      rw [hm] at hd
      subst hd
      rw [wV1_pack ws (by omega), wV1_nxt ws (by omega), wV1_nxt ws (by omega)]
      rfl
    · rfl
  · obtain rfl := Option.some.inj h
    subst h4
    have e0 : wPost 1122 = false := by decide
    have e1 : wPost (1122 + 1) = true := by decide
    simp only [e0, e1, WSp.upd, WSp.out, WSp.dst, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hd
    · subst hd
      rw [wV2_333]
      rfl
    · rcases hn with hn | hn
      · exact absurd rfl hn
      · exact wV2_of ws (hn r hr)
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = true := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = true := by simp [wPost]; omega
    simp only [e0, e1, WSp.upd, WSp.out, WSp.dst, ↓reduceIte, wV2_333,
      mv16E, dflt_bytes]
    split_ifs with hd
    · have : r = nxtReg ((pc - 1123) / 2) := hd
      subst this
      rw [wV2_nxt ws (by omega)]
      rfl
    · rfl

theorem wMove_exec (sp : WSp) {t : TState} (hp : intPc t.pc = true)
    (W : Nat → Value) (hW : ∀ r ∈ sp.srcs, t.regs r = some (W r)) :
    execLocalA Assumptions.all L g t sp.op =
      (sp.out W).map fun v => PTX.next (setReg t sp.dst v) := by
  have hemu : Assumptions.emuSites.contains t.pc = false := by
    exact emu_lt (of_decide_eq_true hp).1
  exact Ref.SoftmaxVals.wsp_exec W hemu hW

/-- **The moves of a path are jumps of its table.** -/
theorem w_jump (k : WK) (ws : Nat → Value)
    (hws : ∀ pc, 679 ≤ pc → pc < 807 → inIvs (wIvs k) pc = true → ∀ i, ws i = dflt) :
    ∀ pc, wSpecB pc = true → inIvs (wIvs k) pc = true → ∀ t : TState, t.pc = pc →
      t.fault = none → TabAt (wKeys k) wPost (wV1 ws) (wV2 ws) t →
      (∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t w ∧ t ≠ w ∧
        TabGood kernel (wIvs k) (wKeys k) wPost (wV1 ws) (wV2 ws) w) ∨
        V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  intro pc hsp hin t hpc hf hT
  obtain ⟨sp, h⟩ := Option.isSome_iff_exists.mp hsp
  obtain ⟨hc, hk⟩ := wok_of k h
  simp only [wOkC, h, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  simp only [wOk, h, hin, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hk
  obtain ⟨⟨hint, hcode⟩, hp⟩ := hc
  obtain ⟨⟨⟨hrd, hcov⟩, hreg⟩, hn⟩ := hk
  obtain ⟨hsub, hacc, hR⟩ := hT
  let V := if wPost pc then wV2 ws else wV1 ws
  have hread : ∀ r ∈ sp.srcs, t.regs r = some (V r) := by
    intro r hr
    have hk : r ∈ wKeys k pc := by simpa using List.all_eq_true.mp hrd r hr
    rw [hpc] at hR
    exact holds_mem hR (mem_factsFrom hk)
  have hExec := wMove_exec (L := L) (g := g) sp (hpc ▸ hint) V hread
  have hfetch := hpc ▸ sp.code_of hcode
  have hlocal : sp.op.isLocal = true := by cases sp <;> rfl
  cases hv : sp.out V with
  | error f =>
    exact .inr (dead_of_error hfetch hlocal hf (by simpa [hv, Except.map] using hExec))
  | ok v =>
    let w := next (setReg t sp.dst v)
    have htau : Tau kernel Assumptions.all L g t w :=
      tau_of_ok hfetch hlocal hf (by simpa [hv, Except.map, w] using hExec)
    have hwpc : w.pc = pc + 1 := by simp [w, next, setReg, hpc]
    refine .inl ⟨w, .single htau, fun e => by rw [← e] at hwpc; omega, ?_⟩
    refine ⟨hwpc ▸ (by simpa using hreg), hsub, hacc, ?_⟩
    rw [hwpc]
    apply holds_of_pointwise
    intro r hr
    have he := wval h (hws pc) hin hp (by
      rcases hn with hn | hn
      · exact .inl hn
      · exact .inr (fun r hr => by
          have := List.all_eq_true.mp hn r hr
          simp at this
          omega)) r hr
    change (if wPost (pc + 1) then wV2 ws else wV1 ws) r = sp.upd V r at he
    rw [he]
    by_cases hd : r = sp.dst
    · simp [w, next, setReg, WSp.upd, hd, hv, Ref.Vals.okVal]
    · have hk : r ∈ wKeys k pc := by
        have := List.all_eq_true.mp hcov r hr
        simpa [hd] using this
      rw [hpc] at hR
      simpa [w, next, setReg, WSp.upd, Function.update_of_ne hd, hd] using
        holds_mem hR (mem_factsFrom (val := V) hk)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.Cross -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PhaseFacts (inIvs pcsOf pcsOf_contains)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section

theorem hseg_ivs {ivs : List (Nat × Nat)} {spec : Nat → Bool}
    (h : ((pcsOf ivs).all fun pc => !Assumptions.emuSites.contains pc) = true) :
    ∀ pc, inIvs ivs pc = true → spec pc = false → V5.Core.SegFreePc Assumptions.all pc := by
  intro pc hp _
  refine Kernels.InklingRelDecode.Proof.segFree ?_
  have : pc ∈ pcsOf ivs := List.contains_iff_mem.mp (by rw [pcsOf_contains]; exact hp)
  simpa using List.all_eq_true.mp h pc this

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.HalfWin -/

section

public section

/-! # The windows of the bias path, checked

The setup code of the softmax (pcs 576 to 948, the loop's first loads and the epilogue's start) is
one window `ceWin`: local steps stay inside and none enters it, so a state of a lane inside it
comes from the state after an event at its edge. The events that matter for the bias registers are
the barrier of pc 575, the 64 preloads and the arrival of pc 1013. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Kernels.InklingRelDecode.Proof.Lib

set_option maxRecDepth 100000

noncomputable section

/-- The window of the setup: the code after the barrier of pc 575 and the arrival of pc 1013. -/
@[expose] def ceWin : List (Nat × Nat) := [(576, 948), (1013, 1261), (2560, 2603), (2609, 2846)]
/-- The part of it from the arrival of pc 1013 on. -/
@[expose] def hiWin : List (Nat × Nat) := [(1013, 1261), (2560, 2603), (2609, 2846)]
/-- The part of it from the loop's loads on. -/
@[expose] def hi2Win : List (Nat × Nat) := [(1049, 1261), (2560, 2603), (2609, 2846)]
/-- The part of it without the arrival's code. -/
@[expose] def loWin : List (Nat × Nat) := [(576, 948), (1049, 1261), (2560, 2603), (2609, 2846)]

theorem ce_fwd : fwdOk ceWin [] = true := by decide +kernel
theorem ce_enter : enterOk ceWin 0 = true := by decide +kernel
theorem ce_zero : inS ceWin 0 = false := by decide +kernel
theorem hi_fwd : fwdOk hiWin [] = true := by decide +kernel
theorem hi2_fwd : fwdOk hi2Win [] = true := by decide +kernel
theorem lo_fwd : fwdOk loWin [] = true := by decide +kernel
theorem ce_events : ∀ q ∈ entryEvents ceWin, q = 575 ∨ (680 ≤ q ∧ q ≤ 806 ∧ q % 2 = 0) ∨
    q = 1012 ∨ q = 1013 ∨ 1124 ≤ q := by decide +kernel

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.Derived -/

section

public section

/-! # The constants the softmax's setup code derives from the launch

Before the loop the thread computes, from its thread index and the words past the first token, the
words the mask reads: the lane's half of the head (`p1`, `p2`, registers 1 and 2), the lane's
column offset (register 1956) and the 32 pairs of column positions (registers 1961 to 1992).
Six shard-certified runs compute them in order. Each run uses the previous facts (`G0` to `G6`,
most recent first). `derV` is the value of each register in the last list. The entry (`bar0`)
and the last preload (`pre 63`) stop in a loop
site after the runs; the table `tk` lists, for each position of that path, the registers whose
facts hold there. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (b32 run run_rtg)
open RegisterFacts (factsFrom holds_mem holds_of_pointwise lookupD lookup_holds lookup_some)
open RegisterFacts (mem_factsFrom)
open LocalFacts (SegD frameB)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- Register destinations for the entry operands read by the setup runs. -/
@[expose] def entryInputRegs : List Nat :=
  [Ref.Startup.regTid, Ref.Prologue.regLen, Ref.Prologue.regPrior, Ref.Startup.regScale]

@[simp] theorem entryInputRegs_eq : entryInputRegs = [462, 481, 482, 525] := by kernel_rfl

/-- The facts before the first run: the thread index, the query length, the words past and the
scale parameter (registers 462, 481, 482 and 525). -/
@[expose] def G0 (e : Entry) (L : Launch) (g : Nat) : List (Nat × Value) :=
  entryInputRegs.zip [b32 (g % L.block), b32 e.qlen, e.prior, scaleVal L]

@[expose] def G1 (e : Entry) (L : Launch) (g : Nat) : List (Nat × Value) :=
  Gen.en_facts1 (lookupD (G0 e L g)) ++ G0 e L g

@[expose] def G2 (e : Entry) (L : Launch) (g : Nat) : List (Nat × Value) :=
  Gen.dv_facts1 (lookupD (G1 e L g)) ++ G1 e L g

@[expose] def G3 (e : Entry) (L : Launch) (g : Nat) : List (Nat × Value) :=
  Gen.e8_facts1 (lookupD (G2 e L g)) ++ G2 e L g

@[expose] def G4 (e : Entry) (L : Launch) (g : Nat) : List (Nat × Value) :=
  Gen.ng_facts1 (lookupD (G3 e L g)) ++ G3 e L g

@[expose] def G5 (e : Entry) (L : Launch) (g : Nat) : List (Nat × Value) :=
  Gen.ie_facts1 (lookupD (G4 e L g)) ++ G4 e L g

@[expose] def G6 (e : Entry) (L : Launch) (g : Nat) : List (Nat × Value) :=
  Gen.io_facts3 (lookupD (G5 e L g)) ++ G5 e L g

/-- **The derived constants**: the value of each register after the six runs. -/
@[expose] def derV (e : Entry) (L : Launch) (g : Nat) : Nat → Value := lookupD (G6 e L g)

/-- The registers of the facts before the loop's first preload: the lane's half of the head
(1, 2), the token offset (496), the column offsets (798, 1956), the scale word (498) and the
reciprocal of the scale (805). -/
@[expose] def keysB : List Nat := [1, 2, 496, 798, 1956, 498, 805]

/-- The registers of the loop: the halves, the column offset, the negated scale word (499) and
the 33 pairs of positions, the first the reciprocal of the scale twice. -/
@[expose] def keysC : List Nat := [1, 2, 1956, 499] ++ (List.range 33).map (1960 + ·)

/-- The facts of a site: none before the preloads and at the end, `keysB` in the preloads. -/
@[expose] def derF (e : Entry) (L : Launch) (g : Nat) : Site → List (Nat × Value)
  | .setMaxReg | .bar0 | .epilogue => []
  | .pre _ => factsFrom keysB (derV e L g)
  | _ => factsFrom keysC (derV e L g)

/-! ### The lists' lookups -/

theorem lookup_app_left : ∀ {F G : List (Nat × Value)} {r : Nat} {v : Value},
    F.lookup r = some v → (F ++ G).lookup r = some v
  | [], _, _, _, h => by simp [List.lookup] at h
  | (q, w) :: F, G, r, v, h => by
    by_cases hq : r = q
    · simpa [List.lookup, hq] using h
    · have hb : (r == q) = false := by simpa using hq
      simp only [List.cons_append, List.lookup, hb] at h ⊢
      exact lookup_app_left (F := F) (G := G) h

theorem lookup_app_right : ∀ {F G : List (Nat × Value)} {r : Nat}, r ∉ F.map Prod.fst →
    (F ++ G).lookup r = G.lookup r
  | [], _, _, _ => rfl
  | (q, w) :: F, G, r, h => by
    have hq : r ≠ q := fun e => h (by simp [e])
    have hb : (r == q) = false := by simpa using hq
    simp only [List.cons_append, List.lookup, hb]
    exact lookup_app_right (F := F) (G := G) (fun e => h (by simp [e]))

/-- A fact list on top of another: its registers read through it. -/
theorem holds_head {R : Nat → Option Value} {F G : List (Nat × Value)} {K live : List Nat}
    (hK : F.map Prod.fst = K) (h : Holds R F) (hl : live.all (fun r => K.contains r) = true) :
    Holds R (factsFrom live (lookupD (F ++ G))) := by
  refine holds_of_pointwise fun r hr => ?_
  have hk : r ∈ F.map Prod.fst := by simpa [hK] using List.all_eq_true.mp hl r hr
  obtain ⟨v, hv⟩ := lookup_some hk
  rw [show lookupD (F ++ G) r = v by simp [lookupD, lookup_app_left hv]]
  exact lookup_holds h hv

/-- A fact list under another: the registers the top does not list read through to it. -/
theorem holds_tail {R : Nat → Option Value} {F G : List (Nat × Value)} {K live : List Nat}
    (hK : F.map Prod.fst = K) (h : Holds R (factsFrom live (lookupD (F ++ G))))
    (hl : live.all (fun r => !K.contains r) = true) :
    Holds R (factsFrom live (lookupD G)) := by
  refine holds_of_pointwise fun r hr => ?_
  have hk : r ∉ F.map Prod.fst := by simpa [hK] using List.all_eq_true.mp hl r hr
  have := holds_mem h (mem_factsFrom (val := lookupD (F ++ G)) hr)
  simpa [lookupD, lookup_app_right hk] using this

/-- The converse: facts read from the lower list read the same through the top that lists none
of them. -/
theorem holds_up {R : Nat → Option Value} {F G : List (Nat × Value)} {K live : List Nat}
    (hK : F.map Prod.fst = K) (h : Holds R (factsFrom live (lookupD G)))
    (hl : live.all (fun r => !K.contains r) = true) :
    Holds R (factsFrom live (lookupD (F ++ G))) := by
  refine holds_of_pointwise fun r hr => ?_
  have hk : r ∉ F.map Prod.fst := by simpa [hK] using List.all_eq_true.mp hl r hr
  have := holds_mem h (mem_factsFrom (val := lookupD G) hr)
  simpa [lookupD, lookup_app_right hk] using this

/-! ### A run as a jump of the table -/

/-- **A generated run is a jump**: from a state with the run's start facts and facts `H` that its
code does not write, local steps reach a state at the run's end with its facts and `H`. -/
theorem jump_gen {n s b : Nat} {F G H : List (Nat × Value)} {C : Prop} {ins : List Instr}
    (seg : SegD kernel Assumptions.all L g n s F b G C) (hcode : (kernel.code.drop s).take n = ins)
    (hlen : ins.length = n) (hB : frameB ins (H.map Prod.fst) = true)
    (hS : ∀ i < n, V5.Core.SegFreePc Assumptions.all (s + i)) (hne : s ≠ b) {t : TState}
    (ht : At t s (F ++ H)) :
    (∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t w ∧ t ≠ w ∧
      At w b (G ++ H)) ∨
    V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  have h := SegD.frame Lib.rulesFrame seg hcode hlen hB hS t ht
  by_cases hC : C
  · obtain ⟨w, hr, hw⟩ := h.1 hC
    refine .inl ⟨w, run_rtg hr, fun e => hne ?_, hw⟩
    rw [← ht.1, e, hw.1]
  · exact .inr (h.2 hC)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.WordsGoal -/

section

public section

/-! # The bias words at the first stop

The table's facts hold at the first stop after a state of the path, or the thread is dead
(`words_goal`), and the facts of the stop's site follow from them (`conv_nxt0`, `conv_waitS`,
`conv_arrive`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (Holds)
open PTX.V5.Core (Stops)
open RegisterFacts (holds_append holds_mem holds_of_mem mem_factsFrom)
open PhaseFacts (TabGood inIvs pcsOf phi)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {L : Launch} {g : Nat}

theorem wtab_emu (k : WK) :
    ((pcsOf (wIvs k)).all fun pc => !Assumptions.emuSites.contains pc) = true := by
  cases k <;> decide +kernel

/-- The table's facts hold at the first stop, or the thread is dead. -/
theorem words_goal {k : WK} {ws : Nat → Value}
    (hws : ∀ pc, 679 ≤ pc → pc < 807 → inIvs (wIvs k) pc = true → ∀ i, ws i = dflt)
    {u : TState} {q : Nat} {F : List (Nat × Value)}
    (hu : TabGood kernel (wIvs k) (wKeys k) wPost (wV1 ws) (wV2 ws) u)
    (hstops : (∀ t'', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t'' →
      Stops kernel Assumptions.all L g t'' → t''.pc = q) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u)
    (hconv : ∀ R, Holds R (phi (wKeys k) wPost (wV1 ws) (wV2 ws) q) → Holds R F) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Holds t'.regs F) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  exact goal_tabJ (wtab_scan k) (hseg_ivs (wtab_emu k)) (w_jump k ws hws) hu hstops hconv

theorem wk_pack (k : WK) {q : Nat} (hq : q = 1124 ∨ q = 1257) :
    ∀ m, m < 32 → 1916 + m ∈ wKeys k q := by
  rcases hq with rfl | rfl <;> cases k <;> decide +kernel

theorem wk_nxt (k : WK) : ∀ i, i < 64 → nxtReg i ∈ wKeys k 1257 := by
  cases k <;> decide +kernel

theorem wk_arr : ∀ i, i < 64 → nxtReg i ∈ wKeys .b 1013 := by decide +kernel

theorem phi_mem {keys : Nat → List Nat} {post : Nat → Bool} {V1 V2 : Nat → Value} {pc r : Nat}
    (h : r ∈ keys pc) : (r, (if post pc then V2 else V1) r) ∈ phi keys post V1 V2 pc :=
  mem_factsFrom h

/-- The packs of the table's words are among its facts at a loop's first sites. -/
theorem conv_packs {k : WK} {ws : Nat → Value} {R : Nat → Option Value} {q : Nat}
    (hq : q = 1124 ∨ q = 1257) (h : Holds R (phi (wKeys k) wPost (wV1 ws) (wV2 ws) q)) :
    Holds R (packF ws) := by
  refine holds_of_mem fun r x hm => ?_
  obtain ⟨m, hm', he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hm32 := List.mem_range.mp hm'
  have hp : wPost q = true := by rcases hq with rfl | rfl <;> decide
  have := holds_mem h (phi_mem (post := wPost) (V1 := wV1 ws) (V2 := wV2 ws)
    (wk_pack k hq m hm32))
  simp only [hp, ↓reduceIte] at this
  rwa [wV2_of ws (by omega), wV1_pack ws hm32] at this

theorem conv_nxt0 {k : WK} {ws : Nat → Value} {R : Nat → Option Value} {v' : Vals}
    (hc : v'.cur = ws) (h : Holds R (phi (wKeys k) wPost (wV1 ws) (wV2 ws) (Site.nxt 0).pc)) :
    Holds R (wFS (.nxt 0) v') := by
  have : wFS (.nxt 0) v' = packF v'.cur := rfl
  rw [this, hc]
  exact conv_packs (Or.inl rfl) h

theorem conv_waitS {k : WK} {ws : Nat → Value} {R : Nat → Option Value} {v' : Vals}
    (hc : v'.cur = ws) (hl : v'.ld = fun _ => dflt)
    (h : Holds R (phi (wKeys k) wPost (wV1 ws) (wV2 ws) Site.waitS.pc)) :
    Holds R (wFS .waitS v') := by
  have e : wFS .waitS v' = packF v'.cur ++ wordF nxtReg v'.ld 64 := rfl
  rw [e, hc, hl]
  refine (holds_append _ _ _).mpr ⟨conv_packs (Or.inr rfl) h, ?_⟩
  refine holds_of_mem fun r x hm => ?_
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hi' := List.mem_range.mp hi
  have := holds_mem h (phi_mem (post := wPost) (V1 := wV1 ws) (V2 := wV2 ws) (wk_nxt k i hi'))
  simp only [show wPost Site.waitS.pc = true by decide, ↓reduceIte, wV2_nxt ws hi'] at this
  exact this

theorem conv_arrive {ws : Nat → Value} {R : Nat → Option Value} {v' : Vals} (hl : v'.ld = ws)
    (h : Holds R (phi (wKeys .b) wPost (wV1 ws) (wV2 ws) (Site.arrive).pc)) :
    Holds R (wFS .arrive v') := by
  have e : wFS .arrive v' = wordF nxtReg v'.ld 64 := rfl
  rw [e, hl]
  refine holds_of_mem fun r x hm => ?_
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hi' := List.mem_range.mp hi
  have := holds_mem h (phi_mem (post := wPost) (V1 := wV1 ws) (V2 := wV2 ws) (wk_arr i hi'))
  simp only [show wPost Site.arrive.pc = false by decide, Bool.false_eq_true, ↓reduceIte,
    wV1_nxt ws hi'] at this
  exact this

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.DerivedTable -/

section

public section

/-! # The derived constants by position

On every path from the barrier of pc 575 or the last preload (pc 806) to a loop site the thread
executes the certified runs at pcs 576, 599, 609, 807, 814 and 848 in `WindowValues.lean` and
keeps their registers over the code between. For each position, `tk` lists the registers whose
values agree with `derV`. The runs are the jumps of `rtg_tableJ`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (At Holds)
open RegisterFacts (factsFrom holds_append)
open LocalFacts (SegD frameB)
open PhaseFacts (TabAt TabGood evAtB inIvs tabScan)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The registers whose facts hold at a position. -/
@[expose] def tk (pc : Nat) : List Nat :=
  if pc = 576 then [462, 481, 482, 525]
  else if pc ≤ 599 then [1, 2, 496, 798, 482, 525]
  else if pc ≤ 608 then [1, 2, 496, 798, 482, 498, 805]
  else if pc = 609 then [798, 1, 2, 496, 482, 498, 805]
  else if pc ≤ 807 then [1956, 1, 2, 496, 798, 482, 498, 805]
  else if pc ≤ 814 then [1956, 1, 2, 496, 798, 482, 805, 499]
  else if pc ≤ 848 then [810, 811, 1, 2, 1956, 805, 499]
  else keysC

@[expose] def tkSpec (pc : Nat) : Bool :=
  pc = 576 || pc = 599 || pc = 609 || pc = 807 || pc = 814 || pc = 848

/-- The positions of the paths: the runs' starts, the code between them, the loop. -/
@[expose] def ivsD : List (Nat × Nat) :=
  [(576, 1), (597, 3), (602, 213), (816, 33), (943, 56), (1049, 208), (2560, 5)]

theorem tk_scan : tabScan kernel ivsD tk (fun _ => false) tkSpec = true := by decide +kernel

theorem tk_seg : ∀ pc, inIvs ivsD pc = true → tkSpec pc = false →
    V5.Core.SegFreePc Assumptions.all pc :=
  hseg_ivs (by decide +kernel)

/-- The table's facts hold from the run's start, or the thread is dead. -/
abbrev TabD (e : Entry) (L : Launch) (g : Nat) : TState → Prop :=
  TabAt tk (fun _ => false) (derV e L g) (derV e L g)

/-- A generated run as a jump of the table: the run's start facts and the frame hold at the
start's position, the run's end facts and the frame give the table's at its end. -/
theorem jump_tab {n s b : Nat} {F G : List (Nat × Value)} {C : Prop} {ins : List Instr}
    {Hk : List Nat}
    (seg : SegD kernel Assumptions.all L g n s F b G C)
    (hcode : (kernel.code.drop s).take n = ins) (hlen : ins.length = n)
    (hB : frameB ins Hk = true) (hS : ∀ i < n, V5.Core.SegFreePc Assumptions.all (s + i))
    (hne : s ≠ b) (hbi : (inIvs ivsD b || evAtB kernel b) = true)
    (hin : ∀ R, Holds R (factsFrom (tk s) (derV e L g)) →
      Holds R F ∧ Holds R (factsFrom Hk (derV e L g)))
    (hout : ∀ R, Holds R G → Holds R (factsFrom Hk (derV e L g)) →
      Holds R (factsFrom (tk b) (derV e L g)))
    {t : TState} (ht : t.pc = s) (hf : t.fault = none) (hT : TabD e L g t) :
    (∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t w ∧ t ≠ w ∧
      TabGood kernel ivsD tk (fun _ => false) (derV e L g) (derV e L g) w) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  obtain ⟨hsub, hacc, hH⟩ := hT
  rw [ht] at hH
  obtain ⟨h1, h2⟩ := hin _ hH
  have hat : At t s (F ++ factsFrom Hk (derV e L g)) :=
    ⟨ht, hsub, hacc, hf, (holds_append _ _ _).mpr ⟨h1, h2⟩⟩
  rcases jump_gen (H := factsFrom Hk (derV e L g)) seg hcode hlen
    (by simpa [factsFrom, List.map_map, Function.comp_def] using hB) hS hne hat with
    ⟨w, hr, hne', hw⟩ | hd
  · refine .inl ⟨w, hr, hne', ?_, hw.2.1, hw.2.2.1, ?_⟩
    · rw [hw.1]; exact hbi
    · obtain ⟨hp, -, -, -, hR⟩ := hw
      rw [hp]
      exact hout _ ((holds_append _ _ _).mp hR).1 ((holds_append _ _ _).mp hR).2
  · exact .inr hd

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.DerivedJump -/

section

public section

/-! # The four runs as jumps of the table

The facts of `derV` hold along every local path from the barrier or the last preload to the
loop's first stop (`tk_rtg`): each run's start facts are read from `derV` below the newer runs'
facts (`holds_tail`), its end facts are put on top of it (`holds_head`, `holds_up`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (Holds)
open RegisterFacts (factsFrom lookupD)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

@[expose] def kEn : List Nat := [1, 2, 496, 798]
@[expose] def kDv : List Nat := [498, 805]
@[expose] def kE8 : List Nat := [1956]
@[expose] def kNg : List Nat := [499]
@[expose] def kIe : List Nat := [810, 811]
@[expose] def kIo : List Nat := (List.range 33).map (1960 + ·)

theorem kEn_eq (V : Nat → Value) : (Gen.en_facts1 V).map Prod.fst = kEn := rfl
theorem kDv_eq (V : Nat → Value) : (Gen.dv_facts1 V).map Prod.fst = kDv := rfl
theorem kE8_eq (V : Nat → Value) : (Gen.e8_facts1 V).map Prod.fst = kE8 := rfl
theorem kNg_eq (V : Nat → Value) : (Gen.ng_facts1 V).map Prod.fst = kNg := rfl
theorem kIe_eq (V : Nat → Value) : (Gen.ie_facts1 V).map Prod.fst = kIe := rfl
theorem kIo_eq (V : Nat → Value) : (Gen.io_facts3 V).map Prod.fst = kIo := rfl

variable {R : Nat → Option Value} {live : List Nat}

/-- Read below the runs after the `k`-th: none of the later runs' registers is among the live
ones. -/
abbrev Below (live k : List Nat) : Prop := live.all (fun r => !k.contains r) = true

/-- Read below the last run: its registers are not among the live ones. -/
theorem to5 (h : Holds R (factsFrom live (derV e L g))) (h1 : Below live kIo) :
    Holds R (factsFrom live (lookupD (G5 e L g))) :=
  holds_tail (kIo_eq _) h h1

theorem to4 (h : Holds R (factsFrom live (derV e L g))) (h1 : Below live kIo)
    (h2 : Below live kIe) : Holds R (factsFrom live (lookupD (G4 e L g))) :=
  holds_tail (kIe_eq _) (to5 h h1) h2

theorem to3 (h : Holds R (factsFrom live (derV e L g))) (h1 : Below live kIo)
    (h2 : Below live kIe) (h3 : Below live kNg) :
    Holds R (factsFrom live (lookupD (G3 e L g))) :=
  holds_tail (kNg_eq _) (to4 h h1 h2) h3

theorem to2 (h : Holds R (factsFrom live (derV e L g))) (h1 : Below live kIo)
    (h2 : Below live kIe) (h3 : Below live kNg) (h4 : Below live kE8) :
    Holds R (factsFrom live (lookupD (G2 e L g))) :=
  holds_tail (kE8_eq _) (to3 h h1 h2 h3) h4

theorem to1 (h : Holds R (factsFrom live (derV e L g))) (h1 : Below live kIo)
    (h2 : Below live kIe) (h3 : Below live kNg) (h4 : Below live kE8) (h5 : Below live kDv) :
    Holds R (factsFrom live (lookupD (G1 e L g))) :=
  holds_tail (kDv_eq _) (to2 h h1 h2 h3 h4) h5

theorem to0 (h : Holds R (factsFrom live (derV e L g))) (h1 : Below live kIo)
    (h2 : Below live kIe) (h3 : Below live kNg) (h4 : Below live kE8) (h5 : Below live kDv)
    (h6 : Below live kEn) : Holds R (factsFrom live (lookupD (G0 e L g))) :=
  holds_tail (kEn_eq _) (to1 h h1 h2 h3 h4 h5) h6

/-- Put the runs' facts on top of `derV`: each run's registers read through the newer runs. -/
theorem up6 {V : Nat → Value} (h : Holds R (Gen.io_facts3 V)) (hv : V = lookupD (G5 e L g))
    (hl : live.all (fun r => kIo.contains r) = true) : Holds R (factsFrom live (derV e L g)) := by
  subst hv
  exact holds_head (kIo_eq _) h hl

theorem up5 {V : Nat → Value} (h : Holds R (Gen.ie_facts1 V)) (hv : V = lookupD (G4 e L g))
    (hl : live.all (fun r => kIe.contains r) = true) (h1 : Below live kIo) :
    Holds R (factsFrom live (derV e L g)) := by
  subst hv
  exact holds_up (kIo_eq _) (holds_head (kIe_eq _) h hl) h1

theorem up4 {V : Nat → Value} (h : Holds R (Gen.ng_facts1 V)) (hv : V = lookupD (G3 e L g))
    (hl : live.all (fun r => kNg.contains r) = true) (h1 : Below live kIo) (h2 : Below live kIe) :
    Holds R (factsFrom live (derV e L g)) := by
  subst hv
  exact holds_up (kIo_eq _) (holds_up (kIe_eq _) (holds_head (kNg_eq _) h hl) h2) h1

theorem up3 {V : Nat → Value} (h : Holds R (Gen.e8_facts1 V)) (hv : V = lookupD (G2 e L g))
    (hl : live.all (fun r => kE8.contains r) = true) (h1 : Below live kIo) (h2 : Below live kIe)
    (h3 : Below live kNg) : Holds R (factsFrom live (derV e L g)) := by
  subst hv
  exact holds_up (kIo_eq _) (holds_up (kIe_eq _) (holds_up (kNg_eq _)
    (holds_head (kE8_eq _) h hl) h3) h2) h1

theorem up2 {V : Nat → Value} (h : Holds R (Gen.dv_facts1 V)) (hv : V = lookupD (G1 e L g))
    (hl : live.all (fun r => kDv.contains r) = true) (h1 : Below live kIo) (h2 : Below live kIe)
    (h3 : Below live kNg) (h4 : Below live kE8) : Holds R (factsFrom live (derV e L g)) := by
  subst hv
  exact holds_up (kIo_eq _) (holds_up (kIe_eq _) (holds_up (kNg_eq _) (holds_up (kE8_eq _)
    (holds_head (kDv_eq _) h hl) h4) h3) h2) h1

theorem up1 {V : Nat → Value} (h : Holds R (Gen.en_facts1 V)) (hv : V = lookupD (G0 e L g))
    (hl : live.all (fun r => kEn.contains r) = true) (h1 : Below live kIo) (h2 : Below live kIe)
    (h3 : Below live kNg) (h4 : Below live kE8) (h5 : Below live kDv) :
    Holds R (factsFrom live (derV e L g)) := by
  subst hv
  exact holds_up (kIo_eq _) (holds_up (kIe_eq _) (holds_up (kNg_eq _) (holds_up (kE8_eq _)
    (holds_up (kDv_eq _) (holds_head (kEn_eq _) h hl) h5) h4) h3) h2) h1

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.DerivedRun -/

section

public section

/-! # The derived constants hold at the stop after the runs -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (Holds)
open RegisterFacts (factsFrom holds_append holds_factsFrom_mono lookupD)
open LocalFacts (SegD)
open PhaseFacts (TabGood)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

theorem holds_factsFrom_app {R : Nat → Option Value} {a b : List Nat} {v : Nat → Value}
    (h1 : Holds R (factsFrom a v)) (h2 : Holds R (factsFrom b v)) :
    Holds R (factsFrom (a ++ b) v) := by
  simpa [factsFrom, List.map_append, holds_append] using And.intro h1 h2

/-- The result of a jump of the table. -/
abbrev Jump (e : Entry) (L : Launch) (g : Nat) (t : TState) : Prop :=
  (∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t w ∧ t ≠ w ∧
    TabGood kernel ivsD tk (fun _ => false) (derV e L g) (derV e L g) w) ∨
    V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t

theorem jmp_en {t : TState} (ht : t.pc = 576) (hf : t.fault = none) (hT : TabD e L g t) :
    Jump e L g t :=
  jump_tab (ins := (kernel.code.drop 576).take 21) (Hk := [482, 525])
    (show SegD kernel Assumptions.all L g 21 576 (Gen.en_facts0 (lookupD (G0 e L g))) 597
      (Gen.en_facts1 (lookupD (G0 e L g))) (Gen.en_cond (lookupD (G0 e L g))) from
      Gen.en_run L g (lookupD (G0 e L g))) rfl (by decide +kernel) (by decide +kernel)
    (fun i hi => smSegFree (by simp only [intPc, decide_eq_true_eq]; omega)) (by decide)
    (by decide +kernel)
    (fun R h => ⟨to0 (live := [462, 481]) (holds_factsFrom_mono h (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
      holds_factsFrom_mono h (by decide)⟩)
    (fun R hG hH => holds_factsFrom_mono (holds_factsFrom_app (a := kEn) (b := [482, 525])
      (up1 hG rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hH)
      (by decide))
    ht hf hT

theorem jmp_dv {t : TState} (ht : t.pc = 599) (hf : t.fault = none) (hT : TabD e L g t) :
    Jump e L g t :=
  jump_tab (ins := (kernel.code.drop 599).take 3) (Hk := [1, 2, 496, 798, 482])
    (show SegD kernel Assumptions.all L g 3 599 (Gen.dv_facts0 (lookupD (G1 e L g))) 602
      (Gen.dv_facts1 (lookupD (G1 e L g))) (Gen.dv_cond (lookupD (G1 e L g))) from
      Gen.dv_run L g (lookupD (G1 e L g))) rfl (by decide +kernel) (by decide +kernel)
    (fun i hi => segFreeLt (by omega)) (by decide) (by decide +kernel)
    (fun R h => ⟨to1 (live := [525]) (holds_factsFrom_mono h (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide), holds_factsFrom_mono h (by decide)⟩)
    (fun R hG hH => holds_factsFrom_mono (holds_factsFrom_app (a := kDv)
      (b := [1, 2, 496, 798, 482])
      (up2 hG rfl (by decide) (by decide) (by decide) (by decide) (by decide)) hH) (by decide))
    ht hf hT

theorem jmp_e8 {t : TState} (ht : t.pc = 609) (hf : t.fault = none) (hT : TabD e L g t) :
    Jump e L g t :=
  jump_tab (ins := (kernel.code.drop 609).take 1) (Hk := [798, 1, 2, 496, 482, 498, 805])
    (show SegD kernel Assumptions.all L g 1 609 (Gen.e8_facts0 (lookupD (G2 e L g))) 610
      (Gen.e8_facts1 (lookupD (G2 e L g))) (Gen.e8_cond (lookupD (G2 e L g))) from
      Gen.e8_run L g (lookupD (G2 e L g))) rfl (by decide +kernel) (by decide +kernel)
    (fun i hi => smSegFree (by simp only [intPc, decide_eq_true_eq]; omega)) (by decide)
    (by decide +kernel)
    (fun R h => ⟨to2 (live := [798]) (holds_factsFrom_mono h (by decide)) (by decide)
      (by decide) (by decide) (by decide), holds_factsFrom_mono h (by decide)⟩)
    (fun R hG hH => holds_factsFrom_mono (holds_factsFrom_app (a := kE8)
      (b := [798, 1, 2, 496, 482, 498, 805])
      (up3 hG rfl (by decide) (by decide) (by decide) (by decide)) hH) (by decide))
    ht hf hT

theorem jmp_ng {t : TState} (ht : t.pc = 807) (hf : t.fault = none) (hT : TabD e L g t) :
    Jump e L g t :=
  jump_tab (ins := (kernel.code.drop 807).take 1) (Hk := [1956, 1, 2, 496, 798, 482, 805])
    (show SegD kernel Assumptions.all L g 1 807 (Gen.ng_facts0 (lookupD (G3 e L g))) 808
      (Gen.ng_facts1 (lookupD (G3 e L g))) (Gen.ng_cond (lookupD (G3 e L g))) from
      Gen.ng_run L g (lookupD (G3 e L g))) rfl (by decide +kernel) (by decide +kernel)
    (fun i hi => segFreeLt (by omega)) (by decide) (by decide +kernel)
    (fun R h => ⟨to3 (live := [498]) (holds_factsFrom_mono h (by decide)) (by decide)
      (by decide) (by decide), holds_factsFrom_mono h (by decide)⟩)
    (fun R hG hH => holds_factsFrom_mono (holds_factsFrom_app (a := kNg)
      (b := [1956, 1, 2, 496, 798, 482, 805])
      (up4 hG rfl (by decide) (by decide) (by decide)) hH) (by decide))
    ht hf hT

theorem jmp_ie {t : TState} (ht : t.pc = 814) (hf : t.fault = none) (hT : TabD e L g t) :
    Jump e L g t :=
  jump_tab (ins := (kernel.code.drop 814).take 2) (Hk := [1956, 1, 2, 805, 499])
    (show SegD kernel Assumptions.all L g 2 814 (Gen.ie_facts0 (lookupD (G4 e L g))) 816
      (Gen.ie_facts1 (lookupD (G4 e L g))) (Gen.ie_cond (lookupD (G4 e L g))) from
      Gen.ie_run L g (lookupD (G4 e L g))) rfl (by decide +kernel) (by decide +kernel)
    (fun i hi => smSegFree (by simp only [intPc, decide_eq_true_eq]; omega)) (by decide)
    (by decide +kernel)
    (fun R h => ⟨to4 (live := [482, 496, 798]) (holds_factsFrom_mono h (by decide))
      (by decide) (by decide), holds_factsFrom_mono h (by decide)⟩)
    (fun R hG hH => holds_factsFrom_mono (holds_factsFrom_app (a := kIe)
      (b := [1956, 1, 2, 805, 499]) (up5 hG rfl (by decide) (by decide)) hH) (by decide))
    ht hf hT

theorem jmp_io {t : TState} (ht : t.pc = 848) (hf : t.fault = none) (hT : TabD e L g t) :
    Jump e L g t :=
  jump_tab (ins := (kernel.code.drop 848).take 95) (Hk := [1, 2, 1956, 499])
    (show SegD kernel Assumptions.all L g 95 848 (Gen.io_facts0 (lookupD (G5 e L g))) 943
      (Gen.io_facts3 (lookupD (G5 e L g))) (Gen.io_cond (lookupD (G5 e L g))) from
      Gen.io_run L g (lookupD (G5 e L g))) rfl (by decide +kernel) (by decide +kernel)
    (fun i hi => smSegFree (by simp only [intPc, decide_eq_true_eq]; omega)) (by decide)
    (by decide +kernel)
    (fun R h => ⟨to5 (live := [805, 810, 811]) (holds_factsFrom_mono h (by decide)) (by decide),
      holds_factsFrom_mono h (by decide)⟩)
    (fun R hG hH => holds_factsFrom_mono (holds_factsFrom_app (a := kIo) (b := [1, 2, 1956, 499])
      (up6 hG rfl (by decide)) hH) (by decide))
    ht hf hT

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.Constants -/

section

public section

/-! # The derived constants as numbers

With the scale parameter a positive number `s`, the derived registers read as `s * log2 e` (498),
`1 / s` (805) and `-(s * log2 e)` (499), and the pair of 1960 as two copies of `1 / s`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Step (erealValue_coe)
open RegisterFacts (lookupD)
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Assumption Control

noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

theorem derV_525 : derV e L g 525 = scaleVal L := by
  simp [derV, G6, G5, G4, G3, G2, G1, G0, lookupD, Gen.io_facts3, Gen.ie_facts1, Gen.ng_facts1,
    Gen.e8_facts1, Gen.dv_facts1, Gen.en_facts1, List.lookup]

theorem scaleVal_float {Q : Params} {m : Mem0} (hp : Pre Q L m) :
    valFloat .f32 (scaleVal L) = .ok Q.scale := by
  obtain ⟨bits, hb, hl, hs⟩ := hp.paramScale
  obtain ⟨q, hq, hqs⟩ := Option.map_eq_some_iff.mp hs
  have h := V5.Core.valFloat_b32 hq (by omega)
  have : scaleVal L = b32 bits := by
    simp only [scaleVal, hl, Option.getD_some, truncBits, b32]
    congr 2
    simp [BitVec.toNat_ofNat]
    omega
  rw [this, ← hqs]; exact h

theorem valFloat_log2e : valFloat .f32 (.bits 32 (BitVec.ofNat 64 1069066811)) = .ok log2eF32 := by
  obtain ⟨q, hq, hqs⟩ := Option.map_eq_some_iff.mp log2eF32_pattern
  have := V5.Core.valFloat_b32 hq (by norm_num)
  rw [← hqs]; exact this

/-- The literal 0f3F800000 reads as one. -/
theorem floatWordOne : valFloat .f32 (.bits 32 (BitVec.ofNat 64 1065353216)) = .ok 1 := by
  have hone : f32Value 1065353216 = some 1 := by
    simp [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
      Layout.magnitude, Layout.bias, Layout.width, FVal.num]
    norm_num
  simpa only [V5.Core.b32, Rat.cast_one] using V5.Core.valFloat_b32 hone (by norm_num)

theorem derV_dv (e : Entry) :
    derV e L g 498 = Gen.dv_v601 (lookupD (G1 e L g)) ∧
    derV e L g 805 = Gen.dv_v600 (lookupD (G1 e L g)) := by
  constructor <;>
  simp [derV, G6, G5, G4, G3, G2, lookupD, Gen.io_facts3, Gen.ie_facts1, Gen.ng_facts1,
    Gen.e8_facts1, Gen.dv_facts1, List.lookup]

theorem derV_498 (h : valFloat .f32 (scaleVal L) = .ok s) :
    derV e L g 498 = .float .f32 (s * log2eF32) := by
  rw [(derV_dv e).1]
  have h5 : lookupD (G1 e L g) 525 = scaleVal L := by
    simp [G1, G0, lookupD, Gen.en_facts1, List.lookup]
  have hL := V5.Step.readEReal_of_valFloat valFloat_log2e
  have hS := V5.Step.readEReal_of_valFloat h
  have hM := V5.Step.idealBin_of hS hL (V5.Step.mulEReal_coe s log2eF32)
  simp only [Gen.dv_v601, h5, Gen.entryMul, V5.Step.idealOr, hM, Option.getD_some,
    Ref.Vals.okVal, V5.Step.erealValue_coe]
  rfl

private theorem entryFinite {v : Value} {x : ℝ} (h : valFloat .f32 v = .ok x) :
    Ref.Vals.finiteVal v = some (.ok x) := by
  simp [Ref.Vals.finiteVal, V5.Step.readEReal_of_valFloat h, bindRead, pure, Except.pure]

theorem derV_805 (h : valFloat .f32 (scaleVal L) = .ok s) (h0 : s ≠ 0) :
    derV e L g 805 = .float .f32 (1 / s) := by
  rw [(derV_dv e).2]
  have h5 : lookupD (G1 e L g) 525 = scaleVal L := by
    simp [G1, G0, lookupD, Gen.en_facts1, List.lookup]
  have h1 : valFloat .f32 (Gen.dv_v599 (lookupD (G1 e L g))) = .ok 1 := by
    rw [Gen.dv_v599]
    exact floatWordOne
  simp [Gen.dv_v600, h5, Gen.divideEntry, Gen.divEntryVal, entryFinite h,
    entryFinite h1, bindRead, h0, Ref.Vals.okVal]

theorem derV_499 (h : valFloat .f32 (scaleVal L) = .ok s) :
    derV e L g 499 = .float .f32 (-(s * log2eF32)) := by
  have h4 : derV e L g 499 = Gen.ng_v807 (lookupD (G3 e L g)) := by
    simp [derV, G6, G5, G4, lookupD, Gen.io_facts3, Gen.ie_facts1, Gen.ng_facts1, List.lookup]
  have h3 : lookupD (G3 e L g) 498 = .float .f32 (s * log2eF32) := by
    rw [← derV_498 (e := e) (g := g) h]
    simp [derV, G6, G5, G4, G3, G2, lookupD, Gen.io_facts3, Gen.ie_facts1, Gen.ng_facts1,
      Gen.e8_facts1, Gen.dv_facts1, List.lookup]
  rw [h4]
  have hRead : readEReal .f32 (.float .f32 (s * log2eF32)) =
      some (.ok ((s * log2eF32 : ℝ) : EReal)) := V5.Core.readEReal_float _
  simp only [Gen.ng_v807, h3, Gen.negateEntry, Gen.negEntryVal, V5.Step.idealOr,
    hRead, bindRead, Option.getD_some, Ref.Vals.okVal]
  rw [← EReal.coe_neg, erealValue_coe]
  rfl

theorem derV_1960 (h : valFloat .f32 (scaleVal L) = .ok s) (h0 : s ≠ 0) :
    derV e L g 1960 = joinValue (.float .f32 (1 / s)) (.float .f32 (1 / s)) := by
  have h805 : lookupD (G5 e L g) 805 = .float .f32 (1 / s) := by
    rw [← derV_805 (e := e) (g := g) h h0]
    simp [derV, G6, G5, lookupD, Gen.io_facts3, Gen.ie_facts1, List.lookup]
  have : derV e L g 1960 = Gen.io_v848 (lookupD (G5 e L g)) := by
    simp [derV, G6, lookupD, Gen.io_facts3]
  rw [this]
  simp [Gen.io_v848, h805]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.NumLib -/

section

public section

/-! # Words that read as numbers: closure under the operations of the first window

A word of kind `Kd.s .fl` reads as an `f32` number, one of kind `Kd.s .ni` as a number or `-inf`
(never `+inf`, never NaN), and one of kind `Kd.pr k` is two such halves
(`Proof/Lib/FloatKinds.lean`). A window value is a term of `okVal (.bits 32 0) (E ..)` of
the operations `E`; each lemma here says that `E` on words of a kind gives a word of a kind, so a
term is typed by applying them (the outcome of a faulting instruction is the default `.bits 32 0`,
which reads as zero, so the claims need no condition). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (maxE okVal)
open PTX.V5.Step (erealValue_coe readEReal_of_valFloat)
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- Multiplying negative infinity by a positive finite value keeps negative infinity. -/
theorem mul_inf_pos {y : ℝ} (hy : 0 < y) : mulEReal ⊥ (y : EReal) = some ⊥ := by
  simp [mulEReal, hy.ne', EReal.bot_mul_coe_of_pos hy]

/-- A word that reads as a `bf16` number (a payload, or the 16-bit zero of an absent bias). -/
@[expose] def Bf16 (v : Value) : Prop := ∃ r : ℝ, readEReal .bf16 v = some (.ok (r : EReal))

/-- A 32-bit word whose two halves read as `bf16` numbers. -/
@[expose] def Bf16Pair (v : Value) : Prop := Bf16 (splitValue 32 v).1 ∧ Bf16 (splitValue 32 v).2

/-- **The outcome of `cvt.f32.bf16`** (`bf16Exact`): the number of the half as an `.f32` extended
real, the fault of a value the reading rejects, Core's value for a NaN. -/
@[expose] def widenBfE : List Value → Exec Value
  | [h] => match readEReal .bf16 h with
    | some (.error e) => .error e
    | some (.ok x) => .ok (erealValue .f32 x)
    | none => do
      let x ← classify .bf16 h
      let y ← widenElem {dst := .float .f32, src := .float .bf16, d := 0, srcs := [.reg 0]}
        .f32 FloatFmt.f32.layout false x
      pure (y.toValue .f32)
  | _ => .error .noRule

theorem widen_has {d h : Value} (hh : Bf16 h) : (Kd.s .fl).Has (okVal d (widenBfE [h])) := by
  obtain ⟨r, hr⟩ := hh
  have e : widenBfE [h] = .ok (erealValue .f32 (r : EReal)) := by simp [widenBfE, hr]
  rw [Lib.okVal_ok e, erealValue_coe]
  exact has_float_fl r

theorem fma2_has {a b c : Value} (ha : (Kd.pr .fl).Has a) (hb : (Kd.pr .fl).Has b)
    (hc : (Kd.pr .fl).Has c) : (Kd.pr .fl).Has (okVal (.bits 64 0) (Gen.biasFma a b c)) := by
  obtain ⟨-, ha0, ha1⟩ := ha
  obtain ⟨-, hb0, hb1⟩ := hb
  obtain ⟨-, hc0, hc1⟩ := hc
  obtain ⟨x0, hx0⟩ := SK.reads_fl (k := .fl) rfl ha0
  obtain ⟨x1, hx1⟩ := SK.reads_fl (k := .fl) rfl ha1
  obtain ⟨y0, hy0⟩ := SK.reads_fl (k := .fl) rfl hb0
  obtain ⟨y1, hy1⟩ := SK.reads_fl (k := .fl) rfl hb1
  obtain ⟨z0, hz0⟩ := SK.reads_fl (k := .fl) rfl hc0
  obtain ⟨z1, hz1⟩ := SK.reads_fl (k := .fl) rfl hc1
  have hw (x y z : ℝ) :
      (mulEReal (x : EReal) y).bind (addEReal · z) = some ((x * y + z : ℝ) : EReal) := by
    rw [V5.Step.mulEReal_coe]
    exact V5.Step.addEReal_coe _ _
  rw [Lib.okVal_ok (Lib.fma2E_reads (Lib.pairRead_of_reads hx0 hx1)
    (Lib.pairRead_of_reads hy0 hy1) (Lib.pairRead_of_reads hz0 hz1) (hw ..) (hw ..)),
    V5.Step.erealValue_coe, V5.Step.erealValue_coe]
  exact pair_has (has_float_fl _) (has_float_fl _)

theorem max2_has {a b d : Value} (ha : (Kd.s .ni).Has a)
    (hb : (Kd.s .ni).Has b) :
    (Kd.s .ni).Has (okVal d (maxE [a, b])) := by
  obtain ⟨r, hr, hk⟩ := maxE_maxSpec .ni (.inr rfl) [a, b] (.inl rfl)
    (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption)
  rw [Lib.okVal_ok hr]
  exact hk

theorem max3_has {a b c d : Value} (ha : (Kd.s .ni).Has a) (hb : (Kd.s .ni).Has b)
    (hc : (Kd.s .ni).Has c) : (Kd.s .ni).Has (okVal d (maxE [a, b, c])) := by
  obtain ⟨r, hr, hk⟩ := maxE_maxSpec .ni (.inr rfl) [a, b, c] (.inr rfl)
    (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl <;> assumption)
  rw [Lib.okVal_ok hr]
  exact hk

theorem split1_has {k : SK} {w : Value} (h : (Kd.pr k).Has w) :
    (Kd.s k).Has (splitValue 64 w).1 := h.2.1

theorem split2_has {k : SK} {w : Value} (h : (Kd.pr k).Has w) :
    (Kd.s k).Has (splitValue 64 w).2 := h.2.2

theorem join_fl_has {a b : Value} (ha : (Kd.s .fl).Has a) (hb : (Kd.s .fl).Has b) :
    (Kd.pr .fl).Has (joinValue a b) :=
  join_has (ka := .fl) (kb := .fl) (a := a) (b := b) ha hb

theorem join_ni_has {a b : Value} (ha : (Kd.s .ni).Has a) (hb : (Kd.s .ni).Has b) :
    (Kd.pr .ni).Has (joinValue a b) :=
  join_has (ka := .ni) (kb := .ni) (a := a) (b := b) ha hb

theorem pr_mono {v : Value} (h : (Kd.pr .fl).Has v) : (Kd.pr .ni).Has v :=
  ⟨h.1, SK.mono (a := .fl) (b := .ni) (by decide) h.2.1,
    SK.mono (a := .fl) (b := .ni) (by decide) h.2.2⟩

theorem zero_has : (Kd.s .fl).Has (.bits 32 0) := by
  refine ⟨⟨rfl, (fun _ _ _ h => by cases h), fun w x h => ?_⟩, 0, ?_⟩
  · cases h; simp
  · have hz := classify_bits (fmt := .f32) (n := 0) (x := .zero false) (by decide) (by decide)
    change readEReal.ofDatum (classify .f32 (.bits 32 (BitVec.ofNat 64 0))) = some (.ok 0)
    change classify .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok (.zero false) at hz
    rw [hz]; rfl

theorem one_has : (Kd.s .fl).Has (.bits 32 1065353216) :=
  ⟨⟨rfl, (fun _ _ _ h => by cases h), fun w x h => by cases h; simp⟩, 1,
    readEReal_of_valFloat floatWordOne⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.DeclLib -/

section

public section

/-! # The scalar arithmetic on registers of a kind is not declined

A scalar `sub` or `mul` whose registers hold values of the kinds below reads both operands as
extended reals whose difference or product is defined (`Decline.lean`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (mulI subI)
open PTX.V5.Step (readERealOpnd_reg)
open PTX PTX.Proof PTX.Assumption

/-- A register that holds a value of a kind up to `ni` reads as an extended real of that kind. -/
theorem rd_sk {t : TState} {r : Nat} {v : Value} {k : SK} (hk : k.le .ni = true)
    (h : t.regs r = some v) (hv : k.Has v) :
    ∃ x, readERealOpnd t .f32 (.reg r) = some (.ok x) ∧ k.Lane x := by
  obtain ⟨x, hx, lx⟩ := SK.lane_of hk hv
  exact ⟨x, by rw [readERealOpnd_reg h, hx], lx⟩

/-- **A difference of a number or `-inf` and a number is not declined.** -/
theorem decl_sub {L : Launch} {g : Nat} {t : TState} {fz : Bool} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hva : SK.ni.Has va)
    (hvb : SK.fl.Has vb) :
    execIdealFloat L g t (.float { subI fz with dsts := [some d], srcs := [.reg a, .reg b] })
      ≠ none := by
  obtain ⟨x, hx, lx⟩ := rd_sk (k := .ni) rfl ha hva
  obtain ⟨y, hy, ly⟩ := rd_sk (k := .fl) rfl hb hvb
  obtain ⟨s, rfl⟩ := ly
  refine ideal_sub1 (by simp [arith2]) hx hy ?_
  rcases lx with ⟨r, rfl⟩ | rfl
  · rw [← EReal.coe_neg]
    simp [addEReal]
  · rw [← EReal.coe_neg]
    simp [addEReal]

/-- **A product of a positive number and a number or `-inf` is not declined.** -/
theorem decl_mul_pw {L : Launch} {g : Nat} {t : TState} {fz : Bool} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hva : SK.pw.Has va)
    (hvb : SK.ni.Has vb) :
    execIdealFloat L g t (.float { mulI fz with dsts := [some d], srcs := [.reg a, .reg b] })
      ≠ none := by
  obtain ⟨x, hx, ⟨r, hr, rfl⟩⟩ := rd_sk (k := .pw) rfl ha hva
  obtain ⟨y, hy, ly⟩ := rd_sk (k := .ni) rfl hb hvb
  refine ideal_mul1 (by simp [arith2]) hx hy ?_
  rcases ly with ⟨s, rfl⟩ | rfl
  · exact mulEReal_real r s
  · simp [mulEReal, hr.ne', EReal.coe_ne_top, EReal.coe_ne_bot, EReal.coe_eq_zero]

/-- **A product of two numbers is not declined.** -/
theorem decl_mul_fl {L : Launch} {g : Nat} {t : TState} {fz : Bool} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hva : SK.fl.Has va)
    (hvb : SK.fl.Has vb) :
    execIdealFloat L g t (.float { mulI fz with dsts := [some d], srcs := [.reg a, .reg b] })
      ≠ none := by
  obtain ⟨x, hx, ⟨r, rfl⟩⟩ := rd_sk (k := .fl) rfl ha hva
  obtain ⟨y, hy, ⟨s, rfl⟩⟩ := rd_sk (k := .fl) rfl hb hvb
  exact ideal_mul1 (by simp [arith2]) hx hy (mulEReal_real r s)

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.EpiKinds -/

section

public section

/-! # The epilogue's products are not declined

The 33 packs of pcs 2609 to 2641 pair the 64 words the accumulator load returned (registers 1763 to
1826, numbers) and the reciprocal (register 1761, a number) into registers 2346 to 2378, pairs of
numbers. The 32 products of pcs 2642 to 2673 multiply the pair of the reciprocal by each
pair of words: the product of two pairs of numbers is defined. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode.Proof.Lib

noncomputable section

open Ref.Epilogue (PackInput packValue packSources packSources_input)

theorem epi_scan : scanCode (fun pc ins =>
    !(decide (2642 ≤ pc) && decide (pc ≤ 2673)) || match ins.op with
      | .float f => arith2 .mul 2 f (.reg 2378) (.reg (2377 - (pc - 2642)))
      | _ => false) kernel.code 0 = true := by
  decide +kernel

/-- A register of the packs' outputs holds a pair of numbers. -/
theorem epi_pair {W : Nat → Value} (hW : ∀ r, PackInput r → SK.fl.Has (W r))
    (j : Nat) : (Kd.pr .fl).Has (packValue W j) :=
  join_has (hW _ (packSources_input j).1) (hW _ (packSources_input j).2)

theorem mul_pair {L : Launch} {g : Nat} {t : TState} {a b : Nat} {va vb : Value}
    {f : FloatInstr} (ra : t.regs a = some va) (rb : t.regs b = some vb)
    (ha : (Kd.pr .fl).Has va) (hb : (Kd.pr .fl).Has vb)
    (h : arith2 .mul 2 f (.reg a) (.reg b) = true) : execIdealFloat L g t (.float f) ≠ none := by
  obtain ⟨-, ⟨-, x0, hx0⟩, ⟨-, x1, hx1⟩⟩ := ha
  obtain ⟨-, ⟨-, y0, hy0⟩, ⟨-, y1, hy1⟩⟩ := hb
  exact ideal_mul2 h (by rw [V5.Step.readERealPair_reg ra]; exact Lib.pairRead_of_reads hx0 hx1)
    (by rw [V5.Step.readERealPair_reg rb]; exact Lib.pairRead_of_reads hy0 hy1)
    (mulEReal_real _ _) (mulEReal_real _ _)

/-- **The products of pcs 2642 to 2673 are not declined**, at a state whose registers 2346 to 2378
hold the packs' outputs. -/
theorem epi_decl_core {L : Launch} {g : Nat} {t : TState} {W : Nat → Value}
    (hW : ∀ r, PackInput r → SK.fl.Has (W r))
    (hregs : ∀ j < 33, t.regs (2346 + j) = some (packValue W j))
    (h1 : 2642 ≤ t.pc) (h2 : t.pc ≤ 2673) {i : Instr} (hc : kernel.code[t.pc]? = some i) :
    execIdealFloat L g t i.op ≠ none := by
  have hs := scanCode_get epi_scan hc
  rw [Nat.zero_add] at hs
  rcases Bool.or_eq_true_iff.1 hs with hs | hs
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hs
    omega
  cases hop : i.op with
  | float f =>
    rw [hop, show 2377 - (t.pc - 2642) = 2346 + (31 - (t.pc - 2642)) by omega] at hs
    exact mul_pair (a := 2378) (b := 2346 + (31 - (t.pc - 2642))) (hregs 32 (by omega))
      (hregs _ (by omega)) (epi_pair hW 32) (epi_pair hW _) hs
  | _ => rw [hop] at hs; simp at hs

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Kinds -/

section

public section

/-! # The first window sends a number or `-inf`

Whatever the path (no bias, bias, bias and mask), register 1520 at pc 1838 is a word that reads as a
real number or `-inf`, when the 32 bias packs (`1916 + m`) have `bf16` halves, the 32 score pairs
(`2447 + m`) are pairs of numbers and `1960` is the pair of `1/scale` (`W1In`). The proof types the
generated values (`Gen.w1*_v*`) of the end facts of each run by `NumLib`'s closure lemmas. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Step (erealValue_coe)
open RegisterFacts (valueEx)
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- **What the first window reads as numbers**: the bias packs, the pairs of scores and the pair of
`1 / scale`. -/
structure W1In (V : Nat → Value) : Prop where
  bias : ∀ r, 1916 ≤ r → r < 1948 → Bf16Pair (V r)
  score : ∀ r, 2447 ≤ r → r < 2479 → (Kd.pr .fl).Has (V r)
  step : (Kd.pr .fl).Has (V 1960)

/-- A run's value at a register that its facts type is typed when the start value is. -/
theorem V'_has (r : RunData) {W : Nat → Value} {x : Nat} {K : Kd}
    (h : ∀ p ∈ r.fs1 W, p.1 = x → K.Has p.2) (hx : K.Has (W x)) : K.Has (r.V' W x) := by
  unfold RunData.V' valueEx
  cases hl : (r.fs1 W).lookup x with
  | none => exact hx
  | some v => exact h _ (mem_of_lookupK hl) rfl

/-- A run leaves the registers it does not write. -/
theorem V'_pass (r : RunData) (ok : r.Ok) {lo hi : Nat}
    (hout : r.outs.all (fun k => decide (k < lo ∨ hi ≤ k)) = true) (W : Nat → Value) {x : Nat}
    (h1 : lo ≤ x) (h2 : x < hi) : r.V' W x = W x := by
  unfold RunData.V' valueEx
  have : (r.fs1 W).lookup x = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    have hk : p.1 ∈ r.outs := by rw [← ok.h1 W]; exact List.mem_map_of_mem hp
    have := List.all_eq_true.mp hout _ hk
    simp only [decide_eq_true_eq] at this
    have hne : x ≠ p.1 := by omega
    simpa using hne
  rw [this]
  rfl

private theorem widenBias_has {d v : Value} (h : Bf16 v) :
    (Kd.s .fl).Has (Ref.Vals.okVal d (Gen.widenBias v)) := by
  obtain ⟨r, hr⟩ := h
  have he : Gen.widenBias v = .ok (erealValue .f32 (r : EReal)) := by
    simp only [Gen.widenBias, hr]
  rw [he]
  change (Kd.s .fl).Has (erealValue .f32 (r : EReal))
  rw [erealValue_coe]
  exact has_float_fl r

private theorem biasFma_has {a b c : Value} (ha : (Kd.pr .fl).Has a) (hb : (Kd.pr .fl).Has b)
    (hc : (Kd.pr .fl).Has c) :
    (Kd.pr .fl).Has (Ref.Vals.okVal (.bits 64 0) (Gen.biasFma a b c)) := by
  exact fma2_has ha hb hc

/-- The pairs the bias run writes are pairs of numbers. -/
theorem a_has (V : Nat → Value) (h : W1In V) :
    ∀ p ∈ Gen.w1a_facts6 V, 2447 ≤ p.1 → p.1 < 2479 → (Kd.pr .fl).Has p.2 := by
  intro p hp
  simp only [Gen.w1a_facts6, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals first
    | (intro h1 h2; dsimp only at h1 h2; exfalso; omega)
    | (intro _ _; dsimp only; repeat' first
        | (apply h.score <;> omega)
        | exact h.step
        | (apply (h.bias _ _ _).1 <;> omega)
        | (apply (h.bias _ _ _).2 <;> omega)
        | apply biasFma_has | apply join_fl_has | apply widenBias_has)

private theorem maskScore_has {x p : Value} (h : (Kd.s .fl).Has x) :
    (Kd.s .ni).Has (Gen.valOrZero (Gen.maskScore x p)) := by
  have hx : (Kd.s .ni).Has x := SK.mono (a := .fl) (b := .ni) (by decide) h
  have hz : (Kd.s .ni).Has (.bits 32 0) := SK.mono (a := .fl) (b := .ni) (by decide) zero_has
  cases p <;> try exact hz
  rename_i keep
  cases keep
  · exact Or.inr rfl
  · have hb := (SK.clean (k := .ni) (v := x) hx).1
    simpa [Gen.maskScore, pure, Except.pure, Ref.Vals.okVal, hb] using hx

/-- The pairs the mask run writes are pairs of numbers or `-inf`. -/
theorem c_has (V : Nat → Value) (hs : ∀ r, 2447 ≤ r → r < 2479 → (Kd.pr .fl).Has (V r)) :
    ∀ p ∈ Gen.w1c_facts5 V, 2447 ≤ p.1 → p.1 < 2479 → (Kd.pr .ni).Has p.2 := by
  intro p hp
  simp only [Gen.w1c_facts5, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals
    intro _ _
    dsimp only
    repeat' first
      | apply join_ni_has | apply maskScore_has | apply split1_has | apply split2_has
      | (apply hs <;> omega)

private theorem scoreMax2_has {a b d : Value} (ha : (Kd.s .ni).Has a) (hb : (Kd.s .ni).Has b) :
    (Kd.s .ni).Has (Ref.Vals.okVal d (Ref.Vals.maxE [a, b])) := by
  exact max2_has ha hb

private theorem scoreMax3_has {a b c d : Value}
    (ha : (Kd.s .ni).Has a) (hb : (Kd.s .ni).Has b) (hc : (Kd.s .ni).Has c) :
    (Kd.s .ni).Has (Ref.Vals.okVal d (Ref.Vals.maxE [a, b, c])) := by
  exact max3_has ha hb hc

/-- The maximum run of pairs of numbers or `-inf` gives a number or `-inf`. -/
theorem m_has (W : Nat → Value) (h : ∀ r, 2447 ≤ r → r < 2479 → (Kd.pr .ni).Has (W r)) :
    (Kd.s .ni).Has (runM.V' W 1520) := by
  show (Kd.s .ni).Has (Gen.w1m_v1837 W)
  repeat' first
    | (apply h <;> omega)
    | apply split1_has | apply split2_has | apply scoreMax3_has | apply scoreMax2_has

theorem a_range (V : Nat → Value) (h : W1In V) :
    ∀ x, 2447 ≤ x → x < 2479 → (Kd.pr .fl).Has (runA.V' V x) := fun x h1 h2 =>
  V'_has runA (fun p hp hx => a_has V h p hp (hx ▸ h1) (hx ▸ h2)) (h.score x h1 h2)

theorem c_range (V : Nat → Value) (hs : ∀ r, 2447 ≤ r → r < 2479 → (Kd.pr .fl).Has (V r)) :
    ∀ x, 2447 ≤ x → x < 2479 → (Kd.pr .ni).Has (runC.V' V x) := fun x h1 h2 =>
  V'_has runC (fun p hp hx => c_has V hs p hp (hx ▸ h1) (hx ▸ h2)) (pr_mono (hs x h1 h2))

/-- **The registers the last run starts from are pairs of numbers or `-inf`**, on every path. -/
theorem w1_file (V : Nat → Value) (h : W1In V) :
    ∃ W, (∀ r, 2447 ≤ r → r < 2479 → (Kd.pr .ni).Has (W r)) ∧ vFin V = runM.V' W := by
  have oP1 : runP.outs.all (fun k => decide (k < 1916 ∨ 1948 ≤ k)) = true := by decide +kernel
  have oP2 : runP.outs.all (fun k => decide (k < 1960 ∨ 1961 ≤ k)) = true := by decide +kernel
  have oP3 : runP.outs.all (fun k => decide (k < 2447 ∨ 2479 ≤ k)) = true := by decide +kernel
  have oB : runB.outs.all (fun k => decide (k < 2447 ∨ 2479 ≤ k)) = true := by decide +kernel
  have oT : runT.outs.all (fun k => decide (k < 2447 ∨ 2479 ≤ k)) = true := by decide +kernel
  have hP : W1In (vP V) :=
    { bias := fun x h1 h2 => by
        unfold vP; rw [V'_pass runP runP_ok oP1 V h1 h2]; exact h.bias x h1 h2
      score := fun x h1 h2 => by
        unfold vP; rw [V'_pass runP runP_ok oP3 V h1 h2]; exact h.score x h1 h2
      step := by
        unfold vP; rw [V'_pass runP runP_ok oP2 V (x := 1960) (by omega) (by omega)]
        exact h.step }
  have hA := a_range (vP V) hP
  by_cases h96 : pick96 V = true
  · exact ⟨vP V, fun x h1 h2 => pr_mono (hP.score x h1 h2), by funext r; simp [vFin, h96, vS]⟩
  by_cases h97 : pick97 V = true
  · refine ⟨runT.V' (vA V), fun x h1 h2 => pr_mono ?_, by funext r; simp [vFin, h96, h97, vU]⟩
    rw [V'_pass runT runT_ok oT _ h1 h2]; exact hA x h1 h2
  · refine ⟨runT.V' (runC.V' (runB.V' (vA V))), fun x h1 h2 => ?_,
      by funext r; simp [vFin, h96, h97, vM]⟩
    rw [V'_pass runT runT_ok oT _ h1 h2]
    exact c_range _ (fun y g1 g2 => by
      rw [V'_pass runB runB_ok oB _ g1 g2]; exact hA y g1 g2) x h1 h2

/-- **The word the first window sends is a number or `-inf`**, on every path. -/
theorem w1_ni (V : Nat → Value) (h : W1In V) : (Kd.s .ni).Has (vFin V 1520) := by
  obtain ⟨W, hW, e⟩ := w1_file V h
  rw [e]
  exact m_has W hW

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end
