-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Softmax.Data.WordsGoals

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
