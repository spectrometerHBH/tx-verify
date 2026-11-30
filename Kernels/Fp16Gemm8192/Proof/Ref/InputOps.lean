-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Support.TmaMma
public import Kernels.Fp16Gemm8192.Proof.Ref.Machine
public import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Objects
public import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Stage
public import Kernels.Fp16Gemm8192.Proof.Contracts
import Kernels.Fp16Gemm8192.Proof.Ref.RingUsers
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderTasks
import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Layout
import Kernels.Fp16Gemm8192.Proof.Support.Cluster
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.LoaderIssues
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Tc

public section

/-! # The input ring's copies and operand reads at their sites

The loader's load of block `b`, part `j`, copies the map's 64 x 128 box into tile `j` of slot
`b % 4` of the loader's CTA (`Loader.load_stage`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5

noncomputable section

/-! ## The kernel's loads and MMAs are at the loader's and the MMA thread's sites -/

/-- The positions of the loader's loads. -/
@[expose]
def loadPcs : List Nat := Ref.refLoadPcs

@[expose]
def mmaPcs : List Nat := Ref.refMmaPcs

@[expose]
def tcMmaOp (op : Op) : Bool :=
  decide (opEventClass op = .tcMma)

theorem fires_tcMma_op {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o)
    {dst : Nat} {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hk : e.kind = .tc (.mma dst sp acc mask)) : tcMmaOp op = true := by
  have hc := fires_eventClass hf
  rw [hk] at hc
  cases hcls : opEventClass op <;> simp [hcls, EventInClass, tcMmaOp] at hc ⊢

theorem kernel_load_pcs : OpPcsFast kernel.code tensorOp loadPcs = true := by
  decide +kernel

/-- The kernel's MMAs are the MMA thread's (decided on the code, in one pass). -/
theorem kernel_mma_pcs : OpPcsFast kernel.code tcMmaOp mmaPcs = true := by
  decide +kernel

/-- A state at a load position is the loader at a load. -/
theorem load_state {L : Launch} {g : Nat} {d : ThreadD} (h : (code L g).pc d ∈ loadPcs) :
    ∃ l b j, d = .inr (.loader l) ∧ l.site = .load b j := by
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  · change Ref.refPcs.proPc site ∈ loadPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.loaderPc site ∈ loadPcs at h
    cases site <;> first
      | exact ⟨_, _, _, rfl, rfl⟩
      | (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.mmaPc site ∈ loadPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.schedPc site ∈ loadPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.consPc site ∈ loadPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)

/-- A state at an MMA position is the MMA thread at an MMA. -/
theorem mma_state {L : Launch} {g : Nat} {d : ThreadD} (h : (code L g).pc d ∈ mmaPcs) :
    ∃ m s j, d = .inr (.mma m) ∧ m.site = .mma s j := by
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  · change Ref.refPcs.proPc site ∈ mmaPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.loaderPc site ∈ mmaPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.mmaPc site ∈ mmaPcs at h
    cases site <;> first
      | exact ⟨_, _, _, rfl, rfl⟩
      | (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.schedPc site ∈ mmaPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)
  · change Ref.refPcs.consPc site ∈ mmaPcs at h
    cases site <;> (exfalso; clear * - h; revert h; decide +kernel +revert)

namespace Loader

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState} {e : Event}

/-- A tensor load through a map held as the A or B parameter, to a destination held as a 32-bit
shared address: the copy of the map's 64 x 128 box into that address of the thread's CTA. -/
theorem copy_stage (hpre : Pre P L mem0) {dst mb r : Nat} {cs : List Opnd} {pc : Nat}
    (hf : Fires pc (eventTmpl Prod L g t (.cpTensor true true dst 0 (.reg r) cs mb 0 none .tile))
      e (some u))
    {name : String} (hr0 : t.regs r = some (.ptr 64 true (.param name) 0))
    (hn : name = "gemm_kernel_param_0" ∨ name = "gemm_kernel_param_1")
    {st : Nat} (hd : t.regs dst = some (PTX.V5.Core.b32 st)) (hst : st < 2 ^ 32) :
    ∃ a sp, e = ⟨pc, .tensorIssue a sp⟩ ∧ ∃ base cls origin,
      sp = stageCopy (Fp16Gemm8192.mapA base cls) origin (g / L.block) st sp.mbar true .two ∧
      L.tensorMaps a = some ⟨1, Fp16Gemm8192.mapA base cls⟩ ∧
      (L.paramObjects "gemm_kernel_param_0" = some (mapParam "gemm_kernel_param_0", a) ∨
        L.paramObjects "gemm_kernel_param_1" = some (mapParam "gemm_kernel_param_1", a)) ∧
      TensorCopy.RoutingOk L (g / L.block) sp := by
  obtain ⟨a, sp, rfl, hma, ⟨d, hd', hdesc⟩, hrows, hdst, hca, hgrp⟩ := fires_cpTensor_box hf
  have hroute := (fires_cpTensor_route hf rfl).1
  obtain ⟨M, base, cls, hpar, h1, h2, hD⟩ : ∃ M base cls,
      L.paramObjects name = some (mapParam name, M) ∧ M % 128 = 0 ∧ M + 128 ≤ 2 ^ 64 ∧
      L.tensorMaps M = some ⟨1, Fp16Gemm8192.mapA base cls⟩ := by
    rcases hn with rfl | rfl
    · exact ⟨_, _, _, hpre.paramA, hpre.mapAlignment.1, hpre.mapRange.1, hpre.mapA⟩
    · exact ⟨_, _, _, hpre.paramB, hpre.mapAlignment.2.1, hpre.mapRange.2.1, hpre.mapB⟩
  obtain rfl : a = M := by
    simp only [tensorMapAddress, readValue, readReg, hr0, hpar, mapParam, ParamObjectDecl.bytes,
      bind, Except.bind, pure, Except.pure, le_refl, Nat.ofNat_pos, h1,
      show M + 128 ≤ 2 ^ 64 from h2, and_self, ↓reduceIte, Except.ok.injEq] at hma
    exact hma.symm
  refine ⟨a, sp, rfl, base, cls, ?_⟩
  obtain ⟨⟨outer, desc, origin, sb, rows⟩, mbar, ca, grp⟩ := sp
  rw [hD] at hd'
  simp only [Option.some.injEq] at hd'
  cases hd'
  simp only [TensorMode.transfer] at hdesc
  subst hdesc
  simp only [iff_true] at hrows
  subst hrows
  simp only at hca hgrp
  subst hca hgrp
  have hsb : sb = ⟨.shared, g / L.block, st⟩ := by
    simp only [sharedEffAddr, readReg, hd, PTX.V5.Core.b32, bind, Except.bind, pure,
      Except.pure, readBits,
      Except.ok.injEq] at hdst
    rw [← hdst]
    simp only [truncBits]
    simp
    omega
  subst hsb
  refine ⟨origin, rfl, hD, ?_, hroute⟩
  rcases hn with rfl | rfl
  · exact .inl hpar
  · exact .inr hpar

private theorem loadInstr_cp (b : Fin 8) (j : Fin 3) :
    loadInstr b j = Instr.mk none (.cpTensor true true (rLoadDst b j) 0
      (.reg (if j.val < 2 then rMapA else rMapB))
      [.reg (rLoadK b), .reg (rLoadRow b j)]
      (rFullPtr (InputRing.slotOf b)) 0 none .tile) := by
  fin_cases b <;> fin_cases j <;> rfl

/-- **The loader's loads.** The load at block `b`, part `j`, is a tensor issue completing on slot
`b % 4`'s full barrier in the cluster's leader CTA: the copy of the A or B map's 64 x 128 box
into tile `j` of slot `b % 4` of the loader's CTA. -/
theorem load_stage (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {ins : Instr} (b : Fin 8)
    (j : Fin 3) (hs : d.site = .load b j) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ a sp, e = ⟨Ref.refPcs.loaderPc d.site, .tensorIssue a sp⟩ ∧
      sp.mbar = InputRing.fullLoc L ((g / L.block) / 2) (InputRing.slotOf b) ∧
      ∃ base cls origin, sp = stageCopy (Fp16Gemm8192.mapA base cls) origin (g / L.block)
        (L.sharedBase + InputRing.stageOff (InputRing.slotOf b).val j.val) sp.mbar true .two ∧
        L.tensorMaps a = some ⟨1, Fp16Gemm8192.mapA base cls⟩ ∧
        (L.paramObjects "gemm_kernel_param_0" = some (mapParam "gemm_kernel_param_0", a) ∨
          L.paramObjects "gemm_kernel_param_1" = some (mapParam "gemm_kernel_param_1", a)) ∧
        TensorCopy.RoutingOk L (g / L.block) sp := by
  obtain ⟨a, sp, he, hm⟩ := load_event hpre hg b j hs h hc hf
  refine ⟨a, sp, he, hm, ?_⟩
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  obtain ⟨site, m, n, q, cp, r, x⟩ := d
  simp only at hs h hc hf he ⊢
  subst hs
  have hst : L.sharedBase + InputRing.stageOff (InputRing.slotOf b).val j.val < 2 ^ 32 := by
    have := InputRing.stageOff_lt (InputRing.slotOf b).isLt j.isLt
    omega
  have hcode : kernel.code[Ref.refPcs.loaderPc (.load b j)]? =
      some (Instr.mk none (.cpTensor true true (rLoadDst b j) 0
        (.reg (if j.val < 2 then rMapA else rMapB))
        [.reg (rLoadK b), .reg (rLoadRow b j)]
        (rFullPtr (InputRing.slotOf b)) 0 none .tile)) :=
    (code_load b j).trans (congrArg some (loadInstr_cp b j))
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hmap_reg : t.regs (if j.val < 2 then rMapA else rMapB) =
      some (.ptr 64 true (.param (if j.val < 2 then "gemm_kernel_param_0" else
        "gemm_kernel_param_1")) 0) := by
    have hjlt := j.isLt
    split_ifs with hj2
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1 (Or.inr (by omega))
  have hdst_reg : t.regs (rLoadDst b j) =
      some (PTX.V5.Core.b32 (L.sharedBase + InputRing.stageOff (InputRing.slotOf b).val j.val)) :=
    h.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨a', sp', he', base, cls, origin, hrest⟩ :=
    copy_stage hpre hf hmap_reg (by split_ifs <;> simp) hdst_reg hst
  rw [he] at he'
  simp only [Event.mk.injEq, Kind.tensorIssue.injEq] at he'
  obtain ⟨-, rfl, rfl⟩ := he'
  exact ⟨base, cls, origin, hrest⟩

end Loader

namespace Mma

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState} {e : Event}

/-- The MMAs' CTA pair: the two CTAs of the issuing thread's cluster. -/
theorem make_operands (hpre : Pre P L mem0) (hg : g < L.threads) (da db : TcShared.Descriptor) :
    TcMma.makeOperands L (g / L.block) InputRing.mmaDescriptor da db =
      some ⟨InputRing.mmaDescriptor, da, db, g / L.block / 2 * 2, g / L.block / 2 * 2 + 1, none,
        {}⟩ := by
  have hc : g / L.block < L.grid := cta_lt hpre hg
  simp [TcMma.makeOperands, Launch.ctaGroup, Launch.ctaGroupRanks, InputRing.mmaDescriptor,
    CtaGroup.size, rankOfCta_eq hpre, List.range_succ, peerCta_eq hpre hc]

/-- The A descriptor of slot `s`, K step `j`, of MMA warp `8 + w % 2`, as the code builds it. -/
theorem aDesc_units (L : Launch) (hsb : L.sharedBase % 1024 = 0) (w s j : Nat) :
    aDesc L w + 2048 * s + 2 * j =
      descC + (L.sharedBase + InputRing.stageOff s (w % 2)) / 16 + 2 * j := by
  unfold aDesc InputRing.stageOff
  have := Nat.mod_lt w (show 0 < 2 by decide)
  split_ifs <;> omega

/-- The B descriptor of slot `s`, K step `j`, as the code builds it. -/
theorem bDesc_units (L : Launch) (hsb : L.sharedBase % 1024 = 0) (s j : Nat) :
    descC + bBase L + 1024 * s + 2 * j =
      descC + (L.sharedBase + InputRing.stageOff s 2) / 16 + 2 * j := by
  unfold bBase InputRing.stageOff
  simp only [↓reduceIte]
  omega

private theorem mmaSite_code : ∀ s j : Fin 4, kernel.code[Ref.refPcs.mmaPc (.mma s j)]? =
    some (Instr.mk none (.tcMma (.dense .two false .f16 rTmemD (.smem (.reg (mmaA s j)))
      (.reg (mmaB s j)) (.reg rIdesc) (List.replicate 8 (.reg rMask0)) (.reg (mmaEn s j)))))
  | 0, 0 => Cert.Shard3.code_mma_0
  | 0, 1 => Cert.Shard3.code_mma_1
  | 0, 2 => Cert.Shard3.code_mma_2
  | 0, 3 => Cert.Shard3.code_mma_3
  | 1, 0 => Cert.Shard3.code_mma_4
  | 1, 1 => Cert.Shard3.code_mma_5
  | 1, 2 => Cert.Shard3.code_mma_6
  | 1, 3 => Cert.Shard3.code_mma_7
  | 2, 0 => Cert.Shard3.code_mma_8
  | 2, 1 => Cert.Shard3.code_mma_9
  | 2, 2 => Cert.Shard3.code_mma_10
  | 2, 3 => Cert.Shard3.code_mma_11
  | 3, 0 => Cert.Shard3.code_mma_12
  | 3, 1 => Cert.Shard3.code_mma_13
  | 3, 2 => Cert.Shard3.code_mma_14
  | 3, 3 => Cert.Shard3.code_mma_15

/-- **The MMA thread's MMAs.** The MMA at slot `s`, K step `j`, is the MMA of slot `s`'s A tile
of the thread's warp and B tile, K step `j`, over the cluster's CTA pair (`InputRing.mmaSpec`). -/
theorem mma_event (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {ins : Instr}
    {o : Option TState} (s j : Fin 4) (hs : d.site = .mma s j) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .tc (.mma (256 * (d.w % 2))
      (InputRing.mmaSpec L (g / L.block) d.w s.val j.val) (accumulates d.q s.val j.val)
      (List.replicate 8 0))⟩ := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  obtain ⟨-, -, -, -, hli, _, _, _, hI, hZ, hA, hB, hP, _, _⟩ := h
  have hd := hli.2.2.2.1
  have hw2 : w % 2 < 2 := Nat.mod_lt _ (by decide)
  have hA' : t.regs (mmaA s j) = some (PTX.V5.Core.b64 (descC +
      (L.sharedBase + InputRing.stageOff s.val (w % 2)) / 16 + 2 * j.val)) := by
    rw [hA, aDesc_units L hal]
  have hB' : t.regs (mmaB s j) = some (PTX.V5.Core.b64 (descC +
      (L.sharedBase + InputRing.stageOff s.val 2) / 16 + 2 * j.val)) := by
    rw [hB, bDesc_units L hal]
  have hsa : (L.sharedBase + InputRing.stageOff s.val (w % 2)) / 16 + 2 * j.val < 32768 := by
    unfold InputRing.stageOff; have := s.isLt; have := j.isLt; split_ifs <;> omega
  have hsb : (L.sharedBase + InputRing.stageOff s.val 2) / 16 + 2 * j.val < 32768 := by
    unfold InputRing.stageOff; have := s.isLt; have := j.isLt; split_ifs <;> omega
  have hda : 16 * ((L.sharedBase + InputRing.stageOff s.val (w % 2)) / 16) =
      L.sharedBase + InputRing.stageOff s.val (w % 2) := by
    unfold InputRing.stageOff; split_ifs <;> omega
  have hdb : 16 * ((L.sharedBase + InputRing.stageOff s.val 2) / 16) =
      L.sharedBase + InputRing.stageOff s.val 2 := by
    unfold InputRing.stageOff; split_ifs <;> omega
  have hz : readBits L g t 32 (.reg rMask0) = .ok (BitVec.ofNat 64 0) :=
    readBits_b32 hZ (by decide)
  have hmask : (List.replicate 8 (.reg rMask0)).mapM (readBits L g t 32) =
      .ok (List.replicate 8 (BitVec.ofNat 64 0)) := by
    simp [List.replicate, List.mapM_cons, hz]; rfl
  obtain ⟨he, -⟩ := site_tc_mma hc (mmaSite_code s j) hg hd (by omega)
    hA' (by unfold descC; omega) hB' (by unfold descC; omega) hI (by decide)
    hmask rfl hP (production_descriptor hsa rfl) (production_descriptor hsb rfl) rfl
    (make_operands hpre hg _ _) hf
  simpa [InputRing.mmaSpec, hda, hdb] using he

end Mma

end

end PTX.Kernels.Fp16Gemm8192.Proof
