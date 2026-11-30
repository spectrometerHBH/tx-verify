-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.LoaderArrivals
public import Kernels.Fp16Gemm8192.Proof.Ref.LoaderEvents
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.LoaderV5
public import Lemmas.Flow.TraceInduction
public import Lemmas.Flow.NotTensor
import Kernels.Fp16Gemm8192.Proof.Cert.Shard1
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderDiscipline
import Kernels.Fp16Gemm8192.Proof.Support.Cluster
import Lemmas.Flow.Events
import Lemmas.Flow.Pointer

public section

/-! # The loader's tensor issues on the full barriers

Block `b` of a loader trip issues three tensor loads (`j : Fin 3`) on slot `b % 4`; each load is
a `tensorIssue` event whose completion barrier is the `mbar` of its `TensorCopy.Spec`, the full
barrier of the slot in the cluster's leader CTA. Along a loader's run, the tensor issues on each
full barrier plus the loads it still has to issue there never exceed three times its successful
polls of the matching empty barrier (`LoaderTasks.Counts`). So each successful poll of slot `s`'s
empty barrier is followed by at most three tensor issues on slot `s`'s full barrier
(`InputRing.issue_budget`, in `LoaderTasks`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.Flow

noncomputable section

namespace Loader

/-- The loads of block `b` are the tensor copies of the code at `(Site.load b j).pc`; each
completes on the mbarrier named by block `b`'s register. -/
theorem code_load_op : ∀ (b : Fin 8) (j : Fin 3), ∃ dst map cs,
    kernel.code[(Site.load b j).pc]? =
      some ⟨none, .cpTensor true true dst 0 map cs (arriveBase b) 0 none .tile⟩
  | 0, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_0⟩
  | 0, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_1⟩
  | 0, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_2⟩
  | 1, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_3⟩
  | 1, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_4⟩
  | 1, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_5⟩
  | 2, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_6⟩
  | 2, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_7⟩
  | 2, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_8⟩
  | 3, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_9⟩
  | 3, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_10⟩
  | 3, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_11⟩
  | 4, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_12⟩
  | 4, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_13⟩
  | 4, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_14⟩
  | 5, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_15⟩
  | 5, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_16⟩
  | 5, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_17⟩
  | 6, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_18⟩
  | 6, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_19⟩
  | 6, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_20⟩
  | 7, 0 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_21⟩
  | 7, 1 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_22⟩
  | 7, 2 => ⟨_, _, _, Cert.Shard1.code_bulkCopy_23⟩

/-- The load at block `b`, part `j`, is a tensor issue whose completion barrier is slot
`b % 4`'s full barrier in the cluster's leader CTA. -/
theorem load_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads) (b : Fin 8) (j : Fin 3)
    (hs : d.site = .load b j) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ addr spec, e = ⟨d.site.pc, .tensorIssue addr spec⟩ ∧
      spec.mbar = InputRing.fullLoc L ((g / L.block) / 2) (InputRing.slotOf b) := by
  obtain ⟨s, m, n, q, cp, r, x⟩ := d
  simp only at hs h hc hf ⊢
  subst hs
  obtain ⟨dst, map, cs, hc'⟩ := code_load_op b j
  rw [hc'] at hc
  cases hc
  obtain ⟨addr, spec, rfl, hm⟩ := fires_cpTensor_mbar (A := Prod) hf
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hcta := cta_lt hpre hg
  have hb4 : b.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have hb : t.regs (arriveBase b) = some (fullPtr L g (b.val % 4)) := by
    have hfp := h.2.2.2.2.1.1.2.2.2.1
    have hready := h.2.2.2.2.2.2.2.2.2.2.1
    change t.regs (rFullPtr (InputRing.slotOf b)) = some (fullPtr L g (b.val % 4))
    have hslot : (InputRing.slotOf b).val = b.val % 4 := rfl
    rcases (show b.val % 4 = 0 ∨ b.val % 4 = 1 ∨ b.val % 4 = 2 ∨ b.val % 4 = 3 by omega) with
      h0 | h1 | h2 | h3
    · have : InputRing.slotOf b = 0 := Fin.ext (by omega)
      rw [this, h0]; exact hfp
    · have : InputRing.slotOf b = 1 := Fin.ext (by omega)
      rw [this, h1]; exact hready.1 (by omega)
    · have : InputRing.slotOf b = 2 := Fin.ext (by omega)
      rw [this, h2]; exact hready.2.1 (by omega)
    · have : InputRing.slotOf b = 3 := Fin.ext (by omega)
      rw [this, h3]; exact hready.2.2 (by omega)
  have hmb := mbarClusterLoc_ptr hb hg (by rw [hpre.grid] at hcta ⊢; omega)
    (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
  refine ⟨addr, spec, rfl, ?_⟩
  exact Except.ok.inj (hm.symm.trans hmb)

private theorem loader_notTensor_all : ∀ s : Site,
    s.isLoad = false →
      (kernel.code[Ref.refPcs.loaderPc s]?).all (fun ins => !tensorOp ins.op) = true := by
  decide +kernel

/-- A loader site that is not a load runs an instruction that is not a tensor copy. -/
theorem code_tensorOp (s : Site) (hs : s.isLoad = false) {ins : Instr}
    (hc : kernel.code[s.pc]? = some ins) : tensorOp ins.op = false := by
  have h := loader_notTensor_all s hs
  change kernel.code[Ref.refPcs.loaderPc s]? = some ins at hc
  simpa [hc] using h

/-- A loader event fired at a site that is not a load is not a tensor issue. -/
theorem issuesTo_nonLoad {L : Launch} {g : Nat} {t : TState} {s : Site} {m : Loc} {e : Event}
    {ins : Instr} {o : Option TState} (hs : s.isLoad = false)
    (hc : kernel.code[s.pc]? = some ins) (hfire : Fires s.pc (eventTmpl Prod L g t ins.op) e o) :
    issuesTo m e = false :=
  issuesTo_notTensor (fires_notTensor (eventTmpl_notTensor (code_tensorOp s hs hc)) hfire)

/-- A tensor issue on slot `s`'s full barrier comes from a load of slot `s` that the loader still
has to issue. -/
theorem issue_pending {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {l : D} {e : Event} {t : TState} {ins : Instr} {o : Option TState}
    (hat : AtD L g l t) (hc : kernel.code[l.site.pc]? = some ins)
    (hfire : Fires l.site.pc (eventTmpl Prod L g t ins.op) e o) {s : Fin 4}
    (hk : issuesTo (fullOf L g s) e = true) : 1 ≤ remaining l s := by
  obtain ⟨site, m, n, q, cp, r, x⟩ := l
  by_cases hl : site.isLoad = false
  · rw [issuesTo_nonLoad hl hc hfire] at hk
    cases hk
  · have hl' : site.isLoad = true := by simpa using hl
    obtain ⟨b, j, rfl⟩ : ∃ b j, site = .load b j := by
      cases site <;> first | exact ⟨_, _, rfl⟩ | simp [Site.isLoad] at hl'
    cases o with
    | none =>
      rw [issuesTo_notTensor (fires_none_notTensor hfire)] at hk
      cases hk
    | some u =>
      obtain ⟨addr, spec, rfl, hmb⟩ := load_event hpre hg b j rfl hat hc hfire
      simp only [issuesTo_tensorIssue, hmb, fullOf, fullLoc_eq_iff, decide_eq_true_eq] at hk
      have hj := j.isLt
      simp only [remaining, hk]
      simp only [↓reduceIte]
      omega

end Loader

namespace Prologue

private theorem prologue_notTensor_all : ∀ s : Site,
    (kernel.code[Ref.refPcs.proPc s]?).all (fun ins => !tensorOp ins.op) = true := by
  decide +kernel

/-- No prologue instruction is a tensor copy. -/
theorem code_tensorOp (s : Site) {ins : Instr} (hc : kernel.code[s.pc]? = some ins) :
    tensorOp ins.op = false := by
  have h := prologue_notTensor_all s
  change kernel.code[Ref.refPcs.proPc s]? = some ins at hc
  simpa [hc] using h

end Prologue

end
end PTX.Kernels.Fp16Gemm8192.Proof
