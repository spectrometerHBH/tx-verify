-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.LoaderArrivals
public import Kernels.Fp16Gemm8192.Proof.Ref.LoaderEvents
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.LoaderV5
import Kernels.Fp16Gemm8192.Proof.Cert.Shard1
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderDiscipline
import Kernels.Fp16Gemm8192.Proof.Support.Cluster
import Lemmas.V5.NotEvent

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
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- Whether an instruction issues a tensor load. -/
@[expose]
def tensorOp (op : Op) : Bool :=
  decide (opEventClass op = .tensorIssue)

theorem notTensor_of_tensorOp {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState} (hop : tensorOp op = false)
    (hf : Fires pc (eventTmpl A L g t op) e o) : ∀ a sp, e.kind ≠ .tensorIssue a sp := by
  intro a sp hk
  have hc := fires_eventClass hf
  rw [hk] at hc
  cases hcls : opEventClass op <;> simp [tensorOp, hcls, EventInClass] at hc hop

theorem issuesTo_notTensor {m : Loc} {e : Event}
    (h : ∀ a sp, e.kind ≠ .tensorIssue a sp) : issuesTo m e = false := by
  unfold issuesTo
  split
  · rename_i hk
    exact (h _ _ hk).elim
  · rfl

theorem fires_none_notTensor {pc : Nat} {m : Tmpl} {e : Event} (hf : Fires pc m e none) :
    ∀ a sp, e.kind ≠ .tensorIssue a sp := by
  intro a sp hk
  rcases fires_none_ends hf with ⟨f, h⟩ | h <;> rw [hk] at h <;> cases h

theorem issues_snoc (m : Loc) (es : List Event) (e : Event) :
    (es ++ [e]).countP (issuesTo m) = es.countP (issuesTo m) +
      if issuesTo m e then 1 else 0 := by
  simp only [List.countP_append, List.countP_singleton]

private theorem tensorLoadCopy_box {L : Launch} {g : Nat} {t : TState} {ca grp : Bool}
    {dst mb : Nat} {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode} {a : Nat}
    {s : TensorCopy.Spec} (h : tensorLoadCopy L g t ca grp dst off map cs mb moff lm = .ok (a, s)) :
    sharedEffAddr L g t ca dst off = .ok s.sharedBase ∧ s.clusterAddress = ca ∧
      s.group = (if grp then .two else .one) := by
  unfold tensorLoadCopy at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  rcases hm : tensorMap L g t map cs lm with f | ⟨a', outer, d⟩ <;> rw [hm] at h
  · cases h
  rcases hd : sharedEffAddr L g t ca dst off with f | dl <;> simp only [hd] at h
  · cases h
  repeat' (split at h <;> (try (cases h; done)))
  all_goals (cases h; refine ⟨rfl, rfl, ?_⟩; try simp_all)

theorem fires_cpTensor_box {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {grp : Bool} {dst mb : Nat} {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode}
    {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.cpTensor true grp dst off map cs mb moff none lm)) e
      (some u)) :
    ∃ a s, e = ⟨pc, .tensorIssue a s⟩ ∧ tensorMapAddress L g t map = .ok a ∧
      (∃ d, L.tensorMaps a = some ⟨s.outer, d⟩ ∧ s.descriptor = lm.transfer d) ∧
      (s.rows = none ↔ lm = .tile) ∧
      sharedEffAddr L g t true dst off = .ok s.sharedBase ∧ s.clusterAddress = true ∧
      s.group = (if grp then .two else .one) := by
  have hf' : Fires pc (tensorTmpl L g t (.cpTensor true grp dst off map cs mb moff none lm)) e
      (some u) := hf
  rcases tensorTmpl_cpTensor_unicast (L := L) (g := g) (t := t) (ca := true) (grp := grp)
    (dst := dst) (mb := mb) (off := off) (moff := moff) (map := map) (cs := cs) (lm := lm) with
    ⟨f, ht⟩ | ⟨a, s, ht⟩
  · rw [ht] at hf'
    cases hf'.2
  · rw [ht] at hf'
    obtain ⟨rfl, -⟩ := hf'
    have hcopy := (tensorTmpl_unicast_issue ht).1
    obtain ⟨hma, -, d, hd, -, hdesc, hrows⟩ := tensorLoadCopy_ok hcopy
    exact ⟨a, s, rfl, hma, ⟨d, hd, hdesc⟩, hrows, tensorLoadCopy_box hcopy⟩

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
  change Fires _ (tensorTmpl L g t (.cpTensor true true dst 0 map cs
    (arriveBase b) 0 none .tile)) e (some u) at hf
  rcases tensorTmpl_cpTensor_unicast (L := L) (g := g) (t := t) (ca := true) (grp := true)
    (dst := dst) (off := 0) (map := map) (cs := cs) (mb := arriveBase b) (moff := 0)
    (lm := .tile) with ⟨f, ht⟩ | ⟨addr, spec, ht⟩
  · rw [ht] at hf
    cases hf.2
  rw [ht] at hf
  obtain ⟨rfl, -⟩ := hf
  have hm := (tensorLoadCopy_ok (tensorTmpl_unicast_issue ht).1).2.1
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
  issuesTo_notTensor (notTensor_of_tensorOp (code_tensorOp s hs hc) hfire)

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
