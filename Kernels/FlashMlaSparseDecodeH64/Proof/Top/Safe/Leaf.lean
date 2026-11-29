-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Inputs
public import Lemmas.Flow.TcLdLen
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Score.LagQk
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.Order
public import Core.Tmem.TmemPairRelease
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Safe.Base
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.ASource
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.NcAlloc
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.GlobalCls
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.ReqOnce
import Lemmas.Kernel.Safety.Schedule
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Async
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TensorOrigin
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Grid
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.StaticAsyncRef
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Bar.Aligned
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TcAligned
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.StaticCode
import Lemmas.Protocol.NamedBarArrive
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Life.Use
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Life.Base
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Life.Loads
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Life.Commit
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Mbar.InitFirst
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Mem
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Global
import Lemmas.Kernel.Safety.Classes
import Lemmas.Protocol.NamedBarSources
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.Access
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.Alloc
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.Dealloc
import Lemmas.Kernel.Safety.TmemAlloc
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.AccSource
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.LdOrder
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.SourceDone
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Query.CpValue
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.LdExists

public section
-- Merged from NoAssumptionUb.lean
/-! # the assumptions' conditions: no assumption declares the execution unsafe

The safety class of Core's `Unsafe` this file owns (`a.ub`). Of the kernel's assumptions only
the read-only declaration of the `.nc` loads (`Assumptions.ncReadOnly`) has a condition: no
operation writes a byte an `.nc` load of the declared sites covers. The `.nc` loads read the
launch's length arrays, the sink and the index rows, whose bytes `Pre` places apart from the two
buffers the kernel writes (`nc_alloc`: `NcRead.apart`), and every write of the kernel to a global
byte is to one of those two buffers (`global_at`). Nothing is open. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **No write to an `.nc` read's byte**: the read-only declaration's condition fails. -/
theorem Safe.noNcWrite (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ Assumptions.ncReadOnly.ub L mem0 X := by
  rintro ⟨⟨g, k⟩, pc, a, bs, w, a', l, he, -, hc, hi, hc'⟩
  have hR := nc_alloc hp hX hFw hnu he rfl l hc
  have hs : l.space ≠ .shared := by rw [hR.space]; decide
  cases global_at hp hX hFw hnu hi hc' hs with
  | lse _ _ hl _ _ => exact hR.apart.2 hl
  | store _ _ _ _ _ _ _ _ hl => exact hR.apart.1 hl

/-- **the assumptions' conditions**: no assumption declares the execution unsafe. -/
theorem Safe.noAssumptionUb (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ ∃ a ∈ Assumptions.all, a.ub L mem0 X := by
  rintro ⟨a, ha, hu⟩
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact (show False from hu)
    | exact Safe.noNcWrite hp hX hFw hnu hu

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoRegister.lean
/-! # ERR-SETMAXNREG: setmaxnreg requests are legal

The safety class of Core's `Unsafe` this file owns (`SetMaxNReg.UnsafeAt`). Every thread makes
one request, its first (`request_first`), at its warpgroup's pc (`request_pc`): `dec`/`inc`
and the count are the instruction's there, the same for the lanes of a warpgroup
(`regCount`, `Frame.noSetMaxNReg_of_first`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-SETMAXNREG**: setmaxnreg requests are legal. -/
theorem Safe.noRegister (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ SetMaxNReg.UnsafeAt Assumptions.all L X :=
  Frame.noSetMaxNReg_of_first ⟨by rw [hp.block]; decide, by rw [hp.block]⟩
    (fun g => regCount (warp L g))
    (fun g k pc inc n inst he => request_value hp hX hFw hnu he)
    (fun g h hs => regCount_group hp hs)
    (fun ⟨g, k⟩ pc inc n inst he => request_first hp hX hFw hnu he)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTensor.lean
/-! # ERR-TENSOR-FILL-VALUE: tensor loads fill with a defined value

The safety class of Core's `Unsafe` this file owns (`TensorUnsafe`), proved by `Safe.noTensor`:
every tensor load reads through the query map or a cache map (`tensor_load_map`), each with the
zero fill of a format that has a zero (bf16, u32), so every written byte is a copied byte or a
byte of the zero. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- The fill and format of the kernel's load maps. -/
private theorem load_fill (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {i : EvId} {a : Nat}
    {s : TensorCopy.Spec} (h : X.TensorIssue i a s) :
    s.descriptor.fill = .zero ∧ (TensorCopy.zeroValue s.descriptor.format).isSome := by
  have hQ : ∀ y : Σ n, TensorDescriptor.Descriptor n,
      y = ⟨3, mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass⟩ →
      y.2.fill = .zero ∧ (TensorCopy.zeroValue y.2.format).isSome := by
    rintro y rfl
    exact ⟨rfl, rfl⟩
  have hK : ∀ y : Σ n, TensorDescriptor.Descriptor n, KvMap P y →
      (TensorMode.fourRows.transfer y.2).fill = .zero ∧
        (TensorCopy.zeroValue (TensorMode.fourRows.transfer y.2).format).isSome := by
    rintro y (rfl | ⟨-, rfl⟩) <;> exact ⟨rfl, rfl⟩
  rcases tensor_load_map hp hX hFw h with hq | ⟨d0, hd, hk⟩
  · exact hQ _ hq
  · rw [hd]
    exact hK _ hk

/-- **ERR-TENSOR-FILL-VALUE**: tensor loads fill with a defined value. -/
theorem Safe.noTensor (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ TensorUnsafe X := by
  rintro ⟨i, o, slot, content, ho, hw, hBad⟩
  obtain ⟨⟨address, pc, hi⟩, hok, _⟩ := hX.tensor i o ho
  obtain ⟨hFill, hFormat⟩ := load_fill hp hX hFw ⟨pc, hi⟩
  have he := hok.writes slot content hw
  unfold TensorCopy.source at he
  cases hLoc : o.spec.globalAddress slot with
  | none =>
    simp only [hLoc, hFill] at he
    subst content
    simp only [TensorCopy.Content.byte, Option.map_eq_none_iff] at hBad
    rw [hBad] at hFormat
    cases hFormat
  | some a =>
    rw [hLoc] at he
    obtain ⟨b, _, rfl⟩ := he
    cases hBad

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTensorAllocation.lean
/-! # ERR-TENSOR-LARGE-OOB: tensor accesses have their backing

The safety class of Core's `Unsafe` this file owns (`TensorAllocationUnsafe`). No tensor prefetch
is issued (`noTensorPrefetch`); a tensor load is a query load or a gather through a cache map
(`tensor_load_map`), a tensor store goes through the output map (`tensor_store_map`). A gather's
map is the main or the extra cache's, whose large class has its backing in `Pre`
(`kvBacking`, `extraKvBacking`).

The query loads and the output stores have their box origin (`tensor_load_origin`,
`tensor_store_origin`), which is inside the tensor (`tile_inBounds`), so they select no
out-of-bounds element. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-TENSOR-LARGE-OOB**: tensor accesses have their backing. -/
theorem Safe.noTensorAllocation (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ TensorAllocationUnsafe L mem0 X := by
  rintro ⟨⟨g, k⟩, ⟨a, s, hi, hBad⟩ | ⟨a, s, hi, hBad⟩ | ⟨a, s, hi, -⟩⟩
  · rcases tensor_load_map hp hX hFw hi with hq | ⟨d0, hd, hK⟩
    · obtain ⟨hrows, c, hc, hor⟩ := tensor_load_origin hp hX hFw hi hq
      have hlt := ctaid_lt hp g
      have hO := hBad.2.1
      rw [hrows] at hO
      exact tile_inBounds hq (x := 64 * c) (by omega) hlt.1 hlt.2 hor hO
    · obtain ⟨hc, -, hb⟩ := hBad
      have hcls : s.descriptor.allocationClass = d0.allocationClass := by rw [hd]; rfl
      have hbase : s.descriptor.base = d0.base := by rw [hd]; rfl
      have key : ∀ {n : Nat} {y : TensorDescriptor.Descriptor n},
          (⟨s.outer, d0⟩ : Σ n, TensorDescriptor.Descriptor n) = ⟨n, y⟩ →
          s.descriptor.allocationClass = y.allocationClass ∧ s.descriptor.base = y.base :=
        fun h => ⟨hcls.trans (congrArg (fun p : Σ n, TensorDescriptor.Descriptor n =>
          p.2.allocationClass) h), hbase.trans (congrArg (fun p : Σ n, TensorDescriptor.Descriptor n
            => p.2.base) h)⟩
      rcases hK with hK | ⟨hex, hK⟩
      · obtain ⟨h1, h2⟩ := key hK
        apply hb
        rw [h2]
        exact hp.kvBacking (h1.symm.trans hc)
      · obtain ⟨h1, h2⟩ := key hK
        apply hb
        rw [h2]
        exact hp.extraKvBacking hex (h1.symm.trans hc)
  · obtain ⟨hw, hrows, c, hc, -, hor⟩ := tensor_store_origin hp hX hFw hnu hi
    have hlt := ctaid_lt hp g
    have hO := hBad.2.1
    rw [hrows] at hO
    have hcol : [0, 64, 256, 320].getD c 0 ≤ 320 := by
      interval_cases c <;> simp
    exact tile_inBounds (tensor_store_map hp hX hFw hi) (x := 128 * MbarRow.warp L g +
      [0, 64, 256, 320].getD c 0) (by omega) hlt.1 hlt.2 hor hO
  · exact noTensorPrefetch hX hi

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoAligned.lean
/-! # ERR-ALIGNED: aligned collectives are warp-uniform

The safety class of Core's `Unsafe` this file owns (`AlignedMismatch`), by class: the code has no
cluster barrier (`noClusterEvent`) and no warp matrix instruction (`noMatrixEvent`); the
`setmaxnreg` class holds because every thread makes one request, its first (`request_first`), at
its warpgroup's pc (`request_pc`), and an `exit` follows it (`request_exit`); the barrier class
is the barrier rows' and ordinals' (`bar_pc`, `bar_unexited`); the warp-collective `tcgen05`
class is `tc_uniform` and `tc_unexited` (`Common/Export/TcAligned.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

private theorem req_kind {pc : Nat} {k : Kind} (h : SetMaxNReg.isRequest ⟨pc, k⟩ = true) :
    ∃ inc n inst, k = .setMaxReg inc n inst := by
  cases k <;> simp_all [SetMaxNReg.isRequest]

/-- The requests of the lanes of a warp are at one pc. -/
private theorem req_pc (hp : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {e f : EvId} {pe pf : Nat} {ke kf : Kind}
    (hw : SameWarp L e.1 f.1) (he : X.get e = some ⟨pe, ke⟩) (hf : X.get f = some ⟨pf, kf⟩)
    (hme : SetMaxNReg.isRequest ⟨pe, ke⟩ = true) (hmf : SetMaxNReg.isRequest ⟨pf, kf⟩ = true) :
    pe = pf := by
  obtain ⟨inc, n, inst, rfl⟩ := req_kind hme
  obtain ⟨inc', n', inst', rfl⟩ := req_kind hmf
  have h1 := request_pc hp hX hFw hnu he
  have h2 := request_pc hp hX hFw hnu hf
  have hwe := warp_of_sameWarp hp hw
  omega

/-- **ERR-ALIGNED**: aligned collectives are warp-uniform. -/
theorem Safe.noAligned (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ AlignedMismatch L kernel X := by
  rintro ⟨c, hc⟩
  cases c with
  | tc =>
    rcases hc with hc | hc
    · obtain ⟨e, f, k, pc, pc', ke, kf, hw, ⟨⟨ev, he1, hev⟩, hk⟩, ⟨⟨fv, hf1, hfv⟩, hk'⟩, he, hf,
        hne⟩ := (AlignedClass.divergent_tc_iff L).mp hc
      rw [he] at he1
      rw [hf] at hf1
      cases he1
      cases hf1
      obtain ⟨hpc, hst⟩ := tc_uniform hp hX hFw hnu hw he hf hev hfv hk hk'
      exact hne.elim (fun h => h hpc) (fun h => h (hst ke kf rfl rfl))
    · obtain ⟨e, f, k, hw, ⟨⟨ev, he, hev⟩, hk⟩, ⟨⟨pcx, hxe⟩, hle⟩⟩ :=
        (AlignedClass.exited_tc_iff L).mp hc
      exact tc_unexited hp hX hFw hnu hw he hev hk hxe hle
  | bar =>
    have hB := hIn.bar hp X hX hFw
    have hO := hIn.barOrd hp X hX hFw
    rcases hc with hc | hc
    · obtain ⟨g, h, i, j, id, id', cnt, cnt', md, md', pc, pc', hw, he, hf, hk, ha, hne⟩ :=
        (AlignedClass.divergent_bar_iff L).mp hc
      exact hne (bar_pc hp hB hO hw he hf rfl rfl hk ha)
    · obtain ⟨e, f, k, hs, ⟨ev, he, hm⟩, rfl, hx⟩ := (AlignedClass.exited_bar_iff L).mp hc
      exact bar_unexited hp hX hFw hB hO hs he hm hx
  | cluster =>
    have hno : ∀ e ev, X.get e = some ev → isCluster ev = false := by
      intro e ⟨pc, k⟩ he
      cases k <;> try rfl
      rename_i op
      exact (noClusterEvent hX he).elim
    rcases hc with ⟨e, f, pe, pf, ke, kf, -, he, -, hme, -⟩ | ⟨e, f, ev, -, he, hme, -⟩
    · rw [AlignedClass.member, hno _ _ he] at hme; cases hme
    · have hme' : isCluster ev = true := hme
      rw [hno _ _ he] at hme'; cases hme'
  | matrix =>
    rcases hc with ⟨e, f, pe, pf, ke, kf, -, he, -, hme, -⟩ | ⟨e, f, ev, -, he, hme, -⟩
    · rw [AlignedClass.member, noMatrixEvent hX he] at hme; cases hme
    · have hme' : isMatrix ev = true := hme
      rw [noMatrixEvent hX he] at hme'; cases hme'
  | setMaxReg =>
    rcases hc with ⟨e, f, pe, pf, ke, kf, hw, he, hf, hme, hmf, -, -, hne⟩ |
      ⟨e, f, ev, -, he, hme, -, ⟨pc, hx⟩, hle⟩
    · have h1 := req_pc hp hX hFw hnu hw he hf hme hmf
      exact hne.elim (fun h => h h1) (fun h => h rfl)
    · obtain ⟨pe, ke⟩ := ev
      obtain ⟨inc, n, inst, rfl⟩ := req_kind hme
      have h0 := request_first hp hX hFw hnu he
      have h1 := request_exit hp hX hFw hnu hx
      have h2 : ((X.tr f.1).take f.2).countP SetMaxNReg.isRequest ≤
          (X.tr f.1).countP SetMaxNReg.isRequest := (List.take_sublist _ _).countP_le
      have h4 : (X.tr f.1).countP SetMaxNReg.isRequest ≤
          ((X.tr e.1).take e.2).countP SetMaxNReg.isRequest := hle
      omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoBarMismatch.lean
/-! # ERR-BARRIER-MISMATCH: the lanes of a warp agree at each barrier

The safety class of Core's `Unsafe` this file owns (`BarMismatch`), proved from the named-barrier
rows and the barrier ordinals (inputs `bar`, `barOrd` of `Top.Inputs`): two lanes of one warp at
their `k`-th barrier event name one barrier with one count (`bar_same`), and no barrier event is a
`bar.arrive` (`bar_sync`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-BARRIER-MISMATCH**: the lanes of a warp agree on the barrier, count and form. -/
theorem Safe.noBarMismatch (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ BarMismatch L X := by
  have hR := hIn.bar hp X hX hFw
  rintro (⟨g, h, i, j, id, id', cnt, cnt', pc, pc', hw, hi, hj, hk, hne⟩ |
    ⟨g, h, i, j, id, id', cnt, cnt', md', pc, pc', hw, hi, hj, -, -⟩)
  · have hs := bar_same hp hR (hIn.barOrd hp X hX hFw) hw hi hj rfl rfl hk
    simp only [Kind.bar.injEq] at hs
    obtain ⟨rfl, rfl, -⟩ := hs
    simp at hne
  · obtain ⟨⟨hg, -⟩, -⟩ := hw
    cases bar_sync hR hg hi

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoCtaBar.lean
/-! # ERR-CTA-BARRIER: no CTA barrier arrival faults

The safety class of Core's `Unsafe` this file owns (`CtaBarFault`), by the library's
`NamedBar.no_duplicate_arrival`: the arrivals of one CTA on one barrier pass one count (`bar_cnt`:
the count is the barrier's, `barCnt`), and no arrival is a `bar.arrive` (`bar_sync`), so no
generation is left open by one; both from the named-barrier rows (input `bar` of `Top.Inputs`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-CTA-BARRIER**: no CTA barrier arrival faults. -/
theorem Safe.noCtaBar (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ CtaBarFault L X := by
  have hR := hIn.bar hp X hX hFw
  refine NamedBar.no_duplicate_arrival hX
    (fun ⟨g, k⟩ ⟨h, j⟩ id cnt cnt' pc pc' m m' _ he hf => ?_)
    (fun ⟨g, k⟩ key pc cnt j ev _ he _ _ _ => ?_)
  · rw [bar_cnt hR (Frame.lt_of_get hX he) he, bar_cnt hR (Frame.lt_of_get hX hf) hf]
  · cases bar_sync hR (Frame.lt_of_get hX he) he

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoSharedLifetime.lean
/-! # ERR-SHARED-LIFETIME: shared memory outlives its asynchronous uses

The safety class of Core's `Unsafe` this file owns (`SharedLifetimeUnsafe`), by
`Life.no_sharedLifetime` (`Protocol/Life/Use.lean`): every use of shared memory is of the issuing
lane's CTA (`Life.life_own`), a thread's instruction precedes its lane's exit, and an asynchronous
use finishes before an exit of its exited CTA when its operation does:

* a tensor store's source reads (`Life.life_store`: the assumption `storeDrain`);
* an MMA or copy (`Life.life_mma`: the last `svDone` commit, which warpgroup 0's poll at pc 1184
  observes);
* a tensor load's arrival (`Life.life_loads`: a gather's by the dequant lanes' polls of `rawReady`,
  a query load's by the MMA lane's poll of `qTma`);
* a commit's arrival (`Life.life_commit`: the query copy's and the QK commits' by the polls of the
  exited CTA's lanes, the PV commits' by warpgroup 0's poll at pc 1184 and, for an earlier block,
  by the assumption `commitOrder`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-SHARED-LIFETIME**: shared memory outlives its asynchronous uses. -/
theorem Safe.noSharedLifetime (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ SharedLifetimeUnsafe L kernel Assumptions.all X :=
  Life.no_sharedLifetime hp hX hFw (hIn.mbar hp X hX hFw)
    (Life.life_loads hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
      (hIn.bar0 hp X hX hFw) (hIn.raw hp X hX hFw))
    (Life.life_mma hp hX hFw (hIn.bar hp X hX hFw) (hIn.mbar hp X hX hFw)
      (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw))
    (Life.life_commit hp hX hFw (hIn.bar hp X hX hFw) (hIn.mbar hp X hX hFw)
      (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw))
    (Life.life_store hp hX hFw hnu)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoUnalloc.lean
/-! # ERR-UNALLOCATED: every access is to allocated memory

The safety class of Core's `Unsafe` this file owns (`Unalloc`). `Safe.noUnalloc` proves it from
the shared window (`Pre.sharedAllocated`) and the launch's inputs:

* a thread's shared access is a shared read or write of its CTA between the shared base and the
  first mbarrier (`mem_noMbar`); its global access is the LSE store, inside the LSE output
  (`thread_global`, `Pre.lseAllocated`);
* an asynchronous stage's shared byte is a byte of its issuer's CTA below the first mbarrier
  (`async_below`); its global byte is an in-bounds byte of a tensor map, an input or an allocated
  output (`async_global`);
* an mbarrier operand is a family's object of the issuer's CTA (`mbar_use`, `use_cta`), whose 8
  bytes lie below `sharedBytes` (`MbarFam.off_range`);
* a non-coherent read is a length load, the sink's load or an index pair's load of its role,
  whose bytes `Pre` allocates (`nc_alloc`), the idle code's two length loads among them
  (`wg1_ncAlloc`). Nothing is open. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- A byte of a launched CTA's shared window is allocated. -/
private theorem sh_alloc (hp : Pre P L mem0) {c : Nat} (hc : c < L.grid) {l : Loc}
    (hs : l.space = .shared) (hcta : l.cta = c) (hlo : L.sharedBase ≤ l.addr)
    (hhi : l.addr < L.sharedBase + sharedBytes) : mem0 l ≠ none := by
  have h := hp.sharedAllocated c hc (l.addr - L.sharedBase) (by omega)
  obtain ⟨s, c', x⟩ := l
  simp only at hs hcta hlo hhi
  subst hs hcta
  rw [← hp.sharedBase, show L.sharedBase + (x - L.sharedBase) = x by omega] at h
  exact h

/-- A thread's shared byte is allocated (`access_place`). -/
private theorem thread_shared (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {g k : Nat}
    {a : Acc} {w : Bool} {l : Loc} (hI : X.Access (g, k) a w) (hc : a.Covers l)
    (hs : l.space = .shared) : mem0 l ≠ none := by
  obtain ⟨hcs, hcc, hlo, hhi⟩ := hc
  rcases access_place hp hX hFw hI with hgl | ⟨-, hc', hb, hb'⟩
  · rw [hs, hgl] at hcs
    cases hcs
  · obtain ⟨ev, hget, -⟩ := Frame.intent_issuer (show X.Intent (.thread (g, k)) a w from hI)
    refine sh_alloc hp (NamedBar.cta_lt (Frame.lt_of_get hX (g := g) (k := k) hget)) hs
      (hcc.trans hc') (by omega) ?_
    simp only [sharedBytes, Region.lo] at hb' ⊢
    omega

/-- **ERR-UNALLOCATED**: every access is to allocated memory. -/
theorem Safe.noUnalloc (hp : Pre P L mem0) (hIn : Inputs P L mem0)
    {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ Unalloc mem0 X := by
  rintro (⟨r, a, l, ht, hc, hn⟩ | ⟨e, o, l, hu, hc, hn⟩)
  · rcases ht with ⟨w, hi⟩ | ⟨i, bs, -, hr⟩
    swap
    · obtain ⟨pc, he⟩ := hr
      exact (nc_alloc hp hX hFw hnu he rfl l hc).alloc hn
    by_cases hs : l.space = .shared
    swap
    · cases r with
      | thread e =>
        obtain ⟨g, k⟩ := e
        exact thread_global hp hX hFw hi hc hs hn
      | async i p =>
        obtain ⟨g, k⟩ := i
        exact async_global hp hX hFw hi hc hs hn
    cases r with
    | thread e =>
      obtain ⟨g, k⟩ := e
      exact thread_shared hp hX hFw hi hc hs hn
    | async i p =>
      obtain ⟨g, k⟩ := i
      obtain ⟨h1, h2, h3⟩ := async_below hp hX hFw hi hc hs
      have h3' : l.addr < L.sharedBase + sharedBytes := by
        simp only [sharedBytes, Region.lo] at h3 ⊢; omega
      refine sh_alloc hp (NamedBar.cta_lt ?_) hs h1 h2 h3' hn
      obtain ⟨ev, he, -⟩ := Frame.intent_issuer hi
      exact Frame.lt_of_get hX (g := g) (k := k) he
  · obtain ⟨ev, he, hm⟩ := Frame.usesMbar_mbarOf hu
    obtain ⟨g, k⟩ := e
    have hg := Frame.lt_of_get hX he
    obtain ⟨f, rfl⟩ := use_cta (mbar_use (hIn.mbar hp X hX hFw) hg he hm)
    have hoff := MbarFam.off_range f
    obtain ⟨hs, hcc, hlo, hhi⟩ := hc
    simp only [MbarRow.loc, mbarLoc] at hs hcc hlo hhi
    exact sh_alloc hp (NamedBar.cta_lt hg) hs hcc (by omega)
      (by simp only [sharedBytes]; omega) hn

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTmemAccess.lean
/-! # ERR-TMEM-ACCESS: Tensor Memory accesses are allocated and in the warp's lanes

The safety class of Core's `Unsafe` this file owns (`Tmem.Pair.AccessUnsafe`), by
`Tmem.AccessCp.no_access_unsafe_cp` (`Lemmas/Tmem/AccessCp.lean`) for the allocating warp 0:

* `Tmem1Facts L X 0`: the `cta_group::1` facts of warp 0 (`Safe.tmemOne`);
* `AccessInfoCp`: every access is a launched thread's MMA, copy, load or store of a cell of its
  CTA below column 512, and no shift is issued (`TmRace.access_info`,
  `Protocol/TmemRace/Access.lean`, from the Tensor Memory rows);
* the allocation by lane 0 of warp 0 (pc 91) happens before every access (through `bar.sync 0`
  at pc 97: `TmRace.alloc_before`, `Protocol/TmemRace/Alloc.lean`);
* the deallocation's orders (`TmRace.dealloc_ldst`, `TmRace.dealloc_async`,
  `Protocol/TmemRace/Dealloc.lean`): every load and store is waited for before the deallocation
  (pc 1840, after barrier 12), and every MMA and copy is done (by the commit that warpgroup 0's
  poll of `svDone` at pc 1184 observes) before it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-TMEM-ACCESS**: Tensor Memory accesses are allocated and in the warp's lanes. -/
theorem Safe.noTmemAccess (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ Tmem.Pair.AccessUnsafe L X :=
  Tmem.AccessCp.no_access_unsafe_cp hX (Safe.tmemOne hp hIn hX hFw)
    (TmRace.access_info hp hX (tmem_rows hp hX hFw))
    ⟨fun hop => TmRace.alloc_before hp hX hFw (hIn.bar0 hp X hX hFw) hop,
      fun hd hc => TmRace.dealloc_ldst hp hX hFw (hIn.bar hp X hX hFw) hd hc⟩
    (TmRace.dealloc_async hp hX hFw (hIn.bar hp X hX hFw) (hIn.mbar hp X hX hFw)
      (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTmemReads.lean
/-! # ERR-TMEM-RACE (MMA reads): MMA reads are ordered with writes

The safety class of Core's `Unsafe` this file owns (`TcMma.ReadsUnsafe`), proved from the
PV/rescale order of the writes class (`Safe.pvStore`) and nothing else (`TmRace.reads_safe`):
an accumulator read is a write of the same MMA, ordered as the writes are; an A read of QK MMA
`k` reads only copy `k`'s cells, written before it in the MMA lane's program order (the
pipelined copy→A-read pair); the kernel fires no shift. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-TMEM-RACE (MMA reads)**: MMA reads are ordered with writes. -/
theorem Safe.noTmemReads (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ TcMma.ReadsUnsafe L X := fun hu =>
  hu (TmRace.reads_safe hp hX hFw (tmem_rows hp hX hFw) (mmaOne hp hX hFw)
    (Safe.pvStore hp hIn hX hFw))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTmemRelease.lean
/-! # ERR-TMEM-NOT-RELEASED: Tensor Memory is released

The safety class of Core's `Unsafe` this file owns (`Tmem.Pair.ReleaseUnsafe`), by the library's
`cta_group::1` protocol (`Frame.tmem1_safe`) from the facts of warp 0 (`Safe.tmemOne`): once
every lane has exited, warp 0 has made its three operations, and the deallocation of its
allocation leaves the allocator empty. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-TMEM-NOT-RELEASED**: Tensor Memory is released. -/
theorem Safe.noTmemRelease (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ Tmem.Pair.ReleaseUnsafe L X :=
  (Frame.tmem1_safe hX (Safe.tmemOne hp hIn hX hFw)).2

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTmemSource.lean
/-! # ERR-TMEM-READ-SOURCE: Tensor Memory reads have a source

The safety class of Core's `Unsafe` this file owns (`TcMma.SourceUnsafe`). It has no open part of
its own: the word a source left exists once the completed MMAs have their results
(`TmRace.ld_wrote`, `TmRace.acc_wrote`), which `Safe.completed` proves (`ERR-TC-MMA`); the A reads'
words are `cp_defined`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-TMEM-READ-SOURCE**: Tensor Memory reads have a source. -/
theorem Safe.noTmemSource (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ TcMma.SourceUnsafe L Assumptions.all X := by
  unfold TcMma.SourceUnsafe
  rw [not_not, TcMma.sourceSafe_iff]
  have hT := tmem_rows hp hX hFw
  have hG : SyncGuarded L kernel X := Safe.guarded hp hIn hX hFw
  have hCV := Safe.completed hp hIn hR hX hFw hnu
  have hCp : TmRace.CpDefined X := cp_defined hp hX hFw (hIn.mbar hp X hX hFw)
    (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw)
  have hO : MmaOne L X := mmaOne hp hX hFw
  have hmd : Tmem.AccessCp.AsyncDoneDealloc L X :=
    TmRace.dealloc_async hp hX hFw (hIn.bar hp X hX hFw) (hIn.mbar hp X hX hFw)
    (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw)
  refine ⟨fun e j cell hc => ?_, fun i cell hd hc => ?_, fun i cell hd ha => ?_⟩
  · obtain ⟨a, vals, sh, hld, hj, hcell⟩ := hc
    obtain ⟨source, hs⟩ := TmRace.ld_source hp hX hFw (hIn.mbar hp X hX hFw)
      (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw)
      (hIn.bar hp X hX hFw) (Safe.pvStore hp hIn hX hFw) hG (Safe.tmemOne hp hIn hX hFw)
      ⟨a, vals, sh, hld, hj, hcell⟩
      (TmRace.ld_write hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
        (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw) hld hj hcell)
    obtain ⟨value, hv⟩ := TmRace.ld_wrote hX hCV hCp hld hs
    exact ⟨source, value, hs, hv⟩
  · obtain ⟨source, hs⟩ := TmRace.acc_source hp hX hFw hT hO
      (Safe.pvStore hp hIn hX hFw) hG (Safe.tmemOne hp hIn hX hFw) hmd hc
    obtain ⟨value, hv⟩ := TmRace.acc_wrote hp hX hT hO hG hCV hCp hd hc hs
    exact ⟨source, value, hs, hv⟩
  · exact TmRace.a_source hp hX hFw hT hO
      (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw)
      (Safe.tmemOne hp hIn hX hFw) hmd
      hCp ha

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end
