-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.MmaResults
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.W0Epi
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.PvAElem
public import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Inputs
public import Lemmas.Tmem.Tmem1Protocol
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Score.LagQk
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.Order
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.UbBefore
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Tmem
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.StaticChecks
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Export.Foot
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.Issue
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.Writers
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Shared.AllocRead
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Tmem
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
import Lemmas.Kernel.Safety.TmemAlloc
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.PvStore
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Mbar.StartInit
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Mbar.InitFirst
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.StaticCommit
import Lemmas.Kernel.Safety.Object
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Mem
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Async
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.MmaElem
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.PvAProof
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.DqValid
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Rescale
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Guarded
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.Dealloc

@[expose] public section
-- Merged from NoTmemInstruction.lean
/-! # ERR-TC-MMA: MMA and copy instances are valid

The safety class of Core's `Unsafe` this file owns (`TcMma.InstructionUnsafe`).
`Safe.W0TraceValid` is the validity of warpgroup 0's trace, proved by `Safe.w0TraceValid`;
`Safe.completed` (`Top/Safe/Completed.lean`) proves the completed MMAs' values from it, and
`Safe.noTmemInstruction` proves the class from those. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The validity of warpgroup 0's trace**, proved by `Safe.w0TraceValid` (the joint
induction `Safe.w0Joint`). -/
structure Safe.W0TraceValid (P : Params) (L : Launch) (mem0 : Mem0) : Prop where
  /-- The words of warpgroup 0's loop are valid (`W0Trace`, `Iface/W0Epi.lean`): the rescale
  stores' words (`w0_rescale_step`) are then numbers when the accumulator words they scale are. -/
  w0Trace : ∀ X, Consistent L kernel Assumptions.all mem0 X → Follow P L X → ¬ HasUb X →
    ∀ g, MbarRow.warp L g < 4 → W0Trace P X g

/-- **Every MMA issue passes its checks**: an MMA event is the MMA warp's (`TmRace.mma_on`) and
its row states its descriptors. -/
theorem Safe.issueShape (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue i d s acc mask) : TcMma.IssueShape L i d s mask := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := hi
  obtain ⟨-, ⟨⟨-, hlo, hhi⟩, -⟩, -⟩ := TmRace.mma_on hX (tmem_rows hp hX hFw) he
  exact mma_issueShape hp hX hFw he ⟨hlo, hhi⟩

/-- **Every copy issue passes its checks.** -/
theorem Safe.copySafe (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {i : EvId} {c : TcCopy.Spec} (hi : X.CpIssue i c) : TcMma.CopySafe c := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := hi
  have hg := Frame.lt_of_get hX he
  rcases TmRace.tc_role (tmem_rows hp hX hFw) hg he rfl with ⟨-, hW⟩ | ⟨⟨-, hlo, hhi⟩, hM⟩ |
    ⟨_, _, _, hc'⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
  · exact mma_cpSafe hp hX hFw he ⟨hlo, hhi⟩
  · cases hc'

/-- **ERR-TC-MMA**: MMA and copy instances are valid. -/
theorem Safe.noTmemInstruction (hp : Pre P L mem0) {X : Execution}
    (hCV : ∀ i d s acc mask, X.MmaIssue i d s acc mask →
      TcMma.CompletedValues L Assumptions.all X i)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ TcMma.InstructionUnsafe L Assumptions.all X :=
  fun hU => hU ⟨fun _ _ _ _ _ hi => ⟨Safe.issueShape hp hX hFw hi,
    hCV _ _ _ _ _ hi⟩, fun _ _ hi => Safe.copySafe hp hX hFw hi,
    collectorSafe_mma hX⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTmemResource.lean
/-! # ERR-TMEM-RESOURCE: Tensor Memory allocations are valid

The safety class of Core's `Unsafe` this file owns (`Tmem.Pair.ResourceUnsafe`), by the library's
`cta_group::1` protocol (`Frame.tmem1_safe`, `Lemmas/Tmem/Tmem1Protocol.lean`): warp 0 of each
CTA makes every paired Tensor Memory operation, in group 1, its `n`-th of shape `n` (allocation
of 512 columns, relinquishment, deallocation of 512), the deallocation frees column 0, and a lane
of warp 0 exits after its three (`Safe.tmemOne`). Which operations there are and where is the
rows' (`tmem_res`); the counts and the deallocation's request are the roles' exports
(`startup_tmemShape` through `tmemOps_warp0`, `wg0_deallocOps`, `wg0_exitOps`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The `cta_group::1` facts of warp 0**, from the rows and the inputs. -/
theorem Safe.tmemOne (hp : Pre P L mem0) (_hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    Tmem.One.Tmem1Facts L X 0 := by
  have hR := tmem_rows hp hX hFw
  refine { toTmem1Ops := tmemOps_warp0 hp hX hFw, dealloc := ?_, exit := ?_ }
  · intro g k pc grp dst a n hg he
    obtain ⟨rfl, ⟨-, -, h | h⟩ | ⟨hA, -⟩⟩ := tmem_res hR hg he rfl
    · cases h
    · cases h
    · obtain ⟨-, h, -⟩ := wg0_deallocOps hp hX hFw he hA rfl
      cases h
      rfl
  · intro g k pc hg hgw he
    exact wg0_exitOps hp hX hFw he ((warp0_iff hp).2 hgw)

/-- **ERR-TMEM-RESOURCE**: Tensor Memory allocations are valid. -/
theorem Safe.noTmemResource (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ Tmem.Pair.ResourceUnsafe L X :=
  (Frame.tmem1_safe hX (Safe.tmemOne hp hIn hX hFw)).1

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTmemWrites.lean
/-! # ERR-TMEM-RACE (two writes): Tensor Memory writes are ordered

The safety class of Core's `Unsafe` this file owns (`TcMma.WritesUnsafe`). By column class
(`TmRace.writes_safe`, `Protocol/TmemRace/Order.lean`): QK and PV MMAs of one D column are the
one MMA lane's, pipelined in program order; each copy fires once; warpgroup 0's stores of one
lane are one thread's, pipelined. What is still open (`Safe.NoTmemWrites.Rest`) is the
cross-role order of a PV MMA and a rescale store of warpgroup 0 in columns `[0, 256)`
(`TmRace.PvStoreOrder`), which `Top/Safe/NoTmemReads.lean` uses too. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The PV/rescale order** of a followed execution, from the shared inputs. -/
theorem Safe.pvStore (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    TmRace.PvStoreOrder L X :=
  TmRace.pvStore_order hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
    (hIn.bar0 hp X hX hFw) (tmem_rows hp hX hFw)

/-- **ERR-TMEM-RACE (two writes)**: Tensor Memory writes are ordered. -/
theorem Safe.noTmemWrites (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ TcMma.WritesUnsafe L X := fun hu =>
  hu (TmRace.writes_safe hp hX hFw (tmem_rows hp hX hFw) (mmaOne hp hX hFw)
    (Safe.pvStore hp hIn hX hFw))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoUninit.lean
/-! # ERR-MBAR-UNINITIALIZED: every mbarrier operand is initialized and published

The safety class of Core's `Unsafe` this file owns (`MbarUninit`), proved from the mbarrier
channel's startup side (`Protocol/Mbar/`) and the inputs `mbar`, `init`, `bar0` of `Top.Inputs`
(`Safe.init_pub`, also used by `Safe.noTma`).

An event `(h, k)` that names the object `l` and does not initialize it is a use of `h`'s role row
(`mbar_use`), so `l` is the object of a family `f` of `h`'s CTA (`use_cta`), and it follows a
barrier-0 event of `h` (`use_after_bar0`). The CTA has a winner `g` of the pc-31 election that
reaches barrier 0 (`InitRows.winner`), which initializes `f`'s object of the CTA before its
barrier-0 event (`won_inits`); barrier 0 publishes that initialization to `(h, k)` in base
causality order (`bar0_pub`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **An mbarrier use is published**: an event that names the object `l` and does not
initialize it has an initialization of `l` (the CTA winner's, before its barrier 0) that happens
before it. -/
theorem Safe.init_pub (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {h k : Nat}
    {ev : Event} {l : Loc} (hget : X.get (h, k) = some ev) (hm : Frame.MbarOf ev l)
    (hni : ∀ n, ev.kind ≠ .mbInit l n) :
    ∃ c f i, l = mbarLoc L c f ∧ X.MbInit i l f.count ∧ baseCausality L X i (h, k) := by
  have hh := Frame.lt_of_get hX hget
  obtain ⟨f, rfl⟩ := use_cta (mbar_use (hIn.mbar hp X hX hFw) hh hget hm)
  have hpos := use_after_bar0 hp hX hFw hget hm hni
  have hlen : k < (X.tr h).length :=
    (List.getElem?_eq_some_iff.mp (show (X.tr h)[k]? = some ev from hget)).1
  obtain ⟨g, j, kb, mk, inst, pcb, cnt, mode, hcg, hj, hb, h0j, h0b⟩ :=
    (hIn.initRows hp X hX hFw).winner hh (.inl hlen) hpos
  obtain ⟨i, hikb, pc, hgi⟩ := won_inits hp hX hFw hj rfl hb h0j h0b f
  rw [hcg] at hgi
  exact ⟨_, f, (g, i), rfl, ⟨pc, hgi⟩, bar0_pub hp hX hFw (hIn.bar0 hp X hX hFw)
    ⟨Frame.lt_of_get hX hgi, hh, hcg⟩ (bar0_none hikb h0b) hlen hpos⟩

/-- **ERR-MBAR-UNINITIALIZED**: every mbarrier operand is initialized and published. -/
theorem Safe.noUninit (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ MbarUninit L X := by
  rintro ⟨⟨h, k⟩, l, hu, hni, hbad⟩
  obtain ⟨⟨pce, kd⟩, hget, hm⟩ := Frame.usesMbar_mbarOf hu
  obtain ⟨-, f, i, -, hi, hc⟩ := Safe.init_pub hp hIn hX hFw hget hm
    fun n hn => hni n ⟨pce, hn ▸ hget⟩
  exact hbad ⟨i, f.count, hi, .inl hc⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTma.lean
/-! # ERR-OBJECT-LIFETIME: the mbarriers' lifetimes, faults and bytes

The safety class of Core's `Unsafe` this file owns (`TmaUnsafe`), by the library's skeleton for a
kernel without linear copies (`Frame.noTmaUnsafe_of_noCopy`):

* no invalidation (`no_inval`, from the mbarrier rows);
* an object with a record is a family's object of a CTA (`record_issuer`, `use_cta`) and is
  initialized first (`initFirst`);
* the one initialization of an object is published to the issue of each other record
  (`Safe.init_pub`, the CTA winner's initialization before barrier 0, which is the object's one
  initialization by `init_unique`);
* no bulk copy (`noCopy`, a static scan), so no `cp.async` group overlap and no masked range;
* the other records' fault freedom (`Inputs.faults`, from the rings' gates);
* the footprints' disjointness from the objects: a thread's access (`Safe.threadBytes`,
  `mem_noMbar`) and an asynchronous stage's (`Safe.asyncBytes`, `async_below`) end below the
  first mbarrier. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- An initialized mbarrier is a shared object at or above `Region.mbars.lo` of the workspace
(one of the families', `mbar_use`). -/
private theorem mbInit_loc (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {i : EvId} {l : Loc}
    {c : Nat} (hM : X.MbInit i l c) :
    l.space = .shared ∧ L.sharedBase + Region.mbars.lo ≤ l.addr := by
  obtain ⟨pci, hgi⟩ := hM
  have hmo : Frame.MbarOf ⟨pci, .mbInit l c⟩ l := by simp [Frame.MbarOf]
  obtain ⟨f, rfl⟩ := use_cta (mbar_use (hIn.mbar hp X hX hFw) (Frame.lt_of_get hX hgi) hgi hmo)
  have hoff := (MbarFam.off_range f).1
  simp only [MbarRow.loc, mbarLoc, Region.lo]
  exact ⟨trivial, by omega⟩

/-- **No access of a thread covers a byte of an initialized mbarrier**: the mbarrier is at or
above `Region.mbars.lo` of the workspace (`mbInit_loc`), and every memory access of a launched
lane is global, or shared and ending below the mbarriers (`access_place`). -/
theorem Safe.threadBytes (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {e : EvId} {a : Acc}
    {w : Bool} {i : EvId} {l : Loc} {c : Nat} {b : Loc} (hI : X.Access e a w)
    (hM : X.MbInit i l c) (hc : a.Covers b) : ¬ Acc.Covers { loc := l, size := 8 } b := by
  obtain ⟨hls, hla⟩ := mbInit_loc hp hIn hX hFw hM
  obtain ⟨g, k⟩ := e
  rintro ⟨hs, -, hlo, -⟩
  have hs' : b.space = l.space := hs
  have hlo' : l.addr ≤ b.addr := hlo
  obtain ⟨hbs, -, -, hhi⟩ := hc
  rcases access_place hp hX hFw hI with hg | ⟨-, -, -, hb⟩
  · rw [hs', hls, hg] at hbs
    cases hbs
  · omega

/-- **No asynchronous stage covers a byte of an initialized mbarrier**: the mbarrier is at or
above `Region.mbars.lo` (`mbInit_loc`), and every shared byte an asynchronous stage accesses is
below it (`async_below`). -/
theorem Safe.asyncBytes (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {i : EvId}
    {p : AsyncCopy.Part} {a : Acc} {w : Bool} {j : EvId} {l : Loc} {c : Nat} {b : Loc}
    (hI : X.Intent (.async i p) a w) (hM : X.MbInit j l c) (hc : a.Covers b) :
    ¬ Acc.Covers { loc := l, size := 8 } b := by
  obtain ⟨hls, hla⟩ := mbInit_loc hp hIn hX hFw hM
  rintro ⟨hs, -, hlo, -⟩
  have hs' : b.space = .shared := (show b.space = l.space from hs).trans hls
  have hlo' : l.addr ≤ b.addr := hlo
  obtain ⟨g, k⟩ := i
  obtain ⟨-, -, hb⟩ := async_below hp hX hFw hI hc hs'
  omega

/-- **ERR-OBJECT-LIFETIME**: no mbarrier fault, every record inside its object's lifetime, no
access of an object's bytes, no linear copy fault. -/
theorem Safe.noTma (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ TmaUnsafe L mem0 X := by
  have hR := hIn.mbar hp X hX hFw
  have hI := hIn.initRows hp X hX hFw
  have hloc : ∀ {l r}, r ∈ X.objects l → ∃ c f, l = mbarLoc L c f := by
    intro l r hr
    obtain ⟨ev, hget, hm, -⟩ := record_issuer hX hr
    generalize r.id.issuer = u at hget
    obtain ⟨h, k⟩ := u
    obtain ⟨f, hl⟩ := use_cta (mbar_use hR (Frame.lt_of_get hX hget) hget hm)
    exact ⟨_, f, hl⟩
  refine Frame.noTmaUnsafe_of_noCopy hX (no_inval hX hR) (fun l hne => ?_)
    (fun l e c he s hs hn => ?_) (fun l r hr hn => ?_)
    (fun e a w i l c b hI hM hc => ?_)
    (fun _ _ h => noCopy hX h)
  · obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨c, f, rfl⟩ := hloc hr
    exact ⟨_, initFirst hp hX hFw hR hI (hIn.bar0 hp X hX hFw) c f⟩
  · obtain ⟨c, f, rfl⟩ := hloc hs
    obtain ⟨ev, hget, hm, hii⟩ := record_issuer hX hs
    generalize s.id.issuer = u at hget ⊢
    obtain ⟨h, k⟩ := u
    have hni : ∀ n, ev.kind ≠ .mbInit (mbarLoc L c f) n := fun n hk => by
      obtain ⟨n', hn'⟩ := hii ⟨n, hk⟩
      exact hn n' hn'
    obtain ⟨_, _, i, -, ⟨pci, hi⟩, hc⟩ := Safe.init_pub hp hIn hX hFw hget hm hni
    obtain ⟨pce, he⟩ := he
    obtain ⟨rfl, -⟩ := init_unique hp hX hFw hR hI hi he
    exact .inl hc
  · obtain ⟨c, f, rfl⟩ := hloc hr
    exact hIn.faults hp X hX hFw c f r hr
  · cases e with
    | thread e => exact Safe.threadBytes hp hIn hX hFw hI hM hc
    | async i' p => exact Safe.asyncBytes hp hIn hX hFw hI hM hc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

@[expose] public section
-- Merged from TmEnv.lean
/-! # The facts the values of the Tensor Memory words are built on

`Safe.TmEnv`: the facts every proof about the values of the MMA lane's results and of the words a
lane loads takes (the mbarrier records do not fault, the allocation outlives the MMAs, the
dequantized tiles are valid, the operand elements decode, the rescale stores' words are numbers);
`Safe.tmEnv` proves them from the inputs and the validity of warpgroup 0's trace. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The mbarrier records do not fault**, so the Tensor Core order is acyclic. -/
theorem Safe.guarded (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    SyncGuarded L kernel X :=
  guardedOfNoObjectFault hX fun l r hr => by
    cases hf : r.fault with
    | none => rfl
    | some f => exact absurd (.inl ⟨l, r, hr, by simp [hf]⟩) (Safe.noTma hp hIn hX hFw)

/-- **The facts of the values that need no validity of warpgroup 0's words**: the allocation
outlives the MMAs and the dequantized tiles are valid. -/
structure Safe.TmBase (L : Launch) (X : Execution) : Prop where
  hmd : Tmem.AccessCp.AsyncDoneDealloc L X
  hv : ∀ h k, NoUbBefore X h k → DqValid X h k

/-- **The base facts of the values hold.** -/
theorem Safe.tmBase (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) : Safe.TmBase L X :=
  ⟨TmRace.dealloc_async hp hX hFw (hIn.bar hp X hX hFw) (hIn.mbar hp X hX hFw)
    (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw),
   fun h k => dq_valid hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
    (hIn.bar0 hp X hX hFw) (hIn.raw hp X hX hFw) (noUbInner hX) (hIn.coord hp X hX hFw) h k⟩

/-- **The facts of the values**: the allocation outlives the MMAs, the dequantized tiles are valid,
the operand elements of every done MMA decode, the rescale stores' words are numbers. -/
structure Safe.TmEnv (L : Launch) (X : Execution) : Prop where
  hmd : Tmem.AccessCp.AsyncDoneDealloc L X
  hv : ∀ h k, NoUbBefore X h k → DqValid X h k
  hE : MmaElements X
  hS : RescaleStep L X

/-- **The facts of the values hold.** -/
theorem Safe.tmEnv (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    Safe.TmEnv L X := by
  have hb := Safe.tmBase hp hIn hX hFw
  exact ⟨hb.hmd, hb.hv,
    TmRace.mma_elements hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
      (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw) hb.hv
      (fun _ _ _ _ _ hi => Safe.issueShape hp hX hFw hi) (tmem_rows hp hX hFw)
      (mmaOne hp hX hFw) (Safe.tmemOne hp hIn hX hFw) hb.hmd
      (TmRace.pv_a_elements hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
        (hIn.bar0 hp X hX hFw) (hIn.bar hp X hX hFw)
        (fun _ _ _ _ _ hi => Safe.issueShape hp hX hFw hi) (tmem_rows hp hX hFw)
        (hR.w0Trace X hX hFw hnu)),
    w0_rescale_step hp hX hFw (hR.w0Trace X hX hFw hnu)⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QkElem.lean
/-! # The operand elements of the QK MMAs need no validity of warpgroup 0's words

The A elements of a QK MMA are the query tile's, the B elements the dequantized tiles': neither
reads a word warpgroup 0 stores. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The operand elements of the QK MMAs decode.** -/
theorem Safe.qkElements (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    QkElements X := by
  have hb := Safe.tmBase hp hIn hX hFw
  intro g i pc s acc mask he
  refine TmRace.mma_elem_at hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
    (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw) hb.hv
    (fun _ _ _ _ _ hi => Safe.issueShape hp hX hFw hi) (tmem_rows hp hX hFw)
    (mmaOne hp hX hFw) (Safe.tmemOne hp hIn hX hFw) hb.hmd (g, i) ?_
  intro d s' acc' mask' ops row col cell hi _ _ _ hd256
  obtain ⟨pc', he'⟩ := hi
  rw [he] at he'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from Completed.lean
/-! # The values of the completed MMAs

Every completed MMA's unmasked result is defined (`TcMma.CompletedValues`): by induction along the
the tcgen05 order (`TmRace.completed_values`), from the finiteness of the operand elements and
the validity of warpgroup 0's trace, which makes its rescale stores' words numbers
(`Safe.W0TraceValid`). The class's other checks and the sources of
the reads are proved in `NoTmemInstruction.lean` and `NoTmemSource.lean`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **Every completed MMA has its result**: the unmasked cells of a done MMA have a value. -/
theorem Safe.completed (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ∀ i d s acc mask, X.MmaIssue i d s acc mask →
      TcMma.CompletedValues L Assumptions.all X i := by
  intro i d s acc mask hi
  have env := Safe.tmEnv hp hIn hR hX hFw hnu
  exact TmRace.completed_values hp hX hFw (tmem_rows hp hX hFw) (mmaOne hp hX hFw)
    (Safe.pvStore hp hIn hX hFw) (Safe.guarded hp hIn hX hFw) (Safe.tmemOne hp hIn hX hFw) env.hmd
    (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw)
    (hIn.dequant hp X hX hFw) (hIn.bar hp X hX hFw) env.hE env.hS hi

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end
