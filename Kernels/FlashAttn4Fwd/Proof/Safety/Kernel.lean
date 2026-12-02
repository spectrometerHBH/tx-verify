-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Spec
public import Lemmas.V5.Frame
public import Lemmas.V5.Domain.WarpUniform
public import Lemmas.Hw.CtaBarrier.CtaBarrierExecution
public import Lemmas.Exec.Execution.ShapeExecution
public import Lemmas.Kernel.ExitChain
public import Lemmas.Kernel.Goals
public import Lemmas.Protocol.FirstPublished
public import Lemmas.Protocol.NamedBarWarp
public import Lemmas.Protocol.ObjectSource
public import Lemmas.Protocol.PairTmaRing.Hyp
public import Lemmas.Protocol.Region
public import Lemmas.Protocol.RegionOrderExcept
public import Lemmas.Hw.Step.BulkWaitReady
public import Lemmas.Hw.Step.ExitLast
public import Lemmas.Hw.Tcgen05.TcProgramOrder
public import Lemmas.Hw.TensorStore.TensorStore
public import Lemmas.Hw.Tmem.PairProtocol

public section

/-! # The undefined-behaviour branch of `Unsafe`

Undefined behaviour fires only after the thread's machine stopped (`TcFacts.ub_stop`), so after
a first stop (`Frame.first_stop_any`), which is the thread's exit or comes after a read the
machine does not follow (`TcFacts.stop_cause`, `BadRead`). An exit is the thread's last event
(`Execution.exit_last`), so no undefined-behaviour event follows it. The value protocols exclude
each such read:

* every `tcgen05.ld` returns single-precision floats (`LoadFloats`): each loaded register's
  source is an MMA result, an f32 value (the loads' sources, `Score.s_readSource` and
  `OAcc.o_readSource`, with the sources' values);
* every correction `ld.shared` returns the bytes of a canonical single-precision word
  (`StatsFloats`, `F32Read`): it reads a statistics word, whose last write is a softmax thread's
  store of such a word (`StatsBaseCausality.stats_ordered`, the read of the last write);
* every broadcast shuffle returns the thread's own source value (`ShflUniform`): every shuffle
  of the kernel is a `shfl.sync.idx` from lane 0 of a value all lanes of the warp hold
  (DEP-WARP-SHUFFLE);
* warp 12's read of its base word returns the bytes of the 32-bit 0 (`BaseZero`): lane 0's store
  of the allocated column, 0 (`TmemAlloc.read_zero`, from `TmemAlloc.BaseRead`); they rebuild to
  that word. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Every Tensor Memory load returns single-precision floats. -/
@[expose] def LoadFloats (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc a : Nat} {vals : List Value}, g < L.threads →
    X.get (g, k) = some ⟨pc, .tc (.ld a vals .s32x32b)⟩ → F32s vals

/-- Every `ld.shared` of a correction thread returns the bytes of a canonical single-precision
word. -/
@[expose] def StatsFloats (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}, g < L.threads → 8 ≤ warpOf L g →
    warpOf L g < 12 → X.get (g, k) = some ⟨pc, .rd a bs⟩ → ∃ x, F32Read bs x

/-- Every shuffle returns the thread's own source value. -/
@[expose] def ShflUniform (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc b c : Nat} {md : ShflMode} {a recv : Value} {ok : Bool}, g < L.threads →
    X.get (g, k) = some ⟨pc, .shfl md a b c recv ok⟩ → recv = a

/-- Every read of a CTA's base word by its warp 12 returns the bytes of the 32-bit 0. -/
@[expose] def BaseZero (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}, g < L.threads →
    X.get (g, k) = some ⟨pc, .rd a bs⟩ → a.loc = baseLoc L (ctaOf L g) → a.size = 4 →
    warpOf L g = 12 → bs = (b32 0).toBytes.map some

/-- **No read is one a machine does not follow**, given the protocols' values. -/
theorem not_badRead (hbz : BaseZero L X) (hlf : LoadFloats L X) (hsf : StatsFloats L X)
    (hsh : ShflUniform L X) {g j : Nat} (hg : g < L.threads) :
    ¬ BadRead L X g j := by
  rintro (⟨pc, a, vals, he, hn⟩ | ⟨pc, a, bs, he, h8, h12, hn⟩ |
    ⟨pc, a, bs, he, hw, hloc, hsz, hn⟩ | ⟨pc, md, a, b, c, recv, ok, he, hn⟩)
  · exact hn (hlf hg he)
  · exact hn (hsf hg h8 h12 he)
  · rw [hbz hg he hloc hsz hw] at hn
    exact absurd (hn _ (V5.Core.rebuild_b32 0)) (by simp [b32, Value.regBits])
  · exact hn (hsh hg he)

/-- **No event is undefined behaviour**, given the protocols' values. -/
theorem no_ub (hX : Consistent L kernel asms mem0 X) (ht : TcFacts L X) (hbz : BaseZero L X)
    (hlf : LoadFloats L X) (hsf : StatsFloats L X) (hsh : ShflUniform L X) : ¬ HasUb X := by
  rintro ⟨⟨g, k⟩, pc, f, he⟩
  have hg : g < L.threads := Frame.lt_of_get hX he
  obtain ⟨i, d, hik, hσ, hn⟩ := Frame.first_stop_any (ht.ub_stop hg he)
  rcases ht.stop_cause hg hσ hn with ⟨pcx, hx⟩ | ⟨j, -, hbad⟩
  · have hlast := Execution.exit_last hX hg hx
    have hk : k < (X.tr g).length := by
      by_contra hc
      have he' : (X.tr g)[k]? = some ⟨pc, .ub f⟩ := he
      rw [List.getElem?_eq_none (by omega)] at he'
      cases he'
    omega
  · exact not_badRead hbz hlf hsf hsh hg hbad

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety

/-! # Memory allocation, races, mixed-size conflicts, and tensor-store safety -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof AsyncCopy PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### Regions -/

/-- A byte of a CTA's Tensor Memory base word. -/
@[expose] def InBase (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 328 ≤ l.addr ∧ l.addr < L.sharedBase + 332

/-- A byte of a CTA's two Q stages. -/
@[expose] def InQRing (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 68608 ≤ l.addr ∧ l.addr < L.sharedBase + 134144

/-- A byte of a CTA's six KV slots. -/
@[expose] def InKvRing (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 134144 ≤ l.addr ∧ l.addr < L.sharedBase + sharedBytes

/-- A byte of one of a CTA's accessed shared regions. -/
@[expose] def InRegions (L : Launch) (l : Loc) : Prop :=
  InBase L l ∨ InStatsArea L l ∨ InStaging L l ∨ InQRing L l ∨ InKvRing L l

/-- A byte of the contiguous `(b, rows, h, 128)` f16 tensor at `base`. -/
@[expose] def InTensor (P : Params) (base rows : Nat) (l : Loc) : Prop :=
  l.space = .global ∧ l.cta = 0 ∧ base ≤ l.addr ∧ l.addr < base + tensorBytes P rows

/-- **Shared placement**: every shared byte an access touches is in a region of a launched
CTA. -/
@[expose] def SharedPlaced (L : Launch) (X : Execution) : Prop :=
  ∀ e a l, X.MemTouches e a → a.Covers l → l.space = .shared → l.cta < L.grid ∧ InRegions L l

/-- **Global placement**: every byte outside shared memory that an access touches is a global byte
in one of the four tensors. -/
@[expose] def GlobalPlaced (P : Params) (X : Execution) : Prop :=
  ∀ e a l, X.MemTouches e a → a.Covers l → l.space ≠ .shared →
    InTensor P P.qBase P.sq l ∨ InTensor P P.kBase P.sk l ∨ InTensor P P.vBase P.sk l ∨
      InTensor P P.oBase P.sq l

/-- **Global writes**: every byte outside shared memory that a write covers is a global byte in
O. -/
@[expose] def GlobalWrites (P : Params) (X : Execution) : Prop :=
  ∀ e a l, X.Intent e a true → a.Covers l → l.space ≠ .shared → InTensor P P.oBase P.sq l

/-! ### Allocation -/

/-- Every byte of a tensor is a byte of one of its elements. -/
theorem tensor_element {base rows : Nat} {l : Loc} (h : InTensor P base rows l) :
    ∃ batch < P.b, ∃ head < P.h, ∃ row < rows, ∃ d < 128, ∃ byte < 2,
      (elementLoc P base rows batch head row d).at byte = l := by
  obtain ⟨hs, hc, hlo, hhi⟩ := h
  unfold tensorBytes at hhi
  have hob : l.addr - base < P.b * rows * P.h * 128 * 2 := by
    have : 256 * P.b * P.h * rows = P.b * rows * P.h * 128 * 2 := by ring
    omega
  have hh : 0 < P.h := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hob
  have hr : 0 < rows := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hob
  set u := (l.addr - base) / 2 with hu
  set v := u / 128 with hv
  set w := v / P.h with hw
  have hu' : u < P.b * rows * P.h * 128 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hob
  have hv' : v < P.b * rows * P.h := (Nat.div_lt_iff_lt_mul (by decide)).mpr hu'
  have hw' : w < P.b * rows := (Nat.div_lt_iff_lt_mul hh).mpr hv'
  refine ⟨w / rows, (Nat.div_lt_iff_lt_mul hr).mpr hw', v % P.h, Nat.mod_lt _ hh, w % rows,
    Nat.mod_lt _ hr, u % 128, Nat.mod_lt _ (by decide), (l.addr - base) % 2,
    Nat.mod_lt _ (by decide), ?_⟩
  have e1 : w / rows * rows + w % rows = w := Nat.div_add_mod' w rows
  have e2 : w * P.h + v % P.h = v := Nat.div_add_mod' v P.h
  have e3 : v * 128 + u % 128 = u := Nat.div_add_mod' u 128
  have e4 : 2 * u + (l.addr - base) % 2 = l.addr - base := Nat.div_add_mod _ 2
  obtain ⟨sp, cta, addr⟩ := l
  simp only at hs hc hlo e4 ⊢
  subst hs hc
  simp only [elementLoc, Loc.at, Loc.mk.injEq, true_and]
  rw [e1, e2, e3]
  omega

/-- A byte of an input tensor holds its element's byte at launch. -/
theorem input_allocated (hpre : Pre P L mem0) {l : Loc}
    (h : InTensor P P.qBase P.sq l ∨ InTensor P P.kBase P.sk l ∨ InTensor P P.vBase P.sk l) :
    mem0 l ≠ none := by
  rcases h with h | h | h
  · obtain ⟨b, hb, hd, hhd, r, hr, d, hd', y, hy, rfl⟩ := tensor_element h
    simp [hpre.inputQ b hb hd hhd r hr d hd' y hy]
  · obtain ⟨b, hb, hd, hhd, r, hr, d, hd', y, hy, rfl⟩ := tensor_element h
    simp [hpre.inputK b hb hd hhd r hr d hd' y hy]
  · obtain ⟨b, hb, hd, hhd, r, hr, d, hd', y, hy, rfl⟩ := tensor_element h
    simp [hpre.inputV b hb hd hhd r hr d hd' y hy]

/-- A byte of the output tensor is allocated. -/
theorem output_allocated (hpre : Pre P L mem0) {l : Loc} (h : InTensor P P.oBase P.sq l) :
    mem0 l ≠ none := by
  obtain ⟨hs, hc, hlo, hhi⟩ := h
  have hh := hpre.outputAllocated (l.addr - P.oBase) (by omega)
  obtain ⟨sp, cta, addr⟩ := l
  simp only at hs hc hlo hhi
  subst hs hc
  rwa [show P.oBase + (addr - P.oBase) = addr by omega] at hh

/-- A byte of a region of a launched CTA is allocated. -/
theorem region_allocated (hpre : Pre P L mem0) {l : Loc} (hc : l.cta < L.grid)
    (h : InRegions L l) : mem0 l ≠ none := by
  have hw : l.space = .shared ∧ L.sharedBase ≤ l.addr ∧ l.addr < L.sharedBase + sharedBytes := by
    unfold InRegions InBase InStatsArea InStaging InQRing InKvRing at h
    unfold sharedBytes at *
    rcases h with h | h | h | h | h <;> exact ⟨h.1, by omega, by omega⟩
  have hh := hpre.sharedAllocated l.cta hc (l.addr - L.sharedBase) (by omega)
  obtain ⟨sp, cta, addr⟩ := l
  obtain ⟨hs, hlo, -⟩ := hw
  simp only at hs hlo hh
  subst hs
  rwa [show L.sharedBase + (addr - L.sharedBase) = addr by omega] at hh

/-- **Every touched byte is allocated**, given that the eight bytes of every named mbarrier are
(`Tma.mbar_allocated`). -/
theorem no_unalloc (hpre : Pre P L mem0) (hsh : SharedPlaced L X) (hgl : GlobalPlaced P X)
    (hmb : ∀ e m l, X.UsesMbar e m → Acc.Covers { loc := m, size := 8 } l → mem0 l ≠ none) :
    ¬ Unalloc mem0 X := by
  rintro (⟨e, a, l, ht, hc, hn⟩ | ⟨e, m, l, hu, hc, hn⟩)
  swap
  · exact hmb e m l hu hc hn
  by_cases hsp : l.space = .shared
  · obtain ⟨hcta, hr⟩ := hsh e a l ht hc hsp
    exact region_allocated hpre hcta hr hn
  · rcases hgl e a l ht hc hsp with h | h | h | h
    · exact input_allocated hpre (.inl h) hn
    · exact input_allocated hpre (.inr (.inl h)) hn
    · exact input_allocated hpre (.inr (.inr h)) hn
    · exact output_allocated hpre h hn

/-! ### Order -/

/-- **The shared bytes are ordered**, region by region. -/
theorem shared_ordered (hsh : SharedPlaced L X) (hb : ConflictsOrdered L X (InBase L))
    (hs : ConflictsOrdered L X (InStatsArea L)) (ho : ConflictsOrdered L X (InStaging L))
    (hq : ConflictsOrdered L X (InQRing L)) (hkv : ConflictsOrdered L X (InKvRing L)) :
    ConflictsOrdered L X fun l => l.space = .shared := by
  intro e f a b l hc ha hb' hsp
  obtain ⟨-, we, -, he, -⟩ := id hc
  rcases (hsh e a l (.inl ⟨we, he⟩) ha hsp).2 with h | h | h | h | h
  · exact hb e f a b l hc ha hb' h
  · exact hs e f a b l hc ha hb' h
  · exact ho e f a b l hc ha hb' h
  · exact hq e f a b l hc ha hb' h
  · exact hkv e f a b l hc ha hb' h

/-- **The bytes outside shared memory are ordered**, but for the identical-value write pairs: a
conflict has a writer, whose bytes are in O. -/
theorem global_ordered (hw : GlobalWrites P X)
    (ho : ConflictsOrderedExcept L X (InTensor P P.oBase P.sq)) :
    ConflictsOrderedExcept L X (fun l => l.space ≠ .shared) := by
  intro e f a b l hc ha hb hsp hE
  obtain ⟨-, we, wf, he, hf, hwr, -⟩ := id hc
  refine ho e f a b l hc ha hb ?_ hE
  rcases hwr with rfl | rfl
  · exact hw e a l he ha hsp
  · exact hw f b l hf hb hsp

variable (hsh : SharedPlaced L X) (hb : ConflictsOrdered L X (InBase L))
    (hs : ConflictsOrdered L X (InStatsArea L)) (ho : ConflictsOrdered L X (InStaging L))
    (hq : ConflictsOrdered L X (InQRing L)) (hkv : ConflictsOrdered L X (InKvRing L))
    (hw : GlobalWrites P X)
include hsh hb hs ho hq hkv hw

/-- **Every byte is ordered**, but for the identical-value write pairs. -/
theorem conflicts_ordered (hout : ConflictsOrderedExcept L X (InTensor P P.oBase P.sq)) :
    ConflictsOrderedExcept L X (fun _ => True) :=
  ((shared_ordered hsh hb hs ho hq hkv).except.or (global_ordered hw hout)).mono fun l _ =>
    Classical.em (l.space = .shared)

/-- **The bytes outside O are ordered**: the shared bytes region by region, and a global byte
outside O has no writer. -/
theorem outside_ordered :
    ConflictsOrdered L X fun l => ¬ InTensor P P.oBase P.sq l := by
  intro e f a b l hc ha hb' hl
  by_cases hsp : l.space = .shared
  · exact shared_ordered hsh hb hs ho hq hkv e f a b l hc ha hb' hsp
  · obtain ⟨-, we, wf, he, hf, hwr, -⟩ := hc
    rcases hwr with rfl | rfl
    · exact (hl (hw e a l he ha hsp)).elim
    · exact (hl (hw f b l hf hb' hsp)).elim

/-- **No race.** -/
theorem no_race (hout : ConflictsOrderedExcept L X (InTensor P P.oBase P.sq)) :
    ¬ Race L X :=
  (conflicts_ordered hsh hb hs ho hq hkv hw hout).no_race

/-- **No mixed-size conflict.** -/
theorem no_mixed (hout : ConflictsOrderedExcept L X (InTensor P P.oBase P.sq)) :
    ¬ Mixed L X :=
  (conflicts_ordered hsh hb hs ho hq hkv hw hout).no_mixed

end

section

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Every tensor store's box starts at an aligned coordinate. -/
@[expose] def StoreBoxes (X : Execution) : Prop :=
  ∀ i addr s, X.TensorStoreIssue i addr s → TensorDescriptor.BoxAligned s.descriptor s.origin

/-- The kernel's tensor stores are not reductions. -/
theorem no_reduce (hX : Consistent L kernel asms mem0 X) (ht : OutputFacts L X) :
    ∀ i addr s, X.TensorStoreIssue i addr s → s.reduce = none := by
  rintro ⟨g, k⟩ addr s ⟨pc, he⟩
  obtain ⟨-, st, -, hsrc⟩ := ht.store_tma (event_thread_lt hX he) he
  exact hsrc.1

/-- **No tensor store is unsafe**: the kernel's tensor stores are not reductions, and it has no
linear copy. -/
theorem no_tensorStoreUnsafe (hX : Consistent L kernel asms mem0 X) (ht : OutputFacts L X)
    (htm : TmemFacts L X) : ¬ TensorStoreUnsafe asms X := by
  rintro (⟨i, o, red, x, y, hio, hred, -⟩ | h)
  · obtain ⟨⟨addr, hi⟩, -⟩ := hX.store i o hio
    rw [no_reduce hX ht i addr o.spec hi] at hred
    cases hred
  · exact TensorStore.not_copyReduceNoRule_of_none (fun _ _ ⟨_, he⟩ => (htm.no_bulk he).elim) h

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety

/-! # The source, assumption, register and CLC branches of `Unsafe`

* The kernel's `tcgen05` instructions use one CTA group (`tc_group_uniform`, a fact of the
  program text).
* None of the kernel's assumptions declares an execution undefined (`no_assumption_ub`).
* No register request is unsafe (`no_reg_unsafe`). Every thread makes one request, the
  `setmaxnreg` of its warpgroup (`regOf`: warpgroups 0 and 1 raise to 176, warpgroup 2 lowers
  to 88, warpgroup 3 to 72) at its warp's site (`regPc`), before any other request and before
  its exit (`RegFacts`). So no request has a previous count, every request is of a whole
  warpgroup inside the block, a warpgroup's requests agree on direction and count, and no thread
  of the warpgroup exits before them. The lanes of a warp request at one site; the warps of a
  warpgroup need not (warpgroup 3's four warps, MMA, store, loader and idle, use four sites;
  EXT-BAR-PARTICIPANTS).
* The kernel makes no CLC request (`TmemFacts.no_clc`), so no CLC branch applies
  (`no_clcUnsafe`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The kernel's `tcgen05` instructions agree on their CTA group. -/
theorem tc_group_uniform : kernel.TcGroupUniform := kernel_groupUniform

/-! ### Assumptions -/

/-- **The kernel's assumptions declare no execution undefined.** -/
theorem no_assumption_ub : ¬ ∃ a ∈ asms, a.ub L mem0 X := by
  rintro ⟨a, ha, hu⟩
  simp only [asms, Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact (show False from hu)

/-! ### Register requests -/

/-- The register request of warp `w`'s warpgroup: direction (`true`: increase) and count. -/
@[expose] def regOf (w : Nat) : Bool × Nat :=
  if w < 8 then (true, 176) else if w < 12 then (false, 88) else (false, 72)

/-- The site of warp `w`'s register request: one per warp role. Warpgroup 3's four warps (MMA,
store, loader, idle) each make theirs at their own instruction. -/
@[expose] def regPc (w : Nat) : Nat :=
  if w < 8 then Ref.Sites.setMaxReg_4 else if w < 12 then Ref.Sites.setMaxReg_5
  else if w = 12 then Ref.Sites.setMaxReg_2 else if w = 13 then Ref.Sites.setMaxReg_3
  else if w = 14 then Ref.Sites.setMaxReg_1 else Ref.Sites.setMaxReg_0

/-- The thread layer's facts for the register requests. -/
structure RegFacts (L : Launch) (X : Execution) : Prop where
  /-- A thread's register request is its first, at its warp's site, with its warpgroup's
  direction and count. -/
  request : ∀ {g k pc n inst : Nat} {inc : Bool}, g < L.threads →
    SetMaxNReg.Request X (g, k) pc inc n inst →
      SetMaxNReg.ordinal X (g, k) = 0 ∧ pc = regPc (warpOf L g) ∧
        (inc, n) = regOf (warpOf L g)
  /-- A thread exits after its request. -/
  exit : ∀ {g k pc : Nat}, g < L.threads → X.get (g, k) = some ⟨pc, .exit⟩ →
    1 ≤ SetMaxNReg.ordinal X (g, k)

/-- A request with no request before it has no previous count. -/
theorem prior_none {e : EvId} (h : SetMaxNReg.ordinal X e = 0) : SetMaxNReg.prior X e = none := by
  unfold SetMaxNReg.prior
  unfold SetMaxNReg.ordinal at h
  generalize (X.tr e.1).take e.2 = l at h ⊢
  induction l with
  | nil => rfl
  | cons ev l ih =>
    rw [List.countP_cons] at h
    have hl : l.countP SetMaxNReg.isRequest = 0 := by split at h <;> omega
    have hev : SetMaxNReg.isRequest ev = false := by
      cases hq : SetMaxNReg.isRequest ev
      · rfl
      · simp [hq] at h
    rw [List.foldl_cons]
    obtain ⟨pc, k⟩ := ev
    cases k
    case setMaxReg => simp [SetMaxNReg.isRequest] at hev
    all_goals exact ih hl

/-- **No register request is unsafe.** -/
theorem no_reg_unsafe (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RegFacts L X) : ¬ SetMaxNReg.Unsafe L X := by
  rintro ⟨⟨g, k⟩, pc, inc, n, inst, hreq, hu⟩
  have hg : g < L.threads := event_thread_lt hX hreq
  obtain ⟨hord, hpc, hrq⟩ := hr.request hg hreq
  have hblock := hpre.block
  rcases hu with ⟨m, hm, -⟩ | hgrp | ⟨f, pc', inc', n', inst', hsg, hreq', hof, hne⟩ | ⟨hpos, -⟩
  · rw [prior_none hord] at hm
    cases hm
  · rw [hblock] at hgrp
    omega
  · obtain ⟨-, hpc', hrq'⟩ := hr.request (event_thread_lt hX hreq') hreq'
    obtain ⟨-, hwg⟩ := hsg
    have hwl := warpOf_lt hpre g
    have hwl' := warpOf_lt hpre f.1
    have hgrp : warpOf L g / 4 = warpOf L f.1 / 4 := by
      unfold warpOf
      rw [hblock] at hwg ⊢
      omega
    have hw : regOf (warpOf L g) = regOf (warpOf L f.1) := by
      unfold regOf
      have h8 : warpOf L g < 8 ↔ warpOf L f.1 < 8 := by omega
      have h12 : warpOf L g < 12 ↔ warpOf L f.1 < 12 := by omega
      simp only [h8, h12]
    rw [← hrq, ← hrq', Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rcases hne with hne | hne <;> exact hne rfl
  · omega

/-! ### Cluster launch control -/

/-- **No CLC branch applies**: the kernel makes no CLC request. -/
theorem no_clcUnsafe (ht : TmemFacts L X) : ¬ ClcUnsafe L X := by
  rintro ⟨i, s, tg, -, -, -, ⟨pc, he⟩, -⟩
  exact ht.no_clc he

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety

/-! # `BarMismatch` and the `barrier{.cta}` aligned clauses, from the statistics facts

The two clauses of `BarMismatch`:

1. Two lanes of a warp at one barrier ordinal make the same event (`StatsFacts.bar_warp`).
2. `BarArriveMismatch`: again the lanes of a warp make the same event
   (`NamedBar.WarpBars.not_barArriveMismatch`).

The `barrier{.cta}` clauses of `AlignedMismatch`: lanes of a warp at one barrier ordinal make the
same event, so they do not diverge (`no_barDivergent`), and no barrier is a whole-CTA aligned
barrier, since every `bar` names its thread count (`no_barExited`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof NamedBar PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **No barrier mismatch.** -/
theorem no_barMismatch (ht : StatsFacts L X) : ¬ BarMismatch L X := by
  rintro (⟨g, h, i, j, id, id', count, count', pc, pc', hs, hgi, hhj, hord, hne⟩ | h)
  · have heq := ht.bar_warp.same_event hs (fun _ h => h) hgi hhj (by simp [Execution.isBar])
      (by simp [Execution.isBar]) hord
    simp only [Event.mk.injEq, Kind.bar.injEq] at heq
    obtain ⟨rfl, rfl, rfl, -⟩ := heq
    simp at hne
  · exact ht.bar_warp.not_barArriveMismatch h

/-- **No two lanes of a warp diverge at a `barrier{.cta}`**: at one barrier ordinal they make
the same event, at the same position. -/
theorem no_barDivergent (ht : StatsFacts L X) : ¬ AlignedClass.bar.Divergent L kernel X := by
  rw [AlignedClass.divergent_bar_iff]
  rintro ⟨g, h, i, j, id, id', count, count', mode, mode', pc, pc', hs, hgi, hhj, hord, -, hne⟩
  have heq := ht.bar_warp.same_event hs (fun _ h => h) hgi hhj (by simp [Execution.isBar])
    (by simp [Execution.isBar]) hord
  simp only [Event.mk.injEq] at heq
  exact hne heq.1

/-- **No whole-CTA aligned barrier**: every `bar` of the kernel names its thread count. -/
theorem no_barExited (hX : Consistent L kernel asms mem0 X) (ht : StatsFacts L X) :
    ¬ AlignedClass.bar.Exited L kernel X := by
  rw [AlignedClass.exited_bar_iff]
  rintro ⟨⟨g, i⟩, -, -, -, ⟨⟨pc, k⟩, hev, hal⟩, -⟩
  have hg := event_thread_lt hX hev
  cases k with
  | bar id cnt m =>
    cases m with
    | sync =>
      rcases ht.bar_form hg hev with ⟨-, rfl⟩ | ⟨rfl, -⟩ <;>
        simp [Kernel.isAlignedCtaBar] at hal
    | arrive =>
      rcases ht.bar_form hg hev with ⟨-, rfl⟩ | ⟨rfl, -⟩ <;>
        simp [Kernel.isAlignedCtaBar] at hal
  | _ => simp [Kernel.isAlignedCtaBar] at hal

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety

/-! # The Tensor Memory access branch of `Unsafe`

The kernel's Tensor Memory accesses are the MMAs' result cells (the QK MMAs in a stage's scores,
the PV MMAs in a stage's accumulator, both CTAs of the pair: `ScoreFacts.mma_cells`), their
accumulator reads (the same cells: `TcFacts.mma_reads`), the PV MMAs' A reads (a stage's
probabilities: `ScoreFacts.pv_polls`, `TcFacts.qk_smem`), and the softmax and correction loads and
stores of their own CTA's lanes (`ScoreFacts.soft_ld`/`soft_st`, `OAccFacts.corr_ld`/`corr_st`);
no copy is issued. Every accessed cell is in the first 512 columns of a CTA of the accessing
thread's pair (`access_info`).

*Allocation* (`access_allocated`). For a cell of the accessing thread's CTA, lane 0 of warp 12 of
the CTA allocates before the access, with an event past its allocation (`AllocBefore`): the
allocation is complete and recorded in its CTA's history (`alloc_recorded`), of all 512 columns
at column 0 (`alloc_zero`). A cell of the other CTA of the pair (the leader's MMAs) is covered by
that CTA's allocation through the paired allocation (`PeerCovers`, EXT-PAIR-ALLOC-ORDER).

*Release* (`access_done`). A release of a covering allocation (`CoversWithPeer`) is a deallocation
of warp 12 of a CTA of the cell's pair (the record's own, or its paired peer's: `peer_pair`). Every
MMA is done before it (`MmaDoneDealloc`: the O-full commits observed by the correction's `oWait`,
then the correction's `bar.sync 2` and the handshake), and it comes after the barrier-2 event of
ordinal 1 of each softmax and correction thread of its pair, which follows the thread's `tcgen05`
events: what the thread did before that event happens before it (`WaitDealloc`: their barrier-2
events before the MMA warp's `bar.sync 2`, then the handshake). That event is not a `tcgen05`
event, so a load before it is finished by the `wait::ld` right after the load, a store by the
`wait::st` after it and before that event (`CompletedBefore`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof Tmem.Pair TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Lane 0 of warp 12 of CTA `cta`, which allocates the CTA's Tensor Memory. -/
abbrev allocLane (L : Launch) (cta : Nat) : Nat := cta * L.block + 12 * 32

/-- The resource operations are warp 12's (`TmemFacts.event`). -/
theorem tmemWarpOps (hpre : Pre P L mem0) (htm : TmemFacts L X) : TmemWarpOps L X 12 where
  cluster := hpre.cluster
  launch := hpre.oneDimLaunch
  warp_lt := by rw [hpre.block]; decide
  event hg he := by
    obtain ⟨h1, h2, h3, -⟩ := htm.event hg he
    exact ⟨h1, h2, h3⟩

/-- **AllocBefore**: lane 0 of warp 12 of the CTA of an accessed cell of the accessing thread's
CTA allocates before the access, and goes on past the allocation. -/
@[expose] def AllocBefore (L : Launch) (X : Execution) : Prop :=
  ∀ {e : EvId} {cell : Cell}, Access L X e cell → cell.cta = ctaOf L e.1 →
    ∃ j pc grp dst n, X.get (allocLane L cell.cta, j) =
        some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ ∧
      j + 1 < (X.tr (allocLane L cell.cta)).length ∧
      baseCausality L X (allocLane L cell.cta, j) e

/-- **PeerCovers**: an accessed cell of the other CTA of the accessing thread's pair is covered by
an allocation of its CTA through the paired allocation (EXT-PAIR-ALLOC-ORDER). -/
@[expose] def PeerCovers (L : Launch) (X : Execution) : Prop :=
  ∀ {e : EvId} {cell : Cell}, Access L X e cell → cell.cta ≠ ctaOf L e.1 →
    ∃ cta r, r ∈ X.tmemHistory cta ∧ Covers L X r cell.cta e cell.column

/-- The owner of a covering allocation is its record's CTA. -/
theorem covers_owner {r : Requests} {owner : Nat} {e : EvId} {col : Nat}
    (h : Covers L X r owner e col) : owner = r.own.cta :=
  let ⟨_, _, _, ho, _⟩ := h
  ho

/-- **MmaDoneDealloc**: every MMA is done before every deallocation of its pair. -/
@[expose] def MmaDoneDealloc (L : Launch) (X : Execution) : Prop :=
  ∀ {i d : EvId} {pc a n : Nat} {grp : CtaGroup} {dst : Option Loc}, IsMma X i →
    X.get d = some ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩ →
    ctaOf L d.1 / 2 = ctaOf L i.1 / 2 → DoneBefore L X i d

/-- **WaitDealloc**: a deallocation of the pair of a softmax or correction thread comes after a
later event of the thread than each of its `tcgen05` events, not itself a `tcgen05` event,
before which everything the thread did happens before the deallocation. -/
@[expose] def WaitDealloc (L : Launch) (X : Execution) : Prop :=
  ∀ {h k pc pc' a n : Nat} {wk : TcKind} {d : EvId} {grp : CtaGroup} {dst : Option Loc},
    h < L.threads → warpOf L h < 12 → X.get (h, k) = some ⟨pc, .tc wk⟩ →
    X.get d = some ⟨pc', .tc (.resource grp dst (.dealloc a n))⟩ →
    ctaOf L d.1 / 2 = ctaOf L h / 2 → ∃ b, NonTcAfter X h k b ∧ ∀ e < b, baseCausality L X (h, e) d

/-- The cells of an MMA's results: in one stage's scores or accumulator, of its pair. -/
theorem mma_cell_info (ht : ScoreFacts L X) {i : EvId} {cell : Cell} (hc : X.MmaCell i cell) :
    i.1 < L.threads ∧ cell.cta / 2 = ctaOf L i.1 / 2 ∧ cell.column < 512 := by
  obtain ⟨d, s, acc, mask, row, col, hi, -⟩ := id hc
  obtain ⟨hg, -, hl, st, hst, h | h⟩ := ht.mma_cells hi
  · obtain ⟨hS, hc⟩ := h cell hc
    unfold InS at hS
    unfold leadCta at hc hl
    exact ⟨hg, by omega, by omega⟩
  · obtain ⟨hO, hc⟩ := h cell hc
    unfold InO at hO
    unfold leadCta at hc hl
    exact ⟨hg, by omega, by omega⟩

/-- The completions an access needs: an MMA's, a load's or a store's. -/
@[expose] def AccessKind (X : Execution) (e : EvId) : Prop :=
  IsMma X e ∨ (∃ a vals, X.TLd e a vals .s32x32b) ∨ ∃ a vals, X.TSt e a vals .s32x32b

/-- **An access is an MMA, a load or a store, of a cell in the first 512 columns of a CTA of its
thread's pair.** -/
theorem access_info (ht : ScoreFacts L X) (ho : OAccFacts L X) (htc : TcFacts L X) {e : EvId}
    {cell : Cell} (hacc : Access L X e cell) :
    e.1 < L.threads ∧ cell.cta / 2 = ctaOf L e.1 / 2 ∧ cell.column < 512 ∧ AccessKind X e := by
  rcases hacc with (hm | ⟨d, s, mask, row, col, hi, hc⟩ | ⟨d, s, acc, mask, index, b, hi, ha⟩) |
      ⟨j, hlc⟩ | hsc | ⟨c, cta, idx, lane, hcp, -⟩ | ⟨sp, hsh, -⟩ | ⟨sp, hsh, -⟩
  · obtain ⟨d, s, acc, mask, -, -, hi, -⟩ := id hm
    obtain ⟨h1, h2, h3⟩ := mma_cell_info ht hm
    exact ⟨h1, h2, h3, .inl ⟨_, _, _, _, hi⟩⟩
  · obtain ⟨h1, h2, h3⟩ := mma_cell_info ht (htc.mma_reads hi hc)
    exact ⟨h1, h2, h3, .inl ⟨_, _, _, _, hi⟩⟩
  · obtain ⟨c0, hc0⟩ := htc.mma_cell hi
    obtain ⟨d0, s0, acc0, mask0, row0, col0, hi0, -⟩ := id hc0
    obtain ⟨hg, -, hl, st, hst, h | h⟩ := ht.mma_cells hi
    · have hnone := htc.qk_smem hst hi hc0 (h c0 hc0).1
      simp [aCell, hnone] at ha
    · obtain ⟨hO, -⟩ := h c0 hc0
      obtain ⟨-, -, -, hcells⟩ := ht.pv_polls hi hc0 hO
      obtain ⟨hP, hcc, -⟩ := hcells index cell b ha
      unfold InP at hP
      unfold leadCta at hcc hl
      exact ⟨hg, by omega, by omega, .inl ⟨_, _, _, _, hi⟩⟩
  · obtain ⟨a, vals, hld, hj, rfl⟩ := ht.loadCell hlc
    obtain ⟨hh, h12⟩ := ht.tc_role (.inl hld)
    refine ⟨hh, rfl, ?_, .inr (.inl ⟨_, _, hld⟩)⟩
    by_cases h8 : warpOf L e.1 < 8
    · have := (ht.soft_ld hh h8 hld).1 j hj
      unfold InS at this
      omega
    · obtain ⟨st, hst, hc, -⟩ := ho.corr_ld hh (by omega) h12 hld
      have := hc j hj
      unfold InO at this
      omega
  · obtain ⟨a, vals, j, hst, hj, rfl⟩ := ht.storeCell hsc
    obtain ⟨hh, h12⟩ := ht.tc_role (.inr hst)
    refine ⟨hh, rfl, ?_, .inr (.inr ⟨_, _, hst⟩)⟩
    by_cases h8 : warpOf L e.1 < 8
    · have := (ht.soft_st hh h8 hst).1 j hj
      unfold InP at this
      omega
    · obtain ⟨st, hst, hc, -⟩ := ho.corr_st hh (by omega) h12 hst
      have := hc j hj
      unfold InO at this
      omega
  · exact absurd hcp (ht.no_cp _ _)
  · exact absurd hsh (ht.no_shift _ _)
  · exact absurd hsh (ht.no_shift _ _)

/-- **An access of a cell of its thread's CTA is allocated by that CTA's allocation.** -/
theorem own_allocated (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (htm : TmemFacts L X) (hab : AllocBefore L X) {e : EvId} {cell : Cell}
    (hacc : Access L X e cell) (hc : cell.cta = ctaOf L e.1) (hcol : cell.column < 512) :
    ∃ cta r, r ∈ X.tmemHistory cta ∧ Covers L X r cell.cta e cell.column := by
  have hto := tmemWarpOps hpre htm
  obtain ⟨j, pc, grp, dst, n, hal, hlen, hhb⟩ := hab hacc hc
  obtain ⟨r, hr, hwi, hz⟩ := alloc_recorded hX hto (cta := cell.cta)
    (hX.tmemPairBlocking.covered ⟨pc, _, _, _, hal, trivial⟩ hlen)
  obtain ⟨base, hwa⟩ : ∃ base, r.action = .alloc n base := by
    obtain ⟨-, -, -, hreq, -⟩ := record_info hX hto hr
    have hev := ((hX.tmemPair.1 _).1 r hr).2.2.2.2.1 0
    rw [hwi, hal] at hev
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hev
    exact Tmem.Action.request_eq_alloc (hreq.trans hev.2.2.2.symm)
  obtain ⟨rfl, rfl⟩ := alloc_zero hX hto hr _ _ hwa
  obtain ⟨hc, -⟩ := record_info hX hto hr
  refine ⟨cell.cta, r, hr, Covers.own ⟨512, 0, hwa, hc.symm, Nat.zero_le _, by omega, ?_⟩⟩
  rw [hwi]
  exact hhb

/-- **An access is allocated**: by its thread's CTA's allocation, or, for a cell of the other CTA
of the pair, through the paired allocation. -/
theorem access_allocated (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (htm : TmemFacts L X) (hab : AllocBefore L X) (hpc : PeerCovers L X) {e : EvId} {cell : Cell}
    (hacc : Access L X e cell) (hcol : cell.column < 512) :
    ∃ cta r, r ∈ X.tmemHistory cta ∧ Covers L X r cell.cta e cell.column := by
  by_cases hc : cell.cta = ctaOf L e.1
  · exact own_allocated hpre hX htm hab hacc hc hcol
  · exact hpc hacc hc

/-- A paired peer of a record of this kernel is in its CTA pair. -/
theorem peer_pair (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    {q : WarpRequest × WarpRequest} (hq : q ∈ X.tmemPairing) : q.1.cta / 2 = q.2.cta / 2 := by
  obtain ⟨⟨⟨-, -, hc⟩, -⟩, -⟩ := (hX.tmemPair.2.1 q hq).1.2.2.2
  simpa only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster] using hc

/-- **A release of a record of CTA `cta` is a deallocation of a CTA of `cta`'s pair.** -/
theorem release_cta (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (htm : TmemFacts L X) {cta : Nat} {r : Requests} (hr : r ∈ X.tmemHistory cta) {d : EvId}
    (hrel : ReleaseOf L X r d) :
    ∃ pc grp a n, X.get d = some ⟨pc, .tc (.resource grp none (.dealloc a n))⟩ ∧
      ctaOf L d.1 / 2 = cta / 2 := by
  have hblock := hpre.block
  have hto := tmemWarpOps hpre htm
  obtain ⟨hlc, -⟩ := record_info hX hto hr
  have hd : ∃ s : Requests, s.own.cta / 2 = cta / 2 ∧ s.own.warp = 12 ∧ OwnRelease L X s d := by
    rcases hrel with h | ⟨q, hq, s, hs, hpair, h⟩
    · exact ⟨r, by rw [hlc], (record_info hX hto hr).2.1, h⟩
    · refine ⟨s, ?_, (record_info hX hto hs).2.1, h⟩
      have hp := peer_pair hpre hX hq
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h2, ← hlc, ← h1, hp]
      · rw [← h2, ← hlc, ← h1, hp]
  obtain ⟨s, hwc, hw12, n, base, pc, -, ⟨grp, hget⟩, hlane⟩ := hd
  refine ⟨pc, grp, base, n, hget, ?_⟩
  rw [← hwc]
  unfold ctaOf
  rcases hlane with ⟨lane, hd1, -⟩ | ⟨h, -⟩
  · simp only [WarpRequest.event, hw12] at hd1
    have := lane.isLt
    rw [hd1, hblock]
    omega
  · rw [h]

/-- **An access is complete before a deallocation of its pair.** -/
theorem access_done (ht : ScoreFacts L X) (ho : OAccFacts L X) (hmd : MmaDoneDealloc L X)
    (hwd : WaitDealloc L X) {e d : EvId} (he : e.1 < L.threads) (hk : AccessKind X e) {pc a n : Nat}
    {grp : CtaGroup} {dst : Option Loc}
    (hd : X.get d = some ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩)
    (hc : ctaOf L d.1 / 2 = ctaOf L e.1 / 2) : TcMma.CompletedBefore L X e d := by
  obtain ⟨g, k⟩ := e
  dsimp only at he hc
  rcases hk with ⟨dm, s, acc, mask, pcm, hm⟩ | ⟨a', vals, pcl, hl⟩ | ⟨a', vals, pcs, hs⟩
  · refine ⟨fun ⟨_, _, _, pc', h⟩ => ?_, fun ⟨_, _, _, pc', h⟩ => ?_, fun _ => ?_⟩
    · rw [hm] at h; cases h
    · rw [hm] at h; cases h
    · exact hmd ⟨_, _, _, _, pcm, hm⟩ hd hc
  · obtain ⟨-, h12⟩ := ht.tc_role (.inl ⟨pcl, hl⟩)
    obtain ⟨b, ⟨hkb, ev, hbget, hbk⟩, hbhb⟩ := hwd he h12 hl hd hc
    have hlen : k + 1 < (X.tr g).length := by
      have := (List.getElem?_eq_some_iff.mp hbget).1
      simp only at this
      omega
    have hw : ∃ pc', X.get (g, k + 1) = some ⟨pc', .tc .waitLd⟩ := by
      by_cases h8 : warpOf L g < 8
      · exact (ht.soft_ld he h8 ⟨pcl, hl⟩).2.1 hlen
      · obtain ⟨-, -, -, hw, -⟩ := ho.corr_ld he (by omega) h12 ⟨pcl, hl⟩
        exact hw hlen
    obtain ⟨pcw, hwget⟩ := hw
    have hkb1 : k + 1 < b := by
      rcases Nat.lt_or_eq_of_le (show k + 1 ≤ b by omega) with h | h
      · exact h
      · rw [h, hbget] at hwget
        cases hwget
        exact absurd rfl (hbk.1 _)
    refine ⟨fun _ => ⟨(g, k + 1), ⟨pcw, hwget⟩, rfl, Nat.lt_succ_self k,
      .inl (hbhb _ hkb1)⟩, fun ⟨_, _, _, pc', h⟩ => ?_, fun h => ?_⟩
    · rw [hl] at h; cases h
    · rcases h with ⟨_, _, _, _, pc', h⟩ | ⟨_, pc', h⟩ | ⟨_, pc', h⟩ <;> rw [hl] at h <;> cases h
  · obtain ⟨-, h12⟩ := ht.tc_role (.inr ⟨pcs, hs⟩)
    obtain ⟨b, hnb, hbhb⟩ := hwd he h12 hs hd hc
    have hw : ∃ w pc', k < w ∧ w < b ∧ X.get (g, w) = some ⟨pc', .tc .waitSt⟩ := by
      by_cases h8 : warpOf L g < 8
      · obtain ⟨-, -, -, -, -, hw⟩ := ht.soft_st he h8 ⟨pcs, hs⟩
        obtain ⟨w, pc', hkw, hwb, hwg, -⟩ := hw b hnb
        exact ⟨w, pc', hkw, hwb, hwg⟩
      · obtain ⟨st, -, -, -, -, hw⟩ := ho.corr_st he (by omega) h12 ⟨pcs, hs⟩
        obtain ⟨w, pc', hkw, hwb, hwg, -⟩ := hw b hnb
        exact ⟨w, pc', hkw, hwb, hwg⟩
    obtain ⟨w, pcw, hkw, hwb, hwget⟩ := hw
    refine ⟨fun ⟨_, _, _, pc', h⟩ => ?_, fun _ => ⟨(g, w), ⟨pcw, hwget⟩, rfl, hkw,
      .inl (hbhb _ hwb)⟩, fun h => ?_⟩
    · rw [hs] at h; cases h
    · rcases h with ⟨_, _, _, _, pc', h⟩ | ⟨_, pc', h⟩ | ⟨_, pc', h⟩ <;> rw [hs] at h <;> cases h

/-- **No Tensor Memory access is unallocated or outlives its allocation.** -/
theorem no_access_unsafe (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : ScoreFacts L X) (ho : OAccFacts L X) (htc : TcFacts L X) (htm : TmemFacts L X)
    (hab : AllocBefore L X) (hpc : PeerCovers L X) (hmd : MmaDoneDealloc L X)
    (hwd : WaitDealloc L X) : ¬ AccessUnsafe L X := by
  refine fun hn => hn fun e cell hacc => ?_
  obtain ⟨he, hcta, hcol, hk⟩ := access_info ht ho htc hacc
  refine ⟨access_allocated hpre hX htm hab hpc hacc hcol, fun cta r hr hcov d hrel => ?_⟩
  have hown := covers_owner hcov
  obtain ⟨hlc, -⟩ := record_info hX (tmemWarpOps hpre htm) hr
  obtain ⟨pc, grp, a, n, hd, hdc⟩ := release_cta hpre hX htm hr hrel
  exact .inl (access_done ht ho hmd hwd he hk hd (by rw [hdc, ← hlc, ← hown, hcta]))

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety

/-! # The commit branch of `Unsafe`

A commit is the MMA warp's of a leader CTA, to a table barrier `b` of its CTA (S-full, KV-empty,
Q-empty or O-full), over the pair from its CTA with mask 3 (`TcFacts.commit_spec`). So:

* **The issue** (`commit_issue_safe`): it resolves as issued, since the pair is the issuer's
  cluster (`L.clusterSize = 2`), and the CTA group of two lies in the cluster.
* **A target** (`commit_target_published`, the commit case of `MbarUninit`): the target of rank
  `r < 2` is `b` in CTA `c + r` of the pair, whose initialization is published to the commit
  (`PairInit`).

`PairInit` is the cluster start's export: an event after the start follows the start cluster
barrier, whose wait observed every arrival of the cluster, so each thread of warp 0 of each CTA of
the pair reached its arrival; its thread 0, or the lane an election before it returned,
initialized every barrier but the handshake barrier before it (`TcFacts.init_done`), and the
start barrier publishes every initialization to every later event of the cluster
(`ClusterStart.init_published`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof TcCommit PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **PairInit**: every barrier but the handshake barrier of each CTA of the pair of an event
after the start has an initialization published to the event. -/
@[expose] def PairInit (L : Launch) (X : Execution) : Prop :=
  ∀ {g j cta : Nat} {ev : Event} {b : FBar}, X.get (g, j) = some ev → ¬ PreKind ev.kind →
    (∀ f, ev.kind ≠ .ub f) → b ≠ .dealloc → ctaOf L g / 2 = cta / 2 →
      ∃ e n, X.MbInit e (b.loc L cta) n ∧ InitPublished L X e (g, j) (b.loc L cta)

/-- **A commit's issue is safe.** -/
theorem commit_issue_safe (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : TcFacts L X) {i : EvId} {s : Spec} (hc : X.Commit i s) : TcCommitIssueSafe L i s := by
  obtain ⟨pc, he⟩ := hc
  have hg := Frame.lt_of_get hX he
  obtain ⟨-, hev, b, -, rfl⟩ := ht.commit_spec hg he
  have hone := hpre.oneDimLaunch.1
  have hblock := hpre.block
  have hcl := hpre.cluster
  have hgrid := hpre.grid
  have hcta := cta_lt hg
  unfold ctaOf at hev hcta
  refine ⟨hg, ?_, ?_⟩
  · unfold TcCommit.resolve
    split_ifs with hc'
    · simp only [Launch.oneDim_clusterStart hone, Launch.oneDim_clusterOfCta hone,
        Launch.oneDim_clusterSizeOf hone, hcl, ctaOf, Option.some.injEq, Spec.mk.injEq,
        true_and, and_true]
      omega
    · exfalso
      refine hc' ⟨Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, hcta, rfl, hcta, rfl,
        ?_⟩
      simp only [Launch.oneDim_clusterSizeOf hone, hcl]
      decide
  · rw [Launch.ctaGroup_ne_none_iff L _ _ hcta (fun r hr => by
      simp only [Launch.oneDim_clusterSizeOf hone, Launch.oneDim_clusterStart hone,
        Launch.oneDim_clusterOfCta hone, hcl] at hr ⊢
      omega)]
    simp only [Launch.oneDim_rankOfCta hone, Launch.oneDim_clusterSizeOf hone, hcl,
      CtaGroup.size]
    omega

/-- **A commit's targets are initialized and published to it**: the target of rank `r < 2` is
barrier `b` of CTA `c + r` of the pair, whose initialization is published to the commit
(`PairInit`). This is the commit case of `MbarUninit`. -/
theorem commit_target_published (hX : Consistent L kernel asms mem0 X) (ht : TcFacts L X)
    (hpi : PairInit L X) {i : EvId} {s : Spec} {rank : Fin 16} {m : Loc} (hc : X.Commit i s)
    (htg : target s rank = some m) : ∃ e n, X.MbInit e m n ∧ InitPublished L X e i m := by
  obtain ⟨pc, he⟩ := hc
  have hg := Frame.lt_of_get hX he
  obtain ⟨-, hev, b, hb, rfl⟩ := ht.commit_spec hg he
  unfold TcCommit.target at htg
  split_ifs at htg with hr
  cases htg
  have hr2 : rank.val < 2 := hr.1
  have hm : (⟨.shared, ctaOf L i.1 + rank.val, (b.loc L (ctaOf L i.1)).addr⟩ : Loc) =
      b.loc L (ctaOf L i.1 + rank.val) := rfl
  rw [hm]
  exact hpi (g := i.1) (j := i.2) he (by simp [PreKind]) (by simp) hb
    (cta := ctaOf L i.1 + rank.val) (by omega)

/-- **No commit is unsafe**: every commit's issue is safe. -/
theorem no_commit_unsafe (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : TcFacts L X) : ¬ TcCommitUnsafe L X := by
  rintro ⟨i, s, hc, hn⟩
  exact hn (commit_issue_safe hpre hX ht hc)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety

/-! # Tensor Memory load sources and MMA instruction safety -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

section

variable {L : Launch} {X : Execution}

/-- Each register of a softmax load has a source of its cell, with a written value. -/
@[expose] def SoftLoadSources (L : Launch) (X : Execution) : Prop :=
  ∀ h i a vals j, h < L.threads → warpOf L h < 8 → X.TLd (h, i) a vals .s32x32b → j < vals.length →
    ∃ src value, ReadSource L X .ld src (h, i) (tcDataCell32 L h a j) ∧
      Wrote L asms X src (tcDataCell32 L h a j) value

/-- Each register of a correction load has a source of its cell, with a written value. -/
@[expose] def CorrLoadSources (L : Launch) (X : Execution) : Prop :=
  ∀ h i a vals j, h < L.threads → 8 ≤ warpOf L h → warpOf L h < 12 → X.TLd (h, i) a vals .s32x32b →
    j < vals.length → ∃ src value, ReadSource L X .ld src (h, i) (tcDataCell32 L h a j) ∧
      Wrote L asms X src (tcDataCell32 L h a j) value

/-- **Every loaded register has a source with a written value.** -/
theorem tc_supported (ht : ScoreFacts L X) (hs : SoftLoadSources L X)
    (hc : CorrLoadSources L X) :
    ∀ e j cell, LoadCell L X e j cell →
      ∃ source value, ReadSource L X .ld source e cell ∧ Wrote L asms X source cell value := by
  rintro ⟨h, i⟩ j cell hcell
  obtain ⟨a, vals, hld, hj, rfl⟩ := ht.loadCell hcell
  obtain ⟨hh, h12⟩ := ht.tc_role (.inl hld)
  by_cases h8 : warpOf L h < 8
  · exact hs h i a vals j hh h8 hld hj
  · exact hc h i a vals j hh (by omega) h12 hld hj

end

section

variable {L : Launch} {X : Execution}

/-- **MmaValues**: every completed MMA's unmasked results have values. -/
@[expose] def MmaValues (L : Launch) (X : Execution) : Prop :=
  ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → CompletedValues L asms X i

/-- **AccSources**: every accumulator read of a completed MMA has a read source with a value. -/
@[expose] def AccSources (L : Launch) (X : Execution) : Prop :=
  ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → X.async.mmaDone i = true → ∀ cell, X.MmaReadCell i cell →
      ∃ source value, ReadSource L X .acc source i cell ∧ Wrote L asms X source cell value

/-- **ASources**: every A byte a completed MMA read from Tensor Memory has a read source with a
value. -/
@[expose] def ASources (L : Launch) (X : Execution) : Prop :=
  ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → X.async.mmaDone i = true → ∀ cell, X.MmaACell i cell →
      ∃ source value, ReadSource L X .a source i cell ∧ Wrote L asms X source cell value

/-- **PvAStores**: each A cell of a completed PV MMA of tile `u` is written by a softmax store of
tile `u` of the cell's stage, with a value, live until the read. -/
@[expose] def PvAStores (L : Launch) (X : Execution) : Prop :=
  ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {index pos : Nat}
    {cell : Cell}, X.MmaIssue i d s acc mask → X.async.mmaDone i = true →
    aCell s index = some (cell, pos) →
      ∃ h k a j vals value, h < L.threads ∧ warpOf L h < 8 ∧ X.TSt (h, k) a vals .s32x32b ∧
        j < vals.length ∧ cell = tcDataCell32 L h a j ∧
        sPolls L X h (warpOf L h / 4) k = pPolls L X i.1 (warpOf L h / 4) i.2 ∧
        Wrote L asms X (h, k) cell value ∧ SourceLive L X (h, k) i cell

/-- **No MMA instruction is unsafe.** -/
theorem no_instruction_unsafe (ht : ScoreFacts L X) (htc : TcFacts L X)
    (htt : TcMmaThreadFacts L X) (hmv : MmaValues L X) : ¬ InstructionUnsafe L asms X := fun hn =>
  hn ⟨fun _ _ _ _ _ hi => ⟨htc.mma_shape hi, hmv hi⟩,
    fun _ _ hcp => absurd hcp (ht.no_cp _ _),
    TcMma.collectorSafe_of_noReuse fun _ _ _ _ _ hu => htt.mma_collector hu⟩

/-- **The accumulator and A clauses of the read-source check** (`TcMma.sourceSafe_iff`). -/
theorem sources_acc_a (has : AccSources L X) (haa : ASources L X) :
    (∀ i cell, X.async.mmaDone i = true → X.MmaReadCell i cell →
      ∃ source value, ReadSource L X .acc source i cell ∧ Wrote L asms X source cell value) ∧
    (∀ i cell, X.async.mmaDone i = true → X.MmaACell i cell →
      ∃ source value, ReadSource L X .a source i cell ∧ Wrote L asms X source cell value) :=
  ⟨fun _ cell hd hc => by
      obtain ⟨d, s, mask, row, col, hi, -⟩ := id hc
      exact has hi hd cell hc,
    fun _ cell hd hc => by
      obtain ⟨d, s, acc, mask, index, b, hi, -⟩ := id hc
      exact haa hi hd cell hc⟩

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety

/-! # The Tensor Memory write branch of `Unsafe`

Every two writers of one Tensor Memory cell are ordered (`WritesSafe`). The writers are the MMAs
(QK MMAs in a stage's scores, PV MMAs in a stage's accumulator) and the softmax and correction
stores (a stage's probabilities, the upper half of its scores, and a stage's accumulator); there
is no copy (`ScoreFacts.no_cp`).

* **Two MMAs** (`mm_order`): one thread of the pair issues every MMA (`ScoreFacts.tc_one`), and
  MMAs writing one region use one accumulator (`ScoreFacts.mma_acc`): they are pipelined in
  program order (`Before.of_mma_po`).
* **An MMA and a store** (`ms_order`): a QK MMA of tile `u` and a softmax store of tile `u'` to
  a probability cell: if `u < u'` the MMA is done before the store, observed through the S-full
  commit of tile `u` (`TcOrders.s_done`); otherwise the store is done before the MMA, through its
  `wait::st` and the P-ready objects (`TcOrders.p_done`, as `ScoreFacts.qk_polls` puts the MMA
  after the polls of phase `u'`). A PV MMA of tile `u` and a correction store of credit `q`: if
  `u < q` the MMA is done before the store (`TcOrders.o_done_store`), otherwise the store is done
  before the MMA (`TcOrders.o_store_done`).
* **Two stores** (`ss_order`): a cell's stores are one thread's (`cell_thread`; probability and
  accumulator cells are apart), in program order, so the earlier is before the later (the
  `tcgen05.st` pipeline, `StoreDoneBefore.of_po`).

The four orders (`TcOrders`) are the score and accumulator protocols' exports, with their
statements: `Score.s_doneBefore` (from `SFullHandoff`), `Score.store_done` (from
`PReadyHandoff` and `P2Gate`), `OAcc.store_done` (from `PReadyHandoff`) and `OAcc.done_store`
(from `OAcc.OReady`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The protocols' Tensor Memory orders between MMAs and stores. -/
structure TcOrders (L : Launch) (X : Execution) : Prop where
  /-- An MMA before the commit of score tile `u` is done before every event of a softmax thread
  of the stage after its poll of tile `u` (`Score.s_doneBefore`). -/
  s_done : ∀ {h f : Nat} {i : EvId}, h < L.threads → warpOf L h < 8 → IsMma X i →
    leadCta (ctaOf L i.1) = leadCta (ctaOf L h) →
    sCommits L X i.1 (warpOf L h / 4) i.2 + 1 ≤ sPolls L X h (warpOf L h / 4) f →
    f < (X.tr h).length → DoneBefore L X i (h, f)
  /-- A softmax store of tile `u` is done before every MMA of its pair after the polls of phase
  `u` of the objects its columns are published through (`Score.store_done`). -/
  p_done : ∀ {h i a : Nat} {vals : List Value} {f : EvId}, h < L.threads → warpOf L h < 8 →
    X.TSt (h, i) a vals .s32x32b → IsMma X f → ctaOf L f.1 = leadCta (ctaOf L h) →
    sPolls L X h (warpOf L h / 4) i ≤ pPolls L X f.1 (warpOf L h / 4) f.2 →
    ((∀ j < vals.length, InPHigh (warpOf L h / 4) (tcDataCell32 L h a j)) →
      sPolls L X h (warpOf L h / 4) i ≤ p2Polls L X f.1 (warpOf L h / 4) f.2) →
    StoreDoneBefore L X (h, i) f
  /-- A correction store of credit `q` is done before every MMA of its pair after the poll of
  phase `q` (`OAcc.store_done`). -/
  o_store_done : ∀ {h k a j st : Nat} {vals : List Value} {f : EvId}, h < L.threads →
    8 ≤ warpOf L h → warpOf L h < 12 → st < 2 → X.TSt (h, k) a vals .s32x32b → j < vals.length →
    InO st (tcDataCell32 L h a j) → IsMma X f → ctaOf L f.1 = leadCta (ctaOf L h) →
    pArr L X h st k + 1 ≤ pPolls L X f.1 st f.2 → StoreDoneBefore L X (h, k) f
  /-- A PV MMA of a tile before credit `q` is done before a correction store of credit `q`
  (`OAcc.done_store`). -/
  o_done_store : ∀ {h k a j st : Nat} {vals : List Value} {x : EvId}, h < L.threads →
    8 ≤ warpOf L h → warpOf L h < 12 → X.TSt (h, k) a vals .s32x32b → j < vals.length →
    InO st (tcDataCell32 L h a j) → IsMma X x → (∃ cell, X.MmaCell x cell ∧ InO st cell) →
    ctaOf L x.1 = leadCta (ctaOf L h) → pPolls L X x.1 st x.2 ≤ pArr L X h st k →
    DoneBefore L X x (h, k)

/-- The region of an MMA's result cell: one stage's scores or accumulator, of its pair. -/
theorem mma_region (ht : ScoreFacts L X) {x : EvId} {cell : Cell} (hc : X.MmaCell x cell) :
    IsMma X x ∧ x.1 < L.threads ∧ leadCta cell.cta = ctaOf L x.1 ∧
      ∃ st < 2, InS st cell ∨ InO st cell := by
  obtain ⟨d, s, acc, mask, row, col, hi, -⟩ := id hc
  obtain ⟨hg, -, -, st, hst, h | h⟩ := ht.mma_cells hi
  · obtain ⟨h1, h2⟩ := h cell hc
    exact ⟨⟨_, _, _, _, hi⟩, hg, h2, st, hst, .inl h1⟩
  · obtain ⟨h1, h2⟩ := h cell hc
    exact ⟨⟨_, _, _, _, hi⟩, hg, h2, st, hst, .inr h1⟩

/-- **Two MMAs writing one cell are one, or pipelined in program order.** -/
theorem mm_order (ht : ScoreFacts L X) {x y : EvId} {cell : Cell} (hx : X.MmaCell x cell)
    (hy : X.MmaCell y cell) : x = y ∨ Before L X x y ∨ Before L X y x := by
  obtain ⟨dx, sx, ax, mx, -, -, hxi, -⟩ := id hx
  obtain ⟨dy, sy, ay, my, -, -, hyi, -⟩ := id hy
  obtain ⟨-, hgx, hlx, st, -, hr⟩ := mma_region ht hx
  obtain ⟨-, hgy, hly, -⟩ := mma_region ht hy
  have hthr : x.1 = y.1 := ht.tc_one ⟨_, _, _, _, hxi⟩ (.inl ⟨_, _, _, _, hyi⟩)
    (by rw [← hlx, ← hly])
  have hreg : (InS st cell ∧ InS st cell) ∨ (InO st cell ∧ InO st cell) :=
    hr.imp (fun h => ⟨h, h⟩) (fun h => ⟨h, h⟩)
  rcases Nat.lt_trichotomy x.2 y.2 with hlt | heq | hgt
  · exact .inr (.inl (Before.of_mma_po hxi hyi hgx hthr hlt (ht.mma_acc hxi hyi hx hy rfl hreg)))
  · exact .inl (Prod.ext hthr heq)
  · exact .inr (.inr (Before.of_mma_po hyi hxi hgy hthr.symm hgt
      (ht.mma_acc hyi hxi hy hx rfl hreg)))

/-- **An MMA and a store writing one cell are ordered.** -/
theorem ms_order (ht : ScoreFacts L X) (ho : OAccFacts L X) (hT : TcOrders L X) {x y : EvId}
    {cell : Cell} (hx : X.MmaCell x cell) (hy : StoreCell L X y cell) :
    Before L X x y ∨ StoreDoneBefore L X y x := by
  obtain ⟨hxm, -, hlx, -⟩ := mma_region ht hx
  obtain ⟨a, vals, j, hs, hj, rfl⟩ := ht.storeCell hy
  obtain ⟨g, k⟩ := y
  dsimp only at hs hj hlx hx ⊢
  obtain ⟨hh, h12⟩ := ht.tc_role (.inr hs)
  have hc : ctaOf L x.1 = leadCta (ctaOf L g) := hlx.symm
  by_cases h8 : warpOf L g < 8
  · have hP' := (ht.soft_st hh h8 hs).1 j hj
    have hS' : InS (warpOf L g / 4) (tcDataCell32 L g a j) := by
      unfold InP at hP'
      unfold InS
      omega
    by_cases hu : sCommits L X x.1 (warpOf L g / 4) x.2 + 1 ≤ sPolls L X g (warpOf L g / 4) k
    · obtain ⟨pc, hsg⟩ := id hs
      exact .inl (.inl (hT.s_done hh h8 hxm (by rw [hc]; unfold leadCta; omega) hu
        (len_of_get hsg)))
    · have hq := ht.qk_polls hxm hx hS'
      exact .inr (hT.p_done hh h8 hs hxm hc (by omega) (fun _ => by omega))
  · obtain ⟨st, hst, hO', -⟩ := ho.corr_st hh (by omega) h12 hs
    have hO := hO' j hj
    by_cases hu : pPolls L X x.1 st x.2 ≤ pArr L X g st k
    · exact .inl (.inl (hT.o_done_store hh (by omega) h12 hs hj hO hxm ⟨_, hx, hO⟩ hc hu))
    · exact .inr (hT.o_store_done hh (by omega) h12 hst hs hj hO hxm hc (by omega))

/-- **Two stores writing one cell are one, or ordered by the store pipeline.** -/
theorem ss_order (hpre : Pre P L mem0) (ht : ScoreFacts L X) (ho : OAccFacts L X) {x y : EvId}
    {cell : Cell} (hx : StoreCell L X x cell) (hy : StoreCell L X y cell) :
    x = y ∨ StoreDoneBefore L X x y ∨ StoreDoneBefore L X y x := by
  obtain ⟨a, vals, j, hs, hj, rfl⟩ := ht.storeCell hx
  obtain ⟨a', vals', j', hs', hj', hceq⟩ := ht.storeCell hy
  obtain ⟨g, k⟩ := x
  obtain ⟨g', k'⟩ := y
  dsimp only at hs hj hs' hj' hceq ⊢
  obtain ⟨hh, h12⟩ := ht.tc_role (.inr hs)
  obtain ⟨hh', h12'⟩ := ht.tc_role (.inr hs')
  have hthr : g = g' := by
    refine cell_thread hpre ?_ hceq
    by_cases h8 : warpOf L g < 8 <;> by_cases h8' : warpOf L g' < 8
    · have h1 := (ht.soft_st hh h8 hs).1 j hj
      have h2 := (ht.soft_st hh' h8' hs').1 j' hj'
      rw [← hceq] at h2
      unfold InP at h1 h2
      omega
    · have h1 := (ht.soft_st hh h8 hs).1 j hj
      obtain ⟨st, -, hO, -⟩ := ho.corr_st hh' (by omega) h12' hs'
      have h2 := hO j' hj'
      rw [← hceq] at h2
      unfold InP at h1
      unfold InO at h2
      omega
    · obtain ⟨st, -, hO, -⟩ := ho.corr_st hh (by omega) h12 hs
      have h1 := hO j hj
      have h2 := (ht.soft_st hh' h8' hs').1 j' hj'
      rw [← hceq] at h2
      unfold InP at h2
      unfold InO at h1
      omega
    · omega
  subst hthr
  rcases Nat.lt_trichotomy k k' with hlt | rfl | hgt
  · exact .inr (.inl (StoreDoneBefore.of_po hs hs' hh rfl hlt))
  · exact .inl rfl
  · exact .inr (.inr (StoreDoneBefore.of_po hs' hs hh rfl hgt))

/-- **No two Tensor Memory writes of one cell are unordered.** -/
theorem no_writes_unsafe (hpre : Pre P L mem0) (ht : ScoreFacts L X) (ho : OAccFacts L X)
    (hT : TcOrders L X) : ¬ WritesUnsafe L X := by
  refine fun hn => hn fun x y cell hx hy => ?_
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hx with hxm | hxs <;>
    rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hy with hym | hys
  · rcases mm_order ht hxm hym with h | h | h
    · exact .inl h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inr (.inl h))
  · rcases ms_order ht ho hT hxm hys with h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  · rcases ms_order ht ho hT hym hxs with h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
  · rcases ss_order hpre ht ho hxs hys with h | h | h
    · exact .inl h
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inl h)))

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety

/-! # The Tensor Memory read branch of `Unsafe`

Every MMA read of a Tensor Memory cell is ordered with every writer of the cell (`ReadsSafe`).

* **Accumulator reads.** An accumulating MMA reads its result cells, which it writes
  (`TcFacts.mma_reads`), so its reads are ordered as its writes (`mm_order`, `ms_order`).
* **A reads.** A PV MMA of tile `u` reads its A operand from its stage's probabilities
  (`ScoreFacts.pv_polls`; a QK MMA reads A from shared memory, `TcFacts.qk_smem`). A QK MMA
  writing such a cell is the same thread's (`ScoreFacts.tc_one`): issued after the PV MMA, it is
  the pipelined A-read/D-write pair of §9.7.18.6.2; issued before it, it is done before it
  (`ScoreDonePv`: its S-full commit is observed by the stage's softmax threads, whose P-ready
  arrival the MMA thread polls before the PV MMA). A softmax store of tile `u'` to the cell is done
  before the PV MMA when `u' ≤ u` (`TcOrders.p_done`, with the second P-ready object for the
  columns `112 …`), and comes after its completion when `u' > u`: the PV MMA precedes the S-full
  commit of tile `u + 1` (`ScoreFacts.pv_polls`), which the softmax thread observed before its
  store (`TcOrders.s_done`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {L : Launch} {X : Execution}

/-- **ScoreDonePv**: a QK MMA writing a cell a later PV MMA of its thread reads as A is done
before that PV MMA. -/
@[expose] def ScoreDonePv (L : Launch) (X : Execution) : Prop :=
  ∀ {w x : EvId} {cell : Cell}, X.MmaCell w cell → X.MmaACell x cell → w.1 = x.1 → w.2 < x.2 →
    DoneBefore L X w x

/-- **No MMA read of a Tensor Memory cell is unordered with a writer of the cell.** -/
theorem no_reads_unsafe (ht : ScoreFacts L X) (ho : OAccFacts L X) (htc : TcFacts L X)
    (hT : TcOrders L X) (hsp : ScoreDonePv L X) : ¬ ReadsUnsafe L X := by
  refine fun hn => hn (readsSafe_iff.mpr ⟨fun x w cell hrd hw => ?_,
    fun x w cell ha hw => ?_, fun x w cell hsh _ => ?_⟩)
  · obtain ⟨d, s, mask, row, col, hi, hcell⟩ := hrd
    have hx : X.MmaCell x cell := htc.mma_reads hi hcell
    rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hw with hwm | hws
    · rcases mm_order ht hx hwm with h | h | h
      · exact .inl h
      · exact .inr (.inr (h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)))
      · exact .inr (.inl (.inl h))
    · rcases ms_order ht ho hT hx hws with h | h
      · exact .inr (.inr (h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)))
      · exact .inr (.inl (.inr (.inl h)))
  swap
  · obtain ⟨sp, hsp, -⟩ := hsh
    exact (ht.no_shift _ _ hsp).elim
  obtain ⟨d, s, acc, mask, index, b, hi, hac⟩ := id ha
  obtain ⟨c0, hc0⟩ := htc.mma_cell hi
  obtain ⟨hgx, -, -, st, hst, h | h⟩ := ht.mma_cells hi
  · have hnone := htc.qk_smem hst hi hc0 (h c0 hc0).1
    simp [aCell, hnone] at hac
  obtain ⟨hO, -⟩ := h c0 hc0
  obtain ⟨-, hsc, hsome, hcells⟩ := ht.pv_polls hi hc0 hO
  obtain ⟨hPc, hcc, hhigh⟩ := hcells index cell b hac
  have hxm : IsMma X x := ⟨_, _, _, _, hi⟩
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hw with hwm | hws
  · obtain ⟨-, -, hlw, -⟩ := mma_region ht hwm
    obtain ⟨dw, sw, aw, mw, -, -, hwi, -⟩ := id hwm
    have hthr : w.1 = x.1 := ht.tc_one ⟨_, _, _, _, hwi⟩ (.inl hxm) (by rw [← hlw, ← hcc])
    rcases Nat.lt_trichotomy w.2 x.2 with hlt | heq | hgt
    · exact .inr (.inl (.inl (.inl (hsp hwm ha hthr hlt))))
    · exact .inl (Prod.ext hthr.symm heq.symm)
    · exact .inr (.inr (.inr (.inr (.inl
        (Pipelined.of_aRead_po hi hsome hwi hgx hthr.symm hgt)))))
  obtain ⟨a', vals', j', hs', hj', hceq⟩ := ht.storeCell hws
  obtain ⟨g, k⟩ := w
  dsimp only at hs' hj' hceq ⊢
  obtain ⟨hh, h12⟩ := ht.tc_role (.inr hs')
  by_cases h8 : warpOf L g < 8
  · have hP' := (ht.soft_st hh h8 hs').1 j' hj'
    rw [← hceq] at hP'
    have hst' : warpOf L g / 4 = st := by
      unfold InP at hP' hPc
      omega
    have hcx : ctaOf L x.1 = leadCta (ctaOf L g) := by rw [← hcc, hceq]; rfl
    by_cases hu : sPolls L X g st k ≤ pPolls L X x.1 st x.2
    · refine .inr (.inl (.inr (.inl (hT.p_done hh h8 hs' hxm hcx
        (by rw [hst']; exact hu) fun hhi => ?_))))
      have hc' := hhi j' hj'
      rw [← hceq, hst'] at hc'
      rw [hst', hhigh hc']
      exact hu
    · obtain ⟨pcs, hsg⟩ := id hs'
      refine .inr (.inr (.inr (.inl (hT.s_done hh h8 hxm
        (by rw [hcx]; unfold leadCta; omega) ?_ (len_of_get hsg)))))
      rw [hst']
      omega
  · obtain ⟨st', -, hO', -⟩ := ho.corr_st hh (by omega) h12 hs'
    have := hO' j' hj'
    rw [← hceq] at this
    unfold InO at this
    unfold InP at hPc
    omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety

/-! # Every table barrier's records lie in its initialization's lifetime

The mbarrier objects of the kernel are the 37 table barriers of each CTA (`FBar`). The
initialization protocol shows that each is initialized first, once, without fault, with its count
(`TableInit`, the protocol's `InitFirst.init_first`), and initialized once a user after the start
exists (`InitsExist`, `InitFirst.init_exists`). Every other record of a barrier is issued by an
event of its cluster after the start (`record_issuer`): a poll, an arrival or a commit's arrive-on
names a barrier of its issuer's pair (`AsyncFacts.mbar_pair`), a copy completes on a ring barrier
of its pair (`AsyncFacts.copy_ring`, `RingFacts.issue`). The cluster start publishes every
initialization to such events (`InitsPublished`, `ClusterStart.init_published`). So every record
lies in its barrier's initialization lifetime (`record_published`), and every initialization record
is fault-free (`init_fault_free`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Every table barrier is initialized first, once, without fault, with its count (the
initialization protocol's `InitFirst.init_first`). -/
@[expose] def TableInit (L : Launch) (X : Execution) : Prop :=
  ∀ (b : FBar) (cta : Nat), PairTmaRing.InitFirst X (b.loc L cta) b.count

/-- A table barrier of the pair of an event after the start is initialized (the initialization
protocol's `InitFirst.init_exists`). -/
@[expose] def InitsExist (L : Launch) (X : Execution) : Prop :=
  ∀ (b : FBar) {cta g j : Nat} {ev : Event}, X.get (g, j) = some ev → ¬ PreKind ev.kind →
    (∀ f, ev.kind ≠ .ub f) → ctaOf L g / 2 = cta / 2 →
      ∃ e pc n, X.get e = some ⟨pc, .mbInit (b.loc L cta) n⟩

/-- Every barrier initialization is published to every event of its cluster after the start (the
cluster start's `ClusterStart.init_published`). -/
@[expose] def InitsPublished (L : Launch) (X : Execution) : Prop :=
  ∀ {g0 a pc c : Nat} {m : Loc}, X.get (g0, a) = some ⟨pc, .mbInit m c⟩ →
    ∀ {g j : Nat} {ev : Event}, X.get (g, j) = some ev → ¬ PreKind ev.kind →
      (∀ f, ev.kind ≠ .ub f) → clusterOf L g0 = clusterOf L g → InitPublished L X (g0, a) (g, j) m

/-- **A table barrier's records other than initializations are of its cluster, after the
start.** -/
theorem record_issuer (hX : Consistent L kernel asms mem0 X) (hr : RingFacts L X)
    (htm : TmemFacts L X) (ha : AsyncFacts P L X) {b : FBar} {cta : Nat} {s : Record Ref}
    (hs : s ∈ X.objects (b.loc L cta)) (hnon : ∀ n, s.action ≠ .init n) :
    ∃ ev, X.get s.id.issuer = some ev ∧ ¬ PreKind ev.kind ∧ (∀ f, ev.kind ≠ .ub f) ∧
      ctaOf L s.id.issuer.1 / 2 = cta / 2 := by
  have hpair : ∀ {e : EvId}, X.UsesMbar e (b.loc L cta) → ctaOf L e.1 / 2 = cta / 2 := by
    intro e hu
    obtain ⟨b', c', hm, hc'⟩ := ha.mbar_pair hu
    rw [(FBar.loc_inj hm).2]
    exact hc'.symm
  cases record_source hX.tma.2.2.1 hs with
  | init _ _ ha' => exact absurd ha' (hnon _)
  | inval _ he _ => exact absurd he htm.no_inval
  | @wait g j pc p ok acq sc hid he ha' =>
    refine ⟨_, by rw [hid]; exact he, by simp [PreKind], by simp, ?_⟩
    rw [hid]
    exact hpair (.inr (.inr (.inr (.inr (.inl ⟨pc, p, ok, acq, sc, he⟩)))))
  | @arrive g j pc tx c rel sc hid he ha' =>
    refine ⟨_, by rw [hid]; exact he, by simp [PreKind], by simp, ?_⟩
    rw [hid]
    exact hpair (.inl ⟨tx, c, rel, sc, pc, he⟩)
  | @tensor i pc a sp hid he hm ha' =>
    obtain ⟨b', c', hring, hm'⟩ := ha.copy_ring he
    obtain ⟨-, hc', -⟩ := hr.issue (Frame.lt_of_get hX he) he hm' hring
    refine ⟨_, by rw [hid]; exact he, by simp [PreKind], by simp, ?_⟩
    have hcc := (FBar.loc_inj (hm'.symm.trans hm)).2
    rw [hid]
    simp only [Ref.issuer]
    rw [← hcc, hc', pairBase]
    omega
  | increment _ he _ => exact absurd he htm.no_arriveOn
  | arriveOn _ he _ _ _ => exact absurd he htm.no_arriveOn
  | bulk _ he _ _ _ => exact absurd he htm.no_bulk
  | @commit i pc sp rank hid he htg ha' =>
    refine ⟨_, by rw [hid]; exact he, by simp [PreKind], by simp, ?_⟩
    rw [hid]
    exact hpair (.inr (.inr (.inr (.inl ⟨sp, rank, ⟨pc, he⟩, htg⟩))))
  | clc _ he _ _ _ => exact absurd he htm.no_clc

/-- **Every record of every table barrier lies in its initialization's lifetime.** -/
theorem record_published (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (hr : RingFacts L X) (htm : TmemFacts L X) (ha : AsyncFacts P L X)
    (hinit : TableInit L X) (hpub : InitsPublished L X) (b : FBar) (cta : Nat)
    {r : Record Ref} (hrm : r ∈ X.objects (b.loc L cta)) :
    ObjectPublished L X (b.loc L cta) r := by
  obtain ⟨r0, h0, ha0, hf0, -⟩ := hinit b cta r hrm
  cases record_source hX.tma.2.2.1 (List.mem_of_getElem? h0) with
  | @init g0 a pc n hid he ha' =>
    rw [ha0] at ha'
    cases ha'
    have hcta : ctaOf L g0 = cta := by
      obtain ⟨b', hm, -⟩ := hc.init_site (Frame.lt_of_get hX he) he
      exact (FBar.loc_inj hm).2.symm
    refine objectPublished_of_first hX h0 hid ha0 hf0 ⟨pc, he⟩
      (fun _ _ ⟨_, hv⟩ => htm.no_inval hv) (fun s hs hnon => ?_) hrm
    obtain ⟨ev, hev, hk, hub, hcl⟩ := record_issuer hX hr htm ha hs hnon
    generalize s.id.issuer = i at hev hcl ⊢
    obtain ⟨g, j⟩ := i
    refine hpub he hev hk hub ?_
    rw [clusterOf_eq hpre, clusterOf_eq hpre, hcta]
    exact hcl.symm
  | inval _ _ ha' | arrive _ _ ha' | wait _ _ ha' | tensor _ _ _ ha' | commit _ _ _ ha'
  | clc _ _ _ _ ha' => rw [ha0] at ha'; cases ha'
  | increment _ he _ => exact absurd he htm.no_arriveOn
  | arriveOn _ he _ _ _ => exact absurd he htm.no_arriveOn
  | bulk _ he _ _ _ => exact absurd he htm.no_bulk

/-- **Every initialization record of a table barrier is fault-free.** -/
theorem init_fault_free (hinit : TableInit L X) (b : FBar) (cta : Nat) {r : Record Ref}
    (hrm : r ∈ X.objects (b.loc L cta)) (hn : ∃ n, r.action = .init n) : r.fault = none := by
  obtain ⟨r0, -, -, hf0, hone⟩ := hinit b cta r hrm
  exact fault_of_first hf0 hone hrm hn

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety

/-! # `TensorAllocationUnsafe`: every tensor transfer stays inside its map

The allocation class of a map matters only for a transfer that selects an element outside the
tensor (ERR-TENSOR-LARGE-OOB). No transfer of the kernel does, whatever the maps' classes:

* **Loads.** A copy is `copySpec` of its loader's earlier copies on its ring barrier
  (`RingCopies.copy`), for an item its loader started (`AsyncFacts.copy_started`), whose
  coordinates (batch, head, query block) are in range (`CoordsInRange`, the schedule's
  `coords_eq` and `coords_lt`). Its box (64 head-dimension columns by 128 rows of Q or V, by 64
  rows of K; one head, one batch) starts at column 0 or 64 and at a row that leaves room for it:
  `seqlen_q` is a multiple of 512 and `seqlen_k` of 128 (`copy_in_bounds`, `tile_in_bounds`).
* **Stores.** The epilogue's boxes are inside the O map (`AsyncFacts.store_bounds`).
* **Prefetches.** The kernel issues none (`AsyncFacts.no_prefetch`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof TensorDescriptor PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The coordinates the code computes for a work item below the item count are in range (from
the schedule protocol: `Schedule.coords_eq`, `Schedule.coords_lt`). -/
@[expose] def CoordsInRange (P : Params) (L : Launch) : Prop :=
  ∀ {w : Nat}, w < totOf L →
    (coordsOf L w).1 < P.b ∧ (coordsOf L w).2.1 < P.h ∧ (coordsOf L w).2.2 < P.blocks

/-- Every element of a box of a kernel map whose origin leaves room for it is inside the
tensor. -/
theorem tile_in_bounds {base rows heads batch boxRows : Nat} {fill : Fill}
    {cls : AllocationClass} {x0 y0 hd bt : Nat} (hx : x0 + 64 ≤ 128) (hy : y0 + boxRows ≤ rows)
    (hh : hd < heads) (hb : bt < batch) :
    ¬ TensorHasOob (FlashAttn4Fwd.encodeTiled base rows heads batch boxRows fill cls)
      ![(x0 : Int), (y0 : Int), (hd : Int), (bt : Int)] none := by
  rintro ⟨slot, hn⟩
  apply hn
  have hcol : slot.1.val < 64 := by
    simp [FlashAttn4Fwd.encodeTiled, TensorTile.count, TensorTile.step]
  have hrow : slot.2.1.val < boxRows := by
    simpa [FlashAttn4Fwd.encodeTiled, TensorTile.rows, TensorTile.rowsOf, TensorTile.count,
      TensorTile.step] using slot.2.1.isLt
  have hidx : TensorTransfer.index slot =
      ![slot.1.val, slot.2.1.val % boxRows, 0, slot.2.1.val / boxRows] := by
    funext axis
    fin_cases axis <;>
      simp [TensorTransfer.index, TensorTile.indexOf, TensorTile.unflatten, TensorTile.count,
        TensorTile.step, FlashAttn4Fwd.encodeTiled] <;>
      first | rfl | exact Nat.mod_one _
  have hq : slot.2.1.val / boxRows = 0 := Nat.div_eq_of_lt hrow
  intro axis
  simp only [TensorTransfer.coord, hidx]
  fin_cases axis <;>
    simp [geometry, FlashAttn4Fwd.encodeTiled, TensorTile.coord, TensorTile.step, hq,
      Nat.mod_eq_of_lt hrow] <;> omega

/-- The KV blocks of an item are `seqlen_k / 128`. -/
theorem kvBlocks_eq (hpre : Pre P L mem0) : 128 * kvBlocks P = P.sk := by
  have := hpre.skDiv128
  unfold kvBlocks
  omega

/-- The query blocks of a head are `seqlen_q / 512`. -/
theorem blocks_eq (hpre : Pre P L mem0) : 512 * P.blocks = P.sq := by
  have := hpre.sqDiv512
  unfold Params.blocks
  omega

/-- **A copy of a started item stays inside its map.** -/
theorem copy_in_bounds (hpre : Pre P L mem0) (hco : CoordsInRange P L) {g : Nat} {b : FBar}
    (hb : b.isFull) (cnt : Nat) (hw : workOf L g (useItem P b (cnt / b.copies)) < totOf L) :
    ¬ TensorHasOob (copySpec P L g b cnt).descriptor (copySpec P L g b cnt).origin
      (copySpec P L g b cnt).rows := by
  obtain ⟨h1, h2, h3⟩ := hco hw
  have hr : ctaOf L g % 2 < 2 := Nat.mod_lt _ (by decide)
  have hsk := kvBlocks_eq hpre
  have hsq := blocks_eq hpre
  have hskp := hpre.skPos
  cases b with
  | qFull st =>
    have hj : cnt % 2 < 2 := Nat.mod_lt _ (by decide)
    have hst := st.isLt
    simp only [copySpec, copyMap, copyOrigin, FBar.copies] at h1 h2 h3 ⊢
    exact tile_in_bounds (by omega) (by omega) h2 h1
  | kvFull s =>
    by_cases hs : s.val % 2 = 0
    · have hj : cnt % 2 < 2 := Nat.mod_lt _ (by decide)
      simp only [copySpec, copyMap, copyOrigin, FBar.copies, hs, ↓reduceIte] at h1 h2 h3 ⊢
      refine tile_in_bounds (by omega) ?_ h2 h1
      simp only [useBlock]
      omega
    · simp only [copySpec, copyMap, copyOrigin, FBar.copies, hs, ↓reduceIte] at h1 h2 h3 ⊢
      refine tile_in_bounds (by omega) ?_ h2 h1
      simp only [useBlock]
      omega
  | _ => cases hb

/-- **Every tensor load of the kernel stays inside its map.** -/
theorem load_in_bounds (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RingFacts L X) (hcp : RingCopies P L X) (ha : AsyncFacts P L X)
    (hco : CoordsInRange P L) {i : EvId} {pc a : Nat} {sp : TensorCopy.Spec}
    (he : X.get i = some ⟨pc, .tensorIssue a sp⟩) :
    ¬ TensorHasOob sp.descriptor sp.origin sp.rows := by
  obtain ⟨g, k⟩ := i
  have hg := Frame.lt_of_get hX he
  obtain ⟨b, c, hring, hm⟩ := ha.copy_ring he
  have hfull := (hr.issue hg he hm hring).1
  have hsp := hcp.copy hg he hm hfull
  have hw := ha.copy_started hg he hm hfull
  subst hsp
  exact copy_in_bounds hpre hco hfull _ hw

/-- **No tensor transfer is out of bounds of a large-allocation map.** -/
theorem no_tensorAllocationUnsafe (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RingFacts L X) (hcp : RingCopies P L X) (ha : AsyncFacts P L X)
    (hco : CoordsInRange P L) : ¬ TensorAllocationUnsafe L mem0 X := by
  rintro ⟨i, ⟨a, s, ⟨pc, he⟩, -, hoob, -⟩ | ⟨a, s, hi, -, hoob, -⟩ | ⟨a, s, ⟨pc, he⟩, -⟩⟩
  · exact load_in_bounds hpre hX hr hcp ha hco he hoob
  · exact ha.store_bounds hi hoob
  · exact ha.no_prefetch he

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety

/-! # `TmaUnsafe`: the mbarrier objects

Every mbarrier object of the kernel is a table barrier of a launched CTA (`record_table`):
initializations are the prologue's, every other operation names a table barrier of its issuer's
pair. Then each part of ERR-OBJECT-LIFETIME:

* **Record faults.** An initialization record is fault-free (`init_fault_free`, from
  `TableInit`). The other records of a Q or KV ring barrier are fault-free by the rings' protocol
  (`RingFaultFree`), those of the handshake barrier by the TMEM-release handshake's
  (`HsFaultFree`), those of the other barriers by theirs (`OtherFaultFree`: the score handoff,
  P-ready, O-full, statistics credit, output staging and free barriers; the spare barriers have
  no other record).
* **Lifetimes.** Every record lies in its barrier's initialization lifetime (`record_published`).
* **Bulk copies.** The kernel issues none (`TmemFacts.no_bulk`).
* **Overlap.** No access touches a barrier's bytes: every shared byte an access touches is in a
  region of the window above the barriers (`SharedPlaced`), and the barriers end at `+328`.
* **Allocation.** A barrier of a launched CTA lies in its shared window (`Pre.sharedAllocated`).
* **Tensor Core collectives.** The thread-level branch `TcUnsafe` is excluded by its own premise
  (the warp-collective `tcgen05` events of the lanes of a warp agree). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The records of the Q and KV ring barriers are fault-free (the rings' `Rings.ring_fault_free`
with `Rings.ringInit`). -/
@[expose] def RingFaultFree (L : Launch) (X : Execution) : Prop :=
  ∀ {b : FBar}, b.ring → ∀ (cta : Nat) {r : Record Ref}, r ∈ X.objects (b.loc L cta) →
    r.fault = none

/-- The records of the handshake barriers are fault-free (`TmemAlloc.fault_free` with
`InitFirst.deallocInit`). -/
@[expose] def HsFaultFree (L : Launch) (X : Execution) : Prop :=
  ∀ (cta : Nat) {r : Record Ref}, r ∈ X.objects (FBar.loc L cta .dealloc) → r.fault = none

/-- Every barrier offset leaves room for its eight bytes below the base word. -/
theorem off_le : ∀ b : FBar, b.off ≤ 320 := by decide

/-- The issuer of an mbarrier operation is a launched thread. -/
theorem usesMbar_lt (hX : Consistent L kernel asms mem0 X) {e : EvId} {m : Loc}
    (hu : X.UsesMbar e m) : e.1 < L.threads := by
  obtain ⟨g, k⟩ := e
  rcases hu with ⟨_, _, _, _, _, he⟩ | ⟨_, ⟨_, he⟩, -⟩ | ⟨_, _, he⟩ | ⟨_, _, ⟨_, he⟩, -⟩ |
    ⟨_, _, _, _, _, he⟩ | ⟨_, he⟩ | ⟨_, _, ⟨_, he⟩, -⟩ | ⟨_, _, _, ⟨_, he⟩, -⟩ | ⟨_, _, he⟩ <;>
    exact Frame.lt_of_get hX he

/-- **Every mbarrier object with a record is a table barrier of a launched CTA.** -/
theorem record_table (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (hr : RingFacts L X) (htm : TmemFacts L X) (ha : AsyncFacts P L X)
    {m : Loc} {r : Record Ref} (hrm : r ∈ X.objects m) :
    ∃ (b : FBar) (cta : Nat), m = b.loc L cta ∧ cta < L.grid := by
  have hgr := hpre.grid
  have pair : ∀ {e : EvId}, X.UsesMbar e m → ∃ (b : FBar) (cta : Nat), m = b.loc L cta ∧
      cta < L.grid := by
    intro e hu
    obtain ⟨b, c, hm, hc'⟩ := ha.mbar_pair hu
    have := cta_lt (usesMbar_lt hX hu)
    exact ⟨b, c, hm, by omega⟩
  cases record_source hX.tma.2.2.1 hrm with
  | init _ he _ =>
    have hg := Frame.lt_of_get hX he
    obtain ⟨b, hm, -⟩ := hc.init_site hg he
    exact ⟨b, _, hm, cta_lt hg⟩
  | inval _ he _ => exact absurd he htm.no_inval
  | wait _ he _ => exact pair (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, he⟩)))))
  | arrive _ he _ => exact pair (.inl ⟨_, _, _, _, _, he⟩)
  | tensor _ he hm _ =>
    obtain ⟨b, c, hring, hm'⟩ := ha.copy_ring he
    have hg := Frame.lt_of_get hX he
    obtain ⟨-, hc', -⟩ := hr.issue hg he hm' hring
    have := cta_lt hg
    refine ⟨b, c, hm.symm.trans hm', ?_⟩
    rw [hc', pairBase]
    omega
  | increment _ he _ => exact absurd he htm.no_arriveOn
  | arriveOn _ he _ _ _ => exact absurd he htm.no_arriveOn
  | bulk _ he _ _ _ => exact absurd he htm.no_bulk
  | commit _ he htg _ => exact pair (.inr (.inr (.inr (.inl ⟨_, _, ⟨_, he⟩, htg⟩))))
  | clc _ he _ _ _ => exact absurd he htm.no_clc

/-- **Every record of every mbarrier object is fault-free.** -/
theorem record_fault_free (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (hr : RingFacts L X) (htm : TmemFacts L X) (ha : AsyncFacts P L X)
    (hinit : TableInit L X) (hring : RingFaultFree L X) (hhs : HsFaultFree L X)
    (hother : OtherFaultFree L X) {m : Loc} {r : Record Ref} (hrm : r ∈ X.objects m) :
    r.fault = none := by
  obtain ⟨b, cta, rfl, -⟩ := record_table hpre hX hc hr htm ha hrm
  by_cases hn : ∃ n, r.action = .init n
  · exact init_fault_free hinit b cta hrm hn
  · by_cases hd : b = .dealloc
    · subst hd
      exact hhs cta hrm
    cases hb : b.ring
    · exact hother b hb hd cta hrm fun n h => hn ⟨n, h⟩
    · exact hring hb cta hrm

/-- A barrier of a launched CTA lies in its shared window. -/
theorem barrier_allocated (hpre : Pre P L mem0) {b : FBar} {cta : Nat} (hgrid : cta < L.grid)
    {l : Loc} (hl : ({ loc := b.loc L cta, size := 8 } : Acc).Covers l) : mem0 l ≠ none := by
  have hoff := off_le b
  obtain ⟨space, cta', address⟩ := l
  obtain ⟨hs, hc, h1, h2⟩ := hl
  simp only [FBar.loc] at hs hc h1 h2
  subst hs hc
  have hb : address - L.sharedBase < sharedBytes := by unfold sharedBytes; omega
  have hmem := hpre.sharedAllocated _ hgrid (address - L.sharedBase) hb
  rwa [show L.sharedBase + (address - L.sharedBase) = address by omega] at hmem

/-- **The eight bytes of every named mbarrier are allocated**: it is a table barrier of a
launched CTA. -/
theorem mbar_allocated (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ha : AsyncFacts P L X) :
    ∀ e m l, X.UsesMbar e m → Acc.Covers { loc := m, size := 8 } l → mem0 l ≠ none := by
  have hgr := hpre.grid
  intro e m l hu hcov
  obtain ⟨b, c, rfl, hc'⟩ := ha.mbar_pair hu
  have := cta_lt (usesMbar_lt hX hu)
  exact barrier_allocated hpre (by omega) hcov

/-- **No mbarrier object faults or is used unpublished, no initialization is unordered with an
access of its bytes, and the kernel has neither `cp.async` groups nor masked bulk copies.** -/
theorem no_tmaUnsafe (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (hr : RingFacts L X) (htm : TmemFacts L X) (ha : AsyncFacts P L X)
    (hinit : TableInit L X) (hpub : InitsPublished L X) (hring : RingFaultFree L X)
    (hhs : HsFaultFree L X) (hother : OtherFaultFree L X) (hplaced : SharedPlaced L X) :
    ¬ TmaUnsafe L mem0 X := by
  have hgr := hpre.grid
  have hcopy : ∀ i s, X.Copy i s → False := fun i s ⟨pc, he⟩ => htm.no_bulk he
  rintro (⟨m, r, hrm, hf⟩ | ⟨m, r, hrm, hp⟩ |
    ⟨e, a, w, i, m, c, l, hint, ⟨pci, hi⟩, hla, hlm, -⟩ | h | h)
  · rw [record_fault_free hpre hX hc hr htm ha hinit hring hhs hother hrm] at hf
    exact absurd hf (by simp)
  · obtain ⟨b, cta, rfl, -⟩ := record_table hpre hX hc hr htm ha hrm
    exact hp (record_published hpre hX hc hr htm ha hinit hpub b cta hrm)
  · obtain ⟨g, k⟩ := i
    obtain ⟨b, rfl, -⟩ := hc.init_site (Frame.lt_of_get hX hi) hi
    have hoff := off_le b
    obtain ⟨hsp, -, hlo, hhi⟩ := hlm
    simp only [FBar.loc] at hsp hlo hhi
    obtain ⟨-, hreg⟩ := hplaced e a l (.inl ⟨w, hint⟩) hla hsp
    unfold InRegions InBase InStatsArea InStaging InQRing InKvRing at hreg
    rcases hreg with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> omega
  · exact not_cpAsyncOverlap_of_none (fun i s h _ => hcopy i s h) h
  · exact not_maskedRangeUnalloc_of_none (fun i s _ h _ => hcopy i s h) h

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety

/-! # `TensorUnsafe`: the tensor loads

Every tensor load is a loader lane's copy on a ring full barrier of its pair's even CTA
(`AsyncFacts.copy_ring`, `RingFacts.issue`), the copy `copySpec` of its earlier copies there
(`RingCopies.copy`). Then:

* **Every written byte has content** (ERR-TENSOR-FILL-VALUE, `no_tensorUnsafe`): the box is
  inside its map (`load_in_bounds`), so every slot's source is a global byte and the write copies
  the byte read (`write_byte`).
* **The mbarrier operand is initialized and published to the issue** (`load_initPublished`, a
  case of `MbarUninit`): the copy comes after the start, so the barrier is initialized
  (`InitsExist`), and the initialization is published to the events of its cluster after the
  start (`InitsPublished`).
* **The box starts aligned**: at head-dimension column 0 or 64 of f16 elements, a multiple of 16
  bytes (`copy_aligned`); the load's thread rule checks it. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof PTX.PCC TensorDescriptor PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A box of an f16 map at column `64 x` starts 16-byte aligned. -/
theorem tile_aligned {d : Descriptor 3} (hf : d.format = .f16) (x : Nat) (y z w : Int) :
    BoxAligned d ![((64 * x : Nat) : Int), y, z, w] := by
  unfold BoxAligned
  simp only [hf, Format.bytes, Matrix.cons_val_zero]
  omega

/-- The ring barrier, copy and use of a tensor load. -/
theorem load_source (hX : Consistent L kernel asms mem0 X) (hr : RingFacts L X)
    (hcp : RingCopies P L X) (ha : AsyncFacts P L X) {g k pc a : Nat} {sp : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩) :
    ∃ b : FBar, b.isFull ∧ sp.mbar = b.loc L (pairBase L g) ∧
      sp = copySpec P L g b (((X.tr g).take k).countP (issuesTo (b.loc L (pairBase L g)))) := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨b, c, hring, hm⟩ := ha.copy_ring he
  obtain ⟨hfull, rfl, -⟩ := hr.issue hg he hm hring
  exact ⟨b, hfull, hm, hcp.copy hg he hm hfull⟩

/-- Every byte a tensor load writes is a representable byte. -/
theorem write_byte (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RingFacts L X) (hcp : RingCopies P L X) (ha : AsyncFacts P L X)
    (hco : CoordsInRange P L) {i : EvId} {o : TensorCopy.Observation} (hobs : X.tensor i = some o)
    {slot : TensorTransfer.Slot o.spec.descriptor} {content : TensorCopy.Content}
    (hw : o.effects.write slot = some content) : content.byte ≠ none := by
  obtain ⟨⟨address, pc, he⟩, hok, -, -⟩ := hX.tensor i o hobs
  have hin := load_in_bounds hpre hX hr hcp ha hco he
  have hga : o.spec.globalAddress slot ≠ none := by
    intro hn
    apply hin
    refine ⟨slot, fun hb => ?_⟩
    unfold TensorBox.globalAddress TensorTransfer.globalAddress TensorAddress.lookup at hn
    split at hn
    · cases hn
    · rename_i hne
      exact hne ⟨hb, by simp [geometry]⟩
  have hwr := hok.writes slot content hw
  unfold TensorCopy.source at hwr
  obtain ⟨addr, hs⟩ := Option.ne_none_iff_exists'.mp hga
  rw [hs] at hwr
  obtain ⟨byte, -, rfl⟩ := hwr
  simp [TensorCopy.Content.byte]

/-- **A tensor load's mbarrier is initialized, and the initialization is published to the
load.** -/
theorem load_initPublished (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RingFacts L X) (hcp : RingCopies P L X) (ha : AsyncFacts P L X) (hc : ClusterFacts L X)
    (hex : InitsExist L X) (hpub : InitsPublished L X) {g k pc address : Nat}
    {s : TensorCopy.Spec} (he : X.get (g, k) = some ⟨pc, .tensorIssue address s⟩) :
    ∃ i count, X.MbInit i s.mbar count ∧ InitPublished L X i (g, k) s.mbar := by
  have hgr := hpre.grid
  obtain ⟨b, -, hm, -⟩ := load_source hX hr hcp ha he
  obtain ⟨⟨g0, a0⟩, pci, n, hi⟩ := hex b (cta := pairBase L g) he (by simp [PreKind])
    (by simp) (by rw [pairBase]; omega)
  refine ⟨_, _, ⟨pci, by rw [hm]; exact hi⟩, ?_⟩
  rw [hm]
  have hc0 : ctaOf L g0 = pairBase L g := by
    obtain ⟨b', hm', -⟩ := hc.init_site (Frame.lt_of_get hX hi) hi
    exact (FBar.loc_inj hm').2.symm
  exact hpub hi he (by simp [PreKind]) (by simp) (by
    rw [clusterOf_eq hpre, clusterOf_eq hpre, hc0, pairBase]
    omega)

/-- **No tensor load writes a byte without content.** -/
theorem no_tensorUnsafe (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hr : RingFacts L X) (hcp : RingCopies P L X) (ha : AsyncFacts P L X)
    (hco : CoordsInRange P L) : ¬ TensorUnsafe X := by
  rintro ⟨i, o, slot, content, hobs, hw, hbyte⟩
  exact write_byte hpre hX hr hcp ha hco hobs hw hbyte

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety

/-! # `SharedLifetimeUnsafe`: every use of a CTA's shared memory

ERR-SHARED-LIFETIME asks of every use of a CTA's shared memory (`SharedUse`) that the CTA started
before a use from another CTA, and that the use completes before an exit of the CTA once the CTA has
exited. The kernel's uses, by the table's rows (`use_ok`):

* **Places.** A thread's accesses are of its own CTA (`AsyncFacts.access_own`); its mbarrier
  operations and a commit's targets name a barrier of its pair (`mbar_pair`); a tensor load writes
  its loader's CTA and completes on the pair's even CTA (`load_source`); a tensor store reads its
  own CTA (`store_base`); an MMA's operands are in its pair (`mma_pair`). The kernel has no linear
  copy or prefetch, `cp.async.mbarrier.arrive`, CLC request, Tensor Core copy or tensor prefetch.
  Every use of another CTA is of the issuer's cluster, by an event after the start, so the cluster
  start shows the CTA started (`PeersStarted`, the cluster start's `ClusterStart.peer_started`).
* **Own-CTA thread instructions** precede their thread's exit (`SharedFinished.of_thread`).
* **Tensor stores' source reads** are observed by the lane's `cp.async.bulk.wait_group.read`
  (`StoreSrc`), which guards the lane's exit (`store_reads_finished`).
* **The rest** are the protocols' chains (named premises): a thread's use of the other CTA of its
  pair (remote arrivals, the leader's commit issue: the TMEM-release handshake chain,
  `PeerThreadFinished`); a tensor load's writes and completion (`CopyFinished`); an MMA's
  completion (`MmaFinished`, whose operand reads finish with it); a commit's arrive-ons
  (`CommitFinished`: observed by the consumers' waits, the last Q0-empty arrive-on through the
  commit-order assumption, `SharedFinished.of_commitNext`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof PTX.PCC AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### Premises -/

/-- Every CTA of the cluster of an event after the start started before its issue (the cluster
start's `ClusterStart.peer_started`). -/
@[expose] def PeersStarted (L : Launch) (X : Execution) : Prop :=
  ∀ {g j : Nat} {ev : Event}, X.get (g, j) = some ev → ¬ PreKind ev.kind →
    (∀ f, ev.kind ≠ .ub f) → ∀ {owner : Nat}, owner < L.grid →
      L.clusterOfCta owner = clusterOf L g → ∀ (e : Ref), e.issuer = (g, j) →
        PeerSharedStarted L kernel asms X e owner

/-- A thread instruction's use of the other CTA of its pair completes before an exit of that CTA
(the TMEM-release handshake chain: the remote arrivals of the softmax, correction and MMA warps and
the leader's commit issue precede `bar.sync 2` and the handshake into the other CTA's MMA warp's
exit). -/
@[expose] def PeerThreadFinished (L : Launch) (X : Execution) : Prop :=
  ∀ (i : EvId) (c : Nat), SharedUse L X (.thread i) c → c ≠ ctaOf L i.1 → CtaExited L X c →
    SharedFinished L kernel asms X (.thread i) c

/-- A tensor load's writes complete before an exit of the destination CTA, and its completion
before an exit of the mbarrier's CTA (observed by the leader MMA warp's full-barrier waits). -/
@[expose] def CopyFinished (L : Launch) (X : Execution) : Prop :=
  ∀ i a (s : TensorCopy.Spec), X.TensorIssue i a s →
    (∀ x y k, (TensorTransfer.slotAt s.descriptor x y k).isSome → CtaExited L X s.sharedBase.cta →
      SharedFinished L kernel asms X (.async i (.write (.load x y k))) s.sharedBase.cta) ∧
    (CtaExited L X s.mbar.cta →
      SharedFinished L kernel asms X (.async i (.notify .load)) s.mbar.cta)

/-- An MMA's completion precedes an exit of each CTA holding its operands (its commit observed by
the softmax's and correction's waits in both CTAs). -/
@[expose] def MmaFinished (L : Launch) (X : Execution) : Prop :=
  ∀ i d (s : TcMma.OperandSpec) acc mask (c : Nat), X.MmaIssue i d s acc mask →
    (c = s.lowCta ∨ c = s.highCta) → CtaExited L X c →
      SharedFinished L kernel asms X (.async i .mmaDone) c

/-- A commit's arrive-on completes before an exit of the target barrier's CTA (observed by the
consumers' waits; the last Q0-empty arrive-on by the commit-order assumption,
`SharedFinished.of_commitNext`). -/
@[expose] def CommitFinished (L : Launch) (X : Execution) : Prop :=
  ∀ i (s : TcCommit.Spec) rank (m : Loc), X.Commit i s → TcCommit.target s rank = some m →
    CtaExited L X m.cta → SharedFinished L kernel asms X (.async i (.tcNotify rank)) m.cta

/-! ### Discharged rows -/

/-- A use of a CTA of the issuer's pair, by an event after the start, follows the CTA's start. -/
theorem started_of (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hst : PeersStarted L X) {e : Ref} {ev : Event} (he : X.get e.issuer = some ev)
    (hk : ¬ PreKind ev.kind) (hub : ∀ f, ev.kind ≠ .ub f) {c : Nat}
    (hc : c / 2 = ctaOf L e.issuer.1 / 2) : PeerSharedStarted L kernel asms X e c := by
  have hgr := hpre.grid
  generalize hi : e.issuer = i at he hc
  obtain ⟨g, j⟩ := i
  change c / 2 = ctaOf L g / 2 at hc
  have := cta_lt (Frame.lt_of_get hX he)
  refine hst he hk hub (by omega) ?_ e hi
  rw [clusterOf_eq hpre]
  simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster]
  exact hc

/-- **A tensor store's source reads finish before its lane's exit**: the lane's later
`wait_group.read` observes their completion and guards its exit. -/
theorem store_reads_finished (hX : Consistent L kernel asms mem0 X) (ho : OutputFacts L X)
    {g k a : Nat} {s : TensorStore.Spec} (hi : X.TensorStoreIssue (g, k) a s)
    (hx : CtaExited L X (ctaOf L g)) :
    SharedFinished L kernel asms X (.async (g, k) .readsDone) (ctaOf L g) := by
  obtain ⟨pc, he⟩ := hi
  have hg := Frame.lt_of_get hX he
  obtain ⟨-, st, -, -, -, -, -, hwaits⟩ := ho.store_tma hg he
  obtain ⟨pcx, hl⟩ := hx g hg rfl
  have hlast : (X.tr g)[(X.tr g).length - 1]? = some ⟨pcx, .exit⟩ := by
    rw [List.getLast?_eq_getElem?] at hl; exact hl
  have hkl : k < (X.tr g).length :=
    (List.getElem?_eq_some_iff.mp (show (X.tr g)[k]? = _ from he)).1
  have hkx : k < (X.tr g).length - 1 := by
    rcases Nat.lt_or_ge k ((X.tr g).length - 1) with h | h
    · exact h
    · have heq : k = (X.tr g).length - 1 := by omega
      have he' : (X.tr g)[k]? = _ := he
      rw [heq, hlast] at he'
      cases he'
  obtain ⟨w, -, hwx, hwait, -⟩ := hwaits _ pcx hkx (.inl hlast)
  have hq : Part.readsDone ∈ GroupWaitStages X (g, k) (.bulk .read) := by
    simp [GroupWaitStages, he]
  have hpres : X.AsyncPresent (g, k) .readsDone :=
    Step.BulkWait.stages_of_returned hX hwait (by simp only; omega) _ hq
  obtain ⟨pcw, n, hgw, -⟩ := id hwait
  exact SharedFinished.of_observer_exit (finish := (g, (X.tr g).length - 1)) hpres
    (Step.BulkWait.witness_of_waitsFor hwait hq hpres)
    (Resumes.of_blocking hgw (b := false) rfl ⟨rfl, hwx, show _ < (X.tr g).length by omega⟩)
    ⟨hg, rfl, pcx, hlast⟩

/-- A thread instruction other than an exit, of a CTA, is finished once that CTA exited; one of
another CTA of the pair by the premise. -/
theorem thread_finished (hX : Consistent L kernel asms mem0 X) (hpeer : PeerThreadFinished L X)
    {i : EvId} {c : Nat} (hu : SharedUse L X (.thread i) c) {ev : Event} (he : X.get i = some ev)
    (hne : ∀ pc, ev ≠ ⟨pc, .exit⟩) (hx : CtaExited L X c) :
    SharedFinished L kernel asms X (.thread i) c := by
  by_cases hown : c = ctaOf L i.1
  · exact SharedFinished.of_thread hX.outside he hne hown.symm hx
  · exact hpeer i c hu hown hx

/-- The record an object action describes. -/
@[expose] def actionRecord (e : Ref) (act : Action) : Record Ref :=
  { id := e, action := act, reply := { state := none }, fault := none }

/-! ### The table -/

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) (hr : RingFacts L X)
    (hcp : RingCopies P L X) (htm : TmemFacts L X) (hs : ScoreFacts L X) (ho : OutputFacts L X)
    (hcf : ClusterFacts L X) (ha : AsyncFacts P L X) (hst : PeersStarted L X)
    (hpeer : PeerThreadFinished L X) (hcopy : CopyFinished L X) (hmma : MmaFinished L X)
include hpre hX hr hcp htm hs ho hcf ha hst hpeer hcopy hmma

/-- **Every use of a CTA's shared memory is safe**: a use of another CTA follows that CTA's start,
and a use of an exited CTA finished before one of its exits. -/
theorem use_ok (hcommit : CommitFinished L X) {e : Ref} {c : Nat} (huse : SharedUse L X e c) :
    (c ≠ ctaOf L e.issuer.1 → PeerSharedStarted L kernel asms X e c) ∧
      (CtaExited L X c → SharedFinished L kernel asms X e c) := by
  have pairOf : ∀ {i : EvId} {m : Loc}, X.UsesMbar i m → m.cta / 2 = ctaOf L i.1 / 2 := by
    intro i m hu
    obtain ⟨b, c', rfl, hc'⟩ := ha.mbar_pair hu
    exact hc'
  have hu0 := huse
  rcases huse with ⟨hpres, ⟨a, w, hint, hsp, hcta⟩ | ⟨addr, act, hact⟩⟩ |
      ⟨i, s, rfl, hc, hgrp⟩ | ⟨i, address, s, x, y, k, rfl, hi, hsl, hcta⟩ |
      ⟨i, address, s, rfl, hi, hcta⟩ | ⟨i, p, rfl, hfin, hsu⟩
  · -- an access of the owner's shared memory
    rcases e with ⟨g, k⟩ | ⟨i, p⟩
    · have hown : c = ctaOf L g := hcta ▸ ha.access_own hint hsp
      exact ⟨fun h => absurd hown h, fun hx => SharedFinished.of_access hX.outside hint
        hown.symm hx⟩
    · cases p with
      | mmaRead isB idx =>
        obtain ⟨-, -, hfp⟩ := hint
        rcases hfp with ⟨d, sp, acc, mask, hmi, hbl⟩ | ⟨c', k', cta, hcpi, -⟩
        · have hlh := TcMma.OperandSpec.byteLoc_cta hbl
          rw [hcta] at hlh
          obtain ⟨pc, hget⟩ := hmi
          obtain ⟨h1, h2⟩ := ha.mma_pair ⟨pc, hget⟩
          refine ⟨fun _ => started_of (e := .async i (.mmaRead isB idx)) hpre hX hst hget
            (by simp [PreKind]) (by simp) (by rcases hlh with rfl | rfl <;> assumption),
            fun hx => ?_⟩
          have hf := hmma i d sp acc mask c ⟨pc, hget⟩ hlh hx
          exact SharedFinished.of_stage (j := i) (q := .mmaDone) hpres
            (.inr ⟨rfl, rfl, rfl, hpres, hf.1⟩) hf
        · exact (hs.no_cp _ _ hcpi).elim
      | readStore x y k =>
        obtain ⟨-, sp, addr, hti, hl, -⟩ := hint
        have hb := ha.store_base hti
        simp only [TensorStore.readLoc, Option.map_eq_some_iff] at hl
        obtain ⟨slot, -, hl⟩ := hl
        have hown : c = ctaOf L i.1 := by rw [← hcta, ← hl, ← hb]; rfl
        refine ⟨fun h => absurd hown h, fun hx => ?_⟩
        obtain ⟨g, j⟩ := i
        rw [hown] at hx ⊢
        have hf := store_reads_finished hX ho hti hx
        exact SharedFinished.of_stage (j := (g, j)) (q := .readsDone) hpres
          (.inr ⟨rfl, rfl, rfl, hpres, hf.1⟩) hf
      | readLoad x y k =>
        obtain ⟨-, sp, addr, -, hl, -⟩ := hint
        rw [Execution.tensor_readLoc_global hl] at hsp
        cases hsp
      | readPrefetch x y k =>
        obtain ⟨-, sp, addr, -, hl, -⟩ := hint
        rw [TensorTransfer.sourceLoc_global hl] at hsp
        cases hsp
      | readCopy =>
        obtain ⟨-, ⟨s, ⟨pc, hget⟩, -⟩ | ⟨pc, hget⟩⟩ := hint
        · exact (htm.no_bulk hget).elim
        · exact (htm.no_prefetch hget).elim
      | writeStore x y k =>
        obtain ⟨-, sp, addr, -, hl, -⟩ := hint
        rw [Execution.store_writeLoc_global hl] at hsp
        cases hsp
      | oldStore x y k =>
        obtain ⟨-, sp, addr, -, -, hl, -⟩ := hint
        rw [Execution.store_writeLoc_global hl] at hsp
        cases hsp
      | writeLoad x y k =>
        obtain ⟨-, sp, addr, hti, hl, -⟩ := hint
        obtain ⟨pc, hget⟩ := hti
        obtain ⟨g, j⟩ := i
        obtain ⟨b, -, -, hsp'⟩ := load_source hX hr hcp ha hget
        simp only [TensorCopy.writeLoc, Option.map_eq_some_iff] at hl
        obtain ⟨slot, hslot, hl⟩ := hl
        have hloc : (sp.sharedLoc slot).cta = sp.sharedBase.cta := rfl
        have hown : c = ctaOf L g := by
          rw [← hcta, ← hl, hloc, hsp']
          rfl
        refine ⟨fun h => absurd hown h, fun hx => ?_⟩
        have hb : sp.sharedBase.cta = c := by rw [hsp', hown]; rfl
        rw [← hb] at hx ⊢
        exact (hcopy _ _ _ ⟨pc, hget⟩).1 x y k (by simp [hslot]) hx
      | writeCta c' =>
        obtain ⟨-, s, tg, ⟨pc, hget⟩, -⟩ := hint
        exact (htm.no_clc hget).elim
      | writeCopy =>
        obtain ⟨-, s, ⟨pc, hget⟩, -⟩ := hint
        exact (htm.no_bulk hget).elim
      | writeElem j =>
        obtain ⟨-, s, ⟨pc, hget⟩, -⟩ := hint
        exact (htm.no_bulk hget).elim
      | oldElem j =>
        obtain ⟨-, s, r, ⟨pc, hget⟩, -⟩ := hint
        exact (htm.no_bulk hget).elim
      | _ => exact hint.2.elim
  · -- an action on a barrier of the owner
    have hsrc := objectAction_source (r := actionRecord e act) hact
    simp only [actionRecord] at hsrc
    cases hsrc with
    | @init g j pc n hid he ha' =>
      subst hid
      obtain ⟨b, hm, -⟩ := hcf.init_site (Frame.lt_of_get hX he) he
      have hown : c = ctaOf L g := congrArg Loc.cta hm
      exact ⟨fun h => absurd hown h,
        fun hx => SharedFinished.of_thread hX.outside he (fun _ h => by cases h) hown.symm hx⟩
    | inval hid he _ => exact (htm.no_inval he).elim
    | @arrive g j pc tx n rel sc hid he ha' =>
      subst hid
      have hc' : c / 2 = ctaOf L g / 2 := pairOf (.inl ⟨tx, n, rel, sc, pc, he⟩)
      exact ⟨fun _ => started_of (e := .thread (g, j)) hpre hX hst he (by simp [PreKind])
        (by simp) hc',
        fun hx => thread_finished hX hpeer hu0 he (fun _ h => by cases h) hx⟩
    | @wait g j pc q ok acq sc hid he ha' =>
      subst hid
      have hc' : c / 2 = ctaOf L g / 2 :=
        pairOf (.inr (.inr (.inr (.inr (.inl ⟨pc, q, ok, acq, sc, he⟩)))))
      exact ⟨fun _ => started_of (e := .thread (g, j)) hpre hX hst he (by simp [PreKind])
        (by simp) hc',
        fun hx => thread_finished hX hpeer hu0 he (fun _ h => by cases h) hx⟩
    | @tensor i pc a sp hid he hm ha' =>
      subst hid
      obtain ⟨g, j⟩ := i
      obtain ⟨b, -, hmb, -⟩ := load_source hX hr hcp ha he
      have hc' : c / 2 = ctaOf L g / 2 := by
        have := congrArg Loc.cta (hm.symm.trans hmb)
        simp only [FBar.loc] at this
        rw [this, pairBase]
        omega
      have hcm : sp.mbar.cta = c := by rw [hm]
      refine ⟨fun _ => started_of (e := .async (g, j) (.notify .load)) hpre hX hst he
        (by simp [PreKind]) (by simp) hc', fun hx => ?_⟩
      rw [← hcm] at hx ⊢
      exact (hcopy _ _ _ ⟨pc, he⟩).2 hx
    | increment hid he _ => exact (htm.no_arriveOn he).elim
    | arriveOn hid he _ _ _ => exact (htm.no_arriveOn he).elim
    | bulk hid he _ _ _ => exact (htm.no_bulk he).elim
    | @commit i pc sp rank hid he htg ha' =>
      subst hid
      have hc' : c / 2 = ctaOf L i.1 / 2 :=
        pairOf (.inr (.inr (.inr (.inl ⟨sp, rank, ⟨pc, he⟩, htg⟩))))
      refine ⟨fun _ => started_of (e := .async i (.tcNotify rank)) hpre hX hst he
        (by simp [PreKind]) (by simp) hc', fun hx => ?_⟩
      exact hcommit i sp rank _ ⟨pc, he⟩ htg hx
    | clc hid he _ _ _ => exact (htm.no_clc he).elim
  · -- a commit's issue, in each CTA of its group
    obtain ⟨pc, he⟩ := hc
    obtain ⟨⟨-, -, h3⟩, -⟩ := hgrp
    have hc' : c / 2 = ctaOf L i.1 / 2 := by
      simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster] at h3
      exact h3.symm
    exact ⟨fun _ => started_of (e := .thread i) hpre hX hst he (by simp [PreKind]) (by simp) hc',
      fun hx => thread_finished hX hpeer hu0 he (fun _ h => by cases h) hx⟩
  · -- a tensor load's write, in its loader's CTA
    obtain ⟨g, j⟩ := i
    obtain ⟨pc, he⟩ := hi
    obtain ⟨b, -, -, hsp'⟩ := load_source hX hr hcp ha he
    have hown : c = ctaOf L g := by rw [← hcta, hsp']; rfl
    refine ⟨fun h => absurd hown h, fun hx => ?_⟩
    rw [← hcta] at hx ⊢
    exact (hcopy _ _ _ ⟨pc, he⟩).1 x y k hsl hx
  · -- a tensor store's source reads, in its lane's CTA
    obtain ⟨g, j⟩ := i
    have hown : c = ctaOf L g := by rw [← hcta]; exact ha.store_base hi
    refine ⟨fun h => absurd hown h, fun hx => ?_⟩
    rw [hown] at hx ⊢
    exact store_reads_finished hX ho hi hx
  · -- the final stage of an operation
    rcases hfin with ⟨s, m, ⟨pc, hget⟩, -, rfl⟩ | ⟨s, ⟨pc, hget⟩, -, rfl⟩ |
        ⟨m, noinc, ⟨pc, hget⟩, rfl⟩ | ⟨-, rfl⟩ | ⟨s, tg, c', ⟨pc, hget⟩, -, rfl⟩ |
        ⟨a, s, -, rfl⟩ | ⟨a, s, -, rfl⟩ | ⟨s, rank, m, -, -, rfl⟩
    · exact (htm.no_bulk hget).elim
    · exact (htm.no_bulk hget).elim
    · exact (htm.no_arriveOn hget).elim
    · -- an MMA's completion, in each CTA of its operands
      rcases hsu with ⟨d, s, acc, mask, ⟨pc, he⟩, hlh⟩ | ⟨cp, hcpi, -⟩
      · obtain ⟨h1, h2⟩ := ha.mma_pair ⟨pc, he⟩
        exact ⟨fun _ => started_of (e := .async i .mmaDone) hpre hX hst he (by simp [PreKind])
          (by simp) (by rcases hlh with rfl | rfl <;> assumption),
          fun hx => hmma i d s acc mask c ⟨pc, he⟩ hlh hx⟩
      · exact (hs.no_cp _ _ hcpi).elim
    · exact (htm.no_clc hget).elim
    · -- a tensor load's completion, on the pair's even CTA
      obtain ⟨address, s, ⟨pc, he⟩, -, hcta⟩ := hsu
      obtain ⟨g, j⟩ := i
      obtain ⟨b, -, hmb, -⟩ := load_source hX hr hcp ha he
      have hc' : c / 2 = ctaOf L g / 2 := by
        rw [← hcta, hmb]
        simp only [FBar.loc, pairBase]
        omega
      refine ⟨fun _ => started_of (e := .async (g, j) (.notify .load)) hpre hX hst he
        (by simp [PreKind]) (by simp) hc', fun hx => ?_⟩
      rw [← hcta] at hx ⊢
      exact (hcopy _ _ _ ⟨pc, he⟩).2 hx
    · exact hsu.elim
    · -- a commit's arrive-on, at its target's CTA
      obtain ⟨s, m, ⟨pc, he⟩, htg, hcta⟩ := hsu
      have hc' : c / 2 = ctaOf L i.1 / 2 := by
        rw [← hcta]
        exact pairOf (.inr (.inr (.inr (.inl ⟨s, rank, ⟨pc, he⟩, htg⟩))))
      refine ⟨fun _ => started_of (e := .async i (.tcNotify rank)) hpre hX hst he
        (by simp [PreKind]) (by simp) hc', fun hx => ?_⟩
      rw [← hcta] at hx ⊢
      exact hcommit i s rank m ⟨pc, he⟩ htg hx

/-- **No use of a CTA's shared memory is unsafe.** -/
theorem no_sharedLifetimeUnsafe (hcommit : CommitFinished L X) :
    ¬ SharedLifetimeUnsafe L kernel asms X := by
  rintro ⟨e, owner, huse, ⟨h1, h2⟩ | ⟨h3, h4⟩⟩
  · exact h2 ((use_ok hpre hX hr hcp htm hs ho hcf ha hst hpeer hcopy hmma hcommit huse).1 h1)
  · exact h4 ((use_ok hpre hX hr hcp htm hs ho hcf ha hst hpeer hcopy hmma hcommit huse).2 h3)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety


/-! # Poll guards, warp-divergence safety, and `tcgen05` collective agreement -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof PTX.Assumption PTX.V5

noncomputable section

set_option maxRecDepth 100000

/-- Every guarded `bra.uni` or aligned instruction is the branch of a wait loop on the poll
right before it, and every poll is followed by its branch. -/
theorem poll_guards : V5.Domain.pollGuardsOk kernel = true := by decide +kernel

/-- The listed poll sites are exactly the kernel's guarded `bra.uni` instructions
(`Assumptions.pollAgreeSites`). -/
private theorem pollAgreeSites_eq :
    Assumptions.pollAgreeSites = (kernel.code.zipIdx.filter (fun p => match p.1 with
      | ⟨some _, .bra _ true⟩ => true
      | _ => false)).map (·.2) := by
  decide +kernel

/-- A poll branch is a guarded `bra.uni`. -/
private theorem pollBranch_bra {K : Kernel} {pc : Nat} (h : V5.pollBranch K pc = true) :
    ∃ dst neg tgt, K.code[pc]? = some ⟨some (dst, neg), .bra tgt true⟩ := by
  unfold V5.pollBranch at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨-, hm⟩ := h
  split at hm
  · rename_i p neg tgt dst base off par acq sc hc hp
    exact ⟨p, neg, tgt, hc⟩
  · cases hm

/-- An assumption without local rules keeps `RulesFrame`. -/
private theorem rulesFrame_cons_none {a : Assumption} {A : List Assumption}
    (ha : ∀ L g t op, a.localRule L g t op = none) (h : RulesFrame A) :
    RulesFrame (a :: A) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · intro L g t op t' hr
    rw [ha] at hr
    cases hr
  · exact h b hb

/-- Every poll branch is a site of `Assumptions.pollAgree`: the sites are all the guarded
`bra.uni` positions (`Assumptions.pollAgreeSites_ops`). -/
theorem poll_selected : ∀ pc, V5.pollBranch kernel pc = true →
    Assumptions.all.any (·.uniPoll pc) = true := by
  intro pc hpc
  obtain ⟨dst, neg, tgt, hcb⟩ := pollBranch_bra hpc
  have hm : pc ∈ Assumptions.pollAgreeSites := by
    rw [pollAgreeSites_eq]
    exact List.mem_map.mpr ⟨(_, pc), List.mem_filter.mpr
      ⟨List.mem_zipIdx_iff_getElem?.mpr hcb, rfl⟩, rfl⟩
  rw [Assumptions.all_uniPoll]
  exact List.contains_iff_mem.mpr hm

/-- The software `exp2` segments stop off the poll branches. -/
theorem segStops : V5.Domain.segStopsOk kernel cuteExp2 Assumptions.swExp2Sites = true := by
  decide +kernel

/-- **Every local step of the kernel's assumptions lands at the next position or off the poll
branches.** -/
theorem local_lands {L : Launch} : V5.Domain.LocalLands kernel Assumptions.all L := by
  refine V5.Domain.LocalLands.of_rules
    (RulesFrame.idealReal (rulesFrame_cons_none (fun _ _ _ _ => rfl)
      (RulesFrame.approxExact ?_)))
    (.cons (.of_none fun _ _ _ => rfl) (.cons (.of_none fun _ _ _ => rfl)
      (.cons (.of_none fun _ _ _ => rfl) (.cons (V5.Domain.segmentExact_segLands segStops)
      (.cons V5.Domain.pairEvenAt_segLands ?_)))))
  · repeat' first | exact RulesFrame.nil | refine rulesFrame_cons_none (fun _ _ _ _ => rfl) ?_
  · repeat' first | exact .nil | refine .cons (.of_none fun _ _ _ => rfl) ?_

/-- **No warp-divergent execution**, given synchronized polls (polls of different objects
ordered in the execution-dependency order; polls of one object exempt by
`Assumptions.pollAgree`). -/
theorem no_warpDivergent {L : Launch} {X : Execution}
    (hsync : V5.PollSynced L kernel Assumptions.all X) :
    ¬ WarpDivergent L kernel Assumptions.all X :=
  V5.Domain.not_warpDivergent_synced poll_guards local_lands hsync

section

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **An event of a launched thread other than undefined behaviour fires from a state of its
machine.** -/
theorem live_of_get (ht : ThreadFacts L X) (hX : Consistent L kernel asms mem0 X) {g k : Nat}
    {e : Event} (he : X.get (g, k) = some e) (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    ∃ d, St L X g k = some (some d) :=
  Frame.event_state (C := code L) ht.sound hX ht.tracked he hub

/-- **Polls of one position by two lanes of a warp of different objects are ordered.** -/
theorem poll_synced (ht : ThreadFacts L X) (hX : Consistent L kernel asms mem0 X)
    (hw : WarpSyncFacts L X) : V5.PollSynced L kernel asms X := by
  obtain ⟨R, hR⟩ := hw.poll_round
  refine V5.pollSynced_of_rounds (warpKey L) R warpKey_eq (fun hg he => ?_)
    (fun pc h => poll_selected (pc + 1) h) hw.poll_order
  obtain ⟨d, hd⟩ := live_of_get ht hX he (by intro _ _ h; cases h)
  exact hR hg hd he

/-- **No warp-collective `tcgen05` mismatch**: two lanes of a warp at their `n`-th collective
event execute one instruction with the same operands (`tcgen05` divergence clause of
`AlignedMismatch`), and no lane of the warp exits before performing it (exit clause). -/
theorem no_tcMismatch (ht : ThreadFacts L X) (hX : Consistent L kernel asms mem0 X)
    (hw : WarpSyncFacts L X) :
    ¬ AlignedClass.tc.Divergent L kernel X ∧ ¬ AlignedClass.tc.Exited L kernel X := by
  obtain ⟨F, hF⟩ := hw.tc_seq
  obtain ⟨T, hlt, hex⟩ := hw.tc_count
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨g, kg⟩, ⟨h, kh⟩, n, pcg, pch, ke, kf, hsw, hgk, hhk, hge, hhe, hne⟩ :=
      (AlignedClass.divergent_tc_iff L).mp h
    obtain ⟨dg, hdg⟩ := live_of_get ht hX hge (by intro _ _ h; cases h)
    obtain ⟨dh, hdh⟩ := live_of_get ht hX hhe (by intro _ _ h; cases h)
    have h1 := hF (Frame.lt_of_get hX hge) hdg hge hgk
    have h2 := hF (Frame.lt_of_get hX hhe) hdh hhe hhk
    rw [warpKey_eq hsw, h2] at h1
    simp only [Prod.mk.injEq] at h1
    rcases hne with hne | hne
    · exact hne h1.1.symm
    · exact hne h1.2.symm
  · obtain ⟨⟨g, kg⟩, ⟨h, kh⟩, n, hsw, hgk, ⟨⟨pcx, hhx⟩, hle⟩⟩ :=
      (AlignedClass.exited_tc_iff L).mp h
    obtain ⟨ev, hev, hcoll⟩ := hgk.1
    obtain ⟨dg, hdg⟩ := live_of_get ht hX hev (by rintro pc f rfl; simp [isTcColl] at hcoll)
    have hn := hlt (Frame.lt_of_get hX hev) hdg hgk
    obtain ⟨dh, hdh⟩ := live_of_get ht hX hhx (by intro _ _ h; cases h)
    have hT := hex (Frame.lt_of_get hX hhx) hdh hhx
    rw [← warpKey_eq hsw] at hT
    have hsub : ((X.tr h).take kh).countP isTcColl ≤ (X.tr h).countP isTcColl :=
      (List.take_sublist _ _).countP_le
    simp only at hle hn hT
    omega

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety
