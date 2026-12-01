-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Kernel.Safety.Handoff
public import Lemmas.Protocol.BarTable
public import Lemmas.Protocol.StagingCounts
public import Lemmas.CtaBarrier.CtaBarrierFault
public import Lemmas.Execution.NoBarArrive
public import Lemmas.V5.Frame
public import Lemmas.Protocol.PairTmaRing.Hyp
public import Lemmas.Protocol.NamedBarMember
public import Lemmas.Protocol.CountNth
public import Lemmas.MBarrier.MBarrierInitOrder
public import Lemmas.Order.OrderBaseCausality
public import Core.MBarrier.InitPublication
public import Lemmas.Protocol.TmaSizedRing
public import Lemmas.Protocol.UnitRingGate
public import Lemmas.Protocol.GatedFaults
public import Lemmas.Protocol.UnitBlocker
public import Lemmas.Protocol.RegionOrder
public import Lemmas.Protocol.TmaUnits
public import Lemmas.Protocol.TmaUnitsFault
public import Lemmas.Protocol.TmaUnitsBlock
public import Lemmas.Protocol.PairTmaRing.Order
public import Lemmas.Protocol.LoadObserved

/-! # Buffer layout and barrier rings -/

section

public section

/-! # Names for the synchronization objects of one thread block of the FlashKDA kernel

The protocol layer talks about one thread block (a "CTA": 192 threads, six warps of 32) at a
time. This file only gives names; it proves nothing about the program.

* **Threads.** `thr L c tid` is thread `tid` of CTA `c`. The 128 *compute threads* are
  `tid < 128` (`computeThread`). Under the assumption `electZero` (a full-mask election elects
  lane 0) the three threads with a private job are fixed: the *init leader* `tid = 0` (it
  initializes the ten pipeline barriers), the *load leader* `tid = 128` (it initializes the state
  barrier and issues every asynchronous load of the copy engine, "TMA") and the *store leader*
  `tid = 160` (it issues every asynchronous store).
* **Memory barriers** ("mbarriers", `Bar`): eleven 8-byte objects at fixed offsets of the CTA's
  shared memory. `loadFull s` / `loadEmpty s` are the two barriers of stage `s < 3` of the load
  pipeline, `storeFull o` / `storeEmpty o` those of stage `o < 2` of the store pipeline, `state`
  guards the one-shot load of the initial state. `Bar.count` is the arrival count the barrier is
  initialized with, `Bar.gen` the number of `bar.sync 0` instructions its initializing thread
  (`Bar.owner`) executed before the initialization, `Bar.delta` the parity offset of its polls
  (1 when the first poll must pass on the fresh barrier).
* **Regions** of the CTA's shared memory: `InStateAcc` (the bf16 state, offsets `[0, 32768)`),
  `InUnion` (offsets `[32768, 98304)`: the FP32 state buffer, which shares its bytes with the
  three input buffers `InInput s` and the two output buffers `InOutput o`).
* **Tiles.** A CTA processes `T` tiles of 16 tokens (`T = 0` for an empty sequence). Tile `t`
  uses load stage `t % 3` and store stage `t % 2`; `uses n T s` is the number of tiles `t < T`
  with `t % n = s`, i.e. how often stage `s` of an `n`-stage pipeline is used.
* **Counts along a trace.** `bar0Before X e` is the number of `bar.sync 0` events of the thread
  of `e` before `e`; `bar0UpTo X e` counts `e` itself too. -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX

/-- The mbarrier objects named by an event. -/
@[expose]
def MbarOf : Event → Loc → Prop
  | ⟨_, .arrive m' _ _ _ _⟩, m | ⟨_, .asyncArrive m' _⟩, m | ⟨_, .wait m' _ _ _ _⟩, m
  | ⟨_, .mbInval m'⟩, m | ⟨_, .mbInit m' _⟩, m => m = m'
  | ⟨_, .copy s⟩, m => s.completion = .mbarrier m
  | ⟨_, .tc (.commit s)⟩, m => ∃ rank, TcCommit.target s rank = some m
  | ⟨_, .tensorIssue _ s⟩, m => s.mbar = m
  | ⟨_, .clcIssue s targets⟩, m => ∃ c ∈ targets, m = { s.mbar with cta := c }
  | _, _ => False

/-- **Every use of an mbarrier names it at its event** (`MbarOf`). -/
theorem usesMbar_mbarOf {X : Execution} {i : EvId} {m : Loc} (h : X.UsesMbar i m) :
    ∃ e, X.get i = some e ∧ MbarOf e m := by
  rcases h with ⟨tx, c, r, sc, pc, he⟩ | ⟨s, ⟨pc, he⟩, hc⟩ | ⟨n, pc, he⟩ |
    ⟨s, rank, ⟨pc, he⟩, ht⟩ | ⟨pc, q, ok, acq, sc, he⟩ | ⟨pc, he⟩ |
    ⟨addr, s, ⟨pc, he⟩, hm⟩ |
    ⟨s, targets, c, ⟨pc, he⟩, hc, hm⟩ | ⟨c, pc, he⟩
  · exact ⟨_, he, by simp only [MbarOf]⟩
  · exact ⟨_, he, by simp only [MbarOf]; exact hc⟩
  · exact ⟨_, he, by simp only [MbarOf]⟩
  · exact ⟨_, he, by simp only [MbarOf]; exact ⟨rank, ht⟩⟩
  · exact ⟨_, he, by simp only [MbarOf]⟩
  · exact ⟨_, he, by simp only [MbarOf]⟩
  · exact ⟨_, he, by simp only [MbarOf]; exact hm⟩
  · exact ⟨_, he, by simp only [MbarOf]; exact ⟨c, hc, hm⟩⟩
  · exact ⟨_, he, by simp only [MbarOf]⟩

/-- The footprint of a thread's memory operation: a read, an `nc` read, a write or an atomic. -/
@[expose]
def AccessOf : Event → Acc → Prop
  | ⟨_, .rd a' _⟩, a | ⟨_, .nc a' _⟩, a | ⟨_, .wr a' _⟩, a | ⟨_, .rmw a' _ _⟩, a => a = a'
  | _, _ => False

/-- **The footprints of the asynchronous operation an event issues** (`AsyncFootprint` read off
the issue): the bytes an MMA or a `tcgen05.cp` reads from shared memory, a tensor store's or a
tensor load's read and written bytes, a tensor prefetch's source bytes, a CLC response, a linear
copy's source, destination and elements, a bulk prefetch's footprint. -/
@[expose]
def AsyncOf : Event → Acc → Prop
  | ⟨_, .tc (.mma _ s _ _)⟩, a =>
    a.size = 1 ∧ ∃ isB : Bool, ∃ index, s.byteLoc (if isB then .b else .a) index = some a.loc
  | ⟨_, .tc (.cp c)⟩, a =>
    a.size = 1 ∧ ∃ k : Nat, ∃ cta index, c.ctas[k]? = some cta ∧
      TcCopy.byteLoc c.shape c.src cta index = some a.loc
  | ⟨_, .tensorStore _ s⟩, a => a.size = 1 ∧ ∃ x y k,
    TensorStore.readLoc s x y k = some a.loc ∨ TensorStore.writeLoc s x y k = some a.loc
  | ⟨_, .tensorIssue _ s⟩, a => a.size = 1 ∧ ∃ x y k,
    TensorCopy.readLoc s x y k = some a.loc ∨ TensorCopy.writeLoc s x y k = some a.loc
  | ⟨_, .tensorPrefetch _ s⟩, a => a.size = 1 ∧ ∃ x y k,
    TensorTransfer.sourceLoc s.descriptor s.origin s.rows x y k = some a.loc
  | ⟨_, .clcIssue s targets⟩, a =>
    ∃ c ∈ targets, a = { loc := { s.response with cta := c }, size := 16 }
  | ⟨_, .copy s⟩, a => s.src = a ∨ s.dst = a ∨ ∃ j : Nat, s.elems[j]? = some a
  | ⟨_, .bulkPrefetch a'⟩, a => a = a'
  | _, _ => False

/-- **Every footprint of an asynchronous stage is one its issuing event names.** -/
theorem asyncFootprint_asyncOf {X : Execution} {i : EvId} {p : AsyncCopy.Part} {a : Acc}
    (h : X.AsyncFootprint i p a) : ∃ e, X.get i = some e ∧ AsyncOf e a := by
  rcases p with sl | sl | sl | t | _ | _ | _ | r | ⟨isB, index⟩ | _ | _
  · -- read stages
    rcases sl with _ | ⟨x, y, k⟩ | ⟨x, y, k⟩ | c | ⟨x, y, k⟩ | j
    · rcases h with ⟨s, ⟨pc, he⟩, hsrc⟩ | ⟨pc, he⟩
      · exact ⟨_, he, by simp only [AsyncOf]; exact .inl hsrc⟩
      · exact ⟨_, he, by simp only [AsyncOf]⟩
    · obtain ⟨s, addr, ⟨pc, he⟩, hl, hs⟩ := h
      exact ⟨_, he, by simp only [AsyncOf]; exact ⟨hs, x, y, k, .inl hl⟩⟩
    · obtain ⟨s, addr, ⟨pc, he⟩, hl, hs⟩ := h
      exact ⟨_, he, by simp only [AsyncOf]; exact ⟨hs, x, y, k, .inl hl⟩⟩
    · exact h.elim
    · obtain ⟨s, addr, ⟨pc, he⟩, hl, hs⟩ := h
      exact ⟨_, he, by simp only [AsyncOf]; exact ⟨hs, x, y, k, hl⟩⟩
    · exact h.elim
  · -- write stages
    rcases sl with _ | ⟨x, y, k⟩ | ⟨x, y, k⟩ | c | ⟨x, y, k⟩ | j
    · obtain ⟨s, ⟨pc, he⟩, -, hd⟩ := h
      exact ⟨_, he, by simp only [AsyncOf]; exact .inr (.inl hd)⟩
    · obtain ⟨s, addr, ⟨pc, he⟩, hl, hs⟩ := h
      exact ⟨_, he, by simp only [AsyncOf]; exact ⟨hs, x, y, k, .inr hl⟩⟩
    · obtain ⟨s, addr, ⟨pc, he⟩, hl, hs⟩ := h
      exact ⟨_, he, by simp only [AsyncOf]; exact ⟨hs, x, y, k, .inr hl⟩⟩
    · obtain ⟨s, targets, ⟨pc, he⟩, hc, rfl⟩ := h
      exact ⟨_, he, by simp only [AsyncOf]; exact ⟨c, hc, rfl⟩⟩
    · exact h.elim
    · obtain ⟨s, ⟨pc, he⟩, hj⟩ := h
      exact ⟨_, he, by simp only [AsyncOf]; exact .inr (.inr ⟨j, hj⟩)⟩
  · -- old-value reads
    rcases sl with _ | ⟨x, y, k⟩ | ⟨x, y, k⟩ | c | ⟨x, y, k⟩ | j
    · exact h.elim
    · exact h.elim
    · obtain ⟨s, addr, ⟨pc, he⟩, -, hl, hs⟩ := h
      exact ⟨_, he, by simp only [AsyncOf]; exact ⟨hs, x, y, k, .inr hl⟩⟩
    · exact h.elim
    · exact h.elim
    · obtain ⟨s, r, ⟨pc, he⟩, -, hj⟩ := h
      exact ⟨_, he, by simp only [AsyncOf]; exact .inr (.inr ⟨j, hj⟩)⟩
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · obtain ⟨hs, ⟨d, s, ac, mask, ⟨pc, he⟩, hl⟩ | ⟨c, k, cta, ⟨pc, he⟩, -, hk, -, hl⟩⟩ := h
    · exact ⟨_, he, by simp only [AsyncOf]; exact ⟨hs, isB, index, hl⟩⟩
    · exact ⟨_, he, by simp only [AsyncOf]; exact ⟨hs, k, cta, _, hk, hl⟩⟩
  · exact h.elim
  · exact h.elim

/-- **The access an event makes or issues** (`Intent` read off the issuing event): a thread
access is the footprint of its event (`AccessOf`), an asynchronous stage one of the footprints of
the operation its event issues (`AsyncOf`). -/
theorem intent_issuer {X : Execution} {ref : AsyncCopy.Ref} {a : Acc} {w : Bool}
    (h : X.Intent ref a w) : ∃ e, X.get ref.issuer = some e ∧ (AccessOf e a ∨ AsyncOf e a) := by
  rcases ref with i | ⟨i, p⟩
  · rcases h with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨old, new, pc, he⟩
    · exact ⟨_, he, .inl (by simp only [AccessOf])⟩
    · exact ⟨_, he, .inl (by simp only [AccessOf])⟩
    · exact ⟨_, he, .inl (by simp only [AccessOf])⟩
  · obtain ⟨e, he, ha⟩ := asyncFootprint_asyncOf h.2
    exact ⟨e, he, .inr ha⟩

namespace ObjectInit

open AsyncCopy MBarrier

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}

/-- **A record's issuer names its object**, and an issuer that is an initialization of it
issued an initialization record. -/
theorem record_issuer (hX : Consistent L K A mem0 X) {o : Loc} {r : Record Ref}
    (hr : r ∈ X.objects o) :
    ∃ ev, X.get r.id.issuer = some ev ∧ MbarOf ev o ∧
      ((∃ c, ev.kind = .mbInit o c) → ∃ n, r.action = .init n) := by
  cases record_source hX.tma.2.2.1 hr with
  | init hid he ha => rw [hid]; exact ⟨_, he, rfl, fun _ => ⟨_, ha⟩⟩
  | inval hid he ha => rw [hid]; exact ⟨_, he, rfl, fun ⟨_, h⟩ => by cases h⟩
  | arrive hid he ha => rw [hid]; exact ⟨_, he, rfl, fun ⟨_, h⟩ => by cases h⟩
  | wait hid he ha => rw [hid]; exact ⟨_, he, rfl, fun ⟨_, h⟩ => by cases h⟩
  | increment hid he ha => rw [hid]; exact ⟨_, he, rfl, fun ⟨_, h⟩ => by cases h⟩
  | tensor hid he hm ha => rw [hid]; exact ⟨_, he, hm, fun ⟨_, h⟩ => by cases h⟩
  | arriveOn hid he hm hn ha => rw [hid]; exact ⟨_, he, hm.symm, fun ⟨_, h⟩ => by cases h⟩
  | bulk hid he hc hn ha => rw [hid]; exact ⟨_, he, hc, fun ⟨_, h⟩ => by cases h⟩
  | commit hid he ht ha => rw [hid]; exact ⟨_, he, ⟨_, ht⟩, fun ⟨_, h⟩ => by cases h⟩
  | clc hid he hm htg ha => rw [hid]; exact ⟨_, he, ⟨_, htg, hm⟩, fun ⟨_, h⟩ => by cases h⟩

/-- **An object initialized once, published to its other records, is initialized first.** -/
theorem initFirst_of_published (hX : Consistent L K A mem0 X) {m : Loc} {e : EvId} {c : Nat}
    (hinit : X.MbInit e m c) (hcount : validCount c)
    (hsite : ∀ i pc n, X.get i = some ⟨pc, .mbInit m n⟩ → i = e ∧ n = c)
    (hpub : ∀ s ∈ X.objects m, (∀ n, s.action ≠ .init n) → InitPublished L X e s.id.issuer m) :
    PairTmaRing.InitFirst X m c := by
  intro _ _
  obtain ⟨r0, h0, hid, ha, hf, -⟩ := init_record_success_of_unique_init hX hinit hcount
    (fun _ s _ hs ha => (BarTable.init_source_of_site hX hsite (List.mem_of_getElem? hs) ha).1)
    (fun _ s hs hnon => object_not_before_of_published hX ⟨c, hinit⟩
      (hpub s (List.mem_of_getElem? hs) hnon))
  refine ⟨r0, h0, ha, hf, fun q hq ⟨n, hqa⟩ => ?_⟩
  exact hX.record_eq hq (List.mem_of_getElem? h0)
    ((BarTable.init_source_of_site hX hsite hq hqa).1.trans hid.symm)

end ObjectInit
end PTX.Kernels.FlashKdaFwd.Protocol

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX

/-! ### Threads -/

/-- Thread `tid` of CTA `c`. -/
@[expose]
def thr (L : Launch) (c tid : Nat) : Nat := c * L.block + tid

/-- Compute thread `a` of CTA `c` (warps 0 to 3). -/
@[expose]
def computeThread (L : Launch) (c : Nat) (a : Fin 128) : Nat := thr L c a.val

/-- The thread of CTA `c` that initializes the ten pipeline barriers (lane 0 of warp 0). -/
@[expose]
def initLeader (L : Launch) (c : Nat) : Nat := thr L c 0

/-- The thread of CTA `c` that issues the asynchronous loads (lane 0 of warp 4). -/
@[expose]
def loadLeader (L : Launch) (c : Nat) : Nat := thr L c 128

/-- The thread of CTA `c` that issues the asynchronous stores (lane 0 of warp 5). -/
@[expose]
def storeLeader (L : Launch) (c : Nat) : Nat := thr L c 160

theorem thr_lt {L : Launch} {c tid : Nat} (hb : L.block = 192) (hc : c < L.grid)
    (ht : tid < 192) : thr L c tid < L.threads := by
  unfold thr Launch.threads
  rw [hb]
  nlinarith

theorem thr_div {L : Launch} {c tid : Nat} (hb : L.block = 192) (ht : tid < 192) :
    thr L c tid / L.block = c := by
  unfold thr
  rw [hb]
  omega

theorem thr_mod {L : Launch} {c tid : Nat} (hb : L.block = 192) (ht : tid < 192) :
    thr L c tid % L.block = tid := by
  unfold thr
  rw [hb]
  omega

/-- A launched thread is thread `g % 192` of CTA `g / 192`. -/
theorem thr_eq {L : Launch} (hb : L.block = 192) (g : Nat) :
    thr L (g / L.block) (g % L.block) = g := by
  unfold thr
  rw [hb]
  omega

theorem cta_lt {L : Launch} {g : Nat} (hb : L.block = 192) (hg : g < L.threads) :
    g / L.block < L.grid := by
  unfold Launch.threads at hg
  rw [hb] at hg ⊢
  exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hg)

/-- Two threads of CTA `c` are in one CTA. -/
theorem sameCta_thr {L : Launch} {c s t : Nat} (hb : L.block = 192) (hc : c < L.grid)
    (hs : s < 192) (ht : t < 192) : SameCta L (thr L c s) (thr L c t) :=
  ⟨thr_lt hb hc hs, thr_lt hb hc ht, by rw [thr_div hb hs, thr_div hb ht]⟩

theorem computeThread_inj (L : Launch) (c : Nat) : Function.Injective (computeThread L c) :=
  fun a b h => Fin.ext (by unfold computeThread thr at h; omega)

/-- A launched thread with `tid < 128` is a compute thread of its CTA. -/
theorem computeThread_of {L : Launch} {g c : Nat} (hb : L.block = 192) (hw : g % L.block < 128)
    (hc : c = g / L.block) : ∃ a, g = computeThread L c a :=
  ⟨⟨g % L.block, hw⟩, by subst hc; exact (thr_eq hb g).symm⟩

theorem computeThread_lt {L : Launch} {c : Nat} (hb : L.block = 192) (hc : c < L.grid)
    (a : Fin 128) : computeThread L c a < L.threads :=
  thr_lt hb hc (by have := a.isLt; omega)

theorem computeThread_div {L : Launch} {c : Nat} (hb : L.block = 192) (a : Fin 128) :
    computeThread L c a / L.block = c :=
  thr_div hb (by have := a.isLt; omega)

/-! ### The eleven mbarriers of a CTA -/

/-- The mbarriers of one CTA. -/
inductive Bar
  /-- Load pipeline, stage `s`: completed by the load leader's expect-tx arrival and the 70
  loads of a tile; polled by the 128 compute threads. -/
  | loadFull (s : Fin 3)
  /-- Load pipeline, stage `s`: completed by one arrival of each compute thread; polled by the
  load leader. -/
  | loadEmpty (s : Fin 3)
  /-- Store pipeline, stage `o`: completed by one arrival of each compute thread; polled by the
  store leader. -/
  | storeFull (o : Fin 2)
  /-- Store pipeline, stage `o`: completed by one arrival of the store leader; polled by the
  compute threads. -/
  | storeEmpty (o : Fin 2)
  /-- The barrier of the one-shot load of the initial state; polled by every thread. -/
  | state
@[expose] section
deriving instance DecidableEq for Bar
end

namespace Bar

/-- Offset of the barrier in the CTA's shared memory. -/
@[expose]
def off : Bar → Nat
  | loadFull s => 98304 + 8 * s.val
  | loadEmpty s => 98328 + 8 * s.val
  | storeFull o => 98352 + 8 * o.val
  | storeEmpty o => 98368 + 8 * o.val
  | state => 98384

/-- The arrival count of the barrier's initialization. -/
@[expose]
def count : Bar → Nat
  | loadFull _ => 1
  | loadEmpty _ => 128
  | storeFull _ => 128
  | storeEmpty _ => 1
  | state => 1

/-- How many `bar.sync 0` the initializing thread executed before it initializes the barrier:
the barrier is published to the other threads by the `bar.sync 0` with this ordinal. -/
@[expose]
def gen : Bar → Nat
  | loadFull _ | loadEmpty _ => 0
  | storeFull _ | storeEmpty _ => 1
  | state => 2

/-- Parity offset of the barrier's polls: a successful poll passes the parity of its thread's
earlier successful polls of the barrier plus this offset (CUTLASS starts a producer at phase 1,
so the first poll of an "empty" barrier passes on the fresh object). -/
@[expose]
def delta : Bar → Nat
  | loadEmpty _ | storeEmpty _ => 1
  | _ => 0

/-- The thread of CTA `c` that initializes the barrier. -/
@[expose]
def owner (L : Launch) (c : Nat) : Bar → Nat
  | state => loadLeader L c
  | _ => initLeader L c

/-- The barrier's location in CTA `c`. -/
@[expose]
def loc (L : Launch) (c : Nat) (b : Bar) : Loc := ⟨.shared, c, L.sharedBase + b.off⟩

theorem off_inj : ∀ {b b' : Bar}, b.off = b'.off → b = b' := by
  intro b b' h
  cases b <;> cases b' <;> simp only [off] at h <;>
    first
    | rfl
    | (congr 1; exact Fin.ext (by omega))
    | (exfalso; rename_i x y; have := x.isLt; have := y.isLt; omega)
    | (exfalso; rename_i x; have := x.isLt; omega)

theorem loc_inj {L : Launch} {c c' : Nat} {b b' : Bar} (h : b.loc L c = b'.loc L c') :
    b = b' ∧ c = c' := by
  simp only [loc, Loc.mk.injEq, true_and] at h
  exact ⟨off_inj (by omega), h.1⟩

theorem count_valid (b : Bar) : MBarrier.validCount b.count := by
  cases b <;> simp [count, MBarrier.validCount, MBarrier.limit]

theorem delta_le (b : Bar) : b.delta ≤ 1 := by cases b <;> simp [delta]

theorem owner_lt {L : Launch} {c : Nat} (hb : L.block = 192) (hc : c < L.grid) (b : Bar) :
    b.owner L c < L.threads := by
  cases b <;> exact thr_lt hb hc (by decide)

theorem owner_div {L : Launch} {c : Nat} (hb : L.block = 192) (b : Bar) :
    b.owner L c / L.block = c := by
  cases b <;> exact thr_div hb (by decide)

end Bar

/-! ### Regions of the CTA's shared memory -/

/-- Bytes `[lo, hi)` of the shared memory of CTA `c`, as offsets from the shared base. -/
@[expose]
def InShared (L : Launch) (c lo hi : Nat) (l : Loc) : Prop :=
  l.space = .shared ∧ l.cta = c ∧ L.sharedBase + lo ≤ l.addr ∧ l.addr < L.sharedBase + hi

/-- The bf16 state `state_acc`. -/
@[expose]
def InStateAcc (L : Launch) (c : Nat) : Loc → Prop := InShared L c 0 32768

/-- The union region: the FP32 state buffer, aliased by the input and output buffers. -/
@[expose]
def InUnion (L : Launch) (c : Nat) : Loc → Prop := InShared L c 32768 98304

/-- Input buffer of load stage `s`. -/
@[expose]
def InInput (L : Launch) (c s : Nat) : Loc → Prop :=
  InShared L c (32768 + 18048 * s) (32768 + 18048 * (s + 1))

/-- Output staging buffer of store stage `o`. -/
@[expose]
def InOutput (L : Launch) (c o : Nat) : Loc → Prop :=
  InShared L c (86912 + 4096 * o) (86912 + 4096 * (o + 1))

/-- The eleven mbarrier objects. -/
@[expose]
def InBars (L : Launch) (c : Nat) : Loc → Prop := InShared L c 98304 98392

theorem InInput.union {L : Launch} {c s : Nat} {l : Loc} (hs : s < 3) (h : InInput L c s l) :
    InUnion L c l := by
  simp only [InInput, InUnion, InShared] at h ⊢
  refine ⟨h.1, h.2.1, ?_, ?_⟩ <;> omega

theorem InOutput.union {L : Launch} {c o : Nat} {l : Loc} (ho : o < 2) (h : InOutput L c o l) :
    InUnion L c l := by
  simp only [InOutput, InUnion, InShared] at h ⊢
  refine ⟨h.1, h.2.1, ?_, ?_⟩ <;> omega

/-- An input buffer and an output buffer share no byte. -/
theorem input_output_apart {L : Launch} {c s o : Nat} {l : Loc} (hs : s < 3)
    (hi : InInput L c s l) (ho : InOutput L c o l) : False := by
  simp only [InInput, InOutput, InShared] at hi ho
  omega

/-! ### Tiles and uses -/

/-- The number of tiles `t < T` with `t % n = s`: how often stage `s` of an `n`-stage pipeline
is used by a CTA of `T` tiles. -/
@[expose]
def uses (n T s : Nat) : Nat := (T + n - 1 - s) / n

theorem uses_zero (n s : Nat) (hs : s < n) : uses n 0 s = 0 := by
  unfold uses
  exact Nat.div_eq_of_lt (by omega)

/-- Tile `t` is use `t / n` of stage `t % n`, and it is one of the stage's uses. -/
theorem div_lt_uses {n T t : Nat} (hn : 0 < n) (ht : t < T) : t / n < uses n T (t % n) := by
  unfold uses
  rw [Nat.lt_div_iff_mul_lt hn]
  have h1 := Nat.div_add_mod t n
  have h2 := Nat.mod_lt t hn
  have h3 : n * (t / n) = t / n * n := Nat.mul_comm _ _
  omega

/-! ### Counting `bar.sync 0` along a trace -/

/-- The `bar.sync 0` events of the thread of `e` before `e`. -/
@[expose]
def bar0Before (X : Execution) (e : EvId) : Nat :=
  ((X.tr e.1).take e.2).countP (Execution.isBarId 0)

/-- The `bar.sync 0` events of the thread of `e` up to and including `e`. -/
@[expose]
def bar0UpTo (X : Execution) (e : EvId) : Nat :=
  ((X.tr e.1).take (e.2 + 1)).countP (Execution.isBarId 0)

/-- The positions of the nine `bar.sync 0` instructions, in program order. -/
@[expose]
def bar0Pcs : List Nat := [85, 110, 379, 620, 621, 1402, 3113, 3775, 3834]

end PTX.Kernels.FlashKdaFwd.Protocol

/-! # Proxy fences and bulk-group waits: how a buffer changes hands

The copy engine ("TMA")
accesses shared memory through the *asynchronous proxy*; a thread accesses it through the
generic proxy. The model orders a thread access before a later asynchronous access of the same
byte only through a `fence.proxy.async` on a base-causality path from the access to the issue
of the asynchronous operation, and orders the source reads of an asynchronous store before a
later thread write only through a `cp.async.bulk.wait_group.read` that covers the store.

The four ways a buffer of this kernel changes hands are the four lemmas of the library file
`Lemmas/Protocol/StagingCounts.lean` (written with this kernel, generic over the kernel):

* `Staging.publish_of_unit`: **thread access → fence → release arrival → acquire poll →
  issue**, through the unit hand-off of an mbarrier. Used with `storeFull o` (output writes
  before the stores that read them: `StoreFacts.publish_output`) and with `loadEmpty s` (input
  reads before the next loads into the buffer: `LoadFacts.publish_input`); the fence is 2914
  in both.
* `Staging.release_of_unit`: **store issue → `.read` group wait → release arrival → acquire
  poll → thread write**. Used with `storeEmpty o` (`StoreFacts.release_output`; the wait is
  3093).
* `Staging.publish_of_handoff`, here `publish_of_bar`: **thread access → fence → `bar.sync 0` →
  issue.** Used for the added fence 1401 (reads of the FP32 state buffer before the first
  loads into the bytes they alias) and for the fence 3774 (final-state writes before the
  final-state stores).
* `Staging.release_of_handoff`, here `release_of_bar`: **store issue → `.read` group wait →
  `bar.sync 0` → thread write.** Used for the output stores of the last tiles before the
  final-state writes into the same bytes. -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame PTX.AsyncCopy

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}

/-- **Publication through the CTA barrier.** A proxy fence of thread `g` after its access, with
fewer `bar.sync 0` up to it than thread `h` of the same CTA has before its issue. -/
theorem publish_of_bar
    (H : Handoff L X (fun g h => SameCta L g h) (bar0UpTo X) (bar0Before X))
    {g i f h k pcf : Nat} {p : Part} {l : Loc} (hif : i < f)
    (hfget : X.get (g, f) = some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩)
    (hsame : SameCta L g h) (hk : k < (X.tr h).length)
    (hlt : bar0UpTo X (g, f) < bar0Before X (h, k))
    (hl : l.space = .shared) (hlc : l.cta = g / L.block) (hcov : AsyncCovers X (h, k) p l) :
    modelCausality L X l (.thread (g, i)) (.async (h, k) p) :=
  Staging.publish_of_handoff H hif hfget hsame hsame hk hlt hl hlc hcov

/-- **Release through the CTA barrier.** A `.read` bulk-group wait of thread `h` that covers its
store, with fewer `bar.sync 0` up to it than thread `g` of the same CTA has before its
access. -/
theorem release_of_bar (hX : Consistent L K A mem0 X)
    (H : Handoff L X (fun g h => SameCta L g h) (bar0UpTo X) (bar0Before X))
    {h k w g i : Nat} {x y z : Nat} {l : Loc} (hwait : BulkWaitsFor X .read (h, k) (h, w))
    (hw : w + 1 < (X.tr h).length) (hsame : SameCta L h g) (hlen : i < (X.tr g).length)
    (hlt : bar0UpTo X (h, w) < bar0Before X (g, i))
    (hcov : AsyncCovers X (h, k) (.read (.store x y z)) l) :
    modelCausality L X l (.async (h, k) (.read (.store x y z))) (.thread (g, i)) :=
  Staging.release_of_handoff hX H hwait hw hsame hlen hlt hcov

end PTX.Kernels.FlashKdaFwd.Protocol

end
end

section

public section

/-! # The CTA barrier `bar.sync 0` and the named barrier `bar.sync 8, 128`

**What the thread layer exports** (`BarFacts`, facts about the events of one thread): every
barrier event is a `bar.sync` of barrier 0 without a thread count or, in a compute thread, of
barrier 8 with thread count 128; a thread executes at most nine `bar.sync 0` and exactly nine
before it exits; a compute thread executes at most `T` named barriers (`T` = the number of tiles
of its CTA) and exactly `T` before it exits; and the barrier of each ordinal among a thread's
barrier events is the one of the schedule `barSched`.

**What the library gives from them.**

* `shape0`, `sources0`, `shape8`, `sources8`: the library's descriptions of the two barrier
  groups (`NamedBar.Shape`, `NamedBar.Sources`).
* `handoff0`: the CTA barrier is a hand-off (`Frame.Handoff`, by `Frame.Handoff.of_bar`): an
  event of a thread with at most `q` `bar.sync 0` up to and including it happens before every
  event of a thread of the same CTA with more than `q` `bar.sync 0` before it. This is the only
  form in which the layers above use the nine barriers.
* `noCtaBarFault`: no barrier arrival faults (`not_ctaBarFault`).
* `noBarMismatch`: the lanes of a warp agree on every barrier (`noBarMismatch_of_schedule`).

The named barrier is not needed as a hand-off: every memory order it could give is given by
the mbarrier hand-offs of the two pipelines (see the plan). `Frame.Handoff.of_bar` would not
apply to it as stated, because its bound on the number of arrivals is one number for the whole
launch and the number of tiles differs between CTAs. -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame

/-- The barrier of ordinal `k` among the barrier events of a thread: six `bar.sync 0`, then in
a compute thread one named barrier per tile, then three `bar.sync 0`. -/
@[expose]
def barSched (compute : Bool) (T k : Nat) : Nat × Option Nat × BarMode :=
  if compute = true ∧ 6 ≤ k ∧ k < 6 + T then (8, some 128, .sync) else (0, none, .sync)

/-- **Thread-layer facts about barrier events.** `T c` is the number of tiles of CTA `c`. -/
structure BarFacts (L : Launch) (X : Execution) (T : Nat → Nat) : Prop where
  /-- Every barrier event is `bar.sync 0` or a compute thread's `bar.sync 8, 128`. -/
  shape : ∀ {g k pc id : Nat} {cnt : Option Nat} {mode : BarMode}, g < L.threads →
    X.get (g, k) = some ⟨pc, .bar id cnt mode⟩ →
      mode = .sync ∧ ((id = 0 ∧ cnt = none) ∨ (id = 8 ∧ cnt = some 128 ∧ g % L.block < 128))
  /-- A thread executes at most nine `bar.sync 0`. -/
  bar0_le : ∀ {g : Nat}, g < L.threads → (X.tr g).countP (Execution.isBarId 0) ≤ 9
  /-- A thread that exits has executed nine `bar.sync 0`. -/
  bar0_exit : ∀ {g j pc : Nat}, g < L.threads → X.get (g, j) = some ⟨pc, .exit⟩ →
    (X.tr g).countP (Execution.isBarId 0) = 9
  /-- The `bar.sync 0` with `k` earlier ones is at the `k`-th of the nine positions. -/
  bar0_pc : ∀ {g k pc : Nat} {cnt : Option Nat} {mode : BarMode}, g < L.threads →
    X.get (g, k) = some ⟨pc, .bar 0 cnt mode⟩ → bar0Pcs[bar0Before X (g, k)]? = some pc
  /-- A named barrier event is at the one `bar.sync %r1615, %r1616` (2913). -/
  bar8_pc : ∀ {g k pc : Nat} {cnt : Option Nat} {mode : BarMode}, g < L.threads →
    X.get (g, k) = some ⟨pc, .bar 8 cnt mode⟩ → pc = 2913
  /-- A compute thread executes at most one named barrier per tile. -/
  bar8_le : ∀ {g : Nat}, g < L.threads → g % L.block < 128 →
    (X.tr g).countP (Execution.isBarId 8) ≤ T (g / L.block)
  /-- A compute thread that exits has executed one named barrier per tile. -/
  bar8_exit : ∀ {g j pc : Nat}, g < L.threads → g % L.block < 128 →
    X.get (g, j) = some ⟨pc, .exit⟩ → (X.tr g).countP (Execution.isBarId 8) = T (g / L.block)
  /-- The barrier of each ordinal is the schedule's. -/
  sched : ∀ {g k pc id : Nat} {cnt : Option Nat} {mode : BarMode}, g < L.threads →
    X.get (g, k) = some ⟨pc, .bar id cnt mode⟩ →
      (id, cnt, mode) = barSched (decide (g % L.block < 128)) (T (g / L.block))
        (((X.tr g).take k).countP Execution.isBar)

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}
  {T : Nat → Nat}

/-- The group of the CTA barrier: all six warps, no thread count. -/
theorem shape0 (hb : L.block = 192) : NamedBar.Shape L none (Finset.range 6) 0 where
  pos := by simp
  target := by rw [hb]; rfl
  bound := fun w hw => by rw [hb]; exact Finset.mem_range.mp hw
  id_lt := by decide

/-- The group of the named barrier: the four compute warps, thread count 128. -/
theorem shape8 (hb : L.block = 192) : NamedBar.Shape L (some 128) (Finset.range 4) 8 where
  pos := by simp
  target := by rw [hb]; rfl
  bound := fun w hw => by rw [hb]; have := Finset.mem_range.mp hw; omega
  id_lt := by decide

/-- **ERR-BARRIER-MISMATCH from a warp-uniform barrier schedule**: every barrier event of a launched
thread has the barrier, count and form of its ordinal in the schedule, and two lanes of a warp have
one schedule. -/
theorem noBarMismatch_of_schedule (B : Nat → Nat → Nat × Option Nat × BarMode)
    (hB : ∀ g k pc id cnt mode, g < L.threads → X.get (g, k) = some ⟨pc, .bar id cnt mode⟩ →
      (id, cnt, mode) = B g (((X.tr g).take k).countP Execution.isBar))
    (hW : ∀ g h, SameWarp L g h → B g = B h) : ¬ BarMismatch L X := by
  rintro (⟨g, h, i, j, id, id', cnt, cnt', pc, pc', hs, hi, hj, hk, hne⟩ |
    ⟨g, h, i, j, id, id', cnt, cnt', m', pc, pc', hs, hi, hj, hk, hne⟩)
  · have e1 := hB g i pc id cnt .sync hs.1.1 hi
    have e2 := hB h j pc' id' cnt' .sync hs.1.2.1 hj
    rw [← hk, ← hW g h hs, ← e1] at e2
    simp only [Prod.mk.injEq] at e2
    rcases hne with h1 | h1
    · exact h1 e2.1.symm
    · exact h1 e2.2.1.symm
  · have e1 := hB g i pc id cnt .arrive hs.1.1 hi
    have e2 := hB h j pc' id' cnt' m' hs.1.2.1 hj
    rw [← hk, ← hW g h hs, ← e1] at e2
    simp only [Prod.mk.injEq] at e2
    rcases hne with h1 | h1 | h1
    · exact h1 e2.1.symm
    · exact h1 e2.2.1.symm
    · exact h1 e2.2.2

namespace BarFacts

/-- Every arrival on barrier 0 is a lane of one of the six warps, without a thread count. -/
theorem sources0 (hF : BarFacts L X T) (hb : L.block = 192) :
    NamedBar.Sources L X none (Finset.range 6) 0 := by
  rintro ⟨g, k⟩ pc cnt ⟨mode, he⟩ hg
  have hm : g % L.block < 192 := by rw [hb]; exact Nat.mod_lt _ (by decide)
  refine ⟨Finset.mem_range.mpr (show g % L.block / 32 < 6 by omega), ?_⟩
  rcases (hF.shape hg he).2 with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · cases h

/-- Every arrival on barrier 8 is a lane of a compute warp, with thread count 128. -/
theorem sources8 (hF : BarFacts L X T) : NamedBar.Sources L X (some 128) (Finset.range 4) 8 := by
  rintro ⟨g, k⟩ pc cnt ⟨mode, he⟩ hg
  rcases (hF.shape hg he).2 with ⟨h, -⟩ | ⟨-, hc, hw⟩
  · cases h
  · have hw' : g % L.block < 128 := hw
    exact ⟨Finset.mem_range.mpr (show g % L.block / 32 < 4 by omega), hc⟩

/-- **The CTA barrier as a hand-off.** In one CTA, an event with at most `q` `bar.sync 0` up to
and including it happens before an event with more than `q` `bar.sync 0` before it. -/
theorem handoff0 (hF : BarFacts L X T) (hX : Consistent L K A mem0 X) (hb : L.block = 192) :
    Handoff L X (fun g h => SameCta L g h) (bar0UpTo X) (bar0Before X) := by
  have H := Handoff.of_bar hX (hF.sources0 hb) (shape0 hb) (syncs := fun _ => True)
    (fun h j pc cnt mode _ he => (hF.shape (V5.Frame.lt_of_get hX he) he).1) (N := 9)
    (fun g hg _ => hF.bar0_le hg) (fun g hg _ ⟨j, pc, hx⟩ => hF.bar0_exit hg hx)
  refine H.mono fun g h hs => ⟨hs, Finset.mem_range.mpr ?_, trivial⟩
  have : g % L.block < 192 := by rw [hb]; exact Nat.mod_lt _ (by decide)
  omega

/-- **No barrier arrival faults**: in a CTA, the arrivals on one barrier carry one count. -/
theorem noCtaBarFault [Fact K.NoBarArrive] (hF : BarFacts L X T)
    (hX : Consistent L K A mem0 X) : ¬ CtaBarFault L X := by
  refine not_ctaBarFault hX ?_
  rintro ⟨g, k⟩ ⟨h, j⟩ id cnt cnt' pc pc' - he hf
  rcases (hF.shape (V5.Frame.lt_of_get hX he) he).2 with ⟨h0, hc⟩ | ⟨h8, hc, -⟩ <;>
    rcases (hF.shape (V5.Frame.lt_of_get hX hf) hf).2 with ⟨h0', hc'⟩ | ⟨h8', hc', -⟩
  · rw [hc, hc']
  · omega
  · omega
  · rw [hc, hc']

/-- **The lanes of a warp agree on every barrier** (ERR-BARRIER-MISMATCH). -/
theorem noBarMismatch (hF : BarFacts L X T) (hb : L.block = 192) : ¬ BarMismatch L X := by
  refine noBarMismatch_of_schedule
    (fun g => barSched (decide (g % L.block < 128)) (T (g / L.block)))
    (fun g k pc id cnt mode hg he => hF.sched hg he) ?_
  rintro g h ⟨⟨hg, hh, hc⟩, hw⟩
  have h1 : g % L.block < 192 := by rw [hb]; exact Nat.mod_lt _ (by decide)
  have h2 : h % L.block < 192 := by rw [hb]; exact Nat.mod_lt _ (by decide)
  have h3 : decide (g % L.block < 128) = decide (h % L.block < 128) := by
    rw [decide_eq_decide]
    omega
  rw [h3, hc]

end BarFacts

end PTX.Kernels.FlashKdaFwd.Protocol

end

public section

/-! # Initialization and publication of the eleven mbarriers

The ten pipeline barriers are initialized by the init leader before its first and second
`bar.sync 0`, the state barrier by the load leader before its third. The instruction
`fence.mbarrier_init.release.cluster` that follows each block plays no part: in the model it
publishes an initialization only together with a cluster barrier, and this kernel has none.
An initialization reaches the other threads through the CTA barrier (`BarFacts.handoff0`) and
the initializing thread's own later uses through program order.

**What the thread layer exports** (`InitFacts`): which thread initializes which barrier, with
which count and after how many `bar.sync 0` (`init_ev`); that a thread initializes a barrier at
one position only (`init_once`); that the initializing thread, when it is at the `bar.sync 0`
that publishes a barrier, has initialized it (`init_done`); and for every other event that names
a barrier: it names a barrier of its own CTA, and it comes after the publishing `bar.sync 0` of
its thread or, in the initializing thread, after the initialization (`use_ev`).
`NoEvents` lists the kinds of event the program has none of, and that every successful poll is
the poll of a canonical spin loop (a fact about the code).

**What the library gives from them.**

* `InitFacts.published`: every use of a barrier is preceded, in base causality, by an
  initialization of it. The proof takes the user's own `bar.sync 0` of the publishing ordinal,
  the initializing thread's arrival of the same ordinal (`NamedBar.Sources.member_arrival_any`)
  and the hand-off of the CTA barrier.
* `InitFacts.initFirst`: every barrier's history starts with its one initialization, without
  fault (`PairTmaRing.InitFirst`, the premise of every ring structure of the library), by
  `ObjectInit.initFirst_of_published` and `ObjectInit.record_issuer`
  (`Lemmas/Protocol/InitPublished.lean`).
* `InitFacts.noMbarUninit`: no barrier is used uninitialized (`MbarUninit`, one class of
  `Unsafe`). -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame AsyncCopy MBarrier

/-- **Kinds of event the program has none of**, and the shape of its poll loops. Each field is
visible in the decoded instructions alone; `Export.lean` proves the structure for the kernel
from the code scans of `Proof/Top/Safety.lean`. -/
structure NoEvents (K : Kernel) (X : Execution) : Prop where
  /-- No `mbarrier.inval`. -/
  inval : ∀ i m, ¬ X.MbInval i m
  /-- No `cp.async.mbarrier.arrive`. -/
  asyncArrive : ∀ i m noinc, ¬ X.AsyncArrive i m noinc
  /-- No linear bulk copy (`cp.async.bulk` without `.tensor`) and no `cp.async`. -/
  copy : ∀ i s, ¬ X.Copy i s
  /-- No Tensor Core (`tcgen05`) event: no multiply-accumulate, no commit, no Tensor Memory
  copy. -/
  tc : X.NoTc
  /-- No linear prefetch (`cp.async.bulk.prefetch`). -/
  prefetch : ∀ i a, ¬ X.BulkPrefetch i a
  /-- No cluster launch control request. -/
  clc : ∀ i s tg, ¬ X.ClcIssue i s tg
  /-- Every successful poll is the poll of a canonical spin loop. -/
  spins : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
    ∃ exit, K.CanonicalSpin pc exit

/-- **Thread-layer facts about the initialization and the use of the mbarriers.** -/
structure InitFacts (L : Launch) (X : Execution) : Prop where
  /-- An initialization is the owner's, of a barrier of its CTA, with the barrier's count, after
  the barrier's number of `bar.sync 0`. -/
  init_ev : ∀ {g k pc n : Nat} {m : Loc}, g < L.threads →
    X.get (g, k) = some ⟨pc, .mbInit m n⟩ →
      ∃ b : Bar, m = b.loc L (g / L.block) ∧ n = b.count ∧ g = b.owner L (g / L.block) ∧
        bar0Before X (g, k) = b.gen
  /-- A thread initializes a barrier at one position. -/
  init_once : ∀ {g k k' pc pc' n n' : Nat} {m : Loc}, X.get (g, k) = some ⟨pc, .mbInit m n⟩ →
    X.get (g, k') = some ⟨pc', .mbInit m n'⟩ → k = k'
  /-- At its publishing `bar.sync 0` the owner has initialized the barrier. -/
  init_done : ∀ {c k pc : Nat} {cnt : Option Nat} {mode : BarMode} (b : Bar), c < L.grid →
    X.get (b.owner L c, k) = some ⟨pc, .bar 0 cnt mode⟩ →
    bar0Before X (b.owner L c, k) = b.gen →
      ∃ j pcj, j < k ∧ X.get (b.owner L c, j) = some ⟨pcj, .mbInit (b.loc L c) b.count⟩
  /-- Every other event that names a barrier names one of its CTA, after the publishing
  `bar.sync 0` of its thread or, in the owner, after the initialization. -/
  use_ev : ∀ {g k : Nat} {e : Event} {m : Loc}, g < L.threads → X.get (g, k) = some e →
    MbarOf e m → (∀ n, e.kind ≠ .mbInit m n) →
      ∃ b : Bar, m = b.loc L (g / L.block) ∧
        (b.gen + 1 ≤ bar0Before X (g, k) ∨
          g = b.owner L (g / L.block) ∧
            ∃ j pcj, j < k ∧ X.get (g, j) = some ⟨pcj, .mbInit m b.count⟩)

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}
  {T : Nat → Nat}

/-- No `tcgen05.commit`. -/
theorem NoEvents.commit (h : NoEvents K X) (i : EvId) (s : TcCommit.Spec) : ¬ X.Commit i s :=
  fun ⟨pc, he⟩ => h.tc i pc _ he

/-! ### Helpers -/

/-- An event that names an mbarrier is no memory access. -/
theorem mbarOf_not_access {e : Event} {m : Loc} (h : MbarOf e m) : e.acc = none := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> first | rfl | exact h.elim

theorem countP_take_mono (P : Event → Bool) (es : List Event) {a b : Nat} (h : a ≤ b) :
    (es.take a).countP P ≤ (es.take b).countP P :=
  (List.take_sublist_take_left (l := es) h).countP_le (p := P)

/-! ### The `bar.sync 0` of an ordinal -/

/-- A thread with more than `q` `bar.sync 0` before position `k` has the one with `q` earlier
ones before `k`. -/
theorem BarFacts.nth_bar0 (hB : BarFacts L X T) (hX : Consistent L K A mem0 X) {g k q : Nat}
    (hq : q + 1 ≤ ((X.tr g).take k).countP (Execution.isBarId 0)) :
    ∃ j pc, j < k ∧ X.IsBarrier (g, j) 0 none pc ∧ bar0Before X (g, j) = q := by
  obtain ⟨j, ev, hj, hbj, hcj⟩ := MbarRing.Slot.exists_nth_countP (Execution.isBarId 0) hq
  have hjk : j < k := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hjk.le] at hcj
  have hget : X.get (g, j) = some ev := by
    change (X.tr g)[j]? = some ev
    rw [← hj, List.getElem?_take, ite_eq_left hjk]
  obtain ⟨pc, kd⟩ := ev
  cases kd with
  | bar id cnt mode =>
    simp only [Execution.isBarId, beq_iff_eq] at hbj
    subst hbj
    obtain ⟨rfl, h⟩ := hB.shape (V5.Frame.lt_of_get hX hget) hget
    rcases h with ⟨-, rfl⟩ | ⟨h8, -⟩
    · exact ⟨j, pc, hjk, hget, hcj⟩
    · cases h8
  | _ => simp [Execution.isBarId] at hbj

theorem Bar.owner_warp {L : Launch} {c : Nat} (hb : L.block = 192) (b : Bar) :
    b.owner L c % L.block / 32 ∈ Finset.range 6 := by
  cases b <;> simp only [Bar.owner, initLeader, loadLeader] <;>
    rw [thr_mod hb (by decide)] <;> decide

namespace InitFacts

/-- Every initialization of a barrier is one event, with the barrier's count. -/
theorem init_site (hI : InitFacts L X) (hX : Consistent L K A mem0 X) {c : Nat} {b : Bar}
    {e : EvId} {c0 : Nat} (he : X.MbInit e (b.loc L c) c0) :
    ∀ i pc n, X.get i = some ⟨pc, .mbInit (b.loc L c) n⟩ → i = e ∧ n = b.count := by
  rintro ⟨g, k⟩ pc n hi
  obtain ⟨g', k'⟩ := e
  obtain ⟨pc', he⟩ := he
  obtain ⟨b1, hm1, hn1, hg1, -⟩ := hI.init_ev (V5.Frame.lt_of_get hX hi) hi
  obtain ⟨b2, hm2, -, hg2, -⟩ := hI.init_ev (V5.Frame.lt_of_get hX he) he
  obtain ⟨rfl, hc1⟩ := Bar.loc_inj hm1
  obtain ⟨rfl, hc2⟩ := Bar.loc_inj hm2
  have hgg : g = g' := by rw [hg1, hg2, ← hc1, ← hc2]
  subst hgg
  exact ⟨by rw [hI.init_once hi he], hn1⟩

/-- **Every use of a barrier follows an initialization of it** in base causality. -/
theorem published (hI : InitFacts L X) (hB : BarFacts L X T) (hX : Consistent L K A mem0 X)
    (hb : L.block = 192) {g k : Nat} {e : Event} {m : Loc} (he : X.get (g, k) = some e)
    (hm : MbarOf e m) (hni : ∀ n, e.kind ≠ .mbInit m n) :
    ∃ (b : Bar) (i : EvId), m = b.loc L (g / L.block) ∧ X.MbInit i m b.count ∧
      baseCausality L X i (g, k) := by
  have hg := V5.Frame.lt_of_get hX he
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hc := cta_lt hb hg
  obtain ⟨b, hmb, h⟩ := hI.use_ev hg he hm hni
  refine ⟨b, ?_⟩
  rcases h with hgen | ⟨-, j, pcj, hjk, hj⟩
  · -- the user's `bar.sync 0` of the publishing ordinal, which it has passed
    obtain ⟨j, pc, hjk, hbar, hord⟩ := hB.nth_bar0 hX hgen
    -- the owner's arrival of the same ordinal
    obtain ⟨i, pc', md, hi, hio⟩ := (hB.sources0 hb).member_arrival_any hX (shape0 hb) hbar
      (show j + 1 < (X.tr g).length by omega) (g := b.owner L (g / L.block))
      (Bar.owner_div hb b) (Bar.owner_warp hb b) (by
        rintro ⟨jx, pcx, hx⟩
        have h9 := hB.bar0_exit (Bar.owner_lt hb hc b) hx
        have hgen2 : b.gen ≤ 2 := by cases b <;> simp [Bar.gen]
        obtain ⟨i, pci, -, hi, hio⟩ := hB.nth_bar0 hX (g := b.owner L (g / L.block))
          (k := (X.tr (b.owner L (g / L.block))).length) (q := b.gen)
          (by rw [List.take_length, h9]; omega)
        exact ⟨i, pci, .sync, hi, hio.trans hord.symm⟩)
    have hio' : bar0Before X (b.owner L (g / L.block), i) = b.gen := hio.trans hord
    obtain ⟨j', pcj, hj'i, hinit⟩ := hI.init_done b hc hi hio'
    refine ⟨(b.owner L (g / L.block), j'), hmb, ⟨pcj, hmb ▸ hinit⟩, ?_⟩
    refine hB.handoff0 hX hb _ _ _ _ ⟨Bar.owner_lt hb hc b, hg, Bar.owner_div hb b⟩ hk ?_
    have h1 := countP_take_mono (Execution.isBarId 0) (X.tr (b.owner L (g / L.block)))
      (show j' + 1 ≤ i by omega)
    unfold bar0Before at hio' hgen
    unfold bar0UpTo bar0Before
    simp only at hio' hgen ⊢
    omega
  · refine ⟨(g, j), hmb, ⟨pcj, hj⟩, .single (.inl (po_of_not_access rfl hjk hk ?_))⟩
    rw [he]
    exact mbarOf_not_access hm

/-- **Every barrier is initialized first**: its history, once it has a record, starts with its
one initialization, with the barrier's count, without fault. -/
theorem initFirst (hI : InitFacts L X) (hB : BarFacts L X T) (hX : Consistent L K A mem0 X)
    (hb : L.block = 192) (c : Nat) (b : Bar) :
    PairTmaRing.InitFirst X (b.loc L c) b.count := by
  intro r hr
  obtain ⟨ev, hget, hm, -⟩ := ObjectInit.record_issuer hX hr
  rcases hiss : r.id.issuer with ⟨g, k⟩
  rw [hiss] at hget
  -- the barrier's initialization
  obtain ⟨e, he⟩ : ∃ e, X.MbInit e (b.loc L c) b.count := by
    by_cases hi : ∃ n, ev.kind = .mbInit (b.loc L c) n
    · obtain ⟨n, hn⟩ := hi
      obtain ⟨pc, kd⟩ := ev
      simp only at hn
      subst hn
      obtain ⟨b', hm', hn', -, -⟩ := hI.init_ev (V5.Frame.lt_of_get hX hget) hget
      obtain ⟨rfl, -⟩ := Bar.loc_inj hm'
      exact ⟨(g, k), pc, hn' ▸ hget⟩
    · push Not at hi
      obtain ⟨b', i, hm', hinit, -⟩ := hI.published hB hX hb hget hm hi
      obtain ⟨rfl, -⟩ := Bar.loc_inj hm'
      exact ⟨i, hinit⟩
  refine ObjectInit.initFirst_of_published hX he (Bar.count_valid b) (hI.init_site hX he)
    (fun s hs hn => ?_) r hr
  obtain ⟨ev', hget', hm', hnot⟩ := ObjectInit.record_issuer hX hs
  rcases hiss' : s.id.issuer with ⟨g', k'⟩
  rw [hiss'] at hget'
  have hni : ∀ n, ev'.kind ≠ .mbInit (b.loc L c) n := fun n hc' =>
    (hnot ⟨n, hc'⟩).elim fun n' hn' => hn n' hn'
  obtain ⟨b', i, hmb, ⟨pci, hi⟩, hbc⟩ := hI.published hB hX hb hget' hm' hni
  have := (hI.init_site hX he i pci _ hi).1
  subst this
  exact .inl hbc

/-- **No barrier is used uninitialized** (ERR-MBAR-UNINITIALIZED). -/
theorem noMbarUninit (hI : InitFacts L X) (hB : BarFacts L X T)
    (hX : Consistent L K A mem0 X) (hb : L.block = 192) : ¬ MbarUninit L X := by
  rintro ⟨⟨g, k⟩, m, hu, hni, hno⟩
  obtain ⟨e, he, hm⟩ := usesMbar_mbarOf hu
  have hkind : ∀ c, e.kind ≠ .mbInit m c := by
    intro c h
    exact hni c ⟨e.pc, by simpa only [← h] using he⟩
  obtain ⟨b, i, -, hinit, hbc⟩ := hI.published hB hX hb he hm hkind
  exact hno ⟨i, _, hinit, .inl hbc⟩

end InitFacts

end PTX.Kernels.FlashKdaFwd.Protocol

end

end

section

public section

/-! # The load pipeline: three stages, each a ring of kinds

The synchronization of the three input stages, with the proxy fences that belong to it
(`Fences.lean`). Stage `s < 3` (CUTLASS `PipelineTmaAsync<3>`) has the barrier `loadFull s`
(count 1) and the barrier `loadEmpty s` (count 128). Per tile the load leader polls
`loadEmpty s` (its first poll passes on the fresh barrier), arrives on `loadFull s` expecting
17984 bytes, and issues 70 asynchronous loads ("TMA" copies) that complete on `loadFull s`;
each of the 128 compute threads polls `loadFull s`, reads the input buffer, and arrives on
`loadEmpty s`. After its loop the load leader polls each `loadEmpty s` once more (the "tail").

**The library declaration** is `MbarRing.TmaSized.Stage` (`Lemmas/Protocol/TmaSizedRing.lean`):
a stage of a one-CTA TMA pipeline whose copies have several sizes. It was written for this
kernel, because the 70 loads of a tile have three sizes (68 of 256 bytes; the 17th, `beta`, of
64; the 66th, `g_total`, of 512; sum 17984) and the library's `MbarRing.TmaUnits` counts copies
of one size. `TmaSized` counts in units of 64 bytes: a tile has 281 units, `loadUnit u` is the
position (0 to 69) of the load that unit `u` belongs to, and the full barrier has `281 + 1`
kinds of item per use. The three facts about `loadUnit` that the library asks are checked by
evaluation (`loadUnit_lt`, `loadUnit_surj`, `loadBytes_eq`). The order "expect-tx arrival
before the loads" needs nothing: the stage's gates only ask that both follow the poll of the
empty barrier.

**What the thread layer exports** (`LoadFacts`): who arrives on, polls and issues to the six
barriers, with counts, bytes, parities and gates; and the proxy fence after the reads.

**What the library gives from them** (all proved below, no further premise):

* `fullSized`, `emptyObj`, `stage`: the two barriers of a stage are a `TmaSized.Obj` and a
  `Unit.Obj`, and the stage is a `TmaSized.Stage`; `kring` is its ring of kinds
  (`MbarRing.KRing … 1 128 (281 + 1)`).
* `full_observes_copy`: a compute thread's poll of `loadFull s` with `u` earlier successful
  ones observed the completion of each of the 70 loads of use `u` (`WaitObserves`); this is
  what makes the loaded bytes visible to the thread's reads and what the shared-memory
  lifetime rule asks for.
* `empty_handoff` (`MbarRing.UnitHandoff`, offset 1): the load leader's poll of `loadEmpty s`
  with `q + 1` earlier successful ones (a poll of the loop or of the tail) synchronizes with
  every compute thread's arrival with `q` earlier ones.
* `full_faultFree`, `empty_faultFree`: no record of the six barriers has a fault.
* `publish_input`: a compute thread's read of the input buffer is visible to the loads of every
  later use of the stage (`Staging.publish_of_unit`, proxy fence 2914).
* `full_blocked` (for progress): a compute thread whose next poll of `loadFull s` fails waits
  for the load leader's arrival of that use or for a load of that use not yet issued.
* `empty_blocked` (for progress): the load leader blocked at a poll of `loadEmpty s`, in its
  loop or in its tail, has polled successfully once more than the barrier's final phase, and
  some compute thread has exactly that phase's number of counted arrivals on the barrier. -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame AsyncCopy MBarrier
open PTX.V5 (arrivals okPolls)

noncomputable section
set_option maxRecDepth 20000

/-! ### The 70 loads of a tile in units of 64 bytes -/

/-- The position, among the 70 loads of a tile, of the load that unit `u` belongs to: 16 loads
of `v` (4 units each), `beta` (1 unit), 48 loads of the three row arrays (4 units each),
`g_total` (8 units), 2 loads of `INV` and 2 of `Mqk` (4 units each). -/
@[expose]
def loadUnit (u : Fin 281) : Nat :=
  if u.val < 64 then u.val / 4 else if u.val = 64 then 16
  else if u.val < 257 then 17 + (u.val - 65) / 4
  else if u.val < 265 then 65 else 66 + (u.val - 265) / 4

/-- The bytes the load at position `i` of a tile moves. -/
@[expose]
def loadBytes (i : Nat) : Nat := if i = 16 then 64 else if i = 65 then 512 else 256

/-- Every unit belongs to one of the 70 loads. -/
theorem loadUnit_lt : ∀ u, loadUnit u < 70 := by decide +kernel

/-- Every load has a unit. -/
theorem loadUnit_surj : ∀ i : Fin 70, ∃ u, loadUnit u = i.val := by decide +kernel

/-- A load moves 64 bytes per unit. -/
theorem loadBytes_eq :
    ∀ i : Fin 70, loadBytes i.val = 64 * MbarRing.TmaSized.wt loadUnit i.val := by
  decide +kernel

/-- **Thread-layer facts about the load pipeline.** -/
structure LoadFacts (L : Launch) (X : Execution) : Prop where
  /-- An arrival on `loadFull s` is the load leader's: one release arrival expecting 17984
  bytes, after more successful polls of `loadEmpty s` than its earlier arrivals. -/
  full_arrive : ∀ {g i pc tx cnt c : Nat} {s : Fin 3} {rel : Bool} {sc : MbarScope},
    g < L.threads →
    X.get (g, i) = some ⟨pc, .arrive ((Bar.loadFull s).loc L c) tx cnt rel sc⟩ →
      g = loadLeader L c ∧ tx = 17984 ∧ cnt = 1 ∧ rel = true ∧
      arrivals ((Bar.loadFull s).loc L c) ((X.tr g).take i) + 1 ≤
        okPolls ((Bar.loadEmpty s).loc L c) ((X.tr g).take i)
  /-- A load that completes on `loadFull s` is the load leader's; the load with `q` earlier
  ones on the barrier is the load at position `q % 70` of use `q / 70`: it moves
  `loadBytes (q % 70)` bytes and follows `q / 70 + 1` successful polls of `loadEmpty s` and
  `q / 70 + 1` arrivals on `loadFull s` (the expect-tx arrival of a tile precedes its loads). -/
  full_issue : ∀ {g i pc al c : Nat} {s : Fin 3} {sp : TensorCopy.Spec}, g < L.threads →
    X.get (g, i) = some ⟨pc, .tensorIssue al sp⟩ → sp.mbar = (Bar.loadFull s).loc L c →
      g = loadLeader L c ∧
      TensorTransfer.bytes sp.descriptor =
        loadBytes (((X.tr g).take i).countP (issuesTo ((Bar.loadFull s).loc L c)) % 70) ∧
      ((X.tr g).take i).countP (issuesTo ((Bar.loadFull s).loc L c)) / 70 + 1 ≤
        okPolls ((Bar.loadEmpty s).loc L c) ((X.tr g).take i) ∧
      ((X.tr g).take i).countP (issuesTo ((Bar.loadFull s).loc L c)) / 70 + 1 ≤
        arrivals ((Bar.loadFull s).loc L c) ((X.tr g).take i)
  /-- A poll of `loadFull s` is a compute thread's of the barrier's CTA, with the parity of its
  earlier successful polls; a successful one acquires. -/
  full_poll : ∀ {g i pc p c : Nat} {s : Fin 3} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
    X.get (g, i) = some ⟨pc, .wait ((Bar.loadFull s).loc L c) p ok acq sc⟩ →
      g % L.block < 128 ∧ c = g / L.block ∧
      p % 2 = okPolls ((Bar.loadFull s).loc L c) ((X.tr g).take i) % 2 ∧
      (ok = true → acq = true)
  /-- An arrival on `loadEmpty s` is a compute thread's of the barrier's CTA: one release
  arrival without transaction bytes, after more successful polls of `loadFull s` than its
  earlier arrivals on `loadEmpty s`. -/
  empty_arrive : ∀ {g i pc tx cnt c : Nat} {s : Fin 3} {rel : Bool} {sc : MbarScope},
    g < L.threads →
    X.get (g, i) = some ⟨pc, .arrive ((Bar.loadEmpty s).loc L c) tx cnt rel sc⟩ →
      g % L.block < 128 ∧ c = g / L.block ∧ tx = 0 ∧ cnt = 1 ∧ rel = true ∧
      arrivals ((Bar.loadEmpty s).loc L c) ((X.tr g).take i) + 1 ≤
        okPolls ((Bar.loadFull s).loc L c) ((X.tr g).take i)
  /-- A poll of `loadEmpty s` is the load leader's (in its loop or in its tail), with the parity
  of its earlier successful polls plus one; a successful one acquires. -/
  empty_poll : ∀ {g i pc p c : Nat} {s : Fin 3} {ok acq : Bool} {sc : MbarScope},
    g < L.threads →
    X.get (g, i) = some ⟨pc, .wait ((Bar.loadEmpty s).loc L c) p ok acq sc⟩ →
      g = loadLeader L c ∧
      p % 2 = (okPolls ((Bar.loadEmpty s).loc L c) ((X.tr g).take i) + 1) % 2 ∧
      (ok = true → acq = true)
  /-- No asynchronous load completes on `loadEmpty s`. -/
  no_tensor_empty : ∀ {i : EvId} {pc a c : Nat} {s : Fin 3} {sp : TensorCopy.Spec},
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar ≠ (Bar.loadEmpty s).loc L c
  /-- Between a compute thread's access of the input buffer of stage `s` and its next arrival
  on `loadEmpty s` the thread executes a `fence.proxy.async.shared::cta`. -/
  in_fence : ∀ {g i e pce tx cnt : Nat} {a : Acc} {w : Bool} {l : Loc} {s : Fin 3}
    {rel : Bool} {sc : MbarScope}, g < L.threads → X.Access (g, i) a w → a.Covers l →
    InInput L (g / L.block) s.val l → i < e →
    X.get (g, e) = some ⟨pce, .arrive ((Bar.loadEmpty s).loc L (g / L.block)) tx cnt rel sc⟩ →
      ∃ f pcf, i < f ∧ f < e ∧
        X.get (g, f) = some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}
  {T : Nat → Nat}

namespace LoadFacts

section
variable (hLd : LoadFacts L X) (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents K X)
  (hX : Consistent L K A mem0 X) (hb : L.block = 192)
include hLd hI hB hN hX hb

/-- **The empty barrier of stage `s` is a unit object** of the 128 compute threads, polled with
offset 1. -/
theorem emptyObj (c : Nat) (s : Fin 3) :
    MbarRing.Unit.Obj X ((Bar.loadEmpty s).loc L c) 128 (computeThread L c) 1 where
  pos := by decide
  inj := computeThread_inj L c
  src := fun r hr => by
    cases record_source hX.tma.2.2.1 hr with
    | init _ _ ha => exact .init ha
    | inval _ he _ => exact (hN.inval _ _ ⟨_, he⟩).elim
    | @arrive g j pc tx cnt rel sc hid he ha =>
      obtain ⟨hw, hc', rfl, rfl, rfl, -⟩ := hLd.empty_arrive (V5.Frame.lt_of_get hX he) he
      exact .arrive hid (computeThread_of hb hw hc') he ha
    | wait hid he ha => exact .poll hid he ha
    | tensor _ he hm _ => exact (hLd.no_tensor_empty (c := c) (s := s) he hm).elim
    | increment _ he _ => exact (hN.asyncArrive _ _ _ ⟨_, he⟩).elim
    | arriveOn _ he _ _ _ => exact (hN.asyncArrive _ _ _ ⟨_, he⟩).elim
    | bulk _ he _ _ _ => exact (hN.copy _ _ ⟨_, he⟩).elim
    | commit _ he _ _ => exact (hN.commit _ _ ⟨_, he⟩).elim
    | clc _ he _ _ _ => exact (hN.clc _ _ _ ⟨_, he⟩).elim
  init := hI.initFirst hB hX hb c (.loadEmpty s)
  noInval := objects_noInval hX.tma.2.2.1 (fun e m => hN.inval e m) _
  parity := fun he => (hLd.empty_poll (V5.Frame.lt_of_get hX he) he).2.1
  δ_le := le_refl 1

/-- **The full barrier of stage `s` is fed by the load leader**: per use one arrival expecting
`64 * 281` bytes and 70 loads, the load at position `i` moving `64 * wt loadUnit i` bytes. -/
theorem fullSized (c : Nat) (s : Fin 3) :
    MbarRing.TmaSized.Obj X ((Bar.loadFull s).loc L c) (loadLeader L c) 70 64 loadUnit := by
  refine ⟨hI.initFirst hB hX hb c (.loadFull s),
    objects_noInval hX.tma.2.2.1 (fun e m => hN.inval e m) _, ?_, ?_, ?_⟩
  · intro r hr ha
    cases record_source hX.tma.2.2.1 hr with
    | init _ _ ha' | inval _ _ ha' | wait _ _ ha' | arrive _ _ ha' | tensor _ _ _ ha'
    | arriveOn _ _ _ _ ha' | bulk _ _ _ _ ha' | commit _ _ _ ha' | clc _ _ _ _ ha' =>
      rw [ha] at ha'; cases ha'
    | increment _ he _ => exact hN.asyncArrive _ _ _ ⟨_, he⟩
  · intro k c' tx r hr ha
    cases record_source hX.tma.2.2.1 (List.mem_of_getElem? hr) with
    | init _ _ ha' | inval _ _ ha' | wait _ _ ha' | tensor _ _ _ ha' | increment _ _ ha'
    | bulk _ _ _ _ ha' => rw [ha] at ha'; cases ha'
    | @arrive h j pc tx' cnt rel sc hid he ha' =>
      rw [ha] at ha'
      simp only [Action.arrive.injEq] at ha'
      obtain ⟨rfl, rfl⟩ := ha'
      obtain ⟨rfl, rfl, rfl, -⟩ := hLd.full_arrive (V5.Frame.lt_of_get hX he) he
      exact ⟨rfl, rfl, j, pc, rel, sc, hid, he⟩
    | arriveOn _ he _ _ _ => exact (hN.asyncArrive _ _ _ ⟨_, he⟩).elim
    | commit _ he _ _ => exact (hN.commit _ _ ⟨_, he⟩).elim
    | clc _ he _ _ _ => exact (hN.clc _ _ _ ⟨_, he⟩).elim
  · intro k b r hr ha
    cases record_source hX.tma.2.2.1 (List.mem_of_getElem? hr) with
    | init _ _ ha' | inval _ _ ha' | wait _ _ ha' | arrive _ _ ha' | increment _ _ ha'
    | arriveOn _ _ _ _ ha' | commit _ _ _ ha' => rw [ha] at ha'; cases ha'
    | clc _ he _ _ _ => exact (hN.clc _ _ _ ⟨_, he⟩).elim
    | bulk _ he _ _ _ => exact (hN.copy _ _ ⟨_, he⟩).elim
    | @tensor i pc al sp hid he hm ha' =>
      obtain ⟨g, j⟩ := i
      rw [ha] at ha'
      simp only [Action.completeTx.injEq] at ha'
      obtain ⟨rfl, hbytes, -⟩ := hLd.full_issue (V5.Frame.lt_of_get hX he) he hm
      refine ⟨j, pc, al, sp, hid, he, hm, ?_⟩
      rw [ha', hbytes]
      exact loadBytes_eq ⟨_ % 70, Nat.mod_lt _ (by decide)⟩

/-- **Stage `s` of the load pipeline of CTA `c` is a stage of a one-CTA TMA pipeline.** -/
theorem stage {c : Nat} (hc : c < L.grid) (s : Fin 3) :
    MbarRing.TmaSized.Stage L K X ((Bar.loadFull s).loc L c) ((Bar.loadEmpty s).loc L c)
      (loadLeader L c) 70 64 loadUnit 128 (computeThread L c) where
  full := hLd.fullSized hI hB hN hX hb c s
  empty := hLd.emptyObj hI hB hN hX hb c s
  unit_pos := by decide
  n_pos := by decide
  spins := hN.spins
  parF := fun _ _ _ _ _ _ he =>
    (Nat.add_zero _).symm ▸ (hLd.full_poll (V5.Frame.lt_of_get hX he) he).2.2.1
  gateA := fun he => (hLd.full_arrive (V5.Frame.lt_of_get hX he) he).2.2.2.2
  gateI := fun he hm => (hLd.full_issue (V5.Frame.lt_of_get hX he) he hm).2.2.1
  gateC := fun he => (hLd.empty_arrive (V5.Frame.lt_of_get hX he) he).2.2.2.2.2
  acqE := fun he => (hLd.empty_poll (V5.Frame.lt_of_get hX he) he).2.2 rfl
  cta := fun b => sameCta_thr hb hc (by have := b.isLt; omega) (by decide)

/-- **Stage `s` of the load pipeline of CTA `c` as a ring of kinds.** -/
@[expose]
def kring {c : Nat} (hc : c < L.grid) (s : Fin 3) : MbarRing.KRing L K X 1 128 (281 + 1) :=
  (hLd.stage hI hB hN hX hb hc s).ring hX

/-- **A compute thread's poll of `loadFull s` observed every load of its use.** The poll with
`u` earlier successful ones observed the completion of the load with `70 u + r` earlier ones on
the barrier, for each `r < 70`. -/
theorem full_observes_copy {c : Nat} (hc : c < L.grid) (s : Fin 3) (b : Fin 128)
    {j pc p u : Nat} {acq : Bool} {sc : MbarScope}
    (he : X.get (computeThread L c b, j) =
      some ⟨pc, .wait ((Bar.loadFull s).loc L c) p true acq sc⟩)
    (hu : okPolls ((Bar.loadFull s).loc L c) ((X.tr (computeThread L c b)).take j) = u)
    (r : Fin 70) :
    WaitObserves X
      (.async (loadLeader L c,
        nthEv X (issuesTo ((Bar.loadFull s).loc L c)) (loadLeader L c) (70 * u + r.val))
        (.notify .load))
      (computeThread L c b, j) ((Bar.loadFull s).loc L c) acq sc := by
  obtain ⟨v, hv⟩ := loadUnit_surj r
  have h := (hLd.stage hI hB hN hX hb hc s).copy_observed hX b he hu v
  rwa [hv] at h

/-- **The empty hand-off**: the load leader's poll of `loadEmpty s` with `q + 1` earlier
successful ones synchronizes with every compute thread's arrival with `q` earlier ones. -/
theorem empty_handoff {c : Nat} (hc : c < L.grid) (s : Fin 3) :
    MbarRing.UnitHandoff L X ((Bar.loadEmpty s).loc L c)
      (fun g => ∃ a, g = computeThread L c a) (fun h => h = loadLeader L c) 1 :=
  (hLd.stage hI hB hN hX hb hc s).empty_handoff hX

/-- **No record of `loadEmpty s` has a fault.** -/
theorem empty_faultFree {c : Nat} (hc : c < L.grid) (s : Fin 3) :
    ∀ r ∈ X.objects ((Bar.loadEmpty s).loc L c), r.fault = none :=
  (hLd.stage hI hB hN hX hb hc s).empty_faultFree hX

/-- **No record of `loadFull s` has a fault.** -/
theorem full_faultFree {c : Nat} (hc : c < L.grid) (s : Fin 3) :
    ∀ r ∈ X.objects ((Bar.loadFull s).loc L c), r.fault = none :=
  (hLd.stage hI hB hN hX hb hc s).full_faultFree hX 0 (by decide) (by decide)

/-- **A compute thread blocked at `loadFull s` waits for the load leader** (for progress). When
the final phase of `loadFull s` has the parity of compute thread `b`'s successful polls, so
that its next poll fails, and no load of the execution is unfinished, the phase is the number of
those polls, and the load leader has made at most that many arrivals on the barrier or has
issued fewer than 70 loads of that use. -/
theorem full_blocked {c : Nat} (hc : c < L.grid) (s : Fin 3)
    (hno : ¬ Descent.Obl L X .tensor) (b : Fin 128) {st : State}
    (hst : stateBefore (X.objects ((Bar.loadFull s).loc L c))
      (X.objects ((Bar.loadFull s).loc L c)).length = some st)
    (hpar : st.phase % 2 =
      okPolls ((Bar.loadFull s).loc L c) (X.tr (computeThread L c b)) % 2) :
    st.phase = okPolls ((Bar.loadFull s).loc L c) (X.tr (computeThread L c b)) ∧
      (arrivals ((Bar.loadFull s).loc L c) (X.tr (loadLeader L c)) ≤ st.phase ∨
        (X.tr (loadLeader L c)).countP (issuesTo ((Bar.loadFull s).loc L c)) <
          70 * (st.phase + 1)) :=
  (hLd.stage hI hB hN hX hb hc s).full_blocked hX loadUnit_lt
    (hLd.full_faultFree hI hB hN hX hb hc s) hno b hst hpar

/-- **Who the load leader blocked at `loadEmpty s` waits for** (for progress): when the final
phase of `loadEmpty s` has the parity that the leader's next poll (of its loop or of its tail)
does not find, the leader has polled successfully once more than that phase, and some compute
thread has exactly that phase's number of counted arrivals on the barrier. -/
theorem empty_blocked {c : Nat} (hc : c < L.grid) (s : Fin 3) {before : State}
    (hst : stateBefore (X.objects ((Bar.loadEmpty s).loc L c))
      (X.objects ((Bar.loadEmpty s).loc L c)).length = some before)
    (hpar : before.phase % 2 =
      (okPolls ((Bar.loadEmpty s).loc L c) (X.tr (loadLeader L c)) + 1) % 2) :
    before.phase + 1 = okPolls ((Bar.loadEmpty s).loc L c) (X.tr (loadLeader L c)) ∧
      ∃ b, (X.objects ((Bar.loadEmpty s).loc L c)).countP
        (MbarRing.Unit.unitsOf (computeThread L c b)) = before.phase :=
  (hLd.stage hI hB hN hX hb hc s).empty_blocked hX hst hpar

/-- **Publication of the input buffer** (proxy fence 2914). A compute thread's access of the
input buffer of stage `s` with `j` earlier arrivals on `loadEmpty s` is visible to every
asynchronous operation the load leader issues after more than `j + 1` successful polls of
`loadEmpty s`, i.e. to the loads of the later uses of the stage. -/
theorem publish_input {c : Nat} (hc : c < L.grid) (s : Fin 3)
    {i k j : Nat} {a : Acc} {w : Bool} {p : Part} {l : Loc} (ga : Fin 128)
    (hacc : X.Access (computeThread L c ga, i) a w) (hal : a.Covers l)
    (hl : InInput L c s.val l)
    (hj : arrivals ((Bar.loadEmpty s).loc L c) ((X.tr (computeThread L c ga)).take i) ≤ j)
    (hk : k < (X.tr (loadLeader L c)).length)
    (hpolls : j + 1 + 1 ≤
      okPolls ((Bar.loadEmpty s).loc L c) ((X.tr (loadLeader L c)).take k))
    (hcov : AsyncCovers X (loadLeader L c, k) p l) :
    modelCausality L X l (.thread (computeThread L c ga, i)) (.async (loadLeader L c, k) p) := by
  have hdiv := computeThread_div (L := L) (c := c) hb ga
  refine Staging.publish_of_unit (hLd.empty_handoff hI hB hN hX hb hc s) ⟨ga, rfl⟩ rfl
    (sameCta_thr hb hc (by have := ga.isLt; omega) (by decide)) hacc hj
    (fun e pce tx cnt rel sc hie he => ?_) hk hpolls hl.1 (by rw [hdiv]; exact hl.2.1) hcov
  refine hLd.in_fence (computeThread_lt hb hc ga) hacc hal (s := s) (by rw [hdiv]; exact hl) hie
    (by rw [hdiv]; exact he)

end

end LoadFacts

end

end PTX.Kernels.FlashKdaFwd.Protocol

end
end

section

public section

/-! # The store pipeline: two stages, each a ring of two unit objects

The synchronization of the two output stages, with the proxy fences and the bulk-group waits
that belong to it (`Fences.lean`). Stage `o < 2` (CUTLASS `PipelineAsync<2>`) has the barrier
`storeFull o` (count 128: one arrival of each compute thread per tile, polled by the store
leader) and the barrier `storeEmpty o` (count 1: one arrival of the store leader per tile,
polled by the compute threads, whose first poll passes on the fresh barrier). This is the
library's `MbarRing.Unit.Ring` with 128 producers and one consumer; the model instance is
FlashAttn4Fwd's output ring (`Kernels/FlashAttn4Fwd/Proof/Protocol/OutputHandoff.lean`).

**What the thread layer exports** (`StoreFacts`): for each of the four barriers, who arrives on
it and who polls it, with the count of the arrival, the parity of the poll and the gate (an
arrival of a thread on one barrier of the stage follows more successful polls of the other
barrier than the thread's earlier arrivals); that no asynchronous load completes on them; that a
compute thread executes `fence.proxy.async` between a write of the output buffer and its next
arrival on `storeFull o` (`out_fence`); and that the store leader executes a `.read` bulk-group
wait covering a store between the store and its next arrival on `storeEmpty o` (`store_wait`).

**What the library gives from them.**

* `StoreFacts.unitRing`: the stage is a `MbarRing.Unit.Ring`.
* `full_handoff`, `empty_handoff` (`MbarRing.UnitHandoff`): the store leader's poll of
  `storeFull o` with `q` earlier successful ones synchronizes with every compute thread's arrival
  with `q` earlier ones; a compute thread's poll of `storeEmpty o` with `q + 1` earlier ones with
  the store leader's arrival with `q` earlier ones.
* `full_faultFree`, `empty_faultFree`: no record of the two barriers has a fault.
* `full_blocked`, `empty_blocked` (for progress): the store leader blocked at `storeFull o`
  has polled successfully as many times as the barrier's final phase, and some compute thread
  has exactly that many counted arrivals on it; a compute thread blocked at `storeEmpty o` has
  polled successfully once more than the final phase, which is the number of the store
  leader's counted arrivals (`MbarRing.Unit.Gate.blocked`).
* `publish_output`: a compute thread's write of the output buffer is visible to the store
  leader's asynchronous reads of the same tile and of later tiles (`Staging.publish_of_unit`).
* `release_output`: the source reads of a store are visible to the compute threads' writes of
  a later tile (`Staging.release_of_unit`). -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame AsyncCopy MBarrier
open PTX.V5 (arrivals okPolls)

/-- **Thread-layer facts about the store pipeline.** -/
structure StoreFacts (L : Launch) (X : Execution) : Prop where
  /-- An arrival on `storeFull o` is a compute thread's of the barrier's CTA: one release
  arrival without transaction bytes, after more successful polls of `storeEmpty o` than its
  earlier arrivals on `storeFull o`. -/
  full_arrive : ∀ {g i pc tx cnt c : Nat} {o : Fin 2} {rel : Bool} {sc : MbarScope},
    g < L.threads →
    X.get (g, i) = some ⟨pc, .arrive ((Bar.storeFull o).loc L c) tx cnt rel sc⟩ →
      g % L.block < 128 ∧ c = g / L.block ∧ tx = 0 ∧ cnt = 1 ∧ rel = true ∧
      arrivals ((Bar.storeFull o).loc L c) ((X.tr g).take i) + 1 ≤
        okPolls ((Bar.storeEmpty o).loc L c) ((X.tr g).take i)
  /-- A poll of `storeFull o` is the store leader's, with the parity of its earlier successful
  polls; a successful one acquires. -/
  full_poll : ∀ {g i pc p c : Nat} {o : Fin 2} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
    X.get (g, i) = some ⟨pc, .wait ((Bar.storeFull o).loc L c) p ok acq sc⟩ →
      g = storeLeader L c ∧
      p % 2 = okPolls ((Bar.storeFull o).loc L c) ((X.tr g).take i) % 2 ∧
      (ok = true → acq = true)
  /-- An arrival on `storeEmpty o` is the store leader's: one release arrival without
  transaction bytes, after more successful polls of `storeFull o` than its earlier arrivals on
  `storeEmpty o`. -/
  empty_arrive : ∀ {g i pc tx cnt c : Nat} {o : Fin 2} {rel : Bool} {sc : MbarScope},
    g < L.threads →
    X.get (g, i) = some ⟨pc, .arrive ((Bar.storeEmpty o).loc L c) tx cnt rel sc⟩ →
      g = storeLeader L c ∧ tx = 0 ∧ cnt = 1 ∧ rel = true ∧
      arrivals ((Bar.storeEmpty o).loc L c) ((X.tr g).take i) + 1 ≤
        okPolls ((Bar.storeFull o).loc L c) ((X.tr g).take i)
  /-- A poll of `storeEmpty o` is a compute thread's of the barrier's CTA, with the parity of
  its earlier successful polls plus one; a successful one acquires. -/
  empty_poll : ∀ {g i pc p c : Nat} {o : Fin 2} {ok acq : Bool} {sc : MbarScope},
    g < L.threads →
    X.get (g, i) = some ⟨pc, .wait ((Bar.storeEmpty o).loc L c) p ok acq sc⟩ →
      g % L.block < 128 ∧ c = g / L.block ∧
      p % 2 = (okPolls ((Bar.storeEmpty o).loc L c) ((X.tr g).take i) + 1) % 2 ∧
      (ok = true → acq = true)
  /-- No asynchronous load completes on a barrier of the store pipeline. -/
  no_tensor : ∀ {i : EvId} {pc a c : Nat} {o : Fin 2} {sp : TensorCopy.Spec},
    X.get i = some ⟨pc, .tensorIssue a sp⟩ →
      sp.mbar ≠ (Bar.storeFull o).loc L c ∧ sp.mbar ≠ (Bar.storeEmpty o).loc L c
  /-- Between a compute thread's access of the output buffer of stage `o` and its next arrival
  on `storeFull o` the thread executes a `fence.proxy.async.shared::cta`. -/
  out_fence : ∀ {g i e pce tx cnt : Nat} {a : Acc} {w : Bool} {l : Loc} {o : Fin 2}
    {rel : Bool} {sc : MbarScope}, g < L.threads → X.Access (g, i) a w → a.Covers l →
    InOutput L (g / L.block) o.val l → i < e →
    X.get (g, e) = some ⟨pce, .arrive ((Bar.storeFull o).loc L (g / L.block)) tx cnt rel sc⟩ →
      ∃ f pcf, i < f ∧ f < e ∧
        X.get (g, f) = some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩
  /-- Between a store of the store leader that reads the output buffer of stage `o` and its
  next arrival on `storeEmpty o` the leader executes a `.read` bulk-group wait that covers the
  store. -/
  store_wait : ∀ {c i e pc addr pce tx cnt x y z : Nat} {s : TensorStore.Spec} {l : Loc}
    {o : Fin 2} {rel : Bool} {sc : MbarScope},
    X.get (storeLeader L c, i) = some ⟨pc, .tensorStore addr s⟩ →
    TensorStore.readLoc s x y z = some l → InOutput L c o.val l → i < e →
    X.get (storeLeader L c, e) =
      some ⟨pce, .arrive ((Bar.storeEmpty o).loc L c) tx cnt rel sc⟩ →
      ∃ w, i < w ∧ w < e ∧ BulkWaitsFor X .read (storeLeader L c, i) (storeLeader L c, w)

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}
  {T : Nat → Nat}

namespace StoreFacts

section
variable (hS : StoreFacts L X) (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents K X)
  (hX : Consistent L K A mem0 X) (hb : L.block = 192)
include hS hI hB hN hX hb

/-- **Stage `o` of the store pipeline of CTA `c` is a ring of two unit objects.** -/
theorem unitRing {c : Nat} (hc : c < L.grid) (o : Fin 2) :
    MbarRing.Unit.Ring L K A X ((Bar.storeFull o).loc L c) ((Bar.storeEmpty o).loc L c) 128 1
      (computeThread L c) (fun _ => storeLeader L c) where
  F :=
    { pos := by decide
      inj := computeThread_inj L c
      src := fun r hr => by
        cases record_source hX.tma.2.2.1 hr with
        | init _ _ ha => exact .init ha
        | inval _ he _ => exact (hN.inval _ _ ⟨_, he⟩).elim
        | @arrive g j pc tx cnt rel sc hid he ha =>
          obtain ⟨hw, hc', rfl, rfl, rfl, -⟩ := hS.full_arrive (V5.Frame.lt_of_get hX he) he
          exact .arrive hid (computeThread_of hb hw hc') he ha
        | wait hid he ha => exact .poll hid he ha
        | tensor _ he hm _ => exact ((hS.no_tensor (c := c) (o := o) he).1 hm).elim
        | increment _ he _ => exact (hN.asyncArrive _ _ _ ⟨_, he⟩).elim
        | arriveOn _ he _ _ _ => exact (hN.asyncArrive _ _ _ ⟨_, he⟩).elim
        | bulk _ he _ _ _ => exact (hN.copy _ _ ⟨_, he⟩).elim
        | commit _ he _ _ => exact (hN.commit _ _ ⟨_, he⟩).elim
        | clc _ he _ _ _ => exact (hN.clc _ _ _ ⟨_, he⟩).elim
      init := hI.initFirst hB hX hb c (.storeFull o)
      noInval := objects_noInval hX.tma.2.2.1 (fun e m => hN.inval e m) _
      parity := fun he => by
        rw [Nat.add_zero]
        exact (hS.full_poll (V5.Frame.lt_of_get hX he) he).2.1
      δ_le := Nat.zero_le 1 }
  E :=
    { pos := by decide
      inj := fun a b _ => Subsingleton.elim a b
      src := fun r hr => by
        cases record_source hX.tma.2.2.1 hr with
        | init _ _ ha => exact .init ha
        | inval _ he _ => exact (hN.inval _ _ ⟨_, he⟩).elim
        | @arrive g j pc tx cnt rel sc hid he ha =>
          obtain ⟨hg, rfl, rfl, rfl, -⟩ := hS.empty_arrive (V5.Frame.lt_of_get hX he) he
          exact .arrive hid ⟨0, hg⟩ he ha
        | wait hid he ha => exact .poll hid he ha
        | tensor _ he hm _ => exact ((hS.no_tensor (c := c) (o := o) he).2 hm).elim
        | increment _ he _ => exact (hN.asyncArrive _ _ _ ⟨_, he⟩).elim
        | arriveOn _ he _ _ _ => exact (hN.asyncArrive _ _ _ ⟨_, he⟩).elim
        | bulk _ he _ _ _ => exact (hN.copy _ _ ⟨_, he⟩).elim
        | commit _ he _ _ => exact (hN.commit _ _ ⟨_, he⟩).elim
        | clc _ he _ _ _ => exact (hN.clc _ _ _ ⟨_, he⟩).elim
      init := hI.initFirst hB hX hb c (.storeEmpty o)
      noInval := objects_noInval hX.tma.2.2.1 (fun e m => hN.inval e m) _
      parity := fun he => (hS.empty_poll (V5.Frame.lt_of_get hX he) he).2.2.1
      δ_le := le_refl 1 }
  gateP he := (hS.full_arrive (V5.Frame.lt_of_get hX he) he).2.2.2.2.2
  gateC he := (hS.empty_arrive (V5.Frame.lt_of_get hX he) he).2.2.2.2
  spins := hN.spins
  acqF he := (hS.full_poll (V5.Frame.lt_of_get hX he) he).2.2 rfl
  acqE he := (hS.empty_poll (V5.Frame.lt_of_get hX he) he).2.2.2 rfl
  cta a _ := sameCta_thr hb hc (by have := a.isLt; omega) (by decide)

/-- **The full hand-off**: the store leader's poll of `storeFull o` with `q` earlier successful
ones synchronizes with every compute thread's arrival with `q` earlier ones. -/
theorem full_handoff {c : Nat} (hc : c < L.grid) (o : Fin 2) :
    MbarRing.UnitHandoff L X ((Bar.storeFull o).loc L c) (fun g => ∃ a, g = computeThread L c a)
      (fun h => ∃ _ : Fin 1, h = storeLeader L c) 0 :=
  (hS.unitRing hI hB hN hX hb hc o).full_handoff hX

/-- **The empty hand-off**: a compute thread's poll of `storeEmpty o` with `q + 1` earlier
successful ones synchronizes with the store leader's arrival with `q` earlier ones. -/
theorem empty_handoff {c : Nat} (hc : c < L.grid) (o : Fin 2) :
    MbarRing.UnitHandoff L X ((Bar.storeEmpty o).loc L c)
      (fun g => ∃ _ : Fin 1, g = storeLeader L c) (fun h => ∃ a, h = computeThread L c a) 1 :=
  (hS.unitRing hI hB hN hX hb hc o).empty_handoff hX

/-- **No record of `storeFull o` has a fault.** -/
theorem full_faultFree {c : Nat} (hc : c < L.grid) (o : Fin 2) :
    ∀ r ∈ X.objects ((Bar.storeFull o).loc L c), r.fault = none := by
  have R := hS.unitRing hI hB hN hX hb hc o
  have hg : MbarRing.Unit.Gated L K A X ((Bar.storeFull o).loc L c) 128 (computeThread L c) 0 :=
    MbarRing.Unit.Gate.gated (R.fullGate hX)
  exact R.F.fault_free hX @hg

/-- **No record of `storeEmpty o` has a fault.** -/
theorem empty_faultFree {c : Nat} (hc : c < L.grid) (o : Fin 2) :
    ∀ r ∈ X.objects ((Bar.storeEmpty o).loc L c), r.fault = none := by
  have R := hS.unitRing hI hB hN hX hb hc o
  have hg : MbarRing.Unit.Gated L K A X ((Bar.storeEmpty o).loc L c) 1
      (fun _ => storeLeader L c) 1 :=
    fun {a _ _ _} he hpos => MbarRing.Unit.Gate.gated (R.emptyGate hX) (a := a) he hpos
  exact R.E.fault_free hX @hg

/-- **Who the store leader blocked at `storeFull o` waits for** (for progress). -/
theorem full_blocked {c : Nat} (hc : c < L.grid) (o : Fin 2) {before : State}
    (hst : stateBefore (X.objects ((Bar.storeFull o).loc L c))
      (X.objects ((Bar.storeFull o).loc L c)).length = some before)
    (hpar : before.phase % 2 =
      okPolls ((Bar.storeFull o).loc L c) (X.tr (storeLeader L c)) % 2) :
    before.phase = okPolls ((Bar.storeFull o).loc L c) (X.tr (storeLeader L c)) ∧
      ∃ a, (X.objects ((Bar.storeFull o).loc L c)).countP
        (MbarRing.Unit.unitsOf (computeThread L c a)) = before.phase := by
  have R := hS.unitRing hI hB hN hX hb hc o
  have h := (R.fullGate hX).blocked hX ⟨0, rfl⟩ hst (by rw [Nat.add_zero]; exact hpar)
  rwa [Nat.add_zero] at h

/-- **Who a compute thread blocked at `storeEmpty o` waits for** (for progress). -/
theorem empty_blocked {c : Nat} (hc : c < L.grid) (o : Fin 2) (ga : Fin 128) {before : State}
    (hst : stateBefore (X.objects ((Bar.storeEmpty o).loc L c))
      (X.objects ((Bar.storeEmpty o).loc L c)).length = some before)
    (hpar : before.phase % 2 =
      (okPolls ((Bar.storeEmpty o).loc L c) (X.tr (computeThread L c ga)) + 1) % 2) :
    before.phase + 1 = okPolls ((Bar.storeEmpty o).loc L c) (X.tr (computeThread L c ga)) ∧
      (X.objects ((Bar.storeEmpty o).loc L c)).countP
        (MbarRing.Unit.unitsOf (storeLeader L c)) = before.phase := by
  have R := hS.unitRing hI hB hN hX hb hc o
  obtain ⟨h1, -, h2⟩ := (R.emptyGate hX).blocked hX ⟨ga, rfl⟩ hst hpar
  exact ⟨h1, h2⟩

/-- **Publication of the output buffer** (proxy fence 2914). A compute thread's access of the
output buffer of stage `o` with `j` earlier arrivals on `storeFull o` is visible to every
asynchronous operation the store leader issues after more than `j` successful polls of
`storeFull o`, at every byte of the buffer the operation covers. -/
theorem publish_output {c : Nat} (hc : c < L.grid) (o : Fin 2) {i k j : Nat} {a : Acc}
    {w : Bool} {p : Part} {l : Loc} (ga : Fin 128) (hacc : X.Access (computeThread L c ga, i) a w)
    (hal : a.Covers l) (hl : InOutput L c o.val l)
    (hj : arrivals ((Bar.storeFull o).loc L c) ((X.tr (computeThread L c ga)).take i) ≤ j)
    (hk : k < (X.tr (storeLeader L c)).length)
    (hpolls : j + 1 ≤ okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take k))
    (hcov : AsyncCovers X (storeLeader L c, k) p l) :
    modelCausality L X l (.thread (computeThread L c ga, i)) (.async (storeLeader L c, k) p) := by
  have hdiv := computeThread_div (L := L) (c := c) hb ga
  refine Staging.publish_of_unit (hS.full_handoff hI hB hN hX hb hc o) ⟨ga, rfl⟩ ⟨0, rfl⟩
    (sameCta_thr hb hc (by have := ga.isLt; omega) (by decide)) hacc hj
    (fun e pce tx cnt rel sc hie he => ?_) hk hpolls hl.1 (by rw [hdiv]; exact hl.2.1) hcov
  refine hS.out_fence (computeThread_lt hb hc ga) hacc hal (o := o) (by rw [hdiv]; exact hl) hie
    (by rw [hdiv]; exact he)

/-- **Release of the output buffer** (`cp.async.bulk.wait_group.read` at 3093). The source
reads of a store the store leader issues with `j` earlier arrivals on `storeEmpty o` are visible
to a compute thread's access after more than `j + 1` successful polls of `storeEmpty o`. -/
theorem release_output {c : Nat} (hc : c < L.grid) (o : Fin 2) {k i j pc addr x y z : Nat}
    {sp : TensorStore.Spec} {l : Loc} (ga : Fin 128)
    (hi : X.get (storeLeader L c, k) = some ⟨pc, .tensorStore addr sp⟩)
    (hrl : TensorStore.readLoc sp x y z = some l) (hl : InOutput L c o.val l)
    (hj : arrivals ((Bar.storeEmpty o).loc L c) ((X.tr (storeLeader L c)).take k) ≤ j)
    (hlen : i < (X.tr (computeThread L c ga)).length)
    (hpolls : j + 1 + 1 ≤
      okPolls ((Bar.storeEmpty o).loc L c) ((X.tr (computeThread L c ga)).take i))
    (hcov : AsyncCovers X (storeLeader L c, k) (.read (.store x y z)) l) :
    modelCausality L X l (.async (storeLeader L c, k) (.read (.store x y z)))
      (.thread (computeThread L c ga, i)) :=
  Staging.release_of_unit hX (hS.empty_handoff hI hB hN hX hb hc o) ⟨0, rfl⟩ ⟨ga, rfl⟩ hi hj
    (fun _ _ _ _ _ _ hke he => hS.store_wait hi hrl hl hke he) hlen hpolls hcov

end

end StoreFacts

end PTX.Kernels.FlashKdaFwd.Protocol

end
end

section

public section

/-! # Who touches which bytes when: the regions of shared memory

A data race or a mixed-size conflict
(two classes of `Unsafe`) is excluded once any two conflicting accesses of a common byte are
ordered there (`ConflictsOrdered`, `Lemmas/Protocol/RegionOrder.lean`). The kernel proves this
region by region.

* **`state_acc`** (`InStateAcc`): only threads touch it. Before the fourth `bar.sync 0` every
  thread writes its own elements (the conversion of the initial state); after the sixth, each
  byte is read and written by one compute thread only (its own rows of the bf16 state). The
  library lemma is `Frame.ConflictsOrdered.of_handoff` with the hand-off of the CTA barrier and
  the item "number of `bar.sync 0` before the access" (`StateAccFacts.ordered`).
* **The union region** (`InUnion`): threads and the copy engine touch it. The library lemma is
  `Frame.ItemOrder.ordered`: number every access by an *epoch* so that conflicting accesses of
  one epoch are ordered and an access of an earlier epoch is visible to a conflicting access of
  a later one. The epochs and the lemma that gives each pair are tabulated in the plan; the
  pairwise lemmas are those of `Fences.lean`, `StoreRing.lean`, `LoadRing.lean` and
  `StateBar.lean`. Here the order is a premise (`unionOrdered`).
* **Everything else** (global memory, the 88 bytes of the mbarrier objects) is `Rest`.

`noRace_noMixed` puts the regions together. -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame AsyncCopy

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}
  {T : Nat → Nat}

/-- An event that is no `bar.sync 0` does not change the count. -/
theorem bar0UpTo_of_not_bar {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hn : Execution.isBarId 0 e = false) : bar0UpTo X (g, k) = bar0Before X (g, k) := by
  have hg : (X.tr g)[k]? = some e := he
  simp only [bar0UpTo, bar0Before]
  rw [List.take_add_one, hg, Option.toList_some, List.countP_append]
  simp [hn]

/-- A memory access is no barrier event. -/
theorem bar0UpTo_of_access {g k : Nat} {a : Acc} {w : Bool} (h : X.Access (g, k) a w) :
    bar0UpTo X (g, k) = bar0Before X (g, k) := by
  rcases h with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨o, n, pc, he⟩ <;>
    exact bar0UpTo_of_not_bar he rfl

/-- **Thread-layer facts about the accesses of `state_acc`.** -/
structure StateAccFacts (L : Launch) (X : Execution) : Prop where
  /-- Only threads access `state_acc`: no load, store or other asynchronous operation. -/
  thread_only : ∀ {ref : Ref} {a : Acc} {w : Bool} {l : Loc} {c : Nat}, X.Intent ref a w →
    a.Covers l → InStateAcc L c l → ∃ i, ref = .thread i
  /-- An access of `state_acc` is a thread's of the same CTA, in the conversion loop (three
  `bar.sync 0` before it) or in the tile loop (six). -/
  phase : ∀ {g i : Nat} {a : Acc} {w : Bool} {l : Loc} {c : Nat}, X.Access (g, i) a w →
    a.Covers l → InStateAcc L c l →
      g < L.threads ∧ c = g / L.block ∧
      (bar0Before X (g, i) = 3 ∨ bar0Before X (g, i) = 6)
  /-- Within one of the two phases a byte of `state_acc` belongs to one thread. -/
  owner : ∀ {g i h j : Nat} {a b : Acc} {w w' : Bool} {l : Loc} {c : Nat},
    X.Access (g, i) a w → X.Access (h, j) b w' → (w = true ∨ w' = true) → a.Covers l →
    b.Covers l → InStateAcc L c l → bar0Before X (g, i) = bar0Before X (h, j) → g = h

/-- **Every conflict on `state_acc` is ordered.** -/
theorem StateAccFacts.ordered (hA : StateAccFacts L X) (hB : BarFacts L X T)
    (hX : Consistent L K A mem0 X) (hb : L.block = 192) (c : Nat) :
    ConflictsOrdered L X (InStateAcc L c) :=
  ConflictsOrdered.of_handoff (hB.handoff0 hX hb) (bar0Before X)
    (fun _ _ _ _ hi ha hl => hA.thread_only hi ha hl)
    (fun i j _ _ _ _ _ hi hj _ ha hb' hl hlt => by
      obtain ⟨hg, hc, -⟩ := hA.phase (g := i.1) (i := i.2) hi ha hl
      obtain ⟨hh, hc', -⟩ := hA.phase (g := j.1) (i := j.2) hj hb' hl
      exact ⟨⟨hg, hh, hc.symm.trans hc'⟩,
        by rw [bar0UpTo_of_access (g := i.1) (k := i.2) hi]; exact hlt⟩)
    (fun i j _ _ _ _ _ hi hj hw ha hb' hl heq =>
      hA.owner (g := i.1) (i := i.2) (h := j.1) (j := j.2) hi hj hw ha hb' hl heq)

/-- **Every conflict on the union region is ordered**, from an epoch numbering of its accesses
(`Frame.ItemOrder`). -/
theorem unionOrdered {c : Nat} {epoch : Ref → Nat}
    (h : ItemOrder L X (InUnion L c) epoch) : ConflictsOrdered L X (InUnion L c) :=
  h.ordered

/-- **No data race and no mixed-size conflict**, from the three kinds of region. -/
theorem noRace_noMixed {Rest : Loc → Prop}
    (hacc : ∀ c, ConflictsOrdered L X (InStateAcc L c))
    (hun : ∀ c, ∃ epoch : Ref → Nat, ItemOrder L X (InUnion L c) epoch)
    (hrest : ConflictsOrdered L X Rest)
    (hcover : ∀ l, (∃ c, InStateAcc L c l) ∨ (∃ c, InUnion L c l) ∨ Rest l) :
    ¬ Race L X ∧ ¬ Mixed L X := by
  have hall : ConflictsOrdered L X (fun _ => True) := by
    intro e f a b l hc ha hb _
    rcases hcover l with ⟨c, hl⟩ | ⟨c, hl⟩ | hl
    · exact hacc c e f a b l hc ha hb hl
    · obtain ⟨ep, ho⟩ := hun c
      exact ho.ordered e f a b l hc ha hb hl
    · exact hrest e f a b l hc ha hb hl
  exact ⟨hall.no_race, hall.no_mixed⟩

end PTX.Kernels.FlashKdaFwd.Protocol

end

public section

/-! # The state barrier: a one-shot barrier fed by sixteen loads of one size

The load leader initializes the
barrier (count 1), arrives once expecting 65536 bytes, and issues the 16 asynchronous loads of
the FP32 initial state (4096 bytes each) that complete on it; after the next `bar.sync 0` every
thread polls the barrier with parity 0 until it succeeds, once.

The library's one-shot barrier (`MbarOneShot`) does not fit: its copies are linear bulk copies
(`cp.async.bulk`, records `.notify .copy`), and these are tensor loads (records
`.notify .load`). What fits is the full barrier of a ring without its empty barrier: the
counted items of a barrier fed by one thread's equally sized loads (`MbarRing.TmaUnits.Obj`,
`Lemmas/Protocol/TmaUnits.lean`, instantiated by TmlFa4Fwd's Q ring), with `n = 16` and
`bytes = 4096`. There is one use, so the attribution needs no engine: the phase a poll observes
holds 17 items (`TmaUnits.Obj.card_phase`) and there are only 17 (`items_use_zero`).

**What the thread layer exports** (`StateFacts`): the arrival is the load leader's, expects
65536 bytes and is its first; a load completing on the barrier is the load leader's, moves 4096
bytes and has fewer than 16 predecessors; a poll is of the thread's own CTA with parity 0, and
a successful one is the thread's first.

**What the library gives from them.**

* `stateObj`: the barrier is a `MbarRing.TmaUnits.Obj … 16 4096`.
* `faultFree`: no record of the barrier has a fault (`TmaUnits.Obj.fault_free`; both side
  conditions hold because every item is of use 0).
* `short` (for progress): with no tensor copy open, the load leader has made at most as many
  arrivals as the barrier's final phase or has issued fewer than 16 loads per phase reached
  (`TmaUnits.Obj.short`).
* `observes_load`: every thread's successful poll observed the completion of each of the 16
  loads (`WaitObserves`). This orders the loads' writes of the FP32 state buffer before
  every later access of that thread (the conversion reads, the carry loads, the output writes,
  the final-state writes) and before every later load or store the thread issues into the same
  bytes, and it is what the shared-memory lifetime rule asks of the loads. -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame AsyncCopy MBarrier
open PTX.V5 (arrivals arrivesOn okPolls)

noncomputable section
set_option maxRecDepth 20000

/-- **Thread-layer facts about the state barrier.** -/
structure StateFacts (L : Launch) (X : Execution) : Prop where
  /-- An arrival on the state barrier is the load leader's first: one release arrival expecting
  65536 bytes. -/
  arrive : ∀ {g i pc tx cnt c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    X.get (g, i) = some ⟨pc, .arrive (Bar.state.loc L c) tx cnt rel sc⟩ →
      g = loadLeader L c ∧ tx = 65536 ∧ cnt = 1 ∧ rel = true ∧
      arrivals (Bar.state.loc L c) ((X.tr g).take i) = 0
  /-- A load that completes on the state barrier is the load leader's, moves 4096 bytes and has
  fewer than 16 predecessors. -/
  issue : ∀ {g i pc al c : Nat} {sp : TensorCopy.Spec}, g < L.threads →
    X.get (g, i) = some ⟨pc, .tensorIssue al sp⟩ → sp.mbar = Bar.state.loc L c →
      g = loadLeader L c ∧ TensorTransfer.bytes sp.descriptor = 4096 ∧
      ((X.tr g).take i).countP (issuesTo (Bar.state.loc L c)) < 16
  /-- A poll of the state barrier has parity 0; a successful one acquires and is its thread's
  first. -/
  poll : ∀ {g i pc p c : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
    X.get (g, i) = some ⟨pc, .wait (Bar.state.loc L c) p ok acq sc⟩ →
      c = g / L.block ∧ p % 2 = 0 ∧
      (ok = true → acq = true ∧ okPolls (Bar.state.loc L c) ((X.tr g).take i) = 0)

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}
  {T : Nat → Nat}

namespace StateFacts

section
variable (hS : StateFacts L X) (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents K X)
  (hX : Consistent L K A mem0 X) (hb : L.block = 192)
include hS hI hB hN hX hb

/-- **The state barrier's updates are the load leader's**: one arrival expecting `16 * 4096`
bytes and loads of 4096 bytes. -/
theorem stateObj (c : Nat) :
    MbarRing.TmaUnits.Obj X (Bar.state.loc L c) (loadLeader L c) 16 4096 := by
  refine ⟨hI.initFirst hB hX hb c .state,
    objects_noInval hX.tma.2.2.1 (fun e m => hN.inval e m) _, ?_, ?_, ?_⟩
  · intro r hr ha
    cases record_source hX.tma.2.2.1 hr with
    | init _ _ ha' | inval _ _ ha' | wait _ _ ha' | arrive _ _ ha' | tensor _ _ _ ha'
    | arriveOn _ _ _ _ ha' | bulk _ _ _ _ ha' | commit _ _ _ ha' | clc _ _ _ _ ha' =>
      rw [ha] at ha'; cases ha'
    | increment _ he _ => exact hN.asyncArrive _ _ _ ⟨_, he⟩
  · intro k c' tx r hr ha
    cases record_source hX.tma.2.2.1 (List.mem_of_getElem? hr) with
    | init _ _ ha' | inval _ _ ha' | wait _ _ ha' | tensor _ _ _ ha' | increment _ _ ha'
    | bulk _ _ _ _ ha' => rw [ha] at ha'; cases ha'
    | @arrive h j pc tx' cnt rel sc hid he ha' =>
      rw [ha] at ha'
      simp only [Action.arrive.injEq] at ha'
      obtain ⟨rfl, rfl⟩ := ha'
      obtain ⟨rfl, rfl, rfl, -⟩ := hS.arrive (V5.Frame.lt_of_get hX he) he
      exact ⟨rfl, rfl, j, pc, rel, sc, hid, he⟩
    | arriveOn _ he _ _ _ => exact (hN.asyncArrive _ _ _ ⟨_, he⟩).elim
    | commit _ he _ _ => exact (hN.commit _ _ ⟨_, he⟩).elim
    | clc _ he _ _ _ => exact (hN.clc _ _ _ ⟨_, he⟩).elim
  · intro k b r hr ha
    cases record_source hX.tma.2.2.1 (List.mem_of_getElem? hr) with
    | init _ _ ha' | inval _ _ ha' | wait _ _ ha' | arrive _ _ ha' | increment _ _ ha'
    | arriveOn _ _ _ _ ha' | commit _ _ _ ha' => rw [ha] at ha'; cases ha'
    | clc _ he _ _ _ => exact (hN.clc _ _ _ ⟨_, he⟩).elim
    | bulk _ he _ _ _ => exact (hN.copy _ _ ⟨_, he⟩).elim
    | @tensor i pc al sp hid he hm ha' =>
      obtain ⟨g, j⟩ := i
      rw [ha] at ha'
      simp only [Action.completeTx.injEq] at ha'
      obtain ⟨rfl, hbytes, -⟩ := hS.issue (V5.Frame.lt_of_get hX he) he hm
      exact ⟨ha'.trans hbytes, j, pc, al, sp, hid, he, hm⟩

/-- Every counted item of the state barrier is of use 0: the leader arrives once and issues at
most 16 loads. -/
theorem items_use_zero {c : Nat} (hc : c < L.grid)
    {x : Fin (16 + 1) × Nat}
    (hx : x ∈ MbarRing.TmaUnits.S X (Bar.state.loc L c) (loadLeader L c) 16 4096) : x.2 = 0 := by
  have hy : loadLeader L c < L.threads := thr_lt hb hc (by decide)
  obtain ⟨-, h0, h1⟩ := (hS.stateObj hI hB hN hX hb c).source hx
  by_cases hk : x.1.val = 0
  · obtain ⟨⟨pc, rel, sc, he⟩, hu⟩ := h0 hk
    have h := (hS.arrive (g := loadLeader L c)
      (i := (MbarRing.TmaUnits.op X (Bar.state.loc L c) (loadLeader L c) 16 x.1 x.2).2) hy
      he).2.2.2.2
    exact hu.symm.trans h
  · obtain ⟨⟨pc, al, sp, he, hm⟩, hu⟩ := h1 hk
    have h := (hS.issue (g := loadLeader L c)
      (i := (MbarRing.TmaUnits.op X (Bar.state.loc L c) (loadLeader L c) 16 x.1 x.2).2) hy
      he hm).2.2
    have h' : 16 * x.2 + (x.1.val - 1) < 16 := hu ▸ h
    omega

/-- **No record of the state barrier has a fault.** -/
theorem faultFree {c : Nat} (hc : c < L.grid) :
    ∀ r ∈ X.objects (Bar.state.loc L c), r.fault = none := by
  have o := hS.stateObj hI hB hN hX hb c
  have hy : loadLeader L c < L.threads := thr_lt hb hc (by decide)
  refine o.fault_free hX (by decide) (by decide) ?_ (fun t _ x hx => by
    rw [hS.items_use_zero hI hB hN hX hb hc hx]
    exact Nat.zero_le _)
  -- no update of the barrier is an item of a use beyond the first
  intro k r x hk hid hact hpos
  exfalso
  rcases hact with ⟨c', tx, ha⟩ | ⟨b, ha⟩
  · obtain ⟨-, -, j, pc, rel, sc, hj, he⟩ := o.arrive hk ha
    have hx0 : x.1.val = 0 := by
      by_contra hne
      rw [hj] at hid
      simp [MbarRing.TmaUnits.it, hne] at hid
    have hj2 : j = nthEv X (arrivesOn (Bar.state.loc L c)) (loadLeader L c) x.2 := by
      rw [hj] at hid
      simp only [MbarRing.TmaUnits.it, hx0, ↓reduceIte, Ref.thread.injEq, MbarRing.TmaUnits.op,
        Prod.mk.injEq, true_and] at hid
      exact hid
    have hcnt : arrivals (Bar.state.loc L c) ((X.tr (loadLeader L c)).take j) = x.2 := by
      unfold arrivals
      rw [hj2]
      exact (nthEv_spec_of_get (hj2 ▸ he)).2
    have h0 := (hS.arrive hy he).2.2.2.2
    omega
  · obtain ⟨-, j, pc, al, sp, hj, he, hm⟩ := o.copy hk ha
    have hx0 : x.1.val ≠ 0 := by
      intro h0
      rw [hj] at hid
      simp [MbarRing.TmaUnits.it, h0] at hid
    have hj2 : j = nthEv X (issuesTo (Bar.state.loc L c)) (loadLeader L c)
        (16 * x.2 + (x.1.val - 1)) := by
      rw [hj] at hid
      simp only [MbarRing.TmaUnits.it, hx0, ↓reduceIte, Ref.async.injEq, and_true,
        MbarRing.TmaUnits.op, Prod.mk.injEq, true_and] at hid
      exact hid
    have hcnt : ((X.tr (loadLeader L c)).take j).countP (issuesTo (Bar.state.loc L c)) =
        16 * x.2 + (x.1.val - 1) := by
      rw [hj2]
      exact (nthEv_spec_of_get (hj2 ▸ he)).2
    have h0 := (hS.issue hy he hm).2.2
    omega

/-- **Who a thread blocked at the state barrier waits for** (for progress): with no tensor copy
open, the load leader has made at most as many arrivals on the barrier as its final phase, or
has issued fewer than 16 loads per phase reached. -/
theorem short {c : Nat} (hc : c < L.grid) (hno : ¬ Descent.Obl L X .tensor) {st : State}
    (hst : stateBefore (X.objects (Bar.state.loc L c))
      (X.objects (Bar.state.loc L c)).length = some st) :
    arrivals (Bar.state.loc L c) (X.tr (loadLeader L c)) ≤ st.phase ∨
      (X.tr (loadLeader L c)).countP (issuesTo (Bar.state.loc L c)) < 16 * (st.phase + 1) :=
  (hS.stateObj hI hB hN hX hb c).short hX (by decide) (hS.faultFree hI hB hN hX hb hc) hno hst
    fun x hx => by
      rw [hS.items_use_zero hI hB hN hX hb hc hx]
      exact Nat.zero_le _

/-- **Every thread's successful poll of the state barrier observed each of the 16 loads.** -/
theorem observes_load {c : Nat} (hc : c < L.grid) {h j pc p : Nat} {acq : Bool}
    {sc : MbarScope}
    (he : X.get (h, j) = some ⟨pc, .wait (Bar.state.loc L c) p true acq sc⟩) (r : Fin 16) :
    WaitObserves X
      (.async (loadLeader L c, nthEv X (issuesTo (Bar.state.loc L c)) (loadLeader L c) r.val)
        (.notify .load)) (h, j) (Bar.state.loc L c) acq sc := by
  classical
  have o := hS.stateObj hI hB hN hX hb c
  have hpar : ∀ {k pc p : Nat} {acq : Bool} {sc : MbarScope},
      X.get (h, k) = some ⟨pc, .wait (Bar.state.loc L c) p true acq sc⟩ →
        p % 2 = (okPolls (Bar.state.loc L c) ((X.tr h).take k) + 0) % 2 := by
    intro k pc p acq sc hk
    obtain ⟨-, hp, hok⟩ := hS.poll (V5.Frame.lt_of_get hX hk) hk
    rw [(hok rfl).2, hp]
  have hAlt := o.counted.alt hX hpar
  have hj0 : okPolls (Bar.state.loc L c) ((X.tr h).take j) = 0 :=
    ((hS.poll (V5.Frame.lt_of_get hX he) he).2.2 rfl).2
  have hlt : 0 < okPolls (Bar.state.loc L c) (X.tr h) := by
    have := PairTmaRing.okPolls_lt_of_get he
    omega
  have hjn : MbarRing.Poll.nth X (Bar.state.loc L c) h 0 = j := by
    rw [← hj0]; exact MbarRing.Poll.nth_eq he
  -- the observed phase holds 17 counted items, and there are only the 17 of use 0
  have hcard := o.card_phase hX (by decide) (by decide) (δ := 0) (Nat.zero_le 1) hAlt
    (Nat.zero_le 0) hlt
  have hsub : (MbarRing.TmaUnits.S X (Bar.state.loc L c) (loadLeader L c) 16 4096).filter
      (fun x => MbarRing.Counted.ph X (Bar.state.loc L c)
        (MbarRing.TmaUnits.it X (Bar.state.loc L c) (loadLeader L c) 16) x =
          MbarRing.Unit.obsOf X (Bar.state.loc L c) h 0) ⊆
      (Finset.univ : Finset (Fin (16 + 1))) ×ˢ ({0} : Finset Nat) := by
    intro x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mpr
      (hS.items_use_zero hI hB hN hX hb hc (Finset.mem_filter.mp hx).1)⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by simpa using hcard)
  have hmem : ((⟨r.val + 1, by omega⟩ : Fin (16 + 1)), 0) ∈
      (Finset.univ : Finset (Fin (16 + 1))) ×ˢ ({0} : Finset Nat) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩
  rw [← heq] at hmem
  obtain ⟨hS', hph⟩ := Finset.mem_filter.mp hmem
  have hub := o.counted.ubw hX (Nat.zero_le 1) hAlt (Nat.zero_le 0) hlt hS' hph
  have hit : MbarRing.TmaUnits.it X (Bar.state.loc L c) (loadLeader L c) 16
      (⟨r.val + 1, by omega⟩ : Fin (16 + 1)) 0 =
      .async (loadLeader L c, nthEv X (issuesTo (Bar.state.loc L c)) (loadLeader L c) r.val)
        (.notify .load) := by
    simp [MbarRing.TmaUnits.it, MbarRing.TmaUnits.op]
  simp only at hub
  rw [hit, hjn] at hub
  exact ⟨⟨pc, p, he⟩, hub⟩

end

end StateFacts

end

end PTX.Kernels.FlashKdaFwd.Protocol

end

public section

/-! # The union region: every ordered pair of access classes

The second part of the region argument of `Regions.lean`. The union region
(`InUnion`, offsets 32768 to 98304 of a CTA's shared memory) is the FP32 state buffer; its bytes
are also the three input buffers and the two output buffers.

## The classes

Its accesses fall into nine classes, each with an *epoch*. `T` is the number of tiles; tile `t`
uses load stage `s = t % 3` for the `u = t / 3`-th time and store stage `o = t % 2` for the
`u = t / 2`-th time. For each class: its accesses, then what the thread layer has to say of one
of them (its classification).

* `A0`, epoch 0: the byte writes of the 16 loads of the initial state. A load of the load
  leader that completes on the state barrier.
* `R1`, epoch 1: the generic reads of the conversion loop and of the carry loads. A thread
  access with at most 5 `bar.sync 0` before it, followed in its thread by a proxy fence that
  also has at most 5 before it (the fence 1401).
* `WL t`, epoch `2 + 2t`: the byte writes of the 70 loads of tile `t`, into input buffer `s`.
  A load of the load leader that completes on `loadFull s`, with `q` earlier ones, `q / 70 = u`.
* `WO t`, epoch `2 + 2t`: the compute threads' `stmatrix` writes of output buffer `o`. A thread
  access with `u` arrivals on `storeFull o`, `u + 1` successful polls of `storeEmpty o` and 6
  `bar.sync 0` before it; the thread's later proxy fences are `StoreFacts.out_fence` (2914,
  before its next arrival on `storeFull o`) and the fence 3774 (with 7 `bar.sync 0` before it).
* `RI t`, epoch `3 + 2t`: the compute threads' reads of input buffer `s`. A thread access with
  `u + 1` successful polls of `loadFull s` and `u` arrivals on `loadEmpty s` before it.
* `RS t`, epoch `3 + 2t`: the source reads of the store leader's 16 stores of output buffer `o`.
  A store of the store leader issued after `u + 1` successful polls of `storeFull o` and `u`
  arrivals on `storeEmpty o`; the leader's later `.read` group wait is `StoreFacts.store_wait`
  (3093, before its next arrival on `storeEmpty o`, with 6 `bar.sync 0` up to it).
* `RG t`, epoch `3 + 2t`: the store leader's generic reads of output buffer `o` (the partial
  last tile). A thread access with the same counts.
* `WF`, epoch `2 + 2T`: the compute threads' writes of the final state. A thread access with 7
  `bar.sync 0` before it, followed in its thread by a proxy fence that also has 7 before it
  (the fence 3774).
* `RF`, epoch `3 + 2T`: the source reads of the 16 final-state stores. A store of the store
  leader issued with 8 `bar.sync 0` before it.

Two accesses of one epoch do not conflict (two readers) or touch different bytes (two writers:
different loads of a tile, different compute threads; the input buffers and the output buffers
are apart, `input_output_apart`). This is part of the classification.

## The pairs

For two conflicting accesses of different epochs the earlier is visible to the later
(`modelCausality`). Earlier class, later class, lemma:

* `A0`, a thread access (`R1`, `WO`, `RI`, `RG`, `WF`): `init_before_thread`, by the thread's
  own poll of the state barrier.
* `A0`, a stage of an asynchronous operation (`WL`, `RS`, `RF`): `init_before_async`, by the
  issuer's own poll of the state barrier.
* `R1`, `WL`: `publish_of_bar` (`Fences.lean`; the fence 1401; counts `≤ 5 < 6`).
* `R1`, `WO`, `RI` or `RG`, a thread access behind a later `bar.sync 0` (`WO`, `WF`):
  `bar_before`.
* `WL t`, a thread access behind its thread's poll of `loadFull s` for the use (`RI t'` with
  `t ≤ t'`, `WF`): `load_before_thread`.
* `WL t`, `WL t'` with `t < t'` and the same stage: `load_before_load`.
* `WL t`, `RF`: `load_before_async` (a compute thread's poll, then the CTA barrier).
* `WO t`, `RS t'` with `t ≤ t'` and the same stage: `StoreFacts.publish_output`.
* `WO t`, `RG t'` with `t ≤ t'`: `output_before_leader`.
* `WO t`, `WO t'` of the same thread: `same_thread`.
* `WO`, `RF`: `publish_of_bar` (the fence 3774; `7 < 8`).
* `RI t`, `WL t'` with `t < t'` and the same stage: `LoadFacts.publish_input`.
* `RS t`, `WO t'` with `t < t'` and the same stage: `StoreFacts.release_output`.
* `RG t`, `WO t'` with `t < t'`: `leader_before_output`.
* `RS`, `WF`: `release_of_bar` (`Fences.lean`; the wait 3093; `6 < 7`).
* `WF`, `RF`: `publish_of_bar` (the fence 3774; `7 < 8`).

Every lemma takes the thread-fact structures and count premises about the two accesses; none
needs the classification of the other accesses of the region. What is not written is the
classification structure and the case split that applies these lemmas to obtain
`Frame.ItemOrder L X (InUnion L c) epoch` (then `Regions.unionOrdered`). -/

namespace PTX.Kernels.FlashKdaFwd.Protocol
open PTX PTX.Frame AsyncCopy MBarrier
open PTX.V5 (arrivals arrivesOn okPolls)

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}
  {T : Nat → Nat}

/-- **Two overlapping accesses of one thread are ordered by program order.** -/
theorem same_thread {g i k : Nat} {a b : Acc} {w w' : Bool} {l : Loc}
    (hi : X.Access (g, i) a w) (hk : X.Access (g, k) b w') (hik : i < k) (ha : a.Covers l)
    (hb' : b.Covers l) : modelCausality L X l (.thread (g, i)) (.thread (g, k)) :=
  .inl (.single (.inl (po_of_overlap hi hk rfl hik ⟨l, ha, hb'⟩)))

/-- **Thread events on the two sides of a `bar.sync 0`.** In one CTA, an event with at most `q`
`bar.sync 0` up to and including it is visible to an event with more than `q` before it. -/
theorem bar_before (hB : BarFacts L X T) (hX : Consistent L K A mem0 X) (hb : L.block = 192)
    {g i h k : Nat} {l : Loc} (hsame : SameCta L g h) (hk : k < (X.tr h).length)
    (hlt : bar0UpTo X (g, i) < bar0Before X (h, k)) :
    modelCausality L X l (.thread (g, i)) (.thread (h, k)) :=
  .inl (hB.handoff0 hX hb g h i k hsame hk hlt)

section state
variable (hS : StateFacts L X) (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents K X)
  (hX : Consistent L K A mem0 X) (hb : L.block = 192)
include hS hI hB hN hX hb

/-- A thread's successful poll of the state barrier observed a given load of the initial
state. -/
theorem init_observed {c : Nat} (hc : c < L.grid) {i pc al : Nat} {sp : TensorCopy.Spec}
    (hi : X.get (loadLeader L c, i) = some ⟨pc, .tensorIssue al sp⟩)
    (hm : sp.mbar = Bar.state.loc L c) {h j pcw p : Nat} {acq : Bool} {sc : MbarScope}
    (hw : X.get (h, j) = some ⟨pcw, .wait (Bar.state.loc L c) p true acq sc⟩) :
    WaitObserves X (.async (loadLeader L c, i) (.notify .load)) (h, j) (Bar.state.loc L c)
      true sc ∧ SameCta L (loadLeader L c) h := by
  have hy : loadLeader L c < L.threads := thr_lt hb hc (by decide)
  obtain ⟨-, -, hlt⟩ := hS.issue hy hi hm
  have hh := V5.Frame.lt_of_get hX hw
  obtain ⟨hcta, -, hok⟩ := hS.poll hh hw
  have hacq := (hok rfl).1
  subst hacq
  have hp : issuesTo (Bar.state.loc L c) ⟨pc, .tensorIssue al sp⟩ = true := by
    simp [issuesTo, hm]
  have hobs : WaitObserves X (.async (loadLeader L c,
      nthEv X (issuesTo (Bar.state.loc L c)) (loadLeader L c)
        (((X.tr (loadLeader L c)).take i).countP (issuesTo (Bar.state.loc L c))))
      (.notify .load)) (h, j) (Bar.state.loc L c) true sc :=
    hS.observes_load hI hB hN hX hb hc hw ⟨_, hlt⟩
  rw [nthEv_eq hi hp] at hobs
  have hdiv : loadLeader L c / L.block = c := thr_div hb (by decide)
  exact ⟨hobs, hy, hh, hdiv.trans hcta⟩

/-- **A write of an initial-state load is visible to every later access of a thread that has
polled the state barrier** (class `A0` before `R1`, `WO`, `RI`, `RG`, `WF`). -/
theorem init_before_thread {c : Nat} (hc : c < L.grid) {i pc al : Nat} {sp : TensorCopy.Spec}
    (hi : X.get (loadLeader L c, i) = some ⟨pc, .tensorIssue al sp⟩)
    (hm : sp.mbar = Bar.state.loc L c) {h j pcw p : Nat} {acq : Bool} {sc : MbarScope}
    (hw : X.get (h, j) = some ⟨pcw, .wait (Bar.state.loc L c) p true acq sc⟩) {k : Nat}
    (hjk : j < k) (hk : k < (X.tr h).length) {x y z : Nat} {l : Loc}
    (hcov : AsyncCovers X (loadLeader L c, i) (.write (.load x y z)) l) :
    modelCausality L X l (.async (loadLeader L c, i) (.write (.load x y z)))
      (.thread (h, k)) := by
  obtain ⟨hobs, hsame⟩ := init_observed hS hI hB hN hX hb hc hi hm hw
  exact hobs.write_before_later hX hsame hcov hjk hk

/-- **A write of an initial-state load is visible to every asynchronous operation issued later
by a thread that has polled the state barrier** (class `A0` before `WL`, `RS`, `RF`). -/
theorem init_before_async {c : Nat} (hc : c < L.grid) {i pc al : Nat} {sp : TensorCopy.Spec}
    (hi : X.get (loadLeader L c, i) = some ⟨pc, .tensorIssue al sp⟩)
    (hm : sp.mbar = Bar.state.loc L c) {h j pcw p : Nat} {acq : Bool} {sc : MbarScope}
    (hw : X.get (h, j) = some ⟨pcw, .wait (Bar.state.loc L c) p true acq sc⟩) {k : Nat}
    (hjk : j < k) (hk : k < (X.tr h).length) {x y z : Nat} {l : Loc} {q : Part}
    (hcov : AsyncCovers X (loadLeader L c, i) (.write (.load x y z)) l)
    (hcov' : AsyncCovers X (h, k) q l) :
    modelCausality L X l (.async (loadLeader L c, i) (.write (.load x y z)))
      (.async (h, k) q) := by
  obtain ⟨hobs, hsame⟩ := init_observed hS hI hB hN hX hb hc hi hm hw
  exact hobs.write_before_later_async hX hsame hcov hcov' hjk hk

end state

section load
variable (hLd : LoadFacts L X) (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents K X)
  (hX : Consistent L K A mem0 X) (hb : L.block = 192)
include hLd hI hB hN hX hb

/-- A compute thread's successful poll of `loadFull s` for the use of a given tile load
observed that load. -/
theorem load_observed {c : Nat} (hc : c < L.grid) (s : Fin 3) {i pc al : Nat}
    {sp : TensorCopy.Spec} (hi : X.get (loadLeader L c, i) = some ⟨pc, .tensorIssue al sp⟩)
    (hm : sp.mbar = (Bar.loadFull s).loc L c) (ga : Fin 128) {j pcw p : Nat} {acq : Bool}
    {sc : MbarScope}
    (hw : X.get (computeThread L c ga, j) =
      some ⟨pcw, .wait ((Bar.loadFull s).loc L c) p true acq sc⟩)
    (hu : okPolls ((Bar.loadFull s).loc L c) ((X.tr (computeThread L c ga)).take j) =
      ((X.tr (loadLeader L c)).take i).countP (issuesTo ((Bar.loadFull s).loc L c)) / 70) :
    WaitObserves X (.async (loadLeader L c, i) (.notify .load)) (computeThread L c ga, j)
      ((Bar.loadFull s).loc L c) true sc ∧
      SameCta L (loadLeader L c) (computeThread L c ga) := by
  have hacq := (hLd.full_poll (V5.Frame.lt_of_get hX hw) hw).2.2.2 rfl
  subst hacq
  have hp : issuesTo ((Bar.loadFull s).loc L c) ⟨pc, .tensorIssue al sp⟩ = true := by
    simp [issuesTo, hm]
  have hobs := hLd.full_observes_copy hI hB hN hX hb hc s ga hw hu
    ⟨((X.tr (loadLeader L c)).take i).countP (issuesTo ((Bar.loadFull s).loc L c)) % 70,
      Nat.mod_lt _ (by decide)⟩
  simp only [Nat.div_add_mod] at hobs
  rw [nthEv_eq hi hp] at hobs
  exact ⟨hobs, sameCta_thr hb hc (by decide) (by have := ga.isLt; omega)⟩

/-- **A write of a tile load is visible to every access of a compute thread that has polled
`loadFull s` for the load's use** (class `WL t` before `RI t'` with `t ≤ t'`, and before
`WF`). -/
theorem load_before_thread {c : Nat} (hc : c < L.grid) (s : Fin 3) {i pc al : Nat}
    {sp : TensorCopy.Spec} (hi : X.get (loadLeader L c, i) = some ⟨pc, .tensorIssue al sp⟩)
    (hm : sp.mbar = (Bar.loadFull s).loc L c) (ga : Fin 128) {k : Nat}
    (hk : k < (X.tr (computeThread L c ga)).length)
    (hpolls : ((X.tr (loadLeader L c)).take i).countP (issuesTo ((Bar.loadFull s).loc L c)) / 70
        + 1 ≤ okPolls ((Bar.loadFull s).loc L c) ((X.tr (computeThread L c ga)).take k))
    {x y z : Nat} {l : Loc}
    (hcov : AsyncCovers X (loadLeader L c, i) (.write (.load x y z)) l) :
    modelCausality L X l (.async (loadLeader L c, i) (.write (.load x y z)))
      (.thread (computeThread L c ga, k)) := by
  obtain ⟨j, pcw, par, acq, sc, hjk, hw, hu⟩ := MbarRing.UnitHandoff.exists_poll hpolls
  obtain ⟨hobs, hsame⟩ := load_observed hLd hI hB hN hX hb hc s hi hm ga hw hu
  exact hobs.write_before_later hX hsame hcov hjk hk

/-- **A write of a tile load is visible to every asynchronous operation whose issue a compute
thread's observing poll happens before** (class `WL` before `RF`: the poll, then the CTA
barrier, then the final-state store). -/
theorem load_before_async {c : Nat} (hc : c < L.grid) (s : Fin 3) {i pc al : Nat}
    {sp : TensorCopy.Spec} (hi : X.get (loadLeader L c, i) = some ⟨pc, .tensorIssue al sp⟩)
    (hm : sp.mbar = (Bar.loadFull s).loc L c) (ga : Fin 128) {j pcw p : Nat} {acq : Bool}
    {sc : MbarScope}
    (hw : X.get (computeThread L c ga, j) =
      some ⟨pcw, .wait ((Bar.loadFull s).loc L c) p true acq sc⟩)
    (hu : okPolls ((Bar.loadFull s).loc L c) ((X.tr (computeThread L c ga)).take j) =
      ((X.tr (loadLeader L c)).take i).countP (issuesTo ((Bar.loadFull s).loc L c)) / 70)
    {e : EvId} (hsame : SameCta L (loadLeader L c) e.1)
    (hbc : baseCausality L X (computeThread L c ga, j) e) {x y z : Nat} {l : Loc} {q : Part}
    (hcov : AsyncCovers X (loadLeader L c, i) (.write (.load x y z)) l)
    (hcov' : AsyncCovers X e q l) :
    modelCausality L X l (.async (loadLeader L c, i) (.write (.load x y z))) (.async e q) := by
  obtain ⟨hobs, hsame'⟩ := load_observed hLd hI hB hN hX hb hc s hi hm ga hw hu
  exact hobs.write_before_async hX hsame' hsame hcov hcov' hbc

/-- **A write of a tile load is visible to the loads of every later use of its stage** (class
`WL t` before `WL t'`, `t < t'`, same stage; more generally to every asynchronous operation the
load leader issues after one more successful poll of `loadEmpty s` than the load's use needs).
A compute thread polled `loadFull s` for the use, then arrived on `loadEmpty s`, and the load
leader's next poll of `loadEmpty s` observed that arrival. -/
theorem load_before_load {c : Nat} (hc : c < L.grid) (s : Fin 3) {i pc al : Nat}
    {sp : TensorCopy.Spec} (hi : X.get (loadLeader L c, i) = some ⟨pc, .tensorIssue al sp⟩)
    (hm : sp.mbar = (Bar.loadFull s).loc L c) {k : Nat}
    (hk : k < (X.tr (loadLeader L c)).length)
    (hpolls : ((X.tr (loadLeader L c)).take i).countP (issuesTo ((Bar.loadFull s).loc L c)) / 70
        + 1 + 1 ≤ okPolls ((Bar.loadEmpty s).loc L c) ((X.tr (loadLeader L c)).take k))
    {x y z : Nat} {l : Loc} {q : Part}
    (hcov : AsyncCovers X (loadLeader L c, i) (.write (.load x y z)) l)
    (hcov' : AsyncCovers X (loadLeader L c, k) q l) :
    modelCausality L X l (.async (loadLeader L c, i) (.write (.load x y z)))
      (.async (loadLeader L c, k) q) := by
  have hH := hLd.empty_handoff hI hB hN hX hb hc s
  -- the load leader's poll of the empty barrier that follows the use
  obtain ⟨w0, pcw, par, acq, sc, hw0, hwget, hwq⟩ := MbarRing.UnitHandoff.exists_poll hpolls
  -- a compute thread's arrival of the use, which that poll observed
  obtain ⟨xa, hxa, hs⟩ := hH (loadLeader L c) w0 pcw par acq sc _ rfl hwget hwq
    (computeThread L c 0) ⟨0, rfl⟩
  obtain ⟨rs, ⟨tx, cnt, pcx, hxget⟩, -⟩ := id hs
  have hg := (hLd.empty_arrive (V5.Frame.lt_of_get hX hxget) hxget).2.2.2.2.2
  rw [hxa] at hg
  -- and that thread's poll of the full barrier for the use
  obtain ⟨j, pcj, pj, acqj, scj, hjx, hjget, hjq⟩ := MbarRing.UnitHandoff.exists_poll hg
  have hje : arrivals ((Bar.loadEmpty s).loc L c) ((X.tr (computeThread L c 0)).take j) ≤
      ((X.tr (loadLeader L c)).take i).countP (issuesTo ((Bar.loadFull s).loc L c)) / 70 := by
    have := (List.take_sublist_take_left (l := X.tr (computeThread L c 0)) hjx.le).countP_le
      (p := arrivesOn ((Bar.loadEmpty s).loc L c))
    unfold arrivals at hxa ⊢
    omega
  have hbc : baseCausality L X (computeThread L c 0, j) (loadLeader L c, k) :=
    hH.baseCausality_of_counts rfl ⟨0, rfl⟩ hje hpolls hk
  have hsame : SameCta L (loadLeader L c) (loadLeader L c, k).1 :=
    sameCta_thr hb hc (s := 128) (t := 128) (by decide) (by decide)
  exact load_before_async hLd hI hB hN hX hb hc s hi hm 0 hjget hjq hsame hbc hcov hcov'

end load

section store
variable (hS : StoreFacts L X) (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents K X)
  (hX : Consistent L K A mem0 X) (hb : L.block = 192)
include hS hI hB hN hX hb

/-- **A compute thread's event is visible to the store leader's events after the poll of
`storeFull o` that follows it** (class `WO t` before `RG t'`, `t ≤ t'`: the leader's generic
reads of the partial tile). -/
theorem output_before_leader {c : Nat} (hc : c < L.grid) (o : Fin 2) (ga : Fin 128)
    {i k j : Nat} {l : Loc}
    (hj : arrivals ((Bar.storeFull o).loc L c) ((X.tr (computeThread L c ga)).take i) ≤ j)
    (hk : k < (X.tr (storeLeader L c)).length)
    (hpolls : j + 1 ≤ okPolls ((Bar.storeFull o).loc L c) ((X.tr (storeLeader L c)).take k)) :
    modelCausality L X l (.thread (computeThread L c ga, i)) (.thread (storeLeader L c, k)) :=
  .inl ((hS.full_handoff hI hB hN hX hb hc o).baseCausality_of_counts ⟨0, rfl⟩ ⟨ga, rfl⟩ hj
    hpolls hk)

/-- **The store leader's event is visible to a compute thread's events after the poll of
`storeEmpty o` that follows it** (class `RG t` before `WO t'`, `t < t'`). -/
theorem leader_before_output {c : Nat} (hc : c < L.grid) (o : Fin 2) (ga : Fin 128)
    {i k j : Nat} {l : Loc}
    (hj : arrivals ((Bar.storeEmpty o).loc L c) ((X.tr (storeLeader L c)).take k) ≤ j)
    (hi : i < (X.tr (computeThread L c ga)).length)
    (hpolls : j + 1 + 1 ≤
      okPolls ((Bar.storeEmpty o).loc L c) ((X.tr (computeThread L c ga)).take i)) :
    modelCausality L X l (.thread (storeLeader L c, k)) (.thread (computeThread L c ga, i)) :=
  .inl ((hS.empty_handoff hI hB hN hX hb hc o).baseCausality_of_counts ⟨ga, rfl⟩ ⟨0, rfl⟩ hj
    hpolls hi)

end store

end PTX.Kernels.FlashKdaFwd.Protocol

end

end
