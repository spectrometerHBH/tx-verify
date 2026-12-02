-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Contract
public import Lemmas.Hw.Tmem.AccessClass
import Kernels.TmlFa4Fwd.Proof.Lib.Static
public import Lemmas.Kernel.Safety.Handoff
import Lemmas.Protocol.NamedBarMember
import Lemmas.Protocol.CountNth
import Lemmas.Hw.Tmem.AllocWordOrder
import Lemmas.Exec.Order.OrderBaseCausality

public section

/-! # The Tensor Memory allocation's protocol (ERR-TMEM-RESOURCE, -NOT-RELEASED, -ACCESS-LIFETIME)

Warp 12 of each CTA allocates all 512 columns, relinquishes the permit and deallocates column 0,
in that order (`Tmem.One.Tmem1Facts L X 12`, `tmem1Facts`); the library then excludes
ERR-TMEM-RESOURCE and ERR-TMEM-NOT-RELEASED (`noResource`, `noRelease`). The deallocated column
is the one the lane read back from the allocation word, and that read returns column 0
(`word_read`): the allocation result store precedes it (`store_before`, Core's
`AllocResultBefore` hand-off), so the read has a source (`Hidden`); every write of the word is an
allocation result store (`TmemProto.word_writer`), and that store writes the column of the CTA's
first allocation record, column 0 (`store_zero`, `Tmem.One.alloc_zero`, Core's `ResultOk`).

ERR-TMEM-ACCESS-LIFETIME (`noAccess`) is `Tmem.Access.no_access_unsafe` with

* `accessInfo`: every access is a launched thread's MMA (`mma_access`: its group is its CTA) or a
  softmax or correction lane's `.32x32b` load or store of its stage's columns (`ldst_col`), and no
  `tcgen05.cp` or `shift` is issued (`MmaFacts.no_cp`, `no_shift`);
* `life`: every access follows lane 0 of warp 12's allocation through barrier 2's first
  rendezvous (`alloc_before`), and every load or store is waited on before barrier 2's second
  rendezvous, which precedes every deallocation (`ldst_before`, `dealloc_ord1`);
* `mmaDone`: a correction lane's stage-0 O-full poll, before that second rendezvous, observes
  every MMA's completion.

The thread facts the proof needs beyond `Iface.ThreadFacts` are `TmemFacts` (change request
`WP8-tmem`), and the facts it needs from other upper files are `TmemProto` (`o_observed` from
`Protocol/RingsTmem.lean`, `word_writer` from the shared-memory writer classification). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface Tmem.Pair

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The Tensor Memory allocation word of CTA `c` (`[312, 316)` of its shared window). -/
@[expose] def wordLoc (L : Launch) (c : Nat) : Loc := ⟨.shared, c, L.sharedBase + 312⟩

/-- Whether an event is a `tcgen05.ld` or `tcgen05.st`. -/
@[expose] def isLdSt (e : Event) : Bool :=
  match e.kind with | .tc (.ld ..) | .tc (.st ..) => true | _ => false

/-- The 32-bit allocation result of column `col`, as stored. -/
abbrev colBytes (col : Nat) : List Byte := (Value.bits 32 (BitVec.ofNat 64 col)).toBytes

/-- **The thread facts of the Tensor Memory lifetime protocol that `Iface.ThreadFacts` does not
state yet** (change request `WP8-tmem` in `/tmp/tml_v5_iface_cr.md`). -/
structure TmemFacts (L : Launch) (X : Execution) : Prop where
  /-- Every resource operation is of group one, and a thread's `n`-th has the shape `n` (WP3). -/
  res_shape : ∀ {g k pc grp dst act}, g < L.threads →
    At X g k ⟨pc, .tc (.resource grp dst act)⟩ → grp = .one ∧ TmemShape (tmemOps (pre X g k)) act
  /-- A lane of warp 12 exits after its three resource operations (WP3). -/
  res_exit : ∀ {g k pc}, g < L.threads → IsMma L g → At X g k ⟨pc, .exit⟩ →
    tmemOps (pre X g k) = 3
  /-- An allocation writes its result to the CTA's allocation word (WP3). -/
  alloc_dst : ∀ {g k pc grp dst n}, g < L.threads →
    At X g k ⟨pc, .tc (.resource grp dst (.alloc n))⟩ → dst = some (wordLoc L (cta L g))
  /-- Lane 0's event after its allocation is the allocation's result store (WP3). -/
  alloc_store : ∀ {g j pc grp dst n}, g < L.threads → lane L g = 0 →
    At X g j ⟨pc, .tc (.resource grp (some dst) (.alloc n))⟩ → j + 1 < (X.tr g).length →
    ∃ bs, At X g (j + 1) ⟨pc, .wr { loc := dst, size := 4 } bs⟩
  /-- A deallocation frees the column its lane read from the allocation word after its
  allocation (WP3). -/
  dealloc_word : ∀ {g k pc grp dst a n}, g < L.threads →
    At X g k ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩ →
    ∃ j r pcj pcr grp' nn ra bs, j < r ∧ r < k ∧
      At X g j ⟨pcj, .tc (.resource grp' (some (wordLoc L (cta L g))) (.alloc nn))⟩ ∧
      At X g r ⟨pcr, .rd ra bs⟩ ∧ ra.loc = wordLoc L (cta L g) ∧ ra.size = 4 ∧
      ∀ col, bs = (colBytes col).map some → a = col % 2 ^ 32
  /-- Arrivals on barrier 2 are made by warps 0 to 12 (WP1). -/
  bar_warp : ∀ {g k pc cnt md}, g < L.threads → At X g k ⟨pc, .bar barTmem cnt md⟩ →
    warp L g < 13
  /-- Warp 12's barrier-2 events and every thread's first one are syncs (WP1). -/
  bar_sync : ∀ {g k pc cnt md}, g < L.threads → At X g k ⟨pc, .bar barTmem cnt md⟩ →
    (IsMma L g ∨ bars X g k barTmem = 0) → md = .sync
  /-- A thread of warps 0 to 12 exits after two barrier-2 events (WP1). -/
  bar_exit : ∀ {g k pc}, g < L.threads → warp L g < 13 → At X g k ⟨pc, .exit⟩ →
    2 ≤ bars X g k barTmem
  /-- A lane of warp 12 allocates before its first barrier-2 event (WP3). -/
  alloc_bar : ∀ {g i pc cnt md}, g < L.threads → IsMma L g →
    At X g i ⟨pc, .bar barTmem cnt md⟩ →
    ∃ j < i, ∃ pc' grp dst n, At X g j ⟨pc', .tc (.resource grp dst (.alloc n))⟩ ∧
      bars X g j barTmem = 0
  /-- A deallocation follows two barrier-2 events of its lane (WP3). -/
  dealloc_bar : ∀ {g k pc grp dst a n}, g < L.threads →
    At X g k ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩ → 2 ≤ bars X g k barTmem
  /-- An MMA follows a barrier-2 event of its lane (WP3). -/
  mma_bar : ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → 1 ≤ bars X g k barTmem
  /-- Only warp 12 issues MMAs (WP1/WP3: the other roles' code has none). -/
  mma_warp : ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g
  /-- A `tcgen05.ld` or `tcgen05.st` is a softmax or correction lane's `.32x32b` access, between
  its two barrier-2 events (WP4, WP5). -/
  ldst : ∀ {g k e}, g < L.threads → At X g k e → isLdSt e = true →
    (IsSoft L g ∨ IsCorr L g) ∧ bars X g k barTmem = 1
  ldst_shape : ∀ {g k pc a vals sh}, g < L.threads →
    (At X g k ⟨pc, .tc (.ld a vals sh)⟩ ∨ At X g k ⟨pc, .tc (.st a vals sh)⟩) → sh = .s32x32b
  /-- A softmax load's `wait::ld` precedes the lane's later barrier-2 event. -/
  soft_ld_wait : ∀ {g k a vals}, g < L.threads → IsSoft L g → X.TLd (g, k) a vals .s32x32b →
    ∀ f pc cnt md, k < f → At X g f ⟨pc, .bar barTmem cnt md⟩ →
    ∃ w pc', k < w ∧ w < f ∧ At X g w ⟨pc', .tc .waitLd⟩
  /-- A correction lane of a CTA whose MMA lane issues an MMA polls stage 0's O-full object before
  its second barrier-2 arrival (WP5 with the tile schedule). -/
  corr_end : ∀ {g h i j pc cnt md e}, g < L.threads → h < L.threads → IsCorr L g → IsMma L h →
    cta L g = cta L h → At X g i ⟨pc, .bar barTmem cnt md⟩ → bars X g i barTmem = 1 →
    At X h j e → isMmaEv e = true → 1 ≤ polls L X g i (.oFull 0)

/-- The MMA and synchronization facts supply the thread side of Tensor Memory lifetime. -/
theorem tmemFacts (ht : ThreadFacts L X) : TmemFacts L X where
  res_shape hg he := (ht.mma.tmem1.event hg he).2
  res_exit := ht.mma.tmem_exit
  alloc_dst := ht.mma.alloc_dst
  alloc_store := ht.mma.alloc_store
  dealloc_word := ht.mma.dealloc_word
  bar_warp := ht.sched.bar_warp
  bar_sync := ht.sched.bar_sync
  bar_exit := ht.sched.bar_exit
  alloc_bar := ht.mma.alloc_bar
  dealloc_bar := ht.mma.dealloc_bar
  mma_bar := ht.mma.mma_bar
  mma_warp := ht.mma.mma_role
  ldst := ht.sched.ldst
  ldst_shape := ht.sched.ldst_shape
  soft_ld_wait := ht.soft.ld_wait
  corr_end := ht.corr.corr_end

/-- **The protocol facts the Tensor Memory lifetime needs from other upper files.**

* `o_observed` (WP7, `Protocol/RingsTmem.lean`): a correction lane's successful poll of its
  CTA's stage-0 O-full object observes the completion of every MMA of the CTA.
* `word_writer` (`Protocol/Shared.lean`, the writer classification of shared memory): every write
  of a byte of a CTA's allocation word is lane 0 of warp 12's allocation result store. -/
structure TmemProto (L : Launch) (X : Execution) : Prop where
  o_observed : ∀ {i : EvId} {h k pc par acq ws}, Tmem.Access.IsMma X i → h < L.threads →
    IsCorr L h → cta L h = cta L i.1 →
    At X h k ⟨pc, .wait ((Mb.oFull 0).loc L (cta L h)) par true acq ws⟩ →
    AsyncCopy.AsyncObserved X i .mmaDone (h, k) acq ws
  word_writer : ∀ {w a bs l}, X.MemWrites w a bs → a.Covers l → l.space = .shared →
    L.sharedBase + 312 ≤ l.addr → l.addr < L.sharedBase + 316 →
    ∃ g j pc grp n, w = .thread (g, j + 1) ∧ g < L.threads ∧ IsMma L g ∧ lane L g = 0 ∧
      cta L g = l.cta ∧ At X g j ⟨pc, .tc (.resource grp (some a.loc) (.alloc n))⟩

/-! ## The allocating warp's operations -/

/-- **The resource operations of warp 12** (`Tmem.One.Tmem1Ops`). -/
theorem tmem1Ops (hp : Pre p L m) (ht : ThreadFacts L X) (hf : TmemFacts L X) :
    Tmem.One.Tmem1Ops L X 12 where
  warp_lt := by rw [hp.block]; decide
  event hg he := ⟨ht.mma.tmem_ops hg he rfl, hf.res_shape hg he⟩

/-- Lane 0 of warp 12 of a CTA is thread `cta * block + 384`. -/
theorem lane0_eq (hp : Pre p L m) {g : Nat} (h12 : IsMma L g) (hl : lane L g = 0) :
    g = cta L g * L.block + 12 * 32 := by
  have := Nat.div_add_mod g L.block
  simp only [IsMma, warp, lane, cta] at h12 hl ⊢
  rw [hp.block] at h12 hl this ⊢
  omega

/-- Two allocations of one thread are one event (each is its thread's first operation). -/
theorem alloc_index (hf : TmemFacts L X) {g i j pc pc' : Nat} {grp grp' : CtaGroup}
    {dst dst' : Option Loc} {n n' : Nat} (hg : g < L.threads)
    (hi : At X g i ⟨pc, .tc (.resource grp dst (.alloc n))⟩)
    (hj : At X g j ⟨pc', .tc (.resource grp' dst' (.alloc n'))⟩) : i = j := by
  have h1 := (shape_alloc (hf.res_shape hg hi).2).1
  have h2 := (shape_alloc (hf.res_shape hg hj).2).1
  exact tmemOp_unique ⟨⟨_, _, _, _, hi⟩, h1⟩ ⟨⟨_, _, _, _, hj⟩, h2⟩

/-- **The allocation result store writes column 0.** -/
theorem store_zero (hX : Consistent L kernel Assumptions.all m X) (hp : Pre p L m)
    (ht : ThreadFacts L X) (hf : TmemFacts L X) {z j pc pc' : Nat} {grp : CtaGroup}
    {dst : Option Loc} {n : Nat} {a : Acc} {bs : List Byte} (hz : z < L.threads)
    (h12 : IsMma L z) (hl : lane L z = 0)
    (h1 : At X z j ⟨pc, .tc (.resource grp dst (.alloc n))⟩)
    (h2 : At X z (j + 1) ⟨pc', .wr a bs⟩) : bs = colBytes 0 := by
  have hto := tmem1Ops hp ht hf
  obtain ⟨h0, rfl⟩ := shape_alloc (hf.res_shape hz h1).2
  have hg := lane0_eq hp h12 hl
  have hlen : j + 1 < (X.tr z).length := len_of_get h2
  have hpos : 0 < opsAt X z (j + 1) := by
    have := tmemOps_lt h1 rfl (show j < j + 1 by omega)
    simp only [opsAt, pre] at h0 ⊢
    omega
  rw [hg] at hlen hpos
  obtain ⟨r, hr, hr0⟩ := Tmem.One.first_recorded hX hto hlen hpos
  obtain ⟨hcta, hw, -, hreq, hle, hls⟩ := Tmem.One.record_info hX hto hr
  rw [← hg] at hle hls hr0
  have hidx : r.own.indices 0 = j :=
    tmemOp_unique ⟨⟨_, _, _, _, hle⟩, hr0⟩ ⟨⟨_, _, _, _, h1⟩, h0⟩
  rw [hr0] at hls
  simp only [TmemShape] at hls
  rw [← hreq] at hls
  obtain ⟨col, ha⟩ := Tmem.Action.request_eq_alloc hls
  obtain ⟨-, rfl⟩ := Tmem.One.alloc_zero hX hto hr _ _ ha
  have hev : r.own.event L 0 = (z, j) := by
    simp only [WarpRequest.event, hcta, hw, Fin.val_zero, Nat.add_zero, hidx]
    rw [← hg]
  exact hX.tmemPairResult (z, j) pc grp dst 512 h1 _ r 0 hr hev ha pc' a bs h2

/-- **The allocation result store precedes a read-back of the word** at every byte of it. -/
theorem store_before (hf : TmemFacts L X) (hX : Consistent L kernel Assumptions.all m X)
    {g j r pcj pcr nn : Nat} {grp : CtaGroup} {ra : Acc} {bs : List (Option Byte)}
    (hg : g < L.threads) (hjr : j < r)
    (hj : At X g j ⟨pcj, .tc (.resource grp (some (wordLoc L (cta L g))) (.alloc nn))⟩)
    (hr : At X g r ⟨pcr, .rd ra bs⟩) :
    ∃ s bs0, (∃ pcs, X.get s = some ⟨pcs, .wr { loc := wordLoc L (cta L g), size := 4 } bs0⟩) ∧
      ∀ l, ra.Covers l → (wordLoc L (cta L g)).InRange 4 l →
        modelCausality L X l (.thread s) (.thread (g, r)) := by
  by_cases hl : lane L g = 0
  · obtain ⟨bs0, hs⟩ := hf.alloc_store hg hl hj
      (by have : r < (X.tr g).length := len_of_get hr; omega)
    have hAR : AllocResult L X (g, j + 1) (g, j) (wordLoc L (cta L g)) :=
      ⟨⟨⟨hg, hg, rfl⟩, rfl⟩, hl, rfl, rfl, j, pcj, grp, nn, _, bs0, rfl, hj, hj,
        ⟨⟨_, hj, rfl⟩, rfl⟩, ⟨⟨_, hj, rfl⟩, rfl⟩, hs⟩
    exact ⟨(g, j + 1), bs0, ⟨pcj, hs⟩, fun l hc hin =>
      modelCausality.of_allocResultBefore L ⟨j, _, ra, bs, hAR, hjr, hin, ⟨pcr, hr⟩, hc⟩⟩
  · obtain ⟨s, -, -, ⟨bs0, hs⟩, hcaus⟩ := alloc_word_order hX hj hjr (len_of_get hr) hl
    exact ⟨s, bs0, ⟨pcj, hs⟩, fun l hc hin => hcaus hr hc hin⟩

/-- **The read-back of the allocation word returns column 0**: the result store precedes it, so
the read has a source (`Hidden`), and every write of the word is an allocation result store
(`TmemProto.word_writer`), which writes column 0 (`store_zero`). -/
theorem word_read (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hf : TmemFacts L X) (hq : TmemProto L X)
    {g j r pcj pcr nn : Nat} {grp : CtaGroup} {ra : Acc} {bs : List (Option Byte)}
    (hg : g < L.threads) (hjr : j < r)
    (hj : At X g j ⟨pcj, .tc (.resource grp (some (wordLoc L (cta L g))) (.alloc nn))⟩)
    (hr : At X g r ⟨pcr, .rd ra bs⟩) (hloc : ra.loc = wordLoc L (cta L g)) (hsz : ra.size = 4) :
    bs = (colBytes 0).map some := by
  obtain ⟨s, bs0, ⟨pcs, hs⟩, hcaus⟩ := store_before hf hX hg hjr hj hr
  have hrd : X.MemReads (.thread (g, r)) ra bs := .inl ⟨pcr, hr⟩
  obtain ⟨hlen, hbytes⟩ := hX.rf _ ra bs hrd
  have hcl : (colBytes 0).length = 4 := by simp [colBytes, Value.toBytes, Value.bytes]
  apply List.ext_getElem?
  intro k
  by_cases hk : k < 4
  · have hcov : ra.Covers (ra.loc.at k) := by
      simp only [Acc.Covers, Loc.InRange, Loc.at, hsz]; exact ⟨trivial, trivial, by omega, by omega⟩
    have hin : (wordLoc L (cta L g)).InRange 4 (ra.loc.at k) := by
      rw [hloc]; simp only [Loc.InRange, Loc.at]; exact ⟨trivial, trivial, by omega, by omega⟩
    have hh := hX.hidden (.thread (g, r)) ra bs k (.thread s)
      { loc := wordLoc L (cta L g), size := 4 } bs0 hrd (by omega) (.inl ⟨pcs, hs⟩) hin
      (.direct (hcaus _ hcov hin))
    have hb := hbytes k (by omega)
    revert hh hb
    cases hrf : X.rf (.thread (g, r)) k with
    | none => intro hh; exact hh.elim
    | some w' =>
      intro _ hb
      obtain ⟨a', bs', hw', hcov', hbk⟩ := hb
      have hsp : (ra.loc.at k).space = .shared := by rw [hloc]; rfl
      have hlo : L.sharedBase + 312 ≤ (ra.loc.at k).addr := by
        rw [hloc]; simp only [Loc.at, wordLoc]; omega
      have hhi : (ra.loc.at k).addr < L.sharedBase + 316 := by
        rw [hloc]; simp only [Loc.at, wordLoc]; omega
      obtain ⟨g', j', pc', grp', n', rfl, hg', h12', hl', -, hal⟩ :=
        hq.word_writer hw' hcov' hsp hlo hhi
      obtain ⟨pcw, hw⟩ : ∃ pcw, X.get (g', j' + 1) = some ⟨pcw, .wr a' bs'⟩ := by
        rcases hw' with hw | ⟨old, hrmw⟩
        · exact hw
        · exact (noActualRmw hX hrmw).elim
      have hb0 := store_zero hX hp ht hf hg' h12' hl' hal hw
      have hal' := hf.alloc_dst hg' hal
      simp only [Option.some.injEq] at hal'
      rw [hbk, List.getElem?_map, hb0]
      simp only [wbyte, Loc.at, hloc, hal', wordLoc]
      rw [show L.sharedBase + 312 + k - (L.sharedBase + 312) = k by omega,
        List.getElem?_eq_getElem (by rw [hcl]; omega)]
      rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [hcl]; omega)]

/-- **A deallocation frees column 0.** -/
theorem dealloc_zero (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hf : TmemFacts L X) (hq : TmemProto L X) {g k pc a n : Nat}
    {grp : CtaGroup} {dst : Option Loc} (hg : g < L.threads)
    (hk : At X g k ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩) : a = 0 := by
  obtain ⟨j, r, pcj, pcr, grp', nn, ra, bs, hjr, -, hj, hr, hloc, hsz, hcol⟩ :=
    hf.dealloc_word hg hk
  rw [hcol 0 (word_read hp hX ht hf hq hg hjr hj hr hloc hsz)]
  rfl

/-- **The Tensor Memory facts of warp 12** (`Tmem.One.Tmem1Facts`). -/
theorem tmem1Facts (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hf : TmemFacts L X) (hq : TmemProto L X) :
    Tmem.One.Tmem1Facts L X 12 where
  toTmem1Ops := tmem1Ops hp ht hf
  dealloc hg hk := dealloc_zero hp hX ht hf hq hg hk
  exit hg hw hk := hf.res_exit hg hw hk

/-- **ERR-TMEM-RESOURCE**: warp 12's allocator history replays without a fault. -/
theorem noResource (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (_hl : LocalSafety L m X) (hf : TmemFacts L X) (hq : TmemProto L X) :
    ¬ Tmem.Pair.ResourceUnsafe L X :=
  Tmem.One.no_resource_unsafe hX (tmem1Facts hp hX ht hf hq)

/-- **ERR-TMEM-NOT-RELEASED**: warp 12 releases its columns before it returns. -/
theorem noRelease (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (_hl : LocalSafety L m X) (hf : TmemFacts L X) (hq : TmemProto L X) :
    ¬ Tmem.Pair.ReleaseUnsafe L X :=
  Tmem.One.no_release_unsafe hX (tmem1Facts hp hX ht hf hq)

/-! ## Trace counting helpers -/

private theorem count_mono (P : Event → Bool) (es : List Event) {i j : Nat} (h : i ≤ j) :
    (es.take i).countP P ≤ (es.take j).countP P :=
  (List.take_sublist_take_left h).countP_le

private theorem count_succ (P : Event → Bool) {g i : Nat} {ev : Event}
    (he : X.get (g, i) = some ev) :
    ((X.tr g).take (i + 1)).countP P = ((X.tr g).take i).countP P + if P ev then 1 else 0 := by
  rw [List.take_add_one, show (X.tr g)[i]? = some ev from he, Option.toList_some,
    List.countP_append, List.countP_singleton]

private theorem count_le_all (P : Event → Bool) {g j : Nat} :
    ((X.tr g).take j).countP P ≤ (X.tr g).countP P :=
  (List.take_sublist _ _).countP_le

/-- The `c`-th event satisfying `P` before position `f`. -/
private theorem nth_before (P : Event → Bool) {g f c : Nat}
    (h : c + 1 ≤ ((X.tr g).take f).countP P) :
    ∃ b ev, b < f ∧ X.get (g, b) = some ev ∧ P ev = true ∧ ((X.tr g).take b).countP P = c := by
  obtain ⟨b, ev, hb, hP, hc⟩ := MbarRing.Slot.exists_nth_countP P h
  have hbf : b < f := by
    have := (List.getElem?_eq_some_iff.mp hb).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hbf.le] at hc
  refine ⟨b, ev, hbf, ?_, hP, hc⟩
  change (X.tr g)[b]? = _
  rw [← hb, List.getElem?_take, ite_eq_left hbf]

/-- The `c`-th event satisfying `P` of a whole trace. -/
private theorem nth_of (P : Event → Bool) {g c : Nat} (h : c + 1 ≤ (X.tr g).countP P) :
    ∃ b ev, X.get (g, b) = some ev ∧ P ev = true ∧ ((X.tr g).take b).countP P = c := by
  obtain ⟨b, ev, -, hb, hP, hc⟩ := nth_before (X := X) P (g := g) (f := (X.tr g).length)
    (by rw [List.take_length]; exact h)
  exact ⟨b, ev, hb, hP, hc⟩

/-! ## Every access is of its CTA, below column 512 (`Tmem.Access.AccessInfo`) -/

/-- An A cell is in one of the group's CTAs and below column 512. -/
theorem aCell_col {s : TcMma.OperandSpec} {index : Nat} {c : TcMma.Cell} {b : Nat}
    (h : TcMma.aCell s index = some (c, b)) :
    (c.cta = s.lowCta ∨ c.cta = s.highCta) ∧ c.column < 512 := by
  unfold TcMma.aCell at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨a, -, h⟩ := h
  have hb : 0 < s.descriptor.kind.k * s.descriptor.kind.width := by
    cases s.descriptor.kind <;> simp [TcMma.Kind.k, TcMma.Kind.width]
  have hm := Nat.mod_lt index hb
  have hq : index % (s.descriptor.kind.k * s.descriptor.kind.width) / 4 <
      (s.descriptor.kind.k * s.descriptor.kind.width + 3) / 4 := by omega
  split_ifs at h with hc <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, -⟩ := h <;> exact ⟨by simp, by have := hc.2.2.1; dsimp only; omega⟩

/-- **An MMA's Tensor Memory cells** are in the issuer's CTA, below column 512. -/
theorem mma_access (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {e : EvId}
    {cell : TcMma.Cell} (h : X.MmaAccess e cell) :
    e.1 < L.threads ∧ cell.cta = e.1 / L.block ∧ cell.column < 512 ∧ Tmem.Access.IsMma X e := by
  have key : ∀ {d s acc mask}, X.MmaIssue e d s acc mask →
      e.1 < L.threads ∧ s.lowCta = e.1 / L.block ∧ s.highCta = e.1 / L.block := by
    intro d s acc mask hi
    obtain ⟨pc, he⟩ := hi
    have hg : e.1 < L.threads := V5.Frame.lt_of_get hX (k := e.2) he
    obtain ⟨hgrp, ctas, hc, hl, hh⟩ := Mma.actualMmaOwnership hX ⟨pc, he⟩
    rw [hgrp, PTX.Kernels.TmlFa4Fwd.Mma.singleCtaGroup hp hg] at hc
    cases hc
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hl hh
    exact ⟨hg, hl.symm, hh.symm⟩
  rcases h with ⟨d, s, acc, mask, row, col, hi, hw⟩ | ⟨d, s, mask, row, col, hi, hr⟩ |
      ⟨d, s, acc, mask, idx, b, hi, ha⟩
  · obtain ⟨hg, hl, hh⟩ := key hi
    have hr := TcMma.writeCell_resultCell hw
    refine ⟨hg, ?_, (TcMma.resultCell_bounds hr).2, ⟨_, _, _, _, hi⟩⟩
    rcases TcMma.resultCell_cta hr with h | h <;> rw [h] <;> assumption
  · obtain ⟨hg, hl, hh⟩ := key hi
    refine ⟨hg, ?_, (TcMma.resultCell_bounds hr).2, ⟨_, _, _, _, hi⟩⟩
    rcases TcMma.resultCell_cta hr with h | h <;> rw [h] <;> assumption
  · obtain ⟨hg, hl, hh⟩ := key hi
    obtain ⟨hc, hcol⟩ := aCell_col ha
    refine ⟨hg, ?_, hcol, ⟨_, _, _, _, hi⟩⟩
    rcases hc with h | h <;> rw [h] <;> assumption

/-- A softmax or correction lane's `.32x32b` load or store cell is below column 512. -/
theorem ldst_col (ht : ThreadFacts L X) (hf : TmemFacts L X) {g k a j : Nat}
    {vals : List Value} {sh : TcShape} (hg : g < L.threads) (hj : j < vals.length)
    (he : X.TLd (g, k) a vals sh ∨ X.TSt (g, k) a vals sh) :
    sh = .s32x32b ∧ (tcDataCell32 L g a j).column < 512 := by
  have hsh : sh = .s32x32b := by
    rcases he with ⟨pc, he⟩ | ⟨pc, he⟩
    · exact hf.ldst_shape hg (.inl he)
    · exact hf.ldst_shape hg (.inr he)
  subst hsh
  refine ⟨rfl, ?_⟩
  have hrole : IsSoft L g ∨ IsCorr L g := by
    rcases he with ⟨pc, he⟩ | ⟨pc, he⟩
    · exact (hf.ldst hg he rfl).1
    · exact (hf.ldst hg he rfl).1
  rcases hrole with hs | hc
  · have h8 : softStage L g < 2 := by simp only [softStage]; simp only [IsSoft] at hs; omega
    rcases he with he | he
    · have := (ht.soft.ld hg hs he).2 j hj
      simp only [Tm.InS] at this; omega
    · have := (ht.soft.st hg hs he).1 j hj
      simp only [Tm.InP] at this; omega
  · rcases he with he | he
    · obtain ⟨st, hst, hcells, -, -⟩ := ht.corr.ld_round hg hc.1 hc.2 he
      have := hcells j hj
      simp only [Tm.InO] at this; omega
    · obtain ⟨st, hst, hc, -⟩ := ht.corr.st hg hc he
      have := hc j hj
      simp only [Tm.InO] at this; omega

/-- **Every Tensor Memory access is a launched thread's MMA, load or store of a cell of its CTA
below column 512, and no copy or shift is issued.** -/
theorem accessInfo (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hf : TmemFacts L X) : Tmem.Access.AccessInfo L X := by
  refine ⟨fun {e cell} h => ?_, fun i c ⟨pc, he⟩ => ?_, fun i s ⟨pc, he⟩ => ?_⟩
  · obtain ⟨g, k⟩ := e
    rcases h with h | ⟨j, a, vals, sh, ⟨pc, he⟩, hj, rfl⟩ | ⟨a, vals, sh, j, ⟨pc, he⟩, hj, rfl⟩ |
        ⟨c, -, -, -, ⟨pc, he⟩, -⟩ | ⟨s, ⟨pc, he⟩, -⟩ | ⟨s, ⟨pc, he⟩, -⟩
    · obtain ⟨h1, h2, h3, h4⟩ := mma_access hp hX h
      exact ⟨h1, h2, h3, Or.inl h4⟩
    · have hg := V5.Frame.lt_of_get hX he
      obtain ⟨rfl, hcol⟩ := ldst_col ht hf hg hj (.inl ⟨pc, he⟩)
      rw [tcDataCell_s32x32b]
      exact ⟨hg, rfl, hcol, Or.inr (Or.inl ⟨a, vals, .s32x32b, pc, he⟩)⟩
    · have hg := V5.Frame.lt_of_get hX he
      obtain ⟨rfl, hcol⟩ := ldst_col ht hf hg hj (.inr ⟨pc, he⟩)
      rw [tcDataCell_s32x32b]
      exact ⟨hg, rfl, hcol, Or.inr (Or.inr ⟨a, vals, .s32x32b, pc, he⟩)⟩
    · exact (ht.mma.no_cp c (V5.Frame.lt_of_get hX he) he rfl).elim
    · exact (ht.mma.no_shift s (V5.Frame.lt_of_get hX he) he rfl).elim
    · exact (ht.mma.no_shift s (V5.Frame.lt_of_get hX he) he rfl).elim
  · exact ht.mma.no_cp c (V5.Frame.lt_of_get hX he) he rfl
  · exact ht.mma.no_shift s (V5.Frame.lt_of_get hX he) he rfl

/-! ## Barrier 2 -/

/-- `Frame.Handoff.of_bar_upTo_ord` of `Lemmas/Kernel/BarUpTo.lean` (that module does not build
at HEAD: it opens the removed namespace `PTX.PCC`). -/
private theorem bar_handoff {K : Kernel} {A : List Assumption} {mem0 : Mem0}
    (hX : Consistent L K A mem0 X) {count : Option Nat} {p : Finset Nat}
    {id : Nat}
    (hS : NamedBar.Sources L X count p id) (hG : NamedBar.Shape L count p id)
    {syncs prod : Nat → Prop}
    (n : Nat)
    (hsync : ∀ h j pc cnt mode, syncs h → X.get (h, j) = some ⟨pc, .bar id cnt mode⟩ →
      ((X.tr h).take j).countP (Execution.isBarId id) < n → mode = .sync)
    (hexit : ∀ g, g < L.threads → (g % L.block) / 32 ∈ p → prod g →
      (∃ j pc, X.get (g, j) = some ⟨pc, .exit⟩) → n ≤ (X.tr g).countP (Execution.isBarId id)) :
    Frame.Handoff L X (fun g h => SameCta L g h ∧ (g % L.block) / 32 ∈ p ∧ syncs h ∧ prod g)
      (fun i => ((X.tr i.1).take (i.2 + 1)).countP (Execution.isBarId id))
      (fun i => min (((X.tr i.1).take i.2).countP (Execution.isBarId id)) n) := by
  rintro g h e f ⟨hsame, hpg, hsh, hpr⟩ hf hlt0
  simp only at hlt0
  have hlt : ((X.tr g).take (e + 1)).countP (Execution.isBarId id) <
      ((X.tr h).take f).countP (Execution.isBarId id) := lt_of_lt_of_le hlt0 (Nat.min_le_left _ _)
  have hltn : ((X.tr g).take (e + 1)).countP (Execution.isBarId id) < n :=
    lt_of_lt_of_le hlt0 (Nat.min_le_right _ _)
  set q := ((X.tr g).take (e + 1)).countP (Execution.isBarId id) with hq
  have hgt : g < L.threads := hsame.1
  have hht : h < L.threads := hsame.2.1
  -- the consumer's barrier of ordinal `q`
  obtain ⟨j, ev, hj, hbj, hcj⟩ := MbarRing.Slot.exists_nth_countP (Execution.isBarId id)
    (show q + 1 ≤ ((X.tr h).take f).countP (Execution.isBarId id) by omega)
  have hjf : j < f := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hjf.le] at hcj
  have hgetj : X.get (h, j) = some ev := by
    change (X.tr h)[j]? = some ev
    rw [← hj, List.getElem?_take, ite_eq_left hjf]
  obtain ⟨pcj, kj⟩ := ev
  cases kj with
  | bar idj cntj modej =>
    simp only [Execution.isBarId, beq_iff_eq] at hbj
    subst hbj
    have hmj := hsync h j pcj cntj modej hsh hgetj (by omega)
    subst hmj
    have hfb : X.IsBarrier (h, j) idj cntj pcj := hgetj
    have hph : (h % L.block) / 32 ∈ p := (hS.sync hfb hht).1
    -- the producer's arrival of the same ordinal
    obtain ⟨i, pci, mi, hbi, hci⟩ := hS.member_arrival_any hX hG hfb (by simp only; omega)
      (show g / L.block = h / L.block from hsame.2.2) hpg (by
        rintro hex
        have hall := hexit g hgt hpg hpr hex
        have hge : q + 1 ≤ (X.tr g).countP (Execution.isBarId idj) := by omega
        obtain ⟨i, ev', hi, hbi, hci⟩ :=
          MbarRing.Slot.exists_nth_countP (Execution.isBarId idj) hge
        obtain ⟨pci, ki⟩ := ev'
        cases ki with
        | bar idi cnti modei =>
          simp only [Execution.isBarId, beq_iff_eq] at hbi
          subst hbi
          have hcnti := (hS (g, i) pci cnti ⟨modei, hi⟩ hgt).2
          subst hcnti
          exact ⟨i, pci, modei, hi, by simp only; omega⟩
        | _ => simp [Execution.isBarId] at hbi)
    simp only at hci
    have hiq : ((X.tr g).take i).countP (Execution.isBarId idj) = q := hci.trans hcj
    have hei : e < i := by
      by_contra hle
      have h1 := Frame.Handoff.countP_take_succ_ge (P := Execution.isBarId idj) (es := X.tr g)
        (e := e) hbi
        (by simp [Execution.isBarId]) (by omega)
      rw [hiq, ← hq] at h1
      omega
    exact NamedBar.Sources.arrive_sync_baseCausality hX hS hG hsame hbi hfb (by omega)
      (by omega) hei hjf hf
  | _ => simp [Execution.isBarId] at hbj


/-- Barrier 2's arrivals: warps 0 to 12, 416 threads. -/
theorem srcs2 (ht : ThreadFacts L X) (hf : TmemFacts L X) :
    NamedBar.Sources L X (some 416) (Finset.range 13) 2 := by
  rintro ⟨h, i⟩ pc cnt ⟨mode, he⟩ hh
  refine ⟨Finset.mem_range.mpr (hf.bar_warp hh he), ?_⟩
  rw [ht.sched.bar_count hh he rfl]
  decide

/-- Barrier 2's group: warps 0 to 12, 416 threads. -/
theorem shape2 (hp : Pre p L m) : NamedBar.Shape L (some 416) (Finset.range 13) 2 where
  pos := by simp
  target := by rw [hp.block]; rfl
  bound := by intro w hw; rw [hp.block]; simp at hw; omega
  id_lt := by decide

private theorem bars_tmem_eq {g k : Nat} :
    bars X g k barTmem = ((X.tr g).take k).countP (Execution.isBarId 2) := rfl

/-- A barrier-2 event of a thread. -/
private theorem bar2_form {g b : Nat} {ev : Event} (hb : X.get (g, b) = some ev)
    (hP : Execution.isBarId 2 ev = true) :
    ∃ pc cnt md, X.get (g, b) = some ⟨pc, .bar 2 cnt md⟩ := by
  obtain ⟨pc, cnt, md, rfl⟩ := NamedBar.isBarId_form hP
  exact ⟨pc, cnt, md, hb⟩

/-- A thread of warps 0 to 12 that exits has made its barrier-2 arrival of ordinal `c < 2`. -/
private theorem exit_arrival (ht : ThreadFacts L X) (hf : TmemFacts L X) {g c : Nat}
    (hg : g < L.threads) (hw : warp L g < 13) (hc : c < 2)
    (hex : ∃ j pcx, X.get (g, j) = some ⟨pcx, .exit⟩) :
    ∃ i pc' md, X.get (g, i) = some ⟨pc', .bar 2 (some 416) md⟩ ∧
      ((X.tr g).take i).countP (Execution.isBarId 2) = c := by
  obtain ⟨jx, pcx, hx⟩ := hex
  have h2 := hf.bar_exit hg hw hx
  have hle := count_le_all (X := X) (Execution.isBarId 2) (g := g) (j := jx)
  obtain ⟨i, ev, hi, hP, hci⟩ := nth_of (X := X) (Execution.isBarId 2) (g := g) (c := c)
    (by simp only [bars_tmem_eq] at h2; omega)
  obtain ⟨pci, cnti, mi, hi'⟩ := bar2_form hi hP
  have hcnt := (srcs2 ht hf (g, i) pci cnti ⟨mi, hi'⟩ hg).2
  subst hcnt
  exact ⟨i, pci, mi, hi', hci⟩

/-- **Every MMA, load and store follows lane 0 of warp 12's allocation** of its CTA, in
causality, through barrier 2's first rendezvous, and that lane has an event after it. -/
theorem alloc_before (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hf : TmemFacts L X) {e : EvId} {a : Nat} {vals : List Value}
    {sh : TcShape} (hk : Tmem.Access.IsMma X e ∨ X.TLd e a vals sh ∨ X.TSt e a vals sh) :
    ∃ j pc grp dst n, X.get ((e.1 / L.block) * L.block + 12 * 32, j) =
        some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ ∧
      j + 1 < (X.tr ((e.1 / L.block) * L.block + 12 * 32)).length ∧
      baseCausality L X ((e.1 / L.block) * L.block + 12 * 32, j) e := by
  have hb := hp.block
  obtain ⟨h, f⟩ := e
  obtain ⟨ev, he, hcnt⟩ : ∃ ev, X.get (h, f) = some ev ∧
      1 ≤ ((X.tr h).take f).countP (Execution.isBarId 2) := by
    rcases hk with ⟨d, s, acc, mask, pc, he⟩ | ⟨pc, he⟩ | ⟨pc, he⟩
    · exact ⟨_, he, hf.mma_bar (V5.Frame.lt_of_get hX he) he rfl⟩
    · exact ⟨_, he, (hf.ldst (V5.Frame.lt_of_get hX he) he rfl).2.ge⟩
    · exact ⟨_, he, (hf.ldst (V5.Frame.lt_of_get hX he) he rfl).2.ge⟩
  have hg := V5.Frame.lt_of_get hX he
  have hflen : f < (X.tr h).length := len_of_get he
  -- the consumer's first barrier-2 event, a sync
  obtain ⟨b, evb, hbf, hbget, hbid, hbc⟩ := nth_before (X := X) (Execution.isBarId 2)
    (g := h) (f := f) (c := 0) hcnt
  obtain ⟨pcb, cntb, mb, hgb⟩ := bar2_form hbget hbid
  have hmb := hf.bar_sync hg hgb (.inr hbc)
  subst hmb
  -- lane 0 of warp 12 of the CTA
  set z := (h / L.block) * L.block + 12 * 32 with hzdef
  have hcta : z / L.block = h / L.block := by rw [hzdef, hb]; omega
  have hz : z < L.threads := by
    show (h / L.block) * L.block + 12 * 32 < L.grid * L.block
    have hg' : h < L.grid * L.block := hg
    rw [hb] at hg' ⊢
    omega
  have hzw : z % L.block / 32 = 12 := by rw [hzdef, hb]; omega
  -- lane 0's barrier-2 arrival of ordinal 0
  obtain ⟨i, pci, mi, hzi, -⟩ := NamedBar.Sources.member_arrival_any hX (srcs2 ht hf)
    (shape2 hp) (f := (h, b)) hgb (by simp only; omega) hcta
    (by simp only [Finset.mem_range]; omega)
    (fun hex => by
      obtain ⟨i, pc', md, hi, hci⟩ := exit_arrival ht hf hz (show warp L z < 13 by
        simp only [warp]; omega) (c := 0) (by omega) hex
      exact ⟨i, pc', md, hi, by simp only; rw [hci, hbc]⟩)
  obtain ⟨j, hji, pcj, grp, dst, n, hall, hc0⟩ := hf.alloc_bar hz hzw hzi
  have hilen : i < (X.tr z).length := len_of_get hzi
  -- the hand-off
  have H := bar_handoff hX (srcs2 ht hf) (shape2 hp)
    (syncs := fun _ => True) (prod := fun g => g % L.block / 32 = 12) 1
    (fun h' j' pc' cnt' mode' _ hget hlt => by
      have hh' := V5.Frame.lt_of_get hX hget
      exact hf.bar_sync hh' hget (.inr (by simp only [bars_tmem_eq]; omega)))
    (fun g' hg' _ h12' hex => by
      obtain ⟨jx, pcx, hx⟩ := hex
      have h2 := hf.bar_exit hg' (show warp L g' < 13 by simp only [warp]; omega) hx
      have hle := count_le_all (X := X) (Execution.isBarId 2) (g := g') (j := jx)
      simp only [bars_tmem_eq] at h2
      omega)
  refine ⟨j, pcj, grp, dst, n, hall, by omega,
    H z h j f ⟨⟨hz, hg, hcta⟩, ?_, trivial, hzw⟩ hflen ?_⟩
  · simp only [Finset.mem_range]; omega
  · have h1 := count_succ (X := X) (Execution.isBarId 2) hall
    simp only [Execution.isBarId, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
    simp only [bars_tmem_eq] at hc0
    simp only
    omega

/-- **The second barrier-2 arrival of a lane of warps 0 to 11 of a deallocating CTA, and its
events before that arrival precede the deallocation.** -/
theorem dealloc_ord1 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hf : TmemFacts L X) {z j pc : Nat} {grp : CtaGroup}
    {dst : Option Loc} {da nn : Nat}
    (hd : X.get (z, j) = some ⟨pc, .tc (.resource grp dst (.dealloc da nn))⟩) {h : Nat}
    (hh : h < L.threads) (hcta : z / L.block = h / L.block) (hw : warp L h < 12) :
    ∃ i pci mi, X.get (h, i) = some ⟨pci, .bar 2 (some 416) mi⟩ ∧
      ((X.tr h).take i).countP (Execution.isBarId 2) = 1 ∧
      ∀ w, w < i → baseCausality L X (h, w) (z, j) := by
  have hz := V5.Frame.lt_of_get hX hd
  have hjlen : j < (X.tr z).length := len_of_get hd
  have h12z : IsMma L z := ht.mma.tmem_ops hz hd rfl
  have hz2 := hf.dealloc_bar hz hd
  simp only [bars_tmem_eq] at hz2
  -- its second barrier-2 event, a sync
  obtain ⟨b2, ev, hb2j, hbget, hbid, hbc⟩ := nth_before (X := X) (Execution.isBarId 2)
    (g := z) (f := j) (c := 1) (by omega)
  obtain ⟨pcb, cntb, mb, hgb⟩ := bar2_form hbget hbid
  have hmb := hf.bar_sync hz hgb (.inl h12z)
  subst hmb
  -- the lane's arrival of ordinal 1
  obtain ⟨i, pci, mi, hi', hci⟩ := NamedBar.Sources.member_arrival_any hX (srcs2 ht hf)
    (shape2 hp) (f := (z, b2)) hgb (by simp only; omega) hcta.symm
    (by simp only [Finset.mem_range]; simp only [warp] at hw; omega)
    (fun hex => by
      obtain ⟨i, pc', md, hi, hci⟩ := exit_arrival ht hf hh (by omega) (c := 1) (by omega) hex
      exact ⟨i, pc', md, hi, by simp only; rw [hci, hbc]⟩)
  simp only at hci
  rw [hbc] at hci
  have H := bar_handoff hX (srcs2 ht hf) (shape2 hp)
    (syncs := fun g => IsMma L g) (prod := fun g => warp L g < 12) 2
    (fun h' j' pc' cnt' mode' h12 hget _ =>
      hf.bar_sync (V5.Frame.lt_of_get hX hget) hget (.inl h12))
    (fun g' hg' _ hw' hex => by
      obtain ⟨jx, pcx, hx⟩ := hex
      have h2 := hf.bar_exit hg' (by omega) hx
      have hle := count_le_all (X := X) (Execution.isBarId 2) (g := g') (j := jx)
      simp only [bars_tmem_eq] at h2
      omega)
  refine ⟨i, pci, mi, hi', hci, fun w hwi => ?_⟩
  refine H h z w j ⟨⟨hh, hz, hcta.symm⟩, ?_, h12z, hw⟩ hjlen ?_
  · simp only [Finset.mem_range]; simp only [warp] at hw; omega
  · have h1 := count_mono (Execution.isBarId 2) (X.tr h) (show w + 1 ≤ i by omega)
    simp only
    omega

/-- The second barrier-2 arrival of an accessing lane comes after the access. -/
private theorem access_lt {h f i pcf pci : Nat} {k : Kind} {mi : BarMode}
    (he : X.get (h, f) = some ⟨pcf, k⟩) (hk : ∀ id cnt md, k ≠ .bar id cnt md)
    (hf1 : ((X.tr h).take f).countP (Execution.isBarId 2) = 1)
    (hi : X.get (h, i) = some ⟨pci, .bar 2 (some 416) mi⟩)
    (hci : ((X.tr h).take i).countP (Execution.isBarId 2) = 1) : f < i := by
  rcases Nat.lt_trichotomy f i with hfi | rfl | hif
  · exact hfi
  · rw [hi] at he
    simp only [Option.some.injEq, Event.mk.injEq] at he
    exact (hk _ _ _ he.2.symm).elim
  · have h1 := count_succ (X := X) (Execution.isBarId 2) hi
    have h2 := count_mono (Execution.isBarId 2) (X.tr h) (show i + 1 ≤ f by omega)
    simp only [Execution.isBarId, beq_self_eq_true, ↓reduceIte] at h1
    omega

/-- A barrier event after an event is a non-`tcgen05` event after it. -/
private theorem bar_nonTc {h f i pci : Nat} {mi : BarMode}
    (hi : X.get (h, i) = some ⟨pci, .bar 2 (some 416) mi⟩) (hfi : f < i) :
    Tm.NonTcAfter X h f i :=
  ⟨hfi, ⟨pci, .bar 2 (some 416) mi⟩, hi, fun _ h => Kind.noConfusion h,
    fun _ h => Kind.noConfusion h⟩

/-- **Every load and store is waited on before every deallocation of its CTA.** -/
theorem ldst_before (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hf : TmemFacts L X) {e d : EvId} {a : Nat} {vals : List Value}
    {sh : TcShape} {pc : Nat} {grp : CtaGroup} {dst : Option Loc} {da n : Nat}
    (hd : X.get d = some ⟨pc, .tc (.resource grp dst (.dealloc da n))⟩)
    (hc : d.1 / L.block = e.1 / L.block) :
    (X.TLd e a vals sh → TcMma.WaitBefore L X .waitLd e d) ∧
      (X.TSt e a vals sh → TcMma.WaitBefore L X .waitSt e d) := by
  obtain ⟨h, f⟩ := e
  obtain ⟨z, j⟩ := d
  have common : ∀ {pcf : Nat} {k : Kind} {wk : TcKind}, X.get (h, f) = some ⟨pcf, k⟩ →
      isLdSt ⟨pcf, k⟩ = true → (∀ id cnt md, k ≠ .bar id cnt md) →
      (∀ i pci mi, X.get (h, i) = some ⟨pci, .bar 2 (some 416) mi⟩ → f < i →
        (IsSoft L h ∨ IsCorr L h) → ∃ w pcw, f < w ∧ w < i ∧ X.get (h, w) = some ⟨pcw, .tc wk⟩) →
      TcMma.WaitBefore L X wk (h, f) (z, j) := by
    intro pcf k wk he hls hnb hwait
    have hg := V5.Frame.lt_of_get hX he
    obtain ⟨hrole, hf1⟩ := hf.ldst hg he hls
    have hw : warp L h < 12 := by
      rcases hrole with h1 | h1 <;> simp only [IsSoft, IsCorr] at h1 <;> omega
    obtain ⟨i, pci, mi, hi', hci, Hc⟩ := dealloc_ord1 hp hX ht hf hd hg hc hw
    have hfi := access_lt he hnb (by simpa only [bars_tmem_eq] using hf1) hi' hci
    obtain ⟨w, pcw, hfw, hwi, hgw⟩ := hwait i pci mi hi' hfi hrole
    exact ⟨(h, w), ⟨pcw, hgw⟩, rfl, hfw, .inl (Hc w hwi)⟩
  refine ⟨fun ⟨pcf, he⟩ => common he rfl (fun _ _ _ h => by cases h) ?_,
    fun ⟨pcf, he⟩ => common he rfl (fun _ _ _ h => by cases h) ?_⟩
  · intro i pci mi hi hfi hrole
    have hg := V5.Frame.lt_of_get hX he
    have hsh := hf.ldst_shape hg (.inl he)
    subst hsh
    rcases hrole with hs | hcr
    · obtain ⟨w, pcw, h1, h2, h3⟩ := hf.soft_ld_wait hg hs ⟨pcf, he⟩ i _ _ _ hfi hi
      exact ⟨w, pcw, h1, h2, h3⟩
    · obtain ⟨st, -, -, hwait, -⟩ := ht.corr.ld_round hg hcr.1 hcr.2 ⟨pcf, he⟩
      obtain ⟨pcw, hw1⟩ := hwait i (bar_nonTc hi hfi)
      have hne : f + 1 ≠ i := by
        rintro rfl
        rw [hi] at hw1
        cases hw1
      exact ⟨f + 1, pcw, by omega, by omega, hw1⟩
  · intro i pci mi hi hfi hrole
    have hg := V5.Frame.lt_of_get hX he
    have hsh := hf.ldst_shape hg (.inr he)
    subst hsh
    rcases hrole with hs | hcr
    · obtain ⟨w, pcw, h1, h2, h3⟩ := ht.soft.st_wait hg hs ⟨pcf, he⟩ i (bar_nonTc hi hfi)
      exact ⟨w, pcw, h1, h2, h3⟩
    · obtain ⟨st, -, -, hw⟩ := ht.corr.st hg hcr ⟨pcf, he⟩
      obtain ⟨w, pcw, h1, h2, h3⟩ := hw i (bar_nonTc hi hfi)
      exact ⟨w, pcw, h1, h2, h3⟩

/-- **The lifetime orders of warp 12's allocation** (`Tmem.Access.Life`). -/
theorem life (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hf : TmemFacts L X) : Tmem.Access.Life L X 12 where
  alloc_before hk := alloc_before hp hX ht hf hk
  ldst_before_dealloc hd hc := ldst_before hp hX ht hf hd hc

/-- **Every MMA is done before every deallocation of its CTA**: a correction lane of the CTA polls
stage 0's O-full object before its second barrier-2 arrival (`TmemFacts.corr_end`), which
precedes the deallocation (`dealloc_ord1`), and that poll observes the MMA's completion
(`TmemProto.o_observed`). -/
theorem mmaDone (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hf : TmemFacts L X) (hq : TmemProto L X) :
    Tmem.Access.MmaDoneDealloc L X := by
  intro i d pc a n grp dst hi hd hcd
  have hb := hp.block
  obtain ⟨zi, fi⟩ := i
  obtain ⟨z, j⟩ := d
  obtain ⟨dd, sp, accm, mask, pci, hei⟩ := hi
  have hzi := V5.Frame.lt_of_get hX hei
  have h12 := hf.mma_warp hzi hei rfl
  -- the CTA's first correction lane
  have hh : (zi / L.block) * L.block + 256 < L.threads := by
    show _ < L.grid * L.block
    have : zi < L.grid * L.block := hzi
    rw [hb] at this ⊢
    omega
  have hch : ((zi / L.block) * L.block + 256) / L.block = zi / L.block := by rw [hb]; omega
  have hw8 : warp L ((zi / L.block) * L.block + 256) = 8 := by
    simp only [warp]; rw [hb]; omega
  generalize (zi / L.block) * L.block + 256 = h at hh hch hw8
  obtain ⟨i', pci', mi, hi', hc1, Hc⟩ := dealloc_ord1 hp hX ht hf hd hh
    (by simp only at hcd; rw [hcd, hch]) (by omega)
  have hpoll := hf.corr_end hh hzi ⟨by omega, by omega⟩ h12 hch hi'
    (by simpa only [bars_tmem_eq] using hc1) hei rfl
  have hpoll' : 0 < ((X.tr h).take i').countP (okPoll ((Mb.oFull 0).loc L (cta L h))) := hpoll
  obtain ⟨ev, hmem, hok⟩ := List.countP_pos_iff.mp hpoll'
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  simp only [List.length_take] at hk
  have hgk : X.get (h, k) = some ev := by
    have h1 : ((X.tr h).take i')[k]? = some ev := by
      rw [← hget]; exact List.getElem?_eq_getElem _
    rw [List.getElem?_take, ite_eq_left (by omega)] at h1
    exact h1
  obtain ⟨pck, kind⟩ := ev
  cases kind
  case wait mm par ok acq ws =>
    cases ok
    · simp [sourceWaitSuccess] at hok
    simp only [sourceWaitSuccess, decide_eq_true_eq] at hok
    subst hok
    have hcta : cta L h = cta L zi := hch
    have hacq := (ht.ring.wait hh hgk rfl).2.1
    subst hacq
    have hobs := hq.o_observed ⟨dd, sp, accm, mask, pci, hei⟩ hh ⟨by omega, by omega⟩ hcta hgk
    exact .inl ⟨(h, k), ws, hobs, ScopesMeet.of_sameCta ⟨hzi, hh, hch.symm⟩, Hc k (by omega)⟩
  all_goals simp [sourceWaitSuccess] at hok

/-- **ERR-TMEM-ACCESS-LIFETIME**: every Tensor Memory access is inside warp 12's allocation of its
CTA and completes before its deallocation (`Tmem.Access.no_access_unsafe`). -/
theorem noAccess (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (_hl : LocalSafety L m X) (hf : TmemFacts L X) (hq : TmemProto L X) :
    ¬ Tmem.Pair.AccessUnsafe L X :=
  Tmem.Access.no_access_unsafe hX (tmem1Facts hp hX ht hf hq) (accessInfo hp hX ht hf)
    (life hp hX ht hf) (mmaDone hp hX ht hf hq)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Protocol
