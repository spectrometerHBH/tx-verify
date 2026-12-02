-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Contract
public import Kernels.TmlFa4Fwd.Proof.Lib.Static
public import Lemmas.Protocol.RegionByte
public import Lemmas.Exec.Order.Order
import Lemmas.Hw.Tensor.BoxWrite
import Lemmas.Hw.Tensor.TensorCopy
import Lemmas.Protocol.Region

public section

/-! # The shared-memory map, and the K/V and Q copy orders

Every access of a consistent execution to shared memory, with its warp and its bytes (offsets
from `sb = L.sharedBase`), as `ShAcc` (`sh_intent`):

| Access | Event | Bytes |
|---|---|---|
| MMA warp, write and read | allocation word | `[sb + 312, sb + 316)` |
| softmax warps, write | statistics store | word `n` of the stage and row, from `sb + 368` |
| correction warps, read | statistics load | the same words |
| softmax warps, read | Bias load | the stage's Bias buffer, `sb + 166912 + 32768 st` |
| correction warps, write | final O store | a row of the stage's staging, `sb + 3072 + 65536 st` |
| loader, write | row copy | a slot of the K/V ring, from `sb + 68608` |
| warp 14, write | tensor load | a Q stage (below `sb + 68608`) or a Bias stage |
| MMA warp, read | MMA operand byte | the Q stage (A) and a K/V slot (B) |
| output warp, read | tensor store | a staging stage |

The map is derived from the thread facts (`Iface.ThreadFacts`) and the per-event memory facts
`MemFacts` (a change request on `Iface`, see `/tmp/tml_v5_iface_cr.md`, "WP8-shared"), which
name each role's ordinary accesses with their exact words.

The orders of the copies into the K/V ring and the Q stages against each other and against the
MMA operand reads are the hand-offs of the load rings (`LoadOrders`, WP7's
`Protocol/RingsLoad.lean`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface AsyncCopy

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## The words of the ordinary accesses -/

/-- The allocation word of `g`'s CTA. -/
@[expose] def AllocAt (L : Launch) (g : Nat) (a : Acc) : Prop :=
  a.size = 4 ∧ a.loc = ⟨.shared, cta L g, L.sharedBase + 312⟩

/-- A softmax lane's statistics word `n` of its stage and row. -/
@[expose] def StatWrAt (L : Launch) (g : Nat) (a : Acc) : Prop :=
  a.size = 4 ∧ ∃ n < 2, a.loc = statLoc L (cta L g) (softStage L g) (row L g) n

/-- A correction lane's statistics word `n` of stage `st` and its row. -/
@[expose] def StatRdAt (L : Launch) (g : Nat) (a : Acc) : Prop :=
  a.size = 4 ∧ ∃ st < 2, ∃ n < 2, a.loc = statLoc L (cta L g) st (row L g) n

/-- A softmax lane's Bias word: four bytes of its stage's Bias buffer. -/
@[expose] def BiasRdAt (L : Launch) (g : Nat) (a : Acc) : Prop :=
  a.size = 4 ∧ a.loc.space = .shared ∧ a.loc.cta = cta L g ∧
    L.sharedBase + 166912 + 32768 * softStage L g ≤ a.loc.addr ∧
    a.loc.addr + 4 ≤ L.sharedBase + 166912 + 32768 * softStage L g + 32768

/-- A correction lane's final O word of stage `st`: column box `q`, its row, byte `w`. -/
@[expose] def FstAt (L : Launch) (g : Nat) (st : Fin 2) (a : Acc) : Prop :=
  a.size = 4 ∧ ∃ q < 4, ∃ w, w + 4 ≤ 128 ∧
    a.loc = ⟨.shared, cta L g, L.sharedBase + 3072 + 65536 * st.val + 16384 * q + 128 * row L g + w⟩

/-! ## The per-event memory facts (change request) -/

/-- **The memory events of each role** (change request "WP8-shared" on `Iface`: to be proved by
the thread layer, `Ref/Trace*.lean`, from each role's sites and the decoded program). -/
structure MemFacts (p : Params) (L : Launch) (X : Execution) : Prop where
  /-- Ordinary shared reads: Bias words, statistics words, the allocation word. -/
  rd_sh : ∀ {g k pc a bs}, g < L.threads → At X g k ⟨pc, .rd a bs⟩ → a.loc.space = .shared →
    (IsSoft L g ∧ BiasRdAt L g a) ∨ (IsCorr L g ∧ StatRdAt L g a) ∨ (IsMma L g ∧ AllocAt L g a)
  /-- Ordinary shared writes: statistics words, final O words, the allocation word. -/
  wr_sh : ∀ {g k pc a bs}, g < L.threads → At X g k ⟨pc, .wr a bs⟩ → a.loc.space = .shared →
    (IsSoft L g ∧ StatWrAt L g a) ∨ (IsCorr L g ∧ ∃ st, FstAt L g st a) ∨
      (IsMma L g ∧ AllocAt L g a)
  /-- Ordinary local reads are of the lane's own local memory. -/
  rd_local : ∀ {g k pc a bs}, g < L.threads → At X g k ⟨pc, .rd a bs⟩ → a.loc.space = .local →
    a.loc.cta = g
  /-- Only the loader lanes issue `cp.async` copies. -/
  copy_ld : ∀ {g k pc sp}, g < L.threads → At X g k ⟨pc, .copy sp⟩ → IsLd L g
  /-- The tensor loads are warp 14's, into a Q stage or a Bias stage, completing on its object. -/
  tma_box : ∀ {g k pc al sp x y z l}, g < L.threads → At X g k ⟨pc, .tensorIssue al sp⟩ →
    TensorCopy.writeLoc sp x y z = some l → warp L g = 14 ∧ ∃ st : Fin 2,
      (sp.mbar = (Mb.qFull st).loc L (cta L g) ∧ Sh.Contains L (cta L g) (.q st) l) ∨
      (sp.mbar = (Mb.biasFull st).loc L (cta L g) ∧ Sh.Contains L (cta L g) (.bias st) l)
  /-- Only the output warp issues tensor stores. -/
  store_epi : ∀ {g k pc al sp}, g < L.threads → At X g k ⟨pc, .tensorStore al sp⟩ → IsEpi L g
  /-- Only the MMA warp issues MMAs. -/
  mma_role : ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g
  /-- No bulk prefetch. -/
  no_bulkPrefetch : ∀ {g k pc a}, g < L.threads → At X g k ⟨pc, .bulkPrefetch a⟩ → False
  /-- Every write is to shared, local or global memory. -/
  wr_space : ∀ {r a}, X.Intent r a true →
    a.loc.space = .shared ∨ a.loc.space = .local ∨ a.loc.space = .global
  /-- Every global write is of the output or the LSE. -/
  wr_global : ∀ {r a l}, X.Intent r a true → a.loc.space = .global → a.Covers l →
    p.oRegion.Contains l ∨ p.lseRegion.Contains l

/-- The contract classifies memory events, and the MMA facts identify the issuing warp. -/
theorem memFacts (ht : ThreadFacts L X) (hm : MemEvents p L X) : MemFacts p L X where
  rd_sh := hm.rd_sh
  wr_sh := hm.wr_sh
  rd_local := hm.rd_local
  copy_ld := hm.copy_ld
  tma_box := hm.tma_box
  store_epi := hm.store_epi
  mma_role := ht.mma.mma_role
  no_bulkPrefetch := hm.no_bulkPrefetch
  wr_space := hm.wr_space
  wr_global := hm.wr_global

/-! ## Regions -/

/-- A byte of a CTA's allocation word. -/
@[expose] def InAlloc (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 312 ≤ l.addr ∧ l.addr < L.sharedBase + 316

/-- A byte of a CTA's statistics words. -/
@[expose] def InStat (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 368 ≤ l.addr ∧ l.addr < L.sharedBase + 2416

/-- A byte of a CTA's Bias stages. -/
@[expose] def InBias (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 166912 ≤ l.addr ∧ l.addr < L.sharedBase + 232448

/-- A byte of the staging, Q and K/V slots. -/
@[expose] def InMid (L : Launch) (l : Loc) : Prop :=
  l.space = .shared ∧ L.sharedBase + 3072 ≤ l.addr ∧ l.addr < L.sharedBase + 166912

/-- A one-byte access is at the byte it covers. -/
theorem loc_of_one {a : Acc} {l : Loc} (hz : a.size = 1) (hc : a.Covers l) : a.loc = l := by
  obtain ⟨⟨s1, c1, a1⟩, n, e1, e2, e3, e4⟩ := a
  obtain ⟨s2, c2, a2⟩ := l
  obtain ⟨h1, h2, h3, h4⟩ := hc
  simp only at hz h1 h2 h3 h4
  simp only [Loc.mk.injEq]
  exact ⟨h1.symm, h2.symm, by omega⟩

/-! ## The map -/

/-- **The accesses of shared memory.** -/
inductive ShAcc (L : Launch) (X : Execution) : Ref → Acc → Bool → Prop
  /-- The write and the reads of the allocation word. -/
  | allocWr {g k pc a bs} (hw : IsMma L g) (h : AllocAt L g a)
      (he : At X g k ⟨pc, .wr a bs⟩) : ShAcc L X (.thread (g, k)) a true
  | allocRd {g k pc a bs} (hw : IsMma L g) (h : AllocAt L g a)
      (he : At X g k ⟨pc, .rd a bs⟩) : ShAcc L X (.thread (g, k)) a false
  /-- A softmax lane's statistics store, a correction lane's statistics load. -/
  | statWr {g k pc a bs} (hw : IsSoft L g) (h : StatWrAt L g a)
      (he : At X g k ⟨pc, .wr a bs⟩) : ShAcc L X (.thread (g, k)) a true
  | statRd {g k pc a bs} (hw : IsCorr L g) (h : StatRdAt L g a)
      (he : At X g k ⟨pc, .rd a bs⟩) : ShAcc L X (.thread (g, k)) a false
  /-- A Bias load. -/
  | biasRd {g k pc a bs} (hw : IsSoft L g) (h : BiasRdAt L g a)
      (he : At X g k ⟨pc, .rd a bs⟩) : ShAcc L X (.thread (g, k)) a false
  /-- A final O store. -/
  | fstWr {g k pc a bs} (hw : IsCorr L g) (st : Fin 2) (h : FstAt L g st a)
      (he : At X g k ⟨pc, .wr a bs⟩) : ShAcc L X (.thread (g, k)) a true
  /-- A loader lane's row copy. -/
  | rowCp {g k pc sp} (hw : IsLd L g) (he : At X g k ⟨pc, .copy sp⟩) :
      ShAcc L X (.async (g, k) (.write .copy)) sp.dst true
  /-- A byte of a tensor load. -/
  | tmaWr {g k pc al sp x y z a} (hw : warp L g = 14) (he : At X g k ⟨pc, .tensorIssue al sp⟩)
      (hz : a.size = 1) (hl : TensorCopy.writeLoc sp x y z = some a.loc) (st : Fin 2)
      (hb : (sp.mbar = (Mb.qFull st).loc L (cta L g) ∧ Sh.Contains L (cta L g) (.q st) a.loc) ∨
        (sp.mbar = (Mb.biasFull st).loc L (cta L g) ∧
          Sh.Contains L (cta L g) (.bias st) a.loc)) :
      ShAcc L X (.async (g, k) (.write (.load x y z))) a true
  /-- A byte of an MMA's A operand: of the Q stage. -/
  | mmaA {g k idx a st u j} (hst : st < 2) (h : Tm.Qk L X g k st u j) (hz : a.size = 1)
      (hl : Sh.Contains L (cta L g) (.q ⟨st, hst⟩) a.loc) :
      ShAcc L X (.async (g, k) (.mmaRead false idx)) a false
  /-- A byte of an MMA's B operand: of a K/V slot. -/
  | mmaB {g k idx a} (hw : IsMma L g) (hm : ∃ d s acc mask, X.MmaIssue (g, k) d s acc mask)
      (hz : a.size = 1) (t : Fin 3) (hl : Sh.Contains L (cta L g) (.kv t) a.loc) :
      ShAcc L X (.async (g, k) (.mmaRead true idx)) a false
  /-- A byte a tensor store reads: of a staging stage. -/
  | storeRd {g k pc al sp x y z a} (hw : IsEpi L g) (he : At X g k ⟨pc, .tensorStore al sp⟩)
      (hz : a.size = 1) (hl : TensorStore.readLoc sp x y z = some a.loc) (st : Fin 2)
      (hc : Sh.Contains L (cta L g) (.staging st) a.loc) :
      ShAcc L X (.async (g, k) (.read (.store x y z))) a false

/-! ## Every shared access is in the map -/

private theorem sb_mod (hp : Pre p L m) : L.sharedBase % 128 = 0 := by
  have := hp.shared.1; omega

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : ThreadFacts L X) (hm : MemFacts p L X)

include hp in
/-- The bytes of a QK MMA's operands: A in its Q stage, B in its K slot. -/
private theorem qk_bytes {g k st u : Nat} {j : Fin 8} (hst : st < 2) (h : Tm.Qk L X g k st u j)
    {d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue (g, k) d s acc mask) {isB : Bool} {idx : Nat} {l : Loc}
    (hb : s.byteLoc (if isB then .b else .a) idx = some l) :
    (isB = false ∧ Sh.Contains L (cta L g) (.q ⟨st, hst⟩) l) ∨
      (isB = true ∧ ∃ t : Fin 3, Sh.Contains L (cta L g) (.kv t) l) := by
  obtain ⟨pc, da, db, he⟩ := h.issue
  obtain ⟨pc', hi'⟩ := hi
  rw [he] at hi'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at hi'
  obtain ⟨-, -, rfl, -, -⟩ := hi'
  obtain ⟨ha, hbb⟩ := h.descs ⟨pc, he⟩
  have hsb := sb_mod hp
  have hj := j.isLt
  have hidx : idx < 4096 := by
    by_contra hn
    have hv := Tm.qkDsc_valid
    unfold TcMma.OperandSpec.byteLoc at hb
    cases isB <;>
      simp [Tm.qkDsc, TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.extent] at hb hv <;> omega
  cases isB with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    obtain ⟨off, ho, hl⟩ := Tm.qk_a_byteLoc (s := ⟨Tm.qkDsc, da, db, cta L g, cta L g, none, {}⟩)
      (c := cta L g) (base := L.sharedBase + 3072 + 32768 * st + 16384 * (j.val / 4))
      (j := j.val % 4) rfl rfl rfl (by simpa [Tm.qkA] using ha) (Nat.mod_lt _ (by decide))
      (by omega) hidx
    cases Option.some.inj (hl.symm.trans hb)
    refine .inl ⟨rfl, rfl, rfl, .inl ⟨?_, ?_⟩⟩ <;> simp only [Sh.base, Sh.size] <;> omega
  | true =>
    simp only [↓reduceIte] at hb
    obtain ⟨off, ho, hl⟩ := Tm.qk_b_byteLoc (s := ⟨Tm.qkDsc, da, db, cta L g, cta L g, none, {}⟩)
      (c := cta L g) (base := L.sharedBase + 68608 + 32768 * (2 * u % 3) + 16384 * (j.val / 4))
      (j := j.val % 4) rfl rfl (by simpa [Tm.qkB] using hbb) (Nat.mod_lt _ (by decide))
      (by omega) hidx
    cases Option.some.inj (hl.symm.trans hb)
    have h3 := Nat.mod_lt (2 * u) (show 0 < 3 by decide)
    refine .inr ⟨rfl, ⟨2 * u % 3, h3⟩, rfl, rfl, .inl ⟨?_, ?_⟩⟩ <;>
      simp only [Sh.base, Sh.size] <;> omega

include hp in
/-- The bytes of a PV MMA's operands: no A byte in shared memory, B in its V slot. -/
private theorem pv_bytes {g k st u : Nat} {j : Fin 8} (h : Tm.Pv L X g k st u j)
    {d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue (g, k) d s acc mask) {isB : Bool} {idx : Nat} {l : Loc}
    (hb : s.byteLoc (if isB then .b else .a) idx = some l) :
    isB = true ∧ ∃ t : Fin 3, Sh.Contains L (cta L g) (.kv t) l := by
  obtain ⟨pc, db, he⟩ := h.issue
  have hbb := h.descs ⟨pc, he⟩
  obtain ⟨pc', hi'⟩ := hi
  rw [he] at hi'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at hi'
  obtain ⟨-, -, rfl, -, -⟩ := hi'
  have hsb := sb_mod hp
  have hj := j.isLt
  cases isB with
  | false =>
    exfalso
    unfold TcMma.OperandSpec.byteLoc at hb
    simp [Tm.pvDsc] at hb
  | true =>
    simp only [↓reduceIte] at hb
    have hidx : idx < 4096 := by
      by_contra hn
      have hv := Tm.pvDsc_valid
      unfold TcMma.OperandSpec.byteLoc at hb
      simp [Tm.pvDsc, TcMma.Kind.k, TcMma.Kind.width, TcMma.Operand.extent] at hb hv
      omega
    obtain ⟨off, ho, hl⟩ := Tm.pv_b_byteLoc
      (s := ⟨Tm.pvDsc, db, db, cta L g, cta L g, some (128 * st + 64 + 8 * j.val), {}⟩)
      (c := cta L g) (base := L.sharedBase + 68608 + 32768 * ((2 * u + 1) % 3)) (j := j.val)
      rfl rfl (by simpa [Tm.pvB] using hbb) hj (by omega) hidx
    cases Option.some.inj (hl.symm.trans hb)
    have h3 := Nat.mod_lt (2 * u + 1) (show 0 < 3 by decide)
    refine ⟨rfl, ⟨(2 * u + 1) % 3, h3⟩, rfl, rfl, .inl ⟨?_, ?_⟩⟩ <;>
      simp only [Sh.base, Sh.size] <;> omega

include hp hX ht hm in
/-- **Every access of shared memory is in the map.** -/
theorem sh_intent {r : Ref} {a : Acc} {w : Bool} (hi : X.Intent r a w)
    (hs : a.loc.space = .shared) : ShAcc L X r a w := by
  rcases r with ⟨g, k⟩ | ⟨⟨g, k⟩, part⟩
  · rcases hi with ⟨bs, ⟨pc, he⟩, rfl⟩ | ⟨bs, ⟨pc, he⟩, rfl⟩ | hr
    · have hg := Frame.lt_of_get hX he
      rcases hm.rd_sh hg he hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .biasRd h1 h2 he
      · exact .statRd h1 h2 he
      · exact .allocRd h1 h2 he
    · have hg := Frame.lt_of_get hX he
      rcases hm.wr_sh hg he hs with ⟨h1, h2⟩ | ⟨h1, st, h2⟩ | ⟨h1, h2⟩
      · exact .statWr h1 h2 he
      · exact .fstWr h1 st h2 he
      · exact .allocWr h1 h2 he
    · obtain ⟨o, n, hr⟩ := hr
      exact (noActualRmw hX hr).elim
  · obtain ⟨rfl, hfp⟩ := hi
    cases part with
    | mmaRead isB idx =>
      obtain ⟨hz, ⟨d, s, acc, mask, hii, hb⟩ | ⟨c, _, _, ⟨pc, he⟩, -⟩⟩ := hfp
      swap
      · exact (ht.mma.no_cp c (Frame.lt_of_get hX he) he rfl).elim
      obtain ⟨pc, he⟩ := id hii
      have hg := Frame.lt_of_get hX he
      have hmm : IsMma L g := hm.mma_role hg he rfl
      obtain ⟨st, hst, u, j, h | h⟩ := ht.mma.mma hg hmm he rfl
      · rcases qk_bytes hp hst h hii hb with ⟨rfl, hl⟩ | ⟨rfl, t, hl⟩
        · exact .mmaA hst h hz hl
        · exact .mmaB hmm ⟨_, _, _, _, hii⟩ hz t hl
      · obtain ⟨rfl, t, hl⟩ := pv_bytes hp h hii hb
        exact .mmaB hmm ⟨_, _, _, _, hii⟩ hz t hl
    | readCopy =>
      rcases hfp with ⟨sp, ⟨pc, he⟩, rfl⟩ | ⟨pc, he⟩
      · rw [(actualCopyShape hX ⟨pc, he⟩).srcGlobal] at hs; cases hs
      · exact (hm.no_bulkPrefetch (Frame.lt_of_get hX he) he).elim
    | readLoad x y z =>
      obtain ⟨sp, al, -, hl, -⟩ := hfp
      rw [Execution.tensor_readLoc_global hl] at hs; cases hs
    | readStore x y z =>
      obtain ⟨sp, al, ⟨pc, he⟩, hl, hz⟩ := hfp
      have hg := Frame.lt_of_get hX he
      have hw := hm.store_epi hg he
      obtain ⟨st, hst, -⟩ := ht.epi.store hg hw he rfl
      exact .storeRd hw he hz hl st (hst _ _ _ _ hl)
    | readPrefetch x y z =>
      obtain ⟨sp, al, hi, -⟩ := hfp
      exact (noTensorPrefetch hX hi).elim
    | writeCopy =>
      obtain ⟨sp, ⟨pc, he⟩, -, rfl⟩ := hfp
      exact .rowCp (hm.copy_ld (Frame.lt_of_get hX he) he) he
    | writeElem j =>
      obtain ⟨sp, ⟨pc, he⟩, hj⟩ := hfp
      simp [AsyncCopy.Spec.elems, AsyncCopy.Spec.elemOffsets,
        (actualCopyShape hX ⟨pc, he⟩).whole] at hj
    | writeLoad x y z =>
      obtain ⟨sp, al, ⟨pc, he⟩, hl, hz⟩ := hfp
      obtain ⟨hw, st, hb⟩ := hm.tma_box (Frame.lt_of_get hX he) he hl
      exact .tmaWr hw he hz hl st hb
    | writeStore x y z =>
      obtain ⟨sp, al, -, hl, -⟩ := hfp
      rw [Execution.store_writeLoc_global hl] at hs; cases hs
    | writeCta c =>
      obtain ⟨_, _, hi, -⟩ := hfp
      exact (noClcIssue hX hi).elim
    | oldElem j =>
      obtain ⟨sp, r, ⟨pc, he⟩, hr, -⟩ := hfp
      rw [(actualCopyShape hX ⟨pc, he⟩).whole] at hr; cases hr
    | oldStore x y z =>
      obtain ⟨sp, al, hi, hr, -⟩ := hfp
      rw [(actualTensorStoreForm hX hi).2.2] at hr; cases hr
    | _ => exact hfp.elim

end

/-! ## The regions of the accesses -/

/-- The bytes of a region other than the mbarrier objects. -/
theorem contains_bounds {c : Nat} {r : Sh} {l : Loc} (hr : r ≠ .mbar)
    (h : Sh.Contains L c r l) : l.space = .shared ∧ l.cta = c ∧
      L.sharedBase + r.base ≤ l.addr ∧ l.addr < L.sharedBase + r.base + r.size := by
  obtain ⟨h1, h2, h3 | ⟨h3, -⟩⟩ := h
  · exact ⟨h1, h2, h3⟩
  · exact (hr h3).elim

/-- A softmax lane's stage is 0 or 1. -/
theorem softStage_lt {g : Nat} (hw : IsSoft L g) : softStage L g < 2 := by
  unfold IsSoft at hw; unfold softStage; omega

theorem row_lt (g : Nat) : row L g < 128 := by unfold row; omega

/-- The accesses of the staging, Q and K/V bytes. -/
inductive MidAcc (L : Launch) (X : Execution) (l : Loc) : Ref → Acc → Bool → Prop
  | fst {h i pc a bs} (hw : IsCorr L h) (st : Fin 2) (hf : FstAt L h st a)
      (he : At X h i ⟨pc, .wr a bs⟩) (hc : l.cta = cta L h) :
      MidAcc L X l (.thread (h, i)) a true
  | row {y jc pc sp} (hw : IsLd L y) (he : At X y jc ⟨pc, .copy sp⟩) (hc : l.cta = cta L y)
      (hlo : L.sharedBase + 68608 ≤ l.addr) :
      MidAcc L X l (.async (y, jc) (.write .copy)) sp.dst true
  | tma {g k pc al sp x y z a} (hw : warp L g = 14) (he : At X g k ⟨pc, .tensorIssue al sp⟩)
      (hz : a.size = 1) (hl : TensorCopy.writeLoc sp x y z = some a.loc) (st : Fin 2)
      (hm : sp.mbar = (Mb.qFull st).loc L (cta L g)) (hq : Sh.Contains L (cta L g) (.q st) l) :
      MidAcc L X l (.async (g, k) (.write (.load x y z))) a true
  | mmaA {g k idx a st u j} (hst : st < 2) (h : Tm.Qk L X g k st u j) (hz : a.size = 1)
      (hq : Sh.Contains L (cta L g) (.q ⟨st, hst⟩) l) :
      MidAcc L X l (.async (g, k) (.mmaRead false idx)) a false
  | mmaB {g k idx a} (hw : IsMma L g) (hm : ∃ d s acc mask, X.MmaIssue (g, k) d s acc mask)
      (hz : a.size = 1) (t : Fin 3) (hq : Sh.Contains L (cta L g) (.kv t) l) :
      MidAcc L X l (.async (g, k) (.mmaRead true idx)) a false
  | st {g k pc al sp x y z a} (hw : IsEpi L g) (he : At X g k ⟨pc, .tensorStore al sp⟩)
      (hz : a.size = 1) (hl : TensorStore.readLoc sp x y z = some a.loc) (st : Fin 2)
      (hq : Sh.Contains L (cta L g) (.staging st) l) :
      MidAcc L X l (.async (g, k) (.read (.store x y z))) a false

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : ThreadFacts L X) (hm : MemFacts p L X)
include hp hX ht hm

private theorem sh_region_detail {r : Ref} {a : Acc} {w : Bool} {l : Loc} (hi : X.Intent r a w)
    (hc : a.Covers l) (hl : l.space = .shared) :
    (InAlloc L l ∧ (w = true → ∃ g k pc bs, r = .thread (g, k) ∧
      IsMma L g ∧ cta L g = l.cta ∧ At X g k ⟨pc, .wr a bs⟩)) ∨
    InStat L l ∨ InBias L l ∨ InMid L l ∧ MidAcc L X l r a w := by
  have hs : a.loc.space = .shared := hc.1.symm.trans hl
  obtain ⟨-, c2, c3, c4⟩ := id hc
  have hb := hp.block
  cases sh_intent hp hX ht hm hi hs with
  | allocWr hw h he =>
    obtain ⟨hz, hloc⟩ := h
    rw [hloc] at c2 c3 c4
    rw [hz] at c4
    exact .inl ⟨⟨hl, c3, c4⟩, fun _ => ⟨_, _, _, _, rfl, hw, c2.symm, he⟩⟩
  | allocRd _ h _ =>
    obtain ⟨hz, hloc⟩ := h
    rw [hloc] at c3 c4
    rw [hz] at c4
    exact .inl ⟨⟨hl, c3, c4⟩, nofun⟩
  | @statWr g k pc a bs hw h he =>
    obtain ⟨hz, n, hn, hloc⟩ := h
    have := softStage_lt hw
    have := row_lt (L := L) g
    rw [hloc] at c3 c4
    rw [hz] at c4
    simp only [statLoc] at c3 c4
    exact .inr (.inl ⟨hl, by omega, by omega⟩)
  | @statRd g k pc a bs hw h he =>
    obtain ⟨hz, st, hst, n, hn, hloc⟩ := h
    have := row_lt (L := L) g
    rw [hloc] at c3 c4
    rw [hz] at c4
    simp only [statLoc] at c3 c4
    exact .inr (.inl ⟨hl, by omega, by omega⟩)
  | @biasRd g k pc a bs hw h he =>
    obtain ⟨hz, -, -, h3, h4⟩ := h
    have := softStage_lt hw
    rw [hz] at c4
    exact .inr (.inr (.inl ⟨hl, by omega, by omega⟩))
  | @fstWr g k pc a bs hw st h he =>
    obtain ⟨hz, q, hq, w, hw', hloc⟩ := h
    have := row_lt (L := L) g
    have hst := st.isLt
    rw [hloc] at c2 c3 c4
    rw [hz] at c4
    exact .inr (.inr (.inr ⟨⟨hl, by simp only at c3; omega, by simp only at c4; omega⟩,
      .fst hw st ⟨hz, q, hq, w, hw', hloc⟩ he c2⟩))
  | @rowCp g k pc sp hw he =>
    obtain ⟨-, -, c3', c4'⟩ := contains_bounds (by nofun)
      (ht.ld.kv_dst (Frame.lt_of_get hX he) hw he rfl l hc)
    obtain ⟨-, c2', -⟩ := contains_bounds (by nofun)
      (ht.ld.kv_dst (Frame.lt_of_get hX he) hw he rfl l hc)
    simp only [Sh.base, Sh.size] at c3' c4'
    have := Nat.mod_lt (arriveOns L X g k (.kvFull 0) + arriveOns L X g k (.kvFull 1) +
      arriveOns L X g k (.kvFull 2)) (show 0 < 3 by decide)
    exact .inr (.inr (.inr ⟨⟨hl, by omega, by omega⟩, .row hw he c2' (by omega)⟩))
  | @tmaWr g k pc al sp x y z a hw he hz hloc st hbx =>
    obtain rfl := loc_of_one hz hc
    have hst := st.isLt
    rcases hbx with ⟨hmb, hq⟩ | ⟨-, hq⟩
    · obtain ⟨-, -, h3, h4⟩ := contains_bounds (by nofun) hq
      simp only [Sh.base, Sh.size] at h3 h4
      exact .inr (.inr (.inr ⟨⟨hl, by omega, by omega⟩, .tma hw he hz hloc st hmb hq⟩))
    · obtain ⟨-, -, h3, h4⟩ := contains_bounds (by nofun) hq
      simp only [Sh.base, Sh.size] at h3 h4
      exact .inr (.inr (.inl ⟨hl, by omega, by omega⟩))
  | @mmaA g k idx a st u j hst h hz hq =>
    obtain rfl := loc_of_one hz hc
    obtain ⟨-, -, h3, h4⟩ := contains_bounds (by nofun) hq
    simp only [Sh.base, Sh.size] at h3 h4
    exact .inr (.inr (.inr ⟨⟨hl, by omega, by omega⟩, .mmaA hst h hz hq⟩))
  | @mmaB g k idx a hw hmi hz t hq =>
    obtain rfl := loc_of_one hz hc
    have := t.isLt
    obtain ⟨-, -, h3, h4⟩ := contains_bounds (by nofun) hq
    simp only [Sh.base, Sh.size] at h3 h4
    exact .inr (.inr (.inr ⟨⟨hl, by omega, by omega⟩, .mmaB hw hmi hz t hq⟩))
  | @storeRd g k pc al sp x y z a hw he hz hloc st hq =>
    obtain rfl := loc_of_one hz hc
    have := st.isLt
    obtain ⟨-, -, h3, h4⟩ := contains_bounds (by nofun) hq
    simp only [Sh.base, Sh.size] at h3 h4
    exact .inr (.inr (.inr ⟨⟨hl, by omega, by omega⟩, .st hw he hz hloc st hq⟩))

/-- The regions of the shared accesses. -/
theorem sh_region {r : Ref} {a : Acc} {w : Bool} {l : Loc} (hi : X.Intent r a w)
    (hc : a.Covers l) (hl : l.space = .shared) :
    InAlloc L l ∨ InStat L l ∨ InBias L l ∨ InMid L l ∧ MidAcc L X l r a w :=
  (sh_region_detail hp hX ht hm hi hc hl).imp And.left id

/-- A write covering the allocation word is an ordinary write of the CTA's MMA warp. -/
theorem alloc_write_origin {r : Ref} {a : Acc} {l : Loc} (hi : X.Intent r a true)
    (hc : a.Covers l) (hl : InAlloc L l) :
    ∃ g k pc bs, r = .thread (g, k) ∧ IsMma L g ∧ cta L g = l.cta ∧
      At X g k ⟨pc, .wr a bs⟩ := by
  rcases sh_region_detail hp hX ht hm hi hc hl.1 with ⟨-, hw⟩ | hs | hb | ⟨hm', -⟩
  · exact hw rfl
  · exact False.elim (by have := hs.2.1; have := hl.2.2; omega)
  · exact False.elim (by have := hb.2.1; have := hl.2.2; omega)
  · exact False.elim (by have := hm'.2.1; have := hl.2.2; omega)

end

/-! ## The load rings' orders (WP7 hand-offs)

The orders of the copies into the K/V ring, the Q stages and the Bias stages against each other
and against their readers. Each field is a hand-off of a load ring of `Protocol/RingsLoad.lean`
(WP7): the empty poll before a later fill observes the release after the earlier fill's reads,
and the full poll before a read observes the fill. -/

/-- **The orders of the load rings at a byte** (WP7, `Protocol/RingsLoad.lean`). -/
structure LoadOrders (L : Launch) (X : Execution) : Prop where
  /-- Two row copies of one byte of the K/V ring are ordered (the K/V-empty hand-off). -/
  row_row : ∀ {y jc pc sp y' jc' pc' sp' l}, IsLd L y → IsLd L y' →
    At X y jc ⟨pc, .copy sp⟩ → At X y' jc' ⟨pc', .copy sp'⟩ → sp.dst.Covers l →
    sp'.dst.Covers l → (y, jc) ≠ (y', jc') →
    modelCausality L X l (.async (y, jc) (.write .copy)) (.async (y', jc') (.write .copy)) ∨
      modelCausality L X l (.async (y', jc') (.write .copy)) (.async (y, jc) (.write .copy))
  /-- A row copy and an MMA's B-operand read of one byte are ordered (the K/V-full and
  K/V-empty hand-offs). -/
  row_mma : ∀ {y jc pc sp g k idx l}, IsLd L y → At X y jc ⟨pc, .copy sp⟩ → sp.dst.Covers l →
    IsMma L g → AsyncCovers X (g, k) (.mmaRead true idx) l →
    modelCausality L X l (.async (y, jc) (.write .copy)) (.async (g, k) (.mmaRead true idx)) ∨
      modelCausality L X l (.async (g, k) (.mmaRead true idx)) (.async (y, jc) (.write .copy))
  /-- A byte of a Q stage is written by one tensor-load byte (each Q stage is filled once). -/
  q_unique : ∀ {g k pc al sp x y z g' k' pc' al' sp' x' y' z' l} {st st' : Fin 2},
    At X g k ⟨pc, .tensorIssue al sp⟩ → At X g' k' ⟨pc', .tensorIssue al' sp'⟩ →
    TensorCopy.writeLoc sp x y z = some l → TensorCopy.writeLoc sp' x' y' z' = some l →
    sp.mbar = (Mb.qFull st).loc L (cta L g) → sp'.mbar = (Mb.qFull st').loc L (cta L g') →
    (Ref.async (g, k) (.write (.load x y z)) : Ref) = .async (g', k') (.write (.load x' y' z'))
  /-- A Q copy's byte is before every QK MMA's read of it (the Q-full hand-off). -/
  q_read : ∀ {g k pc al sp x y z l gm km idx u} {st : Fin 2} {j : Fin 8},
    At X g k ⟨pc, .tensorIssue al sp⟩ → TensorCopy.writeLoc sp x y z = some l →
    sp.mbar = (Mb.qFull st).loc L (cta L g) → Tm.Qk L X gm km st.val u j →
    AsyncCovers X (gm, km) (.mmaRead false idx) l → l.cta = cta L gm →
    modelCausality L X l (.async (g, k) (.write (.load x y z)))
      (.async (gm, km) (.mmaRead false idx))
  /-- Two Bias tensor-load bytes of one byte are ordered (the Bias-empty hand-off). -/
  bias_tma : ∀ {g k pc al sp x y z g' k' pc' al' sp' x' y' z' l} {st st' : Fin 2},
    At X g k ⟨pc, .tensorIssue al sp⟩ → At X g' k' ⟨pc', .tensorIssue al' sp'⟩ →
    TensorCopy.writeLoc sp x y z = some l → TensorCopy.writeLoc sp' x' y' z' = some l →
    sp.mbar = (Mb.biasFull st).loc L (cta L g) → sp'.mbar = (Mb.biasFull st').loc L (cta L g') →
    (Ref.async (g, k) (.write (.load x y z)) : Ref) ≠ .async (g', k') (.write (.load x' y' z')) →
    modelCausality L X l (.async (g, k) (.write (.load x y z)))
        (.async (g', k') (.write (.load x' y' z'))) ∨
      modelCausality L X l (.async (g', k') (.write (.load x' y' z')))
        (.async (g, k) (.write (.load x y z)))
  /-- A Bias tensor-load byte and a softmax lane's Bias read of it are ordered (the Bias-full
  and Bias-empty hand-offs). -/
  bias_rd : ∀ {g k pc al sp x y z h i pc' a bs l} {st : Fin 2},
    At X g k ⟨pc, .tensorIssue al sp⟩ → TensorCopy.writeLoc sp x y z = some l →
    sp.mbar = (Mb.biasFull st).loc L (cta L g) → IsSoft L h → At X h i ⟨pc', .rd a bs⟩ →
    BiasRdAt L h a → a.Covers l →
    modelCausality L X l (.async (g, k) (.write (.load x y z))) (.thread (h, i)) ∨
      modelCausality L X l (.thread (h, i)) (.async (g, k) (.write (.load x y z)))

end
end PTX.Kernels.TmlFa4Fwd.Proof.Protocol
