-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Ring
public import Lemmas.Protocol.PairTmaRing.Ordered
public import Lemmas.Hw.Step.MmaDrain
public import Lemmas.Hw.Step.TensorDrain
public import Lemmas.Hw.Tensor.TensorAddress
public import Mathlib.Algebra.BigOperators.Fin
import Kernels.Fp16Gemm8192.Proof.Protocol.Core
import Kernels.Fp16Gemm8192.Proof.Safety.Sync

public section

/-! # The input ring's order -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A one-byte access covers only its byte. -/
theorem covers_one {a : Acc} {l : Loc} (hs : a.size = 1) (h : a.Covers l) : l = a.loc := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [hs] at h4
  have h5 : l.addr = a.loc.addr := by omega
  obtain ⟨sp, ct, ad⟩ := l
  simp only at h1 h2 h5
  rw [h1, h2, h5]

/-- A slot's empty barrier of the CTA of a loader thread. -/
theorem empty_of_cta (L : Launch) (g : Nat) (s : Fin 4) :
    Loader.emptyOf L g s =
      (slot L (g / L.block / 2) s).empty ⟨g / L.block % 2, Nat.mod_lt _ (by decide)⟩ := by
  simp only [Loader.emptyOf, InputRing.emptyLoc, slot, Bar.loc, Bar.off, Loc.mk.injEq, true_and]
  omega

/-- **A tensor write.** A tensor write covering a byte is a loader's copy into tile `j` of slot
`s` of its CTA, completing on the slot's full barrier, after three of its loads of the slot per
earlier successful poll of the slot's empty barrier, less the batch's loads still to issue; the
byte is the write's element of the tile. -/
theorem write_at (ht : ThreadFacts L X) (hX : Consistent L kernel Prod mem0 X) {i : EvId}
    {x y z : Nat} {l : Loc} (h : AsyncCovers X i (.write (.load x y z)) l) :
    ∃ (pc a : Nat) (sp : TensorCopy.Spec) (s : Fin 4) (j : Fin 3),
      X.get i = some ⟨pc, .tensorIssue a sp⟩ ∧
      sp.mbar = (slot L (i.1 / L.block / 2) s).full 0 ∧ x < 64 ∧ y < 128 ∧ z < 2 ∧
      l = stageByte (i.1 / L.block) (L.sharedBase + stageOff s.val j.val) x y z ∧
      ((X.tr i.1).take i.2).countP (issuesTo ((slot L (i.1 / L.block / 2) s).full 0)) + 3 =
        3 * okPolls
          ((slot L (i.1 / L.block / 2) s).empty ⟨i.1 / L.block % 2, Nat.mod_lt _ (by decide)⟩)
          ((X.tr i.1).take i.2) + j.val := by
  obtain ⟨g, k⟩ := i
  obtain ⟨acc, w, ⟨-, sp, addr, ⟨pc, hget⟩, hwl, hsz⟩, hcov⟩ := h
  have hg := V5.Frame.lt_of_get hX hget
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
  obtain ⟨ld, b, j, -, -, hm, ⟨base, cls, origin, hsp, -⟩, -, hcnt⟩ :=
    ht.tensor_issue hg hget hσ rfl
  rw [hsp] at hwl
  obtain ⟨hx, hy, hz, hloc⟩ := copy_writeLoc hwl
  refine ⟨pc, addr, sp, slotOf b, j, hget, ?_, hx, hy, hz, ?_, ?_⟩
  · rw [hm, fullLoc_bar]; rfl
  · rw [covers_one hsz hcov, hloc]
  · rw [empty_of_cta] at hcnt
    simp only [Loader.fullOf, fullLoc_bar] at hcnt
    exact hcnt

/-- **An MMA read.** An MMA read covering a byte is an MMA of the MMA thread of selector `b` of
its cluster's leader CTA, at slot `s`, K step `jj`, reading its warp's A tile (`isB` false) or the
B tile of the slot, in the CTA of the pair its row names; the thread has polled the slot's full
barrier once more than it committed to the slot. -/
theorem read_at (hpre : Pre P L mem0) (ht : ThreadFacts L X) (hX : Consistent L kernel Prod mem0 X)
    {i : EvId} {isB : Bool} {idx : Nat} {l : Loc} (h : AsyncCovers X i (.mmaRead isB idx) l) :
    ∃ (dst : Nat) (sp : TcMma.OperandSpec) (acc : Bool) (mask : List Nat) (s jj : Fin 4)
      (b : Fin 2), X.MmaIssue i dst sp acc mask ∧
      i.1 = consumerOf L X (i.1 / L.block / 2) s b ∧ 2 * (i.1 / L.block / 2) = i.1 / L.block ∧
      sp.byteLoc (if isB then .b else .a) idx = some l ∧ idx / 32 < 256 ∧
      l = stageByte (i.1 / L.block + idx / 32 / 128)
        (L.sharedBase + stageOff s.val (if isB then 2 else b.val)) (16 * jj.val + idx / 2 % 16)
        (idx / 32 % 128) (idx % 2) ∧
      ((X.tr i.1).take i.2).countP (commitsTo ((slot L (i.1 / L.block / 2) s).empty 0)) + 1 =
        okPolls ((slot L (i.1 / L.block / 2) s).full 0) ((X.tr i.1).take i.2) := by
  obtain ⟨g, k⟩ := i
  obtain ⟨acc, w, ⟨-, hsz, hfp⟩, hcov⟩ := h
  rcases hfp with ⟨dst, sp, a, mask, ⟨pc, hget⟩, hbl⟩ | ⟨a, src, cta, ⟨pc, hget⟩, -⟩
  · have hg := V5.Frame.lt_of_get hX hget
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
    obtain ⟨m, s, jj, rfl, -, hlead, hsp, hcnt⟩ := ht.mma_issue hg hget hσ rfl
    have hw := ht.role_warp hg (idx_le hget) hσ
    simp only [roleWarp] at hw
    have hb : g % L.block / 32 - 8 < 2 := by omega
    have hfull : (⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩ : Loc) =
        (slot L (g / L.block / 2) s).full 0 := by
      simp only [slot, Bar.loc, Bar.off, Loc.mk.injEq, true_and]
      omega
    have hempty : (⟨.shared, g / L.block, L.sharedBase + 40 + 8 * s.val⟩ : Loc) =
        (slot L (g / L.block / 2) s).empty 0 := by
      simp only [slot, Bar.loc, Bar.off, Loc.mk.injEq, true_and, Fin.val_zero]
      omega
    rw [hfull, hempty] at hcnt
    obtain ⟨j', pc', p', acq', sc', -, he'⟩ := exists_okPoll (X := X) (g := g) (k := k)
      (m := (slot L (g / L.block / 2) s).full 0) (by omega)
    have hcons : consumerThread L (g / L.block / 2) ⟨g % L.block / 32 - 8, hb⟩ g = true := by
      simp only [consumerThread, decide_eq_true_eq]
      omega
    have hgc := consumerOf_eq hX ht hcons he'
    have hsb : L.sharedBase % 128 = 0 := by have := hpre.sharedAlignment; omega
    have hl := covers_one hsz hcov
    subst hl
    have hbl' := hbl
    rw [hsp] at hbl'
    obtain ⟨hrow, hloc⟩ := mma_byteLoc L (g / L.block) (g % L.block / 32) s.val jj.val _ hsb hbl'
    refine ⟨dst, sp, a, mask, s, jj, ⟨g % L.block / 32 - 8, hb⟩, ⟨pc, hget⟩, hgc,
      by show 2 * (g / L.block / 2) = g / L.block; omega, hbl, hrow, ?_, hcnt⟩
    rw [hloc]
    have h2 : g / L.block / 2 * 2 = g / L.block := by omega
    have hop : opTile (g % L.block / 32) (if isB then .b else .a) =
        (if isB then 2 else g % L.block / 32 - 8) := by
      cases isB
      · simp only [opTile, Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [opTile, ↓reduceIte]
    rw [h2, hop]
  · have hg := V5.Frame.lt_of_get hX hget
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
    exact absurd rfl (ht.no_tc_cp hg hget hσ)

/-- A commit's step counts no MMA: the commits to a slot up to an MMA and up to its next event are
the same. -/
theorem commits_mma_succ {g k pc dst : Nat} {sp : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {m : Loc} (he : X.get (g, k) = some ⟨pc, .tc (.mma dst sp acc mask)⟩) :
    ((X.tr g).take (k + 1)).countP (commitsTo m) = ((X.tr g).take k).countP (commitsTo m) := by
  rw [List.take_add_one, show (X.tr g)[k]? = _ from he]
  simp [commitsTo]

/-- **Two loads of one byte.** A tensor load of a byte of tile `j` of slot `s`, by a loader with
`Q` successful empty polls before it, precedes a load of the byte by the same loader with more:
an MMA read of the byte, of the earlier load's production, lies between them, and has read. -/
theorem copies_chain (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {s : Fin 4} {j : Fin 3} {gl kl kl' pc pc' al al' : Nat}
    {sp sp' : TensorCopy.Spec}
    (hel : X.get (gl, kl) = some ⟨pc, .tensorIssue al sp⟩)
    (hml : sp.mbar = (slot L (gl / L.block / 2) s).full 0)
    (hel' : X.get (gl, kl') = some ⟨pc', .tensorIssue al' sp'⟩)
    (hlt : okPolls ((slot L (gl / L.block / 2) s).empty ⟨gl / L.block % 2,
      Nat.mod_lt _ (by decide)⟩)
        ((X.tr gl).take kl) <
      okPolls ((slot L (gl / L.block / 2) s).empty ⟨gl / L.block % 2, Nat.mod_lt _ (by decide)⟩)
        ((X.tr gl).take kl'))
    (hcnt : ((X.tr gl).take kl).countP (issuesTo ((slot L (gl / L.block / 2) s).full 0)) + 3 =
      3 * okPolls ((slot L (gl / L.block / 2) s).empty ⟨gl / L.block % 2, Nat.mod_lt _ (by decide)⟩)
        ((X.tr gl).take kl) + j.val)
    {x y z : Nat} (hx : x < 64) (hy : y < 128) (hz : z < 2) {l : Loc}
    (hl : l = stageByte (gl / L.block) (L.sharedBase + stageOff s.val j.val) x y z)
    {x' y' z' : Nat} (hca : AsyncCovers X (gl, kl) (.write (.load x y z)) l)
    (hcb : AsyncCovers X (gl, kl') (.write (.load x' y' z')) l) :
    AsyncChain L X l ((gl, kl), .write (.load x y z)) ((gl, kl'), .write (.load x' y' z')) := by
  set c := gl / L.block / 2 with hc
  set a : Fin 2 := ⟨gl / L.block % 2, Nat.mod_lt _ (by decide)⟩ with ha
  obtain ⟨-, -, hprod, -⟩ := issue_facts hX ht hel hml
  rw [← ha] at hprod
  obtain ⟨j0, pc0, p0, acq0, sc0, -, he0⟩ := exists_okPoll (X := X) (g := gl) (k := kl)
    (m := (slot L c s).empty a) (by omega)
  have hg := producerOf_eq hX ht hprod he0
  -- The MMA thread reading the byte's tile, and the operand.
  set bv : Nat := if j.val = 2 then 0 else j.val with hbv
  have hbv2 : bv < 2 := by rw [hbv]; split_ifs <;> omega
  set b : Fin 2 := ⟨bv, hbv2⟩ with hb
  set isB : Bool := decide (j.val = 2) with hisB
  set gm := consumerOf L X c s b with hgm
  -- The MMA thread's commit of the earlier load's production follows its read of the byte.
  have hread : ∀ jc pcc spc, X.get (gm, jc) = some ⟨pcc, .tc (.commit spc)⟩ →
      spc.mbar = (slot L c s).empty 0 →
      ((X.tr gm).take jc).countP (commitsTo ((slot L c s).empty 0)) =
        ((X.tr gl).take kl).countP (issuesTo ((slot L c s).full 0)) / 3 →
      ∃ kR isB' idx, X.TcAsync (gm, kR) ∧
        ((X.tr gm).take kR).countP (commitsTo ((slot L c s).empty 0)) =
          ((X.tr gl).take kl).countP (issuesTo ((slot L c s).full 0)) / 3 ∧
        ((X.tr gm).take kR).countP (commitsTo ((slot L c s).empty 0)) + 1 ≤
          okPolls ((slot L c s).full 0) ((X.tr gm).take kR) ∧
        AsyncCovers X (gm, kR) (.mmaRead isB' idx) l ∧
        ∀ w ws, AsyncObserved X (gm, kR) .mmaDone w true ws →
          X.AsyncPresent (gm, kR) (.mmaRead isB' idx) := by
    intro jc pcc spc hec hmc hcjc
    have hgmc : consumerThread L c b gm = true := consumerOf_thread hpre c s b
    simp only [consumerThread, decide_eq_true_eq] at hgmc
    have hgmt := V5.Frame.lt_of_get hX hec
    obtain ⟨dm, hσm⟩ := V5.Frame.event_state ht.sound hX ht.tracked hec (by simp)
    have hmc' : spc.mbar = inputEmpty L (gm / L.block) s.val := by
      rw [hmc, hgmc.1]; rfl
    have htg := ht.commit_ranks s 0 hgmt hec hσm rfl hmc' (by decide)
    obtain ⟨hby, -⟩ := (ht.ring_event hgmt hec hσm).commit spc 0 ⟨.input, s.val, false⟩
      (gm / L.block + 0) rfl htg s.isLt
    obtain ⟨mm, rfl⟩ := hby
    have hmc'' : spc.mbar = ⟨.shared, gm / L.block, L.sharedBase + 40 + 8 * s.val⟩ := by
      rw [hmc]
      simp only [slot, Bar.loc, Bar.off, Loc.mk.injEq, true_and, Fin.val_zero, hgmc.1]
      omega
    obtain ⟨h4, hbatch⟩ := ht.mma_batch hgmt hec hσm rfl hmc''
    set t : Fin 4 := ⟨x / 16, by omega⟩ with ht'
    obtain ⟨pr, dst, acc, mask, her, hcr, hcntR⟩ := hbatch t
    set kR := jc - 4 + t.val with hkR
    have hRi : X.MmaIssue (gm, kR) dst
        (mmaSpec L (gm / L.block) (gm % L.block / 32) s.val t.val) acc mask := ⟨pr, her⟩
    -- The MMA reads the byte.
    set idx := 32 * (128 * (gl / L.block % 2) + y) + 2 * (x % 16) + z with hidx
    have hsb : L.sharedBase % 128 = 0 := by have := hpre.sharedAlignment; omega
    have hbl : (mmaSpec L (gm / L.block) (gm % L.block / 32) s.val t.val).byteLoc
        (if isB then .b else .a) idx = some l := by
      rw [hidx, mma_byteLoc_cover L (gm / L.block) (gm % L.block / 32) s.val t.val _ hsb
        (Nat.mod_lt _ (by decide)) hy (Nat.mod_lt _ (by decide)) hz, hl]
      congr 1
      simp only [stageByte, Loc.mk.injEq, true_and]
      have hx16 : 16 * t.val + x % 16 = x := by simp only [ht']; omega
      have htile : opTile (gm % L.block / 32) (if isB then .b else .a) = j.val := by
        simp only [hisB, opTile]
        by_cases hj : j.val = 2
        · simp [hj]
        · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hw8 : gm % L.block / 32 = 8 + bv := hgmc.2
          have hbvj : bv = j.val := by rw [hbv]; simp [hj]
          omega
      rw [hx16, htile]
      refine ⟨by omega, rfl⟩
    have hcbR : AsyncCovers X (gm, kR) (.mmaRead isB idx) l :=
      ⟨{ loc := l, size := 1 }, false, ⟨rfl, rfl, Or.inl ⟨dst, _, acc, mask, hRi, hbl⟩⟩,
        ⟨rfl, rfl, le_refl _, Nat.lt_succ_self _⟩⟩
    -- The read's counts.
    have hfull : (⟨.shared, gm / L.block, L.sharedBase + 8 + 8 * s.val⟩ : Loc) =
        (slot L c s).full 0 := by
      simp only [slot, Bar.loc, Bar.off, Loc.mk.injEq, true_and, hgmc.1]
      omega
    have hloc : (⟨.shared, gm / L.block, L.sharedBase + 40 + 8 * s.val⟩ : Loc) =
        (slot L c s).empty 0 := by
      simp only [slot, Bar.loc, Bar.off, Loc.mk.injEq, true_and, Fin.val_zero, hgmc.1]
      omega
    have hcr' : ((X.tr gm).take kR).countP (commitsTo ((slot L c s).empty 0)) =
        ((X.tr gl).take kl).countP (issuesTo ((slot L c s).full 0)) / 3 := by
      rw [← hcjc, ← hloc]
      exact hcr
    have hcntR' : ((X.tr gm).take kR).countP (commitsTo ((slot L c s).empty 0)) + 1 =
        okPolls ((slot L c s).full 0) ((X.tr gm).take kR) := by
      rw [← hloc, ← hfull]
      exact hcntR
    refine ⟨kR, isB, idx, Or.inl ⟨dst, _, acc, mask, hRi⟩, hcr', hcntR'.le, hcbR,
      fun w ws hom => PairTmaRing.mmaRead_present hX hom hRi hbl ?_⟩
    have hm2 : gl / L.block % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm16 : x % 16 < 16 := Nat.mod_lt _ (by decide)
    cases isB <;> simp only [mmaSpec, mmaDescriptor, TcMma.Operand.bytes, TcMma.Operand.rows,
      TcMma.Operand.extent, TcMma.Kind.k, TcMma.Kind.width, Bool.false_eq_true, ↓reduceIte] <;>
      simp <;> omega
  have huse : ((X.tr gl).take kl).countP (issuesTo ((slot L c s).full 0)) / 3 + 1 =
      okPolls ((slot L c s).empty a) ((X.tr gl).take kl) := by omega
  rw [hg] at hel hel' hlt huse hca hcb hread ⊢
  exact PairTmaRing.copies_chain hX (hyp hpre hX ht c s) hel hml hel' hlt huse hca hcb b hread

/-- Every MMA of the kernel is a `cta_group::2` MMA (EXT-PAIR-ASYNC). -/
theorem mma_pairTc (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {i : EvId}
    {dst : Nat} {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue i dst sp acc mask) : PairTc X i := by
  obtain ⟨pc, he⟩ := id hi
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
  obtain ⟨_, _, _, -, -, -, hs, -⟩ := ht.mma_issue (V5.Frame.lt_of_get hX he) he hσ rfl
  exact .inl ⟨dst, sp, acc, mask, hi, by rw [hs]; rfl⟩

/-- **A tensor write and an MMA read of one byte** are ordered, one way or the other. -/
theorem write_read (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {i i' : EvId} {x y z : Nat} {isB : Bool} {idx : Nat} {l : Loc}
    (hca : AsyncCovers X i (.write (.load x y z)) l) (hcb : AsyncCovers X i' (.mmaRead isB idx) l) :
    modelCausality L X l (.async i (.write (.load x y z))) (.async i' (.mmaRead isB idx)) ∨
      modelCausality L X l (.async i' (.mmaRead isB idx)) (.async i (.write (.load x y z))) := by
  obtain ⟨gl, kl⟩ := i
  obtain ⟨gm, km⟩ := i'
  obtain ⟨pc, al, sp, s, j, hel, hml, hx, hy, hz, hl, hcnt⟩ := write_at ht hX hca
  obtain ⟨dst, msp, acc, mask, s', jj, b, hRi, hgm, h2c, -, hrow, hl', hcntR⟩ :=
    read_at hpre ht hX hcb
  simp only at hel hml hl hcnt hgm h2c hl' hcntR hRi
  obtain ⟨hcta, hss, -, -, -, -⟩ := stageByte_inj s.isLt s'.isLt j.isLt
    (show (if isB then 2 else b.val) < 3 by split_ifs <;> omega) hx (by omega) hy
    (Nat.mod_lt _ (by decide)) hz (Nat.mod_lt _ (by decide)) (hl.symm.trans hl')
  have hs : s = s' := Fin.ext hss
  subst hs
  generalize hc : gm / L.block / 2 = c at hgm h2c hl' hcntR
  have hcl : gl / L.block / 2 = c := by omega
  rw [hcl] at hml hcnt
  subst hgm
  have hj := j.isLt
  have hgm : consumerOf L X c s b < L.threads := by
    obtain ⟨pr, her⟩ := hRi
    exact V5.Frame.lt_of_get hX her
  have hpa : PairAsync L l gl (consumerOf L X c s b) :=
    pairAsync_of_pair hpre (by rw [hl]; rfl) (V5.Frame.lt_of_get hX hel) hgm
      (.inl (by rw [hl]; rfl)) (by omega)
  have hpa' : PairAsync L l (consumerOf L X c s b) gl :=
    pairAsync_of_pair hpre (by rw [hl]; rfl) hgm (V5.Frame.lt_of_get hX hel)
      (.inr (by rw [hl]; rfl)) (by omega)
  have hpt := mma_pairTc hX ht hRi
  obtain ⟨pr, her⟩ := hRi
  rcases PairTmaRing.copy_read_order hX (hyp hpre hX ht c s) (b := b)
    (Or.inl ⟨dst, msp, acc, mask, pr, her⟩) hcntR.le hel hml hca hcb with h | h
  · exact .inl (modelCausality_pair_direct hpa (.inr hpt) h)
  · exact .inr (modelCausality_pair_direct hpa' (.inl hpt) h)

/-- **Two tensor writes of one byte** are one loader's, of distinct productions, and ordered. -/
theorem write_write (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {i i' : EvId} {x y z x' y' z' : Nat} {l : Loc}
    (hne : AsyncCopy.Ref.async i (.write (.load x y z)) ≠ .async i' (.write (.load x' y' z')))
    (hca : AsyncCovers X i (.write (.load x y z)) l)
    (hcb : AsyncCovers X i' (.write (.load x' y' z')) l) :
    modelCausality L X l (.async i (.write (.load x y z))) (.async i' (.write (.load x' y' z'))) ∨
      modelCausality L X l (.async i' (.write (.load x' y' z')))
          (.async i (.write (.load x y z))) := by
  obtain ⟨g1, k1⟩ := i
  obtain ⟨g2, k2⟩ := i'
  obtain ⟨pc1, a1, sp1, s1, j1, he1, hm1, hx1, hy1, hz1, hl1, hc1⟩ := write_at ht hX hca
  obtain ⟨pc2, a2, sp2, s2, j2, he2, hm2, hx2, hy2, hz2, hl2, hc2⟩ := write_at ht hX hcb
  simp only at he1 hm1 hl1 hc1 he2 hm2 hl2 hc2
  obtain ⟨hcta, hss, hjj, hxx, hyy, hzz⟩ := stageByte_inj s1.isLt s2.isLt j1.isLt j2.isLt hx1 hx2
    hy1 hy2 hz1 hz2 (hl1.symm.trans hl2)
  have hs : s1 = s2 := Fin.ext hss
  have hj : j1 = j2 := Fin.ext hjj
  subst hs hj hxx hyy hzz
  -- One loader.
  obtain ⟨-, -, hp1, hb1⟩ := issue_facts hX ht he1 hm1
  obtain ⟨-, -, hp2, hb2⟩ := issue_facts hX ht he2 hm2
  rw [← hcta] at hp2 hb2 hm2 hc2
  obtain ⟨jw1, q1, r1, u1, v1, -, hw1⟩ := exists_okPoll (X := X) (g := g1) (k := k1)
    (m := (slot L (g1 / L.block / 2) s1).empty ⟨g1 / L.block % 2, Nat.mod_lt _ (by decide)⟩)
    (by omega)
  obtain ⟨jw2, q2, r2, u2, v2, -, hw2⟩ := exists_okPoll (X := X) (g := g2) (k := k2)
    (m := (slot L (g1 / L.block / 2) s1).empty ⟨g1 / L.block % 2, Nat.mod_lt _ (by decide)⟩)
    (by omega)
  have hg := (producerOf_eq hX ht hp1 hw1).trans (producerOf_eq hX ht hp2 hw2).symm
  subst hg
  rcases Nat.lt_trichotomy
    (okPolls ((slot L (g1 / L.block / 2) s1).empty ⟨g1 / L.block % 2, Nat.mod_lt _ (by decide)⟩)
      ((X.tr g1).take k1))
    (okPolls ((slot L (g1 / L.block / 2) s1).empty ⟨g1 / L.block % 2, Nat.mod_lt _ (by decide)⟩)
      ((X.tr g1).take k2)) with hlt | heq | hgt
  · exact .inl ⟨.inl ⟨V5.Frame.lt_of_get hX he1, V5.Frame.lt_of_get hX he1, rfl⟩,
      copies_chain hpre hX ht he1 hm1 he2 hlt hc1 hx1 hy1 hz1 hl1 hca hcb⟩
  · obtain ⟨-, rfl⟩ := issue_inj hX ht he1 hm1 he2 hm2 rfl (by omega)
    exact absurd rfl hne
  · exact .inr ⟨.inl ⟨V5.Frame.lt_of_get hX he1, V5.Frame.lt_of_get hX he1, rfl⟩,
      copies_chain hpre hX ht he2 hm2 he1 hgt hc2 hx1 hy1 hz1 hl1 hcb hca⟩

/-- **The input ring is ordered.** Two conflicting accesses of an input stage byte, all of whose
accesses are tensor loads and MMA reads, are ordered at the byte, one way or the other. -/
theorem inputOrdered (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hacc : InputAccessors L X) : InputOrdered L X := by
  intro e f a b l hconf hal hbl hin
  obtain ⟨hne, we, wf, hie, hif, hw, -⟩ := hconf
  rcases hacc e a we l hie hal hin with ⟨i, x, y, z, rfl⟩ | ⟨i, isB, idx, rfl⟩ <;>
    rcases hacc f b wf l hif hbl hin with ⟨i', x', y', z', rfl⟩ | ⟨i', isB', idx', rfl⟩
  · exact write_write hpre hX ht hne ⟨a, we, hie, hal⟩ ⟨b, wf, hif, hbl⟩
  · exact write_read hpre hX ht ⟨a, we, hie, hal⟩ ⟨b, wf, hif, hbl⟩
  · exact (write_read hpre hX ht ⟨b, wf, hif, hbl⟩ ⟨a, we, hie, hal⟩).symm
  · have h1 : we = false := hie.1
    have h2 : wf = false := hif.1
    subst h1 h2
    simp at hw
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The global bytes the tensor loads read -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A byte an 8192 x 8192 FP16 map addresses is a byte of an element of its matrix. -/
theorem matrix_lookup {base bi bo : Nat} {sw : TensorSwizzle.Mode}
    {cls : TensorDescriptor.AllocationClass} {coord : Fin 2 → Int} {byte address : Nat}
    (h : TensorAddress.lookup
      (TensorDescriptor.geometry (encodeTiled .f16 base 8192 8192 16384 bi bo sw cls)) coord byte =
        some address) :
    ∃ row col, row < 8192 ∧ col < 8192 ∧ byte < 2 ∧
      (elementLoc base row col).at byte = ⟨.global, 0, address⟩ := by
  obtain ⟨hin, hbyte, ha⟩ := TensorAddress.lookup_some_iff _ _ _ _ |>.mp h
  have h0 := hin 0
  have h1 := hin 1
  norm_num [TensorAddress.InBounds, TensorDescriptor.geometry, encodeTiled,
    TensorDescriptor.Format.bytes] at h0 h1 hbyte
  refine ⟨(coord 1).toNat, (coord 0).toNat, by omega, by omega, by omega, ?_⟩
  have hadd : address = base + 2 * (8192 * (coord 1).toNat + (coord 0).toNat) + byte := by
    rw [ha]
    unfold TensorAddress.byteAddress
    rw [Fin.sum_univ_two]
    change base + ((coord 0).toNat * 2 + (coord 1).toNat * 16384) + byte =
      base + 2 * (8192 * (coord 1).toNat + (coord 0).toNat) + byte
    omega
  simp only [elementLoc, Loc.at]
  rw [hadd]

/-- A TMA store through the output map writes a byte of an element of the output matrix. -/
theorem store_writeLoc_d {s : TensorStore.Spec} {base : Nat}
    {cls : TensorDescriptor.AllocationClass}
    (hd : (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) =
      ⟨1, Fp16Gemm8192.mapD base cls⟩) {x y z : Nat} {l : Loc}
    (h : TensorStore.writeLoc s x y z = some l) :
    ∃ row col byte, row < 8192 ∧ col < 8192 ∧ byte < 2 ∧ l = (elementLoc base row col).at byte := by
  obtain ⟨⟨outer, desc, origin, sb, rows⟩, red⟩ := s
  simp only [Sigma.mk.injEq] at hd
  obtain ⟨rfl, hdesc⟩ := hd
  cases hdesc
  simp only [TensorStore.writeLoc, Option.bind_eq_some_iff, TensorStore.destination,
    Option.map_eq_some_iff] at h
  obtain ⟨slot, -, addr, hga, rfl⟩ := h
  obtain ⟨row, col, hr, hc, hb, he⟩ := matrix_lookup (base := base) (bi := 32) (bo := 128)
    (sw := .b64) (cls := cls) hga
  exact ⟨row, col, _, hr, hc, hb, he.symm⟩

/-- An output matrix byte is not an input matrix byte. -/
theorem output_ne_input (hpre : Pre P L mem0) {base : Nat} (hbase : base = P.aBase ∨ base = P.bBase)
    {row col byte row' col' byte' : Nat} (hr : row < 8192) (hc : col < 8192) (hb : byte < 2)
    (hr' : row' < 8192) (hc' : col' < 8192) (hb' : byte' < 2) :
    (elementLoc P.dBase row' col').at byte' ≠ (elementLoc base row col).at byte := by
  intro h
  simp only [elementLoc, Loc.at, Loc.mk.injEq, true_and] at h
  have hA := hpre.outputDisjointA
  have hB := hpre.outputDisjointB
  unfold matrixBytes at hA hB
  rcases hbase with rfl | rfl <;> omega

/-- A one-byte global location covered by an access is in the access's space. -/
theorem covers_space {a : Acc} {l : Loc} (h : a.Covers l) : l.space = a.loc.space := h.1

/-- **No write covers an input matrix byte.** The threads write shared memory, the tensor loads
and the cancellation responses write shared memory, and the TMA stores write the output matrix,
disjoint from the input matrices; the kernel issues no linear copy and no read-modify-write. -/
theorem input_no_writer (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {base row col byte : Nat} (hbase : base = P.aBase ∨ base = P.bBase)
    (hr : row < 8192) (hc : col < 8192) (hb : byte < 2) :
    ∀ w dst bytes, X.MemWrites w dst bytes → ¬ dst.Covers ((elementLoc base row col).at byte) := by
  intro w dst bytes hw hcov
  have hsp := covers_space hcov
  simp only [elementLoc, Loc.at] at hsp
  rcases w with e | ⟨j, p⟩
  · rcases hw with ⟨pc, he⟩ | ⟨old, pc, he⟩
    swap
    · exact Safety.no_rmw hX ht he
    have hg := V5.Frame.lt_of_get hX he
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
    have := ht.write_shared hg he hσ rfl
    rw [this] at hsp
    cases hsp
  · cases p with
    | writeStore x y z =>
      obtain ⟨o, addr, b, -, ⟨pc, he⟩, hwl, -, hsz, -⟩ := hw
      have hg := V5.Frame.lt_of_get hX he
      obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
      obtain ⟨hpar, hmap⟩ := ht.store_map hg he hσ rfl
      rw [hpre.paramD] at hpar
      obtain rfl : addr = P.dMap := (Prod.mk.inj (Option.some.inj hpar)).2.symm
      rw [hpre.mapD] at hmap
      have hdl := covers_one hsz hcov
      obtain ⟨row', col', byte', hr', hc', hb', hloc⟩ :=
        store_writeLoc_d (Option.some.inj hmap).symm hwl
      rw [hloc] at hdl
      exact output_ne_input hpre hbase hr hc hb hr' hc' hb' hdl.symm
    | writeLoad x y z =>
      obtain ⟨o, addr, b, -, ⟨pc, he⟩, hwl, -, -, -⟩ := hw
      have hg := V5.Frame.lt_of_get hX he
      obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
      obtain ⟨-, -, -, -, -, -, -, hroute, -⟩ := ht.tensor_issue hg he hσ rfl
      have hshared : dst.loc.space = .shared := by
        simp only [TensorCopy.writeLoc, Option.map_eq_some_iff] at hwl
        obtain ⟨slot, -, hloc⟩ := hwl
        rw [← hloc]
        exact hroute.2.1
      rw [hshared] at hsp
      cases hsp
    | writeCta c =>
      obtain ⟨s, tg, ⟨pc, he⟩, -, -, -, -, rfl, -⟩ := hw
      have hg := V5.Frame.lt_of_get hX he
      obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
      obtain ⟨bar, -, -, -, hresp, -⟩ := (ht.ring_event hg he hσ).clc s tg rfl
      rw [hresp] at hsp
      cases hsp
    | writeCopy =>
      obtain ⟨src, ⟨pc, he⟩, -⟩ := hw
      have hg := V5.Frame.lt_of_get hX he
      obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
      exact (ht.ring_event hg he hσ).copy src rfl
    | writeElem k =>
      obtain ⟨src, ⟨pc, he⟩, -⟩ := hw
      have hg := V5.Frame.lt_of_get hX he
      obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
      exact (ht.ring_event hg he hσ).copy src rfl
    | _ => exact hw.elim

/-- **The tensor loads' sources are fixed.** Each tensor load is routed, through a valid map of
the A or B matrix, and each global byte its box reads is an initialized byte of that matrix that no
write covers. -/
theorem tensorSources (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : TensorSources L mem0 X := by
  intro i addr s hi
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := hi
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
  obtain ⟨-, b, j, -, -, -, ⟨base, cls, origin, hsp, hmap, hpar⟩, hroute, -⟩ :=
    ht.tensor_issue hg he hσ rfl
  have hbase : (base = P.aBase ∧ cls = P.aClass) ∨ (base = P.bBase ∧ cls = P.bClass) := by
    rcases hpar with h | h
    · rw [hpre.paramA] at h
      obtain rfl : addr = P.aMap := (Prod.mk.inj (Option.some.inj h)).2.symm
      rw [hpre.mapA] at hmap
      have hm := eq_of_heq (Sigma.mk.inj (Option.some.inj hmap)).2
      exact .inl ⟨(congrArg TensorDescriptor.Descriptor.base hm).symm,
        (congrArg TensorDescriptor.Descriptor.allocationClass hm).symm⟩
    · rw [hpre.paramB] at h
      obtain rfl : addr = P.bMap := (Prod.mk.inj (Option.some.inj h)).2.symm
      rw [hpre.mapB] at hmap
      have hm := eq_of_heq (Sigma.mk.inj (Option.some.inj hmap)).2
      exact .inr ⟨(congrArg TensorDescriptor.Descriptor.base hm).symm,
        (congrArg TensorDescriptor.Descriptor.allocationClass hm).symm⟩
  have hal : base % 16 = 0 := by
    rcases hbase with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hpre.inputAlignment.1
    · exact hpre.inputAlignment.2.1
  obtain ⟨mb, hmb⟩ : ∃ mb, s.mbar = mb := ⟨_, rfl⟩
  rw [hmb] at hsp
  subst hsp
  refine ⟨hroute, Fp16Gemm8192.mapA_valid hal, by
    change 0 < TensorTransfer.bytes (Fp16Gemm8192.mapA base cls)
    norm_num [TensorTransfer.bytes, Fp16Gemm8192.mapA, encodeTiled, TensorTile.count,
      TensorTile.step, TensorTile.rows, TensorTile.rowsOf, TensorDescriptor.Format.bytes], ?_⟩
  intro slot a hsrc
  have hga : (stageCopy (Fp16Gemm8192.mapA base cls) origin (g / L.block)
      (L.sharedBase + stageOff _ _) _ true .two).globalAddress slot = some a := by
    unfold TensorCopy.source at hsrc
    split at hsrc
    · rename_i a' h'
      cases hsrc
      exact h'
    · cases hsrc
  obtain ⟨row, col, hr, hc, hb, hel⟩ := matrix_lookup (base := base) (bi := 64) (bo := 128)
    (sw := .b128) (cls := cls) hga
  rw [← hel]
  rcases hbase with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨_, hpre.inputA row hr col hc _ hb, input_no_writer hpre hX ht (.inl rfl) hr hc hb⟩
  · exact ⟨_, hpre.inputB row hr col hc _ hb, input_no_writer hpre hX ht (.inr rfl) hr hc hb⟩
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The bytes an MMA reads -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Every copy of a production has completed by its poll.** MMA thread `b`'s successful full
poll for use `p` observed, for each producer `a` and each `i < 3`, the completion of `a`'s tensor
issue on the slot with `3 p + i` earlier issues there (`consumer_observes`). -/
theorem copy_exists (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {s : Fin 4} {b : Fin 2} {p : Nat}
    (hp : p < okPolls ((slot L c s).full 0) (X.tr (consumerOf L X c s b))) (a : Fin 2) (i : Nat)
    (hi : i < 3) :
    ∃ (g k pc al : Nat) (sp : TensorCopy.Spec) (jd : Nat) (d : Record Ref),
      X.get (g, k) = some ⟨pc, .tensorIssue al sp⟩ ∧
      sp.mbar = (slot L c s).full 0 ∧ g / L.block % 2 = a.val ∧
      ((X.tr g).take k).countP (issuesTo ((slot L c s).full 0)) = 3 * p + i ∧
      (X.objects ((slot L c s).full 0))[jd]? = some d ∧ d.id = .async (g, k) (.notify .load) ∧
      isCompletion d = true := by
  have H := hyp hpre hX ht c s
  have hi' : i < (pslot L X c s).n := hi
  have hk := PairTmaRing.copyKind_ne a i hi'
  obtain ⟨hx, -, -⟩ := PairTmaRing.consumer_observes hX H hp (PairTmaRing.copyKind _ a i hi')
  obtain ⟨⟨jd, d, hd, hid, hf, -, h1⟩, ⟨e, he, hpe, hcnt⟩, -⟩ := PairTmaRing.SF_op H hx
  have hda := h1 hk
  simp only [PairTmaRing.opF_ne hk, PairTmaRing.kOwner_copyKind, PairTmaRing.kPred_ne hk,
    PairTmaRing.kIdx_copyKind] at he hpe hcnt
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | tensorIssue al sp =>
    simp only [Domain.issuesTo, decide_eq_true_eq] at hpe
    have hpa := producerOf_thread (X := X) hpre c s a
    simp only [producerThread, decide_eq_true_eq] at hpa
    refine ⟨_, _, pc, al, sp, jd, d, he, hpe, by simp only [pslot]; omega, hcnt, hd, ?_,
      (isCompletion_iff d).mpr ⟨hda, hf⟩⟩
    rw [hid, PairTmaRing.itF_ne hk, PairTmaRing.kOwner_copyKind, PairTmaRing.kIdx_copyKind]
  | _ => simp [Domain.issuesTo] at hpe

/-- An MMA of the MMA thread of selector `b` of cluster `c`, at slot `s`, K step `jj`. -/
theorem mma_at (ht : ThreadFacts L X) (hX : Consistent L kernel Prod mem0 X)
    {g k dst : Nat} {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue (g, k) dst sp acc mask) :
    ∃ (s jj : Fin 4) (b : Fin 2), g = consumerOf L X (g / L.block / 2) s b ∧
      2 * (g / L.block / 2) = g / L.block ∧ g % L.block / 32 = 8 + b.val ∧
      sp = mmaSpec L (g / L.block) (g % L.block / 32) s.val jj.val ∧
      ((X.tr g).take k).countP (commitsTo ((slot L (g / L.block / 2) s).empty 0)) + 1 =
        okPolls ((slot L (g / L.block / 2) s).full 0) ((X.tr g).take k) ∧
      ∃ m : Mma.D, V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma m))) ∧ m.site =
        .mma s jj := by
  obtain ⟨pc, hget⟩ := hi
  have hg := V5.Frame.lt_of_get hX hget
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
  obtain ⟨m, s, jj, rfl, hms, hlead, hsp, hcnt⟩ := ht.mma_issue hg hget hσ rfl
  have hw := ht.role_warp hg (idx_le hget) hσ
  simp only [roleWarp] at hw
  have hb : g % L.block / 32 - 8 < 2 := by omega
  have hfull : (⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩ : Loc) =
      (slot L (g / L.block / 2) s).full 0 := by
    simp only [slot, Bar.loc, Bar.off, Loc.mk.injEq, true_and]
    omega
  have hempty : (⟨.shared, g / L.block, L.sharedBase + 40 + 8 * s.val⟩ : Loc) =
      (slot L (g / L.block / 2) s).empty 0 := by
    simp only [slot, Bar.loc, Bar.off, Loc.mk.injEq, true_and, Fin.val_zero]
    omega
  rw [hfull, hempty] at hcnt
  obtain ⟨j', pc', p', acq', sc', -, he'⟩ := exists_okPoll (X := X) (g := g) (k := k)
    (m := (slot L (g / L.block / 2) s).full 0) (by omega)
  have hcons : consumerThread L (g / L.block / 2) ⟨g % L.block / 32 - 8, hb⟩ g = true := by
    simp only [consumerThread, decide_eq_true_eq]
    omega
  exact ⟨s, jj, ⟨g % L.block / 32 - 8, hb⟩, consumerOf_eq hX ht hcons he', by omega,
    by simp only; omega, hsp, hcnt, m, hσ, hms⟩

/-- A completed copy has written each byte of its box: a byte of the map or the zero fill. -/
theorem completed_writes (hX : Consistent L kernel Prod mem0 X) {gw kw pc al jd : Nat}
    {sp : TensorCopy.Spec} {d : Record Ref} {m : Loc}
    (he : X.get (gw, kw) = some ⟨pc, .tensorIssue al sp⟩)
    (hd : (X.objects m)[jd]? = some d) (hdi : d.id = .async (gw, kw) (.notify .load))
    {base : Nat} {cls : TensorDescriptor.AllocationClass} {origin : Fin 2 → Int} {cta st : Nat}
    {mb : Loc} (hsp : sp = stageCopy (Fp16Gemm8192.mapA base cls) origin cta st mb true .two)
    {x y z : Nat} (hx : x < 64) (hy : y < 128) (hz : z < 2) :
    ∃ v, X.MemWrites (.async (gw, kw) (.write (.load x y z)))
      { loc := ⟨.shared, cta, st + TensorSwizzle.offset .b128 st (128 * y + 2 * x + z)⟩,
        size := 1 } [v] := by
  have hdm := List.mem_of_getElem? hd
  have hobj : objectAction X X.async m (.async (gw, kw) (.notify .load)) = some d.action := by
    have h := ((hX.tma.2.2.1 m).2.1 d hdm).1
    rw [hdi] at h
    exact h
  obtain ⟨o, hobs, hnot⟩ : ∃ o, X.tensor (gw, kw) = some o ∧ o.effects.notified = true := by
    simp only [objectAction, he] at hobj
    cases ho : X.tensor (gw, kw) with
    | none => simp [ho] at hobj
    | some o =>
      by_cases hc : sp.mbar = m ∧ o.effects.notified = true
      · exact ⟨o, rfl, hc.2⟩
      · simp [ho, hc] at hobj
  obtain ⟨⟨addr, pc', hTI⟩, hok, -, -⟩ := hX.tensor (gw, kw) o hobs
  have hspec : o.spec = sp := by
    have h := Option.some.inj (he.symm.trans hTI)
    simp only [Event.mk.injEq, Kind.tensorIssue.injEq] at h
    exact h.2.2.symm
  have hwl := box_writeLoc (base := base) (cls := cls) (origin := origin) (cta := cta) (stage := st)
    (mbar := mb) (ca := true) (grp := .two) hx hy hz
  rw [← hsp, ← hspec] at hwl
  obtain ⟨slot, hslot, hsl⟩ := Option.map_eq_some_iff.mp hwl
  obtain ⟨value, hval⟩ := hok.complete hnot slot
  obtain ⟨v, hv⟩ : ∃ v, value.byte = some v := by
    have hw := hok.writes slot value hval
    cases hs : TensorCopy.source o.spec slot with
    | global a =>
      rw [hs] at hw
      dsimp only at hw
      obtain ⟨byte, -, rfl⟩ := hw
      exact ⟨byte, rfl⟩
    | fill mode format byte =>
      rw [hs] at hw
      dsimp only at hw
      subst hw
      have hfill : sp.descriptor.fill = .zero := by rw [hsp]; rfl
      have hfmt : sp.descriptor.format = .f16 := by rw [hsp]; rfl
      unfold TensorCopy.source at hs
      split at hs
      · cases hs
      · injection hs with h1 h2 h3
        rw [hspec, hfill] at h1
        rw [hspec, hfmt] at h2
        subst h1 h2
        exact ⟨_, rfl⟩
  refine ⟨v, o, addr, v, hobs, ⟨pc', hTI⟩, hwl, ?_, by simp⟩
  simp only [TensorCopy.writeByte, hslot, Option.bind_some, hval, hv]

/-- A stage byte of tile `j` of slot `s` is an input stage byte. -/
theorem stageByte_input {s j x y z cta : Nat} (hs : s < 4) (hj : j < 3) (hx : x < 64)
    (hy : y < 128) (hz : z < 2) :
    IsInputStage L (stageByte cta (L.sharedBase + stageOff s j) x y z) := by
  have hr := TensorSwizzle.offset_row .b128 (L.sharedBase + stageOff s j) (128 * y + 2 * x + z)
  have hlt := stageOff_lt hs hj
  have hge : 1024 ≤ stageOff s j := by unfold stageOff; split_ifs <;> omega
  refine ⟨rfl, ?_, ?_⟩ <;> simp only [stageByte] <;> omega

/-- **The copy of an operand element.** An MMA of production `p` (its thread's commits to the
slot before it) reads the two bytes of an operand element from the writes of production `p`'s copy
of that element, which precede the reads; every other write of either byte is a tensor load of
another production of the same loader, ordered before that write or after the read. -/
theorem pair_copy (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hacc : InputAccessors L X) {g km dst : Nat} {sp : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue (g, km) dst sp acc mask) (isB : Bool)
    {m : Nat} (hm : m < 4096) :
    ∃ (copy : EvId) (o : TensorCopy.Observation) (x y : Nat), X.tensor copy = some o ∧
      (∃ (mm : Mma.D) (s jj : Fin 4) (lw : Loader.D) (bw : Fin 8) (jw : Fin 3) (pcw alw : Nat),
        V5.Frame.stateAt (code L) X g km = some (some (.inr (.mma mm))) ∧ mm.site = .mma s jj ∧
        X.get copy = some ⟨pcw, .tensorIssue alw o.spec⟩ ∧
        V5.Frame.stateAt (code L) X copy.1 copy.2 = some (some (.inr (.loader lw))) ∧ lw.site =
          .load bw jw ∧
        InputRing.slotOf bw = s ∧ jw.val = (if isB then 2 else g % L.block / 32 % 2) ∧
        copy.1 / L.block = g / L.block / 2 * 2 + m / 16 / 128 ∧
        ((X.tr copy.1).take copy.2).countP (issuesTo (fullLoc L (g / L.block / 2) s)) =
          3 * ((X.tr g).take km).countP (commitsTo (inputEmpty L (g / L.block) s.val)) + jw.val ∧
        x = 16 * jj.val + m % 16 ∧ y = m / 16 % 128) ∧
      ∀ z, z < 2 → ∃ l, sp.byteLoc (if isB then .b else .a) (2 * m + z) = some l ∧
        TensorCopy.writeLoc o.spec x y z = some l ∧ (∃ v, TensorCopy.writeByte o x y z = some v) ∧
        modelCausality L X l (.async copy (.write (.load x y z)))
          (.async (g, km) (.mmaRead isB (2 * m + z))) ∧
        ∀ w a bs, X.MemWrites w a bs → a.Covers l → w = .async copy (.write (.load x y z)) ∨
          modelCausality L X l w (.async copy (.write (.load x y z))) ∨
          modelCausality L X l (.async (g, km) (.mmaRead isB (2 * m + z))) w := by
  obtain ⟨s, jj, b, hgc, h2c, hwarp, hsp, hcnt, m0, hσ0, hs0⟩ := mma_at ht hX hi
  set c := g / L.block / 2 with hc
  set p := ((X.tr g).take km).countP (commitsTo ((slot L c s).empty 0)) with hp
  have hp0 : ((X.tr g).take km).countP (commitsTo (inputEmpty L (g / L.block) s.val)) = p := by
    have he : inputEmpty L (g / L.block) s.val = (slot L c s).empty 0 := by
      simp only [inputEmpty, slot, Fin.val_zero, Nat.add_zero]
      congr 1
      omega
    rw [he]
  set tile : Nat := if isB then 2 else b.val with htile
  have hti : tile < 3 := by rw [htile]; split_ifs <;> omega
  set x := 16 * jj.val + m % 16 with hxdef
  set y := m / 16 % 128 with hydef
  have hx : x < 64 := by omega
  have hy : y < 128 := Nat.mod_lt _ (by decide)
  set r := m / 16 / 128 with hrdef
  have hr : r < 2 := by omega
  have hsb : L.sharedBase % 128 = 0 := by have := hpre.sharedAlignment; omega
  have hRi : X.MmaIssue (g, km) dst sp acc mask := hi
  have hkm : km < (X.tr g).length := len_of_get hi.choose_spec
  -- The MMA thread's poll of production `p`, after which every copy of it has completed.
  rw [hgc] at hcnt hp
  obtain ⟨j, pc, pw, acq', sc, hj, hew, hcw⟩ :=
    MbarRing.Poll.exists_nth (X := X) (g := consumerOf L X c s b) (k := km)
      (m := (slot L c s).full 0) (n := p)
      (by omega)
  have hjp := PairTmaRing.okPolls_lt_of_get hew
  rw [hcw] at hjp
  obtain ⟨gw, kw, pcw, alw, spw, jd, d, hew', hmw, hrw, hIw, hd, hdi, -⟩ :=
    copy_exists hpre hX ht hjp ⟨r, hr⟩ tile hti
  replace hrw : gw / L.block % 2 = r := hrw
  obtain ⟨hgw, hcw', hprodw, -⟩ := issue_facts hX ht hew' hmw
  obtain ⟨dw, hσw⟩ := V5.Frame.event_state ht.sound hX ht.tracked hew' (by simp)
  obtain ⟨lw, bw, jw, hdw, hlsite, hmw', ⟨base, cls, origin, hspw, -⟩, -, hcntw⟩ :=
    ht.tensor_issue hgw hew' hσw rfl
  have hsw : InputRing.slotOf bw = s := by
    have h := hmw'.symm.trans hmw
    rw [hcw', fullLoc_bar] at h
    exact (Loader.fullLoc_eq_iff (L := L)).mp (by rw [fullLoc_bar, fullLoc_bar]; exact h)
  have hcntw' : ((X.tr gw).take kw).countP (issuesTo ((slot L c s).full 0)) + 3 =
      3 * okPolls ((slot L c s).empty ⟨gw / L.block % 2, Nat.mod_lt _ (by decide)⟩)
        ((X.tr gw).take kw) + jw.val := by
    rw [empty_of_cta, hsw, hcw'] at hcntw
    simp only [Loader.fullOf, fullLoc_bar, hcw'] at hcntw
    exact hcntw
  have hjw : jw.val = tile := by omega
  have hctaw : gw / L.block = 2 * c + r := by omega
  rw [hsw, hjw, hctaw] at hspw
  obtain ⟨v0, o, addr0, b0, hobs, -⟩ := completed_writes hX hew' hd hdi hspw hx hy
    (show 0 < 2 by decide)
  obtain ⟨addr', pc'', hTI⟩ := (hX.tensor (gw, kw) o hobs).1
  refine ⟨(gw, kw), o, x, y, hobs, ⟨m0, s, jj, lw, bw, jw, pc'', addr', hσ0, hs0, hTI,
    by rw [← hdw]; exact hσw, hlsite, hsw, ?_, by simp only; omega, ?_, rfl, rfl⟩, fun z hz => ?_⟩
  · rw [hjw, htile]
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rfl
  · simp only
    rw [hp0, show fullLoc L (g / L.block / 2) s = (slot L c s).full 0 from fullLoc_bar L c s, hIw,
      hjw]
  set l := stageByte (2 * c + r) (L.sharedBase + stageOff s.val tile) x y z with hl
  have hbl : sp.byteLoc (if isB then .b else .a) (2 * m + z) = some l := by
    have hkk : 2 * m + z = 32 * (128 * r + y) + 2 * (m % 16) + z := by omega
    rw [hsp, hkk, mma_byteLoc_cover L (g / L.block) (g % L.block / 32) s.val jj.val _ hsb hr hy
      (Nat.mod_lt _ (by decide)) hz]
    have hop : opTile (g % L.block / 32) (if isB then .b else .a) = tile := by
      rw [htile]
      cases isB
      · simp only [opTile, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [opTile, ↓reduceIte]
    rw [hop, show g / L.block / 2 * 2 + r = 2 * c + r by omega]
  have hgt : g < L.threads := V5.Frame.lt_of_get hX hi.choose_spec
  have hpa : PairAsync L l gw g :=
    pairAsync_of_pair hpre (by simp [hl, stageByte]) hgw hgt
      (.inl (by simp only [hl, stageByte]; omega)) (by omega)
  have hpa' : PairAsync L l g gw :=
    pairAsync_of_pair hpre (by simp [hl, stageByte]) hgt hgw
      (.inr (by simp only [hl, stageByte]; omega)) (by omega)
  have hfoot : X.MmaFootprint (g, km) isB (2 * m + z) l := .inl ⟨dst, sp, acc, mask, hRi, hbl⟩
  have hcR : AsyncCovers X (g, km) (.mmaRead isB (2 * m + z)) l :=
    ⟨{ loc := l, size := 1 }, false, ⟨rfl, rfl, hfoot⟩, ⟨rfl, rfl, le_refl _, Nat.lt_succ_self _⟩⟩
  rw [hgc] at hcR hRi hkm
  obtain ⟨v, hwr⟩ := completed_writes hX hew' hd hdi hspw hx hy hz
  have hwr' : X.MemWrites (.async (gw, kw) (.write (.load x y z))) { loc := l, size := 1 } [v] :=
    hwr
  obtain ⟨o', -, v', hobs', -, hwl, hwb, -⟩ := id hwr'
  obtain rfl : o' = o := Option.some.inj (hobs'.symm.trans hobs)
  have hcW : AsyncCovers X (gw, kw) (.write (.load x y z)) l :=
    ⟨{ loc := l, size := 1 }, true, Execution.MemWrites.intent hwr',
      ⟨rfl, rfl, le_refl _, Nat.lt_succ_self _⟩⟩
  refine ⟨l, hbl, hwl, ⟨v', hwb⟩, ?_, ?_⟩
  · rw [hgc]
    exact ⟨.inr ⟨by rw [← hgc]; exact hpa, .inr (mma_pairTc hX ht hRi)⟩,
      .direct (copy_before_read hpre hX ht (b := b) hkm hew' hmw
      (by rw [hIw, show (3 * p + tile) / 3 = p by omega]; omega) hcW hcR)⟩
  · intro w a' bs' hw hcov
    have hint := Execution.MemWrites.intent hw
    have hin : IsInputStage L l := stageByte_input s.isLt hti hx hy hz
    rcases hacc w a' true l hint hcov hin with ⟨i', x', y', z', rfl⟩ | ⟨i', isB', idx', rfl⟩
    · -- Another tensor load of the byte.
      have hcb : AsyncCovers X i' (.write (.load x' y' z')) l := ⟨a', true, hint, hcov⟩
      obtain ⟨pc2, a2, sp2, s2, j2, he2, hm2, hx2, hy2, hz2, hl2, hc2⟩ := write_at ht hX hcb
      obtain ⟨hcta, hss, hjj, hxx, hyy, hzz⟩ := stageByte_inj s.isLt s2.isLt hti j2.isLt hx hx2
        hy hy2 hz hz2 (hl.symm.trans hl2)
      have hs2 : s2 = s := Fin.ext hss.symm
      subst s2
      subst hxx hyy hzz
      obtain ⟨g2, k2⟩ := i'
      simp only at he2 hm2 hl2 hc2 hcta
      rw [show g2 / L.block / 2 = c by omega] at hm2 hc2
      -- one loader
      obtain ⟨-, -, hp2, hb2⟩ := issue_facts hX ht he2 hm2
      obtain ⟨-, -, -, hbw⟩ := issue_facts hX ht hew' hmw
      obtain ⟨jw1, pw1, qw1, aw1, sw1, -, hw1⟩ := exists_okPoll (X := X) (g := gw) (k := kw)
        (m := (slot L c s).empty ⟨gw / L.block % 2, Nat.mod_lt _ (by decide)⟩) (by omega)
      obtain ⟨jw2, pw2, qw2, aw2, sw2, -, hw2⟩ := exists_okPoll (X := X) (g := g2) (k := k2)
        (m := (slot L c s).empty ⟨g2 / L.block % 2, Nat.mod_lt _ (by decide)⟩) (by omega)
      have hpw : producerThread L c ⟨gw / L.block % 2, Nat.mod_lt _ (by decide)⟩ gw = true := by
        exact hprodw
      have hp2' : producerThread L c ⟨gw / L.block % 2, Nat.mod_lt _ (by decide)⟩ g2 = true := by
        have hfe : (⟨gw / L.block % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
            ⟨g2 / L.block % 2, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by simp only; omega)
        rw [hfe]; exact hp2
      rw [show (⟨g2 / L.block % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
        ⟨gw / L.block % 2, Nat.mod_lt _ (by decide)⟩ from Fin.ext (by simp only; omega)] at hw2 hc2
      have hg2 := (producerOf_eq hX ht hpw hw1).trans (producerOf_eq hX ht hp2' hw2).symm
      subst hg2
      rcases Nat.lt_trichotomy
        (okPolls ((slot L c s).empty ⟨gw / L.block % 2, Nat.mod_lt _ (by decide)⟩)
          ((X.tr gw).take k2))
        (okPolls ((slot L c s).empty ⟨gw / L.block % 2, Nat.mod_lt _ (by decide)⟩)
          ((X.tr gw).take kw)) with hlt | heq | hgt
      · refine .inr (.inl ⟨.inl ⟨V5.Frame.lt_of_get hX hew', V5.Frame.lt_of_get hX hew', rfl⟩, ?_⟩)
        exact copies_chain hpre hX ht (s := s) (j := j2) he2 (by rw [hcw']; exact hm2) hew'
          (by rw [hcw']; exact hlt) (by rw [hcw']; exact hc2) hx hy hz
          hl2 hcb hcW
      · obtain ⟨-, rfl⟩ := issue_inj hX ht he2 hm2 hew' hmw rfl (by omega)
        exact .inl rfl
      · refine .inr (.inr ?_)
        have hsucc := commits_mma_succ (m := (slot L c s).empty 0) (hRi.choose_spec)
        rw [hgc]
        exact ⟨.inr ⟨by rw [← hgc]; exact hpa', .inl (mma_pairTc hX ht hRi)⟩,
          .direct (read_before_copy hpre hX ht (b := b) (Or.inl ⟨dst, sp, acc, mask, hRi⟩)
          he2 hm2 (by rw [hsucc]; omega) hcR hcb).1⟩
    · exact absurd hint.1 (by simp [AsyncCopy.Part.writes])

/-- **The source of an operand byte**: its write by the copy of its element (`pair_copy`). -/
theorem byte_source (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hacc : InputAccessors L X) {g km dst : Nat} {sp : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue (g, km) dst sp acc mask) (isB : Bool)
    (k : Fin 8192) :
    ∃ src : MmaSources.ByteSource X, X.MmaFootprint (g, km) isB k.val src.loc ∧
      ∀ w a bs, X.MemWrites w a bs → a.Covers src.loc →
        w = src.ref ∨ modelCausality L X src.loc w src.ref ∨
          modelCausality L X src.loc (.async (g, km) (.mmaRead isB k.val)) w := by
  have hk := k.isLt
  obtain ⟨copy, o, x, y, hobs, -, hz⟩ := pair_copy hpre hX ht hacc hi isB (m := k.val / 2)
    (by omega)
  have hkk : 2 * (k.val / 2) + k.val % 2 = k.val := by omega
  obtain ⟨l, hbl, hwl, ⟨v, hwb⟩, -, hord⟩ := hz (k.val % 2) (Nat.mod_lt _ (by decide))
  rw [hkk] at hbl hord
  obtain ⟨addr, hTI⟩ := (hX.tensor copy o hobs).1
  have hwr : X.MemWrites (.async copy (.write (.load x y (k.val % 2)))) { loc := l, size := 1 }
    [v] :=
    ⟨o, addr, v, hobs, hTI, hwl, hwb, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨⟨l, _, _, _, hwr, ⟨rfl, rfl, le_refl _, Nat.lt_succ_self _⟩⟩,
    .inl ⟨_, _, _, _, hi, hbl⟩, hord⟩

/-- **The MMAs' operand sources.** Each warp issues its MMAs from one thread, and each MMA reads
8192-byte operands of the input ring's stages, each byte from the write of its production's copy,
which every other write of the byte precedes or follows the read. -/
theorem operandSources (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hacc : InputAccessors L X) : OperandSources L X 8192 8192 := by
  refine ⟨fun {i j} ⟨d, sp, acc, mask, hi⟩ ⟨d', sp', acc', mask', hj⟩ hw => ?_, ?_⟩
  · obtain ⟨g, k⟩ := i
    obtain ⟨h, k'⟩ := j
    obtain ⟨s, -, b, -, h2c, hwg, -, hcnt, -⟩ := mma_at ht hX hi
    obtain ⟨s', -, b', -, -, -, -, hcnt', -⟩ := mma_at ht hX hj
    obtain ⟨j1, pc1, q1, a1, s1, -, he1⟩ := exists_okPoll (X := X) (g := g) (k := k)
      (m := (slot L (g / L.block / 2) s).full 0) (by omega)
    obtain ⟨j2, pc2, q2, a2, s2, -, he2⟩ := exists_okPoll (X := X) (g := h) (k := k')
      (m := (slot L (h / L.block / 2) s').full 0) (by omega)
    obtain ⟨⟨-, -, hcta⟩, hwarp⟩ := hw
    exact mma_unique hX ht hcta hwarp (by dsimp only; omega) he1 he2 rfl rfl
  · intro i d sp acc mask hi
    obtain ⟨g, k⟩ := i
    obtain ⟨s, jj, b, -, -, -, hsp, -, -⟩ := mma_at ht hX hi
    subst hsp
    refine ⟨mmaDescriptor_valid, (by decide : TcMma.Operand.a.bytes mmaDescriptor = 8192),
      (by decide : TcMma.Operand.b.bytes mmaDescriptor = 8192), rfl, fun isB idx loc hf => ?_,
      fun isB idx => by cases isB <;> exact byte_source hpre hX ht hacc hi _ idx⟩
    rcases hf with ⟨d', sp', acc', mask', hi', hbl⟩ | ⟨a, src, cta, ⟨pc, hc⟩, -⟩
    · obtain ⟨pc, he⟩ := hi
      obtain ⟨pc', he'⟩ := hi'
      rw [he] at he'
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
      obtain ⟨-, -, rfl, -, -⟩ := he'
      have hsb : L.sharedBase % 128 = 0 := by have := hpre.sharedAlignment; omega
      have := (mma_byteLoc L (g / L.block) (g % L.block / 32) s.val jj.val _ hsb hbl).1
      split <;> omega
    · obtain ⟨pc', he⟩ := hi
      rw [he] at hc
      simp at hc

/-- **The MMAs' operand copies.** -/
theorem operandCopies (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hacc : InputAccessors L X) : OperandCopies L X :=
  fun ⟨_, _⟩ _ _ _ _ hi isB _ hm =>
    let ⟨copy, o, x, y, hobs, _, hz⟩ := pair_copy hpre hX ht hacc hi isB hm
    ⟨copy, o, x, y, hobs, hz⟩
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof
