-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.Staging

public section

/-! # Memory is ordered: no data race, no mixed-size conflict

The shared accesses lie in the allocation word, the statistics words, the Bias stages and the
staging, Q and K/V bytes (`sh_region`), each ordered by its protocol:

* the allocation word: one write per CTA, before every read (`SharedOrders.alloc_*`, the
  allocation hand-off of `Protocol/Tmem.lean`);
* the statistics words: two stores of a word are of one lane (`stat_lane`), a store and a load
  are ordered by the statistics barrier and the credit hand-off (`SharedOrders.stat_wr_rd`);
* the Bias stages: the Bias ring (`LoadOrders.bias_*`);
* the middle bytes: `mid_pair` (`Protocol/Staging.lean`).

A local byte is accessed by its own thread only, in program order (`local_ordered`). A global
write is of the output or the LSE (`MemFacts.wr_global`), whose writes are ordered or write one
value (`OutOrdered`, `Protocol/Global.lean`); so every conflict is ordered (`mem_ordered`), and
`noRace` and `noMixed` follow. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface AsyncCopy

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The output writes of one byte are ordered, or write the same value** (`out_ordered` of
`Protocol/Global.lean`). -/
@[expose] def OutOrdered (p : Params) (L : Launch) (X : Execution) : Prop :=
  ByteOrdered L X fun l => p.oRegion.Contains l ∨ p.lseRegion.Contains l

/-- **The orders of the allocation word and the statistics words** (the allocation hand-off of
`Protocol/Tmem.lean`; the statistics barrier and the credit hand-off of `Protocol/RingsOut.lean`,
WP7). -/
structure SharedOrders (L : Launch) (X : Execution) : Prop where
  /-- A CTA's allocation word is written once. -/
  alloc_once : ∀ {g i pc a bs h j pc' a' bs'}, IsMma L g → IsMma L h →
    At X g i ⟨pc, .wr a bs⟩ → At X h j ⟨pc', .wr a' bs'⟩ → AllocAt L g a → AllocAt L h a' →
    cta L g = cta L h → (g, i) = (h, j)
  /-- The write of a CTA's allocation word is before every read of it. -/
  alloc_wr_rd : ∀ {h i pc a bs g j pc' a' bs' l}, IsMma L h → IsMma L g →
    At X h i ⟨pc, .wr a bs⟩ → At X g j ⟨pc', .rd a' bs'⟩ → AllocAt L h a → AllocAt L g a' →
    cta L h = cta L g → a'.Covers l → modelCausality L X l (.thread (h, i)) (.thread (g, j))
  /-- A softmax lane's statistics store and a correction lane's statistics load of one byte are
  ordered. -/
  stat_wr_rd : ∀ {h i pc a bs y j pc' a' bs' l}, IsSoft L h → IsCorr L y →
    At X h i ⟨pc, .wr a bs⟩ → At X y j ⟨pc', .rd a' bs'⟩ → StatWrAt L h a → StatRdAt L y a' →
    a.Covers l → a'.Covers l →
    baseCausality L X (h, i) (y, j) ∨ baseCausality L X (y, j) (h, i)

/-- The MMA operand bytes are shared bytes. -/
theorem byteLoc_shared {s : TcMma.OperandSpec} {op : TcMma.Operand} {idx : Nat} {l : Loc}
    (h : s.byteLoc op idx = some l) : l.space = .shared := by
  unfold TcMma.OperandSpec.byteLoc at h
  simp only [bind, Option.bind, pure] at h
  repeat' split at h
  all_goals try cases h
  all_goals rfl

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : ThreadFacts L X) (hm : MemFacts p L X)

/-! ## Local memory -/

include hX ht hm in
/-- **A local access is its thread's.** -/
theorem local_access {r : Ref} {a : Acc} {w : Bool} {l : Loc} (hi : X.Intent r a w)
    (hc : a.Covers l) (hl : l.space = .local) :
    ∃ k, r = .thread (l.cta, k) ∧ k < (X.tr l.cta).length ∧
      (X.get (l.cta, k)).bind Event.acc = some a := by
  have hs : a.loc.space = .local := hc.1.symm.trans hl
  rcases r with ⟨g, k⟩ | ⟨⟨g, k⟩, part⟩
  · have hcta : g = l.cta := by
      rcases hi with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨o, n, hr⟩
      · exact (hm.rd_local (Frame.lt_of_get hX he) he hs).symm.trans hc.2.1.symm
      · obtain ⟨j, hj, -⟩ := localWriteOwner hX (w := .thread (g, k)) (bs := bs)
          (.inl ⟨pc, he⟩) hl hc
        cases hj
        rfl
      · exact (noActualRmw hX hr).elim
    subst hcta
    refine ⟨k, rfl, hi.lt, hi.acc⟩
  · exfalso
    obtain ⟨-, hfp⟩ := hi
    cases part with
    | mmaRead isB idx =>
      obtain ⟨-, ⟨d, s, acc, mask, -, hb⟩ | ⟨c, _, _, ⟨pc, he⟩, -⟩⟩ := hfp
      · rw [byteLoc_shared hb] at hs; cases hs
      · exact ht.mma.no_cp c (Frame.lt_of_get hX he) he rfl
    | readCopy =>
      rcases hfp with ⟨sp, ⟨pc, he⟩, rfl⟩ | ⟨pc, he⟩
      · rw [(actualCopyShape hX ⟨pc, he⟩).srcGlobal] at hs; cases hs
      · exact hm.no_bulkPrefetch (Frame.lt_of_get hX he) he
    | readLoad x y z =>
      obtain ⟨sp, al, -, hl', -⟩ := hfp
      rw [Execution.tensor_readLoc_global hl'] at hs; cases hs
    | readStore x y z =>
      obtain ⟨sp, al, ⟨pc, he⟩, hl', -⟩ := hfp
      have hg := Frame.lt_of_get hX he
      obtain ⟨st, hst, -⟩ := ht.epi.store hg (hm.store_epi hg he) he rfl
      rw [(contains_bounds (by nofun) (hst _ _ _ _ hl')).1] at hs; cases hs
    | readPrefetch x y z =>
      obtain ⟨sp, al, hi, -⟩ := hfp
      exact noTensorPrefetch hX hi
    | writeCopy =>
      obtain ⟨sp, ⟨pc, he⟩, -, rfl⟩ := hfp
      rw [(actualCopyShape hX ⟨pc, he⟩).dstShared] at hs; cases hs
    | writeElem j =>
      obtain ⟨sp, ⟨pc, he⟩, hj⟩ := hfp
      simp [AsyncCopy.Spec.elems, AsyncCopy.Spec.elemOffsets,
        (actualCopyShape hX ⟨pc, he⟩).whole] at hj
    | writeLoad x y z =>
      obtain ⟨sp, al, ⟨pc, he⟩, hl', -⟩ := hfp
      obtain ⟨-, st, ⟨-, hq⟩ | ⟨-, hq⟩⟩ := hm.tma_box (Frame.lt_of_get hX he) he hl'
      · rw [(contains_bounds (by nofun) hq).1] at hs; cases hs
      · rw [(contains_bounds (by nofun) hq).1] at hs; cases hs
    | writeStore x y z =>
      obtain ⟨sp, al, -, hl', -⟩ := hfp
      rw [Execution.store_writeLoc_global hl'] at hs; cases hs
    | writeCta c =>
      obtain ⟨_, _, hi, -⟩ := hfp
      exact noClcIssue hX hi
    | oldElem j =>
      obtain ⟨sp, r, ⟨pc, he⟩, hr, -⟩ := hfp
      rw [(actualCopyShape hX ⟨pc, he⟩).whole] at hr; cases hr
    | oldStore x y z =>
      obtain ⟨sp, al, hi, hr, -⟩ := hfp
      rw [(actualTensorStoreForm hX hi).2.2] at hr; cases hr
    | _ => exact hfp

include hX ht hm in
/-- **Local memory is ordered.** -/
theorem local_ordered : ConflictsOrdered L X fun l => l.space = .local := by
  intro e f a b l hcon ha hb hl
  obtain ⟨hne, we, wf, he, hf, -, -⟩ := hcon
  obtain ⟨i, rfl, hil, hia⟩ := local_access hX ht hm he ha hl
  obtain ⟨j, rfl, hjl, hja⟩ := local_access hX ht hm hf hb hl
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · exact .inl (.of_base L (.single (.inl ⟨rfl, h, hjl,
      fun hs => hs.not_overlap rfl h hia hja ⟨l, ha, hb⟩⟩)))
  · exact (hne rfl).elim
  · exact .inr (.of_base L (.single (.inl ⟨rfl, h, hil,
      fun hs => hs.not_overlap rfl h hja hia ⟨l, hb, ha⟩⟩)))

/-! ## Global memory -/

include hm in
/-- **Global memory is ordered**, given the order of the output writes. -/
theorem global_ordered (hO : OutOrdered p L X) : ByteOrdered L X fun l => l.space = .global := by
  intro e f a b l hcon ha hb hl hE
  obtain ⟨-, we, wf, he, hf, hw, -⟩ := id hcon
  have hreg : p.oRegion.Contains l ∨ p.lseRegion.Contains l := by
    rcases hw with rfl | rfl
    · exact hm.wr_global he (ha.1.symm.trans hl) ha
    · exact hm.wr_global hf (hb.1.symm.trans hl) hb
  exact hO e f a b l hcon ha hb hreg hE

/-! ## Shared memory -/

/-- The statistics word of a softmax lane determines the lane in its CTA. -/
theorem stat_lane (hb : L.block = 512) {g h : Nat} {a a' : Acc} {l : Loc} (hw : IsSoft L g)
    (hw' : IsSoft L h) (hs : StatWrAt L g a) (hs' : StatWrAt L h a') (hc : a.Covers l)
    (hc' : a'.Covers l) : g = h := by
  obtain ⟨hz, n, hn, hl1⟩ := hs
  obtain ⟨hz', n', hn', hl2⟩ := hs'
  obtain ⟨-, c2, c3, c4⟩ := hc
  obtain ⟨-, d2, d3, d4⟩ := hc'
  rw [hz] at c4
  rw [hz'] at d4
  rw [hl1] at c2 c3 c4
  rw [hl2] at d2 d3 d4
  simp only [statLoc, IsSoft, softStage, warp, row, cta, hb] at c2 c3 c4 d2 d3 d4 hw hw'
  have e1 : g = g / 512 * 512 + g % 512 := (Nat.div_add_mod' g 512).symm
  have e2 : h = h / 512 * 512 + h % 512 := (Nat.div_add_mod' h 512).symm
  omega

include hp hX ht hm

/-- **The allocation words are ordered.** -/
theorem alloc_ordered (hS : SharedOrders L X) : ConflictsOrdered L X (InAlloc L) := by
  intro e f a b l hcon ha hb hl
  obtain ⟨hne, we, wf, he, hf, hw, -⟩ := hcon
  have key : ∀ {r : Ref} {c : Acc} {w : Bool}, X.Intent r c w → c.Covers l →
      ∃ g k pc, r = .thread (g, k) ∧ IsMma L g ∧ AllocAt L g c ∧
        ((∃ bs, w = true ∧ At X g k ⟨pc, .wr c bs⟩) ∨
          ∃ bs, w = false ∧ At X g k ⟨pc, .rd c bs⟩) := by
    intro r c w hi hc
    have hs : c.loc.space = .shared := hc.1.symm.trans hl.1
    obtain ⟨-, -, h3, h4⟩ := id hc
    obtain ⟨-, l1, l2⟩ := hl
    have hb := hp.block
    cases sh_intent hp hX ht hm hi hs with
    | allocWr hw h he => exact ⟨_, _, _, rfl, hw, h, .inl ⟨_, rfl, he⟩⟩
    | allocRd hw h he => exact ⟨_, _, _, rfl, hw, h, .inr ⟨_, rfl, he⟩⟩
    | @statWr g k pc a bs hw h he =>
      obtain ⟨hz, n, hn, hloc⟩ := h
      rw [hloc] at h3; simp only [statLoc] at h3; omega
    | @statRd g k pc a bs hw h he =>
      obtain ⟨hz, st, hst, n, hn, hloc⟩ := h
      rw [hloc] at h3; simp only [statLoc] at h3; omega
    | biasRd _ h _ => obtain ⟨-, -, -, h5, -⟩ := h; omega
    | fstWr _ st h _ =>
      obtain ⟨-, q, -, w, -, hloc⟩ := h; rw [hloc] at h3; simp only at h3; omega
    | @rowCp g k pc sp hw he =>
      obtain ⟨-, -, c3', -⟩ := contains_bounds (by nofun)
        (ht.ld.kv_dst (Frame.lt_of_get hX he) hw he rfl l hc)
      simp only [Sh.base] at c3'; omega
    | tmaWr _ _ hz _ st hbx =>
      obtain rfl := loc_of_one hz hc
      rcases hbx with ⟨-, hq⟩ | ⟨-, hq⟩ <;>
        · obtain ⟨-, -, c3', -⟩ := contains_bounds (by nofun) hq
          simp only [Sh.base] at c3'; omega
    | mmaA _ _ hz hq | mmaB _ _ hz _ hq | storeRd _ _ hz _ _ hq =>
      obtain rfl := loc_of_one hz hc
      obtain ⟨-, -, c3', -⟩ := contains_bounds (by nofun) hq
      simp only [Sh.base] at c3'; omega
  have hcta : ∀ {g : Nat} {c : Acc}, AllocAt L g c → c.Covers l → l.cta = cta L g :=
    fun h hc => by rw [hc.2.1, h.2]
  obtain ⟨g, k, pc, rfl, hw1, h1, ⟨bs, rfl, hg⟩ | ⟨bs, rfl, hg⟩⟩ := key he ha <;>
    obtain ⟨g', k', pc', rfl, hw2, h2, ⟨bs', rfl, hg'⟩ | ⟨bs', rfl, hg'⟩⟩ := key hf hb
  · exact (hne (by rw [hS.alloc_once hw1 hw2 hg hg' h1 h2
      ((hcta h1 ha).symm.trans (hcta h2 hb))])).elim
  · exact .inl (hS.alloc_wr_rd hw1 hw2 hg hg' h1 h2 ((hcta h1 ha).symm.trans (hcta h2 hb)) hb)
  · exact .inr (hS.alloc_wr_rd hw2 hw1 hg' hg h2 h1 ((hcta h2 hb).symm.trans (hcta h1 ha)) ha)
  · rcases hw with h | h <;> cases h

/-- **The statistics words are ordered.** -/
theorem stat_ordered (hS : SharedOrders L X) : ConflictsOrdered L X (InStat L) := by
  intro e f a b l hcon ha hb hl
  obtain ⟨hne, we, wf, he, hf, hw, -⟩ := hcon
  have key : ∀ {r : Ref} {c : Acc} {w : Bool}, X.Intent r c w → c.Covers l →
      (∃ g k pc bs, r = .thread (g, k) ∧ w = true ∧ IsSoft L g ∧ StatWrAt L g c ∧
        At X g k ⟨pc, .wr c bs⟩) ∨
      ∃ g k pc bs, r = .thread (g, k) ∧ w = false ∧ IsCorr L g ∧ StatRdAt L g c ∧
        At X g k ⟨pc, .rd c bs⟩ := by
    intro r c w hi hc
    have hs : c.loc.space = .shared := hc.1.symm.trans hl.1
    obtain ⟨-, -, h3, h4⟩ := id hc
    obtain ⟨-, l1, l2⟩ := hl
    have hb := hp.block
    cases sh_intent hp hX ht hm hi hs with
    | statWr hw h he => exact .inl ⟨_, _, _, _, rfl, rfl, hw, h, he⟩
    | statRd hw h he => exact .inr ⟨_, _, _, _, rfl, rfl, hw, h, he⟩
    | allocWr _ h _ | allocRd _ h _ =>
      obtain ⟨hz, hloc⟩ := h; rw [hloc] at h3 h4; rw [hz] at h4; simp only at h3 h4; omega
    | @biasRd g k pc a bs hw h he =>
      obtain ⟨-, -, -, h5, -⟩ := h; omega
    | fstWr _ st h _ =>
      obtain ⟨-, q, -, w, -, hloc⟩ := h; rw [hloc] at h3; simp only at h3; omega
    | @rowCp g k pc sp hw he =>
      obtain ⟨-, -, c3', -⟩ := contains_bounds (by nofun)
        (ht.ld.kv_dst (Frame.lt_of_get hX he) hw he rfl l hc)
      simp only [Sh.base] at c3'; omega
    | tmaWr _ _ hz _ st hbx =>
      obtain rfl := loc_of_one hz hc
      rcases hbx with ⟨-, hq⟩ | ⟨-, hq⟩ <;>
        · obtain ⟨-, -, c3', -⟩ := contains_bounds (by nofun) hq
          simp only [Sh.base] at c3'; omega
    | mmaA _ _ hz hq | mmaB _ _ hz _ hq | storeRd _ _ hz _ _ hq =>
      obtain rfl := loc_of_one hz hc
      obtain ⟨-, -, c3', -⟩ := contains_bounds (by nofun) hq
      simp only [Sh.base] at c3'; omega
  rcases key he ha with ⟨g, k, pc, bs, rfl, rfl, w1, s1, g1⟩ |
    ⟨g, k, pc, bs, rfl, rfl, w1, s1, g1⟩ <;>
  rcases key hf hb with ⟨g', k', pc', bs', rfl, rfl, w2, s2, g2⟩ |
    ⟨g', k', pc', bs', rfl, rfl, w2, s2, g2⟩
  · obtain rfl := stat_lane hp.block w1 w2 s1 s2 ha hb
    have hkk : k ≠ k' := fun h => hne (by rw [h])
    exact (lane_order g1 g2 rfl rfl ha hb hkk).imp (.of_base L) (.of_base L)
  · exact (hS.stat_wr_rd w1 w2 g1 g2 s1 s2 ha hb).imp (.of_base L) (.of_base L)
  · exact (hS.stat_wr_rd w2 w1 g2 g1 s2 s1 hb ha).symm.imp (.of_base L) (.of_base L)
  · rcases hw with h | h <;> cases h

/-- **The Bias stages are ordered.** -/
theorem bias_ordered (hld : LoadOrders L X) : ConflictsOrdered L X (InBias L) := by
  intro e f a b l hcon ha hb hl
  obtain ⟨hne, we, wf, he, hf, hw, -⟩ := hcon
  have key : ∀ {r : Ref} {c : Acc} {w : Bool}, X.Intent r c w → c.Covers l →
      (∃ g k pc al sp x y z, ∃ st : Fin 2, r = .async (g, k) (.write (.load x y z)) ∧
        w = true ∧ At X g k ⟨pc, .tensorIssue al sp⟩ ∧ TensorCopy.writeLoc sp x y z = some l ∧
        sp.mbar = (Mb.biasFull st).loc L (cta L g)) ∨
      ∃ g k pc bs, r = .thread (g, k) ∧ w = false ∧ IsSoft L g ∧ BiasRdAt L g c ∧
        At X g k ⟨pc, .rd c bs⟩ := by
    intro r c w hi hc
    have hs : c.loc.space = .shared := hc.1.symm.trans hl.1
    obtain ⟨-, -, h3, h4⟩ := id hc
    obtain ⟨-, l1, l2⟩ := hl
    have hb := hp.block
    cases sh_intent hp hX ht hm hi hs with
    | biasRd hw h he => exact .inr ⟨_, _, _, _, rfl, rfl, hw, h, he⟩
    | tmaWr _ he hz hloc st hbx =>
      obtain rfl := loc_of_one hz hc
      rcases hbx with ⟨-, hq⟩ | ⟨hmb, -⟩
      · obtain ⟨-, -, -, c4'⟩ := contains_bounds (by nofun) hq
        have := st.isLt
        simp only [Sh.base, Sh.size] at c4'; omega
      · exact .inl ⟨_, _, _, _, _, _, _, _, st, rfl, rfl, he, hloc, hmb⟩
    | @statWr g k pc a bs hw h he =>
      obtain ⟨hz, n, hn, hloc⟩ := h
      have := softStage_lt hw
      have := row_lt (L := L) g
      rw [hloc] at h3 h4; rw [hz] at h4; simp only [statLoc] at h3 h4; omega
    | @statRd g k pc a bs hw h he =>
      obtain ⟨hz, st, hst, n, hn, hloc⟩ := h
      have := row_lt (L := L) g
      rw [hloc] at h3 h4; rw [hz] at h4; simp only [statLoc] at h3 h4; omega
    | allocWr _ h _ | allocRd _ h _ =>
      obtain ⟨hz, hloc⟩ := h; rw [hloc] at h3 h4; rw [hz] at h4; simp only at h3 h4; omega
    | @fstWr g k pc a bs hw st h he =>
      obtain ⟨hz, q, hq, w, hw', hloc⟩ := h
      have := row_lt (L := L) g
      have := st.isLt
      rw [hloc] at h3 h4; rw [hz] at h4; simp only at h3 h4; omega
    | @rowCp g k pc sp hw he =>
      obtain ⟨-, -, -, c4'⟩ := contains_bounds (by nofun)
        (ht.ld.kv_dst (Frame.lt_of_get hX he) hw he rfl l hc)
      have := Nat.mod_lt (arriveOns L X g k (.kvFull 0) + arriveOns L X g k (.kvFull 1) +
        arriveOns L X g k (.kvFull 2)) (show 0 < 3 by decide)
      simp only [Sh.base, Sh.size] at c4'; omega
    | mmaA hst _ hz hq =>
      obtain rfl := loc_of_one hz hc
      obtain ⟨-, -, -, c4'⟩ := contains_bounds (by nofun) hq
      simp only [Sh.base, Sh.size] at c4'; omega
    | mmaB _ _ hz t hq =>
      obtain rfl := loc_of_one hz hc
      have := t.isLt
      obtain ⟨-, -, -, c4'⟩ := contains_bounds (by nofun) hq
      simp only [Sh.base, Sh.size] at c4'; omega
    | storeRd _ _ hz _ st hq =>
      obtain rfl := loc_of_one hz hc
      have := st.isLt
      obtain ⟨-, -, -, c4'⟩ := contains_bounds (by nofun) hq
      simp only [Sh.base, Sh.size] at c4'; omega
  rcases key he ha with ⟨g, k, pc, al, sp, x, y, z, st, rfl, rfl, g1, w1, m1⟩ |
    ⟨g, k, pc, bs, rfl, rfl, w1, s1, g1⟩ <;>
  rcases key hf hb with ⟨g', k', pc', al', sp', x', y', z', st', rfl, rfl, g2, w2, m2⟩ |
    ⟨g', k', pc', bs', rfl, rfl, w2, s2, g2⟩
  · exact hld.bias_tma g1 g2 w1 w2 m1 m2 hne
  · exact hld.bias_rd g1 w1 m1 w2 g2 s2 hb
  · exact (hld.bias_rd g2 w2 m2 w1 g1 s1 ha).symm
  · rcases hw with h | h <;> cases h

/-- **Shared memory is ordered.** -/
theorem shared_ordered (hld : LoadOrders L X) (hs : StagingOrders L X) (hS : SharedOrders L X) :
    ByteOrdered L X fun l => l.space = .shared := by
  intro e f a b l hcon ha hb hl hE
  obtain ⟨hne, we, wf, he, hf, hw, -⟩ := id hcon
  rcases sh_region hp hX ht hm he ha hl with h | h | h | ⟨hmid, hMe⟩
  · exact (alloc_ordered hp hX ht hm hS).byte e f a b l hcon ha hb h hE
  · exact (stat_ordered hp hX ht hm hS).byte e f a b l hcon ha hb h hE
  · exact (bias_ordered hp hX ht hm hld).byte e f a b l hcon ha hb h hE
  · rcases sh_region hp hX ht hm hf hb hl with h | h | h | ⟨-, hMf⟩
    · exact (alloc_ordered hp hX ht hm hS).byte e f a b l hcon ha hb h hE
    · exact (stat_ordered hp hX ht hm hS).byte e f a b l hcon ha hb h hE
    · exact (bias_ordered hp hX ht hm hld).byte e f a b l hcon ha hb h hE
    · rcases hw with rfl | rfl
      · exact mid_pair hp hX hld hs hmid hne he hf ha hb hMe hMf
      · exact (mid_pair hp hX hld hs hmid (Ne.symm hne) hf he hb ha hMf hMe).symm

/-- **Memory is ordered**, given the orders of the protocols and of the output writes. -/
theorem mem_ordered (hld : LoadOrders L X) (hs : StagingOrders L X) (hS : SharedOrders L X)
    (hO : OutOrdered p L X) : ByteOrdered L X fun _ => True := by
  intro e f a b l hcon ha hb _ hE
  obtain ⟨-, we, wf, he, hf, hw, -⟩ := id hcon
  have hsp : l.space = .shared ∨ l.space = .local ∨ l.space = .global := by
    rcases hw with rfl | rfl
    · rw [ha.1]; exact hm.wr_space he
    · rw [hb.1]; exact hm.wr_space hf
  rcases hsp with h | h | h
  · exact shared_ordered hp hX ht hm hld hs hS e f a b l hcon ha hb h hE
  · exact (local_ordered hX ht hm).byte e f a b l hcon ha hb h hE
  · exact global_ordered hm hO e f a b l hcon ha hb h hE

end

/-- **The protocol orders the data-race and mixed-size classes need**: the load rings' and the
staging buffers' hand-offs, the allocation and statistics words, and the output writes. -/
structure Orders (p : Params) (L : Launch) (X : Execution) : Prop where
  load : LoadOrders L X
  staging : StagingOrders L X
  shared : SharedOrders L X
  out : OutOrdered p L X

/-- **ERR-DATA-RACE.** -/
theorem noRace (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (_hl : LocalSafety L m X) (hm : MemFacts p L X)
    (ho : Orders p L X) : ¬ Race L X :=
  (mem_ordered hp hX ht hm ho.load ho.staging ho.shared ho.out).no_race

/-- **ERR-MIXED-SIZE.** -/
theorem noMixed (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (_hl : LocalSafety L m X) (hm : MemFacts p L X)
    (ho : Orders p L X) : ¬ Mixed L X :=
  (mem_ordered hp hX ht hm ho.load ho.staging ho.shared ho.out).no_mixed

end
end PTX.Kernels.TmlFa4Fwd.Proof.Protocol
