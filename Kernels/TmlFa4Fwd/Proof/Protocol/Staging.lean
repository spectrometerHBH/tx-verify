-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.KvOrder
public import Core.Memory.CommitOperandOrder

public section

/-! # The staging buffers against the Q stages, the K/V ring and the MMA operands

Staging stage 0 overlaps both Q stages and staging stage 1 the first two K/V slots. A correction
lane's final O stores (`FstAt`) write a stage once, after its O-full poll, which observes the
completion of every MMA of the CTA (`StagingOrders.fst_observes`): so every operand read of a byte
is before the store (`mma_fst`). Two final stores of one byte are of one lane (`fst_fst`). The
copies into the overlapped bytes are before the stores, and the stores before the tensor stores'
reads (`StagingOrders`, the O-full and ready hand-offs of WP7). Every pair of accesses of the
middle bytes `[sb + 3072, sb + 166912)` is ordered (`mid_pair`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface AsyncCopy

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The orders of the staging buffers at a byte** (WP7: the O-full hand-off of
`Protocol/RingsTmem.lean`, the ready hand-off of `Protocol/RingsOut.lean`, through the MMA's
K/V-full and Q-full hand-offs). -/
structure StagingOrders (L : Launch) (X : Execution) : Prop where
  /-- Before each final O store, the lane's O-full poll observes the completion of every MMA of
  its CTA. -/
  fst_observes : ∀ {h i pc a bs} {st : Fin 2}, h < L.threads → IsCorr L h →
    At X h i ⟨pc, .wr a bs⟩ → FstAt L h st a → ∃ j, po X (h, j) (h, i) ∧
      ∀ {g k d s acc mask}, X.MmaIssue (g, k) d s acc mask → cta L g = cta L h →
        ∃ ws, AsyncObserved X (g, k) .mmaDone (h, j) true ws ∧ ScopesMeet L .cluster g ws h
  /-- A row copy of a byte is before every final O store of it. -/
  kv_copy_fst : ∀ {y jc pc sp h i pc' a bs l} {st : Fin 2}, IsLd L y →
    At X y jc ⟨pc, .copy sp⟩ → sp.dst.Covers l → IsCorr L h → At X h i ⟨pc', .wr a bs⟩ →
    FstAt L h st a → a.Covers l →
    ByteCausality L X l (.async (y, jc) (.write .copy)) (.thread (h, i))
  /-- A Q copy's byte is before every final O store of it. -/
  q_copy_fst : ∀ {g k pc al sp x y z h i pc' a bs l} {st st' : Fin 2},
    At X g k ⟨pc, .tensorIssue al sp⟩ → TensorCopy.writeLoc sp x y z = some l →
    sp.mbar = (Mb.qFull st').loc L (cta L g) → IsCorr L h → At X h i ⟨pc', .wr a bs⟩ →
    FstAt L h st a → a.Covers l →
    ByteCausality L X l (.async (g, k) (.write (.load x y z))) (.thread (h, i))
  /-- A final O store of a byte is before every tensor-store read of it (the ready hand-off). -/
  fst_store : ∀ {h i pc a bs g k pc' al sp x y z l} {st : Fin 2}, IsCorr L h →
    At X h i ⟨pc, .wr a bs⟩ → FstAt L h st a → a.Covers l → IsEpi L g →
    At X g k ⟨pc', .tensorStore al sp⟩ → TensorStore.readLoc sp x y z = some l →
    modelCausality L X l (.thread (h, i)) (.async (g, k) (.read (.store x y z)))
  /-- A row copy of a byte is before every tensor-store read of it. -/
  kv_copy_store : ∀ {y jc pc sp g k pc' al sp' x y' z l}, IsLd L y →
    At X y jc ⟨pc, .copy sp⟩ → sp.dst.Covers l → IsEpi L g →
    At X g k ⟨pc', .tensorStore al sp'⟩ → TensorStore.readLoc sp' x y' z = some l →
    modelCausality L X l (.async (y, jc) (.write .copy)) (.async (g, k) (.read (.store x y' z)))
  /-- A Q copy's byte is before every tensor-store read of it. -/
  q_copy_store : ∀ {g k pc al sp x y z g' k' pc' al' sp' x' y' z' l} {st : Fin 2},
    At X g k ⟨pc, .tensorIssue al sp⟩ → TensorCopy.writeLoc sp x y z = some l →
    sp.mbar = (Mb.qFull st).loc L (cta L g) → IsEpi L g' →
    At X g' k' ⟨pc', .tensorStore al' sp'⟩ → TensorStore.readLoc sp' x' y' z' = some l →
    modelCausality L X l (.async (g, k) (.write (.load x y z)))
      (.async (g', k') (.read (.store x' y' z')))

/-- A thread write's access record. -/
theorem ev_acc {g k pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) : (X.get (g, k)).bind Event.acc = some a := by
  rw [he]
  rfl

/-- Two accesses of one lane that overlap at a byte are in base causality order. -/
theorem lane_order {g i j : Nat} {a b : Acc} {e f : Event} {l : Loc}
    (he : X.get (g, i) = some e) (hf : X.get (g, j) = some f) (hea : e.acc = some a)
    (hfb : f.acc = some b) (ha : a.Covers l) (hb : b.Covers l) (hne : i ≠ j) :
    baseCausality L X (g, i) (g, j) ∨ baseCausality L X (g, j) (g, i) := by
  have hia : (X.get (g, i)).bind Event.acc = some a := by rw [he]; exact hea
  have hjb : (X.get (g, j)).bind Event.acc = some b := by rw [hf]; exact hfb
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact .inl (.single (.inl ⟨rfl, h, len_of_get hf,
      fun hs => hs.not_overlap rfl h hia hjb ⟨l, ha, hb⟩⟩))
  · exact .inr (.single (.inl ⟨rfl, h, len_of_get he,
      fun hs => hs.not_overlap rfl h hjb hia ⟨l, hb, ha⟩⟩))

section
variable (hp : Pre p L m)
include hp

/-- **Two final stores of one byte** are of one lane. -/
theorem fst_lane {h h' : Nat} {st st' : Fin 2} {a a' : Acc} {l : Loc} (hw : IsCorr L h)
    (hw' : IsCorr L h') (hf : FstAt L h st a) (hf' : FstAt L h' st' a')
    (hc : a.Covers l) (hc' : a'.Covers l) : h = h' := by
  obtain ⟨hz, q, hq, w, hw4, hloc⟩ := hf
  obtain ⟨hz', q', hq', w', hw4', hloc'⟩ := hf'
  have hb := hp.block
  have hst := st.isLt
  have hst' := st'.isLt
  obtain ⟨-, c2, c3, c4⟩ := hc
  obtain ⟨-, d2, d3, d4⟩ := hc'
  rw [hz] at c4
  rw [hz'] at d4
  rw [hloc] at c2 c3 c4
  rw [hloc'] at d2 d3 d4
  have hth : L.threads = L.grid * L.block := rfl
  simp only [IsCorr, warp, row, cta, hb] at c2 c3 c4 d2 d3 d4 hw hw'
  have e1 : h = h / 512 * 512 + h % 512 := (Nat.div_add_mod' h 512).symm
  have e2 : h' = h' / 512 * 512 + h' % 512 := (Nat.div_add_mod' h' 512).symm
  omega

end

section
variable (hX : Consistent L kernel Assumptions.all m X) (hs : StagingOrders L X)
include hX hs

/-- **An operand read of a byte is before every final store of it.** -/
theorem mma_fst {h i pc : Nat} {st : Fin 2} {a : Acc} {bs : List Byte} (hw : IsCorr L h)
    (he : X.get (h, i) = some ⟨pc, .wr a bs⟩) (hf : FstAt L h st a) {l : Loc}
    (hl : l.space = .shared) (hc : a.Covers l) {g k : Nat} {isB : Bool} {idx : Nat}
    (hm : ∃ d s acc mask, X.MmaIssue (g, k) d s acc mask) (hcta : cta L g = cta L h)
    (hr : AsyncCovers X (g, k) (.mmaRead isB idx) l) :
    modelCausality L X l (.async (g, k) (.mmaRead isB idx)) (.thread (h, i)) := by
  obtain ⟨d, s, acc, mask, hmi⟩ := hm
  obtain ⟨j, hpo, hall⟩ := hs.fst_observes (Frame.lt_of_get hX he) hw he hf
  obtain ⟨ws, hob, hsc⟩ := hall hmi hcta
  exact ⟨hr, (h, j), .inr ⟨ws, hob, hsc⟩, .inr ⟨hl, .inr ⟨rfl, hpo.2.1, _, _, _, _, hmi⟩,
    .single (.inl hpo), a, bs, ⟨pc, he⟩, hc⟩⟩

end

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (hld : LoadOrders L X) (hs : StagingOrders L X)
include hp hX hld hs

/-- **A write and an access of one byte of the middle region are ordered.** -/
theorem mid_pair {e f : Ref} {a b : Acc} {wf : Bool} {l : Loc} (hl : InMid L l)
    (hne : e ≠ f) (he : X.Intent e a true) (hf : X.Intent f b wf) (ha : a.Covers l)
    (hb : b.Covers l) (hE : MidAcc L X l e a true) (hF : MidAcc L X l f b wf) :
    ByteCausality L X l e f ∨ ByteCausality L X l f e := by
  obtain ⟨hsp, hl1, hl2⟩ := hl
  cases hE with
  | @fst h i pc a bs hw st hfs hge hcta =>
    cases hF with
    | @fst h' i' pc' a' bs' hw' st' hfs' hge' _ =>
      obtain rfl := fst_lane hp hw hw' hfs hfs' ha hb
      have hii : i ≠ i' := fun h => hne (by rw [h])
      exact (lane_order hge hge' rfl rfl ha hb hii).imp
        (fun h => .direct (.of_base L h)) (fun h => .direct (.of_base L h))
    | row hw' hcp hc' _ =>
      exact .inr (hs.kv_copy_fst hw' hcp hb hw hge hfs ha)
    | tma _ hce hz hwl st' hmb _ =>
      obtain rfl := loc_of_one hz hb
      exact .inr (hs.q_copy_fst hce hwl hmb hw hge hfs ha)
    | @mmaA g k idx _ st' u j hst hqk _ hq =>
      obtain ⟨pcq, da, db, hq'⟩ := hqk.issue
      have hc' := (contains_bounds (by nofun) hq).2.1
      exact .inr (.direct (mma_fst hX hs hw hge hfs hsp ha ⟨_, _, _, _, pcq, hq'⟩
        (hc'.symm.trans hcta) ⟨_, _, hf, hb⟩))
    | mmaB _ hmi _ t hq =>
      have hc' := (contains_bounds (by nofun) hq).2.1
      exact .inr (.direct (mma_fst hX hs hw hge hfs hsp ha hmi (hc'.symm.trans hcta)
        ⟨_, _, hf, hb⟩))
    | st hw' hst hz hr _ _ =>
      obtain rfl := loc_of_one hz hb
      exact .inl (.direct (hs.fst_store hw hge hfs ha hw' hst hr))
  | row hw hcp hcta hlo =>
    cases hF with
    | fst hw' st hfs hge _ =>
      exact .inl (hs.kv_copy_fst hw hcp ha hw' hge hfs hb)
    | row hw' hcp' _ _ =>
      exact (hld.row_row hw hw' hcp hcp' ha hb (fun h => hne (by rw [h]))).imp .direct .direct
    | tma _ _ _ _ _ _ hq =>
      have := (contains_bounds (by nofun) hq).2.2.2
      simp only [Sh.base, Sh.size] at this
      omega
    | @mmaA _ _ _ _ st _ _ hst _ _ hq =>
      have := (contains_bounds (by nofun) hq).2.2.2
      simp only [Sh.base, Sh.size] at this
      omega
    | @mmaB g k _ _ hw' _ _ _ _ =>
      exact (hld.row_mma hw hcp ha hw' ⟨_, _, hf, hb⟩).imp .direct .direct
    | st hw' hst hz hr _ _ =>
      obtain rfl := loc_of_one hz hb
      exact .inl (.direct (hs.kv_copy_store hw hcp ha hw' hst hr))
  | tma hw hce hz hwl st hmb hq =>
    obtain rfl := loc_of_one hz ha
    obtain ⟨-, -, hq1, hq2⟩ := contains_bounds (by nofun) hq
    simp only [Sh.base, Sh.size] at hq1 hq2
    have := st.isLt
    cases hF with
    | fst hw' st' hfs hge _ => exact .inl (hs.q_copy_fst hce hwl hmb hw' hge hfs hb)
    | row _ _ _ hlo => omega
    | tma _ hce' hz' hwl' st' hmb' _ =>
      rw [loc_of_one hz' hb] at hwl'
      exact (hne (hld.q_unique hce hce' hwl hwl' hmb hmb')).elim
    | @mmaA gm km idx _ st' u j hst hqk _ hq' =>
      obtain ⟨-, hc', hb1, hb2⟩ := contains_bounds (by nofun) hq'
      simp only [Sh.base, Sh.size] at hb1 hb2
      obtain rfl : st = ⟨st', hst⟩ := by
        ext
        simp only
        omega
      exact .inl (.direct (hld.q_read hce hwl hmb hqk ⟨_, _, hf, hb⟩ hc'))
    | mmaB _ _ _ t hq' =>
      obtain ⟨-, -, hb1, -⟩ := contains_bounds (by nofun) hq'
      have := t.isLt
      simp only [Sh.base] at hb1
      omega
    | st hw' hst hz' hr _ _ =>
      rw [loc_of_one hz' hb] at hr
      exact .inl (.direct (hs.q_copy_store hce hwl hmb hw' hst hr))

end

end
end PTX.Kernels.TmlFa4Fwd.Proof.Protocol
