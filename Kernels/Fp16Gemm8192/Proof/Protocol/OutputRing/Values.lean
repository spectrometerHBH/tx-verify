-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Lemmas.Hw.Async.ReadReuse
public import Lemmas.Hw.Step.StoreDone
public import Lemmas.Hw.TensorStore.TensorStoreCompleteConsistentWriteBytes
import Kernels.Fp16Gemm8192.Proof.Protocol.Core
import Kernels.Fp16Gemm8192.Proof.Protocol.OutputRing.Order
import Kernels.Fp16Gemm8192.Proof.Safety.Sync

public section

/-! # The output ring orders its staging bytes -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace OutputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A staging store covering a byte: its slice, element and the byte's place. -/
theorem store_info (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g s pc : Nat}
    {a : Acc} {bs : List Byte} {c : Consumer.D} (hge : X.get (g, s) = some ⟨pc, .wr a bs⟩)
    (hσ : Frame.stateAt (code L) X g s = some (some (.inr (.cons c)))) {l : Loc} (hl : a.Covers l) :
    ∃ (k : Fin 8) (i el : Fin 4), c.site = .store k i el ∧
      Consumer.outBars L g ((X.tr g).take s) % 16 = 2 * k.val + 1 ∧
      l.cta = g / L.block ∧ Consumer.tidOf L g < 256 ∧
      L.sharedBase + Consumer.stagingOff (Consumer.tidOf L g) (k.val % 2) i el ≤ l.addr ∧
      l.addr < L.sharedBase + Consumer.stagingOff (Consumer.tidOf L g) (k.val % 2) i el + 4 := by
  have hgt : g < L.threads := Frame.lt_of_get hX hge
  obtain ⟨hrel, hst, -, -, -, -⟩ := ht.cons_out hgt hge hσ
  obtain ⟨k, i, el, hs, hloc, hsize⟩ := hst a bs rfl
  have hrw := ht.role_warp hgt (idx_le hge) hσ
  simp only [roleWarp] at hrw
  obtain ⟨-, hlc, hlo, hhi⟩ := hl
  rw [hloc] at hlc hlo hhi
  rw [hsize] at hhi
  have h1 := hrel.1
  simp only [Consumer.D.outPhase, hs] at h1
  have hk := k.isLt
  exact ⟨k, i, el, hs, by omega, hlc, by simp only [Consumer.tidOf] at hrw ⊢; omega, hlo, hhi⟩

/-- A TMA store read covering a byte: its slice, and the byte's place in its staging buffer. -/
theorem tma_info (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {h i : Nat}
    {x y kk : Nat} {b : Acc} {wf : Bool} {c : Consumer.D}
    (hσ : Frame.stateAt (code L) X h i = some (some (.inr (.cons c))))
    (hif : X.Intent (.async (h, i) (.read (.store x y kk))) b wf) {l : Loc} (hl : b.Covers l) :
    wf = false ∧ ∃ eh ma sp, ∃ st : Fin 8, X.get (h, i) = some eh ∧ eh.kind = .tensorStore ma sp ∧
      c.site = .tma st ∧
      Consumer.outBars L h ((X.tr h).take i) % 16 = (2 * st.val + 2) % 16 ∧
      2 * commits ((X.tr h).take i) + 2 = Consumer.outBars L h ((X.tr h).take i) ∧
      l.cta = h / L.block ∧ Consumer.tidOf L h < 256 ∧
      L.sharedBase + Consumer.stagingBase (Consumer.tidOf L h) (st.val % 2) ≤ l.addr ∧
      l.addr < L.sharedBase + Consumer.stagingBase (Consumer.tidOf L h) (st.val % 2) + 8192 ∧
      ∃ pcf, 0 < i ∧
        X.get (h, i - 1) = some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩ := by
  obtain ⟨hwf, sp, ma, ⟨pci, hge⟩, hrl, hsz⟩ := hif
  refine ⟨hwf, ⟨pci, .tensorStore ma sp⟩, ma, sp, ?_⟩
  have hht : h < L.threads := Frame.lt_of_get hX hge
  obtain ⟨hrel, -, htma, -, -, -⟩ := ht.cons_out hht hge hσ
  obtain ⟨st, hs, hfp, pcf, hpos, hfen⟩ := htma ma sp rfl
  have hrw := ht.role_warp hht (idx_le hge) hσ
  simp only [roleWarp] at hrw
  obtain ⟨hsp, hct, hlo, hhi⟩ := hfp x y kk b.loc hrl
  obtain ⟨-, hlc, hl1, hl2⟩ := hl
  rw [hsz] at hl2
  have h1 := hrel.1
  have h2 := hrel.2
  simp only [Consumer.D.outPhase, Consumer.D.outLag, hs] at h1 h2
  refine ⟨st, hge, rfl, hs, h1, h2, by rw [hlc, hct], by simp only [Consumer.tidOf] at hrw ⊢; omega,
    by omega, by omega, pcf, hpos, hfen⟩

/-- A byte in two staging buffers is in one: same group, same slice parity. -/
theorem buffer_eq {sb t t' b b' a : Nat} (hb : b < 2) (hb' : b' < 2)
    (h1 : sb + Consumer.stagingBase t b ≤ a) (h2 : a < sb + Consumer.stagingBase t b + 8192)
    (h3 : sb + Consumer.stagingBase t' b' ≤ a) (h4 : a < sb + Consumer.stagingBase t' b' + 8192) :
    b = b' ∧ t / 32 / 4 = t' / 32 / 4 := by
  simp only [Consumer.stagingBase] at h1 h2 h3 h4
  omega

/-- A staging store and a TMA store read of the same byte are ordered. -/
theorem store_tma_vis (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hagree : AllResponsesAgree L X)
    {g s pc : Nat} {a : Acc} {bs : List Byte}
    {c : Consumer.D} (hge : X.get (g, s) = some ⟨pc, .wr a bs⟩)
    (hσ : Frame.stateAt (code L) X g s = some (some (.inr (.cons c)))) {l : Loc} (hca : a.Covers l)
    {h i x y kk : Nat} {b : Acc} {wf : Bool} {c' : Consumer.D}
    (hσ' : Frame.stateAt (code L) X h i = some (some (.inr (.cons c'))))
    (hif : X.Intent (.async (h, i) (.read (.store x y kk))) b wf) (hcb : b.Covers l)
    (hsl : l.space = .shared) :
    modelCausality L X l (.thread (g, s)) (.async (h, i) (.read (.store x y kk))) ∨
      modelCausality L X l (.async (h, i) (.read (.store x y kk))) (.thread (g, s)) := by
  obtain ⟨k, i0, el, hs, hob, hcta, htid, hlo, hhi⟩ := store_info hX ht hge hσ hca
  obtain ⟨-, eh, ma, sp, st, hgeh, hkh, hsh, hobh, hcom, hcta', htid', hlo', hhi', pcf, hpos,
    hfen⟩ := tma_info hX ht hσ' hif hcb
  obtain ⟨hb1, hb2⟩ := stagingOff_bounds (t := Consumer.tidOf L g) (b := k.val % 2) i0.isLt el.isLt
  obtain ⟨hpar, hgq⟩ := buffer_eq (sb := L.sharedBase) (t := Consumer.tidOf L g)
    (b := k.val % 2) (t' := Consumer.tidOf L h) (b' := st.val % 2) (a := l.addr)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega) (by omega) hlo' hhi'
  have hgrp : Consumer.outId L g = Consumer.outId L h := by
    simp only [Consumer.outId]; omega
  have hct : g / L.block = h / L.block := hcta.symm.trans hcta'
  have hht : h < L.threads := Frame.lt_of_get hX hgeh
  have hil : i < (X.tr h).length := (List.getElem?_eq_some_iff.mp hgeh).1
  have hk := k.isLt
  have hst := st.isLt
  have hcov : AsyncCovers X (h, i) (.read (.store x y kk)) l := ⟨b, wf, hif, hcb⟩
  rcases Nat.lt_or_ge (Consumer.outBars L g ((X.tr g).take s))
      (Consumer.outBars L h ((X.tr h).take i)) with hlt | hge'
  · left
    refine ⟨hcov, .inl ⟨(h, i - 1), some (.shared .cta), none, ⟨pcf, hfen⟩, hht,
      ⟨hsl, by rw [hcta']⟩, ⟨hht, hht, rfl⟩,
      store_before_fence hpre hX ht hagree hge hσ rfl hgeh hσ' hkh hct hgrp hlt, ?_⟩⟩
    exact .single (.inl (po_of_source_not_access rfl (by omega) hil (by simp [hfen, Event.acc])))
  · right
    have h3 : Consumer.outBars L h ((X.tr h).take i) + 3 ≤
        Consumer.outBars L g ((X.tr g).take s) := by omega
    obtain ⟨w, hpres, hbw, hhb⟩ := tma_before_store hpre hX ht hagree hge hσ rfl hgeh hσ' hkh hct
      hgrp h3
    refine ⟨hcov, w, .inl ⟨.bulk .read, rfl, hbw, fun q hq => ?_⟩, .inl hhb⟩
    simp only [GroupWaitStages, hgeh, Option.map_some, hkh, List.mem_singleton] at hq
    subst hq
    exact hpres

/-- **The output ring.** Two conflicting accesses of a staging byte are ordered at it. -/
theorem stagingOrdered (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hagree : AllResponsesAgree L X)
    (hacc : StagingAccessors L X) :
    StagingOrdered L X := by
  intro e f a b l hcon hca hcb hst
  obtain ⟨hne, we, wf, hie, hif, hw, -⟩ := hcon
  rcases hacc e a we l hie hca hst with
    ⟨⟨g, s⟩, pc, bs, c, rfl, hge, hσ⟩ | ⟨⟨h, i⟩, x, y, kk, c, rfl, hσ⟩ <;>
  rcases hacc f b wf l hif hcb hst with
    ⟨⟨g', s'⟩, pc', bs', c', rfl, hge', hσ'⟩ | ⟨⟨h', i'⟩, x', y', kk', c', rfl, hσ'⟩
  · -- two staging stores
    obtain ⟨k, i0, el, hs, hob, hcta, htid, hlo, hhi⟩ := store_info hX ht hge hσ hca
    obtain ⟨k', i0', el', hs', hob', hcta', htid', hlo', hhi'⟩ := store_info hX ht hge' hσ' hcb
    obtain ⟨hb1, hb2⟩ := stagingOff_bounds (t := Consumer.tidOf L g) (b := k.val % 2)
      i0.isLt el.isLt
    obtain ⟨hb1', hb2'⟩ := stagingOff_bounds (t := Consumer.tidOf L g') (b := k'.val % 2)
      i0'.isLt el'.isLt
    obtain ⟨hpar, hgq⟩ := buffer_eq (sb := L.sharedBase) (t := Consumer.tidOf L g)
      (b := k.val % 2) (t' := Consumer.tidOf L g') (b' := k'.val % 2) (a := l.addr)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega) (by omega) (by omega)
      (by omega)
    have hgrp : Consumer.outId L g = Consumer.outId L g' := by
      simp only [Consumer.outId]; omega
    have hct : g / L.block = g' / L.block := hcta.symm.trans hcta'
    rcases Nat.lt_trichotomy (Consumer.outBars L g ((X.tr g).take s))
        (Consumer.outBars L g' ((X.tr g').take s')) with hlt | heq | hgt
    · exact .inl (.inl (store_before_store hpre hX ht hagree hge hσ rfl hge' hct hgrp hlt))
    · -- the same slice: the same element, so the same thread
      have hkk : k = k' := by
        have := k.isLt
        have := k'.isLt
        apply Fin.ext
        omega
      subst hkk
      have hal := hpre.sharedAlignment
      have hs8 : Consumer.stage (Consumer.tidOf L g) i0 % 8 = 0 := by
        simp only [Consumer.stage]; omega
      have hs8' : Consumer.stage (Consumer.tidOf L g') i0' % 8 = 0 := by
        simp only [Consumer.stage]; omega
      have hoff : Consumer.stagingOff (Consumer.tidOf L g) (k.val % 2) i0 el =
          Consumer.stagingOff (Consumer.tidOf L g') (k.val % 2) i0' el' := by
        simp only [Consumer.stagingOff] at hlo hhi hlo' hhi' ⊢
        omega
      obtain ⟨htt, -, -, -⟩ := stagingOff_inj hgq i0.isLt i0'.isLt el.isLt el'.isLt hoff
      have hgg : g = g' := by
        simp only [Consumer.tidOf] at htt
        have := Nat.div_add_mod g L.block
        have := Nat.div_add_mod g' L.block
        rw [hct] at *
        omega
      subst hgg
      have hss : s ≠ s' := fun h => hne (by rw [h])
      have hl1 : s < (X.tr g).length := (List.getElem?_eq_some_iff.mp hge).1
      have hl2 : s' < (X.tr g).length := (List.getElem?_eq_some_iff.mp hge').1
      rcases Nat.lt_or_gt_of_ne hss with h1 | h1
      · exact .inl (.inl (.single (.inl (po_of_overlap (Or.inr (.inl ⟨_, ⟨_, hge⟩, rfl⟩))
          (Or.inr (.inl ⟨_, ⟨_, hge'⟩, rfl⟩)) rfl h1 ⟨l, hca, hcb⟩))))
      · exact .inr (.inl (.single (.inl (po_of_overlap (Or.inr (.inl ⟨_, ⟨_, hge'⟩, rfl⟩))
          (Or.inr (.inl ⟨_, ⟨_, hge⟩, rfl⟩)) rfl h1 ⟨l, hcb, hca⟩))))
    · exact .inr (.inl
        (store_before_store hpre hX ht hagree hge' hσ' rfl hge hct.symm hgrp.symm hgt))
  · exact store_tma_vis hpre hX ht hagree hge hσ hca hσ' hif hcb hst.1
  · exact (store_tma_vis hpre hX ht hagree hge' hσ' hcb hσ hie hca hst.1).symm
  · -- two TMA store reads do not conflict
    exfalso
    obtain ⟨h1, -⟩ := hie
    obtain ⟨h2, -⟩ := hif
    subst h1 h2
    rcases hw with h | h <;> cases h
end OutputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The sources of an output tensor store -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace OutputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A staging store of an earlier output barrier count is visible to a TMA store's read of a byte
it covers. -/
theorem store_vis_of_lt (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hagree : AllResponsesAgree L X)
    {g s pc : Nat} {a : Acc} {bs : List Byte}
    {c : Consumer.D} (hge : X.get (g, s) = some ⟨pc, .wr a bs⟩)
    (hσ : Frame.stateAt (code L) X g s = some (some (.inr (.cons c)))) {l : Loc} (hca : a.Covers l)
    {h i x y kk : Nat} {b : Acc} {wf : Bool} {c' : Consumer.D}
    (hσ' : Frame.stateAt (code L) X h i = some (some (.inr (.cons c'))))
    (hif : X.Intent (.async (h, i) (.read (.store x y kk))) b wf) (hcb : b.Covers l)
    (hsl : l.space = .shared)
    (hlt : Consumer.outBars L g ((X.tr g).take s) < Consumer.outBars L h ((X.tr h).take i)) :
    modelCausality L X l (.thread (g, s)) (.async (h, i) (.read (.store x y kk))) := by
  obtain ⟨k, i0, el, hs, hob, hcta, htid, hlo, hhi⟩ := store_info hX ht hge hσ hca
  obtain ⟨-, eh, ma, sp, st, hgeh, hkh, hsh, hobh, hcom, hcta', htid', hlo', hhi', pcf, hpos,
    hfen⟩ := tma_info hX ht hσ' hif hcb
  obtain ⟨hb1, hb2⟩ := stagingOff_bounds (t := Consumer.tidOf L g) (b := k.val % 2) i0.isLt el.isLt
  obtain ⟨hpar, hgq⟩ := buffer_eq (sb := L.sharedBase) (t := Consumer.tidOf L g)
    (b := k.val % 2) (t' := Consumer.tidOf L h) (b' := st.val % 2) (a := l.addr)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega) (by omega) hlo' hhi'
  have hgrp : Consumer.outId L g = Consumer.outId L h := by
    simp only [Consumer.outId]; omega
  have hct : g / L.block = h / L.block := hcta.symm.trans hcta'
  have hht : h < L.threads := Frame.lt_of_get hX hgeh
  have hil : i < (X.tr h).length := (List.getElem?_eq_some_iff.mp hgeh).1
  have hcov : AsyncCovers X (h, i) (.read (.store x y kk)) l := ⟨b, wf, hif, hcb⟩
  refine ⟨hcov, .inl ⟨(h, i - 1), some (.shared .cta), none, ⟨pcf, hfen⟩, hht,
    ⟨hsl, by rw [hcta']⟩, ⟨hht, hht, rfl⟩,
    store_before_fence hpre hX ht hagree hge hσ rfl hgeh hσ' hkh hct hgrp hlt, ?_⟩⟩
  exact .single (.inl (po_of_source_not_access rfl (by omega) hil (by simp [hfen, Event.acc])))

/-- The four events of a prefix: two consecutive events split a longer prefix. -/
theorem take_two {es : List Event} {n : Nat} {e1 e2 : Event} (h1 : es[n]? = some e1)
    (h2 : es[n + 1]? = some e2) : es.take (n + 2) = es.take n ++ [e1, e2] := by
  rw [show n + 2 = (n + 1) + 1 by omega, List.take_add_one, List.take_add_one, h2, h1]
  simp

/-- The specification of a slice's TMA store: the output map's tile from a shared base. -/
@[expose] def outSpec (b0 : Nat) (cls : TensorDescriptor.AllocationClass) (origin : Fin 2 → Int)
    (cta base : Nat) : TensorStore.Spec :=
  ⟨⟨1, Fp16Gemm8192.mapD b0 cls, origin, ⟨.shared, cta, base⟩, none⟩, none⟩

theorem outSpec_col {b0 cls origin cta base}
    (slot : TensorTransfer.Slot (outSpec b0 cls origin cta base).descriptor) :
    slot.1.val < 32 := by
  simp [outSpec, Fp16Gemm8192.mapD, encodeTiled, TensorTile.count, TensorTile.step]

theorem outSpec_row {b0 cls origin cta base}
    (slot : TensorTransfer.Slot (outSpec b0 cls origin cta base).descriptor) :
    slot.2.1.val < 128 := by
  simp [outSpec, Fp16Gemm8192.mapD, encodeTiled, TensorTile.rows, TensorTile.rowsOf,
    TensorTile.count, TensorTile.step]

theorem outSpec_byte {b0 cls origin cta base}
    (slot : TensorTransfer.Slot (outSpec b0 cls origin cta base).descriptor) :
    slot.2.2.val < 2 := slot.2.2.isLt

/-- A slot's source read of the output map's store is its shared source byte. -/
theorem outSpec_readLoc {b0 cls origin cta base}
    (slot : TensorTransfer.Slot (outSpec b0 cls origin cta base).descriptor) :
    TensorStore.readLoc (outSpec b0 cls origin cta base) slot.1.val slot.2.1.val slot.2.2.val =
      some ((outSpec b0 cls origin cta base).sharedLoc slot) := by
  have hslotAt : TensorTransfer.slotAt (outSpec b0 cls origin cta base).descriptor slot.1.val
      slot.2.1.val slot.2.2.val = some slot := by
    simp only [TensorTransfer.slotAt, dite_eq_left slot.1.isLt, dite_eq_left slot.2.1.isLt,
      dite_eq_left slot.2.2.isLt]
  simp only [TensorStore.readLoc, hslotAt, Option.map_some]

/-- The shared source byte of a slot of the output map's store. -/
theorem outSpec_sharedLoc {b0 cls origin cta base}
    (slot : TensorTransfer.Slot (outSpec b0 cls origin cta base).descriptor) :
    (outSpec b0 cls origin cta base).sharedLoc slot =
      ⟨.shared, cta, base + TensorSwizzle.offset .b64 base
        (64 * slot.2.1.val + 2 * slot.1.val + slot.2.2.val)⟩ :=
  Option.some.inj ((outSpec_readLoc slot).symm.trans
    (output_readLoc (outSpec_col slot) (outSpec_row slot) (outSpec_byte slot)))

/-- A write whose bytes are as many as its footprint defines every byte it covers. -/
theorem wbyte_defined {a : Acc} {bs : List Byte} {loc : Loc} (hlen : bs.length = a.size)
    (hcov : a.Covers loc) : ∃ value, wbyte a bs loc = some value := by
  have hr : loc.addr - a.loc.addr < bs.length := by
    unfold Acc.Covers Loc.InRange at hcov
    omega
  exact ⟨bs[loc.addr - a.loc.addr], List.getElem?_eq_getElem hr⟩

/-- **The sources of an output tensor store.** Every byte a TMA store of a slice reads has a visible
source write, and every visible write of such a byte has a defined byte. -/
theorem output_sources (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hagree : AllResponsesAgree L X)
    (hacc : StagingAccessors L X)
    (hub : ∀ g j pc f, X.get (g, j) ≠ some ⟨pc, .ub f⟩) {i : EvId} {a : Nat}
    {spec : TensorStore.Spec} (hi : X.TensorStoreIssue i a spec) :
    Step.StoreDone.VisibleReadSources L X i spec := by
  obtain ⟨pc, hge⟩ := hi
  obtain ⟨h, ti⟩ := i
  have hht : h < L.threads := Frame.lt_of_get hX hge
  obtain ⟨d, hσd⟩ := Frame.event_state ht.sound hX ht.tracked hge nofun
  obtain ⟨c, st, rfl, hsite, -, b0, cls, origin, hspec⟩ := ht.cons_tma hht hge hσd
  have hspec' : spec = outSpec b0 cls origin (h / L.block)
      (L.sharedBase + Consumer.stagingBase (Consumer.tidOf L h) (st.val % 2)) := hspec
  subst hspec'
  set cta := h / L.block with hcta
  have hk : ti < (X.tr h).length := (List.getElem?_eq_some_iff.mp hge).1
  obtain ⟨h2, ⟨pcb, hbar⟩, ⟨pcf, hfen⟩⟩ := ht.cons_tma_prev hht hk hσd hsite
  have hrw := ht.role_warp hht (idx_le hge) hσd
  simp only [roleWarp] at hrw
  have hblock := hpre.block
  have hal := hpre.sharedAlignment
  set grp := Consumer.tidOf L h / 32 / 4 with hgrpdef
  have hq2 : grp < 2 := by simp only [hgrpdef, Consumer.tidOf]; omega
  have hcg : cta < L.grid := by
    have : h < L.grid * L.block := hht
    rw [hcta, Nat.div_lt_iff_lt_mul (by omega)]
    exact this
  intro slot loc hdest
  have hcol := outSpec_col slot
  have hrow := outSpec_row slot
  have hbyte := outSpec_byte slot
  have hloc := outSpec_sharedLoc slot
  set x := slot.1.val with hxdef
  set y := slot.2.1.val with hydef
  set bb := slot.2.2.val with hbbdef
  have hphase : (L.sharedBase + Consumer.stagingBase (Consumer.tidOf L h) (st.val % 2)) / 128 % 4 =
      0 := by
    simp only [Consumer.stagingBase]; omega
  have hv := source_in_store (sb := L.sharedBase) (T := Consumer.tidOf L h) (par := st.val % 2)
    (t' := 128 * grp + y) (x := x) (y := y) (b := bb) hphase hcol hrow hbyte rfl
  have hb1 := stagingOff_bounds (t := 128 * grp + y) (b := st.val % 2) (i := x / 8)
    (el := x / 2 % 4) (by omega) (by omega)
  -- the byte is staging memory
  have hstaging : IsStaging L ((outSpec b0 cls origin cta
      (L.sharedBase + Consumer.stagingBase (Consumer.tidOf L h) (st.val % 2))).sharedLoc slot) := by
    rw [hloc]
    refine ⟨rfl, ?_, ?_⟩ <;>
    · simp only [Consumer.stagingBase, Consumer.stagingOff, Consumer.stage] at hv hb1 ⊢
      omega
  have hex1 : ∃ w a' bs, X.MemWrites w a' bs ∧
      a'.Covers ((outSpec b0 cls origin cta
        (L.sharedBase + Consumer.stagingBase (Consumer.tidOf L h) (st.val % 2))).sharedLoc slot) ∧
      ByteCausality L X ((outSpec b0 cls origin cta
        (L.sharedBase + Consumer.stagingBase (Consumer.tidOf L h) (st.val % 2))).sharedLoc slot) w
        (storeSlotReadRef (h, ti) slot) := by
    -- the thread of the group whose index is the row
    have hlt384 : 128 * grp + y < L.block := by omega
    set g' := cta * L.block + (128 * grp + y) with hg'
    have hg'cta : g' / L.block = cta := by rw [hg', hblock]; omega
    have hg'mod : g' % L.block = 128 * grp + y := by rw [hg', hblock]; omega
    have hg'lt : g' < L.threads := by
      show g' < L.grid * L.block
      rw [hg', hblock]
      omega
    have hbarB : X.IsBarrier (h, ti - 2) (grp + 10) (some 128) pcb := hbar
    have hpassed : (h, ti - 2).2 + 1 < (X.tr h).length := by simp only; omega
    have hw : (g' % L.block) / 32 ∈ group grp := by
      rw [hg'mod]
      simp only [group, Finset.mem_insert, Finset.mem_singleton]
      omega
    obtain ⟨i', pc', hbar', hcount⟩ := member_arrival hpre hX ht hq2 hbarB hpassed
      (.of_all hagree _) (g := g') hg'cta hg'lt hw
    have hbar'' : X.get (g', i') = some ⟨pc', .bar (grp + 10) (some 128)⟩ := hbar'
    obtain ⟨dm, hσm⟩ := Frame.event_state ht.sound hX ht.tracked hbar'' nofun
    obtain ⟨cm, rfl⟩ := ht.bar_role hg'lt hbar'' hσm rfl
    obtain ⟨hrelm, -, -, -, hbarm, -⟩ := ht.cons_out hg'lt hbar'' hσm
    obtain ⟨hrelh, -, -, -, -, -⟩ := ht.cons_out hht hge hσd
    have e1 : Consumer.outId L g' = grp + 10 := by
      simp only [Consumer.outId, Consumer.tidOf, hg'mod]; omega
    obtain ⟨s', hs'⟩ : ∃ s', cm.site = .barA s' ∨ cm.site = .barB s' := by
      rcases hbarm (grp + 10) (some 128) rfl with ⟨-, hid, -⟩ | ⟨hs, -, -⟩
      · exfalso
        simp only [Consumer.tidOf, hg'mod] at hid
        omega
      · exact hs
    have hO : Consumer.outBars L g' ((X.tr g').take i') =
        Consumer.outBars L h ((X.tr h).take (ti - 2)) := by
      rw [Consumer.outBars_eq, Consumer.outBars_eq, e1]
      exact hcount
    have hT : Consumer.outBars L h ((X.tr h).take ti) =
        Consumer.outBars L h ((X.tr h).take (ti - 2)) + 1 := by
      have hsplit := take_two (es := X.tr h) (n := ti - 2)
        (e1 := ⟨pcb, .bar (Consumer.outId L h) (some 128)⟩)
        (e2 := ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩) hbar
        (by rw [show ti - 2 + 1 = ti - 1 by omega]; exact hfen)
      rw [show ti - 2 + 2 = ti by omega] at hsplit
      rw [Consumer.outBars_eq, Consumer.outBars_eq, hsplit]
      simp [List.countP_append, Execution.isBarId]
    have hOh := hrelh.1
    simp only [Consumer.D.outPhase, hsite] at hOh
    have hOm := hrelm.1
    have hB : cm.site = .barB st := by
      have := s'.isLt
      have := st.isLt
      rcases hs' with hA | hB
      · exfalso
        simp only [Consumer.D.outPhase, hA] at hOm
        omega
      · simp only [Consumer.D.outPhase, hB] at hOm
        have hs'st : s' = st := Fin.ext (by omega)
        rw [← hs'st]
        exact hB
    have hk' : i' < (X.tr g').length := (List.getElem?_eq_some_iff.mp hbar'').1
    obtain ⟨hlen16, hst⟩ := ht.cons_slice_stores hg'lt (hub g') hk' hσm hB
    have hm16 : 4 * (x / 8) + x / 2 % 4 < 16 := by omega
    obtain ⟨pcw, aw, bsw, hwget, hwloc, hwsize, hwlen⟩ := hst _ hm16
    rw [show (4 * (x / 8) + x / 2 % 4) / 4 = x / 8 by omega,
      show (4 * (x / 8) + x / 2 % 4) % 4 = x / 2 % 4 by omega, hg'cta] at hwloc
    have hcovw : aw.Covers ((outSpec b0 cls origin cta
        (L.sharedBase + Consumer.stagingBase (Consumer.tidOf L h) (st.val % 2))).sharedLoc slot) :=
          by
      rw [hloc]
      unfold Acc.Covers Loc.InRange
      rw [hwloc, hwsize]
      have htid' : Consumer.tidOf L g' = 128 * grp + y := hg'mod
      simp only [htid']
      refine ⟨?_, ?_, hv.1, hv.2⟩ <;> trivial
    have hint : X.Intent (.thread (g', i' - 16 + (4 * (x / 8) + x / 2 % 4))) aw true :=
      Or.inr (.inl ⟨bsw, ⟨pcw, hwget⟩, rfl⟩)
    rcases hacc _ aw true _ hint hcovw hstaging with
      ⟨e', pc'', bs'', cw, href, hget', hσw⟩ | ⟨i2, x2, y2, k2, c2, href, -⟩
    swap
    · cases href
    cases href
    have hif : X.Intent (.async (h, ti) (.read (.store x y bb)))
        ⟨(outSpec b0 cls origin cta
          (L.sharedBase + Consumer.stagingBase (Consumer.tidOf L h) (st.val % 2))).sharedLoc slot,
          1, false, false, .cta, 0, false⟩ false :=
      ⟨rfl, _, a, ⟨pc, hge⟩, outSpec_readLoc slot, rfl⟩
    have hcb : (⟨(outSpec b0 cls origin cta
          (L.sharedBase + Consumer.stagingBase (Consumer.tidOf L h) (st.val % 2))).sharedLoc slot,
          1, false, false, .cta, 0, false⟩ : Acc).Covers ((outSpec b0 cls origin cta
          (L.sharedBase +
            Consumer.stagingBase (Consumer.tidOf L h) (st.val % 2))).sharedLoc slot) :=
      ⟨rfl, rfl, le_refl _, Nat.lt_succ_self _⟩
    have hmono := countP_take_mono (Execution.isBarId (Consumer.outId L g')) (X.tr g')
      (a := i' - 16 + (4 * (x / 8) + x / 2 % 4)) (b := i') (by omega)
    rw [← Consumer.outBars_eq, ← Consumer.outBars_eq] at hmono
    exact ⟨.thread (g', i' - 16 + (4 * (x / 8) + x / 2 % 4)), aw, bsw, .inl ⟨pcw, hwget⟩, hcovw,
      .direct (store_vis_of_lt hpre hX ht hagree hwget hσw hcovw hσd hif hcb hstaging.1 (by omega))⟩
  refine ⟨hex1, fun w a' bs hw hcov _ => ?_⟩
  cases w with
  | async j p =>
    refine hX.async_write_byte_defined hw (fun s hs => ?_) hcov
    unfold AsyncCopy.issuedBy at hs
    split at hs
    · rename_i pc' s' hj
      obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hj (by simp)
      exact absurd rfl ((ht.ring_event (Frame.lt_of_get hX hj) hj hσ).copy s')
    · cases hs
  | thread e =>
    rcases hacc _ a' true _ hw.intent hcov hstaging with
      ⟨e', pc'', bs'', cw, href, hget', hσw⟩ | ⟨i2, x2, y2, k2, c2, href, -⟩
    swap
    · cases href
    cases href
    obtain ⟨pcw, hgw⟩ | ⟨old, pcw, hgw⟩ := hw
    swap
    · exact (Safety.no_rmw hX ht hgw).elim
    obtain ⟨g1, k1⟩ := e
    exact wbyte_defined (ht.cons_write_len (Frame.lt_of_get hX hgw) hgw hσw) hcov

/-- **The output ring's sources.** -/
theorem outputSources (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hagree : AllResponsesAgree L X)
    (hacc : StagingAccessors L X)
    (hub : ∀ g j pc f, X.get (g, j) ≠ some ⟨pc, .ub f⟩) : OutputSources L X :=
  fun _ _ _ hi => output_sources hpre hX ht hagree hacc hub hi
end OutputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The bytes an output tensor store reads -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace OutputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- The source byte of slot `(x, y, z)` is byte `2 (x % 2) + z` of the staging store of element
`(x / 8, x / 2 % 4)` of the row's thread (`source_in_store`, exactly). -/
theorem source_offset {sb T t' par x y b : Nat}
    (hphase : (sb + Consumer.stagingBase T par) / 128 % 4 = 0)
    (hx : x < 32) (hy : y < 128) (hb : b < 2) (ht' : t' = 128 * (T / 32 / 4) + y) :
    (sb + Consumer.stagingBase T par) +
        TensorSwizzle.offset .b64 (sb + Consumer.stagingBase T par) (64 * y + 2 * x + b) =
      sb + Consumer.stagingOff t' par (x / 8) (x / 2 % 4) + (2 * (x % 2) + b) := by
  have hv : x / 8 < 4 := by omega
  have h1 : 64 * y + 2 * x + b = 64 * y + 16 * (x / 8) + (4 * (x / 2 % 4) + 2 * (x % 2) + b) := by
    omega
  rw [h1, swizzle_zero_phase hphase hv (by omega)]
  have hxor : (t' / 2 % 4) ^^^ (x / 8) = vectorIndex y (x / 8) := by
    unfold vectorIndex
    rw [show t' / 2 % 4 = y / 2 % 4 by omega, Nat.xor_comm]
    rfl
  simp only [Consumer.stagingOff, Consumer.stage, Consumer.stagingBase, hxor]
  omega

/-- **The byte a TMA store reads** is the byte its row's thread wrote there in the slice. -/
theorem staging_value (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hagree : AllResponsesAgree L X)
    (hacc : StagingAccessors L X)
    (hub : ∀ g j pc f, X.get (g, j) ≠ some ⟨pc, .ub f⟩) {h k pc a : Nat}
    {sp : TensorStore.Spec} {c : Consumer.D} {s : Fin 8} {x y z : Nat}
    {o : TensorStore.Observation} {v : Byte}
    (hge : X.get (h, k) = some ⟨pc, .tensorStore a sp⟩)
    (hσd : Frame.stateAt (code L) X h k = some (some (.inr (.cons c)))) (hs : c.site = .tma s)
    (hx : x < 32) (hy : y < 128) (hz : z < 2) (ho : X.tensorStores (h, k) = some o)
    (hv : TensorStore.readByte o x y z = some v) :
    ∃ g' i' c' pc' a' bs, g' = h / L.block * L.block + (128 * (Consumer.tidOf L h / 32 / 4) + y) ∧
      i' < (X.tr g').length ∧ Frame.stateAt (code L) X g' i' = some (some (.inr (.cons c'))) ∧
      c'.site = .barB s ∧
      Consumer.outBars L g' ((X.tr g').take i') + 1 = Consumer.outBars L h ((X.tr h).take k) ∧
      X.get (g', i' - 16 + (4 * (x / 8) + x / 2 % 4)) = some ⟨pc', .wr a' bs⟩ ∧
      bs[2 * (x % 2) + z]? = some v := by
  have hht : h < L.threads := Frame.lt_of_get hX hge
  obtain ⟨c0, st, hc0, hsite, -, b0, cls, origin, hspec⟩ := ht.cons_tma hht hge hσd
  simp only [Sum.inr.injEq, Prologue.Role.cons.injEq] at hc0
  subst hc0
  obtain rfl : st = s := by rw [hs] at hsite; cases hsite; rfl
  have hspec' : sp = outSpec b0 cls origin (h / L.block)
      (L.sharedBase + Consumer.stagingBase (Consumer.tidOf L h) (st.val % 2)) := hspec
  -- the observation is of this store
  obtain ⟨⟨addr, pci, hiss⟩, -, -⟩ := hX.store (h, k) o ho
  have hosp : o.spec = sp := by
    have h1 := Option.some.inj (hge.symm.trans hiss)
    simp only [Event.mk.injEq, Kind.tensorStore.injEq] at h1
    exact h1.2.2.symm
  set cta := h / L.block with hcta
  have hk : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp hge).1
  obtain ⟨h2, ⟨pcb, hbar⟩, ⟨pcf, hfen⟩⟩ := ht.cons_tma_prev hht hk hσd hsite
  have hrw := ht.role_warp hht (idx_le hge) hσd
  simp only [roleWarp] at hrw
  have hblock := hpre.block
  have hal := hpre.sharedAlignment
  set grp := Consumer.tidOf L h / 32 / 4 with hgrpdef
  have hq2 : grp < 2 := by simp only [hgrpdef, Consumer.tidOf]; omega
  have hcg : cta < L.grid := by
    have : h < L.grid * L.block := hht
    rw [hcta, Nat.div_lt_iff_lt_mul (by omega)]
    exact this
  set base := L.sharedBase + Consumer.stagingBase (Consumer.tidOf L h) (st.val % 2) with hbase
  set loc : Loc := ⟨.shared, cta, base + TensorSwizzle.offset .b64 base (64 * y + 2 * x + z)⟩
    with hlocdef
  have hrl : TensorStore.readLoc sp x y z = some loc := by
    rw [hspec']; exact output_readLoc hx hy hz
  have hphase : base / 128 % 4 = 0 := by
    simp only [hbase, Consumer.stagingBase]; omega
  have hvv := source_in_store (sb := L.sharedBase) (T := Consumer.tidOf L h) (par := st.val % 2)
    (t' := 128 * grp + y) (x := x) (y := y) (b := z) hphase hx hy hz rfl
  have hb1 := stagingOff_bounds (t := 128 * grp + y) (b := st.val % 2) (i := x / 8)
    (el := x / 2 % 4) (by omega) (by omega)
  have hstaging : IsStaging L loc := by
    refine ⟨rfl, ?_, ?_⟩ <;>
    · simp only [hlocdef, hbase, Consumer.stagingBase, Consumer.stagingOff,
        Consumer.stage] at hvv hb1 ⊢
      omega
  -- the thread of the group whose index is the row
  have hlt384 : 128 * grp + y < L.block := by omega
  set g' := cta * L.block + (128 * grp + y) with hg'
  have hg'cta : g' / L.block = cta := by rw [hg', hblock]; omega
  have hg'mod : g' % L.block = 128 * grp + y := by rw [hg', hblock]; omega
  have hg'lt : g' < L.threads := by
    show g' < L.grid * L.block
    rw [hg', hblock]
    omega
  have hbarB : X.IsBarrier (h, k - 2) (grp + 10) (some 128) pcb := hbar
  have hw : (g' % L.block) / 32 ∈ group grp := by
    rw [hg'mod]
    simp only [group, Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨i', pc', hbar', hcount⟩ := member_arrival hpre hX ht hq2 hbarB
    (show (h, k - 2).2 + 1 < (X.tr h).length by simp only; omega) (.of_all hagree _) (g := g')
    hg'cta hg'lt hw
  have hbar'' : X.get (g', i') = some ⟨pc', .bar (grp + 10) (some 128)⟩ := hbar'
  obtain ⟨dm, hσm⟩ := Frame.event_state ht.sound hX ht.tracked hbar'' nofun
  obtain ⟨cm, rfl⟩ := ht.bar_role hg'lt hbar'' hσm rfl
  obtain ⟨hrelm, hwrm, -, -, hbarm, -⟩ := ht.cons_out hg'lt hbar'' hσm
  obtain ⟨hrelh, -, -, -, -, -⟩ := ht.cons_out hht hge hσd
  have e1 : Consumer.outId L g' = grp + 10 := by
    simp only [Consumer.outId, Consumer.tidOf, hg'mod]; omega
  obtain ⟨s', hs'⟩ : ∃ s', cm.site = .barA s' ∨ cm.site = .barB s' := by
    rcases hbarm (grp + 10) (some 128) rfl with ⟨-, hid, -⟩ | ⟨hs, -, -⟩
    · exfalso
      simp only [Consumer.tidOf, hg'mod] at hid
      omega
    · exact hs
  have hO : Consumer.outBars L g' ((X.tr g').take i') =
      Consumer.outBars L h ((X.tr h).take (k - 2)) := by
    rw [Consumer.outBars_eq, Consumer.outBars_eq, e1]
    exact hcount
  have hT : Consumer.outBars L h ((X.tr h).take k) =
      Consumer.outBars L h ((X.tr h).take (k - 2)) + 1 := by
    have hsplit := take_two (es := X.tr h) (n := k - 2)
      (e1 := ⟨pcb, .bar (Consumer.outId L h) (some 128)⟩)
      (e2 := ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩) hbar
      (by rw [show k - 2 + 1 = k - 1 by omega]; exact hfen)
    rw [show k - 2 + 2 = k by omega] at hsplit
    rw [Consumer.outBars_eq, Consumer.outBars_eq, hsplit]
    simp [List.countP_append, Execution.isBarId]
  have hOh := hrelh.1
  simp only [Consumer.D.outPhase, hsite] at hOh
  have hOm := hrelm.1
  have hB : cm.site = .barB st := by
    have := s'.isLt
    have := st.isLt
    rcases hs' with hA | hB
    · exfalso
      simp only [Consumer.D.outPhase, hA] at hOm
      omega
    · simp only [Consumer.D.outPhase, hB] at hOm
      have hs'st : s' = st := Fin.ext (by omega)
      rw [← hs'st]
      exact hB
  have hk' : i' < (X.tr g').length := (List.getElem?_eq_some_iff.mp hbar'').1
  obtain ⟨hlen16, hst⟩ := ht.cons_slice_stores hg'lt (hub g') hk' hσm hB
  set mm := 4 * (x / 8) + x / 2 % 4 with hmm
  have hm16 : mm < 16 := by omega
  obtain ⟨pcw, aw, bsw, hwget, hwloc, hwsize, hwlen⟩ := hst _ hm16
  rw [show mm / 4 = x / 8 by omega, show mm % 4 = x / 2 % 4 by omega, hg'cta] at hwloc
  have htid' : Consumer.tidOf L g' = 128 * grp + y := hg'mod
  have hcovw : aw.Covers loc := by
    unfold Acc.Covers Loc.InRange
    rw [hwloc, hwsize]
    simp only [htid']
    refine ⟨?_, ?_, hvv.1, hvv.2⟩ <;> trivial
  have hint : X.Intent (.thread (g', i' - 16 + mm)) aw true :=
    Or.inr (.inl ⟨bsw, ⟨pcw, hwget⟩, rfl⟩)
  obtain ⟨cw, hσw⟩ : ∃ cw, Frame.stateAt (code L) X g' (i' - 16 + mm) =
    some (some (.inr (.cons cw))) := by
    rcases hacc _ aw true _ hint hcovw hstaging with
      ⟨e', pc'', bs'', cw, href, hget', hσw⟩ | ⟨i2, x2, y2, k2, c2, href, -⟩
    · cases href; exact ⟨cw, hσw⟩
    · cases href
  have hif : X.Intent (.async (h, k) (.read (.store x y z)))
    ⟨loc, 1, false, false, .cta, 0, false⟩ false :=
    ⟨rfl, _, a, ⟨pc, hge⟩, hrl, rfl⟩
  have hcb : (⟨loc, 1, false, false, .cta, 0, false⟩ : Acc).Covers loc :=
    ⟨rfl, rfl, le_refl _, Nat.lt_succ_self _⟩
  have hmono := countP_take_mono (Execution.isBarId (Consumer.outId L g')) (X.tr g')
    (a := i' - 16 + mm) (b := i') (by omega)
  rw [← Consumer.outBars_eq, ← Consumer.outBars_eq] at hmono
  have hvis := store_vis_of_lt hpre hX ht hagree hwget hσw hcovw hσd hif hcb hstaging.1 (by omega)
  have hct : g' / L.block = h / L.block := hg'cta
  have hgrp : Consumer.outId L g' = Consumer.outId L h := by
    rw [e1]
  -- the read
  have hread : X.MemReads (.async (h, k) (.read (.store x y z))) ⟨loc, 1, false, false, .cta, 0,
      false⟩
      [some v] :=
    ⟨o, addr, v, ho, ⟨pci, hiss⟩, by rw [hosp]; exact hrl, hv, rfl, rfl⟩
  have hwr : X.MemWrites (.thread (g', i' - 16 + mm)) aw bsw := .inl ⟨pcw, hwget⟩
  have hoffs := source_offset (sb := L.sharedBase) (T := Consumer.tidOf L h) (par := st.val % 2)
    (t' := 128 * grp + y) (x := x) (y := y) (b := z) hphase hx hy hz rfl
  have hlocaddr : loc.addr = L.sharedBase + Consumer.stagingOff (128 * grp + y) (st.val % 2)
      (x / 8) (x / 2 % 4) + (2 * (x % 2) + z) := hoffs
  have hres := read_byte_of_ordered_reuse hX hread (k := 0) Nat.zero_lt_one hwr
    (by simpa [Loc.at] using hcovw) (by simpa [Loc.at] using hvis) ?order
  case order =>
    intro other fp bytes hwo hcov
    simp only [Loc.at, Nat.add_zero] at hcov ⊢
    rcases hacc other fp true loc (Execution.MemWrites.intent hwo) hcov hstaging with
      ⟨⟨go, io⟩, pco, bso, co, rfl, hgo, hσo⟩ | ⟨i2, x2, y2, k2, c2, rfl, -⟩
    swap
    · exact absurd (Execution.MemWrites.intent hwo).1 (by simp [AsyncCopy.Part.writes])
    obtain ⟨ko, i0o, elo, hso, hobo, hctao, htido, hloo, hhio⟩ := store_info hX ht hgo hσo hcov
    simp only at hloo hhio
    obtain ⟨hpo1, hpo2⟩ := stagingOff_bounds (t := Consumer.tidOf L go) (b := ko.val % 2)
      i0o.isLt elo.isLt
    have hb2 := stagingOff_bounds (t := Consumer.tidOf L h) (b := st.val % 2) (i := 0) (el := 0)
      (by omega) (by omega)
    obtain ⟨hpar, hgq⟩ := buffer_eq (sb := L.sharedBase) (t := Consumer.tidOf L go)
      (b := ko.val % 2) (t' := 128 * grp + y) (b' := st.val % 2) (a := loc.addr)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega) (by omega)
      (by rw [hlocaddr]; omega) (by rw [hlocaddr]; omega)
    -- the same element of the same thread
    have hs8 : Consumer.stage (Consumer.tidOf L go) i0o % 8 = 0 := by
      simp only [Consumer.stage]; omega
    have hs8' : Consumer.stage (128 * grp + y) (x / 8) % 8 = 0 := by
      simp only [Consumer.stage]; omega
    have hoff : Consumer.stagingOff (Consumer.tidOf L go) (ko.val % 2) i0o elo =
        Consumer.stagingOff (128 * grp + y) (st.val % 2) (x / 8) (x / 2 % 4) := by
      rw [hlocaddr] at hloo hhio
      simp only [Consumer.stagingOff] at hloo hhio ⊢
      omega
    obtain ⟨htt, -, hii, hee⟩ := stagingOff_inj hgq i0o.isLt (show x / 8 < 4 by omega) elo.isLt
      (show x / 2 % 4 < 4 by omega) hoff
    have hgg : go = g' := by
      simp only [Consumer.tidOf] at htt
      have hc' : go / L.block = cta := by simp only [hlocdef] at hctao; omega
      have := Nat.div_add_mod go L.block
      rw [hc'] at this
      rw [hg']
      rw [hblock] at this htt ⊢
      omega
    subst hgg
    rcases Nat.lt_trichotomy io (i' - 16 + mm) with hlt | heq | hgt
    · exact .inr (.inl (.inl (.single
        (.inl (po_of_overlap (Or.inr (.inl ⟨bso, ⟨pco, hgo⟩, rfl⟩)) hint
          rfl hlt ⟨loc, hcov, hcovw⟩)))))
    · exact .inl (by rw [heq])
    · rcases Nat.lt_trichotomy io i' with h1 | h1 | h1
      · -- another element of the slice: another staging location
        exfalso
        obtain ⟨pcm, am, bsm, hgm, hlm, -, -⟩ := hst (io - (i' - 16)) (by omega)
        rw [show i' - 16 + (io - (i' - 16)) = io by omega, hgo] at hgm
        simp only [Option.some.injEq, Event.mk.injEq, Kind.wr.injEq] at hgm
        obtain ⟨-, rfl, -⟩ := hgm
        obtain ⟨-, hlc, hlo, hhi⟩ := hcov
        rw [hlm] at hlo hhi
        have hsz : fp.size = 4 := by
          obtain ⟨-, hst', -⟩ := ht.cons_out hg'lt hgo hσo
          obtain ⟨-, -, -, -, -, hsz⟩ := hst' fp bso rfl
          exact hsz
        rw [hsz, hlocaddr, hg'cta, htid'] at hhi
        rw [hlocaddr, hg'cta, htid'] at hlo
        have hs8m : Consumer.stage (128 * grp + y) ((io - (i' - 16)) / 4) % 8 = 0 := by
          simp only [Consumer.stage]; omega
        have hoffm : Consumer.stagingOff (128 * grp + y) (st.val % 2) ((io - (i' - 16)) / 4)
            ((io - (i' - 16)) % 4) =
            Consumer.stagingOff (128 * grp + y) (st.val % 2) (x / 8) (x / 2 % 4) := by
          simp only [Consumer.stagingOff] at hlo hhi ⊢
          omega
        obtain ⟨-, -, h3, h4⟩ := stagingOff_inj rfl (by omega) (show x / 8 < 4 by omega)
          (by omega) (show x / 2 % 4 < 4 by omega) hoffm
        omega
      · -- the barrier's event is no write
        exfalso
        subst h1
        rw [hbar''] at hgo
        cases hgo
      · -- a later slice of the same parity: after the TMA store's read
        have hmono' := countP_take_mono (Execution.isBarId (Consumer.outId L g')) (X.tr g')
          (a := i' + 1) (b := io) (by omega)
        rw [← Consumer.outBars_eq, ← Consumer.outBars_eq] at hmono'
        have hsucc : Consumer.outBars L g' ((X.tr g').take (i' + 1)) =
            Consumer.outBars L g' ((X.tr g').take i') + 1 := by
          rw [List.take_add_one, show (X.tr g')[i']? = _ from hbar'', Consumer.outBars_eq,
            Consumer.outBars_eq]
          simp [List.countP_append, Execution.isBarId, e1]
        have hko := ko.isLt
        have hst8 := st.isLt
        have h3 : Consumer.outBars L h ((X.tr h).take k) + 3 ≤
            Consumer.outBars L g' ((X.tr g').take io) := by omega
        obtain ⟨w, hpres, hbw, hhb⟩ :=
          tma_before_store hpre hX ht hagree hgo hσo rfl hge hσd rfl hct
          hgrp h3
        refine .inr (.inr ⟨⟨_, false, hif, hcb⟩, w, .inl ⟨.bulk .read, rfl, hbw, fun q hq => ?_⟩,
          .inl hhb⟩)
        have hstore : X.get (h, k) = some ⟨pc, .tensorStore a sp⟩ := hge
        simp only [GroupWaitStages, hstore, Option.map_some, List.mem_singleton] at hq
        subst hq
        exact hpres
  refine ⟨g', i', cm, pcw, aw, bsw, rfl, hk', hσm, hB, by omega, hwget, ?_⟩
  simp only [List.getElem?_cons_zero, Option.some.injEq, wbyte] at hres
  rw [hres]
  congr 1
  rw [hwloc]
  simp only [Loc.at, Nat.add_zero, htid']
  rw [hlocaddr]
  omega
end OutputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof
