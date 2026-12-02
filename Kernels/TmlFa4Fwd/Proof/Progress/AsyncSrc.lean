-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsCredit
public import Kernels.TmlFa4Fwd.Proof.Lib.Static
public import Lemmas.Hw.Step.StoreDone

public section

/-! # The sources of the tensor stores

Every byte a tensor store of the output warp reads (`StoreSources`, the premise of
`Step.StoreDone.pending_issue_visible_inOrder`) has a visible write: the store reads a staging
byte of its stage (`EpiFacts.store`), the staging word of that byte is a final store of the
correction lane of its row (`CorrFacts.fst_all`, before the lane's ready arrival, which the output
lane's first ready poll observes: `readyHandoff`), and that final store happens before the read
(`Protocol.fst_store`: store, proxy fence, ready arrival, ready poll). Every write defines the
bytes it covers (`wbyte_of_write`), given that a thread write carries as many bytes as its
footprint (`WrLen`, change request CR-7.A1). The form of a store (valid, no reduction) is
static (`Lib.Static.actualTensorStoreForm`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Progress
open PTX PTX.V5 Iface Protocol AsyncCopy

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Every tensor store is valid, reads no old destination bytes, and each byte it reads has a
visible source write whose byte is defined. -/
@[expose] def StoreSources (L : Launch) (X : Execution) : Prop :=
  ∀ i a s, X.TensorStoreIssue i a s → TensorStore.Valid (i.1 / L.block) s ∧ s.reduce = none ∧
    Step.StoreDone.VisibleReadSources L X i s

/-- **Every thread write carries as many bytes as its footprint** (change request CR-7.A1: the
static `sizedWrite` of the decoded code, `Lemmas.V5.Cert.StaticSafe.fires_write_length`). -/
@[expose] def WrLen (X : Execution) : Prop :=
  ∀ {e : EvId} {pc : Nat} {a : Acc} {bs : List Byte}, X.get e = some ⟨pc, .wr a bs⟩ →
    bs.length = a.size

/-- **Every write defines the bytes it covers.** -/
theorem wbyte_of_write (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    (ha : AsyncFacts L m X) (hw : WrLen X) {w : Ref} {a : Acc} {bs : List Byte} {l : Loc}
    (hmw : X.MemWrites w a bs) (hc : a.Covers l) : ∃ v, wbyte a bs l = some v := by
  have hlen : bs.length = a.size → ∃ v, wbyte a bs l = some v := fun h => by
    obtain ⟨-, -, h1, h2⟩ := hc
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  apply hlen
  rcases w with ⟨g, k⟩ | ⟨i, part⟩
  · rcases hmw with ⟨pc, he⟩ | ⟨old, pc, he⟩
    · exact hw he
    · exact (ha.noRmw _ _ _ _ _ he).elim
  · cases part
    case async.writeStore x y z =>
      obtain ⟨_, _, b, -, -, -, -, hs, rfl, -⟩ := hmw
      rw [hs]; rfl
    case async.writeLoad x y z =>
      obtain ⟨_, _, b, -, -, -, -, hs, rfl, -⟩ := hmw
      rw [hs]; rfl
    case async.writeCopy =>
      obtain ⟨s, hcp, hwh, rfl, hb⟩ := hmw
      obtain ⟨s', hs', hok⟩ := hX.tma.1 i ⟨.write .copy, by
        simp only [AsyncCopy.present, hb, Option.isSome_some]⟩
      obtain ⟨pc, he⟩ := hcp
      have hss : s' = s := by
        simp only [AsyncCopy.issuedBy, he] at hs'
        exact (Option.some.inj hs').symm
      subst hss
      obtain ⟨-, hwh', hd, -⟩ := ha.cp i s' ⟨pc, he⟩
      have h1 := hok.2.2.1 bs hb
      rw [hwh'] at h1
      simp only [AsyncCopy.sourceBytes, hd, Option.map_eq_some_iff] at h1
      obtain ⟨rs, hrs, rfl⟩ := h1
      have h2 := (hok.2.1 rs hrs).2
      have h3 := hok.1
      simp only [List.length_append, List.length_replicate]
      omega
    case async.writeElem j =>
      obtain ⟨s, hcp, hj, -⟩ := hmw
      simp [AsyncCopy.Spec.elems, AsyncCopy.Spec.elemOffsets, (ha.cp i s hcp).2.1] at hj
    case async.writeCta =>
      obtain ⟨_, _, ⟨pc, hi⟩, -⟩ := hmw
      exact (ht.ring.no_clc (Frame.lt_of_get hX hi) hi rfl).elim
    all_goals exact hmw.elim

/-- **Every staging byte is in a final word**: the byte of stage `st` at a staging offset is in
the word of row `ρ`, column `d` (`stageLoc`, the 128-byte swizzle undone). -/
theorem stage_word {st : Fin 2} {l : Loc}
    (hlo : L.sharedBase + 3072 + 65536 * st.val ≤ l.addr)
    (hhi : l.addr < L.sharedBase + 3072 + 65536 * st.val + 65536) (c : Nat) :
    ∃ ρ < 128, ∃ d < 128, (stageLoc L c st.val ρ d 0).addr ≤ l.addr ∧
      l.addr < (stageLoc L c st.val ρ d 0).addr + 4 := by
  generalize hoff : l.addr - (L.sharedBase + 3072 + 65536 * st.val) = off
  have hst := st.isLt
  have ha : off % 128 / 16 < 2 ^ 3 := by omega
  have hr : off % 16384 / 128 % 8 < 2 ^ 3 := by omega
  have hx := Nat.xor_lt_two_pow ha hr
  have hback : (off % 128 / 16 ^^^ off % 16384 / 128 % 8) ^^^ off % 16384 / 128 % 8 =
      off % 128 / 16 := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  generalize hv : off % 128 / 16 ^^^ off % 16384 / 128 % 8 = v at hx hback
  refine ⟨off % 16384 / 128, by omega, 32 * (off / 16384) + 4 * v + off % 16 / 4, by omega, ?_⟩
  simp only [stageLoc, Sh.base]
  have e1 : (32 * (off / 16384) + 4 * v + off % 16 / 4) / 32 = off / 16384 := by omega
  have e2 : (32 * (off / 16384) + 4 * v + off % 16 / 4) % 32 / 4 = v := by omega
  have e3 : (32 * (off / 16384) + 4 * v + off % 16 / 4) % 4 = off % 16 / 4 := by omega
  rw [e1, e2, e3, hback, Nat.mod_eq_of_lt hst]
  omega

/-- The row of correction lane `a` is `a`. -/
theorem row_corrLane (hp : Pre p L m) (c : Nat) (a : Fin 128) : row L (corrLane L c a) = a.val := by
  have hb := hp.block
  have ha := a.isLt
  simp only [row, corrLane, hb]
  omega

/-- **The tensor stores' bytes have visible sources.** -/
theorem storeSources (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (ha : AsyncFacts L m X) (hme : MemEvents p L X) (hw : WrLen X) :
    StoreSources L X := by
  rintro ⟨g, k⟩ addr s hi
  obtain ⟨hv, -, hred⟩ := actualTensorStoreForm hX hi
  refine ⟨hv, hred, fun slot loc _ => ⟨?_, fun w a bs hmw hc _ =>
    wbyte_of_write hX ht ha hw hmw hc⟩⟩
  have hslot : TensorTransfer.slotAt s.descriptor slot.1.val slot.2.1.val slot.2.2.val =
      some slot := by
    unfold TensorTransfer.slotAt
    rw [dite_eq_left slot.1.isLt, dite_eq_left slot.2.1.isLt, dite_eq_left slot.2.2.isLt]
  have hread : TensorStore.readLoc s slot.1.val slot.2.1.val slot.2.2.val =
      some (s.sharedLoc slot) := by
    unfold TensorStore.readLoc
    rw [hslot, Option.map_some]
  obtain ⟨pcs, hse⟩ := id hi
  have hg := Frame.lt_of_get hX hse
  have hep := hme.store_epi hg hse
  obtain ⟨st, hsl, hpo⟩ := ht.epi.store hg hep hse rfl
  generalize hl : s.sharedLoc slot = l at hread ⊢
  obtain ⟨hsp, hcta, hlh⟩ := hsl _ _ _ _ hread
  have hst := st.isLt
  obtain ⟨hlo, hhi⟩ : L.sharedBase + 3072 + 65536 * st.val ≤ l.addr ∧
      l.addr < L.sharedBase + 3072 + 65536 * st.val + 65536 := by
    rcases hlh with h | ⟨h, -⟩
    · simp only [Sh.base, Sh.size] at h
      omega
    · cases h
  obtain ⟨ρ, hρ, d, hd, h1, h2⟩ := stage_word hlo hhi (cta L g)
  -- the output lane's first ready poll
  have hp1 : 0 + 1 ≤ okPolls ((Mb.ready st).loc L (cta L g)) ((X.tr g).take k) := by
    simp only [polls, pre] at hpo
    omega
  obtain ⟨j, pcj, par, acq, sc, -, hj, hj0⟩ := MbarRing.Poll.exists_nth hp1
  -- the correction lane of row `ρ` and its ready arrival
  have hyc := corrLane_cta hp (cta L g) ⟨ρ, hρ⟩
  have hy := lane_lt hp hg hyc
  have hcr := corrLane_corr hp (cta L g) ⟨ρ, hρ⟩
  obtain ⟨i, -, hsy⟩ := readyHandoff hp hX ht (cta L g) st g j pcj par acq sc 0
    ⟨hg, rfl, hep⟩ hj (by simpa [Mb.pollOffset] using hj0) _ ⟨_, rfl⟩
  obtain ⟨ev, hev, harr⟩ := hsy.arrives
  rw [← hyc] at harr
  obtain ⟨jw, -, pcw, aw, bsw, hwe, hloc, hsz⟩ := ht.corr.fst_all hy hcr hev harr d hd
  have hrow := row_corrLane hp (cta L g) ⟨ρ, hρ⟩
  rw [hrow, hyc] at hloc
  have hx : d % 32 / 4 ^^^ ρ % 8 < 2 ^ 3 :=
    Nat.xor_lt_two_pow (by omega) (by omega)
  have hfst : Iface.FstAt L (corrLane L (cta L g) ⟨ρ, hρ⟩) st aw := by
    refine ⟨hsz, d / 32, by omega, 16 * (d % 32 / 4 ^^^ ρ % 8) + 4 * (d % 4), by omega, ?_⟩
    rw [hloc, hrow, hyc]
    simp only [stageLoc, Sh.base, Nat.mod_eq_of_lt hst]
    congr 1
    omega
  have hcov : aw.Covers l := by
    simp only [stageLoc] at h1 h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hloc, hsp]; rfl
    · rw [hloc, hcta]; rfl
    · rw [hloc]; simpa only [stageLoc] using h1
    · rw [hloc, hsz]; simpa only [stageLoc] using h2
  exact ⟨.thread (_, jw), aw, bsw, Or.inl ⟨pcw, hwe⟩, hcov, .direct
    (fst_store hp hX ht (fstFence ht) hcr hwe hfst hcov hep hse hread)⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.Progress
