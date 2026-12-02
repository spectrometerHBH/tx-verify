-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsLoad
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsTmem
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsOut
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsCredit
public import Kernels.TmlFa4Fwd.Proof.Protocol.KvOrder
public import Lemmas.Protocol.FirstPublished

public section

/-! # ERR-OBJECT-LIFETIME (`TmaUnsafe`)

`noTma`: no record of an mbarrier object faults, every record lies in its object's lifetime, no
memory access meets an object's bytes, no `cp.async` group overlaps, and no copy is masked.

* **Faults** (`noFault`): every object with a record is one of the startup's (`record_named`,
  `RingFacts.own`, `RingFacts.init`), and every family's records are fault-free
  (`faultFree_all`, from the `faultFree_*` of `Protocol/Rings*.lean`).
* **Lifetimes**: no object is invalidated, its first record is its one fault-free
  initialization (`initFirst`), published to the issuer of every other record (`use_pub`,
  `init_unique`); `objectPublished_of_first`.
* **Accesses of an object's bytes** (`acc_free`): the objects lie below 240 and from 320 to 352;
  every shared access is of the allocation word (from 312 to 316), the statistics words, the
  Bias stages or the staging, Q and K/V slots (`KvOrder.sh_region`).
* **Masked copies**: every copy is whole (`AsyncFacts.cp`).
* **`cp.async` overlap**: two copies of one loader lane with no commit between them are of one
  packet, at two disjoint places (`LdFacts.no_overlap`).

The proof is that of `Lemmas.Kernel.Safety.Object.noTmaUnsafe_of_first` (not Flow-free), here
specialized. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX PTX.V5 Iface AsyncCopy RingsTmem

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The mbarrier objects lie below 240 or from 320 to 352. -/
theorem Mb.off_apart (b : Mb) : b.off + 8 ≤ 240 ∨ 320 ≤ b.off ∧ b.off + 8 ≤ 352 := by
  cases b <;> rename_i x <;> fin_cases x <;> simp [Mb.off]

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
include hp hX ht

/-- **Every family's records are fault-free.** -/
theorem faultFree_all (hspin : SpinAll X) (hLE : LoadExtra L X) :
    ∀ b, FaultFreeOf L X b
  | .qFull st => faultFree_qFull hp hX ht hLE hspin st
  | .qEmpty st => faultFree_qEmpty hp hX ht hLE hspin st
  | .kvFull j => faultFree_kvFull hp hX ht hLE hspin j
  | .kvEmpty j => faultFree_kvEmpty hp hX ht hLE hspin j
  | .sFull st => faultFree_sFull hp hX ht hspin st
  | .pFull st => faultFree_pFull hp hX ht hspin st
  | .p2Full st => faultFree_p2Full hp hX ht hspin st
  | .oFull st => faultFree_oFull hp hX ht st
  | .credit st => faultFree_credit hp hX ht hspin st
  | .ready st => faultFree_ready hp hX ht st
  | .free st => faultFree_free hp hX ht st
  | .biasFull st => faultFree_biasFull hp hX ht hLE hspin st
  | .biasEmpty st => faultFree_biasEmpty hp hX ht hLE hspin st
  | .unused k => faultFree_unused hp hX ht k

omit hp in
/-- **An object with a record is one of the startup's objects.** -/
theorem obj_of_rec {l : Loc} {r : MBarrier.Record Ref} (hr : r ∈ X.objects l) :
    ∃ (b : Mb) (c : Nat), l = b.loc L c := by
  by_cases hin : ∃ n, r.action = .init n
  · obtain ⟨n, hn⟩ := hin
    cases record_source hX.tma.2.2.1 hr with
    | init _ he _ =>
      obtain ⟨-, -, b, -, hm, -⟩ := ht.ring.init (Frame.lt_of_get hX he) he rfl
      exact ⟨b, _, hm⟩
    | inval _ _ ha | arrive _ _ ha | wait _ _ ha | increment _ _ ha | tensor _ _ _ ha
    | arriveOn _ _ _ _ ha | bulk _ _ _ _ ha | commit _ _ _ ha | clc _ _ _ _ ha =>
      rw [hn] at ha; cases ha
  · push Not at hin
    obtain ⟨g, k, e, -, hg, he, hm, -⟩ := record_named hX ht hr hin
    obtain ⟨b, hb⟩ := ht.ring.own hg he hm
    exact ⟨b, _, hb⟩

/-- **No record faults.** -/
theorem noFault (hspin : SpinAll X) (hLE : LoadExtra L X) :
    ∀ l r, r ∈ X.objects l → r.fault = none := by
  intro l r hr
  obtain ⟨b, c, rfl⟩ := obj_of_rec hX ht hr
  exact faultFree_all hp hX ht hspin hLE b c r hr

/-- **The initialization of an object is published to the issuer of every other record.** -/
theorem pub_all {l : Loc} {e : EvId} {c : Nat} (hi : X.MbInit e l c) (s : MBarrier.Record Ref)
    (hs : s ∈ X.objects l) (hnon : ∀ n, s.action ≠ .init n) :
    InitPublished L X e s.id.issuer l := by
  obtain ⟨g, k, ev, hid, hg, hev, hm, hni⟩ := record_named hX ht hs hnon
  obtain ⟨b, rfl, y, i, pc, hy, hyi, hcau⟩ := use_pub hp hX ht hg hev hm hni
  obtain ⟨e1, e2⟩ := e
  obtain ⟨pc', he⟩ := hi
  obtain ⟨rfl, rfl, -⟩ := init_unique hX ht hy (Frame.lt_of_get hX he) hyi he
  rw [hid]
  exact .inl hcau

/-- **No access covers a byte of an mbarrier object.** -/
theorem acc_free (hm : MemFacts p L X) : ∀ e a w i o c l, X.Intent e a w → X.MbInit i o c →
    a.Covers l → ¬ Acc.Covers { loc := o, size := 8 } l := by
  intro e a w i o c l hi ⟨pc, hinit⟩ ha ho
  obtain ⟨-, -, b, -, rfl, -⟩ := ht.ring.init (Frame.lt_of_get hX hinit) hinit rfl
  have hq := Mb.off_apart b
  obtain ⟨ho1, -, ho2, ho3⟩ := ho
  simp only [Mb.loc, Tm.bar] at ho1 ho2 ho3
  rcases sh_region hp hX ht hm hi ha ho1 with h | h | h | ⟨h, -⟩ <;>
    obtain ⟨-, h1, h2⟩ := h <;> omega

end

/-- **ERR-OBJECT-LIFETIME** (`TmaUnsafe`). -/
theorem noTma (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (ha : AsyncFacts L m X) (hm : MemFacts p L X)
    (hLE : LoadExtra L X) : ¬ TmaUnsafe L m X := by
  have hspin : SpinAll X := ha.spin
  have hff := noFault hp hX ht hspin hLE
  rintro (⟨l, r, hrm, hf⟩ | ⟨l, r, hrm, hpu⟩ | ⟨e, a, w, i, o, c, l, hint, hi, hla, hlm, -⟩ |
    h | ⟨i, s, mk, l, hc, hw, -⟩)
  · rw [hff l r hrm] at hf
    exact absurd hf (by simp)
  · obtain ⟨b, cc, rfl⟩ := obj_of_rec hX ht hrm
    obtain ⟨r0, h0, ha0, hf0, -⟩ := initFirst hp hX ht b cc r hrm
    cases record_source hX.tma.2.2.1 (List.mem_of_getElem? h0) with
    | @init g j pc c' hid he ha' =>
      rw [ha0] at ha'
      cases ha'
      exact hpu (objectPublished_of_first hX h0 hid ha0 hf0 ⟨pc, he⟩
        (fun ⟨g', k'⟩ _ ⟨_, hv⟩ => ht.ring.no_inval (Frame.lt_of_get hX hv) hv rfl)
        (fun s hs hnon => pub_all hp hX ht ⟨pc, he⟩ s hs hnon) hrm)
    | inval _ _ ha' | arrive _ _ ha' | wait _ _ ha' | tensor _ _ _ ha' | commit _ _ _ ha'
    | clc _ _ _ _ ha' | increment _ _ ha' | arriveOn _ _ _ _ ha' | bulk _ _ _ _ ha' =>
      rw [ha0] at ha'; cases ha'
  · exact acc_free hp hX ht hm e a w i o c l hint hi hla hlm
  · obtain ⟨⟨g, i⟩, ⟨g', j⟩, s, s', hgroup, hi, hj, hoverlap⟩ := h
    have hsame : g = g' := hgroup.2.2.1
    subst g'
    have hlt : i < j := hgroup.2.2.2.1
    obtain ⟨pc, he⟩ := hi
    exact ht.ld.no_overlap (Frame.lt_of_get hX he) hlt.ne hgroup ⟨pc, he⟩ hj hoverlap
  · rw [(ha.cp i s hc).2.1] at hw
    cases hw

end
end PTX.Kernels.TmlFa4Fwd.Proof.Protocol
