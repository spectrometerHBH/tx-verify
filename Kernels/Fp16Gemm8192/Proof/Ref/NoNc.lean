-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Support.AssumptionFacts
public import Kernels.Fp16Gemm8192.Proof.Ref.Machine
import Lemmas.V5.NotEvent
public import Lemmas.V5.Frame
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst

public section

/-! # The kernel performs no non-coherent read

The kernel's read sites accept coherent loads. No event of a followed thread is a non-coherent
read (`no_nc`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

private theorem mem_load_form {a : MemAccess} {k : NextKind}
    (hload : a.kind = .load) (hk : kindOp k (.mem a) = true) :
    (a.sem = .weak ∨ a.sem = .acquire) ∧ a.nc = false := by
  obtain ⟨kind, _, sem, _, _, _, _, nc, _, _, _, _, _⟩ := a
  cases hload
  cases k <;> cases sem <;> cases nc <;> simp [kindOp] at hk ⊢

/-- No event of a followed thread is a non-coherent read. -/
theorem no_nc {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat} {e : Event}
    {d : ThreadD} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some d)) {a : Acc} {bs : List (Option Byte)} :
    e.kind ≠ .nc a bs := by
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ := Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  intro hnc
  have hcls := fires_eventClass hfire
  rw [hnc] at hcls
  have hload : opEventClass ins.op = .load := by
    cases h : opEventClass ins.op <;> simp [h, EventInClass] at hcls
    rfl
  have hsite := site_kindOp d hc
  cases hop : ins.op <;> simp [hop, opEventClass] at hload
  case warp w =>
    cases hkind : w.kind <;> simp [hkind] at hload
    cases ‹VoteMode› <;> simp_all
  case fence f => cases f <;> simp at hload
  case mem ma =>
    have hkind : ma.kind = .load := by
      cases hm : ma.kind <;> simp [hm] at hload ⊢
    rw [hop] at hsite hfire
    obtain ⟨hsem, hnc'⟩ := mem_load_form hkind hsite
    rcases eventTmpl_opTmpl (A := Prod) (L := L) (g := g) (t := t) (.mem ma) with
      ⟨f, ht⟩ | hev
    · rw [ht] at hfire
      rw [hfire.1] at hnc
      cases hnc
    · obtain ⟨r, c, ht⟩ : ∃ r c, eventTmpl Prod L g t (.mem ma) = .read r c := by
        rcases hsem with hsem | hsem
        · obtain ⟨r, c, ht, -⟩ := (by simpa only [OpEv, hkind, hsem, hnc'] using hev :
            ∃ r c, eventTmpl Prod L g t (.mem ma) = .read r c ∧ r.acquire = false)
          exact ⟨r, c, ht⟩
        · simpa only [OpEv, hkind, hsem, hnc'] using hev
      rw [ht] at hfire
      obtain ⟨_, _, he', _⟩ := hfire
      rw [he'] at hnc
      cases hnc

end

end PTX.Kernels.Fp16Gemm8192.Proof
