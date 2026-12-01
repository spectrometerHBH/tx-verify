-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.ConversionRuns
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Kernels.FlashKdaFwd.Proof.Cert.Paths1
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Lemmas.V5.Step.OutRun

/-! # Conversion scalar run correctness -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

open PTX PTX.Flow

noncomputable section

private theorem narrowStep {L : Launch} {g pc a d : Nat} {v : Value}
    (hc : kernel.code[pc]? = some ⟨none, .cvt (Rules.narrowC d a)⟩) :
    SegD kernel Assumptions.all L g 1 pc [(a, v)] (pc + 1)
      [(d, okVal (.bits 32 0) (Rules.narrowV v))]
      ((∃ w, Rules.narrowV v = .ok w) ∧ True) := by
  intro t ht
  have he := Rules.exec_narrow (L := L) (g := g) (d := d) ht.2.2.2.2.1
  have hs := PTX.V5.Step.localStep_or_dead (A := Assumptions.all) (L := L) (g := g)
    hc ht.1 ht.2.2.2.1 rfl
  rw [he] at hs
  cases hv : Rules.narrowV v with
  | ok w =>
    have hstep : Tau kernel Assumptions.all L g t (PTX.next (setReg t d w)) := by
      simpa [hv, Except.map] using hs
    refine ⟨fun _ => ⟨PTX.next (setReg t d w), ?_, ?_⟩, ?_⟩
    · exact congrArg (fun s => s.bind (PTX.run kernel Assumptions.all L g 0))
        (PTX.V5.Core.tauStep_iff.mpr hstep)
    · exact ⟨congrArg (· + 1) ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
        by simp [PTX.next, setReg, okVal], trivial⟩
    · exact fun h => False.elim (h ⟨⟨w, rfl⟩, trivial⟩)
  | error f =>
    refine ⟨?_, fun _ => ?_⟩
    · rintro ⟨⟨w, hw⟩, _⟩
      cases hw
    · simp only [hv, Except.map] at hs
      obtain ⟨u, fault, hrun, hout⟩ := hs
      exact ⟨u, fault, hrun, hout⟩

public section

theorem r427_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 1 427 (r427_facts0 V) 428 (r427_facts1 V) (r427_cond V) :=
  narrowStep (cert_code% 427)

theorem r444_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 1 444 (r444_facts0 V) 445 (r444_facts1 V) (r444_cond V) :=
  narrowStep (cert_code% 444)

theorem r474_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 1 474 (r474_facts0 V) 475 (r474_facts1 V) (r474_cond V) :=
  narrowStep (cert_code% 474)

theorem r491_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 1 491 (r491_facts0 V) 492 (r491_facts1 V) (r491_cond V) :=
  narrowStep (cert_code% 491)

theorem r514_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 1 514 (r514_facts0 V) 515 (r514_facts1 V) (r514_cond V) :=
  narrowStep (PTX.V5.Cert.codeTable_at Paths1.path_load_generic_4_to_store_4_ok (i := 0) rfl)

theorem r531_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 1 531 (r531_facts0 V) 532 (r531_facts1 V) (r531_cond V) :=
  narrowStep (cert_code% 531)

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
