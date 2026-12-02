-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module
import Mathlib.Tactic.IntervalCases

public import Kernels.InklingRelDecode.Proof.Lib.LaneWords
public import Kernels.InklingRelDecode.Proof.Lib.WindowEntry
import Kernels.InklingRelDecode.Proof.Cert.Shard5

/-! ## Softmax.Export.EpiChain -/

section

/-! # The epilogue's load and the shuffle before it

The wait for the accumulator load (pc 2608) follows the load (pc 2607) directly, which writes its
words into the registers 1763 to 1826 and keeps the others; the load follows the shuffle of pc
2603 and three local steps that write the registers 1827 to 1830, not 1761. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof PTX.Assumption Lib

variable {L : Launch} {g : Nat}

set_option maxRecDepth 100000

/-- A listed register holds the value at its position, when the registers are distinct. -/
private theorem setRegs_get : ∀ (ds : List Nat) (vs : List Value) (t : TState) (p : Nat) (r : Nat)
    (v : Value), ds.Nodup → ds[p]? = some r → vs[p]? = some v →
      (setRegs t ds vs).regs r = some v
  | [], _, _, _, _, _, _, hr, _ => by simp at hr
  | _ :: _, [], _, _, _, _, _, _, hv => by simp at hv
  | d :: ds, v' :: vs, t, 0, r, v, hnd, hr, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hv
    rw [← hr, ← hv]
    show (setRegs (setReg t d v') ds vs).regs d = some v'
    rw [EventFrame.setRegs_regs_of_not_mem (List.nodup_cons.mp hnd).1]
    simp [setReg]
  | d :: ds, v' :: vs, t, p + 1, r, v, hnd, hr, hv => by
    simp only [List.getElem?_cons_succ] at hr hv
    exact setRegs_get ds vs (setReg t d v') p r v (List.nodup_cons.mp hnd).2 hr hv

public theorem fires_tcWaitLd_next {A : List Assumption} {t u : TState} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t .tcWaitLd) e (some u)) : u = PTX.next t := by
  simp only [eventTmpl, tcTmpl, ofExec, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hf
  by_cases hb : L.block % 32 = 0 <;> simp [hb, Fires] at hf
  exact hf.2

private def ldWin : List (Nat × Nat) := [(2608, 2608)]

private theorem ld_fwd : fwdOk ldWin [] = true := by decide +kernel
private theorem ld_enter : enterOk ldWin 0 = true := by decide +kernel
private theorem ld_zero : inS ldWin 0 = false := by decide +kernel
private theorem ld_events : ∀ q ∈ entryEvents ldWin, q = 2607 ∨ q = 2608 := by decide +kernel
/-- **The wait for the accumulator load comes right after the load**: the state before it is the
state after the load, which wrote the words into the registers 1763 to 1826. -/
public theorem after_ld {X : Execution} {s : TState} (hl : Iface.LaneState L X g s)
    (hpc : s.pc = 2608) :
    ∃ k a vals sh s', X.get (g, k) = some ⟨2607, .tc (.ld a vals sh)⟩ ∧ Iface.LaneState L X g s' ∧
      s'.pc = 2607 ∧ vals.length = 64 ∧ (∀ j, j < 64 → s.regs (1763 + j) = vals[j]?) ∧
      s.regs 1761 = s'.regs 1761 := by
  have hin : inS ldWin s.pc = true := by simp [inS, ldWin, hpc]
  obtain ⟨k, e, t0, hk, hr1, -, hev, hin0, hrt, -⟩ := lane_set ld_fwd ld_enter ld_zero hl hin
  obtain ⟨s', hls, hes⟩ := lane_pre hk hr1
  have hspc := EventFrame.estep_source_pc hes
  have h0 : t0.pc = 2608 := by simp [inS, ldWin] at hin0; omega
  obtain ⟨ins, hc, hnl, hf⟩ := EventFrame.estep_event_source hes
  rcases ld_events e.pc (by simpa [entryEvents] using hev) with h | h
  · have hs' : s'.pc = 2607 := by omega
    rw [hs', (show kernel.code[2607]? = _ from (code_at% 2607))] at hc
    obtain rfl := (Option.some.inj hc).symm
    have hw : Assumptions.all.any (·.tcLdWait s'.pc) = false := by rw [hs']; decide +kernel
    obtain ⟨a, vals, hlen, rfl, ht0⟩ := V5.Core.fires_tcLd (fun s => by simp) hf hw
    have hss : t0 = s := by
      rcases Relation.ReflTransGen.cases_head hrt with h1 | ⟨c1, hc1, -⟩
      · exact h1
      · exact absurd hc1 (no_tau_at_event (by rw [h0]; exact (code_at% 2608)) rfl)
    subst hss
    rw [hs'] at hk
    have hlen' : vals.length = 64 := by simpa using hlen
    refine ⟨k, a, vals, _, s', hk, hls, hs', hlen', fun j hj => ?_, ?_⟩
    · obtain ⟨v, hv⟩ : ∃ v, vals[j]? = some v :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [ht0, hv]
      refine setRegs_get _ vals _ j _ v (by decide) ?_ hv
      interval_cases j <;> rfl
    · rw [ht0, EventFrame.setRegs_regs_of_not_mem (r := 1761) (by decide)]
      rfl
  · exfalso
    have hs' : s'.pc = 2608 := by omega
    rw [hs', (show kernel.code[2608]? = _ from (code_at% 2608))] at hc
    obtain rfl := (Option.some.inj hc).symm
    have := fires_tcWaitLd_next hf
    rw [this] at h0
    simp [PTX.next] at h0
    omega

private def shWin : List (Nat × Nat) := [(2604, 2607)]

private theorem sh_fwd : fwdOk shWin [1761] = true := by decide +kernel
private theorem sh_enter : enterOk shWin 0 = true := by decide +kernel
private theorem sh_zero : inS shWin 0 = false := by decide +kernel
private theorem sh_events : ∀ q ∈ entryEvents shWin, q = 2603 ∨ q = 2607 := by decide +kernel
private theorem sh_keep : (match kernel.code[2603]? with
    | some ins => [1761].all (fun r => !(EventFrame.eventWrites ins.op).contains r)
    | none => true) = true := by decide +kernel

/-- **The register 1761 is the one before the shuffle of pc 2603** at the load of pc 2607. -/
public theorem before_ld {X : Execution} {s : TState} (hl : Iface.LaneState L X g s)
    (hpc : s.pc = 2607) :
    ∃ s', Iface.LaneState L X g s' ∧ s'.pc = 2603 ∧ s.regs 1761 = s'.regs 1761 := by
  have hin : inS shWin s.pc = true := by simp [inS, shWin, hpc]
  obtain ⟨k, e, t0, hk, hr1, -, hev, hin0, hrt, hkeep⟩ :=
    lane_set sh_fwd sh_enter sh_zero hl hin
  obtain ⟨s', hls, hes⟩ := lane_pre hk hr1
  have hspc := EventFrame.estep_source_pc hes
  obtain ⟨ins, hc, hnl, hf⟩ := EventFrame.estep_event_source hes
  rcases sh_events e.pc (by simpa [entryEvents] using hev) with h | h
  · have hs' : s'.pc = 2603 := by omega
    refine ⟨s', hls, hs', ?_⟩
    rw [hkeep 1761 (by simp), estep_keeps hes ins hc 1761]
    have := sh_keep
    rw [← hs'] at this
    rw [hc] at this
    simpa using List.all_eq_true.mp this 1761 (by simp)
  · exfalso
    have hs' : s'.pc = 2607 := by omega
    rw [hs', (show kernel.code[2607]? = _ from (code_at% 2607))] at hc
    obtain rfl := (Option.some.inj hc).symm
    have hw : Assumptions.all.any (·.tcLdWait s'.pc) = false := by rw [hs']; decide +kernel
    obtain ⟨a, vals, hlen, rfl, ht0⟩ := V5.Core.fires_tcLd (fun s => by simp) hf hw
    rw [ht0, EventFrame.setRegs_pc] at hin0
    simp [inS, shWin, PTX.next, hs'] at hin0
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
