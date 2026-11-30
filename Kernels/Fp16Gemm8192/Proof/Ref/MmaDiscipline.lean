-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Lemmas.Flow.Polls
public import Lemmas.Flow.TraceInduction
import Kernels.Fp16Gemm8192.Proof.Ref.MmaV5
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4

public section
/-! # The MMA warps' polls: their sites, their events and the parities of their polls

An MMA thread polls at three sites: slot `s`'s full barrier at each slot of a trip (with the trip's
parity `fp`), its accumulator-empty barrier (with `ap`) and the CLC response barrier. `polledFull`
is the parity of the thread's successful polls on a slot's full barrier, which `Mma.Counts` keeps.
The events of these sites are `clcWait_event`, `accWait_event` and `MmaEvents.full_event`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.Flow

noncomputable section

namespace Mma

open Cert.Shard3 Cert.Shard4

/-- The CLC poll names the CTA's CLC barrier. -/
theorem clcWait_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcWait)
    (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ p ok acq sc, p % 2 = d.cp % 2 ∧
      e = ⟨d.site.pc, .wait ⟨.shared, g / L.block, L.sharedBase + 104⟩ p ok acq sc⟩ := by
  obtain ⟨p, ok, sc, hp, he⟩ := clcWait_event_v5_raw hpre hs h hc hf
  exact ⟨p, ok, true, sc, hp, he⟩

/-- The accumulator poll names the thread's accumulator-empty barrier and polls with `ap`. -/
theorem accWait_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .accWait)
    (hi : Inv d) (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨d.site.pc,
      .wait ⟨.shared, g / L.block, L.sharedBase + 8 * (d.w % 2) + 88⟩ d.ap ok acq sc⟩ := by
  obtain ⟨ok, sc, he⟩ := accWait_event_v5 hpre hs hi h hc hf
  exact ⟨ok, true, sc, he⟩

/-- Whether the MMA thread polls at site `s`. -/
@[expose]
def Site.polls : Site → Bool
  | .full _ | .clcWait | .accWait => true
  | _ => false

/-- The instruction at every other site is not a poll. -/
theorem code_notPoll (s : Site) (hs : s.polls = false) {ins : Instr}
    (hc : kernel.code[s.pc]? = some ins) : ∀ p b off par a sc, ins.op ≠
      .mbarWait p b off par a sc := by
  intro p b off par a sc hop
  cases s with
  | full _ | clcWait | accWait => simp [Site.polls] at hs
  | elect => obtain rfl := Option.some.inj (hc.symm.trans code_elect_3); cases hop
  | clcLoad => obtain rfl := Option.some.inj (hc.symm.trans code_load_2); cases hop
  | clcStatus => obtain rfl := Option.some.inj (hc.symm.trans code_clc_5); cases hop
  | clcFirst => obtain rfl := Option.some.inj (hc.symm.trans code_clc_6); cases hop
  | clcFence => obtain rfl := Option.some.inj (hc.symm.trans code_fence_4); cases hop
  | ack => obtain rfl := Option.some.inj (hc.symm.trans code_mbarArrive_11); cases hop
  | mma s j =>
    obtain rfl := Option.some.inj (hc.symm.trans (code_mma_site s j))
    cases hop
  | commit s =>
    obtain rfl := Option.some.inj (hc.symm.trans (code_commit_site s))
    cases hop
  | accCommit => obtain rfl := Option.some.inj (hc.symm.trans code_tc_5); cases hop
  | exitArrive => obtain rfl := Option.some.inj (hc.symm.trans code_bar_20); cases hop
  | exitWait => obtain rfl := Option.some.inj (hc.symm.trans code_bar_21); cases hop
  | exit => obtain rfl := Option.some.inj (hc.symm.trans code_exit_0); cases hop

/-- Whether slot `s` has been polled in the current trip. -/
@[expose]
def past (site : Site) (s : Fin 4) : Bool :=
  match site with
  | .full s' => decide (s.val < s'.val)
  | .mma s' _ | .commit s' => decide (s.val ≤ s'.val)
  | _ => false

/-- The successful polls on slot `s`'s full barrier, modulo 2 (none before the election). -/
@[expose]
def polledFull (d : D) (s : Fin 4) : Nat :=
  match d.site with
  | .elect => 0
  | site => d.fp + if past site s then 1 else 0

/-- Whether the thread has left (or never entered) the task loop. -/
@[expose]
def Site.done : Site → Bool
  | .exitArrive | .exitWait | .exit => true
  | _ => false

/-- Slot `s`'s full barrier in thread `g`'s CTA. -/
abbrev fullOf (L : Launch) (g : Nat) (s : Fin 4) : Loc :=
  ⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩

theorem fullOf_eq {L : Launch} {g : Nat} {s s' : Fin 4} : fullOf L g s = fullOf L g s' ↔ s = s' :=
    by
  constructor
  · intro h
    have : L.sharedBase + 8 + 8 * s.val = L.sharedBase + 8 + 8 * s'.val := congrArg Loc.addr h
    exact Fin.ext (by omega)
  · rintro rfl; rfl

end Mma

theorem Prologue.next_mma {L : Launch} {g : Nat} {p : Prologue.D} {e : Event} {m : Mma.D}
    (hn : Prologue.next L g p e = some (some (.inr (.mma m)))) :
    m.site = .elect ∨ m.site = .exitArrive := by
  unfold Prologue.next at hn
  repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Sum.inr.injEq,
    Prologue.Role.mma.injEq] at hn)
  all_goals (try subst hn)
  all_goals simp_all [Prologue.mmaStart]

end
end PTX.Kernels.Fp16Gemm8192.Proof
