-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.MmaEvents
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
import Kernels.Fp16Gemm8192.Proof.Ref.MmaDiscipline
import Kernels.Fp16Gemm8192.Proof.Ref.MmaV5
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueV5
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Lemmas.V5.NotEvent

public section

/-! # The MMA warps' commits and their specifications

An MMA thread commits to slot `s`'s empty barrier in its own CTA once for each trip that uses
slot `s`, after its four MMAs, and commits to its accumulator-full barrier after its last trip.
The prologue commits to nothing. These facts give each commit's specification (`Mma.accSpec`,
with `Mma.commitSpec` in `MmaEvents`) and tell which sites commit at all. The counts of the
commits are in `MmaCounts`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- Slot `s`'s empty barrier in thread `g`'s CTA. -/
abbrev emptyAt (L : Launch) (g : Nat) (s : Fin 4) : Loc :=
  ⟨.shared, g / L.block, L.sharedBase + 40 + 8 * s.val⟩

theorem emptyAt_eq_iff {L : Launch} {g : Nat} {s s' : Fin 4} :
    emptyAt L g s = emptyAt L g s' ↔ s = s' := by
  constructor
  · intro h
    have h' := congrArg Loc.addr h
    simp only at h'
    exact Fin.ext (by omega)
  · rintro rfl
    rfl

/-- The accumulator-full barrier of the MMA warp of parity `w % 2` is not an empty barrier. -/
theorem accLoc_ne_emptyAt (L : Launch) (g w : Nat) (s : Fin 4) :
    (⟨.shared, g / L.block, L.sharedBase + 8 * (w % 2) + 72⟩ : Loc) ≠ emptyAt L g s := by
  intro h
  have h' := congrArg Loc.addr h
  simp only at h'
  have := s.isLt
  omega

theorem commitsTo_of_commitSpec {L : Launch} {g : Nat} {e : Event} {s s' : Fin 4}
    (hk : e.kind = .tc (.commit (Mma.commitSpec L g s'))) :
    commitsTo (emptyAt L g s) e = decide (s' = s) := by
  rw [commitsTo_of_kind hk]
  exact decide_eq_decide.mpr emptyAt_eq_iff

/-- Whether an instruction is a Tensor Core commit. -/
@[expose]
def commitOp (op : Op) : Bool :=
  decide (opEventClass op = .tcCommit)

theorem commitsTo_of_notCommit {m : Loc} {e : Event}
    (h : ∀ sp, e.kind ≠ .tc (.commit sp)) : commitsTo m e = false := by
  unfold commitsTo
  split
  · rename_i hk
    exact (h _ hk).elim
  · rfl

theorem commits_snoc (m : Loc) (es : List Event) (e : Event) :
    (es ++ [e]).countP (commitsTo m) = es.countP (commitsTo m) +
      if commitsTo m e then 1 else 0 := by
  simp only [List.countP_append, List.countP_singleton]

theorem okPoll_of_kind {m : Loc} {e : Event} {k : TcKind} (hk : e.kind = .tc k) :
    okPoll m e = false := by
  simp [okPoll, sourceWaitSuccess, hk]

theorem notCommit_of_commitOp {L : Launch} {g pc : Nat} {t : TState} {op : Op}
    {e : Event} {o : Option TState} (hop : commitOp op = false)
    (hf : Fires pc (eventTmpl Prod L g t op) e o) :
    ∀ sp, e.kind ≠ .tc (.commit sp) := by
  intro sp hk
  have hclass := fires_eventClass hf
  rw [hk] at hclass
  have hc : opEventClass op = .tcCommit := by
    cases h : opEventClass op <;> simp [h, EventInClass] at hclass
    rfl
  simp [commitOp, hc] at hop

namespace Prologue

open Cert.Shard0

/-- No prologue instruction is a Tensor Core commit. -/
theorem code_commitOp (s : Site) {ins : Instr} (hc : kernel.code[s.pc]? = some ins) :
    commitOp ins.op = false := by
  cases s with
  | shfl => obtain rfl := Option.some.inj (hc.symm.trans code_shfl_0); rfl
  | elect => obtain rfl := Option.some.inj (hc.symm.trans code_elect_0); rfl
  | init i => obtain rfl := Option.some.inj (hc.symm.trans (code_init i)); rfl
  | alloc => obtain rfl := Option.some.inj (hc.symm.trans code_tc_0); rfl
  | allocWrite => obtain rfl := Option.some.inj (hc.symm.trans code_tc_0); rfl
  | warpBar => obtain rfl := Option.some.inj (hc.symm.trans code_bar_0); rfl
  | fence => obtain rfl := Option.some.inj (hc.symm.trans code_fence_0); rfl
  | fenceInit => obtain rfl := Option.some.inj (hc.symm.trans code_fence_1); rfl
  | arrive => obtain rfl := Option.some.inj (hc.symm.trans code_bar_1); rfl
  | wait => obtain rfl := Option.some.inj (hc.symm.trans code_bar_2); rfl
  | setMaxReg => obtain rfl := Option.some.inj (hc.symm.trans code_setMaxReg_0); rfl
  | roleElect => obtain rfl := Option.some.inj (hc.symm.trans code_elect_1); rfl

/-- A prologue event fires no commit event. -/
theorem notCommit_fires {L : Launch} {g : Nat} {t : TState} (s : Site) {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Prod L g t ins.op) e o) : ∀ sp, e.kind ≠ .tc (.commit sp) :=
  notCommit_of_commitOp (code_commitOp s hc) hf

end Prologue

namespace Mma

open Cert.Shard3 Cert.Shard4

/-- Whether the MMA thread's site commits to an mbarrier: a slot's commit or the accumulator
commit. -/
@[expose]
def Site.commits : Site → Bool
  | .commit _ | .accCommit => true
  | _ => false

/-- Whether the MMA thread has polled slot `s`'s full barrier in the current trip and not yet
committed for it: the MMAs and the commit of slot `s`. -/
@[expose]
def pendingCommit (m : D) (s : Fin 4) : Bool := match m.site with
  | .mma s' _ | .commit s' => decide (s' = s)
  | _ => false

/-- The instruction at a site that is not a commit is not a Tensor Core commit. -/
theorem code_commitOp (s : Site) (hs : s.commits = false) {ins : Instr}
    (hc : kernel.code[s.pc]? = some ins) : commitOp ins.op = false := by
  cases s with
  | elect => obtain rfl := Option.some.inj (hc.symm.trans code_elect_3); rfl
  | clcWait => obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_15); rfl
  | clcLoad => obtain rfl := Option.some.inj (hc.symm.trans code_load_2); rfl
  | clcStatus => obtain rfl := Option.some.inj (hc.symm.trans code_clc_5); rfl
  | clcFirst => obtain rfl := Option.some.inj (hc.symm.trans code_clc_6); rfl
  | clcFence => obtain rfl := Option.some.inj (hc.symm.trans code_fence_4); rfl
  | ack => obtain rfl := Option.some.inj (hc.symm.trans code_mbarArrive_11); rfl
  | accWait => obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_16); rfl
  | full s =>
    obtain ⟨_, hcs⟩ := code_full_site s
    obtain rfl := Option.some.inj (hc.symm.trans hcs)
    rfl
  | mma s j =>
    obtain rfl := Option.some.inj (hc.symm.trans (code_mma_site s j))
    rfl
  | commit _ => simp [Site.commits] at hs
  | accCommit => simp [Site.commits] at hs
  | exitArrive => obtain rfl := Option.some.inj (hc.symm.trans code_bar_20); rfl
  | exitWait => obtain rfl := Option.some.inj (hc.symm.trans code_bar_21); rfl
  | exit => obtain rfl := Option.some.inj (hc.symm.trans code_exit_0); rfl

/-- An MMA site that is not a commit fires no commit event. -/
theorem notCommit_fires {L : Launch} {g : Nat} {t : TState} (s : Site) (hs : s.commits = false)
    {ins : Instr} {e : Event} {o : Option TState} (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Prod L g t ins.op) e o) : ∀ sp, e.kind ≠ .tc (.commit sp) :=
  notCommit_of_commitOp (code_commitOp s hs hc) hf

/-- The accumulator commit resolves to `accSpec`. -/
theorem accCommit_spec {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .accCommit) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨d.site.pc, .tc (.commit (accSpec L g d.w))⟩ :=
  (accCommit_event_v5 hpre hg hs h hc hf).1

/-- The accumulator commit notifies the accumulator-full barrier of its warp's parity. -/
theorem accCommit_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .accCommit) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ sp, e = ⟨d.site.pc, .tc (.commit sp)⟩ ∧
      sp.mbar = ⟨.shared, g / L.block, L.sharedBase + 8 * (d.w % 2) + 72⟩ :=
  ⟨_, accCommit_spec hpre hg hs h hc hf, rfl⟩

end Mma

end
end PTX.Kernels.Fp16Gemm8192.Proof
