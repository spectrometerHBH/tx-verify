-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Inputs
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Query.LagTma
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Export.Elect
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Close.Lag
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Coord.LagFree
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Coord.LagReady
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Dequant.Lag
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Query.LagMma
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Query.LagRest
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Score.LagQk
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Raw.LagFree
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Raw.LagReady
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Bar0
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Elect
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Score.LagSo
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Score.LagSv

public section
-- Merged from QTmaPoll.lean
/-! # Progress class: the failed poll of `qTma` (pc 1931)

A failed poll at pc 1931 is, by the mbarrier rows of the execution that performs it, the MMA
lane's poll of its CTA's `qTma` with parity 0 (`MbarRow.MmaUse.qWait`). The channel blocks it
(`qTma_blk`: an open tensor load), the object's records being fault-free by safety, and the MMA
lane's wait-step row `mma_wait` steps it. Inputs: `Top.Inputs` (`mbar`, `init`, `bar0`); one
MMA lane per CTA is `mmaOne`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- The records of an object of a safe launch's consistent execution are fault-free. -/
theorem Prog.fault_free (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (l : Loc) :
    ∀ r ∈ X.objects l, r.fault = none := by
  intro r hr
  cases hf : r.fault with
  | none => rfl
  | some f =>
    exact (hs.2 X hX (.inr (.inr (.inr (.inr (.inr (.inl (.inl ⟨l, r, hr, by simp [hf]⟩))))))))
      |>.elim

/-- **The failed poll of `qTma` steps.** -/
theorem Prog.qTmaPoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.qTmaSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.qTmaSites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, -, he⟩ := hn'
  have hg := hn.lt
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, h⟩ |
    ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · cases h with
    | qWait _ hl hk _ =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, rfl, -, -, rfl⟩ := hk
      subst hl
      obtain ⟨-, hblk⟩ := qTma_blk hp hmax.1 hFw (fun Y hY => hIn.mbar hp Y hY (hF Y hY))
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw) (mmaOne hp hmax.1 hFw)
        (Prog.fault_free hs hmax.1 _) hn
      exact mma_wait hp hFw hmax (Sched.safe_noUb (hs.2 X hmax.1)) hpd hrel
        (by decide) hn hblk
    | qLoad hpc _ _ => simp [qLoadPcs] at hpc
    | qArrive hpc _ _ | qCommit hpc _ _ | qCopyWait hpc _ _ _ | kvWait hpc _ _
    | qkCommit hpc _ _ | soWait hpc _ _ | svCommit hpc _ _ => simp at hpc
  · simp only [TmaAt] at hw; omega
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from ClosePoll.lean
/-! # Progress class: the TMA lane's failed poll of `lastStoreDone` (pc 2209)

A failed poll at pc 2209 is, by the mbarrier rows of the execution that performs it, the TMA
lane's first poll of its CTA's `lastStoreDone` with parity 0 (`MbarRow.TmaUse.lastWait`). The
channel blocks it (`lastStore_blk`: a warpgroup-0 lane that has not arrived lags behind the
waiter on the time table), the object's records being fault-free by safety, and the TMA lane's
wait-step row `tma_wait` steps it. Inputs: `Top.Inputs` (`mbar`, `init`, `bar0`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The TMA lane's failed poll of `lastStoreDone` steps.** -/
theorem Prog.closePoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.closeSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.closeSites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ |
    ⟨hw, h⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · simp only [MmaAt] at hw; omega
  · cases h with
    | lastWait _ hl hk _ =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, rfl, -, -, rfl⟩ := hk
      subst hl
      have hblk := lastStore_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw)
        (Sched.safe_noUb (hs.2 X hmax.1)) (Prog.fault_free hs hmax.1 _) hn
      exact tma_wait hp hFw hmax (Sched.safe_noUb (hs.2 X hmax.1)) hpd hrel
        (by decide) hn hblk
    | rawLoad hpc _ _ => simp [rawLoadPcs] at hpc
    | qWait hpc _ _ _ | coordWait hpc _ _ | freeWait hpc _ _ | rawArrive hpc _ _
    | coordFree hpc _ _ => simp at hpc
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from CoordFreePoll.lean
/-! # Progress class: an index lane's failed poll of `coordFree` (pcs 2446, 2534)

A failed poll at pc 2446 or 2534 is, by the mbarrier rows of the execution that performs it, an
index lane's poll of its CTA's `coordFree j` with the parity of its successful polls plus one
(`MbarRow.IndexUse.freeWait`). The channel blocks it (`coordFree_blk`: a consumer of the ring,
warpgroup 0's lane or the CTA's TMA producer, short of the use lags behind the waiter on the
time table; before the first successful poll the object is in phase 0), the object's records
being fault-free by safety, and the index lane's wait-step row (`index_wait`) steps it. Inputs:
`Top.Inputs` (`mbar`, `init`, `bar0`; the ring's proved counts `Inputs.coord`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **An index lane's failed poll of `coordFree` steps.** -/
theorem Prog.coordFreePoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.coordFreeSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.coordFreeSites, List.mem_cons, List.not_mem_nil, or_false] at hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  have hub := Sched.safe_noUb (hs.2 X hmax.1)
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ |
    ⟨hw, -⟩ | ⟨hw, h⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · simp only [MmaAt] at hw; omega
  · simp only [TmaAt] at hw; omega
  · cases h with
    | freeWait hpc' hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      rw [htk] at hl hq
      subst hl
      have hblk := coordFree_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw) (hIn.coord hp X hmax.1 hFw)
        hub hpc' (Prog.fault_free hs hmax.1 _) hq hrel hn
      exact index_wait hp hFw hmax hub hpd hrel hw.2 hn hblk
    | readyArrive hpc' _ _ => simp only at hpc'; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from CoordReadyPoll.lean
/-! # Progress class: a consumer's failed poll of `coordReady` (pcs 264, 2234)

A failed poll at pc 264 or 2234 is, by the mbarrier rows of the execution that performs it, a
warpgroup-0 lane's (`MbarRow.Wg0Use.coordReady`) or the TMA lane's (`MbarRow.TmaUse.coordWait`)
poll of its CTA's `coordReady j` with the parity of its successful polls. The channel blocks it
(`coordReady_blk`: an index lane short of the use lags behind the waiter on the time table), the
object's records being fault-free by safety, and the lane's wait-step row (`wg0_wait`,
`tma_wait`) steps it. Inputs: `Top.Inputs` (`mbar`, `init`, `bar0`; the ring's proved counts
`Inputs.coord`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **A consumer's failed poll of `coordReady` steps.** -/
theorem Prog.coordReadyPoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.coordReadySites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  have hub := Sched.safe_noUb (hs.2 X hmax.1)
  have hblk := fun {pc : Nat} {s : Fin 4} (hc : pc = 264 ∧ warp L g < 4 ∨ pc = 2234)
      (hq : q = PTX.Flow.okPolls (loc L g (.coordReady s)) (X.tr g) % 2)
      (hn : Sched.NextEv L kernel Assumptions.all m X g
        ⟨pc, .wait (loc L g (.coordReady s)) q false true sc⟩) =>
    coordReady_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw) (hIn.initRows hp X hmax.1 hFw)
      (hIn.bar0 hp X hmax.1 hFw) (hIn.coord hp X hmax.1 hFw) hub hc
      (Prog.fault_free hs hmax.1 _) hq hrel hn
  simp only [Prog.coordReadySites, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, h⟩ | ⟨hw, -⟩ |
    ⟨hw, h⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · cases h with
    | coordReady _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      rw [htk] at hl hq
      subst hl
      rcases hpc with rfl | rfl
      · exact wg0_wait hp hFw hmax hub hpd hrel (by decide) hn
          (hblk (.inl ⟨rfl, hw.1⟩) hq hn)
      · simp only [Wg0At] at hw; omega
    | lastStore hpc' _ _ | qkDone hpc' _ _ | coordFree hpc' _ _ | soReady hpc' _ _
    | svDone hpc' _ _ => simp only at hpc'; omega
  · simp only [MmaAt] at hw; omega
  · cases h with
    | coordWait _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      rw [htk] at hl hq
      subst hl
      rcases hpc with rfl | rfl
      · simp only [TmaAt] at hw; omega
      · exact tma_wait hp hFw hmax hub hpd hrel (by decide) hn (hblk (.inr rfl) hq hn)
    | rawLoad hpc' _ _ =>
      simp only at hpc'
      rcases hpc with rfl | rfl <;> simp [rawLoadPcs] at hpc'
    | qWait hpc' _ _ _ | lastWait hpc' _ _ _ | freeWait hpc' _ _ | rawArrive hpc' _ _
    | coordFree hpc' _ _ => simp only at hpc'; omega
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from DequantReadyPoll.lean
/-! # Progress class: the MMA lane's failed poll of `dequantReady` (pc 2012)

A failed poll at pc 2012 is, by the mbarrier rows of the execution that performs it, the MMA
lane's poll of its CTA's `dequantReady j` with the parity of its successful polls
(`MbarRow.MmaUse.kvWait`). The channel blocks it (`dequantReady_blk`: a dequant lane short of the
use lags behind the waiter on the time table), the object's records being fault-free by safety,
and the MMA lane's wait-step row `mma_wait` steps it. Inputs: `Top.Inputs` (`mbar`, `init`,
`bar0`; the ring's proved rows `Inputs.dequant`, `Inputs.drTime`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The MMA lane's failed poll of `dequantReady` steps.** -/
theorem Prog.dequantReadyPoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.dequantReadySites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.dequantReadySites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, h⟩ |
    ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · cases h with
    | kvWait _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      rw [htk] at hl hq
      subst hl
      have hblk := dequantReady_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw) (hIn.dequant hp X hmax.1 hFw)
        (hIn.drTime hp X hmax.1 hFw)
        (Sched.safe_noUb (hs.2 X hmax.1)) (Prog.fault_free hs hmax.1 _) hq hn
      exact mma_wait hp hFw hmax (Sched.safe_noUb (hs.2 X hmax.1)) hpd hrel
        (by decide) hn hblk
    | qLoad hpc _ _ => simp [qLoadPcs] at hpc
    | qArrive hpc _ _ | qWait hpc _ _ _ | qCommit hpc _ _ | qCopyWait hpc _ _ _
    | qkCommit hpc _ _ | soWait hpc _ _ | svCommit hpc _ _ => simp at hpc
  · simp only [TmaAt] at hw; omega
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QUtccpPoll.lean
/-! # Progress class: the MMA lane's failed poll of `qUtccp` (pc 1983)

A failed poll at pc 1983 is, by the mbarrier rows of the execution that performs it, the MMA
lane's poll of its CTA's `qUtccp` with parity 0 (`MbarRow.MmaUse.qCopyWait`), right after its own
commit. The channel blocks it (`qUtccp_mmaBlk`: the commit's notification is undelivered while
the object's phase is even), the object's records being fault-free by safety, and the MMA lane's
wait-step row `mma_wait` steps it. Inputs: `Top.Inputs` (`mbar`, `init`, `bar0`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The MMA lane's failed poll of `qUtccp` steps.** -/
theorem Prog.qUtccpMmaPoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.qUtccpMmaSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.qUtccpMmaSites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, -, he⟩ := hn'
  have hg := hn.lt
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, h⟩ |
    ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · cases h with
    | qCopyWait _ hl hk _ =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, rfl, -, -, rfl⟩ := hk
      subst hl
      obtain ⟨hw4, hlo, hhi⟩ := hw
      have hblk := qUtccp_mmaBlk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw) (Prog.fault_free hs hmax.1 _)
        hw4 ⟨hlo, hhi⟩ hn
      exact mma_wait hp hFw hmax (Sched.safe_noUb (hs.2 X hmax.1)) hpd hrel
        (by decide) hn hblk
    | qLoad hpc _ _ => simp [qLoadPcs] at hpc
    | qWait hpc _ _ _ | qArrive hpc _ _ | qCommit hpc _ _ | kvWait hpc _ _
    | qkCommit hpc _ _ | soWait hpc _ _ | svCommit hpc _ _ => simp at hpc
  · simp only [TmaAt] at hw; omega
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QUtccpRestPoll.lean
/-! # Progress class: the TMA and dequant lanes' failed polls of `qUtccp` (pcs 2205, 2644)

A failed poll at pc 2205 or 2644 is, by the mbarrier rows of the execution that performs it, the
TMA lane's (`MbarRow.TmaUse.qWait`) or a dequant lane's (`MbarRow.DequantUse.qWait`) first poll
of its CTA's `qUtccp` with parity 0. The channel blocks it (`qUtccp_restBlk`: the MMA commit's
notification is undelivered, or the CTA's MMA producer has not committed and lags behind the
waiter on the time table), the object's records being fault-free by safety, and the lane's
wait-step row (`tma_wait`, `dequant_wait`) steps it. Inputs: `Top.Inputs` (`mbar`, `init`,
`bar0`; the waiters' slot facts `Inputs.query`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **A failed poll of `qUtccp` by the TMA or a dequant lane steps.** -/
theorem Prog.qUtccpRestPoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.qUtccpSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.qUtccpSites, List.mem_cons, List.not_mem_nil, or_false] at hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, -, he⟩ := hn'
  have hg := hn.lt
  have hub := Sched.safe_noUb (hs.2 X hmax.1)
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ |
    ⟨hw, h⟩ | ⟨hw, -⟩ | ⟨hw, h⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · simp only [MmaAt] at hw; omega
  · cases h with
    | qWait hpc' hl hk _ =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, rfl, -, -, rfl⟩ := hk
      subst hl
      simp only at hpc'
      subst hpc'
      exact tma_wait hp hFw hmax hub hpd hrel (by decide) hn
        (qUtccp_restBlk hp hmax.1 hFw (fun Y hY => hIn.mbar hp Y hY (hF Y hY))
          (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw)
          (hIn.query hp X hmax.1 hFw) hub (.inr (.inl ⟨hw, rfl⟩))
          (Prog.fault_free hs hmax.1 _) hrel hn)
    | rawLoad hpc' _ _ =>
      simp only at hpc'
      rcases hpc with rfl | rfl <;> simp [rawLoadPcs] at hpc'
    | lastWait hpc' _ _ _ | coordWait hpc' _ _ | freeWait hpc' _ _ | rawArrive hpc' _ _
    | coordFree hpc' _ _ => simp only at hpc'; omega
  · simp only [IndexAt] at hw; omega
  · cases h with
    | qWait hpc' hl hk _ =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, rfl, -, -, rfl⟩ := hk
      subst hl
      simp only at hpc'
      subst hpc'
      exact dequant_wait hp hFw hmax hub hpd hrel (by decide) hn
        (qUtccp_restBlk hp hmax.1 hFw (fun Y hY => hIn.mbar hp Y hY (hF Y hY))
          (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw)
          (hIn.query hp X hmax.1 hFw) hub (.inr (.inr ⟨hw, rfl⟩))
          (Prog.fault_free hs hmax.1 _) hrel hn)
    | rawWait hpc' _ _ | svWait hpc' _ _ | readyArrive hpc' _ _ | freeArrive hpc' _ _ =>
      simp only at hpc'; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from QkDonePoll.lean
/-! # Progress class: warpgroup 0's failed poll of `qkDone` (pc 272)

A failed poll at pc 272 is, by the mbarrier rows of the execution that performs it, a
warpgroup-0 lane's poll of its CTA's `qkDone j` with the parity of its successful polls
(`MbarRow.Wg0Use.qkDone`). The channel blocks it (`qkDone_blk`: an undelivered commit
notification, or the CTA's MMA producer short of the use lags behind the waiter on the time table;
the reuse paths from the score ring, `qkReach`), the object's records being fault-free by safety,
and warpgroup 0's wait-step row `wg0_wait` steps it. Inputs: `Top.Inputs` (`mbar`, `init`,
`bar0`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **Warpgroup 0's failed poll of `qkDone` steps.** -/
theorem Prog.qkDonePoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.qkDoneSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.qkDoneSites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, h⟩ | ⟨hw, -⟩ |
    ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · cases h with
    | qkDone _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      rw [htk] at hl hq
      subst hl
      have hblk := qkDone_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw)
        (Sched.safe_noUb (hs.2 X hmax.1)) hw (Prog.fault_free hs hmax.1 _) hq hrel hn
      exact wg0_wait hp hFw hmax (Sched.safe_noUb (hs.2 X hmax.1)) hpd hrel
        (by decide) hn hblk
    | lastStore hpc _ _ | coordReady hpc _ _ | coordFree hpc _ _ | soReady hpc _ _
    | svDone hpc _ _ => simp at hpc
  · simp only [MmaAt] at hw; omega
  · simp only [TmaAt] at hw; omega
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from RawFreePoll.lean
/-! # Progress class: the TMA lane's failed poll of `rawFree` (pc 2245)

A failed poll at pc 2245 is, by the mbarrier rows of the execution that performs it, the TMA
lane's poll of its CTA's `rawFree j` with the parity of its successful polls plus one
(`MbarRow.TmaUse.freeWait`). The channel blocks it (`rawFree_blk`: a dequant lane short of the
use lags behind the waiter on the time table), the object's records being fault-free by safety,
and the TMA lane's wait-step row `tma_wait` steps it. Inputs: `Top.Inputs` (`mbar`, `init`,
`bar0`; the raw ring's proved counts `Inputs.raw`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The TMA lane's failed poll of `rawFree` steps.** -/
theorem Prog.rawFreePoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.rawFreeSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.rawFreeSites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ |
    ⟨hw, h⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · simp only [MmaAt] at hw; omega
  · cases h with
    | freeWait _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      rw [htk] at hl hq
      subst hl
      have hblk := rawFree_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw) (hIn.raw hp X hmax.1 hFw)
        (Sched.safe_noUb (hs.2 X hmax.1)) (Prog.fault_free hs hmax.1 _) hq hn
      exact tma_wait hp hFw hmax (Sched.safe_noUb (hs.2 X hmax.1)) hpd hrel
        (by decide) hn hblk
    | rawLoad hpc _ _ => simp [rawLoadPcs] at hpc
    | qWait hpc _ _ _ | lastWait hpc _ _ _ | coordWait hpc _ _ | rawArrive hpc _ _
    | coordFree hpc _ _ => simp at hpc
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from RawReadyPoll.lean
/-! # Progress class: a dequant lane's failed poll of `rawReady` (pc 2677)

A failed poll at pc 2677 is, by the mbarrier rows of the execution that performs it, a dequant
lane's poll of its CTA's `rawReady j` with the parity of its successful polls
(`MbarRow.DequantUse.rawWait`). The channel blocks it (`rawReady_blk`: the CTA's TMA producer,
`tma_producer`, short of the use lags behind the waiter on the time table, or a tensor load is
open), the object's records being fault-free by safety and the lane past barrier 0
(`bar0_before`), and warpgroup 2's wait-step row `dequant_wait` steps it. Inputs: `Top.Inputs`
(`mbar`, `init`, `bar0`; the ring's proved rows `Inputs.raw`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **A dequant lane's failed poll of `rawReady` steps.** -/
theorem Prog.rawReadyPoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.rawReadySites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.rawReadySites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  have hub := Sched.safe_noUb (hs.2 X hmax.1)
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩ |
    ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, h⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · simp only [MmaAt] at hw; omega
  · simp only [TmaAt] at hw; omega
  · simp only [IndexAt] at hw; omega
  · cases h with
    | rawWait _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      have hb0 := bar0_before hp hY (hF Y hY) he (fun _ h => by cases h) (by simp)
      rw [htk] at hl hq hb0
      subst hl
      have hblk := rawReady_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw) (hIn.raw hp X hmax.1 hFw) hub
        (fun c hc => by
          obtain ⟨y, hyt, ⟨hyc, hyw, hpre⟩, hone⟩ := tma_producer hp hmax.1 hFw hub hc
          exact ⟨y, hyc, hyt, hyw, hone, hpre⟩)
        hb0 (Prog.fault_free hs hmax.1 _) hq hrel hn
      exact dequant_wait hp hFw hmax hub hpd hrel (by decide) hn hblk
    | qWait hpc _ _ _ | svWait hpc _ _ | readyArrive hpc _ _ | freeArrive hpc _ _ =>
      simp at hpc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from SoReadyPoll.lean
/-! # Progress class: the MMA lane's failed poll of `soReady` (pc 2107)

A failed poll at pc 2107 is, by the mbarrier rows of the execution that performs it, the MMA
lane's poll of its CTA's `soReady j` with the parity of its successful polls
(`MbarRow.MmaUse.soWait`). The channel blocks it (`soReady_blk`: a warpgroup-0 lane short of the
use lags behind the waiter on the time table; the reuse paths from the score ring, `soReach`),
the object's records being fault-free by safety, and the MMA lane's wait-step row `mma_wait`
steps it. Inputs: `Top.Inputs` (`mbar`, `init`, `bar0`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The MMA lane's failed poll of `soReady` steps.** -/
theorem Prog.soReadyPoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.soReadySites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  simp only [Prog.soReadySites, List.mem_singleton] at hpc
  subst hpc
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, h⟩ |
    ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, -⟩
  · simp only [StartupAt] at hw; omega
  · simp only [Wg0At] at hw; omega
  · cases h with
    | soWait _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      rw [htk] at hl hq
      subst hl
      have hblk := soReady_blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw)
        (hIn.initRows hp X hmax.1 hFw) (hIn.bar0 hp X hmax.1 hFw)
        (Sched.safe_noUb (hs.2 X hmax.1)) (Prog.fault_free hs hmax.1 _) hq hn
      exact mma_wait hp hFw hmax (Sched.safe_noUb (hs.2 X hmax.1)) hpd hrel
        (by decide) hn hblk
    | qLoad hpc _ _ => simp [qLoadPcs] at hpc
    | qArrive hpc _ _ | qWait hpc _ _ _ | qCommit hpc _ _ | qCopyWait hpc _ _ _
    | qkCommit hpc _ _ | kvWait hpc _ _ | svCommit hpc _ _ => simp at hpc
  · simp only [TmaAt] at hw; omega
  · simp only [IndexAt] at hw; omega
  · simp only [DequantAt] at hw; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from SvDonePoll.lean
/-! # Progress class: a failed poll of `svDone` (pcs 1184, 2684)

A failed poll at pc 1184 or 2684 is, by the mbarrier rows of the execution that performs it,
warpgroup 0's one poll of its CTA's `svDone` after its last block (`MbarRow.Wg0Use.svDone`) or a
dequant lane's poll of `svDone j` with the parity of its successful polls plus one
(`MbarRow.DequantUse.svWait`). The channel blocks it (`svDone_w0Blk`, `svDone_dqBlk`: an
undelivered commit notification, or the CTA's MMA producer short of the waited use lags behind
the waiter on the time table), the object's records being fault-free by safety, and the lane's
wait-step row (`wg0_wait`, `dequant_wait`) steps it. Inputs: `Top.Inputs` (`mbar`, `init`,
`bar0`; the dequantized buffer ring's proved counts `Inputs.dequant`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **A failed poll of `svDone` steps.** -/
theorem Prog.svDonePoll (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X) :
    Prog.PollSteps P L m Prog.svDoneSites := by
  intro hs X hmax hFw g pc hpc hpd hrel hf
  obtain ⟨l, q, sc, hn⟩ := hf
  have hn' := hn
  obtain ⟨Y, hY, htk, he⟩ := hn'
  have hg := hn.lt
  have hub := Sched.safe_noUb (hs.2 X hmax.1)
  simp only [Prog.svDoneSites, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases mbar_use (hIn.mbar hp Y hY (hF Y hY)) hg he rfl with ⟨hw, -⟩ | ⟨hw, h⟩ | ⟨hw, -⟩ |
    ⟨hw, -⟩ | ⟨hw, -⟩ | ⟨hw, h⟩
  · simp only [StartupAt] at hw; omega
  · cases h with
    | svDone _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, -, -, -, rfl⟩ := hk
      rw [htk] at hl
      subst hl
      rcases hpc with rfl | rfl
      · exact wg0_wait hp hFw hmax hub hpd hrel (by decide) hn
          (svDone_w0Blk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw) (hIn.initRows hp X hmax.1 hFw)
            (hIn.bar0 hp X hmax.1 hFw) hub (Prog.fault_free hs hmax.1 _) hrel hn)
      · simp only [Wg0At] at hw; omega
    | lastStore hpc' _ _ | qkDone hpc' _ _ | coordReady hpc' _ _ | coordFree hpc' _ _
    | soReady hpc' _ _ => simp only at hpc'; omega
  · simp only [MmaAt] at hw; omega
  · simp only [TmaAt] at hw; omega
  · simp only [IndexAt] at hw; omega
  · cases h with
    | svWait _ hl hk =>
      obtain ⟨ok, hk⟩ := hk
      simp only [Kind.wait.injEq] at hk
      obtain ⟨-, hq, -, -, rfl⟩ := hk
      have hb0 := bar0_before hp hY (hF Y hY) he (fun _ h => by cases h) (by simp only; omega)
      rw [htk] at hl hq hb0
      subst hl
      rcases hpc with rfl | rfl
      · simp only [DequantAt] at hw; omega
      · exact dequant_wait hp hFw hmax hub hpd hrel (by decide) hn
          (svDone_dqBlk hp hmax.1 hFw (hIn.mbar hp X hmax.1 hFw) (hIn.initRows hp X hmax.1 hFw)
            (hIn.bar0 hp X hmax.1 hFw) (hIn.dequant hp X hmax.1 hFw) hub hb0
            (Prog.fault_free hs hmax.1 _) hq hrel hn)
    | rawWait hpc' _ _ | qWait hpc' _ _ _ | readyArrive hpc' _ _ | freeArrive hpc' _ _ =>
      simp only at hpc'; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end
