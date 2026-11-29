-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Common.Follow
public import Lemmas.Flow.PollRounds
import Kernels.InklingRelDecode.Proof.Common.RoleView.Mma

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.Flow

/-- The shuffle ordinal before either wait, as a function of the poll's own round
and the split length. The first shuffle belongs to Startup. -/
public theorem poll_shuffles {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (_hw : g%L.block/32=7) (he : X.get (g,k)=some e) (hu : ∀ f,e.kind≠.ub f)
    (pc : e.pc=2462 ∨ e.pc=2510) :
    let es := (X.tr g).take k
    let r := pollRound e.pc es
    let c := L.ctaidOf (g/L.block)
    es.countP Execution.isShfl = if e.pc=2462 then 1+r+(r-1)
      else 1+min (r+2) (Q.numIters (c.get .z) (c.get .x))+r := by
  obtain ⟨⟨s, i, v⟩, -, eq, -, loop, ref, hq, hp', bal⟩ :=
    Common.RoleView.mma_state_view hp hX hf he hu (by omega) (by omega)
  have only (s : Site) : (s.pc=2462 → s=.kvWait) ∧ (s.pc=2510 → s=.pWait) := by
    cases s <;> first | decide | (rename_i j; revert j; decide +kernel)
  dsimp only
  rcases pc with pc | pc
  · obtain rfl := (only s).1 (eq ▸ pc)
    simp only [pc, ↓reduceIte]
    change pollRound 2462 _ = i at hq
    change pollRound 2510 _ = i - 1 at hp'
    change ((X.tr g).take k).countP Execution.isShfl + 0 = _ at bal
    omega
  · obtain rfl := (only s).2 (eq ▸ pc)
    simp only [pc, show (2510 = 2462) = False by decide, ↓reduceIte]
    have limit := ref_count ref rfl
    change low v = _ at limit
    have pos : 0 < i := loop.1
    change pollRound 2462 _ = min (i + 1) (low v) at hq
    change pollRound 2510 _ = i - 1 at hp'
    change ((X.tr g).take k).countP Execution.isShfl + 0 = _ at bal
    rw [limit] at hq
    change pollRound 2462 _ = min (i + 1) (Q.numIters _ _) at hq
    omega

/-- A KV-empty commit is past the ready broadcast for each ready poll in its prefix. -/
public theorem empty_shuffles {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (_warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨2546,.tc (.commit sp)⟩) :
    let es := (X.tr g).take k
    let r := pollRound 2462 es
    1+r+(r-1) ≤ es.countP Execution.isShfl := by
  obtain ⟨⟨s, i, v⟩, -, pc, -, -, -, ready, prob, bal⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (by simp)
      (by decide : 2422 < 2546) (by decide : 2546 < 2557)
  have only (s : Site) : 2546 = s.pc → s = .pvCommit1 := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain rfl := only s pc
  change pollRound 2462 _ = min (i + 1) (low v) at ready
  change pollRound 2510 _ = i at prob
  change ((X.tr g).take k).countP Execution.isShfl + 0 = _ at bal
  dsimp only
  omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export
