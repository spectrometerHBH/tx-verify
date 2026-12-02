-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Thread_Code
import Kernels.FlashKdaFwd.Proof.Ref.Thread_Start
import Kernels.FlashKdaFwd.Proof.Ref.Thread_StepAt

section

public section

/-! # The thread machine is sound

Every state of the thread machine meets its step obligation (`Thread_StepAt.lean`, covering
all 836 sites and their 901 states), and a launched thread reaches the machine's first state
(`Thread_Start.lean`). Both need only the launch facts `Launched L` (five scalar parameters
and two parameter objects), which the specification's precondition gives (`Launched.of_pre`).

Nothing else of the precondition is used, and nothing about the thread: where an instruction
asks more (a `cvta.shared.u64` of a thread that is not launched, a shared pointer moved out of
its range, bytes that do not rebuild), the machine's transition says that the thread is dead,
which is what Core does. The bound `g < L.threads` is a hypothesis of `start` that its proof
does not use; it is kept in the statements so that they do not change if it becomes needed. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.PCC

variable {L : Launch} {g : Nat}

/-- **Soundness from the launch facts.** -/
theorem sound_of_launched (hL : Launched L) (hg : g < L.threads) : (code L g).Sound where
  start := start hL hg
  steps := fun d => stepAt hL d

/-- **The thread machine of every thread of a launch that meets the specification's
precondition is sound.** -/
theorem sound {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0) (hg : g < L.threads) :
    (code L g).Sound :=
  sound_of_launched (Launched.of_pre hpre) hg

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end
