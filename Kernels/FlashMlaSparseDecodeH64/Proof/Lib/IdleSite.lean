-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Spec

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

/-- The instruction sites of the idle lane. -/
inductive IdleSite where
  | ldA | ldB | bar | ret
  deriving DecidableEq

@[expose]
def IdleSite.pc : IdleSite → Nat
  | .ldA => 2596
  | .ldB => 2601
  | .bar => 2604
  | .ret => 3611

namespace Wg1

/-- The successor of a length read exists when the returned bytes rebuild. -/
@[expose]
noncomputable def afterNc (e : Event) (s : IdleSite) : Option (Option IdleSite) :=
  match e.kind with
  | .nc _ bs =>
    match rebuild 3 bs with
    | .ok _ => some (some s)
    | .error _ => none
  | _ => none

/-- The idle lane follows the optional extra read, the closing barrier, and the return. -/
@[expose]
noncomputable def idleNext (afterTopk : IdleSite) (s : IdleSite) (e : Event) :
    Option (Option IdleSite) :=
  match s with
  | .ldA => afterNc e afterTopk
  | .ldB => afterNc e .bar
  | .bar => some (some .ret)
  | .ret => none

end Wg1
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
