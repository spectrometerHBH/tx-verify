-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5

/-! # Bias-load instructions and continuation intervals -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core

open Proof.Softmax.Data
open Ref.Softmax (insAt)

/-- The instruction at `pc` is a continuing weak load of the one register `r`. -/
@[expose] def ldAt (pc r : Nat) : Bool :=
  match (insAt pc).op with
  | .mem a => Ref.Softmax.isLoad1 (.mem a) && !a.nc && a.regs == [r]
  | _ => false

/-- The code a preload's continuation runs through. -/
@[expose] def preIvsW (j : Nat) : List (Nat × Nat) := [(681 + 2 * j, 318 - 2 * j), (1049, 208),
  (2560, 5)]

/-- The code a loop load's continuation runs through. -/
@[expose] def nxtIvsW (j : Nat) : List (Nat × Nat) := [(1125 + 2 * j, 132 - 2 * j)]

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
