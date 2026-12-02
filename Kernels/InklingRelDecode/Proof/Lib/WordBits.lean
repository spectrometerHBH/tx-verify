-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Thread.Local

/-! # Reading a register word before truncation -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Mma
open PTX

/-- The bits a register holding `v` reads as before truncation (`readBits` of a register): the
integer itself, the bit pattern of a value that has one, none for a pointer. -/
@[expose] noncomputable def wordBits : Value → Option (BitVec 64)
  | .bits _ x => some x
  | .ptr .. => none
  | v => v.bitPattern.map (BitVec.ofNat 64)

end PTX.Kernels.InklingRelDecode.Proof.Ref.Mma
