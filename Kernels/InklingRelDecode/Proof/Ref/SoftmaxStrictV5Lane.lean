-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Tab
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

/-! ## Ref.SoftmaxStrictV5Lane -/

section

public section

/-! # The facts of a lane's states the softmax's strict window reads (pure V5)

`LaneR L g t`: the value facts of a data lane's own states (native restatement of the legacy
`LateR'`, `Iface.LateValues`): the input of a software `exp2` block is a real or `-∞`; an `add`,
`sub` or `mul` without a rounding modifier is not declined by the ideal rule; both operands of a
pack `cvt.rn.bf16x2.f32` read as extended reals; the sources of the bias path hold halves (a
16-bit word or a bf16 number) or, for an unpack, a word of two halves.

`Val L t`: the scale parameter (register 525) and, at the division of pc 600, its dividend
`1.0` (register 804). `SiteR L g t := LaneR L g t ∧ Val L t` is the fact the transfers of the
table need at the instruction they run, with the thread at no sub-step and with no pending
access. `RulesOk L g`: the transfers of the table are sound under `SiteS`. `ScaleOk L`: the scale
is a nonzero number.

`ShOk pc t`: the registers have the shapes of the table at `pc` (`shAt`): a four-byte `.f32`
datum that is no slice (`D32`) or a 64-bit datum (`D64`). `SiteS` is `SiteR` with the shapes of
the instruction's position, the fact the transfers read. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.Assumption PTX.Kernels.InklingRelDecode.Assumptions

noncomputable section

/-- The pcs of the softmax and epilogue data lanes, outside the software `exp2` blocks, whose
instruction is a `declineOp`. -/
@[expose] def declinePc (pc : Nat) : Bool :=
  ((574 ≤ pc && pc < 2331) || (2560 ≤ pc && pc < 2853)) && !emuSites.contains pc &&
    match kernel.code[pc]? with
    | some i => declineOp i.op
    | none => false

/-- The pcs whose instruction is a `packOp`. -/
@[expose] def packPc (pc : Nat) : Bool :=
  ((574 ≤ pc && pc < 2331) || (2560 ≤ pc && pc < 2853)) && !emuSites.contains pc &&
    match kernel.code[pc]? with
    | some i => packOp i.op
    | none => false

/-- The pcs whose instruction is one of the bias path. -/
@[expose] def halfPc (pc : Nat) : Bool :=
  ((574 ≤ pc && pc < 2331) || (2560 ≤ pc && pc < 2853)) && !emuSites.contains pc &&
    match kernel.code[pc]? with
    | some i => (halfSrcs i.op).isSome
    | none => false

export Iface (Half16 Word32 halfSrcOk)

/-- **The value facts of a data lane's own states.** -/
@[expose] def LaneR (L : Launch) (g : Nat) (t : TState) : Prop :=
  ((declinePc t.pc = true → ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none) ∧
    (packPc t.pc = true → ∀ c, kernel.code[t.pc]? = some ⟨none, .cvt c⟩ →
      ∀ r ∈ c.srcs, ∀ a, r = .reg a → ∃ x : EReal, readERealOpnd t .f32 r = some (.ok x))) ∧
  (halfPc t.pc = true → ∀ i, kernel.code[t.pc]? = some i → ∀ srcs,
    halfSrcs i.op = some srcs → ∀ r, .reg r ∈ srcs → ∃ v, t.regs r = some v ∧ halfSrcOk i.op v) ∧
  (emuSites.contains t.pc = true → t.sub = 0 → t.acc = [] →
    ∀ asg, matchEmu emuBody (kernel.code.drop t.pc) [] = some asg →
      ∃ x : EReal, readERealOpnd t .f32 (.reg (emuReg asg .x)) = some (.ok x) ∧ x ≠ ⊤)

/-- The scale parameter, and the dividend of the division of pc 600. -/
@[expose] def Val (L : Launch) (t : TState) : Prop :=
  t.regs 525 = some (Softmax.Data.scaleVal L) ∧
    (t.pc = 600 → t.regs 804 = some (.bits 32 (BitVec.ofNat 64 1065353216)))

/-- The fact the transfers need at the instruction they run. -/
@[expose] def SiteR (L : Launch) (g : Nat) (t : TState) : Prop :=
  LaneR L g t ∧ Val L t ∧ t.sub = 0 ∧ t.acc = []

/-- The value of a shape: `D32` (`false`) or `D64` (`true`). -/
@[expose] def ShV : Bool → Value → Prop
  | false => Ref.Epilogue.D32
  | true => Ref.Epilogue.D64

/-- **The registers have the shapes of the table** at `pc`. -/
@[expose] def ShOk (pc : Nat) (t : TState) : Prop :=
  ∀ r k, shAt r pc = some k → ∃ v, t.regs r = some v ∧ ShV k v

/-- The fact the transfers read: `SiteR` and the shapes of the position. -/
@[expose] def SiteS (L : Launch) (g : Nat) (t : TState) : Prop := SiteR L g t ∧ ShOk t.pc t

/-- The launch's scale parameter is a nonzero number. -/
@[expose] def ScaleOk (L : Launch) : Prop :=
  ∃ s : ℝ, valFloat .f32 (Softmax.Data.scaleVal L) = .ok s ∧ s ≠ 0

/-- **The transfers of the table are sound**: the rule of an instruction that has one
(`ruleAt`) under `SiteS`, and the assumption dispatch at an instruction without one. -/
@[expose] def RulesOk (L : Launch) (g : Nat) : Prop :=
  (∀ {pc : Nat} {ins : Instr} {r : V5.Cert.TypedLocalRule}, kernel.code[pc]? = some ins →
    inDom pc = true → ruleAt pc ins.op = some r →
    r.Sound Assumptions.all L g pc ins (SiteS L g)) ∧
  (∀ {pc : Nat} {ins : Instr}, kernel.code[pc]? = some ins → inDom pc = true →
    ins.op.isLocal = true → ruleAt pc ins.op = none → (∀ tgt u, ins.op ≠ .bra tgt u) →
    ∀ s : TState, s.pc = pc →
      V5.Cert.TypedOpRules Assumptions.all L g s ins.op ideal ideal [])

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end
