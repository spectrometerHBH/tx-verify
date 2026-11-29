-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.RowSum.Spec
public import Kernels.RowSum.Assumptions
public import Lemmas.Kernel.Goals

@[expose] public section

/-! # `row_sum`: state-free v5.3 contracts

Upper modules (`Top/`) depend only on this file — never on `Ref/`, `Cert`, or any site machine. -/

namespace PTX.Kernels.RowSum.Proof
open PTX

noncomputable section

/-- Row `g`, element `i` of `A` as a 4-byte global access. -/
def accA (A K g i : Nat) : Acc := { loc := ⟨.global, 0, A + 4 * (K * g + i)⟩, size := 4 }

/-- Element `g` of `B` as a 4-byte global access. -/
def accB (B g : Nat) : Acc := { loc := ⟨.global, 0, B + 4 * g⟩, size := 4 }

/-- The launch content of `A[g][i]` as 4 optional bytes. -/
def good (x : Nat → ℝ) (K g i : Nat) : List (Option Byte) :=
  (Value.float .f32 (x (K * g + i))).toBytes.map some

/-- The accumulator after `i` elements that read as launch content: the zero it starts as,
then the `f32` sum. -/
def accV (x : Nat → ℝ) (K g i : Nat) : Value :=
  if i = 0 then Value.bits 32 (BitVec.ofNat 64 0) else Value.float .f32 (S K x g i)

/-- State-free per-thread contract of an execution (zero PCs, zero ISA ASTs). -/
structure ThreadFacts (L : Launch) (A B M K : Nat) (x : Nat → ℝ) (X : Execution) : Prop where
  kinds : ∀ {i : EvId} {e : Event}, X.get i = some e →
    (∃ a bs, e.kind = .rd a bs) ∨ (∃ a bs, e.kind = .wr a bs) ∨ e.kind = .exit ∨
      ∃ f, e.kind = .ub f
  reads : ∀ {g k pc : Nat} {a : Acc} {bs : List (Option Byte)},
    X.get (g, k) = some ⟨pc, .rd a bs⟩ → g < M ∧ k < K ∧ a = accA A K g k
  writes : ∀ {g k pc : Nat} {a : Acc} {bs : List Byte},
    X.get (g, k) = some ⟨pc, .wr a bs⟩ →
    g < M ∧ k = K ∧ a = accB B g ∧
      ((∀ j < K, ∀ pc' bs', X.get (g, j) = some ⟨pc', .rd (accA A K g j) bs'⟩ →
          bs' = good x K g j) →
        bs = (accV x K g K).toBytes)
  ub : ∀ {g k pc : Nat} {f : Fault}, X.get (g, k) = some ⟨pc, .ub f⟩ →
    ∃ j < K, ∃ pc0 bs, X.get (g, j) = some ⟨pc0, .rd (accA A K g j) bs⟩ ∧
      bs ≠ good x K g j
  exit_write : ∀ {g k pc : Nat}, g < M → X.get (g, k) = some ⟨pc, .exit⟩ →
    ∃ pc' bs, X.get (g, K) = some ⟨pc', .wr (accB B g) bs⟩

/-- Complete state-free thread-layer export consumed by `Correct.lean`. -/
structure ThreadBundle (L : Launch) (A B M K : Nat) (x : Nat → ℝ) (mem0 : Mem0) : Prop where
  facts : ∀ X, Consistent L kernel [Assumptions.idealAdd] mem0 X → ThreadFacts L A B M K x X
  bound : BoundGoal kernel [Assumptions.idealAdd] L mem0
  progress : SafeGoal kernel [Assumptions.idealAdd] L mem0 →
    ProgressGoal kernel [Assumptions.idealAdd] L mem0

end

end PTX.Kernels.RowSum.Proof
