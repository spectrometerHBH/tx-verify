-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.AddOne.Spec
public import Lemmas.Kernel.Goals

@[expose] public section

/-! # `add_one`: state-free v5.2 contracts

Upper modules (`Top/`) depend only on this file — never on `Ref/`, `Cert`, or any site machine. -/

namespace PTX.Kernels.AddOne.Proof
open PTX

noncomputable section

/-- The footprint of thread `g`'s element of `A`. -/
def accA (A g : Nat) : Acc := { loc := ⟨.global, 0, A + 4 * g⟩, size := 4 }

/-- State-free per-thread contract of an execution (zero PCs, zero ISA ASTs). -/
structure ThreadFacts (L : Launch) (A : Nat) (X : Execution) : Prop where
  kinds : ∀ {i : EvId} {e : Event}, X.get i = some e →
    (∃ a bs, e.kind = .rd a bs) ∨ (∃ a bs, e.kind = .wr a bs) ∨ e.kind = .exit ∨
      ∃ f, e.kind = .ub f
  reads : ∀ {g k pc : Nat} {a : Acc} {bs : List (Option Byte)},
    X.get (g, k) = some ⟨pc, .rd a bs⟩ → k = 0 ∧ a = accA A g
  writes : ∀ {g k pc : Nat} {a : Acc} {bs : List Byte},
    X.get (g, k) = some ⟨pc, .wr a bs⟩ →
    k = 1 ∧ a = accA A g ∧
      ∃ pc0 rb, X.get (g, 0) = some ⟨pc0, .rd (accA A g) rb⟩ ∧
        ∀ y : BitVec 32, rebuild 3 rb = .ok (word y) → bs = (word (y + 1)).toBytes
  ub : ∀ {g k pc : Nat} {f : Fault}, X.get (g, k) = some ⟨pc, .ub f⟩ →
    ∃ pc0 rb, X.get (g, 0) = some ⟨pc0, .rd (accA A g) rb⟩ ∧
      ∀ y : BitVec 32, rebuild 3 rb ≠ .ok (word y)
  exit_write : ∀ {g k pc : Nat}, X.get (g, k) = some ⟨pc, .exit⟩ →
    ∃ pc' a bs, X.get (g, 1) = some ⟨pc', .wr a bs⟩

/-- Complete state-free thread-layer export consumed by `Correct.lean`. -/
structure ThreadBundle (L : Launch) (A : Nat) (mem0 : Mem0) : Prop where
  facts : ∀ X, Consistent L kernel [] mem0 X → ThreadFacts L A X
  bound : BoundGoal kernel [] L mem0
  progress : SafeGoal kernel [] L mem0 → ProgressGoal kernel [] L mem0

end

end PTX.Kernels.AddOne.Proof
