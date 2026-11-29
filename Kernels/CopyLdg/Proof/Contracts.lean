-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.CopyLdg.Spec
public import Kernels.CopyLdg.Assumptions
public import Lemmas.Kernel.Goals

@[expose] public section

/-! # `copy_ldg`: state-free v5 contracts -/

namespace PTX.Kernels.CopyLdg.Proof
open PTX

noncomputable section

def accA (A g : Nat) : Acc := { loc := ⟨.global, 0, A + 4 * g⟩, size := 4 }
def accB (B g : Nat) : Acc := { loc := ⟨.global, 0, B + 4 * g⟩, size := 4 }

/-- State-free per-thread contract of an execution. -/
structure ThreadFacts (L : Launch) (A B N : Nat) (X : Execution) : Prop where
  kinds : ∀ {i : EvId} {e : Event}, X.get i = some e →
    (∃ a bs, e.kind = .nc a bs) ∨ (∃ a bs, e.kind = .wr a bs) ∨ e.kind = .exit ∨
      ∃ f, e.kind = .ub f
  ncreads : ∀ {g k pc : Nat} {a : Acc} {bs : List (Option Byte)},
    X.get (g, k) = some ⟨pc, .nc a bs⟩ →
    Assumptions.ncInput.ncLoads pc = true ∧ k = 0 ∧ g < N ∧ a = accA A g
  writes : ∀ {g k pc : Nat} {a : Acc} {bs : List Byte}, X.get (g, k) = some ⟨pc, .wr a bs⟩ →
    k = 1 ∧ g < N ∧ a = accB B g ∧
      ∃ pc0 rb v w, X.get (g, 0) = some ⟨pc0, .nc (accA A g) rb⟩ ∧ rebuild 3 rb = .ok v ∧
        storeValue 32 v = .ok w ∧ bs = w.toBytes
  ub : ∀ {g k pc : Nat} {f : Fault}, X.get (g, k) = some ⟨pc, .ub f⟩ →
    g < N ∧ ∃ pc0 rb, X.get (g, 0) = some ⟨pc0, .nc (accA A g) rb⟩ ∧
      ∀ v, rebuild 3 rb = .ok v → v.bytes ≠ 4
  exit_write : ∀ {g k pc : Nat}, X.get (g, k) = some ⟨pc, .exit⟩ → g < N →
    ∃ pc' a bs, X.get (g, 1) = some ⟨pc', .wr a bs⟩

/-- Complete state-free thread-layer export consumed by `Correct.lean`. -/
structure ThreadBundle (L : Launch) (A B N : Nat) (mem0 : Mem0) : Prop where
  facts : ∀ X, Consistent L kernel [Assumptions.ncInput] mem0 X → ThreadFacts L A B N X
  bound : BoundGoal kernel [Assumptions.ncInput] L mem0
  progress : SafeGoal kernel [Assumptions.ncInput] L mem0 →
    ProgressGoal kernel [Assumptions.ncInput] L mem0

end

end PTX.Kernels.CopyLdg.Proof
