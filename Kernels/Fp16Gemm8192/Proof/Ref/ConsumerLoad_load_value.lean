-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerLoad_Base
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
import Tactics.KernelRfl

public section

/-! The values a load gives its destinations. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Consumer
open PTX PTX.Proof PTX.Flow
noncomputable section
set_option maxRecDepth 100000

private theorem load_value_0 (L : Launch) (g : Nat) (s : Site) (m n m' n' cp ap : Nat)
    (resp : Value) (x : Nat) (acc : Nat → Value) (xs : List Value) (base : Value) :
    ∀ (j : Fin 16), j.val / 4 = 0 → ∀ (p : Nat), p < (ldRegs j).length →
      valueOf L g ⟨s, m, n, m', n', cp, ap, resp, x, loadAcc acc j.val xs, base⟩
        ((ldRegs j).getD p 0) = xs.getD p (b32 0) := by
  intro j hj p hp; rw [ldRegs_len] at hp
  fin_cases j <;> first | (exact absurd hj (by decide)) | (interval_cases p <;> kernel_rfl)

private theorem load_value_1 (L : Launch) (g : Nat) (s : Site) (m n m' n' cp ap : Nat)
    (resp : Value) (x : Nat) (acc : Nat → Value) (xs : List Value) (base : Value) :
    ∀ (j : Fin 16), j.val / 4 = 1 → ∀ (p : Nat), p < (ldRegs j).length →
      valueOf L g ⟨s, m, n, m', n', cp, ap, resp, x, loadAcc acc j.val xs, base⟩
        ((ldRegs j).getD p 0) = xs.getD p (b32 0) := by
  intro j hj p hp; rw [ldRegs_len] at hp
  fin_cases j <;> first | (exact absurd hj (by decide)) | (interval_cases p <;> kernel_rfl)

private theorem load_value_2 (L : Launch) (g : Nat) (s : Site) (m n m' n' cp ap : Nat)
    (resp : Value) (x : Nat) (acc : Nat → Value) (xs : List Value) (base : Value) :
    ∀ (j : Fin 16), j.val / 4 = 2 → ∀ (p : Nat), p < (ldRegs j).length →
      valueOf L g ⟨s, m, n, m', n', cp, ap, resp, x, loadAcc acc j.val xs, base⟩
        ((ldRegs j).getD p 0) = xs.getD p (b32 0) := by
  intro j hj p hp; rw [ldRegs_len] at hp
  fin_cases j <;> first | (exact absurd hj (by decide)) | (interval_cases p <;> kernel_rfl)

private theorem load_value_3 (L : Launch) (g : Nat) (s : Site) (m n m' n' cp ap : Nat)
    (resp : Value) (x : Nat) (acc : Nat → Value) (xs : List Value) (base : Value) :
    ∀ (j : Fin 16), j.val / 4 = 3 → ∀ (p : Nat), p < (ldRegs j).length →
      valueOf L g ⟨s, m, n, m', n', cp, ap, resp, x, loadAcc acc j.val xs, base⟩
        ((ldRegs j).getD p 0) = xs.getD p (b32 0) := by
  intro j hj p hp; rw [ldRegs_len] at hp
  fin_cases j <;> first | (exact absurd hj (by decide)) | (interval_cases p <;> kernel_rfl)

/-- The value the table gives destination `p` of load `j` after the load is its value `p`. -/
theorem load_value (L : Launch) (g : Nat) (s : Site) (m n m' n' cp ap : Nat) (resp : Value)
    (x : Nat) (acc : Nat → Value) (xs : List Value) (base : Value) (j : Fin 16) (p : Nat)
    (hp : p < (ldRegs j).length) :
    valueOf L g ⟨s, m, n, m', n', cp, ap, resp, x, loadAcc acc j.val xs, base⟩
      ((ldRegs j).getD p 0) = xs.getD p (b32 0) := by
  have hj : j.val / 4 < 4 := by omega
  interval_cases hk : j.val / 4
  · exact load_value_0 L g s m n m' n' cp ap resp x acc xs base j hk p hp
  · exact load_value_1 L g s m n m' n' cp ap resp x acc xs base j hk p hp
  · exact load_value_2 L g s m n m' n' cp ap resp x acc xs base j hk p hp
  · exact load_value_3 L g s m n m' n' cp ap resp x acc xs base j hk p hp

end
end PTX.Kernels.Fp16Gemm8192.Proof.Consumer
