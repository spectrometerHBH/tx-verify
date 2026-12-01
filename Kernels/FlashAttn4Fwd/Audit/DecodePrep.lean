-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Source.Decode
public meta import Core.Source.Decode
public import Kernels.FlashAttn4Fwd.Ptx
public meta import Kernels.FlashAttn4Fwd.Ptx
public import Kernels.FlashAttn4Fwd.Data.Decoded
public import Tactics.KernelRfl
public meta import Lean.ToExpr
public meta import Lean.Elab.Command

@[expose] public section

/-! The decoding environment and the scope-resolved instruction list of the FlashAttention-4
forward kernel, as closed terms. `Decode.prepare` computes both from the whole function; its
kernel reduction resolves every nested scope and costs tens of seconds, so the chunks of
`decode_eq` decode against these terms instead. The terms are written by evaluating
`Decode.prepare` at elaboration time, and `DecodeHeader` and `DecodeSource*` prove by kernel
reduction that they are exactly what `Decode.prepare` computes, so the evaluation is not
trusted. -/

namespace PTX.Kernels.FlashAttn4Fwd.DecodeAudit

open PTX PTX.Decode Lean

-- The generated name of the kernel function is longer than a line.
set_option linter.style.longLine false

/-- The kernel function of the frozen module. -/
abbrev source : Syntax.Function :=
  Generated.FlashAttn4Fwd.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o10111213_tensor0000o11101213_None_None_None_Non_0

meta section
deriving instance ToExpr for PTX.Syntax.Operand
deriving instance ToExpr for PTX.Decode.RegClass
deriving instance ToExpr for PTX.ParamObjectDecl
deriving instance ToExpr for PTX.Decode.Env
end

/-- The environment (`none`) or the instructions from index `a`, `n` of them (`some (a, n)`),
that the compiled decoder computes for `source`, as a term. -/
meta def preparedTerm (slice : Option (Nat × Nat)) : Elab.Term.TermElabM Expr := do
  match prepare Generated.FlashAttn4Fwd.module.globals
    Generated.FlashAttn4Fwd.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o10111213_tensor0000o11101213_None_None_None_Non_0 with
  | .error e => throwError "Decode.prepare failed: {e}"
  | .ok p => return match slice with
    | none => toExpr p.env
    | some (a, n) => toExpr ((p.instrs.drop a).take n)

elab "fa4_prepared_env%" : term => preparedTerm none
elab "fa4_prepared_instrs%" a:num n:num : term => preparedTerm (some (a.getNat, n.getNat))

set_option maxRecDepth 100000 in
/-- The decoding environment of `source`. -/
def env : Env := fa4_prepared_env%

set_option maxRecDepth 100000 in
/-- The instructions of `source` from index 0, 1225 of them. -/
def instrs0 : List SourceInstr := fa4_prepared_instrs% 0 1225

set_option maxRecDepth 100000 in
/-- The instructions of `source` from index 1225, 1225 of them. -/
def instrs1 : List SourceInstr := fa4_prepared_instrs% 1225 1225

set_option maxRecDepth 100000 in
/-- The instructions of `source` from index 2450, 1225 of them. -/
def instrs2 : List SourceInstr := fa4_prepared_instrs% 2450 1225

set_option maxRecDepth 100000 in
/-- The instructions of `source` from index 3675, 1225 of them. -/
def instrs3 : List SourceInstr := fa4_prepared_instrs% 3675 1225

/-- The scope-resolved instructions of `source`, in source order. -/
def instrs : List SourceInstr := instrs0 ++ (instrs1 ++ (instrs2 ++ (instrs3)))

end PTX.Kernels.FlashAttn4Fwd.DecodeAudit

/-! ## Decoding a kernel in chunks

These lemmas assemble a decode equation from equations about consecutive slices of the
instruction list, so that each slice can be checked by its own kernel reduction. -/

namespace PTX.Decode

/-- Decoding a concatenation decodes the first part and then the second part, whose first
instruction has the index after the first part. -/
theorem code_append_ok {env : Env} {pc : Nat} {xs ys : List SourceInstr} {r s : List Instr}
    (h1 : code env pc xs = .ok r) (h2 : code env (pc + xs.length) ys = .ok s) :
    code env pc (xs ++ ys) = .ok (r ++ s) := by
  simp only [code, List.zipIdx_append, List.mapM_append] at h1 h2 ⊢
  rw [h1, h2]
  rfl

/-- One chunk step: the slice of `n` instructions from index `a` and the rest from `a + n`
decode to the matching slices of `R`, so the rest from `a` decodes to the rest of `R`. -/
theorem code_chunk {env : Env} {l : List SourceInstr} {R : List Instr} {a n : Nat}
    (h1 : code env a ((l.drop a).take n) = .ok ((R.drop a).take n))
    (h2 : code env (a + n) (l.drop (a + n)) = .ok (R.drop (a + n))) :
    code env a (l.drop a) = .ok (R.drop a) := by
  rw [← List.take_append_drop n (l.drop a), ← List.take_append_drop n (R.drop a)]
  apply code_append_ok h1
  by_cases hn : n ≤ (l.drop a).length
  · have hl : ((l.drop a).take n).length = n := by
      simp only [List.length_drop] at hn; simp only [List.length_take, List.length_drop]; omega
    rw [hl, List.drop_drop, List.drop_drop]
    exact h2
  · have hd : l.drop (a + n) = [] := List.drop_eq_nil_iff.mpr (by simp at hn; omega)
    have hd' : (l.drop a).drop n = [] := by rw [List.drop_drop]; exact hd
    rw [hd] at h2
    have hR : R.drop (a + n) = [] := by
      simp only [code, List.zipIdx_nil, List.mapM_nil] at h2
      exact (Except.ok.inj h2).symm
    rw [hd', List.drop_drop, hR]
    rfl

/-- One chunk step for a list computed inside `Except`: equal slices from `a` of length `n` and
equal rests from `a + n` give equal rests from `a`. -/
theorem map_drop_chunk {ε β α : Type} {m : Except ε β} {h : β → List α} {L : List α}
    {a n : Nat}
    (h1 : m.map (fun p => ((h p).drop a).take n) = .ok ((L.drop a).take n))
    (h2 : m.map (fun p => (h p).drop (a + n)) = .ok (L.drop (a + n))) :
    m.map (fun p => (h p).drop a) = .ok (L.drop a) := by
  cases m with
  | error e => simp [Except.map] at h1
  | ok p =>
    simp only [Except.map, Except.ok.injEq] at h1 h2 ⊢
    rw [← List.take_append_drop n ((h p).drop a), ← List.take_append_drop n (L.drop a), h1,
      List.drop_drop, List.drop_drop, h2]

/-- `kernelIn` from the parts of `prepare` and the decoded code. -/
theorem kernelIn_of_parts {globals : List (List String)} {f : Syntax.Function} {env : Env}
    {instrs : List SourceInstr} {K : Kernel}
    (hh : (prepare globals f).map (fun p => (p.env, p.header)) = .ok (env, { K with code := [] }))
    (hi : (prepare globals f).map (fun p => p.instrs.drop 0) = .ok (instrs.drop 0))
    (hc : code env 0 (instrs.drop 0) = .ok (K.code.drop 0)) :
    kernelIn globals f = .ok K := by
  cases hp : prepare globals f with
  | error e => simp [hp, Except.map] at hh
  | ok p =>
    rcases p with ⟨penv, pinstrs, pheader⟩
    simp only [hp, Except.map, Except.ok.injEq, Prod.mk.injEq, List.drop_zero] at hh hi hc
    obtain ⟨rfl, rfl⟩ := hh
    subst hi
    simp only [kernelIn, hp, bind, Except.bind, hc, pure, Except.pure]

end PTX.Decode
