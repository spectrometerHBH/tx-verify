-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Audit.DecodePrep
-- Scope-qualified names reduce through Nat.repr.
import all Init.Data.ToString.Extra
import all Init.Data.Repr

public section

/-! The frozen production PTX decodes to the 2856-instruction program `Decoded.kernel`.
The checks below compare the header and successive instruction slices by kernel reduction. -/

namespace PTX.Kernels.InklingRelDecode.DecodeAudit

open PTX PTX.Decode

set_option maxRecDepth 100000

theorem header_eq : (prepare Generated.InklingRelDecode.module.globals source).map
    (fun p => (p.env, p.header)) = .ok (env, Decoded.metadata) := by
  kernel_rfl

theorem source_0 : (prepare Generated.InklingRelDecode.module.globals source).map
    (fun p => (p.instrs.drop 0).take 714) = .ok ((instrs.drop 0).take 714) := by
  -- Stated against the closed part `instrs0`, the reduction compares only this slice.
  have h : (instrs.drop 0).take 714 = instrs0 := by kernel_rfl
  rw [h]
  kernel_rfl

theorem source_1 : (prepare Generated.InklingRelDecode.module.globals source).map
    (fun p => (p.instrs.drop 714).take 714) = .ok ((instrs.drop 714).take 714) := by
  -- Stated against the closed part `instrs1`, the reduction compares only this slice.
  have h : (instrs.drop 714).take 714 = instrs1 := by kernel_rfl
  rw [h]
  kernel_rfl

theorem source_2 : (prepare Generated.InklingRelDecode.module.globals source).map
    (fun p => (p.instrs.drop 1428).take 714) = .ok ((instrs.drop 1428).take 714) := by
  -- Stated against the closed part `instrs2`, the reduction compares only this slice.
  have h : (instrs.drop 1428).take 714 = instrs2 := by kernel_rfl
  rw [h]
  kernel_rfl

theorem source_3 : (prepare Generated.InklingRelDecode.module.globals source).map
    (fun p => p.instrs.drop 2142) = .ok (instrs.drop 2142) := by
  -- Stated against the closed part `instrs3`, the reduction compares only this slice.
  have h : instrs.drop 2142 = instrs3 := by kernel_rfl
  rw [h]
  kernel_rfl

theorem code_0 : code env 0 ((instrs.drop 0).take 256) =
    .ok ((Decoded.kernel.code.drop 0).take 256) := by
  kernel_rfl

theorem code_1 : code env 256 ((instrs.drop 256).take 256) =
    .ok ((Decoded.kernel.code.drop 256).take 256) := by
  kernel_rfl

theorem code_2 : code env 512 ((instrs.drop 512).take 256) =
    .ok ((Decoded.kernel.code.drop 512).take 256) := by
  kernel_rfl

theorem code_3 : code env 768 ((instrs.drop 768).take 256) =
    .ok ((Decoded.kernel.code.drop 768).take 256) := by
  kernel_rfl

theorem code_4 : code env 1024 ((instrs.drop 1024).take 256) =
    .ok ((Decoded.kernel.code.drop 1024).take 256) := by
  kernel_rfl

theorem code_5 : code env 1280 ((instrs.drop 1280).take 256) =
    .ok ((Decoded.kernel.code.drop 1280).take 256) := by
  kernel_rfl

theorem code_6 : code env 1536 ((instrs.drop 1536).take 256) =
    .ok ((Decoded.kernel.code.drop 1536).take 256) := by
  kernel_rfl

theorem code_7 : code env 1792 ((instrs.drop 1792).take 256) =
    .ok ((Decoded.kernel.code.drop 1792).take 256) := by
  kernel_rfl

theorem code_8 : code env 2048 ((instrs.drop 2048).take 256) =
    .ok ((Decoded.kernel.code.drop 2048).take 256) := by
  kernel_rfl

theorem code_9 : code env 2304 ((instrs.drop 2304).take 256) =
    .ok ((Decoded.kernel.code.drop 2304).take 256) := by
  kernel_rfl

theorem code_10 : code env 2560 ((instrs.drop 2560).take 256) =
    .ok ((Decoded.kernel.code.drop 2560).take 256) := by
  kernel_rfl

theorem code_11 : code env 2816 (instrs.drop 2816) = .ok (Decoded.kernel.code.drop 2816) := by
  kernel_rfl

end PTX.Kernels.InklingRelDecode.DecodeAudit

namespace PTX.Kernels.InklingRelDecode.DecodeAudit

open PTX PTX.Decode

/-- Decoding a concatenation decodes the first part and then the second part, whose first
instruction has the index after the first part. -/
private theorem code_append_ok {env : Env} {pc : Nat} {xs ys : List SourceInstr} {r s : List Instr}
    (h1 : code env pc xs = .ok r) (h2 : code env (pc + xs.length) ys = .ok s) :
    code env pc (xs ++ ys) = .ok (r ++ s) := by
  simp only [code, List.zipIdx_append, List.mapM_append] at h1 h2 ⊢
  rw [h1, h2]
  rfl

/-- One chunk step: the slice of `n` instructions from index `a` and the rest from `a + n`
decode to the matching slices of `R`, so the rest from `a` decodes to the rest of `R`. -/
private theorem code_chunk {env : Env} {l : List SourceInstr} {R : List Instr} {a n : Nat}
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
private theorem map_drop_chunk {ε β α : Type} {m : Except ε β} {h : β → List α} {L : List α}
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
private theorem kernelIn_of_parts {globals : List (List String)} {f : Syntax.Function} {env : Env}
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

end PTX.Kernels.InklingRelDecode.DecodeAudit

namespace PTX.Kernels.InklingRelDecode

open PTX PTX.Decode DecodeAudit

-- The generated name of the kernel function is longer than a line.
set_option linter.style.longLine false

theorem decode_eq : Decode.kernelIn Generated.InklingRelDecode.module.globals
    Generated.InklingRelDecode._rel_verify_kernel =
    .ok Decoded.kernel :=
  kernelIn_of_parts header_eq
    (map_drop_chunk source_0 (map_drop_chunk source_1 (map_drop_chunk source_2 (source_3))))
    (code_chunk code_0
      (code_chunk code_1
      (code_chunk code_2
      (code_chunk code_3
      (code_chunk code_4
      (code_chunk code_5
      (code_chunk code_6
      (code_chunk code_7
      (code_chunk code_8
      (code_chunk code_9
      (code_chunk code_10
      (code_11))))))))))))

end PTX.Kernels.InklingRelDecode
