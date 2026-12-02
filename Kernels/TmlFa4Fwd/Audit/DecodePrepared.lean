-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Audit.DecodeScope
public import Kernels.TmlFa4Fwd.Audit.DecodeScope0
public import Kernels.TmlFa4Fwd.Audit.DecodeScope1
public import Kernels.TmlFa4Fwd.Audit.DecodeScope2
public import Kernels.TmlFa4Fwd.Audit.DecodeScope3
public import Kernels.TmlFa4Fwd.Data.Decoded
import all Init.Data.ToString.Extra
import all Init.Data.Repr

public section

namespace PTX.Kernels.TmlFa4Fwd.DecodeAudit
open PTX PTX.Decode PTX.Syntax

set_option maxRecDepth 100000

private theorem body_length : source.body.length = 8868 := by
  kernel_rfl

private theorem slice_length {a n : Nat} (h : a + n ≤ 8868) :
    ((source.body.drop a).take n).length = n := by
  rw [List.length_take, List.length_drop, body_length, Nat.min_eq_left (by omega)]

private def resolved : List Statement :=
  resolved0 ++ (resolved1 ++ (resolved2 ++ (resolved3 ++ (resolved4 ++ (resolved5 ++
    (resolved6 ++ (resolved7 ++ (resolved8 ++ (resolved9 ++ (resolved10 ++ resolved11))))))))))

private theorem scopeDepth_eq : scopeDepth source.body = 2 := by
  have h :=
    (depth_chunk depth_0
    (depth_chunk depth_1
    (depth_chunk depth_2
    (depth_chunk depth_3
    (depth_chunk depth_4
    (depth_chunk depth_5
    (depth_chunk depth_6
    (depth_chunk depth_7
    (depth_chunk depth_8
    (depth_chunk depth_9
    (depth_chunk depth_10
      depth_11)))))))))))
  rw [List.drop_zero] at h
  exact h.trans (by decide)

private theorem scopes_eq :
    resolveScopes (scopeDepth source.body) source.body [] "" = .ok resolved := by
  rw [scopeDepth_eq, resolveScopes, rootBindings_eq]
  change resolveScopePart (resolveScopes 1) source.body rootBindings "" 0 = .ok resolved
  simpa only [List.drop_zero, resolved] using
    (resolve_chunk (slice_length (a := 0) (n := 768) (by decide)) resolved_0
      (resolve_chunk (slice_length (a := 768) (n := 768) (by decide)) resolved_1
      (resolve_chunk (slice_length (a := 1536) (n := 768) (by decide)) resolved_2
      (resolve_chunk (slice_length (a := 2304) (n := 768) (by decide)) resolved_3
      (resolve_chunk (slice_length (a := 3072) (n := 768) (by decide)) resolved_4
      (resolve_chunk (slice_length (a := 3840) (n := 768) (by decide)) resolved_5
      (resolve_chunk (slice_length (a := 4608) (n := 768) (by decide)) resolved_6
      (resolve_chunk (slice_length (a := 5376) (n := 768) (by decide)) resolved_7
      (resolve_chunk (slice_length (a := 6144) (n := 768) (by decide)) resolved_8
      (resolve_chunk (slice_length (a := 6912) (n := 768) (by decide)) resolved_9
      (resolve_chunk (slice_length (a := 7680) (n := 768) (by decide)) resolved_10
      resolved_11)))))))))))

private theorem prepare_of_resolved {globals : List (List String)} {f : Function}
    {body : List Statement} (hentry : f.header.take 2 = [".visible", ".entry"])
    (hneed : needsScopeResolution f.body = true)
    (hscope : resolveScopes (scopeDepth f.body) f.body [] "" = .ok body) :
    prepare globals f = prepareResolved globals f body := by
  unfold prepare
  simp only [hentry, ↓reduceIte, hneed, hscope, bind, Except.bind]

private theorem prepared_of_parts {p : M Prepared} {e : Env} {k : Kernel}
    {i : List SourceInstr}
    (hh : p.map (fun r => (r.env, r.header)) = .ok (e, k))
    (hi : p.map (fun r => r.instrs) = .ok i) :
    p = .ok ⟨e, i, k⟩ := by
  cases p with
  | error err => cases hh
  | ok r =>
    rcases r with ⟨env, instrs, header⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hh)
    cases Except.ok.inj hi
    rfl

private theorem header_eq :
    (prepareResolved Generated.TmlFa4Fwd.module.globals source resolved).map
      (fun r => (r.env, r.header)) = .ok (env, Decoded.metadata) := by
  kernel_rfl

private theorem instrs_eq :
    (prepareResolved Generated.TmlFa4Fwd.module.globals source resolved).map
      (fun r => r.instrs) = .ok instrs := by
  kernel_rfl

theorem prepare_eq :
    prepare Generated.TmlFa4Fwd.module.globals source = .ok ⟨env, instrs, Decoded.metadata⟩ :=
  (prepare_of_resolved entry_eq needsScopeResolution_eq scopes_eq).trans
    (prepared_of_parts header_eq instrs_eq)

end PTX.Kernels.TmlFa4Fwd.DecodeAudit
