-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Audit.DecodePrep
import all Init.Data.ToString.Extra
import all Init.Data.Repr

public section

namespace PTX.Kernels.TmlFa4Fwd.DecodeAudit
open PTX PTX.Decode PTX.Syntax

set_option maxRecDepth 100000

theorem rootBindings_eq : scopeBindings source.body [] "" = .ok rootBindings := by
  kernel_rfl

theorem needsScopeResolution_eq : needsScopeResolution source.body = true := by
  kernel_rfl

theorem entry_eq : source.header.take 2 = [".visible", ".entry"] := by
  kernel_rfl

private theorem resolve_append
    {nested : List Statement → List Binding → String → M (List Statement)}
    {env : List Binding} {path : String} {start : Nat} {xs ys rx ry : List Statement}
    (hx : resolveScopePart nested xs env path start = .ok rx)
    (hy : resolveScopePart nested ys env path (start + xs.length) = .ok ry) :
    resolveScopePart nested (xs ++ ys) env path start = .ok (rx ++ ry) := by
  simp only [resolveScopePart, List.zipIdx_append, List.mapM_append] at hx hy ⊢
  cases hxs : (xs.zipIdx start).mapM (resolveScopeStmt nested env path) with
  | error e => simp [hxs] at hx
  | ok rs =>
    cases hys : (ys.zipIdx (start + xs.length)).mapM (resolveScopeStmt nested env path) with
    | error e => simp [hys] at hy
    | ok ss =>
      rw [hxs] at hx
      rw [hys] at hy
      have hr : rs.flatten = rx := Except.ok.inj hx
      have hs : ss.flatten = ry := Except.ok.inj hy
      simp [bind, Except.bind, pure, Except.pure, hr, hs]

private theorem depth_append (xs ys : List Statement) :
    scopeDepth (xs ++ ys) = max (scopeDepth xs) (scopeDepth ys) := by
  have positive (body : List Statement) : 1 ≤ scopeDepth body := by
    induction body with
    | nil => decide
    | cons x xs ih =>
      rw [scopeDepth]
      exact Nat.le_trans ih (Nat.le_max_right _ _)
  induction xs with
  | nil => simp [scopeDepth, Nat.max_eq_right (positive ys)]
  | cons x xs ih => simp [scopeDepth, ih, Nat.max_assoc]

theorem depth_chunk {body : List Statement} {start n a b : Nat}
    (ha : scopeDepth ((body.drop start).take n) = a)
    (hb : scopeDepth (body.drop (start + n)) = b) :
    scopeDepth (body.drop start) = max a b := by
  rw [← List.take_append_drop n (body.drop start), depth_append, List.drop_drop, ha, hb]

theorem resolve_chunk {body rx ry : List Statement} {start n : Nat}
    (hlen : ((body.drop start).take n).length = n)
    (hx : resolveScopePart (resolveScopes 1) ((body.drop start).take n) rootBindings "" start =
      .ok rx)
    (hy : resolveScopePart (resolveScopes 1) (body.drop (start + n)) rootBindings "" (start + n) =
      .ok ry) :
    resolveScopePart (resolveScopes 1) (body.drop start) rootBindings "" start =
      .ok (rx ++ ry) := by
  rw [← List.take_append_drop n (body.drop start)]
  apply resolve_append hx
  simpa only [hlen, List.drop_drop] using hy

end PTX.Kernels.TmlFa4Fwd.DecodeAudit
