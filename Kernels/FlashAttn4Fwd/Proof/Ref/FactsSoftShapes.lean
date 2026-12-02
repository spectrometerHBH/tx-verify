-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public meta import Lean

public import Kernels.FlashAttn4Fwd.Proof.Contracts
public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOpsRun
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxFloat
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Common

public section

/-! # Operand shapes for softmax arithmetic -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open Lean Meta

/-- A literal register id. -/
meta def regLit? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?

/-- The entry of a literal key in an association list with literal keys, by walking its spine;
`none` when the spine or a key is not literal. -/
meta partial def lookupWalk (key : Nat) (l : Expr) : MetaM (Option (Option Expr)) := do
  let l ← whnfD l
  if l.isAppOfArity ``List.nil 1 then return some none
  unless l.isAppOfArity ``List.cons 3 do return none
  let p ← whnfD (l.getArg! 1)
  unless p.isAppOfArity ``Prod.mk 4 do return none
  let some k := regLit? (← whnfD (p.getArg! 2)) | return none
  if k == key then return some (some (p.getArg! 3))
  lookupWalk key (l.getArg! 2)

/-- `List.lookup r l` for a literal register `r` and a list with literal register keys, in one
step (by definition). -/
simproc_decl softLookupLit (List.lookup _ _) := fun e => do
  unless e.isAppOfArity ``List.lookup 5 do return .continue
  let some key := regLit? (← whnfD (e.getArg! 3)) | return .continue
  let some r ← lookupWalk key (e.getArg! 4) | return .continue
  let β := e.getArg! 1
  let res ← match r with
    | some v => mkAppOptM ``Option.some #[β, v]
    | none => mkAppOptM ``Option.none #[β]
  return .done { expr := res }

end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
-- ===== local copy of ReadRunTy and ReadRunTyMore over Ref/ValueOps =====
/-! # Accepting a read run by its operand types

A proof tool (copied from the Flow layer's `ReadRunTy` and `ReadRunTyMore`, over `Ref/ValueOps`'s
items). A read run (`rCond`) is accepted when every register it reads holds a value of a known
shape: `RTy.Has` states the shape; `rTy` runs the items' shape checks; when the run's shape check
succeeds and the values have the shapes, the run is accepted (`rCond_of_rTy`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.V5.Core


noncomputable section

/-- A shape of a register value. -/
inductive RTy where
  | f32 | f32x2 | bits (x : BitVec 64) | pred (b : Bool) | any
  deriving DecidableEq

/-- A value of a shape. -/
@[expose] def RTy.Has : RTy → Value → Prop
  | .f32, v => ∃ x, v = .float .f32 x
  | .f32x2, v => ∃ x y, v = .pair (.float .f32 x) (.float .f32 y)
  | .bits x, v => v = .bits 32 x
  | .pred b, v => v = .pred b
  | .any, _ => True

/-- The shapes after the item writes `tys`. -/
@[expose] def tyUpd (T : Nat → RTy) (tys : List (Nat × RTy)) : Nat → RTy :=
  tys.foldl (fun (T : Nat → RTy) (p : Nat × RTy) => Function.update T p.1 p.2) T

/-- The shape of a register or `0f` operand when it holds four bytes. -/
@[expose] def opndTy (T : Nat → RTy) : Opnd → Option RTy
  | .reg r => match T r with
    | .f32 => some .f32
    | .bits x => some (.bits x)
    | _ => none
  | .f32imm b => some (.bits (BitVec.ofNat 64 b))
  | _ => none

/-- The shapes an item writes, or `none` when its condition does not follow from the shapes. -/
@[expose] def RItem.tyVals (T : Nat → RTy) : RItem → Option (List (Nat × RTy))
  | .andImm d a k => match T a with
    | .bits x => some [(d, .bits (truncBits 32 x &&& truncBits 32 (BitVec.ofInt 64 k)))]
    | _ => none
  | .setpImm cmp ty p a k => match T a with
    | .bits x => some [(p, .pred (compare cmp ty 32 (truncBits 32 x)
        (truncBits 32 (BitVec.ofInt 64 k))))]
    | _ => none
  | .unpack lo hi a => match T a with
    | .f32x2 => some [(lo, .f32), (hi, .f32)]
    | _ => none
  | .selp d a b p => match T p with
    | .pred bb => (opndTy T (if bb then a else b)).map fun ty => [(d, ty)]
    | _ => none
  | .fmax d a b c =>
    if T a = .f32 ∧ T b = .f32 ∧ ∀ c' ∈ c.toList, T c' = .f32 then some [(d, .f32)] else none

/-- The shapes after an item. -/
@[expose] def RItem.tyStep (T : Nat → RTy) (it : RItem) : Option (Nat → RTy) :=
  (it.tyVals T).map (tyUpd T)

/-- The shapes after a run, or `none` when an item's condition does not follow. -/
@[expose] def rTy (T : Nat → RTy) : List RItem → Option (Nat → RTy)
  | [] => some T
  | it :: its => (it.tyStep T).bind fun T' => rTy T' its

/-- Values of shapes `T`. -/
@[expose] def RTy.All (T : Nat → RTy) (V : Nat → Value) : Prop := ∀ r, (T r).Has (V r)

theorem RTy.All.upd {T : Nat → RTy} {V : Nat → Value} (h : RTy.All T V) :
    ∀ {tys : List (Nat × RTy)} {vs : List (Nat × Value)},
      List.Forall₂ (fun p q => p.1 = q.1 ∧ p.2.Has q.2) tys vs →
      RTy.All (tyUpd T tys)
        (vs.foldl (fun (V : Nat → Value) (p : Nat × Value) => Function.update V p.1 p.2) V)
  | [], [], .nil => h
  | (r, ty) :: tys, (r', v) :: vs, .cons ⟨hr, hv⟩ hrest => by
    simp only at hr hv
    subst hr
    have h' : RTy.All (Function.update T r ty) (Function.update V r v) := by
      intro x
      by_cases hx : x = r
      · subst hx; simpa using hv
      · simp only [Function.update_of_ne hx]; exact h x
    exact RTy.All.upd h' hrest

theorem opndTy_has {T : Nat → RTy} {V : Nat → Value} (h : RTy.All T V) {o : Opnd} {ty : RTy}
    (ho : opndTy T o = some ty) : ty.Has (opndVal V o) ∧ (opndVal V o).bytes = 4 := by
  cases o with
  | reg r =>
    have hr := h r
    simp only [opndTy] at ho
    split at ho <;> simp only [Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;>
      rename_i hT <;> rw [hT] at hr
    · obtain ⟨x, hx⟩ := hr
      simp [opndVal, hx, RTy.Has, Value.bytes, FloatFmt.bytes]
    · simp only [RTy.Has] at hr
      simp [opndVal, hr, RTy.Has, Value.bytes]
  | f32imm b =>
    simp only [opndTy, Option.some.injEq] at ho
    subst ho
    simp [opndVal, RTy.Has, Value.bytes]
  | _ => simp [opndTy] at ho

/-- **An item whose shape check succeeds is accepted**, and its values have the new shapes. -/
theorem RItem.tyStep_sound {T T' : Nat → RTy} {V : Nat → Value} {it : RItem}
    (h : RTy.All T V) (hs : it.tyStep T = some T') : it.cond V ∧ RTy.All T' (it.upd V) := by
  unfold RItem.tyStep at hs
  cases hv : it.tyVals T with
  | none => rw [hv] at hs; cases hs
  | some tys =>
    rw [hv] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    subst hs
    cases it with
    | andImm d a k =>
      simp only [RItem.tyVals] at hv
      split at hv <;> simp only [Option.some.injEq, reduceCtorEq] at hv
      rename_i x hT
      subst hv
      have ha := h a
      rw [hT] at ha
      simp only [RTy.Has] at ha
      refine ⟨trivial, RTy.All.upd h (.cons ⟨rfl, ?_⟩ .nil)⟩
      simp [RTy.Has, ha, bitsOf]
    | setpImm cmp ty p a k =>
      simp only [RItem.tyVals] at hv
      split at hv <;> simp only [Option.some.injEq, reduceCtorEq] at hv
      rename_i x hT
      subst hv
      have ha := h a
      rw [hT] at ha
      simp only [RTy.Has] at ha
      refine ⟨trivial, RTy.All.upd h (.cons ⟨rfl, ?_⟩ .nil)⟩
      simp [RTy.Has, ha, bitsOf]
    | unpack lo hi a =>
      simp only [RItem.tyVals] at hv
      split at hv <;> simp only [Option.some.injEq, reduceCtorEq] at hv
      rename_i hT
      subst hv
      have ha := h a
      rw [hT] at ha
      obtain ⟨x, y, hxy⟩ := ha
      refine ⟨by simp [RItem.cond, hxy, splitValue, Value.bytes, FloatFmt.bytes], ?_⟩
      exact RTy.All.upd h (.cons ⟨rfl, by simp [RTy.Has, hxy, splitValue]⟩
        (.cons ⟨rfl, by simp [RTy.Has, hxy, splitValue]⟩ .nil))
    | selp d a b p =>
      simp only [RItem.tyVals] at hv
      split at hv
      case h_2 => cases hv
      rename_i bb hT
      cases ho : opndTy T (if bb then a else b) with
      | none => rw [ho] at hv; cases hv
      | some ty =>
        rw [ho] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        subst hv
        have hp := h p
        rw [hT] at hp
        simp only [RTy.Has] at hp
        obtain ⟨h1, h2⟩ := opndTy_has h ho
        refine ⟨by simp only [RItem.cond, hp, predOf]; exact h2, ?_⟩
        exact RTy.All.upd h (.cons ⟨rfl, by simp only [hp, predOf]; exact h1⟩ .nil)
    | fmax d a b c =>
      simp only [RItem.tyVals] at hv
      split at hv <;> simp only [Option.some.injEq, reduceCtorEq] at hv
      rename_i hc
      subst hv
      obtain ⟨ha, hb, hcs⟩ := hc
      have hfa := h a
      have hfb := h b
      rw [ha] at hfa
      rw [hb] at hfb
      obtain ⟨x, hx⟩ := hfa
      obtain ⟨y, hy⟩ := hfb
      have vx : valFloat .f32 (V a) = .ok x := by simp [hx, valFloat, pure, Except.pure]
      have vy : valFloat .f32 (V b) = .ok y := by simp [hy, valFloat, pure, Except.pure]
      have hm : ∃ z, maxE (RItem.maxSrcs V a b c) = .ok (.float .f32 z) := by
        cases c with
        | none => exact ⟨_, maxE_fin2 vx vy⟩
        | some c =>
          have hfc := h c
          rw [hcs c (by simp)] at hfc
          obtain ⟨z, hz⟩ := hfc
          have vz : valFloat .f32 (V c) = .ok z := by simp [hz, valFloat, pure, Except.pure]
          exact ⟨_, maxE_fin3 vx vy vz⟩
      obtain ⟨z, hz⟩ := hm
      refine ⟨⟨_, hz⟩, RTy.All.upd h (.cons ⟨rfl, ⟨z, by simp [hz, okVal]⟩⟩ .nil)⟩

/-- **A run whose shape check succeeds is accepted.** -/
theorem rCond_of_rTy : ∀ {its : List RItem} {T : Nat → RTy} {V : Nat → Value},
    RTy.All T V → (rTy T its).isSome = true → rCond V its
  | [], _, _, _, _ => trivial
  | it :: its, T, V, h, hs => by
    simp only [rTy] at hs
    cases hT : it.tyStep T with
    | none => rw [hT] at hs; cases hs
    | some T' =>
      rw [hT] at hs
      obtain ⟨hc, h'⟩ := RItem.tyStep_sound h hT
      exact ⟨hc, rCond_of_rTy h' hs⟩

end



noncomputable section

/-- The shapes of the listed registers. -/
@[expose] def tyOf (tys : List (Nat × RTy)) (r : Nat) : RTy := (tys.lookup r).getD .any

theorem mem_of_lookup_ty {tys : List (Nat × RTy)} {r : Nat} {ty : RTy}
    (h : tys.lookup r = some ty) : (r, ty) ∈ tys := by
  induction tys with
  | nil => simp at h
  | cons p ps ih =>
    obtain ⟨r', ty'⟩ := p
    by_cases hr : r = r'
    · subst hr
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · have hb : (r == r') = false := by simpa using hr
      simp only [List.lookup_cons, hb] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- **The shapes of the listed registers hold** when each listed value has its shape. -/
theorem all_tyOf {tys : List (Nat × RTy)} {V : Nat → Value}
    (h : ∀ p ∈ tys, p.2.Has (V p.1)) : RTy.All (tyOf tys) V := by
  intro r
  unfold tyOf
  cases hl : tys.lookup r with
  | none => trivial
  | some ty => exact h (r, ty) (mem_of_lookup_ty hl)

/-- Packs of single-precision words have four-byte sources. -/
theorem packsOk_of_ty {T : Nat → RTy} {V : Nat → Value} (h : RTy.All T V)
    {ps : List (Nat × Nat × Nat)}
    (hc : ps.all (fun p => T p.2.1 == .f32 && T p.2.2 == .f32) = true) : packsOk V ps = true := by
  unfold packsOk
  rw [List.all_eq_true] at hc ⊢
  intro p hp
  have := hc p hp
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨h1, h2⟩ := this
  have a1 := h p.2.1
  have a2 := h p.2.2
  rw [h1] at a1
  rw [h2] at a2
  obtain ⟨x, hx⟩ := a1
  obtain ⟨y, hy⟩ := a2
  simp [hx, hy, Value.bytes, FloatFmt.bytes]

end

end PTX.Kernels.FlashAttn4Fwd.Proof
-- ===== from FactsSoftAcceptBase =====
/-! # Shapes of the softmax words

When the words of a state are single-precision numbers, their packs are pairs of them
(`has_join`) and their selected halves are numbers (`half_has`): the shapes the read runs of the
softmax need (`ReadRunTy`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem has_join {a b : Value} (ha : RTy.Has .f32 a) (hb : RTy.Has .f32 b) :
    RTy.Has .f32x2 (joinValue a b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x, y, rfl⟩

theorem half_has {w : Nat → Value} (hf : ∀ k < 128, RTy.Has .f32 (w k)) {k : Nat}
    (hk : k < 128) : RTy.Has .f32 (half w k) := by
  unfold half
  split
  · obtain ⟨x, hx⟩ := hf k hk
    obtain ⟨y, hy⟩ := hf (k + 1) (by omega)
    exact ⟨x, by rw [hx, hy]; rfl⟩
  · obtain ⟨x, hx⟩ := hf (k - 1) (by omega)
    obtain ⟨y, hy⟩ := hf k hk
    exact ⟨y, by rw [hx, hy]; rfl⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
-- ===== from FactsSoftAccept0 =====
/-! # The first tile's row maximum accepts single-precision words (runs 1-3)

Each read run of the first tile's row maximum is accepted when the words are single-precision
numbers (`rCond_of_rTy`): the shapes of the registers it reads first (`tys_*`) hold, and its
shape check succeeds. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

/-- The shapes of the registers `readsMax0_1341` reads first. -/
@[expose] def tys_1341 : List (Nat × RTy) :=
  [(1008, .bits (BitVec.ofNat 64 4294967295)), (4106, .f32x2), (4105, .f32x2), (4104, .f32x2),
   (4103, .f32x2), (3945, .f32x2), (3946, .f32x2), (3947, .f32x2), (3948, .f32x2),
   (3949, .f32x2), (3950, .f32x2), (3951, .f32x2), (3952, .f32x2), (3953, .f32x2),
   (3954, .f32x2), (3955, .f32x2), (3956, .f32x2)]

theorem accept_1341 {L : Launch} {g : Nat} {d : D}
    (hf : ∀ k < 128, RTy.Has .f32 (d.w k)) :
    rCond (valueEx (valueOf L g d) (exMax0_1341 L d)) readsMax0_1341 := by
  refine rCond_of_rTy (T := tyOf tys_1341) (all_tyOf fun p hp => ?_) (by decide +kernel)
  simp only [tys_1341, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals simp only [valueEx, valueOf, softLookupLit,
    Option.getD_some, exMax0_1341]
  all_goals first
    | exact has_join (hf _ (by norm_num)) (hf _ (by norm_num))
    | rfl

/-- The shapes of the registers `readsMax0_1455` reads first. -/
@[expose] def tys_1455 : List (Nat × RTy) :=
  [(1011, .bits (BitVec.ofNat 64 4294967295)), (3957, .f32x2), (3958, .f32x2), (3959, .f32x2),
   (3960, .f32x2), (3961, .f32x2), (3962, .f32x2), (3963, .f32x2), (3964, .f32x2),
   (3965, .f32x2), (3966, .f32x2), (3967, .f32x2), (3968, .f32x2), (3969, .f32x2),
   (3970, .f32x2), (3971, .f32x2), (3972, .f32x2)]

theorem accept_1455 {L : Launch} {g : Nat} {d : D}
    (hf : ∀ k < 128, RTy.Has .f32 (d.w k)) :
    rCond (valueEx (valueOf L g d) (exMax0_1455 L d)) readsMax0_1455 := by
  refine rCond_of_rTy (T := tyOf tys_1455) (all_tyOf fun p hp => ?_) (by decide +kernel)
  simp only [tys_1455, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals simp only [valueEx, valueOf, softLookupLit,
    Option.getD_some, exMax0_1455]
  all_goals first
    | exact has_join (hf _ (by norm_num)) (hf _ (by norm_num))
    | rfl

/-- The shapes of the registers `readsMax0_1569` reads first. -/
@[expose] def tys_1569 : List (Nat × RTy) :=
  [(1013, .bits (BitVec.ofNat 64 4294967295)), (3973, .f32x2), (3974, .f32x2), (3975, .f32x2),
   (3976, .f32x2), (3977, .f32x2), (3978, .f32x2), (3979, .f32x2), (3980, .f32x2),
   (3981, .f32x2), (3982, .f32x2), (3983, .f32x2), (3984, .f32x2), (3985, .f32x2),
   (3986, .f32x2), (3987, .f32x2), (3988, .f32x2)]

theorem accept_1569 {L : Launch} {g : Nat} {d : D}
    (hf : ∀ k < 128, RTy.Has .f32 (d.w k)) :
    rCond (valueEx (valueOf L g d) (exMax0_1569 L d)) readsMax0_1569 := by
  refine rCond_of_rTy (T := tyOf tys_1569) (all_tyOf fun p hp => ?_) (by decide +kernel)
  simp only [tys_1569, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals simp only [valueEx, valueOf, softLookupLit,
    Option.getD_some, exMax0_1569]
  all_goals first
    | exact has_join (hf _ (by norm_num)) (hf _ (by norm_num))
    | rfl

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
-- ===== from FactsSoftAccept1 =====
/-! # The first tile's row maximum accepts single-precision words (run 4)

The last read run of the first tile's row maximum, as `FactsSoftAccept0`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

/-- The shapes of the registers `readsMax0_1683` reads first. -/
@[expose] def tys_1683 : List (Nat × RTy) :=
  [(1015, .bits (BitVec.ofNat 64 4294967295)), (3989, .f32x2), (3990, .f32x2), (3991, .f32x2),
   (3992, .f32x2), (3993, .f32x2), (3994, .f32x2), (3995, .f32x2), (3996, .f32x2),
   (3997, .f32x2), (3998, .f32x2), (3999, .f32x2), (4000, .f32x2), (4001, .f32x2),
   (4002, .f32x2), (4003, .f32x2), (4004, .f32x2), (1237, .f32), (1239, .f32), (1243, .f32),
   (1245, .f32), (1249, .f32), (1251, .f32), (1255, .f32), (1257, .f32), (1261, .f32),
   (1263, .f32), (1267, .f32), (1269, .f32), (1273, .f32), (1275, .f32), (1279, .f32),
   (1281, .f32), (1285, .f32), (1287, .f32), (1291, .f32), (1293, .f32), (1297, .f32),
   (1299, .f32), (1303, .f32), (1305, .f32), (1309, .f32), (1311, .f32), (1315, .f32),
   (1317, .f32), (1321, .f32), (1323, .f32), (1327, .f32), (1328, .f32), (1333, .f32),
   (1335, .f32), (1339, .f32), (1341, .f32), (1345, .f32), (1347, .f32), (1351, .f32),
   (1353, .f32), (1357, .f32), (1359, .f32), (1363, .f32), (1365, .f32), (1369, .f32),
   (1371, .f32), (1375, .f32), (1377, .f32), (1381, .f32), (1383, .f32), (1387, .f32),
   (1389, .f32), (1393, .f32), (1395, .f32), (1399, .f32), (1401, .f32), (1405, .f32),
   (1407, .f32), (1411, .f32), (1413, .f32), (1417, .f32), (1419, .f32), (1423, .f32),
   (1424, .f32), (1429, .f32), (1431, .f32), (1435, .f32), (1437, .f32), (1441, .f32),
   (1443, .f32), (1447, .f32), (1449, .f32), (1453, .f32), (1455, .f32), (1459, .f32),
   (1461, .f32), (1465, .f32), (1467, .f32), (1471, .f32), (1473, .f32), (1477, .f32),
   (1479, .f32), (1483, .f32), (1485, .f32), (1489, .f32), (1491, .f32), (1495, .f32),
   (1497, .f32), (1501, .f32), (1503, .f32), (1507, .f32), (1509, .f32), (1513, .f32),
   (1515, .f32), (1519, .f32), (1520, .f32)]

theorem accept_1683 {L : Launch} {g : Nat} {d : D}
    (hf : ∀ k < 128, RTy.Has .f32 (d.w k)) :
    rCond (valueEx (valueOf L g d) (exMax0_1683 L d)) readsMax0_1683 := by
  refine rCond_of_rTy (T := tyOf tys_1683) (all_tyOf fun p hp => ?_) (by decide +kernel)
  simp only [tys_1683, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [valueEx, valueOf, softLookupLit,
    Option.getD_some, exMax0_1683]
  all_goals first
    | exact has_join (hf _ (by norm_num)) (hf _ (by norm_num))
    | exact half_has hf (by norm_num)
    | rfl

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
-- ===== from FactsSoftAccept2 =====
/-! # Loop tiles' row maximum and the packs accept single-precision words

The loop tile's read run (`accept_2796`) and the packs after each load (`packs_ok_*`) are
accepted when the words are single-precision numbers. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

/-- The shapes of the registers `readsMax1_2796` reads first. -/
@[expose] def tys_2796 : List (Nat × RTy) :=
  [(4488, .f32x2), (3932, .f32), (4487, .f32x2), (4486, .f32x2), (4485, .f32x2), (4005, .f32x2),
   (4006, .f32x2), (4007, .f32x2), (4008, .f32x2), (4009, .f32x2), (4010, .f32x2),
   (4011, .f32x2), (4012, .f32x2), (4013, .f32x2), (4014, .f32x2), (4015, .f32x2),
   (4016, .f32x2), (4017, .f32x2), (4018, .f32x2), (4019, .f32x2), (4020, .f32x2),
   (4021, .f32x2), (4022, .f32x2), (4023, .f32x2), (4024, .f32x2), (4025, .f32x2),
   (4026, .f32x2), (4027, .f32x2), (4028, .f32x2), (4029, .f32x2), (4030, .f32x2),
   (4031, .f32x2), (4032, .f32x2), (4033, .f32x2), (4034, .f32x2), (4035, .f32x2),
   (4036, .f32x2), (4037, .f32x2), (4038, .f32x2), (4039, .f32x2), (4040, .f32x2),
   (4041, .f32x2), (4042, .f32x2), (4043, .f32x2), (4044, .f32x2), (4045, .f32x2),
   (4046, .f32x2), (4047, .f32x2), (4048, .f32x2), (4049, .f32x2), (4050, .f32x2),
   (4051, .f32x2), (4052, .f32x2), (4053, .f32x2), (4054, .f32x2), (4055, .f32x2),
   (4056, .f32x2), (4057, .f32x2), (4058, .f32x2), (4059, .f32x2), (4060, .f32x2),
   (4061, .f32x2), (4062, .f32x2), (4063, .f32x2), (4064, .f32x2)]

variable {L : Launch} {g : Nat}

theorem accept_2796 {d : D} (hf : ∀ k < 128, RTy.Has .f32 (d.w k)) (hm : RTy.Has .f32 d.m) :
    rCond (valueEx (valueOf L g d) (packVals (valueEx (valueOf L g d) []) (ldPacks true 3) ++
      [])) readsMax1_2796 := by
  refine rCond_of_rTy (T := tyOf tys_2796) (all_tyOf fun p hp => ?_) (by decide +kernel)
  simp only [tys_2796, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [valueEx, valueOf, softLookupLit,
    Option.getD_some, packVals, ldPacks,
    List.append_nil, List.nil_append, List.cons_append]
  all_goals first
    | exact has_join (hf _ (by norm_num)) (hf _ (by norm_num))
    | exact hm

/-- The shapes of the sources of the packs after load `0`. -/
@[expose] def tysP_F0 : List (Nat × RTy) :=
  [(1132, .f32), (1133, .f32), (1130, .f32), (1131, .f32), (1128, .f32), (1129, .f32),
   (1126, .f32), (1127, .f32), (1124, .f32), (1125, .f32), (1122, .f32), (1123, .f32),
   (1120, .f32), (1121, .f32), (1118, .f32), (1119, .f32), (1116, .f32), (1117, .f32),
   (1114, .f32), (1115, .f32), (1112, .f32), (1113, .f32), (1110, .f32), (1111, .f32),
   (1108, .f32), (1109, .f32), (1106, .f32), (1107, .f32), (1104, .f32), (1105, .f32),
   (1102, .f32), (1103, .f32)]

theorem packs_ok_F0 {d : D} (hf : ∀ k < 32, RTy.Has .f32 (d.w k)) :
    packsOk (valueEx (valueOf L g d) []) (ldPacks false 0) = true := by
  refine packsOk_of_ty (T := tyOf tysP_F0) (all_tyOf fun p hp => ?_) (by decide +kernel)
  simp only [tysP_F0, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals simp only [valueEx, valueOf, softLookupLit,
    Option.getD_some]
  all_goals exact hf _ (by norm_num)

/-- The shapes of the sources of the packs after load `1`. -/
@[expose] def tysP_F1 : List (Nat × RTy) :=
  [(1164, .f32), (1165, .f32), (1162, .f32), (1163, .f32), (1160, .f32), (1161, .f32),
   (1158, .f32), (1159, .f32), (1156, .f32), (1157, .f32), (1154, .f32), (1155, .f32),
   (1152, .f32), (1153, .f32), (1150, .f32), (1151, .f32), (1148, .f32), (1149, .f32),
   (1146, .f32), (1147, .f32), (1144, .f32), (1145, .f32), (1142, .f32), (1143, .f32),
   (1140, .f32), (1141, .f32), (1138, .f32), (1139, .f32), (1136, .f32), (1137, .f32),
   (1134, .f32), (1135, .f32)]

theorem packs_ok_F1 {d : D} (hf : ∀ k < 64, RTy.Has .f32 (d.w k)) :
    packsOk (valueEx (valueOf L g d) []) (ldPacks false 1) = true := by
  refine packsOk_of_ty (T := tyOf tysP_F1) (all_tyOf fun p hp => ?_) (by decide +kernel)
  simp only [tysP_F1, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals simp only [valueEx, valueOf, softLookupLit,
    Option.getD_some]
  all_goals exact hf _ (by norm_num)

/-- The shapes of the sources of the packs after load `2`. -/
@[expose] def tysP_F2 : List (Nat × RTy) :=
  [(1196, .f32), (1197, .f32), (1194, .f32), (1195, .f32), (1192, .f32), (1193, .f32),
   (1190, .f32), (1191, .f32), (1188, .f32), (1189, .f32), (1186, .f32), (1187, .f32),
   (1184, .f32), (1185, .f32), (1182, .f32), (1183, .f32), (1180, .f32), (1181, .f32),
   (1178, .f32), (1179, .f32), (1176, .f32), (1177, .f32), (1174, .f32), (1175, .f32),
   (1172, .f32), (1173, .f32), (1170, .f32), (1171, .f32), (1168, .f32), (1169, .f32),
   (1166, .f32), (1167, .f32)]

theorem packs_ok_F2 {d : D} (hf : ∀ k < 96, RTy.Has .f32 (d.w k)) :
    packsOk (valueEx (valueOf L g d) []) (ldPacks false 2) = true := by
  refine packsOk_of_ty (T := tyOf tysP_F2) (all_tyOf fun p hp => ?_) (by decide +kernel)
  simp only [tysP_F2, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals simp only [valueEx, valueOf, softLookupLit,
    Option.getD_some]
  all_goals exact hf _ (by norm_num)

/-- The shapes of the sources of the packs after load `3`. -/
@[expose] def tysP_F3 : List (Nat × RTy) :=
  [(1228, .f32), (1229, .f32), (1226, .f32), (1227, .f32), (1224, .f32), (1225, .f32),
   (1222, .f32), (1223, .f32), (1220, .f32), (1221, .f32), (1218, .f32), (1219, .f32),
   (1216, .f32), (1217, .f32), (1214, .f32), (1215, .f32), (1212, .f32), (1213, .f32),
   (1210, .f32), (1211, .f32), (1208, .f32), (1209, .f32), (1206, .f32), (1207, .f32),
   (1204, .f32), (1205, .f32), (1202, .f32), (1203, .f32), (1200, .f32), (1201, .f32),
   (1198, .f32), (1199, .f32)]

theorem packs_ok_F3 {d : D} (hf : ∀ k < 128, RTy.Has .f32 (d.w k)) :
    packsOk (valueEx (valueOf L g d) []) (ldPacks false 3) = true := by
  refine packsOk_of_ty (T := tyOf tysP_F3) (all_tyOf fun p hp => ?_) (by decide +kernel)
  simp only [tysP_F3, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals simp only [valueEx, valueOf, softLookupLit,
    Option.getD_some]
  all_goals exact hf _ (by norm_num)

/-- The shapes of the sources of the packs after load `0`. -/
@[expose] def tysP_T0 : List (Nat × RTy) :=
  [(2095, .f32), (2096, .f32), (2093, .f32), (2094, .f32), (2091, .f32), (2092, .f32),
   (2089, .f32), (2090, .f32), (2087, .f32), (2088, .f32), (2085, .f32), (2086, .f32),
   (2083, .f32), (2084, .f32), (2081, .f32), (2082, .f32), (2079, .f32), (2080, .f32),
   (2077, .f32), (2078, .f32), (2075, .f32), (2076, .f32), (2073, .f32), (2074, .f32),
   (2071, .f32), (2072, .f32), (2069, .f32), (2070, .f32), (2067, .f32), (2068, .f32),
   (2065, .f32), (2066, .f32)]

theorem packs_ok_T0 {d : D} (hf : ∀ k < 32, RTy.Has .f32 (d.w k)) :
    packsOk (valueEx (valueOf L g d) []) (ldPacks true 0) = true := by
  refine packsOk_of_ty (T := tyOf tysP_T0) (all_tyOf fun p hp => ?_) (by decide +kernel)
  simp only [tysP_T0, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals simp only [valueEx, valueOf, softLookupLit,
    Option.getD_some]
  all_goals exact hf _ (by norm_num)

/-- The shapes of the sources of the packs after load `1`. -/
@[expose] def tysP_T1 : List (Nat × RTy) :=
  [(2127, .f32), (2128, .f32), (2125, .f32), (2126, .f32), (2123, .f32), (2124, .f32),
   (2121, .f32), (2122, .f32), (2119, .f32), (2120, .f32), (2117, .f32), (2118, .f32),
   (2115, .f32), (2116, .f32), (2113, .f32), (2114, .f32), (2111, .f32), (2112, .f32),
   (2109, .f32), (2110, .f32), (2107, .f32), (2108, .f32), (2105, .f32), (2106, .f32),
   (2103, .f32), (2104, .f32), (2101, .f32), (2102, .f32), (2099, .f32), (2100, .f32),
   (2097, .f32), (2098, .f32)]

theorem packs_ok_T1 {d : D} (hf : ∀ k < 64, RTy.Has .f32 (d.w k)) :
    packsOk (valueEx (valueOf L g d) []) (ldPacks true 1) = true := by
  refine packsOk_of_ty (T := tyOf tysP_T1) (all_tyOf fun p hp => ?_) (by decide +kernel)
  simp only [tysP_T1, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals simp only [valueEx, valueOf, softLookupLit,
    Option.getD_some]
  all_goals exact hf _ (by norm_num)

/-- The shapes of the sources of the packs after load `2`. -/
@[expose] def tysP_T2 : List (Nat × RTy) :=
  [(2159, .f32), (2160, .f32), (2157, .f32), (2158, .f32), (2155, .f32), (2156, .f32),
   (2153, .f32), (2154, .f32), (2151, .f32), (2152, .f32), (2149, .f32), (2150, .f32),
   (2147, .f32), (2148, .f32), (2145, .f32), (2146, .f32), (2143, .f32), (2144, .f32),
   (2141, .f32), (2142, .f32), (2139, .f32), (2140, .f32), (2137, .f32), (2138, .f32),
   (2135, .f32), (2136, .f32), (2133, .f32), (2134, .f32), (2131, .f32), (2132, .f32),
   (2129, .f32), (2130, .f32)]

theorem packs_ok_T2 {d : D} (hf : ∀ k < 96, RTy.Has .f32 (d.w k)) :
    packsOk (valueEx (valueOf L g d) []) (ldPacks true 2) = true := by
  refine packsOk_of_ty (T := tyOf tysP_T2) (all_tyOf fun p hp => ?_) (by decide +kernel)
  simp only [tysP_T2, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals simp only [valueEx, valueOf, softLookupLit,
    Option.getD_some]
  all_goals exact hf _ (by norm_num)

/-- The shapes of the sources of the packs after load `3`. -/
@[expose] def tysP_T3 : List (Nat × RTy) :=
  [(2191, .f32), (2192, .f32), (2189, .f32), (2190, .f32), (2187, .f32), (2188, .f32),
   (2185, .f32), (2186, .f32), (2183, .f32), (2184, .f32), (2181, .f32), (2182, .f32),
   (2179, .f32), (2180, .f32), (2177, .f32), (2178, .f32), (2175, .f32), (2176, .f32),
   (2173, .f32), (2174, .f32), (2171, .f32), (2172, .f32), (2169, .f32), (2170, .f32),
   (2167, .f32), (2168, .f32), (2165, .f32), (2166, .f32), (2163, .f32), (2164, .f32),
   (2161, .f32), (2162, .f32)]

theorem packs_ok_T3 {d : D} (hf : ∀ k < 128, RTy.Has .f32 (d.w k)) :
    packsOk (valueEx (valueOf L g d) []) (ldPacks true 3) = true := by
  refine packsOk_of_ty (T := tyOf tysP_T3) (all_tyOf fun p hp => ?_) (by decide +kernel)
  simp only [tysP_T3, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals simp only [valueEx, valueOf, softLookupLit,
    Option.getD_some]
  all_goals exact hf _ (by norm_num)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
-- ===== from FactsSoftShape =====
/-! # Accepting an outcome run by its operand shapes

A proof tool for the softmax machine's conditions (`oCond`, `chainCond`). A run is accepted
when every register it reads holds a value of a known shape: a single-precision number (`f32`,
`num`, a 32-bit word `sbits`), a pair of half-precision numbers (`h2`), a pair of two such values
(`pr`), a predicate. `oTyVals` computes the shapes an item writes, or fails when the item's
condition does not follow from the shapes (each floating instruction on numbers has the ideal
outcome: `mulE_fin`, `fma2E_fin`, …); `chainTy` runs the pieces. When the shape check succeeds
(decided on concrete shapes) and the values have the shapes, the run is accepted
(`chainCond_of_chainTy`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-! `OTy` is defined in `Contracts.lean` (under `Softmax.OTy`). -/

/-- A value of a shape. -/
@[expose] def OTy.Has : OTy → Value → Prop
  | .f32, v => ∃ x, v = .float .f32 x
  | .sbits, v => (∃ b : BitVec 64, v = .bits 32 b ∧ b.toNat < 2 ^ 32) ∧
      ∃ x, valFloat .f32 v = .ok x
  | .num, v => ∃ x, valFloat .f32 v = .ok x
  | .h2, v => ∃ x y, v = .pair (.float .f16 x) (.float .f16 y)
  | .pr a b, v => v.bytes = 8 ∧ a.Has (splitValue 64 v).1 ∧ b.Has (splitValue 64 v).2
  | .pred, v => ∃ b, v = .pred b
  | .any, _ => True

/-- A shape whose values read as single-precision numbers. -/
@[expose] def OTy.isNum : OTy → Bool
  | .f32 | .sbits | .num => true
  | _ => false

/-- A shape whose values have four bytes. -/
@[expose] def OTy.leaf4 : OTy → Bool
  | .f32 | .sbits | .num | .h2 => true
  | _ => false

/-- A shape whose values are neither words nor slices. -/
@[expose] def OTy.nonBits : OTy → Bool
  | .f32 | .h2 => true
  | _ => false

/-- A pair of numbers. -/
@[expose] def OTy.pairNum : OTy → Bool
  | .pr a b => a.isNum && b.isNum
  | _ => false

theorem OTy.num_of {s : OTy} {v : Value} (hs : s.isNum = true) (h : s.Has v) :
    ∃ x, valFloat .f32 v = .ok x := by
  cases s <;> simp only [OTy.isNum, reduceCtorEq] at hs
  · obtain ⟨x, rfl⟩ := h
    exact ⟨x, valFloat_float⟩
  · exact h.2
  · exact h

theorem OTy.bytes4 {s : OTy} {v : Value} (hs : s.leaf4 = true) (h : s.Has v) : v.bytes = 4 := by
  cases s <;> simp only [OTy.leaf4, reduceCtorEq] at hs
  · obtain ⟨x, rfl⟩ := h
    rfl
  · obtain ⟨⟨b, rfl, -⟩, -⟩ := h
    rfl
  · obtain ⟨x, hx⟩ := h
    exact valFloat_bytes hx
  · obtain ⟨x, y, rfl⟩ := h
    rfl

theorem OTy.join_pair {s : OTy} {a b : Value} (hs : s.nonBits = true) (h : s.Has a) :
    joinValue a b = .pair a b := by
  cases s <;> simp only [OTy.nonBits, reduceCtorEq] at hs
  · obtain ⟨x, rfl⟩ := h
    cases b <;> rfl
  · obtain ⟨x, y, rfl⟩ := h
    cases b <;> rfl

theorem OTy.join_pair' {s : OTy} {a b : Value} (hs : s.nonBits = true) (h : s.Has b) :
    joinValue a b = .pair a b := by
  cases s <;> simp only [OTy.nonBits, reduceCtorEq] at hs
  · obtain ⟨x, rfl⟩ := h
    cases a with
    | slice w o n => cases o <;> rfl
    | _ => rfl
  · obtain ⟨x, y, rfl⟩ := h
    cases a with
    | slice w o n => cases o <;> rfl
    | _ => rfl

/-- The pair of a 32-bit word with itself splits into it. -/
theorem join_self_bits {b : BitVec 64} (hb : b.toNat < 2 ^ 32) :
    splitValue 64 (joinValue (.bits 32 b) (.bits 32 b)) = (.bits 32 b, .bits 32 b) ∧
      (joinValue (.bits 32 b) (.bits 32 b)).bytes = 8 := by
  simp only [joinValue, splitValue, truncBits, and_self, show 2 * 32 ≤ 64 by norm_num,
    ↓reduceIte, Prod.mk.injEq, Value.bits.injEq, true_and, Value.bytes]
  refine ⟨?_, by norm_num⟩
  have key : b ||| b <<< 32 = BitVec.ofNat 64 (b.toNat * 2 ^ 32 + b.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      Nat.or_comm, lor_eq_add (k := 32) (by omega) hb]
    omega
  have hX : b.toNat * 4294967296 + b.toNat < 18446744073709551616 := by omega
  have h1 : (b.toNat * 4294967296 + b.toNat) % 4294967296 = b.toNat := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hb
  have h2 : (b.toNat * 4294967296 + b.toNat) / 4294967296 = b.toNat := by
    rw [Nat.mul_comm, Nat.mul_add_div (by norm_num)]; omega
  have h3 : b.toNat % 18446744073709551616 = b.toNat := Nat.mod_eq_of_lt (by omega)
  have h4 : b.toNat % 4294967296 = b.toNat := Nat.mod_eq_of_lt (by omega)
  rw [key]
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_ofNat, Nat.reduceDiv, Nat.reducePow, Nat.mod_eq_of_lt hX, h1, h2,
      h3, h4]

/-! ### Constants -/

/-- The `0f` constants read as numbers: `+0` and `1`. -/
@[expose] def goodK (k : Nat) : Bool := k == 0 || k == 1065353216

/-- The comparison constants: `-∞` and `-8`. -/
@[expose] def setpK (k : Nat) : Bool := k == 4286578688 || k == 3238002688

theorem goodK_has {k : Nat} (h : goodK k = true) :
    OTy.sbits.Has (.bits 32 (BitVec.ofNat 64 k)) := by
  simp only [goodK, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact ⟨⟨_, rfl, by decide⟩, _, valFloat_zero⟩
  · exact ⟨⟨_, rfl, by decide⟩, _, valFloat_one⟩

theorem setpK_read {k : Nat} (h : setpK k = true) :
    ∃ e, Assumption.readEReal .f32 (.bits 32 (BitVec.ofNat 64 k)) = some (.ok e) := by
  simp only [setpK, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact ⟨⊥, rfl⟩
  · exact ⟨_, readEReal_of_valFloat neg8⟩

/-! ### Items -/

/-- The shape of a register or `0f` operand. -/
@[expose] def opTy (T : Nat → OTy) : Opnd → Option OTy
  | .reg r => some (T r)
  | .f32imm k => if goodK k then some .sbits else none
  | _ => none

/-- The shapes an item writes, or `none` when its condition does not follow from the shapes. -/
@[expose] def oTyVals (T : Nat → OTy) : OItem → Option (List (Nat × OTy))
  | .movImm d b => if goodK b then some [(d, .sbits)] else none
  | .mov d a => if (T a).leaf4 then some [(d, T a)] else none
  | .pack d a b =>
    if (T a).leaf4 && (T b).leaf4 && ((T a).nonBits || (T b).nonBits) then
      some [(d, .pr (T a) (T b))]
    else if a == b && T a == .sbits then some [(d, .pr .sbits .sbits)] else none
  | .unpack lo hi a => match T a with
    | .pr s u => if s.leaf4 && u.leaf4 then some [(lo, s), (hi, u)] else none
    | _ => none
  | .fma2 d a b c =>
    if (T a).pairNum && (T b).pairNum && (T c).pairNum then some [(d, .pr .f32 .f32)] else none
  | .add2 d a b => if (T a).pairNum && (T b).pairNum then some [(d, .pr .f32 .f32)] else none
  | .ex2 _ d a => if (T a).isNum then some [(d, .f32)] else none
  | .cvt d a b => if (T a).isNum && (T b).isNum then some [(d, .h2)] else none
  | .mul _ d a b => if (T a).isNum && (T b).isNum then some [(d, .f32)] else none
  | .sub _ d a b => if (T a).isNum && (T b).isNum then some [(d, .f32)] else none
  | .add _ d a b => if (T a).isNum && (T b).isNum then some [(d, .f32)] else none
  | .selp d a b p => match T p, opTy T a, opTy T b with
    | .pred, some sa, some sb =>
      if sa == sb && sa.leaf4 then some [(d, sa)]
      else if sa.isNum && sb.isNum then some [(d, .num)] else none
    | _, _, _ => none
  | .setp c _ p a k =>
    if (T a).isNum && setpK k && (fcmpBase c).isSome then some [(p, .pred)] else none

/-- Values of shapes `T`. -/
@[expose] def OTy.All (T : Nat → OTy) (V : Nat → Value) : Prop := ∀ r, (T r).Has (V r)

/-- The shapes after writing `tys`. -/
@[expose] def tyUpdO (T : Nat → OTy) (tys : List (Nat × OTy)) : Nat → OTy :=
  tys.foldl (fun (T : Nat → OTy) (p : Nat × OTy) => Function.update T p.1 p.2) T

theorem OTy.All.upd : ∀ {T : Nat → OTy} {V : Nat → Value} {tys : List (Nat × OTy)}
    {vs : List (Nat × Value)}, OTy.All T V →
    List.Forall₂ (fun p q => p.1 = q.1 ∧ p.2.Has q.2) tys vs →
    OTy.All (tyUpdO T tys)
      (vs.foldl (fun (V : Nat → Value) (p : Nat × Value) => Function.update V p.1 p.2) V)
  | _, _, [], [], h, .nil => h
  | T, V, p :: tys, q :: vs, h, .cons hpq hr => by
    obtain ⟨h1, h2⟩ := hpq
    simp only [tyUpdO, List.foldl_cons]
    refine OTy.All.upd (T := Function.update T p.1 p.2) (V := Function.update V q.1 q.2)
      (fun r => ?_) hr
    by_cases hr : r = p.1
    · subst hr
      rw [Function.update_self, h1, Function.update_self]
      exact h2
    · rw [Function.update_of_ne hr, Function.update_of_ne (h1 ▸ hr)]
      exact h r

theorem opTy_has {T : Nat → OTy} {V : Nat → Value} (h : OTy.All T V) {o : Opnd} {s : OTy}
    (ho : opTy T o = some s) : s.Has (opndVal V o) := by
  cases o with
  | reg r =>
    simp only [opTy, Option.some.injEq] at ho
    subst ho
    exact h r
  | f32imm k =>
    simp only [opTy] at ho
    split_ifs at ho with hk
    simp only [Option.some.injEq] at ho
    subst ho
    exact goodK_has hk
  | _ => simp [opTy] at ho

theorem pairNum_read {s : OTy} {v : Value} (hs : s.pairNum = true) (h : s.Has v) :
    (∃ x, valFloat .f32 (splitValue 64 v).1 = .ok x) ∧
      ∃ y, valFloat .f32 (splitValue 64 v).2 = .ok y := by
  cases s with
  | pr a b =>
    simp only [OTy.pairNum, Bool.and_eq_true] at hs
    exact ⟨OTy.num_of hs.1 h.2.1, OTy.num_of hs.2 h.2.2⟩
  | _ => simp [OTy.pairNum] at hs

theorem has_pair_f32 (x y : ℝ) : (OTy.pr .f32 .f32).Has (.pair (.float .f32 x) (.float .f32 y)) :=
  ⟨rfl, ⟨x, rfl⟩, ⟨y, rfl⟩⟩

theorem setpE_ok {c : FCmp} {fz : Bool} {va vb : Value} {x y : EReal}
    (hc : (fcmpBase c).isSome = true) (hx : Assumption.readEReal .f32 va = some (.ok x))
    (hy : Assumption.readEReal .f32 vb = some (.ok y)) : ∃ r, setpE c fz va vb = .ok r := by
  obtain ⟨cmp, hcmp⟩ := Option.isSome_iff_exists.mp hc
  exact ⟨Assumption.erealCompare cmp x y, by simp only [setpE, idealSetp, hcmp, hx, hy,
    Assumption.bindRead, pure, Except.pure]⟩

/-- **An item whose shape check succeeds** accepts its operands and writes values of the
shapes. -/
theorem oTyVals_sound {T : Nat → OTy} {V : Nat → Value} (h : OTy.All T V) {it : OItem}
    {tys : List (Nat × OTy)} (ht : oTyVals T it = some tys) :
    it.cond V ∧ List.Forall₂ (fun p q => p.1 = q.1 ∧ p.2.Has q.2) tys (it.vals V) := by
  cases it with
  | movImm d b =>
    simp only [oTyVals] at ht
    split_ifs at ht with hk
    obtain rfl := Option.some.inj ht
    exact ⟨trivial, .cons ⟨rfl, goodK_has hk⟩ .nil⟩
  | mov d a =>
    simp only [oTyVals] at ht
    split_ifs at ht with hk
    obtain rfl := Option.some.inj ht
    exact ⟨OTy.bytes4 hk (h a), .cons ⟨rfl, h a⟩ .nil⟩
  | pack d a b =>
    simp only [oTyVals] at ht
    split_ifs at ht with h1 h2
    · obtain rfl := Option.some.inj ht
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h1
      obtain ⟨⟨ha, hb⟩, hn⟩ := h1
      have hb4 := OTy.bytes4 hb (h b)
      have ha4 := OTy.bytes4 ha (h a)
      have hj : joinValue (V a) (V b) = .pair (V a) (V b) := by
        rcases hn with hn | hn
        · exact OTy.join_pair hn (h a)
        · exact OTy.join_pair' hn (h b)
      refine ⟨⟨ha4, hb4⟩, .cons ⟨rfl, ?_⟩ .nil⟩
      show (OTy.pr (T a) (T b)).Has (joinValue (V a) (V b))
      rw [hj]
      refine ⟨?_, h a, h b⟩
      simp only [Value.bytes, ha4, hb4]
    · obtain rfl := Option.some.inj ht
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨rfl, hs⟩ := h2
      have hv := h a
      rw [hs] at hv
      obtain ⟨⟨bb, hbb, hlt⟩, hx⟩ := hv
      obtain ⟨hsp, hby⟩ := join_self_bits hlt
      refine ⟨⟨by rw [hbb]; rfl, by rw [hbb]; rfl⟩, .cons ⟨rfl, ?_⟩ .nil⟩
      show (OTy.pr .sbits .sbits).Has (joinValue (V a) (V a))
      rw [hbb]
      refine ⟨hby, ?_, ?_⟩ <;> rw [hsp] <;> exact ⟨⟨bb, rfl, hlt⟩, hbb ▸ hx⟩
  | unpack lo hi a =>
    simp only [oTyVals] at ht
    split at ht
    · rename_i s u hT
      split_ifs at ht with hk
      obtain rfl := Option.some.inj ht
      simp only [Bool.and_eq_true] at hk
      have hv := h a
      rw [hT] at hv
      obtain ⟨h8, hs, hu⟩ := hv
      exact ⟨⟨h8, OTy.bytes4 hk.1 hs, OTy.bytes4 hk.2 hu⟩,
        .cons ⟨rfl, hs⟩ (.cons ⟨rfl, hu⟩ .nil)⟩
    · cases ht
  | fma2 d a b c =>
    simp only [oTyVals] at ht
    split_ifs at ht with hk
    obtain rfl := Option.some.inj ht
    simp only [Bool.and_eq_true] at hk
    obtain ⟨⟨ha, hb⟩, hc⟩ := hk
    obtain ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩⟩ := pairNum_read ha (h a)
    obtain ⟨⟨y0, hy0⟩, ⟨y1, hy1⟩⟩ := pairNum_read hb (h b)
    obtain ⟨⟨z0, hz0⟩, ⟨z1, hz1⟩⟩ := pairNum_read hc (h c)
    have he := fma2E_fin hx0 hx1 hy0 hy1 hz0 hz1
    refine ⟨⟨_, he⟩, .cons ⟨rfl, ?_⟩ .nil⟩
    show (OTy.pr .f32 .f32).Has (okVal (.bits 64 0) (fma2E (V a) (V b) (V c)))
    rw [he]
    exact has_pair_f32 _ _
  | add2 d a b =>
    simp only [oTyVals] at ht
    split_ifs at ht with hk
    obtain rfl := Option.some.inj ht
    simp only [Bool.and_eq_true] at hk
    obtain ⟨ha, hb⟩ := hk
    obtain ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩⟩ := pairNum_read ha (h a)
    obtain ⟨⟨y0, hy0⟩, ⟨y1, hy1⟩⟩ := pairNum_read hb (h b)
    have he := add2E_fin hx0 hx1 hy0 hy1
    refine ⟨⟨_, he⟩, .cons ⟨rfl, ?_⟩ .nil⟩
    show (OTy.pr .f32 .f32).Has (okVal (.bits 64 0) (add2E (V a) (V b)))
    rw [he]
    exact has_pair_f32 _ _
  | ex2 fz d a =>
    simp only [oTyVals] at ht
    split_ifs at ht with hk
    obtain rfl := Option.some.inj ht
    obtain ⟨x, hx⟩ := OTy.num_of hk (h a)
    have he := ex2E_fin (fz := fz) hx
    refine ⟨⟨_, he⟩, .cons ⟨rfl, ?_⟩ .nil⟩
    show OTy.f32.Has (okVal (.bits 32 0) (ex2E fz (V a)))
    rw [he]
    exact ⟨_, rfl⟩
  | cvt d a b =>
    simp only [oTyVals] at ht
    split_ifs at ht with hk
    obtain rfl := Option.some.inj ht
    simp only [Bool.and_eq_true] at hk
    obtain ⟨x, hx⟩ := OTy.num_of hk.1 (h a)
    obtain ⟨y, hy⟩ := OTy.num_of hk.2 (h b)
    have he := cvtPairE_of_valFloat hx hy
    refine ⟨⟨_, he⟩, .cons ⟨rfl, ?_⟩ .nil⟩
    show OTy.h2.Has (okVal (.bits 32 0) (cvtPairE (V a) (V b)))
    rw [he]
    exact ⟨_, _, rfl⟩
  | mul fz d a b =>
    simp only [oTyVals] at ht
    split_ifs at ht with hk
    obtain rfl := Option.some.inj ht
    simp only [Bool.and_eq_true] at hk
    obtain ⟨x, hx⟩ := OTy.num_of hk.1 (h a)
    obtain ⟨y, hy⟩ := OTy.num_of hk.2 (h b)
    have he := mulE_fin (fz := fz) hx hy
    refine ⟨⟨_, he⟩, .cons ⟨rfl, ?_⟩ .nil⟩
    show OTy.f32.Has (okVal (.bits 32 0) (mulE fz (V a) (V b)))
    rw [he]
    exact ⟨_, rfl⟩
  | sub fz d a b =>
    simp only [oTyVals] at ht
    split_ifs at ht with hk
    obtain rfl := Option.some.inj ht
    simp only [Bool.and_eq_true] at hk
    obtain ⟨x, hx⟩ := OTy.num_of hk.1 (h a)
    obtain ⟨y, hy⟩ := OTy.num_of hk.2 (h b)
    have he := subE_fin (fz := fz) hx hy
    refine ⟨⟨_, he⟩, .cons ⟨rfl, ?_⟩ .nil⟩
    show OTy.f32.Has (okVal (.bits 32 0) (subE fz (V a) (V b)))
    rw [he]
    exact ⟨_, rfl⟩
  | add fz d a b =>
    simp only [oTyVals] at ht
    split_ifs at ht with hk
    obtain rfl := Option.some.inj ht
    simp only [Bool.and_eq_true] at hk
    obtain ⟨x, hx⟩ := OTy.num_of hk.1 (h a)
    obtain ⟨y, hy⟩ := OTy.num_of hk.2 (h b)
    have he := floatE_add_fin (fz := fz) hx hy
    refine ⟨⟨_, he⟩, .cons ⟨rfl, ?_⟩ .nil⟩
    show OTy.f32.Has (okVal (.bits 32 0) (floatE (addI fz) [V a, V b]))
    rw [he]
    exact ⟨_, rfl⟩
  | selp d a b p =>
    simp only [oTyVals] at ht
    split at ht
    · rename_i sa sb hp ha hb
      have hsa := opTy_has h ha
      have hsb := opTy_has h hb
      split_ifs at ht with h1 h2
      · obtain rfl := Option.some.inj ht
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        obtain ⟨rfl, h4⟩ := h1
        refine ⟨?_, .cons ⟨rfl, ?_⟩ .nil⟩
        · show (if predOf (V p) then opndVal V a else opndVal V b).bytes = 4
          split
          · exact OTy.bytes4 h4 hsa
          · exact OTy.bytes4 h4 hsb
        · show sa.Has (if predOf (V p) then opndVal V a else opndVal V b)
          split
          · exact hsa
          · exact hsb
      · obtain rfl := Option.some.inj ht
        simp only [Bool.and_eq_true] at h2
        obtain ⟨xa, hxa⟩ := OTy.num_of h2.1 hsa
        obtain ⟨xb, hxb⟩ := OTy.num_of h2.2 hsb
        refine ⟨?_, .cons ⟨rfl, ?_⟩ .nil⟩
        · show (if predOf (V p) then opndVal V a else opndVal V b).bytes = 4
          split
          · exact valFloat_bytes hxa
          · exact valFloat_bytes hxb
        · show OTy.num.Has (if predOf (V p) then opndVal V a else opndVal V b)
          split
          · exact ⟨_, hxa⟩
          · exact ⟨_, hxb⟩
    · cases ht
  | setp c fz p a k =>
    simp only [oTyVals] at ht
    split_ifs at ht with hk
    obtain rfl := Option.some.inj ht
    simp only [Bool.and_eq_true] at hk
    obtain ⟨⟨ha, hK⟩, hc⟩ := hk
    obtain ⟨x, hx⟩ := OTy.num_of ha (h a)
    obtain ⟨e, he⟩ := setpK_read hK
    exact ⟨setpE_ok hc (readEReal_of_valFloat hx) he, .cons ⟨rfl, _, rfl⟩ .nil⟩

/-! ### Runs and pieces -/

/-- The shapes after a run, or `none` when an item's condition does not follow. -/
@[expose] def oTyRun (T : Nat → OTy) : List OItem → Option (Nat → OTy)
  | [] => some T
  | it :: its => (oTyVals T it).bind fun tys => oTyRun (tyUpdO T tys) its

theorem oTyRun_sound : ∀ {its : List OItem} {T T' : Nat → OTy} {V : Nat → Value},
    OTy.All T V → oTyRun T its = some T' → oCond V its ∧ OTy.All T' (oFinal V its)
  | [], T, T', V, h, ht => by
    simp only [oTyRun, Option.some.injEq] at ht
    subst ht
    exact ⟨trivial, h⟩
  | it :: its, T, T', V, h, ht => by
    simp only [oTyRun] at ht
    cases hv : oTyVals T it with
    | none => rw [hv] at ht; cases ht
    | some tys =>
      rw [hv, Option.bind_some] at ht
      obtain ⟨hc, hf⟩ := oTyVals_sound h hv
      have h' := OTy.All.upd h hf
      obtain ⟨h1, h2⟩ := oTyRun_sound h' ht
      exact ⟨⟨hc, h1⟩, h2⟩

/-- The shapes a software `exp2` instance writes: its two results, and its constants. -/
@[expose] def swTys (m : Assumption.SegMatch Assumption.CuteSlot) : List (Nat × OTy) :=
  [(segReg m .y0, .f32), (segReg m .y1, .f32)] ++
    (if m.shape.defines then m.shape.consts.map fun p => (segReg m p.1, OTy.any) else [])

/-- The shapes after a piece. -/
@[expose] def pieceTy (T : Nat → OTy) : Piece → Option (Nat → OTy)
  | .run its => oTyRun T its
  | .sw m => if (T (segReg m .x0)).isNum && (T (segReg m .x1)).isNum then
      some fun r => ((swTys m).lookup r).getD (T r) else none

theorem lookup_all : ∀ {tys : List (Nat × OTy)} {vs : List (Nat × Value)} {T : Nat → OTy}
    {V : Nat → Value}, OTy.All T V → List.Forall₂ (fun p q => p.1 = q.1 ∧ p.2.Has q.2) tys vs →
    OTy.All (fun r => (tys.lookup r).getD (T r)) (fun r => (vs.lookup r).getD (V r))
  | [], [], _, _, h, .nil => h
  | p :: tys, q :: vs, T, V, h, .cons hpq hr => by
    obtain ⟨h1, h2⟩ := hpq
    intro r
    have ih := lookup_all h hr r
    obtain ⟨k, s⟩ := p
    obtain ⟨k', v⟩ := q
    simp only at h1 h2 ih
    subst h1
    simp only [List.lookup]
    split
    · exact h2
    · exact ih

theorem forall₂_consts : ∀ (cs : List (Assumption.CuteSlot × Value))
    (m : Assumption.SegMatch Assumption.CuteSlot),
    List.Forall₂ (fun (p : Nat × OTy) (q : Nat × Value) => p.1 = q.1 ∧ p.2.Has q.2)
      (cs.map fun p => (segReg m p.1, OTy.any)) (cs.map fun p => (segReg m p.1, p.2))
  | [], _ => .nil
  | _ :: cs, m => .cons ⟨rfl, trivial⟩ (forall₂_consts cs m)

theorem pieceTy_sound {T T' : Nat → OTy} {V : Nat → Value} (h : OTy.All T V) {p : Piece}
    (ht : pieceTy T p = some T') : p.cond V ∧ OTy.All T' (p.apply V) := by
  cases p with
  | run its => exact oTyRun_sound h ht
  | sw m =>
    simp only [pieceTy] at ht
    split_ifs at ht with hk
    obtain rfl := Option.some.inj ht
    simp only [Bool.and_eq_true] at hk
    refine ⟨⟨OTy.num_of hk.1 (h _), OTy.num_of hk.2 (h _)⟩, ?_⟩
    refine lookup_all h ?_
    unfold swTys segVals
    refine List.rel_append (.cons ⟨rfl, _, rfl⟩ (.cons ⟨rfl, _, rfl⟩ .nil)) ?_
    split
    · exact forall₂_consts _ m
    · exact .nil

/-- The shapes after a list of pieces. -/
@[expose] def chainTy (T : Nat → OTy) : List Piece → Option (Nat → OTy)
  | [] => some T
  | p :: ps => (pieceTy T p).bind fun T' => chainTy T' ps

/-- **A list of pieces whose shape check succeeds is accepted.** -/
theorem chainCond_of_chainTy : ∀ {ps : List Piece} {T : Nat → OTy} {V : Nat → Value},
    OTy.All T V → (chainTy T ps).isSome = true → chainCond V ps
  | [], _, _, _, _ => trivial
  | p :: ps, T, V, h, hs => by
    simp only [chainTy] at hs
    cases hp : pieceTy T p with
    | none => rw [hp] at hs; cases hs
    | some T' =>
      rw [hp, Option.bind_some] at hs
      obtain ⟨hc, h'⟩ := pieceTy_sound h hp
      exact ⟨hc, chainCond_of_chainTy h' hs⟩

/-- **A run whose shape check succeeds is accepted.** -/
theorem oCond_of_oTyRun {its : List OItem} {T : Nat → OTy} {V : Nat → Value}
    (h : OTy.All T V) (hs : (oTyRun T its).isSome = true) : oCond V its := by
  obtain ⟨T', hT⟩ := Option.isSome_iff_exists.mp hs
  exact (oTyRun_sound h hT).1

/-! ### Initial shapes -/

/-- The shapes of a list of registers (`any` elsewhere). -/
@[expose] def tyOfO (l : List (Nat × OTy)) (r : Nat) : OTy := (l.lookup r).getD .any

theorem forall_mem_cons' {α : Type} {P : α → Prop} {a : α} {l : List α} (h1 : P a)
    (h2 : ∀ p ∈ l, P p) : ∀ p ∈ a :: l, P p := List.forall_mem_cons.mpr ⟨h1, h2⟩

theorem forall_mem_nil' {α : Type} {P : α → Prop} : ∀ p ∈ ([] : List α), P p := nofun

theorem all_tyOfO {l : List (Nat × OTy)} {V : Nat → Value} (h : ∀ p ∈ l, p.2.Has (V p.1)) :
    OTy.All (tyOfO l) V := by
  intro r
  unfold tyOfO
  induction l with
  | nil => trivial
  | cons p l ih =>
    obtain ⟨k, s⟩ := p
    simp only [List.lookup]
    split
    · rename_i he
      have := h (k, s) (by simp)
      rw [beq_iff_eq] at he
      rw [he]
      exact this
    · exact ih fun q hq => h q (by simp [hq])

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
-- ===== from FactsSoftAccept3 =====
/-! # The softmax runs accept number words

When the scale word, the words of a state and its reference maximum (and, in a loop trip, its
row sum) are single-precision numbers, the runs the machine's conditions name accept them: the
exponentials (`ExpOk0`, `ExpOk1`), the tests of the row maximum (`max0T`, `max1T`) and the
row sums (`SumOk0`, `SumOk1`). Each is a shape check (`FactsSoftShape`) from the shapes of the
registers the run reads first. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {L : Launch} {g : Nat}

theorem has_float (x : ℝ) : OTy.f32.Has (.float .f32 x) := ⟨x, rfl⟩

theorem has_scale (hsc : ScaleOk L) : OTy.sbits.Has (scaleV L) :=
  ⟨⟨_, rfl, by simp only [truncBits, BitVec.toNat_ofNat]; omega⟩, _, hsc⟩

theorem has_scale2 (hsc : ScaleOk L) :
    (OTy.pr .sbits .sbits).Has (joinValue (scaleV L) (scaleV L)) := by
  obtain ⟨⟨b, hb, hlt⟩, hx⟩ := has_scale hsc
  obtain ⟨hsp, hby⟩ := join_self_bits hlt
  rw [hb] at hx ⊢
  refine ⟨hby, ?_, ?_⟩ <;> rw [hsp] <;> exact ⟨⟨b, rfl, hlt⟩, hx⟩

theorem has_word {w : Nat → Value} (hw : WordsF32 w) {k : Nat} (hk : k < 128) :
    OTy.f32.Has (w k) := hw k hk

theorem has_words {w : Nat → Value} (hw : WordsF32 w) {j k : Nat} (hj : j < 128) (hk : k < 128) :
    (OTy.pr .f32 .f32).Has (joinValue (w j) (w k)) := by
  obtain ⟨x, hx⟩ := hw j hj
  obtain ⟨y, hy⟩ := hw k hk
  rw [hx, hy]
  exact has_pair_f32 x y

/-- The shapes of the registers the first tile's exponentials read first. -/
@[expose] def tysX0 : List (Nat × OTy) :=
  [(3901, .sbits), (1682, .f32), (1237, .f32), (1239, .f32), (4109, .pr .sbits .sbits),
   (1243, .f32), (1245, .f32), (1249, .f32), (1251, .f32), (1255, .f32), (1257, .f32),
   (1261, .f32), (1263, .f32), (1267, .f32), (1269, .f32), (1273, .f32), (1275, .f32),
   (1279, .f32), (1281, .f32), (1285, .f32), (1287, .f32), (1291, .f32), (1293, .f32),
   (1297, .f32), (1299, .f32), (1303, .f32), (1305, .f32), (1309, .f32), (1311, .f32),
   (1315, .f32), (1317, .f32), (1321, .f32), (1323, .f32), (1327, .f32), (1328, .f32),
   (1333, .f32), (1335, .f32), (1339, .f32), (1341, .f32), (1345, .f32), (1347, .f32),
   (1351, .f32), (1353, .f32), (1357, .f32), (1359, .f32), (1363, .f32), (1365, .f32),
   (1369, .f32), (1371, .f32), (1375, .f32), (1377, .f32), (1381, .f32), (1383, .f32),
   (1387, .f32), (1389, .f32), (1393, .f32), (1395, .f32), (1399, .f32), (1401, .f32),
   (1405, .f32), (1407, .f32), (1411, .f32), (1413, .f32), (1417, .f32), (1419, .f32),
   (1423, .f32), (1424, .f32), (1429, .f32), (1431, .f32), (1435, .f32), (1437, .f32),
   (1441, .f32), (1443, .f32), (1447, .f32), (1449, .f32), (1453, .f32), (1455, .f32),
   (1459, .f32), (1461, .f32), (1465, .f32), (1467, .f32), (1471, .f32), (1473, .f32),
   (1477, .f32), (1479, .f32), (1483, .f32), (1485, .f32), (1489, .f32), (1491, .f32),
   (1495, .f32), (1497, .f32), (1501, .f32), (1503, .f32), (1507, .f32), (1509, .f32),
   (1513, .f32), (1515, .f32), (1519, .f32), (1520, .f32), (1525, .f32), (1527, .f32),
   (1531, .f32), (1533, .f32), (1537, .f32), (1539, .f32), (1543, .f32), (1545, .f32),
   (1549, .f32), (1551, .f32), (1555, .f32), (1557, .f32), (1561, .f32), (1563, .f32),
   (1567, .f32), (1569, .f32), (1573, .f32), (1575, .f32), (1579, .f32), (1581, .f32),
   (1585, .f32), (1587, .f32), (1591, .f32), (1593, .f32), (1597, .f32), (1599, .f32),
   (1603, .f32), (1605, .f32), (1609, .f32), (1611, .f32), (1615, .f32), (1616, .f32)]

/-- The shapes of the registers a loop tile's exponentials read first. -/
@[expose] def tysX1 : List (Nat × OTy) :=
  [(3902, .sbits), (2391, .f32), (4488, .pr .f32 .f32), (4487, .pr .f32 .f32),
   (4486, .pr .f32 .f32), (4485, .pr .f32 .f32), (4005, .pr .f32 .f32), (4006, .pr .f32 .f32),
   (4007, .pr .f32 .f32), (4008, .pr .f32 .f32), (4009, .pr .f32 .f32), (4010, .pr .f32 .f32),
   (4011, .pr .f32 .f32), (4012, .pr .f32 .f32), (4013, .pr .f32 .f32), (4014, .pr .f32 .f32),
   (4015, .pr .f32 .f32), (4016, .pr .f32 .f32), (4017, .pr .f32 .f32), (4018, .pr .f32 .f32),
   (4019, .pr .f32 .f32), (4020, .pr .f32 .f32), (4021, .pr .f32 .f32), (4022, .pr .f32 .f32),
   (4023, .pr .f32 .f32), (4024, .pr .f32 .f32), (4025, .pr .f32 .f32), (4026, .pr .f32 .f32),
   (4027, .pr .f32 .f32), (4028, .pr .f32 .f32), (4029, .pr .f32 .f32), (4030, .pr .f32 .f32),
   (4031, .pr .f32 .f32), (4032, .pr .f32 .f32), (4033, .pr .f32 .f32), (4034, .pr .f32 .f32),
   (4035, .pr .f32 .f32), (4036, .pr .f32 .f32), (4037, .pr .f32 .f32), (4038, .pr .f32 .f32),
   (4039, .pr .f32 .f32), (4040, .pr .f32 .f32), (4041, .pr .f32 .f32), (4042, .pr .f32 .f32),
   (4043, .pr .f32 .f32), (4044, .pr .f32 .f32), (4045, .pr .f32 .f32), (4046, .pr .f32 .f32),
   (4047, .pr .f32 .f32), (4048, .pr .f32 .f32), (4049, .pr .f32 .f32), (4050, .pr .f32 .f32),
   (4051, .pr .f32 .f32), (4052, .pr .f32 .f32), (4053, .pr .f32 .f32), (4054, .pr .f32 .f32),
   (4055, .pr .f32 .f32), (4056, .pr .f32 .f32), (4057, .pr .f32 .f32), (4058, .pr .f32 .f32),
   (4059, .pr .f32 .f32), (4060, .pr .f32 .f32), (4061, .pr .f32 .f32), (4062, .pr .f32 .f32),
   (4063, .pr .f32 .f32), (4064, .pr .f32 .f32)]

/-- The shapes of the registers the first tile's row sum reads first. -/
@[expose] def tysS0 : List (Nat × OTy) :=
  [(408, .f32), (409, .f32), (410, .f32), (411, .f32), (412, .f32), (413, .f32), (414, .f32),
   (415, .f32), (416, .f32), (417, .f32), (418, .f32), (419, .f32), (420, .f32), (421, .f32),
   (422, .f32), (423, .f32), (424, .f32), (425, .f32), (426, .f32), (427, .f32), (428, .f32),
   (429, .f32), (430, .f32), (431, .f32), (432, .f32), (433, .f32), (434, .f32), (435, .f32),
   (436, .f32), (437, .f32), (438, .f32), (439, .f32), (440, .f32), (441, .f32), (442, .f32),
   (443, .f32), (444, .f32), (445, .f32), (1018, .f32), (1021, .f32), (1024, .f32), (1027, .f32),
   (446, .f32), (447, .f32), (448, .f32), (449, .f32), (450, .f32), (451, .f32), (1030, .f32),
   (1033, .f32), (1036, .f32), (1039, .f32), (452, .f32), (453, .f32), (454, .f32), (455, .f32),
   (456, .f32), (457, .f32), (1042, .f32), (1045, .f32), (1048, .f32), (1051, .f32), (458, .f32),
   (459, .f32), (460, .f32), (461, .f32), (462, .f32), (463, .f32), (464, .f32), (465, .f32),
   (1054, .f32), (1057, .f32), (1060, .f32), (1063, .f32), (466, .f32), (467, .f32), (468, .f32),
   (469, .f32), (470, .f32), (471, .f32), (1066, .f32), (1069, .f32), (1072, .f32), (1075, .f32),
   (472, .f32), (473, .f32), (474, .f32), (475, .f32), (476, .f32), (477, .f32), (1078, .f32),
   (1081, .f32), (1084, .f32), (1087, .f32), (478, .f32), (479, .f32), (480, .f32), (481, .f32),
   (482, .f32), (483, .f32), (484, .f32), (485, .f32), (486, .f32), (487, .f32), (488, .f32),
   (489, .f32), (490, .f32), (491, .f32), (492, .f32), (493, .f32), (494, .f32), (495, .f32),
   (496, .f32), (497, .f32), (498, .f32), (499, .f32), (500, .f32), (501, .f32), (502, .f32),
   (503, .f32), (504, .f32), (505, .f32), (506, .f32), (507, .f32), (508, .f32), (509, .f32),
   (510, .f32), (511, .f32)]

/-- The shapes of the registers a loop tile's row sum reads first. -/
@[expose] def tysS1 : List (Nat × OTy) :=
  [(3933, .f32), (513, .num), (514, .f32), (515, .f32), (516, .f32), (517, .f32), (518, .f32),
   (519, .f32), (520, .f32), (521, .f32), (522, .f32), (523, .f32), (524, .f32), (525, .f32),
   (526, .f32), (527, .f32), (528, .f32), (529, .f32), (530, .f32), (531, .f32), (532, .f32),
   (533, .f32), (534, .f32), (535, .f32), (536, .f32), (537, .f32), (538, .f32), (539, .f32),
   (540, .f32), (541, .f32), (542, .f32), (543, .f32), (544, .f32), (545, .f32), (546, .f32),
   (547, .f32), (548, .f32), (549, .f32), (550, .f32), (551, .f32), (1981, .f32), (1984, .f32),
   (1987, .f32), (1990, .f32), (552, .f32), (553, .f32), (554, .f32), (555, .f32), (556, .f32),
   (557, .f32), (1993, .f32), (1996, .f32), (1999, .f32), (2002, .f32), (558, .f32), (559, .f32),
   (560, .f32), (561, .f32), (562, .f32), (563, .f32), (2005, .f32), (2008, .f32), (2011, .f32),
   (2014, .f32), (564, .f32), (565, .f32), (566, .f32), (567, .f32), (568, .f32), (569, .f32),
   (570, .f32), (571, .f32), (2017, .f32), (2020, .f32), (2023, .f32), (2026, .f32), (572, .f32),
   (573, .f32), (574, .f32), (575, .f32), (576, .f32), (577, .f32), (2029, .f32), (2032, .f32),
   (2035, .f32), (2038, .f32), (578, .f32), (579, .f32), (580, .f32), (581, .f32), (582, .f32),
   (583, .f32), (2041, .f32), (2044, .f32), (2047, .f32), (2050, .f32), (584, .f32), (585, .f32),
   (586, .f32), (587, .f32), (588, .f32), (589, .f32), (590, .f32), (591, .f32), (592, .f32),
   (593, .f32), (594, .f32), (595, .f32), (596, .f32), (597, .f32), (598, .f32), (599, .f32),
   (600, .f32), (601, .f32), (602, .f32), (603, .f32), (604, .f32), (605, .f32), (606, .f32),
   (607, .f32), (608, .f32), (609, .f32), (610, .f32), (611, .f32), (612, .f32), (613, .f32),
   (614, .f32), (615, .f32), (616, .f32), (617, .f32)]

/-- **The first tile's exponentials accept number words.** -/
theorem expOk0_of (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) : ExpOk0 L g d := by
  rw [expOk0_iff]
  refine chainCond_of_chainTy (T := tyOfO tysX0) (all_tyOfO ?_) (by decide +kernel)
  dsimp only [tysX0]
  repeat' first
    | exact forall_mem_nil'
    | refine forall_mem_cons' (P := fun p : Nat × OTy => p.2.Has (valueOf L g d p.1)) ?_ ?_
  all_goals simp only [valueOf, softLookupLit, Option.getD_some]
  all_goals first
    | exact has_scale hsc
    | exact has_scale2 hsc
    | exact has_word hw (by norm_num)
    | (rw [hm, mSel_read valFloat_float]; exact has_float x)

/-- **A loop tile's exponentials accept number words.** -/
theorem expOk1_of (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) : ExpOk1 L g d := by
  rw [expOk1_iff]
  refine chainCond_of_chainTy (T := tyOfO tysX1) (all_tyOfO ?_) (by decide +kernel)
  dsimp only [tysX1]
  repeat' first
    | exact forall_mem_nil'
    | refine forall_mem_cons' (P := fun p : Nat × OTy => p.2.Has (valueOf L g d p.1)) ?_ ?_
  all_goals simp only [valueOf, softLookupLit, Option.getD_some]
  all_goals first
    | exact has_scale hsc
    | exact has_words hw (by norm_num) (by norm_num)
    | (rw [mExpV_read hsc hm hw]; exact has_float _)

/-- **The first tile's row sum accepts number probabilities.** -/
theorem sumOk0_of (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) : SumOk0 L g d := by
  refine oCond_of_oTyRun (T := tyOfO tysS0) (all_tyOfO ?_) (by decide +kernel)
  dsimp only [tysS0]
  repeat' first
    | exact forall_mem_nil'
    | refine forall_mem_cons' (P := fun p : Nat × OTy => p.2.Has (valueOf L g d p.1)) ?_ ?_
  all_goals simp only [valueOf, softLookupLit, Option.getD_some]
  all_goals (rw [p0V_read hsc hm hw (by norm_num)]; exact has_float _)

/-- **A loop tile's row sum accepts number probabilities, rescale factor and row sum.** -/
theorem sumOk1_of (hsc : ScaleOk L) {d : D} {x y : ℝ} (hm : d.m = .float .f32 x)
    (hl : d.l = .float .f32 y) (hw : WordsF32 d.w) : SumOk1 L g d := by
  refine ⟨oCond_of_oTyRun (T := tyOfO tysS1) (all_tyOfO ?_) (by decide +kernel), ?_⟩
  · dsimp only [tysS1]
    repeat' first
      | exact forall_mem_nil'
      | refine forall_mem_cons' (P := fun p : Nat × OTy => p.2.Has (valueOf L g d p.1)) ?_ ?_
    all_goals simp only [valueOf, softLookupLit, Option.getD_some]
    all_goals first
      | (rw [hl]; exact has_float _)
      | exact ⟨_, alphaV_read hsc hm hw⟩
      | (rw [p1V_read hsc hm hw (by norm_num)]; exact has_float _)
  · rw [mNV_read hsc hm hw]
    rfl

/-- **The first tile's test of its row maximum accepts number words.** -/
theorem max0T_ok {d : D} (hw : WordsF32 d.w) :
    oCond (valueEx (valueOf L g d) (exMax0_1860 L d ++ exMax0_1683 L d)) max0T := by
  refine oCond_of_oTyRun (T := tyOfO [(3932, .f32)]) (all_tyOfO ?_) (by decide +kernel)
  refine forall_mem_cons' ?_ forall_mem_nil'
  simp only [valueEx, exMax0_1860, List.cons_append, softLookupLit, Option.getD_some]
  rw [rmax0V_read (half_read' hw)]
  exact has_float _

/-- **A loop tile's lazy rescale accepts number words and a number reference maximum.** -/
theorem max1T_ok (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) :
    oCond (valueEx (valueOf L g d) (exMax1_2926 L d ++
      (packVals (valueEx (valueOf L g d) []) (ldPacks true 3) ++ []))) max1T := by
  refine oCond_of_oTyRun (T := tyOfO [(2386, .f32), (3932, .f32), (3902, .sbits)])
    (all_tyOfO ?_) (by decide +kernel)
  refine forall_mem_cons' ?_ (forall_mem_cons' ?_ (forall_mem_cons' ?_ forall_mem_nil'))
  all_goals simp only [valueEx, exMax1_2926, packVals, ldPacks, valueOf,
    List.cons_append, List.nil_append, List.append_nil,
    softLookupLit, Option.getD_some]
  · rw [mxV_read (m := d.m) (x := x) (by rw [hm]; exact valFloat_float) (half_read' hw)]
    exact has_float _
  · rw [hm]
    exact has_float _
  · exact has_scale hsc

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
