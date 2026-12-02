-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.CodeCert
public import Lemmas.Exec.Assumption.Facts
public import Lemmas.V5.Core.Exec

@[expose] public section

/-! # Reflective type-tag abstract interpreter directly over `CodeCert` paths

Checks local instructions over a `CodeCert` path, tracks the register tags on both sides
of a guard, and proves a register frame for the whole run. The ideal checker can also
use certified local overrides and segments. Unsupported transfers return `none`. -/

namespace PTX.V5.Cert
open PTX

/-! ## 1. Value Type Tags & Environment Invariant -/

inductive VTag where
  | pred
  | bits (w : Nat)
  | float (fmt : FloatFmt)
  | floatPair (fmt : FloatFmt)
  | dat (bytes : Nat)
  /-- Unsigned nonzero bits at width `w`. -/
  | nonzero (w : Nat)
  /-- A same-width bit pattern or an opaque NaN of this format. -/
  | floatData (fmt : FloatFmt)
  /-- Two FP32 data lanes, each of which may be an opaque NaN. -/
  | floatDataPair
  /-- A real payload with a nonzero value. -/
  | floatNonzero (fmt : FloatFmt)
  /-- An FP32 real payload or the FP32 bits of `-∞` (`0xFF800000`). -/
  | floatOrNegInf
  /-- Two FP32 lanes, each a real payload or the bits of `-∞`. -/
  | floatPairOrNegInf
  deriving DecidableEq, Repr

def FloatDatum (fmt : FloatFmt) (v : Value) : Prop :=
  (v.bytes = fmt.bytes ∧ v.bitPattern.isSome = true) ∨ v = .nan fmt

/-- An FP32 real payload or the FP32 bits of `-∞`. -/
def NegInfOrF32 (v : Value) : Prop :=
  v = .bits 32 (BitVec.ofNat 64 0xFF800000) ∨ ∃ x : ℝ, v = .float .f32 x

def VTag.sat (v : Value) : VTag → Prop
  | .pred => ∃ b, v = .pred b
  | .bits w => ∃ x, v = .bits w x
  | .float fmt => ∃ x, v = .float fmt x
  | .floatPair fmt => ∃ x0 x1, v = .pair (.float fmt x0) (.float fmt x1)
  | .dat bytes => v.bytes = bytes ∧ v.bitPattern.isSome = true
  | .nonzero w => ∃ x, v = .bits w x ∧ intOf .u w (truncBits w x) ≠ 0
  | .floatData fmt => FloatDatum fmt v
  | .floatDataPair =>
    ∃ lo hi, v = .pair lo hi ∧ FloatDatum .f32 lo ∧ FloatDatum .f32 hi
  | .floatNonzero fmt => ∃ x, v = .float fmt x ∧ x ≠ 0
  | .floatOrNegInf => NegInfOrF32 v
  | .floatPairOrNegInf => ∃ lo hi, v = .pair lo hi ∧ NegInfOrF32 lo ∧ NegInfOrF32 hi

/-- Width of a tag that guarantees an available bit pattern. -/
def VTag.bytes? : VTag → Option Nat
  | .pred | .floatData _ | .floatDataPair => none
  | .bits w | .nonzero w => some (w / 8)
  | .float fmt | .floatNonzero fmt => some fmt.bytes
  | .floatPair fmt => some (fmt.bytes + fmt.bytes)
  | .dat b => some b
  | .floatOrNegInf => some 4
  | .floatPairOrNegInf => some 8

/-- The subtag facts of the `-∞`-aware FP32 tags. -/
def VTag.subNegInf : VTag → VTag → Bool
  | .float .f32, .floatOrNegInf | .floatNonzero .f32, .floatOrNegInf => true
  | .floatOrNegInf, .floatData .f32 | .floatOrNegInf, .dat 4 => true
  | .floatPair .f32, .floatPairOrNegInf => true
  | .floatPairOrNegInf, .floatDataPair | .floatPairOrNegInf, .dat 8 => true
  | _, _ => false

def VTag.sub (haveTag needTag : VTag) : Bool :=
  if haveTag == needTag then true
  else VTag.subNegInf haveTag needTag || match haveTag, needTag with
    | .bits w, .dat b | .nonzero w, .dat b => w / 8 == b
    | .nonzero w, .bits w' => w == w'
    | .bits w, .floatData fmt | .nonzero w, .floatData fmt => w / 8 == fmt.bytes
    | .float fmt, .floatData fmt' | .floatNonzero fmt, .floatData fmt' => fmt.bytes == fmt'.bytes
    | .floatNonzero fmt, .float fmt' => fmt == fmt'
    | .floatPair fmt, .floatData fmt' => fmt.bytes + fmt.bytes == fmt'.bytes
    | .dat b, .floatData fmt => b == fmt.bytes
    | .float fmt, .dat b | .floatNonzero fmt, .dat b => fmt.bytes == b
    | .floatPair fmt, .dat b => fmt.bytes + fmt.bytes == b
    | _, _ => false

def VTag.join (a b : VTag) (w : Nat) : VTag :=
  if a == b then a else .dat (w / 8)

def EnvTyped (env : List (Nat × VTag)) (t : TState) : Prop :=
  ∀ r tg, env.lookup r = some tg → ∃ v, t.regs r = some v ∧ tg.sat v

def envEntails (env envOut : List (Nat × VTag)) : Bool :=
  envOut.all fun (r, need) =>
    match env.lookup r with
    | some haveTag => VTag.sub haveTag need
    | none => false

theorem negInfOrF32_bytes {v : Value} (h : NegInfOrF32 v) :
    v.bytes = 4 ∧ v.bitPattern.isSome = true := by
  rcases h with rfl | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem negInfPair_bytes {lo hi : Value} (hl : NegInfOrF32 lo) (hh : NegInfOrF32 hi) :
    (Value.pair lo hi).bytes = 8 ∧ (Value.pair lo hi).bitPattern.isSome = true := by
  obtain ⟨hbl, hpl⟩ := negInfOrF32_bytes hl
  obtain ⟨hbh, hph⟩ := negInfOrF32_bytes hh
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hpl
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hph
  refine ⟨by simp [Value.bytes, hbl, hbh], by simp [Value.bitPattern, ha, hb]⟩

theorem VTag.subNegInf_sound {v : Value} {t1 t2 : VTag}
    (h : VTag.subNegInf t1 t2 = true) (hs : t1.sat v) : t2.sat v := by
  unfold VTag.subNegInf at h
  split at h
  · obtain ⟨x, rfl⟩ := hs; exact Or.inr ⟨x, rfl⟩
  · obtain ⟨x, rfl, _⟩ := hs; exact Or.inr ⟨x, rfl⟩
  · exact Or.inl (negInfOrF32_bytes hs)
  · exact negInfOrF32_bytes hs
  · obtain ⟨x, y, rfl⟩ := hs; exact ⟨_, _, rfl, Or.inr ⟨x, rfl⟩, Or.inr ⟨y, rfl⟩⟩
  · obtain ⟨lo, hi, rfl, hl, hh⟩ := hs
    exact ⟨lo, hi, rfl, Or.inl (negInfOrF32_bytes hl), Or.inl (negInfOrF32_bytes hh)⟩
  · obtain ⟨lo, hi, rfl, hl, hh⟩ := hs; exact negInfPair_bytes hl hh
  · simp at h

theorem VTag.sat_bytes {v : Value} {tg : VTag} {b : Nat}
    (hs : tg.sat v) (hb : tg.bytes? = some b) : v.bytes = b := by
  cases tg <;> simp [VTag.bytes?] at hb
  · obtain ⟨_, rfl⟩ := hs; simpa [Value.bytes] using hb
  · obtain ⟨_, rfl⟩ := hs; simpa [Value.bytes] using hb
  · obtain ⟨_, _, rfl⟩ := hs; simpa [Value.bytes] using hb
  · subst hb; exact hs.1
  · obtain ⟨_, rfl, _⟩ := hs; simpa [Value.bytes] using hb
  · obtain ⟨_, rfl, _⟩ := hs; simpa [Value.bytes] using hb
  · have := (negInfOrF32_bytes hs).1; omega
  · obtain ⟨lo, hi, rfl, hl, hh⟩ := hs; have := (negInfPair_bytes hl hh).1; omega

theorem VTag.sub_sound {v : Value} {t1 t2 : VTag}
    (hsub : VTag.sub t1 t2 = true) (hs : t1.sat v) : t2.sat v := by
  unfold VTag.sub at hsub; split at hsub
  · rename_i h; exact beq_iff_eq.mp h ▸ hs
  · rcases Bool.or_eq_true_iff.mp hsub with hn | hsub
    · exact VTag.subNegInf_sound hn hs
    cases t1 <;> cases t2 <;> simp only [beq_iff_eq, Bool.false_eq_true] at hsub
    · obtain ⟨_, rfl⟩ := hs; exact ⟨by simpa [Value.bytes] using hsub, rfl⟩
    · obtain ⟨_, rfl⟩ := hs; exact Or.inl ⟨by simpa [Value.bytes] using hsub, rfl⟩
    · obtain ⟨_, rfl⟩ := hs; exact ⟨by simpa [Value.bytes] using hsub, rfl⟩
    · obtain ⟨_, rfl⟩ := hs; exact Or.inl ⟨by simpa [Value.bytes] using hsub, rfl⟩
    · obtain ⟨_, _, rfl⟩ := hs
      exact ⟨by simpa [Value.bytes] using hsub, by simp [Value.bitPattern]⟩
    · obtain ⟨_, _, rfl⟩ := hs
      exact Or.inl ⟨by simpa [Value.bytes] using hsub, by simp [Value.bitPattern]⟩
    · exact Or.inl ⟨hs.1.trans hsub, hs.2⟩
    · obtain ⟨x, rfl, _⟩ := hs; exact ⟨x, by subst hsub; rfl⟩
    · obtain ⟨_, rfl, _⟩ := hs; exact ⟨by simpa [Value.bytes] using hsub, rfl⟩
    · obtain ⟨_, rfl, _⟩ := hs; exact Or.inl ⟨by simpa [Value.bytes] using hsub, rfl⟩
    · obtain ⟨x, rfl, _⟩ := hs; exact ⟨x, by subst hsub; rfl⟩
    · obtain ⟨_, rfl, _⟩ := hs; exact ⟨by simpa [Value.bytes] using hsub, rfl⟩
    · obtain ⟨_, rfl, _⟩ := hs; exact Or.inl ⟨by simpa [Value.bytes] using hsub, rfl⟩

theorem VTag.sat_dat_of_bytes {v : Value} {tg : VTag} {b : Nat}
    (hs : tg.sat v) (hb : tg.bytes? = some b) : (VTag.dat b).sat v := by
  cases tg <;> simp [VTag.bytes?] at hb
  · obtain ⟨_, rfl⟩ := hs; exact ⟨by simpa [Value.bytes] using hb, rfl⟩
  · obtain ⟨_, rfl⟩ := hs; exact ⟨by simpa [Value.bytes] using hb, rfl⟩
  · obtain ⟨_, _, rfl⟩ := hs
    exact ⟨by simpa [Value.bytes] using hb, by simp [Value.bitPattern]⟩
  · subst hb; exact hs
  · obtain ⟨_, rfl, _⟩ := hs; exact ⟨by simpa [Value.bytes] using hb, rfl⟩
  · obtain ⟨_, rfl, _⟩ := hs; exact ⟨by simpa [Value.bytes] using hb, rfl⟩
  · obtain ⟨h1, h2⟩ := negInfOrF32_bytes hs; exact ⟨by omega, h2⟩
  · obtain ⟨lo, hi, rfl, hl, hh⟩ := hs
    obtain ⟨h1, h2⟩ := negInfPair_bytes hl hh; exact ⟨by omega, h2⟩

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp at h
  | (_, _) :: _, _, _, h => by
    simp only [List.lookup_cons] at h; split at h
    · rename_i heq; obtain rfl := beq_iff_eq.mp heq; obtain rfl := Option.some.inj h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem envEntails_sound {env envOut : List (Nat × VTag)} {t : TState}
    (he : envEntails env envOut = true) (ht : EnvTyped env t) : EnvTyped envOut t := by
  intro r need hl
  have hall := List.all_eq_true.mp he (r, need) (lookup_mem hl)
  cases hlk : env.lookup r with
  | none => simp [hlk] at hall
  | some haveTag =>
    simp only [hlk] at hall
    obtain ⟨v, hreg, hsat⟩ := ht r haveTag hlk
    exact ⟨v, hreg, VTag.sub_sound hall hsat⟩

theorem envTyped_next_setReg {env : List (Nat × VTag)} {t : TState} {d : Nat} {v : Value}
    {tg : VTag} (ht : EnvTyped env t) (hv : tg.sat v) :
    EnvTyped ((d, tg) :: env) (PTX.next (setReg t d v)) := by
  intro r tg' hl; simp only [List.lookup_cons] at hl; split at hl
  · rename_i heq; obtain rfl := beq_iff_eq.mp heq; obtain rfl := Option.some.inj hl
    exact ⟨v, by simp [PTX.next, setReg], hv⟩
  · rename_i hne; obtain ⟨w, hw, hs⟩ := ht r tg' hl
    exact ⟨w, by simp [PTX.next, setReg, Function.update, beq_eq_false_iff_ne.mp hne, hw], hs⟩

/-! ## 2. Abstract Step & Single-Pass Path Checker -/

def hasBits (env : List (Nat × VTag)) (w : Nat) : Opnd → Bool
  | .reg r => match env.lookup r with
    | some (.bits _) | some (.float _) | some (.floatPair _) | some (.dat _)
    | some (.nonzero _) | some (.floatNonzero _) => true
    | _ => false
  | .imm _ | .sharedSym _ => true
  | .f32imm _ => w == 32
  | .sreg s => s.rule.isSome && !s.varying
  | _ => false

def hasPred (env : List (Nat × VTag)) : Opnd → Bool
  | .reg r => env.lookup r == some .pred
  | .sreg s => s.rule.isSome && !s.varying && s.width == 1
  | .imm _ => true
  | _ => false

def opndTag (env : List (Nat × VTag)) (w : Nat) : Opnd → Option VTag
  | .reg r => match env.lookup r with
    | some tg => if tg.bytes? == some (w / 8) then some tg else none
    | none => none
  | .imm _ | .sharedSym _ => some (.bits w)
  | .f32imm _ => if w == 32 then some (.bits 32) else none
  | .sreg s => if s.rule.isSome && !s.varying && s.width != 1 then some (.bits w) else none
  | _ => none

def extWidth : MemExt → Nat → Nat
  | .same, w => w
  | .zero dw, _ | .sign dw, _ => dw

def isPackedTy : DType → Bool | .packed _ _ => true | _ => false

/-- Divisors whose unsigned interpretation is certified to be nonzero at this width. -/
def hasNonzero (env : List (Nat × VTag)) (w : Nat) : Opnd → Bool
  | .reg r => env.lookup r == some (.nonzero w)
  | .imm v => decide (intOf .u w (truncBits w (BitVec.ofInt 64 v)) ≠ 0)
  | _ => false

def absStepInt (env : List (Nat × VTag)) (i : IntInstr) :
    Option (List (Nat × VTag) × List Nat) :=
  let w := i.ty.width
  match i.op, i.dsts, i.srcs with
  | .add, [some d], [a, b] | .sub, [some d], [a, b] =>
    if !i.sat && !isPackedTy i.ty && hasBits env w a && hasBits env w b then
      some ((d, .bits w) :: env, [d]) else none
  | .mul .lo, [some d], [a, b] | .mul .hi, [some d], [a, b] =>
    if hasBits env w a && hasBits env w b then some ((d, .bits w) :: env, [d]) else none
  | .min false, [some d], [a, b] | .max false, [some d], [a, b] =>
    if !isPackedTy i.ty && hasBits env w a && hasBits env w b then
      some ((d, .bits w) :: env, [d]) else none
  | .mul .wide, [some d], [a, b] =>
    if hasBits env w a && hasBits env w b then some ((d, .bits (2 * w)) :: env, [d]) else none
  | .mad .lo, [some d], [a, b, c] =>
    if hasBits env w a && hasBits env w b && hasBits env w c then
      some ((d, .bits w) :: env, [d]) else none
  | .shl, [some d], [a, b] | .shr, [some d], [a, b] =>
    if hasBits env w a && hasBits env 32 b then some ((d, .bits w) :: env, [d]) else none
  | .neg, [some d], [a] =>
    if hasBits env w a then some ((d, .bits w) :: env, [d]) else none
  | .and, [some d], [a, b] | .or, [some d], [a, b] | .xor, [some d], [a, b] =>
    if w == 1 then (if hasPred env a && hasPred env b then some ((d, .pred) :: env, [d]) else none)
    else (if hasBits env w a && hasBits env w b then some ((d, .bits w) :: env, [d]) else none)
  | .not, [some d], [a] =>
    if w == 1 then (if hasPred env a then some ((d, .pred) :: env, [d]) else none)
    else (if hasBits env w a then some ((d, .bits w) :: env, [d]) else none)
  | .setp _ none, [some d], [a, b] =>
    if hasBits env w a && hasBits env w b then some ((d, .pred) :: env, [d]) else none
  | .mad .wide, [some d], [a, b, c] =>
    if i.ty.intLanes?.isSome && hasBits env w a && hasBits env w b && hasBits env (2 * w) c then
      some ((d, .bits (2 * w)) :: env, [d]) else none
  | .bfe, [some d], [a, b, c] =>
    if i.ty.intLanes?.isSome && hasBits env w a && hasBits env 32 b && hasBits env 32 c then
      some ((d, .bits w) :: env, [d]) else none
  | .div, [some d], [a, b] | .rem, [some d], [a, b] =>
    if i.ty == .int .u w && hasBits env w a && hasNonzero env w b then
      some ((d, .bits w) :: env, [d]) else none
  | _, _, _ => none

def hasFloatData (env : List (Nat × VTag)) (fmt : FloatFmt) : Opnd → Bool
  | .reg r => (env.lookup r).any (·.sub (.floatData fmt))
  | .f32imm _ => fmt == .f32
  | _ => false

/-- The scalar Core forms whose floating lanes are total on all operand data. -/
def coreFloatTag (f : FloatInstr) : Option VTag :=
  match f.op, f.srcs with
  | .neg, [_] => some (.floatData .f32)
  | .min, [_, _] | .max, [_, _] | .max, [_, _, _] =>
    if !f.xorsign then some (.floatData .f32) else none
  | .add, [_, _] | .sub, [_, _] | .mul, [_, _] | .fma, [_, _, _] =>
    if f.rnd.isSome && !f.ftz && !f.sat && !f.relu && !f.oob then some (.floatData .f32)
    else none
  | .setp cmp none, [_, _] =>
    if cmp == .ord .eq || cmp == .ord .ne || cmp == .ord .lt || cmp == .ord .le ||
      cmp == .ord .gt || cmp == .ord .ge || cmp == .unord .eq || cmp == .unord .ne ||
      cmp == .unord .lt || cmp == .unord .le || cmp == .unord .gt || cmp == .unord .ge ||
      cmp == .num || cmp == .nan then some .pred else none
  | _, _ => none

def absStepFloat (env : List (Nat × VTag)) (f : FloatInstr) :
    Option (List (Nat × VTag) × List Nat) := do
  let [some d] := f.dsts | none
  if f.rule == some .threadFloat && f.ty == ⟨.f32, 1⟩ && f.srcTys.isEmpty &&
      f.cmpTy.isNone && f.mode == .ieee && f.srcs.all (hasFloatData env .f32) then
    (coreFloatTag f).map fun tag => ((d, tag) :: env, [d])
  else none

def bf16Widen (d : Nat) (a : Opnd) : CvtInstr :=
  { dst := .float .f32, src := .float .bf16, d := d, srcs := [a] }

def absStepCvtFloat (env : List (Nat × VTag)) (c : CvtInstr) :
    Option (List (Nat × VTag) × List Nat) :=
  match c.srcs with
  | [a@(.reg _)] =>
    if c == bf16Widen c.d a && hasFloatData env .bf16 a then
      some ((c.d, .floatData .f32) :: env, [c.d]) else none
  | _ => none

def scalarMoveTag (env : List (Nat × VTag)) (w : Nat) (o : Opnd) : Option VTag :=
  match opndTag env w o with
  | some tag => some tag
  | none => if w == 32 && hasFloatData env .f32 o then some (.floatData .f32) else none

def hasF32DataPair (env : List (Nat × VTag)) : Opnd → Bool
  | .reg r => env.lookup r == some .floatDataPair
  | _ => false

def absStepOp (env : List (Nat × VTag)) : Op → Option (List (Nat × VTag) × List Nat)
  | .int i =>
    if i.rule == some .threadInt then absStepInt env i
    else if i.rule == some .threadMove then
      match i.op, i.dsts, i.srcs with
      | .selp, [some d], [a, b, .reg p] =>
        if env.lookup p == some .pred then
          match opndTag env i.ty.width a, opndTag env i.ty.width b with
          | some ta, some tb => some ((d, VTag.join ta tb i.ty.width) :: env, [d])
          | _, _ => none
        else none
      | _, _, _ => none
    else none
  | .move m =>
    if m.rule == some .threadMove then
      match m.kind, m.dsts, m.srcs with
      | .scalar, [some d], [a] =>
        if m.ty == .pred then (if hasPred env a then some ((d, .pred) :: env, [d]) else none)
        else (scalarMoveTag env m.ty.width a).map fun tg => ((d, tg) :: env, [d])
      | .pack, [some d], [a, b] =>
        let w := m.ty.width
        match opndTag env (w / 2) a, opndTag env (w / 2) b with
        | some (.float fmt), some (.float fmt') =>
          if fmt == fmt' && fmt.bytes == w / 16 then
            some ((d, .floatPair fmt) :: env, [d])
          else none
        | some (.bits hw), some (.bits hw') =>
          if hw == hw' && hw / 8 == w / 16 && 2 * hw ≤ 64 then
            some ((d, .bits (2 * hw)) :: env, [d])
          else none
        | _, _ => none
      | .unpack, [some lo, some hi], [a] =>
        let w := m.ty.width
        if w == 64 && hasF32DataPair env a then
          some ((hi, .floatData .f32) :: (lo, .floatData .f32) :: env, [lo, hi])
        else match opndTag env w a with
        | some (.floatPair fmt) =>
          if fmt.bytes == w / 16 && fmt.bytes + fmt.bytes == w / 8 then
            some ((hi, .float fmt) :: (lo, .float fmt) :: env, [lo, hi])
          else none
        | some (.bits bw) =>
          if bw / 8 == w / 8 && (w / 2) / 8 == w / 16 then
            some ((hi, .bits (w / 2)) :: (lo, .bits (w / 2)) :: env, [lo, hi])
          else none
        | _ => none
      | _, _, _ => none
    else none
  | .cvt c =>
    if c.src == .float .bf16 then absStepCvtFloat env c
    else if c.rule == some .threadCvt then
      match c.dst, c.src, c.srcs with
      | .int _ dw, .int _ sw, [a] =>
        if hasBits env sw a then some ((c.d, .bits (extWidth c.ext dw)) :: env, [c.d]) else none
      | _, _, _ => none
    else none
  | .float f => absStepFloat env f
  | _ => none

def checkGuard (env : List (Nat × VTag)) : Option (Nat × Bool) → Bool
  | none => true
  | some (p, _) => env.lookup p == some .pred

def commonTag (taken : VTag) (skipped : Option VTag) : Option VTag :=
  match skipped with
  | none => none
  | some other =>
    if taken.sub other then some other
    else if other.sub taken then some taken
    else match taken.bytes? with
      | none => none
      | some bytes =>
        let tag := VTag.dat bytes
        if taken.sub tag && other.sub tag then some tag else none

/-- A guarded write keeps a common tag for both outcomes. An incompatible or uninitialized
destination is forgotten. Consult the effective binding so shadowed tags cannot reappear. -/
def afterGuard (env taken : List (Nat × VTag)) (ws : List Nat)
    (guard : Option (Nat × Bool)) : List (Nat × VTag) :=
  if guard.isNone then taken
  else taken.filterMap fun (r, _) =>
    match taken.lookup r with
    | none => none
    | some tag =>
      if ws.contains r then (commonTag tag (env.lookup r)).map (r, ·)
      else some (r, tag)

def checkTypedGo (pc : Nat) (env : List (Nat × VTag)) (writes : List Nat) :
    List (Nat × Instr) → List (Nat × VTag) → Bool
  | [], envOut => envEntails env envOut
  | (p, ins) :: rest, envOut =>
    if p == pc && checkGuard env ins.guard && ins.op.isLocal then
      match absStepOp env ins.op with
      | some (env', ws) =>
        ws.all (fun r => writes.contains r) &&
          checkTypedGo (pc + 1) (afterGuard env env' ws ins.guard) writes rest envOut
      | none => false
    else false

def checkTypedPath (envIn : List (Nat × VTag)) (path : List (Nat × Instr))
    (writes : List Nat) (envOut : List (Nat × VTag)) : Bool :=
  match path with
  | [] => envEntails envIn envOut
  | (pc0, _) :: _ => checkTypedGo pc0 envIn writes path envOut

/-! ## 3. Soundness Proofs -/

noncomputable section

private theorem readBits_of_hasBits {L : Launch} {g w : Nat} {env : List (Nat × VTag)}
    {t : TState} {o : Opnd} (hb : hasBits env w o = true) (ht : EnvTyped env t) :
    ∃ x, readBits L g t w o = .ok x := by
  cases o with
  | reg r =>
    simp only [hasBits] at hb; cases hl : env.lookup r with
    | none => simp [hl] at hb
    | some tg =>
      obtain ⟨v, hv, hs⟩ := ht r tg hl; cases tg with
      | pred | floatData _ | floatDataPair | floatOrNegInf | floatPairOrNegInf => simp [hl] at hb
      | bits _ =>
        obtain ⟨x, rfl⟩ := hs
        exact ⟨_, by simp [readBits, readReg, hv, bind, Except.bind, pure, Except.pure]; rfl⟩
      | float _ =>
        obtain ⟨x, rfl⟩ := hs
        exact ⟨_, by
          simp [readBits, readReg, hv, Value.bitPattern,
            bind, Except.bind, pure, Except.pure]; rfl⟩
      | floatNonzero _ =>
        obtain ⟨x, rfl, _⟩ := hs
        exact ⟨_, by
          simp [readBits, readReg, hv, Value.bitPattern,
            bind, Except.bind, pure, Except.pure]; rfl⟩
      | floatPair _ =>
        obtain ⟨x0, x1, rfl⟩ := hs
        exact ⟨_, by
          simp [readBits, readReg, hv, Value.bitPattern,
            bind, Except.bind, pure, Except.pure]; rfl⟩
      | nonzero _ =>
        obtain ⟨x, rfl, _⟩ := hs
        exact ⟨_, by simp [readBits, readReg, hv, bind, Except.bind, pure, Except.pure]; rfl⟩
      | dat _ =>
        obtain ⟨_, hbp⟩ := hs; cases v with
        | bits _ _ =>
          exact ⟨_, by simp [readBits, readReg, hv, bind, Except.bind, pure, Except.pure]; rfl⟩
        | float _ _ =>
          exact ⟨_, by
            simp [readBits, readReg, hv, Value.bitPattern, bind, Except.bind, pure, Except.pure]
            rfl⟩
        | pair _ _ | slice _ _ _ =>
          obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hbp
          exact ⟨_, by
            simp [readBits, readReg, hv, hn, bind, Except.bind, pure, Except.pure]; rfl⟩
        | pred _ | ptr _ _ _ _ | clc _ | policy | nan _ => simp [Value.bitPattern] at hbp
  | imm _ | sharedSym _ => exact ⟨_, rfl⟩
  | f32imm b =>
    simp only [hasBits, beq_iff_eq] at hb
    exact ⟨BitVec.ofNat 64 b, by simp [readBits, hb, pure, Except.pure]⟩
  | sreg s =>
    simp only [hasBits] at hb
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (by rw [sregValue_isSome]; exact hb :
      (sregValue L g s).isSome = true)
    exact ⟨truncBits w (BitVec.ofNat 64 n), by simp [readBits, hn, pure, Except.pure]⟩
  | localSym _ | paramSym _ => simp [hasBits] at hb

private theorem readValue_noPtr_of_hasBits {L : Launch} {g w : Nat} {env : List (Nat × VTag)}
    {t : TState} {o : Opnd} (hb : hasBits env w o = true) (ht : EnvTyped env t) :
    ∃ v, readValue L g t w o = .ok v ∧ (∀ pw gen sp off, v ≠ .ptr pw gen sp off) := by
  cases o with
  | reg r =>
    simp only [hasBits] at hb; cases hl : env.lookup r with
    | none => simp [hl] at hb
    | some tg =>
      obtain ⟨v, hv, hs⟩ := ht r tg hl
      refine ⟨v, by simp [readValue, readReg, hv, pure, Except.pure], fun _ _ _ _ h => ?_⟩
      subst h; cases tg with
      | pred | floatData _ | floatDataPair | floatOrNegInf | floatPairOrNegInf => simp [hl] at hb
      | bits _ | float _ => obtain ⟨_, h⟩ := hs; cases h
      | floatPair _ => obtain ⟨_, _, h⟩ := hs; cases h
      | nonzero _ | floatNonzero _ => obtain ⟨_, h, _⟩ := hs; cases h
      | dat _ => simp [VTag.sat, Value.bitPattern] at hs
  | imm v => exact ⟨.bits w (truncBits w (BitVec.ofInt 64 v)), rfl, fun _ _ _ _ h => by cases h⟩
  | sharedSym off =>
    exact ⟨.bits w (truncBits w (BitVec.ofNat 64 (L.sharedBase + off))), rfl,
      fun _ _ _ _ h => by cases h⟩
  | f32imm b =>
    simp only [hasBits, beq_iff_eq] at hb
    exact ⟨.bits w (BitVec.ofNat 64 b),
      by simp [readValue, readBits, hb, pure, Except.pure, bind, Except.bind],
      fun _ _ _ _ h => by cases h⟩
  | sreg s =>
    simp only [hasBits] at hb
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (by rw [sregValue_isSome]; exact hb :
      (sregValue L g s).isSome = true)
    by_cases hw : s.width = 1
    · exact ⟨.pred (decide (n % 2 = 1)), by simp [readValue, hw, hn, pure, Except.pure],
        fun _ _ _ _ h => by cases h⟩
    · exact ⟨.bits w (truncBits w (BitVec.ofNat 64 n)),
        by simp [readValue, hw, readBits, hn, pure, Except.pure, bind, Except.bind],
        fun _ _ _ _ h => by cases h⟩
  | localSym _ | paramSym _ => simp [hasBits] at hb

private theorem readPred_of_hasPred {L : Launch} {g : Nat} {env : List (Nat × VTag)}
    {t : TState} {o : Opnd} (hp : hasPred env o = true) (ht : EnvTyped env t) :
    ∃ b, readPred L g t o = .ok b := by
  cases o with
  | reg r =>
    simp only [hasPred, beq_iff_eq] at hp; obtain ⟨_, hv, b, rfl⟩ := ht r .pred hp
    exact ⟨b, by simp [readPred, readReg, hv, bind, Except.bind, pure, Except.pure]⟩
  | imm _ => exact ⟨_, rfl⟩
  | sreg s =>
    simp only [hasPred, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (by
      rw [sregValue_isSome]; simp [hp.1.1, hp.1.2] : (sregValue L g s).isSome = true)
    exact ⟨decide (n % 2 = 1), by simp [readPred, hp.2, hn, pure, Except.pure]⟩
  | _ => simp [hasPred] at hp

private theorem readValue_of_opndTag {L : Launch} {g w : Nat} {env : List (Nat × VTag)}
    {t : TState} {o : Opnd} {tg : VTag} (ho : opndTag env w o = some tg) (ht : EnvTyped env t) :
    ∃ v, readValue L g t w o = .ok v ∧ tg.sat v ∧ tg.bytes? = some (w / 8) := by
  cases o with
  | reg r =>
    simp only [opndTag] at ho; cases hl : env.lookup r with
    | none => simp [hl] at ho
    | some tg0 =>
      simp only [hl] at ho; split at ho
      · rename_i hb; obtain rfl := Option.some.inj ho; obtain ⟨v, hv, hs⟩ := ht r tg0 hl
        exact ⟨v, by simp [readValue, readReg, hv, pure, Except.pure], hs, beq_iff_eq.mp hb⟩
      · simp at ho
  | imm _ | sharedSym _ =>
    simp only [opndTag, Option.some.injEq] at ho; subst ho; exact ⟨_, rfl, ⟨_, rfl⟩, rfl⟩
  | f32imm b =>
    simp only [opndTag] at ho; split at ho
    · rename_i hw; obtain rfl := beq_iff_eq.mp hw; obtain rfl := Option.some.inj ho
      exact ⟨.bits 32 (BitVec.ofNat 64 b),
        by simp [readValue, readBits, pure, Except.pure, bind, Except.bind], ⟨_, rfl⟩, rfl⟩
    · simp at ho
  | sreg s =>
    simp only [opndTag] at ho; split at ho
    · rename_i hs; obtain rfl := Option.some.inj ho
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (by
        rw [sregValue_isSome]; simp [hs.1.1, hs.1.2] : (sregValue L g s).isSome = true)
      exact ⟨.bits w (truncBits w (BitVec.ofNat 64 n)),
        by simp [readValue, hs.2, readBits, hn, pure, Except.pure, bind, Except.bind],
        ⟨_, rfl⟩, rfl⟩
    · simp at ho
  | _ => simp [opndTag] at ho

private theorem step1_post {env : List (Nat × VTag)} {t : TState} {d : Nat} {v : Value}
    {tg : VTag} (hf : t.fault = none) (ht : EnvTyped env t) (hv : tg.sat v) :
    (PTX.next (setReg t d v)).pc = t.pc + 1 ∧ (PTX.next (setReg t d v)).fault = none ∧
      EnvTyped ((d, tg) :: env) (PTX.next (setReg t d v)) ∧
      (∀ r, r ∉ [d] → (PTX.next (setReg t d v)).regs r = t.regs r) :=
  ⟨rfl, hf, envTyped_next_setReg ht hv, fun r hr => by
    simp only [List.mem_singleton] at hr; simp [PTX.next, setReg, Function.update, hr]⟩

private theorem execInt_add_noPtr {L : Launch} {g d : Nat} {ity : DType} {a b : Opnd}
    {t : TState} {va vb : Value} {xa xb : BitVec 64}
    (hpk : isPackedTy ity = false)
    (hva : readValue L g t ity.width a = .ok va) (hna : ∀ pw gn sp of, va ≠ .ptr pw gn sp of)
    (hvb : readValue L g t ity.width b = .ok vb) (hnb : ∀ pw gn sp of, vb ≠ .ptr pw gn sp of)
    (hxa : readBits L g t ity.width a = .ok xa) (hxb : readBits L g t ity.width b = .ok xb) :
    execInt L g t ⟨.add, ity, false, [some d], [a, b]⟩ =
      .ok (PTX.next (setReg t d (.bits ity.width (truncBits ity.width (xa + xb))))) := by
  cases ity with
  | packed _ _ => simp [isPackedTy] at hpk
  | pred | int _ _ | float _ =>
    simp only [execInt, hva, hvb, bind, Except.bind]
    cases va with
    | ptr _ _ _ _ => exact absurd rfl (hna _ _ _ _)
    | bits _ _ =>
      cases vb with
      | ptr _ _ _ _ => exact absurd rfl (hnb _ _ _ _)
      | _ => simp [hxa, hxb, pure, Except.pure]
    | _ => simp [hxa, hxb, pure, Except.pure]

private theorem execInt_sub_noPtr {L : Launch} {g d : Nat} {ity : DType} {a b : Opnd}
    {t : TState} {va : Value} {xa xb : BitVec 64}
    (hpk : isPackedTy ity = false)
    (hva : readValue L g t ity.width a = .ok va) (hna : ∀ pw gn sp of, va ≠ .ptr pw gn sp of)
    (hxa : readBits L g t ity.width a = .ok xa) (hxb : readBits L g t ity.width b = .ok xb) :
    execInt L g t ⟨.sub, ity, false, [some d], [a, b]⟩ =
      .ok (PTX.next (setReg t d (.bits ity.width (truncBits ity.width (xa - xb))))) := by
  cases ity with
  | packed _ _ => simp [isPackedTy] at hpk
  | pred | int _ _ | float _ =>
    simp only [execInt, hva, bind, Except.bind]
    cases va with
    | ptr _ _ _ _ => exact absurd rfl (hna _ _ _ _)
    | _ => simp [hxa, hxb, pure, Except.pure]

private theorem readBits_of_hasNonzero {L : Launch} {g w : Nat} {env : List (Nat × VTag)}
    {t : TState} {o : Opnd} (hb : hasNonzero env w o = true) (ht : EnvTyped env t) :
    ∃ x, readBits L g t w o = .ok x ∧ intOf .u w x ≠ 0 := by
  cases o with
  | reg r =>
    simp only [hasNonzero, beq_iff_eq] at hb
    obtain ⟨_, hreg, x, rfl, hn⟩ := ht r _ hb
    exact ⟨_, by simp [readBits, readReg, hreg, bind, Except.bind, pure, Except.pure], hn⟩
  | imm _ => exact ⟨_, rfl, of_decide_eq_true hb⟩
  | _ => simp [hasNonzero] at hb

private theorem absStepInt_sound {L : Launch} {g : Nat} {env env' : List (Nat × VTag)}
    {i : IntInstr} {ws : List Nat} {t : TState}
    (hstep : absStepInt env i = some (env', ws)) (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execInt L g t i = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 ∧ (∀ r, r ∉ ws → t1.regs r = t.regs r) := by
  rcases i with ⟨iop, ity, sat, dsts, srcs⟩
  unfold absStepInt at hstep; dsimp only at hstep; split at hstep
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨rfl, hpk⟩, ha⟩, hb⟩ := hc
    obtain ⟨va, hva, hna⟩ := readValue_noPtr_of_hasBits (L := L) (g := g) ha ht
    obtain ⟨vb, hvb, hnb⟩ := readValue_noPtr_of_hasBits (L := L) (g := g) hb ht
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) ha ht
    obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hb ht
    exact ⟨_, execInt_add_noPtr hpk hva hna hvb hnb hxa hxb, step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨rfl, hpk⟩, ha⟩, hb⟩ := hc
    obtain ⟨va, hva, hna⟩ := readValue_noPtr_of_hasBits (L := L) (g := g) ha ht
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) ha ht
    obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hb ht
    exact ⟨_, execInt_sub_noPtr hpk hva hna hxa hxb, step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    simp only [Bool.and_eq_true] at hc
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) hc.1 ht
    obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hc.2 ht
    exact ⟨_, by simp only [execInt, hxa, hxb, bind, Except.bind, pure, Except.pure]; rfl,
      step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    simp only [Bool.and_eq_true] at hc
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) hc.1 ht
    obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hc.2 ht
    exact ⟨_, by simp only [execInt, hxa, hxb, bind, Except.bind, pure, Except.pure]; rfl,
      step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨hpk, ha⟩, hb⟩ := hc
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) ha ht
    obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hb ht
    cases ity with
    | packed _ _ => simp [isPackedTy] at hpk
    | pred | int _ _ | float _ =>
      exact ⟨_, by simp only [execInt, hxa, hxb, bind, Except.bind, pure, Except.pure]; rfl,
        step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨hpk, ha⟩, hb⟩ := hc
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) ha ht
    obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hb ht
    cases ity with
    | packed _ _ => simp [isPackedTy] at hpk
    | pred | int _ _ | float _ =>
      exact ⟨_, by simp only [execInt, hxa, hxb, bind, Except.bind, pure, Except.pure]; rfl,
        step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    simp only [Bool.and_eq_true] at hc
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) hc.1 ht
    obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hc.2 ht
    exact ⟨_, by simp only [execInt, hxa, hxb, bind, Except.bind, pure, Except.pure]; rfl,
      step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b c; split at hstep; swap; simp at hstep
    rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    simp only [Bool.and_eq_true] at hc
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) hc.1.1 ht
    obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hc.1.2 ht
    obtain ⟨xc, hxc⟩ := readBits_of_hasBits (L := L) (g := g) hc.2 ht
    exact ⟨_, by simp only [execInt, hxa, hxb, hxc, bind, Except.bind, pure, Except.pure]; rfl,
      step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    simp only [Bool.and_eq_true] at hc
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) hc.1 ht
    obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hc.2 ht
    exact ⟨_, by simp only [execInt, hxa, hxb, bind, Except.bind, pure, Except.pure]; rfl,
      step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    simp only [Bool.and_eq_true] at hc
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) hc.1 ht
    obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hc.2 ht
    by_cases hs : (ity.kind? == some .s) = true
    · exact ⟨_, by simp only [execInt, hxa, hxb, hs, ↓reduceIte,
        bind, Except.bind, pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
    · exact ⟨_, by simp only [execInt, hxa, hxb, hs, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a; split at hstep; swap; simp at hstep
    rename_i ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) ha ht
    exact ⟨_, by simp only [execInt, hxa, bind, Except.bind, pure, Except.pure]; rfl,
      step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b; split at hstep
    · rename_i hw; split at hstep; swap; simp at hstep
      rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
      simp only [Bool.and_eq_true] at hc
      obtain ⟨xa, hxa⟩ := readPred_of_hasPred (L := L) (g := g) hc.1 ht
      obtain ⟨xb, hxb⟩ := readPred_of_hasPred (L := L) (g := g) hc.2 ht
      exact ⟨_, by simp only [execInt, beq_iff_eq.mp hw, ↓reduceIte, hxa, hxb,
        bind, Except.bind, pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
    · rename_i hw; split at hstep; swap; simp at hstep
      rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
      simp only [Bool.and_eq_true] at hc
      obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) hc.1 ht
      obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hc.2 ht
      have hne : ity.width ≠ 1 := fun h => hw (beq_iff_eq.mpr h)
      exact ⟨_, by simp only [execInt, hne, ↓reduceIte, hxa, hxb,
        bind, Except.bind, pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b; split at hstep
    · rename_i hw; split at hstep; swap; simp at hstep
      rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
      simp only [Bool.and_eq_true] at hc
      obtain ⟨xa, hxa⟩ := readPred_of_hasPred (L := L) (g := g) hc.1 ht
      obtain ⟨xb, hxb⟩ := readPred_of_hasPred (L := L) (g := g) hc.2 ht
      exact ⟨_, by simp only [execInt, beq_iff_eq.mp hw, ↓reduceIte, hxa, hxb,
        bind, Except.bind, pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
    · rename_i hw; split at hstep; swap; simp at hstep
      rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
      simp only [Bool.and_eq_true] at hc
      obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) hc.1 ht
      obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hc.2 ht
      have hne : ity.width ≠ 1 := fun h => hw (beq_iff_eq.mpr h)
      exact ⟨_, by simp only [execInt, hne, ↓reduceIte, hxa, hxb,
        bind, Except.bind, pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b; split at hstep
    · rename_i hw; split at hstep; swap; simp at hstep
      rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
      simp only [Bool.and_eq_true] at hc
      obtain ⟨xa, hxa⟩ := readPred_of_hasPred (L := L) (g := g) hc.1 ht
      obtain ⟨xb, hxb⟩ := readPred_of_hasPred (L := L) (g := g) hc.2 ht
      exact ⟨_, by simp only [execInt, beq_iff_eq.mp hw, ↓reduceIte, hxa, hxb,
        bind, Except.bind, pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
    · rename_i hw; split at hstep; swap; simp at hstep
      rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
      simp only [Bool.and_eq_true] at hc
      obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) hc.1 ht
      obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hc.2 ht
      have hne : ity.width ≠ 1 := fun h => hw (beq_iff_eq.mpr h)
      exact ⟨_, by simp only [execInt, hne, ↓reduceIte, hxa, hxb,
        bind, Except.bind, pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a; split at hstep
    · rename_i hw; split at hstep; swap; simp at hstep
      rename_i ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
      obtain ⟨xa, hxa⟩ := readPred_of_hasPred (L := L) (g := g) ha ht
      exact ⟨_, by simp only [execInt, beq_iff_eq.mp hw, ↓reduceIte, hxa,
        bind, Except.bind, pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
    · rename_i hw; split at hstep; swap; simp at hstep
      rename_i ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
      obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) ha ht
      have hne : ity.width ≠ 1 := fun h => hw (beq_iff_eq.mpr h)
      exact ⟨_, by simp only [execInt, hne, ↓reduceIte, hxa,
        bind, Except.bind, pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i cmp d a b; split at hstep; swap; simp at hstep
    rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    simp only [Bool.and_eq_true] at hc
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) hc.1 ht
    obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hc.2 ht
    exact ⟨_, by simp only [execInt, hxa, hxb, bind, Except.bind, pure, Except.pure]; rfl,
      step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b c; split at hstep; swap; simp at hstep
    rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hk, ha⟩, hb⟩, hc⟩ := hc
    obtain ⟨k, hkind⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) ha ht
    obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hb ht
    obtain ⟨xc, hxc⟩ := readBits_of_hasBits (L := L) (g := g) hc ht
    exact ⟨_, by simp [execInt, intResult, hkind, hxa, hxb, hxc, bind, Except.bind,
      pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b c; split at hstep; swap; simp at hstep
    rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hk, ha⟩, hb⟩, hc⟩ := hc
    obtain ⟨k, hkind⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) ha ht
    obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hb ht
    obtain ⟨xc, hxc⟩ := readBits_of_hasBits (L := L) (g := g) hc ht
    exact ⟨_, by simp [execInt, intResult, hkind, hxa, hxb, hxc, bind, Except.bind,
      pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hkind, ha⟩, hb⟩ := hc
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) ha ht
    obtain ⟨xb, hxb, hn⟩ := readBits_of_hasNonzero (L := L) (g := g) hb ht
    have hDiv : intDiv .u ity.width xa xb = .ok
        ((intOf .u ity.width xa).tdiv (intOf .u ity.width xb)) := by
      have hxa₀ : 0 ≤ intOf .u ity.width xa := Int.natCast_nonneg _
      have hxb₀ : 0 ≤ intOf .u ity.width xb := Int.natCast_nonneg _
      simp [intDiv, hn, not_lt.mpr hxa₀, not_lt.mpr hxb₀, pure, Except.pure]
    exact ⟨_, by
      conv_lhs => rw [hkind]
      simp [execInt, intResult, DType.intLanes?, DType.width, hxa, hxb, hDiv, bind, Except.bind,
        pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hkind, ha⟩, hb⟩ := hc
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) ha ht
    obtain ⟨xb, hxb, hn⟩ := readBits_of_hasNonzero (L := L) (g := g) hb ht
    have hRem : intRem .u ity.width xa xb = .ok
        ((intOf .u ity.width xa).tmod (intOf .u ity.width xb)) := by
      simp [intRem, hn, pure, Except.pure]
    exact ⟨_, by
      conv_lhs => rw [hkind]
      simp [execInt, intResult, DType.intLanes?, DType.width, hxa, hxb, hRem, bind, Except.bind,
        pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
  · simp at hstep

private theorem execCvt_int_noPtr {L : Launch} {g dw sw d : Nat} {dk sk : IType}
    {rnd : Option CvtRnd} {ftz sat relu satf pzo sc pk : Bool} {ext : MemExt} {a : Opnd}
    {t : TState} {va : Value} {xa : BitVec 64}
    (hva : readValue L g t sw a = .ok va) (hna : ∀ pw gn sp of, va ≠ .ptr pw gn sp of)
    (hxa : readBits L g t sw a = .ok xa) :
    ∃ v, execCvt L g t
        ⟨.int dk dw, .int sk sw, rnd, ftz, sat, relu, satf, pzo, sc, pk, d, ext, [a]⟩ =
        .ok (PTX.next (setReg t d v)) ∧ (VTag.bits (extWidth ext dw)).sat v := by
  simp only [execCvt, hva, bind, Except.bind]
  cases va with
  | ptr _ _ _ _ => exact absurd rfl (hna _ _ _ _)
  | _ =>
    simp only [hxa, pure, Except.pure]
    split
    · exact ⟨_, rfl, _, rfl⟩
    · exact ⟨_, rfl, by cases ext <;> exact ⟨_, rfl⟩⟩

private theorem floatData_toValue (fmt : FloatFmt) (x : FVal) :
    (VTag.floatData fmt).sat (x.toValue fmt) := by
  cases fmt <;> rcases x with (b | q | b | (_ | n))
  all_goals first
    | exact Or.inr rfl
    | cases b <;> exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inl ⟨rfl, rfl⟩

private theorem classify_floatData {fmt : FloatFmt} {v : Value}
    (hv : (VTag.floatData fmt).sat v) : ∃ x, classify fmt v = .ok x := by
  rcases hv with ⟨hb, hpat⟩ | rfl
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hpat
    have hd : (fmt.layout.decode n).isSome = true := by
      cases fmt <;> simp [FloatFmt.layout, Layout.decode, apply_ite]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hd
    cases v <;> simp_all [classify, pure, Except.pure, Value.bitPattern]
  · exact ⟨.nan none, by simp [classify, pure, Except.pure]⟩

private theorem readFloatData {L : Launch} {g : Nat} {env : List (Nat × VTag)} {t : TState}
    {o : Opnd} {fmt : FloatFmt} (ho : hasFloatData env fmt o = true) (ht : EnvTyped env t) :
    ∃ v, readValue L g t (8 * fmt.bytes) o = .ok v ∧ (VTag.floatData fmt).sat v := by
  cases o with
  | reg r =>
    unfold hasFloatData at ho
    cases hr : env.lookup r with
    | none => simp [hr] at ho
    | some tag =>
      obtain ⟨v, hv, hs⟩ := ht r tag hr
      exact ⟨v, by simp [readValue, readReg, hv, pure, Except.pure],
        VTag.sub_sound (by simpa [hr] using ho) hs⟩
  | f32imm n =>
    have hf : fmt = .f32 := beq_iff_eq.mp ho
    subst fmt
    exact ⟨.bits 32 (BitVec.ofNat 64 n), rfl, Or.inl ⟨rfl, rfl⟩⟩
  | _ => simp [hasFloatData] at ho

private theorem readFloatData_list {L : Launch} {g : Nat} {env : List (Nat × VTag)}
    {t : TState} {os : List Opnd} (ho : os.all (hasFloatData env .f32) = true)
    (ht : EnvTyped env t) :
    ∃ (vs : List Value) (xs : List FVal),
      ((os.map fun _ => (⟨.f32, 1⟩ : FTy)).zip os).mapM
        (fun (ty, o) => readValue L g t (8 * ty.fmt.bytes * ty.lanes) o) = .ok vs ∧
      ((os.map fun _ => (⟨.f32, 1⟩ : FTy)).zip vs).mapM
        (fun (ty, v) => classify ty.fmt (floatLane ty v 0)) = .ok xs ∧
      xs.length = os.length := by
  induction os with
  | nil => exact ⟨[], [], rfl, rfl, rfl⟩
  | cons o os ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ho
    obtain ⟨v, hv, htag⟩ := readFloatData (L := L) (g := g) ho.1 ht
    obtain ⟨x, hx⟩ := classify_floatData htag
    obtain ⟨vs, xs, hvs, hxs, hlen⟩ := ih ho.2
    refine ⟨v :: vs, x :: xs, ?_, ?_, by simp [hlen]⟩
    · simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, Nat.mul_one, hv, hvs,
        bind, Except.bind, pure, Except.pure]
    · have hhead : classify .f32 (floatLane ⟨.f32, 1⟩ v 0) = .ok x := hx
      simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, hhead, hxs,
        bind, Except.bind, pure, Except.pure]

private theorem roundVal_f32_total (m : FloatRound) (v : FVal) :
    ∃ r, FloatFmt.f32.layout.roundVal m.mode false v = some r := by
  apply Option.isSome_iff_exists.mp
  cases v with
  | fin q =>
    cases m <;>
      simp [Layout.roundVal, Layout.roundFtz, FloatRound.mode, FloatFmt.layout,
        Layout.round, RoundMode.applies, RoundMode.away] <;>
      split_ifs <;> rfl
  | _ => rfl

private def scalarFloatOut (op : FOp) (out : FOut) : Option Value :=
  match op, out with
  | .setp _ none, .pred b => some (.pred b)
  | .add, .val v | .sub, .val v | .mul, .val v | .fma, .val v | .neg, .val v
  | .min, .val v | .max, .val v => some (v.toValue .f32)
  | _, _ => none

private theorem coreFloatTag_lane {f : FloatInstr} {tag : VTag} {xs : List FVal}
    (htag : coreFloatTag f = some tag) (hlen : xs.length = f.srcs.length)
    (hty : f.ty = ⟨.f32, 1⟩) (hsrc : f.srcTys = []) (hcmp : f.cmpTy = none)
    (hmode : f.mode = .ieee) (hrule : f.rule = some .threadFloat) :
    ∃ o v, f.lane xs = some o ∧ scalarFloatOut f.op o = some v ∧ tag.sat v := by
  unfold coreFloatTag at htag
  split at htag
  all_goals try contradiction
  all_goals rename_i hop hargs
  all_goals simp only [hargs, List.length_cons, List.length_nil] at hlen
  all_goals first
    | rw [List.eq_getElem_of_length_eq_one xs hlen]
    | rw [List.eq_getElem_of_length_eq_two xs hlen]
    | rw [List.eq_getElem_of_length_eq_three xs hlen]
  · obtain rfl := (Option.some.inj htag).symm
    have lane : ∀ x, ∃ r, f.lane [x] = some (.val r) := by
      intro x
      cases hz : f.ftz
      · exact ⟨x.negate, by simp [FloatInstr.lane, hrule, hop, hmode, FloatInstr.ieee,
          FloatInstr.flushIn, hz]⟩
      · exact ⟨((f.srcFmt 0).layout.flush x).negate, by simp [FloatInstr.lane, hrule, hop,
          hmode, FloatInstr.ieee, FloatInstr.flushIn, hz]⟩
    obtain ⟨r, hr⟩ := lane (xs[0]'(by omega))
    exact ⟨_, r.toValue .f32, hr, by simp [scalarFloatOut, hop], floatData_toValue _ _⟩
  · split at htag; swap; contradiction
    rename_i hx
    obtain rfl := (Option.some.inj htag).symm
    have lane : ∀ x y, ∃ r, f.lane [x, y] = some (.val r) := by
      intro x y
      let vals := f.flushIn [x, y]
      have hres : (minMaxOp f.ty.fmt.layout false f.nanMod f.absMod false
          (false && f.ty.lanes == 2) vals).isSome = true := by
        cases hz : f.ftz <;> simp [vals, FloatInstr.flushIn, hz, minMaxOp]
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hres
      refine ⟨r, ?_⟩
      simpa [FloatInstr.lane, hrule, hop, hmode, FloatInstr.ieee,
        show f.xorsign = false by simpa using hx, vals]
        using hr
    obtain ⟨r, hr⟩ := lane (xs[0]'(by omega)) (xs[1]'(by omega))
    exact ⟨_, r.toValue .f32, hr, by simp [scalarFloatOut, hop], floatData_toValue _ _⟩
  · split at htag; swap; contradiction
    rename_i hx
    obtain rfl := (Option.some.inj htag).symm
    have lane : ∀ x y, ∃ r, f.lane [x, y] = some (.val r) := by
      intro x y
      let vals := f.flushIn [x, y]
      have hres : (minMaxOp f.ty.fmt.layout true f.nanMod f.absMod false
          (true && f.ty.lanes == 2) vals).isSome = true := by
        cases hz : f.ftz <;> simp [vals, FloatInstr.flushIn, hz, minMaxOp]
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hres
      refine ⟨r, ?_⟩
      simpa [FloatInstr.lane, hrule, hop, hmode, FloatInstr.ieee,
        show f.xorsign = false by simpa using hx, vals]
        using hr
    obtain ⟨r, hr⟩ := lane (xs[0]'(by omega)) (xs[1]'(by omega))
    exact ⟨_, r.toValue .f32, hr, by simp [scalarFloatOut, hop], floatData_toValue _ _⟩
  · split at htag; swap; contradiction
    rename_i hx
    obtain rfl := (Option.some.inj htag).symm
    have lane : ∀ x y z, ∃ r, f.lane [x, y, z] = some (.val r) := by
      intro x y z
      let vals := f.flushIn [x, y, z]
      have hres : (minMaxOp f.ty.fmt.layout true f.nanMod f.absMod false
          (true && f.ty.lanes == 2) vals).isSome = true := by
        cases hz : f.ftz <;> simp [vals, FloatInstr.flushIn, hz, minMaxOp]
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hres
      refine ⟨r, ?_⟩
      simpa [FloatInstr.lane, hrule, hop, hmode, FloatInstr.ieee,
        show f.xorsign = false by simpa using hx, vals]
        using hr
    obtain ⟨r, hr⟩ := lane (xs[0]'(by omega)) (xs[1]'(by omega)) (xs[2]'(by omega))
    exact ⟨_, r.toValue .f32, hr, by simp [scalarFloatOut, hop], floatData_toValue _ _⟩
  · split at htag; swap; contradiction
    rename_i hc
    obtain rfl := (Option.some.inj htag).symm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨hrnd, hftz⟩, hsat⟩, hrelu⟩, hoob⟩ := hc
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hrnd
    have lane : ∀ x y, ∃ r, f.lane [x, y] = some (.val r) := by
      intro x y
      obtain ⟨r, hr⟩ := roundVal_f32_total m (x.add m.mode y)
      refine ⟨r, ?_⟩
      simp [FloatInstr.lane, hrule, hop, hmode, FloatInstr.ieee, FloatInstr.arith,
        FloatInstr.flushIn, hty, hsrc, hm, hftz, hsat, hrelu, hoob, hr, guard]
    obtain ⟨r, hr⟩ := lane (xs[0]'(by omega)) (xs[1]'(by omega))
    exact ⟨_, r.toValue .f32, hr, by simp [scalarFloatOut, hop], floatData_toValue _ _⟩
  · split at htag; swap; contradiction
    rename_i hc
    obtain rfl := (Option.some.inj htag).symm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨hrnd, hftz⟩, hsat⟩, hrelu⟩, hoob⟩ := hc
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hrnd
    have lane : ∀ x y, ∃ r, f.lane [x, y] = some (.val r) := by
      intro x y
      obtain ⟨r, hr⟩ := roundVal_f32_total m (x.add m.mode y.negate)
      refine ⟨r, ?_⟩
      simp [FloatInstr.lane, hrule, hop, hmode, FloatInstr.ieee, FloatInstr.arith,
        FloatInstr.flushIn, hty, hsrc, hm, hftz, hsat, hrelu, hoob, hr, guard]
    obtain ⟨r, hr⟩ := lane (xs[0]'(by omega)) (xs[1]'(by omega))
    exact ⟨_, r.toValue .f32, hr, by simp [scalarFloatOut, hop], floatData_toValue _ _⟩
  · split at htag; swap; contradiction
    rename_i hc
    obtain rfl := (Option.some.inj htag).symm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨hrnd, hftz⟩, hsat⟩, hrelu⟩, hoob⟩ := hc
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hrnd
    have lane : ∀ x y, ∃ r, f.lane [x, y] = some (.val r) := by
      intro x y
      obtain ⟨r, hr⟩ := roundVal_f32_total m (x.mul y)
      refine ⟨r, ?_⟩
      simp [FloatInstr.lane, hrule, hop, hmode, FloatInstr.ieee, FloatInstr.arith,
        FloatInstr.flushIn, hty, hsrc, hm, hftz, hsat, hrelu, hoob, hr, guard]
    obtain ⟨r, hr⟩ := lane (xs[0]'(by omega)) (xs[1]'(by omega))
    exact ⟨_, r.toValue .f32, hr, by simp [scalarFloatOut, hop], floatData_toValue _ _⟩
  · split at htag; swap; contradiction
    rename_i hc
    obtain rfl := (Option.some.inj htag).symm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨hrnd, hftz⟩, hsat⟩, hrelu⟩, hoob⟩ := hc
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hrnd
    have lane : ∀ x y z, ∃ r, f.lane [x, y, z] = some (.val r) := by
      intro x y z
      obtain ⟨r, hr⟩ := roundVal_f32_total m ((x.mul y).add m.mode z)
      refine ⟨r, ?_⟩
      simp [FloatInstr.lane, hrule, hop, hmode, FloatInstr.ieee, FloatInstr.arith,
        FloatInstr.flushIn, hty, hsrc, hm, hftz, hsat, hrelu, hoob, hr, guard]
    obtain ⟨r, hr⟩ := lane (xs[0]'(by omega)) (xs[1]'(by omega)) (xs[2]'(by omega))
    exact ⟨_, r.toValue .f32, hr, by simp [scalarFloatOut, hop], floatData_toValue _ _⟩
  · rename_i cmp _ _
    split at htag; swap; contradiction
    rename_i hc
    obtain rfl := (Option.some.inj htag).symm
    have htotal : ∀ x y, ∃ b, cmp.eval x y = some b := by
      intro x y
      cases cmp with
      | ord c | unord c =>
        apply Option.isSome_iff_exists.mp
        cases c <;> simp_all [FCmp.eval, Cmp.evalF, apply_ite]
      | num | nan => exact ⟨_, rfl⟩
    have lane : ∀ x y, ∃ b, f.lane [x, y] = some (.pred b) := by
      intro x y
      cases hz : f.ftz
      · obtain ⟨b, hb⟩ := htotal x y
        exact ⟨b, by simp [FloatInstr.lane, hrule, hop, FloatInstr.compare,
          FloatInstr.flushIn, hcmp, hz, hb]⟩
      · obtain ⟨b, hb⟩ := htotal ((f.srcFmt 0).layout.flush x) ((f.srcFmt 1).layout.flush y)
        exact ⟨b, by simp [FloatInstr.lane, hrule, hop, FloatInstr.compare,
          FloatInstr.flushIn, hcmp, hz, hb]⟩
    obtain ⟨b, hb⟩ := lane (xs[0]'(by omega)) (xs[1]'(by omega))
    exact ⟨_, .pred b, hb, by simp [scalarFloatOut, hop], ⟨b, rfl⟩⟩

private theorem execFloat_scalar {L : Launch} {g d : Nat} {t : TState} {f : FloatInstr}
    {vs : List Value} {xs : List FVal} {o : FOut} {v : Value}
    (hty : f.ty = ⟨.f32, 1⟩) (hsrc : f.srcTys = []) (hcmp : f.cmpTy = none)
    (hd : f.dsts = [some d])
    (hvs : ((f.srcs.map fun _ => (⟨.f32, 1⟩ : FTy)).zip f.srcs).mapM
      (fun (ty, o) => readValue L g t (8 * ty.fmt.bytes * ty.lanes) o) = .ok vs)
    (hxs : ((f.srcs.map fun _ => (⟨.f32, 1⟩ : FTy)).zip vs).mapM
      (fun (ty, v) => classify ty.fmt (floatLane ty v 0)) = .ok xs)
    (hlane : f.lane xs = some o) (hout : scalarFloatOut f.op o = some v) :
    execFloat L g t f = .ok (PTX.next (setReg t d v)) := by
  cases ho : f.op <;> cases o <;> simp [scalarFloatOut, ho] at hout
  all_goals try (rename_i cmp comb _; cases comb <;> simp at hout)
  all_goals subst v
  all_goals
    change (List.mapM (fun (x : FTy × Opnd) =>
      readValue L g t (8 * x.1.fmt.bytes * x.1.lanes) x.2) _) = _ at hvs
    change (List.mapM (fun (x : FTy × Value) =>
      classify x.1.fmt (floatLane x.1 x.2 0)) _) = _ at hxs
    simp [-List.map_const', execFloat, ho, hcmp, hsrc, hty, hd, boolCombine, hvs, hxs, hlane,
      List.mapM_cons, bind, Except.bind, pure, Except.pure]

private theorem absStepFloat_sound {L : Launch} {g : Nat} {env env' : List (Nat × VTag)}
    {f : FloatInstr} {ws : List Nat} {t : TState}
    (hstep : absStepFloat env f = some (env', ws)) (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocal L g t (.float f) = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 ∧ (∀ r, r ∉ ws → t1.regs r = t.regs r) := by
  unfold absStepFloat at hstep
  split at hstep; swap; contradiction
  rename_i d hd
  split at hstep; swap; contradiction
  rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Option.isNone_iff_eq_none] at hc
  obtain ⟨⟨⟨⟨⟨hrule, hty⟩, hsrc⟩, hcmp⟩, hmode⟩, hall⟩ := hc
  cases htag : coreFloatTag f with
  | none => simp [htag] at hstep
  | some tag =>
    simp only [htag, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨vs, xs, hvs, hxs, hlen⟩ := readFloatData_list (L := L) (g := g) hall ht
    obtain ⟨o, v, hlane, hout, hv⟩ := coreFloatTag_lane htag hlen hty hsrc hcmp hmode hrule
    refine ⟨_, ?_, step1_post hf ht hv⟩
    rw [show execLocal L g t (.float f) = execFloat L g t f by simp [execLocal, Op.rule, hrule]]
    exact execFloat_scalar hty hsrc hcmp hd hvs hxs hlane hout

private theorem bf16_fin_bound {n : Nat} {q : ℚ}
    (h : FloatFmt.bf16.layout.decode n = some (.fin q)) :
    |q| ≤ FloatFmt.f32.layout.maxNorm := by
  obtain ⟨hv, hfield⟩ := FloatFmt.decode_number .bf16 h (by simp [FVal.num])
  simp only [FloatFmt.expBits, FloatFmt.mantBits, FloatFmt.layout, Nat.reduceAdd,
    Nat.reducePow] at hv hfield
  have hmag : Layout.magnitude 8 7 (n % 32768) ≤ FloatFmt.bf16.layout.maxNorm :=
    (Layout.magnitude_strictMono 8 7).monotone hfield
  have hnorm : FloatFmt.bf16.layout.maxNorm ≤ FloatFmt.f32.layout.maxNorm := by decide +kernel
  have hnn := Layout.magnitude_nonneg 8 7 (n % 32768)
  unfold Layout.fieldVal at hv
  split at hv
  · contradiction
  · rw [FVal.fin.inj hv]
    split <;> simpa [abs_neg, abs_of_nonneg hnn] using hmag.trans hnorm

private theorem classify_bf16_bound {v : Value} {q : ℚ} (h : classify .bf16 v = .ok (.fin q)) :
    |q| ≤ FloatFmt.f32.layout.maxNorm := by
  cases v <;> simp only [classify] at h
  all_goals
    try (split at h <;> simp [pure, Except.pure] at h)
  all_goals
    repeat' (first
      | contradiction
      | (change Except.ok _ = _ at h; cases h; apply bf16_fin_bound; assumption)
      | split at h)

private theorem absStepCvtFloat_sound {L : Launch} {g : Nat} {env env' : List (Nat × VTag)}
    {c : CvtInstr} {ws : List Nat} {t : TState}
    (hstep : absStepCvtFloat env c = some (env', ws))
    (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocal L g t (.cvt c) = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 ∧ (∀ r, r ∉ ws → t1.regs r = t.regs r) := by
  unfold absStepCvtFloat at hstep
  split at hstep; swap; contradiction
  rename_i r hsrc
  split at hstep; swap; contradiction
  rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨he, ha⟩ := hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
  obtain ⟨v, hv, hval⟩ := readFloatData (L := L) (g := g) ha ht
  have hreg : t.regs r = some v := by
    simp only [readValue, readReg] at hv
    split at hv
    · rename_i v' hsome
      obtain rfl := Except.ok.inj hv
      exact hsome
    · contradiction
  obtain ⟨x, hx⟩ := classify_floatData hval
  have hr : readCvtFloat false t .bf16 (.reg r) = .ok x := by
    simp [readCvtFloat_false, readReg, hreg, hx, bind, Except.bind, pure, Except.pure]
  have hw : ∃ y, widenElem (bf16Widen c.d (.reg r)) .f32 FloatFmt.f32.layout false x = .ok y := by
    cases x with
    | fin q =>
      rw [widenElem_fin (classify_bf16_bound hx)]
      exact ⟨.fin q, rfl⟩
    | zero neg => exact ⟨.zero neg, rfl⟩
    | inf neg => exact ⟨.inf neg, rfl⟩
    | nan p => exact ⟨.nan none, rfl⟩
  obtain ⟨y, hy⟩ := hw
  refine ⟨_, ?_, step1_post hf ht (floatData_toValue .f32 y)⟩
  conv_lhs => rw [he]
  have hrule : (bf16Widen c.d (.reg r)).rule = some .threadCvt := by
    rfl
  rw [show execLocal L g t (.cvt (bf16Widen c.d (.reg r))) =
      execCvt L g t (bf16Widen c.d (.reg r)) by simp only [execLocal, Op.rule, hrule]]
  change (do
    let value ← readCvtFloat false t .bf16 (.reg r)
    let result ← widenElem (bf16Widen c.d (.reg r)) .f32 FloatFmt.f32.layout false value
    pure (PTX.next (setReg t c.d (result.toValue .f32)))) = _
  simp [hr, hy, bind, Except.bind, pure, Except.pure]


private theorem floatDatum_bytes {fmt : FloatFmt} {v : Value} (h : FloatDatum fmt v) :
    v.bytes = fmt.bytes := by
  rcases h with ⟨hb, _⟩ | rfl
  · exact hb
  · rfl

private theorem readF32DataPair {L : Launch} {g : Nat} {t : TState}
    {env : List (Nat × VTag)} {a : Opnd}
    (ht : EnvTyped env t) (ha : hasF32DataPair env a = true) :
    ∃ lo hi, readValue L g t 64 a = .ok (.pair lo hi) ∧
      FloatDatum .f32 lo ∧ FloatDatum .f32 hi := by
  cases a with
  | reg r =>
    obtain ⟨_, hr, lo, hi, rfl, hl, hh⟩ :=
      ht r .floatDataPair (beq_iff_eq.mp ha)
    exact ⟨lo, hi, by simp [readValue, readReg, hr, pure, Except.pure], hl, hh⟩
  | _ => simp [hasF32DataPair] at ha

theorem absStepOp_sound {L : Launch} {g : Nat} {env env' : List (Nat × VTag)} {op : Op}
    {ws : List Nat} {t : TState}
    (hstep : absStepOp env op = some (env', ws)) (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocal L g t op = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 ∧ (∀ r, r ∉ ws → t1.regs r = t.regs r) := by
  cases op with
  | int i =>
    simp only [absStepOp] at hstep; split at hstep
    · rename_i hr
      rw [show execLocal L g t (.int i) = execInt L g t i by
        simp [execLocal, Op.rule, beq_iff_eq.mp hr]]
      exact absStepInt_sound hstep hf ht
    · split at hstep; swap; simp at hstep
      rename_i hm
      rw [show execLocal L g t (.int i) = execMove L g t (.int i) by
        simp [execLocal, Op.rule, beq_iff_eq.mp hm]]
      rcases i with ⟨iop, ity, sat, dsts, srcs⟩; dsimp only at hstep
      split at hstep; swap; simp at hstep
      rename_i d a b p _; split at hstep; swap; simp at hstep
      rename_i hp
      cases hta : opndTag env ity.width a with
      | none => simp [hta] at hstep
      | some ta =>
        cases htb : opndTag env ity.width b with
        | none => simp [hta, htb] at hstep
        | some tb =>
          simp only [hta, htb, Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          obtain ⟨_, hvp, pick, rfl⟩ := ht p .pred (beq_iff_eq.mp hp)
          obtain ⟨va, hva, hsa, hba⟩ := readValue_of_opndTag (L := L) (g := g) hta ht
          obtain ⟨vb, hvb, hsb, hbb⟩ := readValue_of_opndTag (L := L) (g := g) htb ht
          cases pick
          · have hjoin : (VTag.join ta tb ity.width).sat vb := by
              unfold VTag.join; split
              · rename_i heq; rw [beq_iff_eq.mp heq]; exact hsb
              · exact VTag.sat_dat_of_bytes hsb hbb
            exact ⟨_, by simp [execMove, readReg, hvp, hvb, VTag.sat_bytes hsb hbb,
              bind, Except.bind, pure, Except.pure], step1_post hf ht hjoin⟩
          · have hjoin : (VTag.join ta tb ity.width).sat va := by
              unfold VTag.join; split
              · exact hsa
              · exact VTag.sat_dat_of_bytes hsa hba
            exact ⟨_, by simp [execMove, readReg, hvp, hva, VTag.sat_bytes hsa hba,
              bind, Except.bind, pure, Except.pure], step1_post hf ht hjoin⟩
  | move m =>
    simp only [absStepOp] at hstep; split at hstep; swap; simp at hstep
    rename_i hm
    rw [show execLocal L g t (.move m) = execMove L g t (.move m) by
      simp [execLocal, Op.rule, beq_iff_eq.mp hm]]
    rcases m with ⟨mk, mty, dsts, srcs⟩; dsimp only at hstep
    split at hstep
    · rename_i d a; split at hstep
      · rename_i hty; obtain rfl := beq_iff_eq.mp hty
        split at hstep; swap; simp at hstep
        rename_i ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨b, hb⟩ := readPred_of_hasPred (L := L) (g := g) ha ht
        exact ⟨_, by simp [execMove, hb, bind, Except.bind, pure, Except.pure],
          step1_post hf ht ⟨b, rfl⟩⟩
      · rename_i hty
        have hne : mty ≠ .pred := fun h => hty (beq_iff_eq.mpr h)
        unfold scalarMoveTag at hstep
        cases htg : opndTag env mty.width a with
        | none =>
          simp only [htg] at hstep
          split at hstep; swap; simp at hstep
          rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
          obtain ⟨v, hv, hs⟩ := readFloatData (L := L) (g := g) hc.2 ht
          change readValue L g t 32 a = .ok v at hv
          have hb : v.bytes = 4 := by
            rcases hs with ⟨hb, _⟩ | rfl
            · exact hb
            · rfl
          exact ⟨_, by simp [execMove, hne, hc.1, hv, hb, bind, Except.bind, pure, Except.pure],
            step1_post hf ht hs⟩
        | some tg =>
          simp only [htg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          obtain ⟨v, hv, hs, hb⟩ := readValue_of_opndTag (L := L) (g := g) htg ht
          exact ⟨_, by simp [execMove, hne, hv, VTag.sat_bytes hs hb,
            bind, Except.bind, pure, Except.pure], step1_post hf ht hs⟩
    · rename_i d a b
      cases hta : opndTag env (mty.width / 2) a <;>
        cases htb : opndTag env (mty.width / 2) b <;> simp [hta, htb] at hstep
      rename_i ta tb
      cases ta <;> cases tb <;> simp at hstep
      · rename_i hw hw'
        obtain ⟨⟨⟨rfl, hby⟩, hle⟩, rfl, rfl⟩ := hstep
        obtain ⟨va, hva, ⟨xa, rfl⟩, -⟩ := readValue_of_opndTag (L := L) (g := g) hta ht
        obtain ⟨vb, hvb, ⟨xb, rfl⟩, -⟩ := readValue_of_opndTag (L := L) (g := g) htb ht
        have hle' : 2 * hw ≤ 64 := hle
        refine ⟨_, by
          simp [execMove, hva, hvb, Value.bytes, hby, joinValue, hle',
            bind, Except.bind, pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
      · rename_i fmt fmt'
        obtain ⟨⟨rfl, hby⟩, rfl, rfl⟩ := hstep
        obtain ⟨va, hva, ⟨xa, rfl⟩, -⟩ := readValue_of_opndTag (L := L) (g := g) hta ht
        obtain ⟨vb, hvb, ⟨xb, rfl⟩, -⟩ := readValue_of_opndTag (L := L) (g := g) htb ht
        refine ⟨_, by
          simp [execMove, hva, hvb, Value.bytes, hby, joinValue,
            bind, Except.bind, pure, Except.pure], step1_post hf ht ⟨xa, xb, rfl⟩⟩
    · rename_i lo hi a
      split at hstep
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hw, ha⟩ := hc
        have hw' := beq_iff_eq.mp hw
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨vl, vh, hv, hl, hh⟩ := readF32DataPair (L := L) (g := g) ht ha
        refine ⟨PTX.next (setReg (setReg t lo vl) hi vh), ?_, rfl, hf, ?_, ?_⟩
        · simp [execMove, hw', hv, splitValue, Value.bytes, floatDatum_bytes hl,
            floatDatum_bytes hh, FloatFmt.bytes, bind, Except.bind, pure, Except.pure]
        · apply envTyped_next_setReg _ (show (VTag.floatData .f32).sat vh from hh)
          intro r tag hr
          by_cases h : r = lo
          · subst r
            have htag : tag = .floatData .f32 := by simpa using hr.symm
            exact ⟨vl, by simp [setReg], htag.symm ▸ hl⟩
          · have hr' : env.lookup r = some tag := by
              simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr h] using hr
            obtain ⟨v, hv, hs⟩ := ht _ _ hr'
            exact ⟨v, by simp [setReg, Function.update, h, hv], hs⟩
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [PTX.next, setReg, Function.update, hr.1, hr.2]
      cases hta : opndTag env mty.width a <;> simp [hta] at hstep
      rename_i ta
      cases ta <;> simp at hstep
      · rename_i bw
        obtain ⟨⟨hby, hhalf⟩, rfl, rfl⟩ := hstep
        obtain ⟨va, hva, ⟨xa, rfl⟩, -⟩ := readValue_of_opndTag (L := L) (g := g) hta ht
        refine ⟨PTX.next (setReg (setReg t lo (.bits (mty.width / 2)
            (truncBits (mty.width / 2) xa))) hi
            (.bits (mty.width / 2)
              (truncBits (mty.width / 2) (BitVec.ofNat 64 (xa.toNat / 2 ^ (mty.width / 2)))))),
          by simp [execMove, hva, Value.bytes, hby, splitValue, hhalf,
            bind, Except.bind, pure, Except.pure], ?_⟩
        refine ⟨rfl, hf, ?_, fun r hr => ?_⟩
        · have ht1 : EnvTyped ((lo, .bits (mty.width / 2)) :: env)
              (setReg t lo (.bits (mty.width / 2) (truncBits (mty.width / 2) xa))) := by
            intro r tg' hl; simp only [List.lookup_cons] at hl; split at hl
            · rename_i heq; obtain rfl := beq_iff_eq.mp heq; obtain rfl := Option.some.inj hl
              exact ⟨_, by simp [setReg], ⟨truncBits (mty.width / 2) xa, rfl⟩⟩
            · rename_i hne; obtain ⟨w, hw, hs⟩ := ht r tg' hl
              exact ⟨w, by simp [setReg, Function.update, beq_eq_false_iff_ne.mp hne, hw], hs⟩
          exact envTyped_next_setReg ht1 ⟨_, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [PTX.next, setReg, Function.update, hr.1, hr.2]
      · rename_i fmt
        obtain ⟨⟨hby, hsum⟩, rfl, rfl⟩ := hstep
        obtain ⟨va, hva, ⟨x0, x1, rfl⟩, -⟩ := readValue_of_opndTag (L := L) (g := g) hta ht
        have hsum' : mty.width / 16 + mty.width / 16 = mty.width / 8 := by rw [← hby]; exact hsum
        refine ⟨PTX.next (setReg (setReg t lo (.float fmt x0)) hi (.float fmt x1)),
          by simp [execMove, hva, splitValue, Value.bytes, hby, hsum',
            bind, Except.bind, pure, Except.pure], ?_⟩
        refine ⟨rfl, hf, ?_, fun r hr => ?_⟩
        · have ht1 : EnvTyped ((lo, .float fmt) :: env) (setReg t lo (.float fmt x0)) := by
            intro r tg' hl; simp only [List.lookup_cons] at hl; split at hl
            · rename_i heq; obtain rfl := beq_iff_eq.mp heq; obtain rfl := Option.some.inj hl
              exact ⟨_, by simp [setReg], ⟨x0, rfl⟩⟩
            · rename_i hne; obtain ⟨w, hw, hs⟩ := ht r tg' hl
              exact ⟨w, by simp [setReg, Function.update, beq_eq_false_iff_ne.mp hne, hw], hs⟩
          exact envTyped_next_setReg ht1 ⟨x1, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [PTX.next, setReg, Function.update, hr.1, hr.2]
    · simp at hstep
  | cvt c =>
    simp only [absStepOp] at hstep; split at hstep
    · exact absStepCvtFloat_sound hstep hf ht
    · split at hstep; swap; simp at hstep
      rename_i hc
      rw [show execLocal L g t (.cvt c) = execCvt L g t c by
        simp [execLocal, Op.rule, beq_iff_eq.mp hc]]
      rcases c with ⟨dst, src, rnd, ftz, sat, relu, satf, pzo, sc, pk, d, ext, srcs⟩
      dsimp only at hstep; split at hstep; swap; simp at hstep
      rename_i dk dw sk sw a _; split at hstep; swap; simp at hstep
      rename_i ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
      obtain ⟨va, hva, hna⟩ := readValue_noPtr_of_hasBits (L := L) (g := g) ha ht
      obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) ha ht
      obtain ⟨v, hcv, hv⟩ := execCvt_int_noPtr (dk := dk) (dw := dw) (sk := sk) (rnd := rnd)
        (ftz := ftz) (sat := sat) (relu := relu) (satf := satf) (pzo := pzo) (sc := sc) (pk := pk)
        (d := d) (ext := ext) hva hna hxa
      exact ⟨_, hcv, step1_post hf ht hv⟩
  | float f => exact absStepFloat_sound hstep hf ht
  | _ => simp [absStepOp] at hstep

private theorem commonTag_sound {taken tag : VTag} {skipped : Option VTag}
    (h : commonTag taken skipped = some tag) :
    taken.sub tag = true ∧ ∃ other, skipped = some other ∧ other.sub tag = true := by
  cases skipped with
  | none => simp [commonTag] at h
  | some other =>
    simp only [commonTag] at h
    split at h
    · rename_i he
      obtain rfl := Option.some.inj h
      exact ⟨he, other, rfl, by simp [VTag.sub]⟩
    · split at h
      · rename_i he
        obtain rfl := Option.some.inj h
        exact ⟨by simp [VTag.sub], other, rfl, he⟩
      · cases hb : taken.bytes? with
        | none => simp [hb] at h
        | some bytes =>
          simp only [hb] at h
          split at h
          · rename_i hsub
            obtain rfl := Option.some.inj h
            simpa using hsub
          · simp at h

-- Public run theorems retain `PTX.V5.Core.run` for callers that unfold its equations.
private theorem guarded_tau {K : Kernel} {A : List Assumption} {L : Launch}
    {g : Nat} {ins : Instr} {env taken : List (Nat × VTag)} {ws : List Nat}
    {t u : TState} {target : Nat}
    (hcode : K.code[t.pc]? = some ins) (hf : t.fault = none)
    (hguard : checkGuard env ins.guard = true) (hloc : ins.op.isLocal = true)
    (ht : EnvTyped env t) (hex : execLocalA A L g t ins.op = .ok u)
    (hu : u.pc = target) (hfu : u.fault = none) (htu : EnvTyped taken u)
    (hframe : ∀ r, r ∉ ws → u.regs r = t.regs r)
    (hskip : ins.guard.isSome = true → t.pc + 1 = target) :
    ∃ v, Core.tauStep K A L g t = some v ∧ v.pc = target ∧ v.fault = none ∧
      EnvTyped (afterGuard env taken ws ins.guard) v ∧
      (∀ r, r ∉ ws → v.regs r = t.regs r) := by
  cases hgd : ins.guard with
  | none =>
    exact ⟨u, by simp [Core.tauStep, out, hf, hcode, hgd, guardHolds, hloc, hex]; rfl,
      hu, hfu, by simpa [afterGuard, hgd] using htu, hframe⟩
  | some guard =>
    obtain ⟨p, neg⟩ := guard
    have hp : env.lookup p = some .pred := by simpa [hgd, checkGuard] using hguard
    obtain ⟨_, hreg, b, rfl⟩ := ht p .pred hp
    have hg : guardHolds t ins.guard = .ok (b != neg) := by
      simp [hgd, guardHolds, readReg, hreg, bind, Except.bind, pure, Except.pure]
    have htags : ∀ r tag, (afterGuard env taken ws (some (p, neg))).lookup r = some tag →
        ∃ src, taken.lookup r = some src ∧ src.sub tag = true ∧
          (r ∈ ws → ∃ old, env.lookup r = some old ∧ old.sub tag = true) := by
      intro r tag hl
      have hm := lookup_mem hl
      simp only [afterGuard, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        List.mem_filterMap] at hm
      obtain ⟨⟨key, _⟩, _, hk⟩ := hm
      cases hs : taken.lookup key with
      | none => simp [hs] at hk
      | some src =>
        simp only [hs] at hk
        split at hk
        · rename_i hw
          cases hc : commonTag src (env.lookup key) with
          | none => simp [hc] at hk
          | some common =>
            simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
            obtain ⟨rfl, rfl⟩ := hk
            exact ⟨src, hs, (commonTag_sound hc).1, fun _ => (commonTag_sound hc).2⟩
        · rename_i hw
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hk)
          exact ⟨src, hs, by simp [VTag.sub],
            fun hm => False.elim (hw (List.contains_iff_mem.mpr hm))⟩
    cases hb : b != neg with
    | true =>
      refine ⟨u, ?_, hu, hfu, ?_, hframe⟩
      · simp [Core.tauStep, out, hf, hcode, hg, hb, hloc, hex]
      · intro r tag hl
        obtain ⟨src, hs, hsub, _⟩ := htags r tag hl
        obtain ⟨v, hv, hvtag⟩ := htu r src hs
        exact ⟨v, hv, VTag.sub_sound hsub hvtag⟩
    | false =>
      refine ⟨skip t, ?_, hskip (by simp [hgd]), hf, ?_, fun _ _ => rfl⟩
      · simp [Core.tauStep, out, hf, hcode, hg, hb]
      · intro r tag hl
        obtain ⟨src, hs, hsub, hold⟩ := htags r tag hl
        by_cases hw : r ∈ ws
        · obtain ⟨old, ho, hosub⟩ := hold hw
          obtain ⟨v, hv, hvtag⟩ := ht r old ho
          exact ⟨v, hv, VTag.sub_sound hosub hvtag⟩
        · obtain ⟨v, hv, hvtag⟩ := htu r src hs
          exact ⟨v, (hframe r hw) ▸ hv, VTag.sub_sound hsub hvtag⟩

theorem runPath_typedGo_sound {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {writes : List Nat} {envOut : List (Nat × VTag)} :
    ∀ {pc : Nat} {env : List (Nat × VTag)} {path : List (Nat × Instr)} {t : TState},
      checkCodeTable K path →
      checkTypedGo pc env writes path envOut = true →
      (∀ p ins, (p, ins) ∈ path → ∀ s, s.pc = p →
        execLocalA A L g s ins.op = execLocal L g s ins.op) →
      t.pc = pc → t.fault = none → EnvTyped env t →
      ∃ t', PTX.V5.Core.run K A L g path.length t = some t' ∧
        t'.pc = pc + path.length ∧ t'.fault = none ∧ EnvTyped envOut t' ∧
        (∀ r, r ∉ writes → t'.regs r = t.regs r)
  | pc, env, [], t, _, hchk, _, hpc, hf, ht =>
    ⟨t, rfl, by omega, hf, envEntails_sound hchk ht, fun _ _ => rfl⟩
  | pc, env, (p, ins) :: rest, t, htbl, hchk, hA, hpc, hf, ht => by
    have hhead : K.code[p]? = some ins := codeTable_getElem? htbl (by simp)
    have hrest : checkCodeTable K rest := by
      simp only [checkCodeTable, List.map_cons, List.cons.injEq] at htbl; exact htbl.2
    unfold checkTypedGo at hchk; split at hchk; swap; simp at hchk
    rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨⟨rfl, hgd⟩, hloc⟩ := hcond
    cases hs : absStepOp env ins.op with
    | none => simp [hs] at hchk
    | some res =>
      rcases res with ⟨env', ws⟩
      simp only [hs, Bool.and_eq_true] at hchk; obtain ⟨hws, hchk'⟩ := hchk
      obtain ⟨t1, hex1, hpc1, hf1, ht1, hfr1⟩ := absStepOp_sound hs hf ht
      have hlocA : execLocalA A L g t ins.op = .ok t1 := by
        rw [hA p ins (by simp) t hpc]; exact hex1
      obtain ⟨u, htau, hpu, hfu, htu, hfru⟩ :=
        guarded_tau (hpc.symm ▸ hhead) hf hgd hloc ht hlocA hpc1 hf1 ht1 hfr1 (fun _ => rfl)
      change PTX.V5.Core.tauStep K A L g t = some u at htau
      have hA' : ∀ p' ins', (p', ins') ∈ rest → ∀ s, s.pc = p' →
          execLocalA A L g s ins'.op = execLocal L g s ins'.op :=
        fun p' ins' hm => hA p' ins' (List.mem_cons_of_mem _ hm)
      obtain ⟨t', hrun', hpc', hf', ht', hfr'⟩ :=
        runPath_typedGo_sound hrest hchk' hA' (hpu.trans (by omega)) hfu htu
      refine ⟨t', by simp [PTX.V5.Core.run, htau, hrun'], by simp; omega, hf', ht',
        fun r hr => ?_⟩
      have hrws : r ∉ ws := fun hmem =>
        hr (List.contains_iff_mem.mp (List.all_eq_true.mp hws r hmem))
      rw [hfr' r hr, hfru r hrws]

/-- **Soundness of `checkTypedPath`**: one `checkCodeTable K path` + `decide`/`kernel_rfl` on
`checkTypedPath envIn path writes envOut = true` proves `run K A L g path.length t = some t'`
with `EnvTyped envOut t'` and automatic frame preservation outside `writes`. -/
theorem runPath_typed_sound {K : Kernel} {A : List Assumption} {L : Launch} {g startPc endPc : Nat}
    {envIn envOut : List (Nat × VTag)} {path : List (Nat × Instr)} {writes : List Nat}
    {t : TState}
    (htbl : checkCodeTable K path)
    (hchk : checkTypedPath envIn path writes envOut = true)
    (hA : ∀ pc ins, (pc, ins) ∈ path → ∀ s, s.pc = pc →
      execLocalA A L g s ins.op = execLocal L g s ins.op)
    (hstart : path.head?.map Prod.fst = some startPc ∨ path = [])
    (hend : endPc = startPc + path.length)
    (hpc : t.pc = startPc) (hf : t.fault = none) (ht : EnvTyped envIn t) :
    ∃ t', PTX.V5.Core.run K A L g path.length t = some t' ∧
      t'.pc = endPc ∧ t'.fault = none ∧ EnvTyped envOut t' ∧
      (∀ r, r ∉ writes → t'.regs r = t.regs r) := by
  cases path with
  | nil =>
    simp only [checkTypedPath] at hchk
    exact ⟨t, rfl, by simp [hend, hpc], hf, envEntails_sound hchk ht, fun _ _ => rfl⟩
  | cons hd tl =>
    rcases hd with ⟨pc0, ins0⟩
    simp only [List.head?_cons, Option.map_some, Option.some.injEq,
      reduceCtorEq, or_false] at hstart
    subst hstart
    obtain ⟨t', hrun, hpc', hf', ht', hfr⟩ := runPath_typedGo_sound htbl hchk hA hpc hf ht
    exact ⟨t', hrun, by rw [hend]; exact hpc', hf', ht', hfr⟩

/-! ## 4. `idealReal` & `approxExact` Floating-Point + Packed `.f32x2` Reflective Interpreter -/

/-- A finite FP32 `0f` constant: its 32-bit pattern decodes to a number. -/
def finiteF32Imm (b : Nat) : Bool := decide (b < 2 ^ 64) && (f32Value b).isSome

/-- Finite payloads make the ideal arithmetic total even when Core requires explicit rounding. -/
def hasFloat (env : List (Nat × VTag)) (fmt : FloatFmt) : Opnd → Bool
  | .reg r => (env.lookup r).any (·.sub (.float fmt))
  | .f32imm b => fmt == .f32 && finiteF32Imm b
  | _ => false

def hasFloatPair (env : List (Nat × VTag)) (fmt : FloatFmt) : Opnd → Bool
  | .reg r => env.lookup r == some (.floatPair fmt)
  | _ => false

def hasFloatNonzero (env : List (Nat × VTag)) (fmt : FloatFmt) : Opnd → Bool
  | .reg r => env.lookup r == some (.floatNonzero fmt)
  | _ => false

/-- A real FP32 operand or `-∞`: a register so tagged, `0fFF800000`, or a finite constant. -/
def hasFloatOrNegInf (env : List (Nat × VTag)) : Opnd → Bool
  | .reg r => (env.lookup r).any (·.sub .floatOrNegInf)
  | .f32imm b => b == 0xFF800000 || finiteF32Imm b
  | _ => false

/-- A packed `.f32x2` operand whose lanes are real payloads or `-∞`. -/
def hasFloatPairOrNegInf (env : List (Nat × VTag)) : Opnd → Bool
  | .reg r => (env.lookup r).any (·.sub .floatPairOrNegInf)
  | _ => false

/-- A data-movement source that is moved as a real FP32 payload or the bits of `-∞`. -/
def hasMoveNegInf (env : List (Nat × VTag)) : Opnd → Bool
  | .reg r => (env.lookup r).any (·.sub .floatOrNegInf)
  | .f32imm b => b == 0xFF800000
  | _ => false

/-- The `selp.b32`/`selp.f32` result tag beyond the exact join of `absStepOp`: `-∞`-aware data,
or FP32 data when an operand has no bit-pattern tag. `none` defers to `absStepOp`. -/
def selpFloatTag (env : List (Nat × VTag)) (w : Nat) (a b : Opnd) : Option VTag :=
  if w != 32 then none
  else match opndTag env w a, opndTag env w b with
    | some ta, some tb =>
      if ta == tb then none
      else if hasMoveNegInf env a && hasMoveNegInf env b then some .floatOrNegInf else none
    | _, _ =>
      if hasMoveNegInf env a && hasMoveNegInf env b then some .floatOrNegInf
      else if hasFloatData env .f32 a && hasFloatData env .f32 b then some (.floatData .f32)
      else none

/-- The tags of both halves of an `unpack` source of width `w`. -/
def unpackTags (env : List (Nat × VTag)) (w : Nat) (a : Opnd) : Option (VTag × VTag) :=
  if w == 64 && hasF32DataPair env a then some (.floatData .f32, .floatData .f32)
  else match opndTag env w a with
    | some (.floatPair fmt) =>
      if fmt.bytes == w / 16 && fmt.bytes + fmt.bytes == w / 8 then
        some (.float fmt, .float fmt) else none
    | some (.bits bw) =>
      if bw / 8 == w / 8 && (w / 2) / 8 == w / 16 then some (.bits (w / 2), .bits (w / 2))
      else none
    | some .floatPairOrNegInf =>
      if w == 64 then some (.floatOrNegInf, .floatOrNegInf) else none
    | _ => none

/-- Every source of a 4-way pack is a `w/4`-bit integer. -/
def packBits4 (env : List (Nat × VTag)) (w : Nat) (os : List Opnd) : Bool :=
  os.all fun o => opndTag env (w / 4) o == some (.bits (w / 4))

/-- Core local forms beyond `absStepOp`: `prmt.b32`, `popc`, `-∞`-aware and data `selp`, `mov` of
a local symbol, 128-bit and 4-way packs, sink unpacks, and `griddepcontrol`. -/
def absStepOpExt (env : List (Nat × VTag)) : Op → Option (List (Nat × VTag) × List Nat)
  | .int i =>
    if i.rule == some .threadInt then
      match i.op, i.dsts, i.srcs with
      | .prmt none, [some d], [a, b, c] =>
        if i.ty.intLanes?.isSome && hasBits env 32 a && hasBits env 32 b && hasBits env 32 c then
          some ((d, .bits 32) :: env, [d]) else none
      | .popc, [some d], [a] =>
        if i.ty.intLanes?.isSome && hasBits env i.ty.width a then
          some ((d, .bits 32) :: env, [d]) else none
      | _, _, _ => none
    else if i.rule == some .threadMove then
      match i.op, i.dsts, i.srcs with
      | .selp, [some d], [a, b, .reg p] =>
        if env.lookup p == some .pred then
          (selpFloatTag env i.ty.width a b).map fun tag => ((d, tag) :: env, [d])
        else none
      | _, _, _ => none
    else none
  | .move m =>
    if m.rule == some .threadMove then
      match m.kind, m.dsts, m.srcs with
      | .scalar, [some d], [.localSym _] =>
        if m.ty.width == 64 && m.ty != .pred then some ((d, .bits 64) :: env, [d]) else none
      | .pack, [some d], [a, b] =>
        if m.ty.width == 128 && opndTag env 64 a == some (.bits 64) &&
            opndTag env 64 b == some (.bits 64) then
          some ((d, .dat 16) :: env, [d]) else none
      | .pack, [some d], [a, b, c, e] =>
        let w := m.ty.width
        if (w == 32 || w == 64 || w == 128) && packBits4 env w [a, b, c, e] then
          some ((d, if w == 128 then .dat 16 else .bits w) :: env, [d]) else none
      | .unpack, [some lo, none], [a] =>
        (unpackTags env m.ty.width a).map fun tags => ((lo, tags.1) :: env, [lo])
      | .unpack, [none, some hi], [a] =>
        (unpackTags env m.ty.width a).map fun tags => ((hi, tags.2) :: env, [hi])
      | _, _, _ => none
    else none
  | .misc (.gridDep _) => some (env, [])
  | _ => none

/-- `-∞`-aware ideal FP32 steps: a sum or `max`/`min` of reals and `-∞` is a real or `-∞`, as
is `fma` with a real product, and their comparisons are total. Such forms never decline. -/
def absStepFloatNegInf (env : List (Nat × VTag)) (f : FloatInstr) :
    Option (List (Nat × VTag) × List Nat) :=
  if f.ty.fmt == .f32 then
    match f.op, f.ty.lanes, f.dsts, f.srcs with
    | .add, 1, [some d], [a, b] =>
      if hasFloatOrNegInf env a && hasFloatOrNegInf env b then
        some ((d, .floatOrNegInf) :: env, [d]) else none
    | .sub, 1, [some d], [a, b] =>
      if hasFloatOrNegInf env a && hasFloat env .f32 b then
        some ((d, .floatOrNegInf) :: env, [d]) else none
    | .fma, 1, [some d], [a, b, c] =>
      if hasFloat env .f32 a && hasFloat env .f32 b && hasFloatOrNegInf env c then
        some ((d, .floatOrNegInf) :: env, [d]) else none
    | .min, 1, [some d], [a, b] | .max, 1, [some d], [a, b] =>
      if hasFloatOrNegInf env a && hasFloatOrNegInf env b then
        some ((d, .floatOrNegInf) :: env, [d]) else none
    | .min, 1, [some d], [a, b, c] | .max, 1, [some d], [a, b, c] =>
      if hasFloatOrNegInf env a && hasFloatOrNegInf env b && hasFloatOrNegInf env c then
        some ((d, .floatOrNegInf) :: env, [d]) else none
    | .setp (.ord _) _, 1, [some d], [a, b] | .setp (.unord _) _, 1, [some d], [a, b] =>
      if hasFloatOrNegInf env a && hasFloatOrNegInf env b then
        some ((d, .pred) :: env, [d]) else none
    | .add, 2, [some d], [a, b] =>
      if hasFloatPairOrNegInf env a && hasFloatPairOrNegInf env b then
        some ((d, .floatPairOrNegInf) :: env, [d]) else none
    | .fma, 2, [some d], [a, b, c] =>
      if hasFloatPair env .f32 a && hasFloatPair env .f32 b && hasFloatPairOrNegInf env c then
        some ((d, .floatPairOrNegInf) :: env, [d]) else none
    | _, _, _, _ => none
  else none

/-- `div.approx` as the exact quotient of a real by a nonzero real. -/
def absStepApproxExtra (env : List (Nat × VTag)) (f : FloatInstr) :
    Option (List (Nat × VTag) × List Nat) :=
  match f.op, f.dsts, f.srcs with
  | .div, [some d], [a, b] =>
    if hasFloat env f.ty.fmt a && hasFloatNonzero env f.ty.fmt b then
      some ((d, .float f.ty.fmt) :: env, [d]) else none
  | _, _, _ => none

/-- Abstract step for `idealReal` floating ops (scalar + `.f32x2` packed + `widenF16`/`packF16`
`cvt`), `approxExact` `ex2`, and all Core integer/move/pack/unpack/selp/int-cvt ops. -/
def absStepOpIdealBase (ideal : List Assumption.FloatForm) (approx : List Assumption.ApproxForm)
    (env : List (Nat × VTag)) (op : Op) : Option (List (Nat × VTag) × List Nat) :=
  match Assumption.FloatForm.ofOp op with
  | some ff =>
    if ideal.contains ff then
      match op with
      | .float f =>
        let fmt := f.ty.fmt
        match f.op, f.ty.lanes, f.dsts, f.srcs with
        | .add, 1, [some d], [a, b] =>
          if hasFloat env fmt a && hasFloat env fmt b then
            some ((d, .float fmt) :: env, [d]) else none
        | .sub, 1, [some d], [a, b] =>
          if hasFloat env fmt a && hasFloat env fmt b then
            some ((d, .float fmt) :: env, [d]) else none
        | .mul, 1, [some d], [a, b] =>
          if hasFloat env fmt a && hasFloat env fmt b then
            some ((d, .float fmt) :: env, [d]) else none
        | .neg, 1, [some d], [a] =>
          if hasFloat env fmt a then some ((d, .float fmt) :: env, [d]) else none
        | .fma, 1, [some d], [a, b, c] =>
          if hasFloat env fmt a && hasFloat env fmt b && hasFloat env fmt c then
            some ((d, .float fmt) :: env, [d]) else none
        | .min, 1, [some d], [a, b] =>
          if hasFloat env fmt a && hasFloat env fmt b then
            some ((d, .float fmt) :: env, [d]) else none
        | .min, 1, [some d], [a, b, c] =>
          if hasFloat env fmt a && hasFloat env fmt b && hasFloat env fmt c then
            some ((d, .float fmt) :: env, [d]) else none
        | .max, 1, [some d], [a, b] =>
          if hasFloat env fmt a && hasFloat env fmt b then
            some ((d, .float fmt) :: env, [d]) else none
        | .max, 1, [some d], [a, b, c] =>
          if hasFloat env fmt a && hasFloat env fmt b && hasFloat env fmt c then
            some ((d, .float fmt) :: env, [d]) else none
        | .setp (.ord _) _, 1, [some d], [a, b] =>
          if hasFloat env fmt a && hasFloat env fmt b then
            some ((d, .pred) :: env, [d]) else none
        | .setp (.unord _) _, 1, [some d], [a, b] =>
          if hasFloat env fmt a && hasFloat env fmt b then
            some ((d, .pred) :: env, [d]) else none
        | .add, 2, [some d], [a, b] =>
          if hasFloatPair env .f32 a && hasFloatPair env .f32 b then
            some ((d, .floatPair .f32) :: env, [d]) else none
        | .sub, 2, [some d], [a, b] =>
          if hasFloatPair env .f32 a && hasFloatPair env .f32 b then
            some ((d, .floatPair .f32) :: env, [d]) else none
        | .mul, 2, [some d], [a, b] =>
          if hasFloatPair env .f32 a && hasFloatPair env .f32 b then
            some ((d, .floatPair .f32) :: env, [d]) else none
        | .fma, 2, [some d], [a, b, c] =>
          if hasFloatPair env .f32 a && hasFloatPair env .f32 b && hasFloatPair env .f32 c then
            some ((d, .floatPair .f32) :: env, [d]) else none
        | _, _, _, _ => none
      | .cvt c =>
        match c.widenF16?, c.packF16? with
        | some (d, a), _ =>
          if hasFloat env .f16 a then some ((d, .float .f32) :: env, [d]) else none
        | none, some (d, a, b) =>
          if hasFloat env .f32 a && hasFloat env .f32 b then
            some ((d, .floatPair .f16) :: env, [d]) else none
        | none, none => none
      | _ => none
    else none
  | none =>
    match Assumption.ApproxForm.ofOp op with
    | some af =>
      if approx.contains af then
        match op with
        | .float f =>
          match f.op, f.dsts, f.srcs with
          | .ex2, [some d], [a] =>
            if hasFloat env f.ty.fmt a then some ((d, .float f.ty.fmt) :: env, [d]) else none
          | .rcp, [some d], [a] =>
            if hasFloatNonzero env f.ty.fmt a then some ((d, .float f.ty.fmt) :: env, [d]) else none
          | _, _, _ => none
        | _ => none
      else none
    | none => (absStepOpExt env op).or (absStepOp env op)

/-- `absStepOpIdealBase`, then the `-∞`-aware ideal forms and `div.approx`. -/
def absStepOpIdealExact (ideal : List Assumption.FloatForm) (approx : List Assumption.ApproxForm)
    (env : List (Nat × VTag)) (op : Op) : Option (List (Nat × VTag) × List Nat) :=
  match absStepOpIdealBase ideal approx env op with
  | some r => some r
  | none =>
    match op, Assumption.FloatForm.ofOp op, Assumption.ApproxForm.ofOp op with
    | .float f, some ff, _ => if ideal.contains ff then absStepFloatNegInf env f else none
    | .float f, none, some af => if approx.contains af then absStepApproxExtra env f else none
    | _, _, _ => none

def packedFma (d : Nat) (a b c : Opnd) : FloatInstr :=
  { op := .fma, ty := ⟨.f32, 2⟩, rnd := some .rn, dsts := [some d], srcs := [a, b, c] }

def hasPackedF32 (env : List (Nat × VTag)) : Opnd → Bool
  | .reg r =>
    let tag := env.lookup r
    tag == some (.floatPair .f32) || tag == some (.bits 64) || tag == some .floatDataPair ||
      tag == some .floatPairOrNegInf
  | _ => false

def absStepPackedFma (env : List (Nat × VTag)) (f : FloatInstr) :
    Option (List (Nat × VTag) × List Nat) := do
  let [some d] := f.dsts | none
  let [a, b, c] := f.srcs | none
  if f == packedFma d a b c && hasPackedF32 env a &&
      hasPackedF32 env b && hasPackedF32 env c then
    some ((d, .floatDataPair) :: env, [d])
  else none

def packedAdd (d : Nat) (a b : Opnd) : FloatInstr :=
  { op := .add, ty := ⟨.f32, 2⟩, rnd := some .rn, dsts := [some d], srcs := [a, b] }

def packedMul (d : Nat) (a b : Opnd) : FloatInstr :=
  { op := .mul, ty := ⟨.f32, 2⟩, rnd := some .rn, dsts := [some d], srcs := [a, b] }

/-- The certified Core fallback of `add.rn.f32x2` on FP32 data lanes. -/
def absStepPackedAdd (env : List (Nat × VTag)) (f : FloatInstr) :
    Option (List (Nat × VTag) × List Nat) := do
  let [some d] := f.dsts | none
  let [a, b] := f.srcs | none
  if f == packedAdd d a b && hasPackedF32 env a && hasPackedF32 env b then
    some ((d, .floatDataPair) :: env, [d])
  else none

/-- The certified Core fallback of `mul.rn.f32x2` on FP32 data lanes. -/
def absStepPackedMul (env : List (Nat × VTag)) (f : FloatInstr) :
    Option (List (Nat × VTag) × List Nat) := do
  let [some d] := f.dsts | none
  let [a, b] := f.srcs | none
  if f == packedMul d a b && hasPackedF32 env a && hasPackedF32 env b then
    some ((d, .floatDataPair) :: env, [d])
  else none

/-- Prefer exact payload tags, then use the certified Core fallback on opted-in forms. -/
def absStepOpIdealWith (ideal : List Assumption.FloatForm) (approx : List Assumption.ApproxForm)
    (env : List (Nat × VTag)) (op : Op) (decline : List Assumption.FloatForm := []) :
    Option (List (Nat × VTag) × List Nat) :=
  match absStepOpIdealExact ideal approx env op with
  | some result => some result
  | none => match op, Assumption.FloatForm.ofOp op with
    | .float f, some form =>
      if ideal.contains form && decline.contains form then
        if form == .fmaRnF32x2 then absStepPackedFma env f
        else if form == .addRnF32x2 then absStepPackedAdd env f
        else if form == .mulF32x2 then absStepPackedMul env f
        else absStepFloat env f
      else none
    | _, _ => none

def absStepOpIdeal (ideal : List Assumption.FloatForm) (approx : List Assumption.ApproxForm)
    (env : List (Nat × VTag)) (op : Op) : Option (List (Nat × VTag) × List Nat) :=
  absStepOpIdealWith ideal approx env op

/-- A checked transfer for a local override. The path lists the starting instruction of a
segment once, since the segment rule consumes one `run` step. -/
structure TypedLocalRule where
  length : Nat
  needs : List (Nat × VTag)
  outputs : List (Nat × VTag)
  clobbers : List Nat := []
  deriving Repr

def TypedLocalRule.writes (rule : TypedLocalRule) : List Nat :=
  rule.outputs.map Prod.fst ++ rule.clobbers

def TypedLocalRule.after (rule : TypedLocalRule) (env : List (Nat × VTag)) :
    List (Nat × VTag) :=
  rule.outputs ++ env.filter fun (r, _) => !rule.writes.contains r

def checkTypedIdealGoWith (ideal : List Assumption.FloatForm) (approx : List Assumption.ApproxForm)
    (pc : Nat) (env : List (Nat × VTag)) (writes : List Nat)
    (path : List (Nat × Instr)) (envOut : List (Nat × VTag))
    (rules : List (Nat × TypedLocalRule) := [])
    (decline : List Assumption.FloatForm := []) : Bool :=
  match path with
  | [] => envEntails env envOut
  | (p, ins) :: rest =>
    if p == pc && checkGuard env ins.guard && ins.op.isLocal then
      match rules.lookup p with
      | some rule =>
        let ws := rule.writes
        (rule.length > 0) && (ins.guard.isNone || rule.length == 1) &&
          envEntails env rule.needs && ws.all (fun r => writes.contains r) &&
          checkTypedIdealGoWith ideal approx (pc + rule.length)
            (afterGuard env (rule.after env) ws ins.guard) writes rest envOut rules decline
      | none =>
        match absStepOpIdealWith ideal approx env ins.op decline with
        | some (env', ws) =>
          ws.all (fun r => writes.contains r) &&
            checkTypedIdealGoWith ideal approx (pc + 1)
              (afterGuard env env' ws ins.guard) writes rest envOut rules decline
        | none => false
    else false

def checkTypedIdealPathWith (ideal : List Assumption.FloatForm)
    (approx : List Assumption.ApproxForm)
    (envIn : List (Nat × VTag)) (path : List (Nat × Instr))
    (writes : List Nat) (envOut : List (Nat × VTag))
    (rules : List (Nat × TypedLocalRule) := [])
    (decline : List Assumption.FloatForm := []) : Bool :=
  match path with
  | [] => envEntails envIn envOut
  | (pc0, _) :: _ => checkTypedIdealGoWith ideal approx pc0 envIn writes path envOut rules decline

def checkTypedIdealGo (ideal : List Assumption.FloatForm) (approx : List Assumption.ApproxForm)
    (pc : Nat) (env : List (Nat × VTag)) (writes : List Nat)
    (path : List (Nat × Instr)) (envOut : List (Nat × VTag)) : Bool :=
  checkTypedIdealGoWith ideal approx pc env writes path envOut

def checkTypedIdealPath (ideal : List Assumption.FloatForm) (approx : List Assumption.ApproxForm)
    (envIn : List (Nat × VTag)) (path : List (Nat × Instr))
    (writes : List Nat) (envOut : List (Nat × VTag)) : Bool :=
  checkTypedIdealPathWith ideal approx envIn path writes envOut

/-- The number of source positions advanced by a path, counting a segment by its span. -/
def typedPathSpan (rules : List (Nat × TypedLocalRule)) : List (Nat × Instr) → Nat
  | [] => 0
  | (pc, _) :: rest => ((rules.lookup pc).map (·.length)).getD 1 + typedPathSpan rules rest

@[simp] theorem typedPathSpan_nilRules (path : List (Nat × Instr)) :
    typedPathSpan [] path = path.length := by
  induction path with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨pc, ins⟩
    simp [typedPathSpan, List.lookup, ih, Nat.add_comm]

/-- The semantic obligation for a registered transfer, including any segment precedence.
A rule only needs its declared input tags. Registers outside the outputs are framed. -/
def TypedLocalRule.Sound (A : List Assumption) (L : Launch) (g pc : Nat) (ins : Instr)
    (rule : TypedLocalRule) (siteInv : TState → Prop := fun _ => True) : Prop :=
  ∀ t, t.pc = pc → t.fault = none → siteInv t → EnvTyped rule.needs t →
    ∃ u, execLocalA A L g t ins.op = .ok u ∧ u.pc = pc + rule.length ∧ u.fault = none ∧
      EnvTyped rule.outputs u ∧ (∀ r, r ∉ rule.writes → u.regs r = t.regs r)

theorem TypedLocalRule.sound_of_segment {A : List Assumption} {L : Launch} {g pc : Nat}
    {ins : Instr} {rule : TypedLocalRule} {siteInv : TState → Prop}
    (h : ∀ t, t.pc = pc → t.fault = none → siteInv t → EnvTyped rule.needs t →
      ∃ u, A.findSome? (fun asm => asm.segmentRule L g t) = some (.ok u) ∧
        u.pc = pc + rule.length ∧ u.fault = none ∧ EnvTyped rule.outputs u ∧
        (∀ r, r ∉ rule.writes → u.regs r = t.regs r)) :
    rule.Sound A L g pc ins siteInv := by
  intro t hp hf hi ht
  obtain ⟨u, hseg, hpc, hfu, htags, hframe⟩ := h t hp hf hi ht
  exact ⟨u, by simp [execLocalA, hseg], hpc, hfu, htags, hframe⟩

/-- A one-instruction override writing one destination. -/
def TypedLocalRule.write (needs : List (Nat × VTag)) (d : Nat) (tag : VTag) : TypedLocalRule :=
  { length := 1, needs, outputs := [(d, tag)] }

theorem TypedLocalRule.sound_write {A : List Assumption} {L : Launch} {g pc d : Nat}
    {ins : Instr} {needs : List (Nat × VTag)} {tag : VTag} {siteInv : TState → Prop}
    (hexec : ∀ t, t.pc = pc → t.fault = none → siteInv t → EnvTyped needs t →
      ∃ v, execLocalA A L g t ins.op = .ok (PTX.next (setReg t d v)) ∧ tag.sat v) :
    (TypedLocalRule.write needs d tag).Sound A L g pc ins siteInv := by
  intro t ht hf hi htag
  obtain ⟨v, hv, hval⟩ := hexec t ht hf hi htag
  have empty : EnvTyped [] t := by simp [EnvTyped]
  obtain ⟨hpc, hfu, hout, hfr⟩ := step1_post hf empty hval
  exact ⟨_, hv, hpc.trans (by rw [ht]; rfl), hfu, hout, hfr⟩

/-- The exact logarithm override used at a positive finite `lg2.approx.f32` site. -/
def TypedLocalRule.lg2 (d a : Nat) : TypedLocalRule :=
  .write [(a, .float .f32)] d (.float .f32)

def lg2Instr (d a : Nat) (ftz : Bool) : FloatInstr :=
  { op := .lg2, ty := ⟨.f32, 1⟩, mode := .approx, ftz := ftz,
    dsts := [some d], srcs := [.reg a] }

theorem TypedLocalRule.sound_lg2 {A : List Assumption} {L : Launch} {g pc d a : Nat}
    {guard : Option (Nat × Bool)} {siteInv : TState → Prop} {ftz : Bool} {result : ℝ → ℝ}
    (h : ∀ t x, t.pc = pc → siteInv t → t.regs a = some (.float .f32 x) →
      execLocalA A L g t (.float (lg2Instr d a ftz)) =
        .ok (PTX.next (setReg t d (.float .f32 (result x))))) :
    (TypedLocalRule.lg2 d a).Sound A L g pc
      ⟨guard, .float (lg2Instr d a ftz)⟩ siteInv := by
  apply TypedLocalRule.sound_write
  intro t hp _ hi ht
  obtain ⟨_, ha, x, rfl⟩ := ht a (.float .f32) (by simp)
  exact ⟨_, h t x hp hi ha, ⟨_, rfl⟩⟩

/-- Pack two FP32 payloads with an assumption that supplies exact BF16 halves. -/
def TypedLocalRule.bf16Pack (d a b : Nat) : TypedLocalRule :=
  .write [(a, .float .f32), (b, .float .f32)] d (.floatPair .bf16)

def bf16PackInstr (d a b : Nat) : CvtInstr :=
  { dst := .packed (.float .bf16) 2, src := .float .f32, rnd := some .rn,
    d, srcs := [.reg a, .reg b] }

theorem TypedLocalRule.sound_bf16Pack {A : List Assumption} {L : Launch}
    {g pc d a b : Nat} {guard : Option (Nat × Bool)} {siteInv : TState → Prop}
    (h : ∀ t x y, t.pc = pc → siteInv t →
      t.regs a = some (.float .f32 x) → t.regs b = some (.float .f32 y) →
      execLocalA A L g t (.cvt (bf16PackInstr d a b)) =
        .ok (PTX.next (setReg t d (.pair (.float .bf16 y) (.float .bf16 x))))) :
    (TypedLocalRule.bf16Pack d a b).Sound A L g pc
      ⟨guard, .cvt (bf16PackInstr d a b)⟩ siteInv := by
  apply TypedLocalRule.sound_write
  intro t hp _ hi ht
  obtain ⟨_, ha, x, rfl⟩ := ht a (.float .f32) (by simp)
  change EnvTyped [(a, .float .f32), (b, .float .f32)] t at ht
  obtain ⟨_, hb, y, rfl⟩ := ht b (.float .f32) (by
    simp only [List.lookup_cons, beq_self_eq_true]
    split <;> rfl)
  exact ⟨_, h t x y hp hi ha hb, ⟨_, _, rfl⟩⟩

/-- A one-instruction override reading one register of tag `need`. -/
theorem TypedLocalRule.sound_unary {A : List Assumption} {L : Launch} {g pc d a : Nat}
    {ins : Instr} {need tag : VTag} {siteInv : TState → Prop}
    (h : ∀ t v, t.pc = pc → t.fault = none → siteInv t → t.regs a = some v →
      need.sat v →
      ∃ w, execLocalA A L g t ins.op = .ok (PTX.next (setReg t d w)) ∧ tag.sat w) :
    (TypedLocalRule.write [(a, need)] d tag).Sound A L g pc ins siteInv := by
  apply TypedLocalRule.sound_write
  intro t hp hf hi ht
  obtain ⟨v, ha, hs⟩ := ht a need (by simp)
  exact h t v hp hf hi ha hs

/-- A one-instruction override reading two registers of one tag `need` (possibly equal). -/
theorem TypedLocalRule.sound_binary {A : List Assumption} {L : Launch} {g pc d a b : Nat}
    {ins : Instr} {need tag : VTag} {siteInv : TState → Prop}
    (h : ∀ t va vb, t.pc = pc → t.fault = none → siteInv t →
      t.regs a = some va → need.sat va → t.regs b = some vb → need.sat vb →
      ∃ w, execLocalA A L g t ins.op = .ok (PTX.next (setReg t d w)) ∧ tag.sat w) :
    (TypedLocalRule.write [(a, need), (b, need)] d tag).Sound A L g pc ins siteInv := by
  apply TypedLocalRule.sound_write
  intro t hp hf hi ht
  obtain ⟨va, ha, hsa⟩ := ht a need (by simp)
  obtain ⟨vb, hb, hsb⟩ := ht b need (by
    simp only [List.lookup_cons, beq_self_eq_true]
    split <;> rfl)
  exact h t va vb hp hf hi ha hsa hb hsb

/-- `cvt.rn.bf16.f32 d, a`: an FP32 payload narrowed to a BF16 payload by an assumption. -/
def TypedLocalRule.bf16Narrow (d a : Nat) : TypedLocalRule :=
  .write [(a, .float .f32)] d (.float .bf16)

def bf16NarrowInstr (d a : Nat) : CvtInstr :=
  { dst := .float .bf16, src := .float .f32, rnd := some .rn, d, srcs := [.reg a] }

theorem TypedLocalRule.sound_bf16Narrow {A : List Assumption} {L : Launch} {g pc d a : Nat}
    {guard : Option (Nat × Bool)} {siteInv : TState → Prop} {result : ℝ → ℝ}
    (h : ∀ t x, t.pc = pc → siteInv t → t.regs a = some (.float .f32 x) →
      execLocalA A L g t (.cvt (bf16NarrowInstr d a)) =
        .ok (PTX.next (setReg t d (.float .bf16 (result x))))) :
    (TypedLocalRule.bf16Narrow d a).Sound A L g pc
      ⟨guard, .cvt (bf16NarrowInstr d a)⟩ siteInv :=
  TypedLocalRule.sound_unary fun t _ hp _ hi ha ⟨x, hx⟩ => by
    subst hx; exact ⟨_, h t x hp hi ha, ⟨_, rfl⟩⟩

/-- `cvt.f32.bf16 d, a`: a BF16 payload widened to an FP32 payload by an assumption. -/
def TypedLocalRule.bf16Widen (d a : Nat) : TypedLocalRule :=
  .write [(a, .float .bf16)] d (.float .f32)

theorem TypedLocalRule.sound_bf16Widen {A : List Assumption} {L : Launch} {g pc d a : Nat}
    {guard : Option (Nat × Bool)} {siteInv : TState → Prop} {result : ℝ → ℝ}
    (h : ∀ t x, t.pc = pc → siteInv t → t.regs a = some (.float .bf16 x) →
      execLocalA A L g t (.cvt (PTX.V5.Cert.bf16Widen d (.reg a))) =
        .ok (PTX.next (setReg t d (.float .f32 (result x))))) :
    (TypedLocalRule.bf16Widen d a).Sound A L g pc
      ⟨guard, .cvt (PTX.V5.Cert.bf16Widen d (.reg a))⟩ siteInv :=
  TypedLocalRule.sound_unary fun t _ hp _ hi ha ⟨x, hx⟩ => by
    subst hx; exact ⟨_, h t x hp hi ha, ⟨_, rfl⟩⟩

/-- `cvt.rn.bf16x2.f32 d, a, b` on FP32 data, NaN included: the packed bits of both halves.
Its soundness is the Core rule or an assumption on data operands, so it never needs payloads. -/
def TypedLocalRule.bf16PackData (d a b : Nat) : TypedLocalRule :=
  .write [(a, .floatData .f32), (b, .floatData .f32)] d (.dat 4)

theorem TypedLocalRule.sound_bf16PackData {A : List Assumption} {L : Launch}
    {g pc d a b : Nat} {guard : Option (Nat × Bool)} {siteInv : TState → Prop}
    (h : ∀ t va vb, t.pc = pc → t.fault = none → siteInv t →
      t.regs a = some va → FloatDatum .f32 va → t.regs b = some vb → FloatDatum .f32 vb →
      ∃ w, execLocalA A L g t (.cvt (bf16PackInstr d a b)) = .ok (PTX.next (setReg t d w)) ∧
        (VTag.dat 4).sat w) :
    (TypedLocalRule.bf16PackData d a b).Sound A L g pc
      ⟨guard, .cvt (bf16PackInstr d a b)⟩ siteInv :=
  TypedLocalRule.sound_binary h

/-- `cvt.rn.bf16x2.e4m3x2 d, a`: two E4M3 bytes to a packed BF16 pair. -/
def TypedLocalRule.e4m3x2 (d a : Nat) : TypedLocalRule :=
  .write [(a, .bits 16)] d (.dat 4)

/-- `cvt.rn.bf16x2.ue8m0x2 d, a`: two UE8M0 scale bytes to a packed BF16 pair. -/
def TypedLocalRule.ue8m0x2 (d a : Nat) : TypedLocalRule :=
  .write [(a, .bits 16)] d (.dat 4)

/-- `mul.bf16x2 d, a, b` of two packed BF16 registers. -/
def TypedLocalRule.mulBf16x2 (d a b : Nat) : TypedLocalRule :=
  .write [(a, .dat 4), (b, .dat 4)] d (.dat 4)

theorem TypedLocalRule.sound_e4m3x2 {A : List Assumption} {L : Launch} {g pc d a : Nat}
    {ins : Instr} {siteInv : TState → Prop}
    (h : ∀ t v, t.pc = pc → t.fault = none → siteInv t → t.regs a = some v →
      (VTag.bits 16).sat v →
      ∃ w, execLocalA A L g t ins.op = .ok (PTX.next (setReg t d w)) ∧ (VTag.dat 4).sat w) :
    (TypedLocalRule.e4m3x2 d a).Sound A L g pc ins siteInv :=
  TypedLocalRule.sound_unary h

theorem TypedLocalRule.sound_ue8m0x2 {A : List Assumption} {L : Launch} {g pc d a : Nat}
    {ins : Instr} {siteInv : TState → Prop}
    (h : ∀ t v, t.pc = pc → t.fault = none → siteInv t → t.regs a = some v →
      (VTag.bits 16).sat v →
      ∃ w, execLocalA A L g t ins.op = .ok (PTX.next (setReg t d w)) ∧ (VTag.dat 4).sat w) :
    (TypedLocalRule.ue8m0x2 d a).Sound A L g pc ins siteInv :=
  TypedLocalRule.sound_unary h

theorem TypedLocalRule.sound_mulBf16x2 {A : List Assumption} {L : Launch} {g pc d a b : Nat}
    {ins : Instr} {siteInv : TState → Prop}
    (h : ∀ t va vb, t.pc = pc → t.fault = none → siteInv t →
      t.regs a = some va → (VTag.dat 4).sat va → t.regs b = some vb → (VTag.dat 4).sat vb →
      ∃ w, execLocalA A L g t ins.op = .ok (PTX.next (setReg t d w)) ∧ (VTag.dat 4).sat w) :
    (TypedLocalRule.mulBf16x2 d a b).Sound A L g pc ins siteInv :=
  TypedLocalRule.sound_binary h

/-- `lg2.approx.f32` on any FP32 datum, with no positivity premise: `0` gives `-∞` and a positive
number its logarithm, both FP32 data, as does every other datum. -/
def TypedLocalRule.lg2Data (d a : Nat) : TypedLocalRule :=
  .write [(a, .floatData .f32)] d (.floatData .f32)

theorem TypedLocalRule.sound_lg2Data {A : List Assumption} {L : Launch} {g pc d a : Nat}
    {guard : Option (Nat × Bool)} {siteInv : TState → Prop} {ftz : Bool}
    (h : ∀ t v, t.pc = pc → t.fault = none → siteInv t → t.regs a = some v →
      FloatDatum .f32 v →
      ∃ w, execLocalA A L g t (.float (lg2Instr d a ftz)) = .ok (PTX.next (setReg t d w)) ∧
        FloatDatum .f32 w) :
    (TypedLocalRule.lg2Data d a).Sound A L g pc ⟨guard, .float (lg2Instr d a ftz)⟩ siteInv :=
  TypedLocalRule.sound_unary h

/-- `A` reads every `ApproxForm` in `approx` via `execApproxExact`. -/
def ApproxFor (A : List Assumption) (f : Assumption.ApproxForm) : Prop :=
  ∀ L g t op, Assumption.ApproxForm.ofOp op = some f → ∀ e,
    Assumption.execApproxExact t op = some e → execLocalA A L g t op = e

private theorem readMoveNegInf {L : Launch} {g : Nat} {env : List (Nat × VTag)} {t : TState}
    {o : Opnd} (ho : hasMoveNegInf env o = true) (ht : EnvTyped env t) :
    ∃ v, readValue L g t 32 o = .ok v ∧ VTag.floatOrNegInf.sat v ∧ v.bytes = 4 := by
  cases o with
  | reg r =>
    cases hr : env.lookup r with
    | none => simp [hasMoveNegInf, hr] at ho
    | some tag =>
      obtain ⟨v, hv, hs⟩ := ht r tag hr
      have hs' : VTag.floatOrNegInf.sat v :=
        VTag.sub_sound (by simpa [hasMoveNegInf, hr] using ho) hs
      exact ⟨v, by simp [readValue, readReg, hv, pure, Except.pure], hs',
        (negInfOrF32_bytes hs').1⟩
  | f32imm b =>
    have hb : b = 0xFF800000 := by simpa [hasMoveNegInf] using ho
    subst hb
    exact ⟨_, by simp [readValue, readBits, pure, Except.pure, bind, Except.bind],
      Or.inl rfl, rfl⟩
  | _ => simp [hasMoveNegInf] at ho

private theorem readMoveData {L : Launch} {g : Nat} {env : List (Nat × VTag)} {t : TState}
    {o : Opnd} (ho : hasFloatData env .f32 o = true) (ht : EnvTyped env t) :
    ∃ v, readValue L g t 32 o = .ok v ∧ (VTag.floatData .f32).sat v ∧ v.bytes = 4 := by
  obtain ⟨v, hv, hs⟩ := readFloatData (L := L) (g := g) ho ht
  exact ⟨v, hv, hs, floatDatum_bytes hs⟩

private theorem selpFloatTag_sound {L : Launch} {g : Nat} {env : List (Nat × VTag)} {t : TState}
    {w : Nat} {a b : Opnd} {tag : VTag} (h : selpFloatTag env w a b = some tag)
    (ht : EnvTyped env t) :
    w = 32 ∧
      ∀ o ∈ [a, b], ∃ v, readValue L g t 32 o = .ok v ∧ tag.sat v ∧ v.bytes = 4 := by
  unfold selpFloatTag at h
  by_cases hw : w = 32
  swap
  · simp [hw] at h
  subst hw
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨rfl, ?_⟩
  have key : ((hasMoveNegInf env a && hasMoveNegInf env b) = true ∧ tag = .floatOrNegInf) ∨
      ((hasFloatData env .f32 a && hasFloatData env .f32 b) = true ∧
        tag = .floatData .f32) := by
    split at h
    · split at h
      · simp at h
      · split at h
        · exact Or.inl ⟨by assumption, (Option.some.inj h).symm⟩
        · simp at h
    · split at h
      · exact Or.inl ⟨by assumption, (Option.some.inj h).symm⟩
      · split at h
        · exact Or.inr ⟨by assumption, (Option.some.inj h).symm⟩
        · simp at h
  intro o ho
  have ho' : o = a ∨ o = b := by simpa using ho
  rcases key with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ <;> simp only [Bool.and_eq_true] at hk
  · rcases ho' with rfl | rfl
    · exact readMoveNegInf hk.1 ht
    · exact readMoveNegInf hk.2 ht
  · rcases ho' with rfl | rfl
    · exact readMoveData hk.1 ht
    · exact readMoveData hk.2 ht

private theorem unpackTags_sound {L : Launch} {g : Nat} {env : List (Nat × VTag)} {t : TState}
    {w : Nat} {a : Opnd} {tl th : VTag} (h : unpackTags env w a = some (tl, th))
    (ht : EnvTyped env t) :
    ∃ v x y, readValue L g t w a = .ok v ∧ v.bytes = w / 8 ∧ splitValue w v = (x, y) ∧
      x.bytes = w / 16 ∧ y.bytes = w / 16 ∧ tl.sat x ∧ th.sat y := by
  unfold unpackTags at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, ha⟩ := hc
    obtain ⟨⟨⟩, ⟨⟩⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨lo, hi, hv, hl, hh⟩ := readF32DataPair (L := L) (g := g) ht ha
    exact ⟨_, lo, hi, hv, by simp [Value.bytes, floatDatum_bytes hl, floatDatum_bytes hh,
      FloatFmt.bytes], rfl, by simp [floatDatum_bytes hl, FloatFmt.bytes],
      by simp [floatDatum_bytes hh, FloatFmt.bytes], hl, hh⟩
  · cases hta : opndTag env w a with
    | none => simp [hta] at h
    | some ta =>
      obtain ⟨v, hv, hs, hb⟩ := readValue_of_opndTag (L := L) (g := g) hta ht
      have hvb := VTag.sat_bytes hs hb
      simp only [hta] at h
      cases ta <;> simp only [reduceCtorEq] at h
      · rename_i bw
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟩, ⟨⟩⟩ := Prod.mk.inj (Option.some.inj h)
          obtain ⟨x, rfl⟩ := hs
          exact ⟨_, _, _, hv, hvb, rfl, by simp [Value.bytes, hc.2], by
            simp [Value.bytes, hc.2], ⟨_, rfl⟩, ⟨_, rfl⟩⟩
        · simp at h
      · rename_i fmt
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟩, ⟨⟩⟩ := Prod.mk.inj (Option.some.inj h)
          obtain ⟨x0, x1, rfl⟩ := hs
          exact ⟨_, _, _, hv, hvb, rfl, by simp [Value.bytes, hc.1], by
            simp [Value.bytes, hc.1], ⟨_, rfl⟩, ⟨_, rfl⟩⟩
        · simp at h
      · split at h
        · rename_i hc
          obtain rfl := beq_iff_eq.mp hc
          obtain ⟨⟨⟩, ⟨⟩⟩ := Prod.mk.inj (Option.some.inj h)
          obtain ⟨lo, hi, rfl, hl, hh⟩ := hs
          exact ⟨_, lo, hi, hv, hvb, rfl, (negInfOrF32_bytes hl).1, (negInfOrF32_bytes hh).1,
            hl, hh⟩
        · simp at h

theorem absStepOpExt_sound {L : Launch} {g : Nat} {env env' : List (Nat × VTag)} {op : Op}
    {ws : List Nat} {t : TState}
    (hstep : absStepOpExt env op = some (env', ws)) (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocal L g t op = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 ∧ (∀ r, r ∉ ws → t1.regs r = t.regs r) := by
  cases op with
  | int i =>
    simp only [absStepOpExt] at hstep; split at hstep
    · rename_i hr
      rw [show execLocal L g t (.int i) = execInt L g t i by
        simp [execLocal, Op.rule, beq_iff_eq.mp hr]]
      rcases i with ⟨iop, ity, sat, dsts, srcs⟩; dsimp only at hstep
      split at hstep
      · rename_i d a b c; split at hstep; swap; simp at hstep
        rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨hk, ha⟩, hb⟩, hc⟩ := hc
        obtain ⟨k, hkind⟩ := Option.isSome_iff_exists.mp hk
        obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) ha ht
        obtain ⟨xb, hxb⟩ := readBits_of_hasBits (L := L) (g := g) hb ht
        obtain ⟨xc, hxc⟩ := readBits_of_hasBits (L := L) (g := g) hc ht
        exact ⟨_, by simp [execInt, intResult, hkind, hxa, hxb, hxc, bind, Except.bind,
          pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
      · rename_i d a; split at hstep; swap; simp at hstep
        rename_i hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hk, ha⟩ := hc
        obtain ⟨k, hkind⟩ := Option.isSome_iff_exists.mp hk
        obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) ha ht
        exact ⟨_, by simp [execInt, intResult, hkind, hxa, bind, Except.bind,
          pure, Except.pure]; rfl, step1_post hf ht ⟨_, rfl⟩⟩
      · simp at hstep
    · split at hstep; swap; simp at hstep
      rename_i hm
      rw [show execLocal L g t (.int i) = execMove L g t (.int i) by
        simp [execLocal, Op.rule, beq_iff_eq.mp hm]]
      rcases i with ⟨iop, ity, sat, dsts, srcs⟩; dsimp only at hstep
      split at hstep; swap; simp at hstep
      rename_i d a b p _; split at hstep; swap; simp at hstep
      rename_i hp
      cases htag : selpFloatTag env ity.width a b with
      | none => simp [htag] at hstep
      | some tag =>
        simp only [htag, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        obtain ⟨_, hvp, pick, rfl⟩ := ht p .pred (beq_iff_eq.mp hp)
        obtain ⟨hw, hread⟩ := selpFloatTag_sound (L := L) (g := g) htag ht
        obtain ⟨va, hva, hsa, hba⟩ := hread a (by simp)
        obtain ⟨vb, hvb, hsb, hbb⟩ := hread b (by simp)
        cases pick
        · exact ⟨_, by simp [execMove, readReg, hvp, hw, hvb, hbb,
            bind, Except.bind, pure, Except.pure], step1_post hf ht hsb⟩
        · exact ⟨_, by simp [execMove, readReg, hvp, hw, hva, hba,
            bind, Except.bind, pure, Except.pure], step1_post hf ht hsa⟩
  | move m =>
    simp only [absStepOpExt] at hstep; split at hstep; swap; simp at hstep
    rename_i hm
    rw [show execLocal L g t (.move m) = execMove L g t (.move m) by
      simp [execLocal, Op.rule, beq_iff_eq.mp hm]]
    rcases m with ⟨mk, mty, dsts, srcs⟩; dsimp only at hstep
    split at hstep
    · rename_i d off
      split at hstep; swap; simp at hstep
      rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
      exact ⟨PTX.next (setReg t d (.bits 64 (BitVec.ofNat 64 (L.localBase + off)))),
        by simp [execMove, hc.1, hc.2, readValue, Value.bytes,
          bind, Except.bind, pure, Except.pure], step1_post hf ht ⟨_, rfl⟩⟩
    · rename_i d a b
      split at hstep; swap; simp at hstep
      rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hw, ha⟩, hb⟩ := hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
      obtain ⟨va, hva, ⟨xa, rfl⟩, -⟩ := readValue_of_opndTag (L := L) (g := g) ha ht
      obtain ⟨vb, hvb, ⟨xb, rfl⟩, -⟩ := readValue_of_opndTag (L := L) (g := g) hb ht
      exact ⟨PTX.next (setReg t d (.pair (.bits 64 xa) (.bits 64 xb))),
        by simp [execMove, hw, hva, hvb, Value.bytes, joinValue,
          bind, Except.bind, pure, Except.pure],
        step1_post hf ht ⟨by simp [Value.bytes], by simp [Value.bitPattern]⟩⟩
    · rename_i d a b c e
      split at hstep; swap; simp at hstep
      rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, packBits4, List.all_cons,
        List.all_nil, Bool.and_true] at hc
      obtain ⟨hw, ha, hb, hc', he⟩ := hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
      obtain ⟨va, hva, ⟨xa, rfl⟩, -⟩ := readValue_of_opndTag (L := L) (g := g) ha ht
      obtain ⟨vb, hvb, ⟨xb, rfl⟩, -⟩ := readValue_of_opndTag (L := L) (g := g) hb ht
      obtain ⟨vc, hvc, ⟨xc, rfl⟩, -⟩ := readValue_of_opndTag (L := L) (g := g) hc' ht
      obtain ⟨ve, hve, ⟨xe, rfl⟩, -⟩ := readValue_of_opndTag (L := L) (g := g) he ht
      have hv : ∀ wv : Nat, mty.width = wv →
          ∃ t1, execMove L g t (.move ⟨.pack, mty, [some d], [a, b, c, e]⟩) = .ok t1 ∧
            t1 = PTX.next (setReg t d (joinValue
              (joinValue (.bits (wv / 4) xa) (.bits (wv / 4) xb))
              (joinValue (.bits (wv / 4) xc) (.bits (wv / 4) xe)))) := by
        intro wv hwv
        subst hwv
        exact ⟨_, by simp [execMove, hva, hvb, hvc, hve, Value.bytes, Nat.div_div_eq_div_mul,
          bind, Except.bind, pure, Except.pure], rfl⟩
      obtain ⟨t1, hex, rfl⟩ := hv _ rfl
      refine ⟨_, hex, step1_post hf ht ?_⟩
      rcases hw with (hw | hw) | hw <;> simp [hw, joinValue, VTag.sat, Value.bytes,
        Value.bitPattern]
    · rename_i lo a
      cases hu : unpackTags env mty.width a with
      | none => simp [hu] at hstep
      | some tags =>
        obtain ⟨tl, th⟩ := tags
        simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        obtain ⟨v, x, y, hv, hb, hs, hx, hy, hsx, -⟩ := unpackTags_sound (L := L) (g := g) hu ht
        exact ⟨_, by simp [execMove, hv, hb, hs, hx, hy, setDst,
          bind, Except.bind, pure, Except.pure], step1_post hf ht hsx⟩
    · rename_i hi a
      cases hu : unpackTags env mty.width a with
      | none => simp [hu] at hstep
      | some tags =>
        obtain ⟨tl, th⟩ := tags
        simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        obtain ⟨v, x, y, hv, hb, hs, hx, hy, -, hsy⟩ := unpackTags_sound (L := L) (g := g) hu ht
        exact ⟨_, by simp [execMove, hv, hb, hs, hx, hy, setDst,
          bind, Except.bind, pure, Except.pure], step1_post hf ht hsy⟩
    · simp at hstep
  | misc mi =>
    cases mi <;> simp only [absStepOpExt, reduceCtorEq] at hstep
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    refine ⟨PTX.next t, rfl, rfl, hf, fun r tg hl => ?_, fun _ _ => rfl⟩
    obtain ⟨v, hv, hs⟩ := ht r tg hl
    exact ⟨v, hv, hs⟩
  | _ => simp [absStepOpExt] at hstep

private theorem readEReal_finiteImm {b : Nat} (h : finiteF32Imm b = true) :
    ∃ x : ℝ,
      Assumption.readEReal .f32 (.bits 32 (BitVec.ofNat 64 b)) = some (.ok (x : EReal)) := by
  simp only [finiteF32Imm, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlt, hv⟩ := h
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hv
  simp only [f32Value, FloatFmt.decode, Option.bind_eq_some_iff] at hq
  obtain ⟨y, hy, hnum⟩ := hq
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 b)) = .ok y :=
    classify_bits (fmt := .f32) hlt hy
  cases y with
  | zero s =>
    exact ⟨0, by simp [Assumption.readEReal, Assumption.readEReal.ofDatum, hc, pure,
      Except.pure]⟩
  | fin q =>
    exact ⟨q, by simp [Assumption.readEReal, Assumption.readEReal.ofDatum, hc, pure,
      Except.pure]⟩
  | _ => simp [FVal.num] at hnum

private theorem readERealOpnd_of_hasFloat {env : List (Nat × VTag)} {t : TState} {fmt : FloatFmt}
    {o : Opnd} (h : hasFloat env fmt o = true) (ht : EnvTyped env t) :
    ∃ x : ℝ, Assumption.readERealOpnd t fmt o = some (.ok (x : EReal)) := by
  cases o with
  | reg r =>
    cases hr : env.lookup r with
    | none => simp [hasFloat, hr] at h
    | some tag =>
      obtain ⟨v, hv, hs⟩ := ht r tag hr
      obtain ⟨x, rfl⟩ : (VTag.float fmt).sat v :=
        VTag.sub_sound (by simpa [hasFloat, hr] using h) hs
      exact ⟨x, by simp [Assumption.readERealOpnd, readReg, hv, Assumption.readEReal,
        pure, Except.pure]⟩
  | f32imm b =>
    simp only [hasFloat, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hb⟩ := h
    exact readEReal_finiteImm hb
  | _ => simp [hasFloat] at h

private theorem readFinite_of_hasFloatNonzero {env : List (Nat × VTag)} {t : TState}
    {fmt : FloatFmt} {o : Opnd} (ho : hasFloatNonzero env fmt o = true) (ht : EnvTyped env t) :
    ∃ x, Assumption.readFinite t fmt o = some (.ok x) ∧ x ≠ 0 := by
  cases o with
  | reg r =>
    simp only [hasFloatNonzero, beq_iff_eq] at ho
    obtain ⟨_, hv, x, rfl, hx⟩ := ht r _ ho
    exact ⟨x, by simp [Assumption.readFinite, Assumption.readERealOpnd, readReg, hv,
      Assumption.readEReal, Assumption.bindRead, pure, Except.pure], hx⟩
  | _ => simp [hasFloatNonzero] at ho

private theorem readERealPair_of_hasFloatPair {L : Launch} {g : Nat} {env : List (Nat × VTag)}
    {t : TState} {o : Opnd} (h : hasFloatPair env .f32 o = true) (ht : EnvTyped env t) :
    ∃ x0 x1 : ℝ,
      Assumption.readERealPair L g t o = some (.ok ((x0 : EReal), (x1 : EReal))) := by
  cases o with
  | reg r =>
    simp only [hasFloatPair, beq_iff_eq] at h
    obtain ⟨_, hv, x0, x1, rfl⟩ := ht r (.floatPair .f32) h
    exact ⟨x0, x1, by
      simp [Assumption.readERealPair, readValue, readReg, hv, splitValue, Assumption.readEReal,
        pure, Except.pure]⟩
  | _ => simp [hasFloatPair] at h

private theorem erealValue_coe (fmt : FloatFmt) (x : ℝ) :
    Assumption.erealValue fmt (x : EReal) = .float fmt x := by
  simp [Assumption.erealValue, EReal.coe_ne_top, EReal.coe_ne_bot]

private theorem addEReal_coe (x y : ℝ) :
    Assumption.addEReal (x : EReal) (y : EReal) = some ((x + y : ℝ) : EReal) := by
  simp [Assumption.addEReal, EReal.coe_ne_top, EReal.coe_ne_bot, EReal.coe_add]

private theorem subEReal_coe (x y : ℝ) :
    Assumption.addEReal (x : EReal) (-(y : EReal)) = some ((x - y : ℝ) : EReal) := by
  rw [← EReal.coe_neg, addEReal_coe, sub_eq_add_neg]

private theorem mulEReal_coe (x y : ℝ) :
    Assumption.mulEReal (x : EReal) (y : EReal) = some ((x * y : ℝ) : EReal) := by
  simp [Assumption.mulEReal, EReal.coe_ne_top, EReal.coe_ne_bot, EReal.coe_mul]

private theorem maxEReal_coe (x y : ℝ) :
    max (x : EReal) (y : EReal) = ((max x y : ℝ) : EReal) := by
  simp only [max_def, EReal.coe_le_coe_iff]; split_ifs <;> rfl

private theorem minEReal_coe (x y : ℝ) :
    min (x : EReal) (y : EReal) = ((min x y : ℝ) : EReal) := by
  simp only [min_def, EReal.coe_le_coe_iff]; split_ifs <;> rfl

private theorem erealValue_add_coe (fmt : FloatFmt) (x y : ℝ) :
    Assumption.erealValue fmt ((x : EReal) + y) = .float fmt (x + y) := by
  rw [← EReal.coe_add, erealValue_coe]

private theorem erealValue_sub_coe (fmt : FloatFmt) (x y : ℝ) :
    Assumption.erealValue fmt ((x : EReal) - y) = .float fmt (x - y) := by
  rw [← EReal.coe_sub, erealValue_coe]

private theorem erealValue_mul_coe (fmt : FloatFmt) (x y : ℝ) :
    Assumption.erealValue fmt ((x : EReal) * y) = .float fmt (x * y) := by
  rw [← EReal.coe_mul, erealValue_coe]

private theorem erealValue_fma_coe (fmt : FloatFmt) (x y z : ℝ) :
    Assumption.erealValue fmt (((x : EReal) * y) + z) = .float fmt (x * y + z) := by
  rw [← EReal.coe_mul, ← EReal.coe_add, erealValue_coe]

private theorem erealValue_neg_coe (fmt : FloatFmt) (x : ℝ) :
    Assumption.erealValue fmt (-(x : EReal)) = .float fmt (-x) := by
  rw [← EReal.coe_neg, erealValue_coe]

private theorem ideal_read_of_classify {v : Value} {fmt : FloatFmt} {x : FVal}
    (hc : classify fmt v = .ok x) :
    ∃ r : Option EReal, Assumption.readEReal fmt v = r.map Except.ok := by
  cases v <;> simp only [Assumption.readEReal]
  all_goals
    first
    | split
      · exact ⟨some _, rfl⟩
      · rw [hc]
        cases x <;> first | exact ⟨none, rfl⟩ | exact ⟨some _, rfl⟩
    | rw [hc]
      cases x <;> first | exact ⟨none, rfl⟩ | exact ⟨some _, rfl⟩

private theorem ideal_read_of_hasFloatData {env : List (Nat × VTag)} {t : TState}
    {o : Opnd} (ho : hasFloatData env .f32 o = true) (ht : EnvTyped env t) :
    ∃ r : Option EReal, Assumption.readERealOpnd t .f32 o = r.map Except.ok := by
  cases o with
  | reg r =>
    unfold hasFloatData at ho
    cases hr : env.lookup r with
    | none => simp [hr] at ho
    | some tag =>
      obtain ⟨v, hv, ht⟩ := ht r tag hr
      obtain ⟨x, hx⟩ := classify_floatData (VTag.sub_sound (by simpa [hr] using ho) ht)
      obtain ⟨r', hr'⟩ := ideal_read_of_classify hx
      exact ⟨r', by simp [Assumption.readERealOpnd, readReg, hv, hr', pure, Except.pure]⟩
  | f32imm b =>
    obtain ⟨x, hx⟩ := classify_floatData (fmt := .f32) (v := .bits 32 (BitVec.ofNat 64 b))
      (Or.inl ⟨rfl, rfl⟩)
    exact ideal_read_of_classify hx
  | _ => simp [hasFloatData] at ho

private def IdealTagPost (t : TState) (d : Nat) (tag : VTag) (out : Option (Exec TState)) :
    Prop :=
  out = none ∨ ∃ v, out = some (.ok (PTX.next (setReg t d v))) ∧ tag.sat v

private theorem idealTagPost_bind {env : List (Nat × VTag)} {t : TState}
    {d : Nat} {tag : VTag} {o : Opnd} {k : EReal → Option (Exec TState)}
    (ht : EnvTyped env t) (ho : hasFloatData env .f32 o = true)
    (hk : ∀ x, IdealTagPost t d tag (k x)) :
    IdealTagPost t d tag (Assumption.bindRead (Assumption.readERealOpnd t .f32 o) k) := by
  obtain ⟨r, hr⟩ := ideal_read_of_hasFloatData ho ht
  cases r with
  | none => exact Or.inl (by simp [Assumption.bindRead, hr])
  | some x => simpa [Assumption.bindRead, hr] using hk x

private theorem idealTagPost_ereal {t : TState} {d : Nat} (x : Option EReal) :
    IdealTagPost t d (.floatData .f32)
      (x.map fun y => .ok (PTX.next (setReg t d (Assumption.erealValue .f32 y)))) := by
  cases x with
  | none => exact Or.inl rfl
  | some x =>
    refine Or.inr ⟨_, rfl, ?_⟩
    unfold Assumption.erealValue
    split
    · exact floatData_toValue _ _
    · split
      · exact floatData_toValue _ _
      · exact Or.inl ⟨rfl, rfl⟩

private theorem idealTagPost_float {L : Launch} {g d : Nat} {env : List (Nat × VTag)}
    {t : TState} {f : FloatInstr} {tag : VTag} (ht : EnvTyped env t)
    (hform : (Assumption.FloatForm.ofOp (.float f)).isSome = true)
    (hty : f.ty = ⟨.f32, 1⟩) (hd : f.dsts = [some d])
    (hall : f.srcs.all (hasFloatData env .f32) = true) (htag : coreFloatTag f = some tag) :
    IdealTagPost t d tag (Assumption.execIdealFloat L g t (.float f)) := by
  unfold coreFloatTag at htag
  split at htag
  all_goals try contradiction
  all_goals rename_i hop hargs
  all_goals simp only [hargs, List.all_cons, Bool.and_eq_true, List.all_nil, and_true] at hall
  all_goals try (split at htag; swap; contradiction; rename_i hmod)
  all_goals obtain rfl := (Option.some.inj htag).symm
  all_goals
    simp only [Assumption.execIdealFloat, hop, hty, hd, hargs, pure, Except.pure,
      beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte]
  case h_9.isTrue =>
    rename_i cmp _ _
    cases cmp with
    | ord _ | unord _ =>
      apply idealTagPost_bind ht hall.1
      intro x
      apply idealTagPost_bind ht hall.2
      intro y
      exact Or.inr ⟨_, rfl, ⟨_, rfl⟩⟩
    | num | nan => simp [Assumption.FloatForm.ofOp, hop] at hform
  all_goals
    repeat' (first
      | (apply idealTagPost_bind ht (by
          first
          | exact hall
          | exact hall.1
          | exact hall.2
          | exact hall.2.1
          | exact hall.2.2)
         intro)
      | apply idealTagPost_ereal
      | exact idealTagPost_ereal (some _))


private theorem absStepFloat_ideal_sound {A : List Assumption} {L : Launch} {g : Nat}
    {env env' : List (Nat × VTag)} {f : FloatInstr} {form : Assumption.FloatForm}
    {ws : List Nat} {t : TState}
    (hstep : absStepFloat env f = some (env', ws))
    (hform : Assumption.FloatForm.ofOp (.float f) = some form)
    (hI : Assumption.IdealAt A form L g t)
    (hD : Assumption.execIdealFloat L g t (.float f) = none →
      execLocalA A L g t (.float f) = execLocal L g t (.float f))
    (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocalA A L g t (.float f) = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 ∧ (∀ r, r ∉ ws → t1.regs r = t.regs r) := by
  have hcore := absStepFloat_sound (L := L) (g := g) hstep hf ht
  unfold absStepFloat at hstep
  split at hstep; swap; contradiction
  rename_i d hd
  split at hstep; swap; contradiction
  rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨_, hty⟩, _⟩, _⟩, _⟩, hall⟩ := hc
  cases htag : coreFloatTag f with
  | none => simp [htag] at hstep
  | some tag =>
    simp only [htag, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    rcases idealTagPost_float (L := L) (g := g) ht (by simp [hform]) hty hd hall htag with
      hnone | ⟨v, hex, hval⟩
    · rw [hD hnone]
      exact hcore
    · exact ⟨_, hI _ hform _ hex, step1_post hf ht hval⟩

/-- An extended real that is a real or `-∞`. -/
def ERealNI (x : EReal) : Prop := x = ⊥ ∨ ∃ r : ℝ, x = r

private theorem ereal_ni_ne_top {x : EReal} (h : ERealNI x) : x ≠ ⊤ := by
  rcases h with rfl | ⟨r, rfl⟩
  · exact bot_ne_top
  · exact EReal.coe_ne_top r

private theorem addEReal_ni {x y : EReal} (hx : ERealNI x) (hy : ERealNI y) :
    ∃ z, Assumption.addEReal x y = some z ∧ ERealNI z := by
  refine ⟨x + y, by simp [Assumption.addEReal, ereal_ni_ne_top hx, ereal_ni_ne_top hy], ?_⟩
  rcases hx with rfl | ⟨r, rfl⟩
  · exact Or.inl (EReal.bot_add y)
  · rcases hy with rfl | ⟨s, rfl⟩
    · exact Or.inl (EReal.add_bot _)
    · exact Or.inr ⟨r + s, (EReal.coe_add r s).symm⟩

private theorem max_ni {x y : EReal} (hx : ERealNI x) (hy : ERealNI y) : ERealNI (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

private theorem min_ni {x y : EReal} (hx : ERealNI x) (hy : ERealNI y) : ERealNI (min x y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; exact hx
  · rw [min_eq_right h]; exact hy

private theorem erealValue_ni {x : EReal} (h : ERealNI x) :
    NegInfOrF32 (Assumption.erealValue .f32 x) := by
  rcases h with rfl | ⟨r, rfl⟩
  · left; simp [Assumption.erealValue]; decide
  · exact Or.inr ⟨r, erealValue_coe .f32 r⟩

private theorem readEReal_negInf :
    Assumption.readEReal .f32 (.bits 32 (BitVec.ofNat 64 0xFF800000)) = some (.ok ⊥) := by
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 0xFF800000)) = .ok (.inf true) := by
    simp [classify, Value.bitPattern, Value.bytes, FloatFmt.bytes, FloatFmt.layout,
      Layout.decode, Layout.width, pure, Except.pure]
  simp [Assumption.readEReal, Assumption.readEReal.ofDatum, hc, pure, Except.pure]

private theorem readEReal_negInfOrF32 {v : Value} (h : NegInfOrF32 v) :
    ∃ x, Assumption.readEReal .f32 v = some (.ok x) ∧ ERealNI x := by
  rcases h with rfl | ⟨x, rfl⟩
  · exact ⟨⊥, readEReal_negInf, Or.inl rfl⟩
  · exact ⟨x, by simp [Assumption.readEReal, pure, Except.pure], Or.inr ⟨x, rfl⟩⟩

private theorem readERealOpnd_of_hasFloatOrNegInf {env : List (Nat × VTag)} {t : TState}
    {o : Opnd} (h : hasFloatOrNegInf env o = true) (ht : EnvTyped env t) :
    ∃ x, Assumption.readERealOpnd t .f32 o = some (.ok x) ∧ ERealNI x := by
  cases o with
  | reg r =>
    cases hr : env.lookup r with
    | none => simp [hasFloatOrNegInf, hr] at h
    | some tag =>
      obtain ⟨v, hv, hs⟩ := ht r tag hr
      have hs' : VTag.floatOrNegInf.sat v :=
        VTag.sub_sound (by simpa [hasFloatOrNegInf, hr] using h) hs
      obtain ⟨x, hx, hni⟩ := readEReal_negInfOrF32 hs'
      exact ⟨x, by simp [Assumption.readERealOpnd, readReg, hv, hx, pure, Except.pure], hni⟩
  | f32imm b =>
    simp only [hasFloatOrNegInf, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hb
    · exact ⟨⊥, readEReal_negInf, Or.inl rfl⟩
    · obtain ⟨x, hx⟩ := readEReal_finiteImm hb
      exact ⟨x, hx, Or.inr ⟨x, rfl⟩⟩
  | _ => simp [hasFloatOrNegInf] at h

private theorem readERealPair_of_hasPairNI {L : Launch} {g : Nat} {env : List (Nat × VTag)}
    {t : TState} {o : Opnd} (h : hasFloatPairOrNegInf env o = true) (ht : EnvTyped env t) :
    ∃ x0 x1, Assumption.readERealPair L g t o = some (.ok (x0, x1)) ∧
      ERealNI x0 ∧ ERealNI x1 := by
  cases o with
  | reg r =>
    cases hr : env.lookup r with
    | none => simp [hasFloatPairOrNegInf, hr] at h
    | some tag =>
      obtain ⟨v, hv, hs⟩ := ht r tag hr
      obtain ⟨lo, hi, rfl, hl, hh⟩ : VTag.floatPairOrNegInf.sat v :=
        VTag.sub_sound (by simpa [hasFloatPairOrNegInf, hr] using h) hs
      obtain ⟨x0, hx0, hn0⟩ := readEReal_negInfOrF32 hl
      obtain ⟨x1, hx1, hn1⟩ := readEReal_negInfOrF32 hh
      exact ⟨x0, x1, by simp [Assumption.readERealPair, readValue, readReg, hv, splitValue, hx0,
        hx1, pure, Except.pure], hn0, hn1⟩
  | _ => simp [hasFloatPairOrNegInf] at h

private theorem absStepFloatNegInf_sound {A : List Assumption} {L : Launch} {g : Nat}
    {env env' : List (Nat × VTag)} {f : FloatInstr} {ws : List Nat} {t : TState}
    {ff : Assumption.FloatForm}
    (hstep : absStepFloatNegInf env f = some (env', ws))
    (hff : Assumption.FloatForm.ofOp (.float f) = some ff)
    (hI : Assumption.IdealAt A ff L g t) (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocalA A L g t (.float f) = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 ∧ (∀ r, r ∉ ws → t1.regs r = t.regs r) := by
  have hId := hI (.float f) hff
  rcases f with ⟨fop, ⟨fmt, lanes⟩, _, _, _, _, _, _, _, _, _, _, _, fd, fs⟩
  unfold absStepFloatNegInf at hstep
  dsimp only at hstep
  split at hstep; swap; simp at hstep
  rename_i hfmt; obtain rfl := beq_iff_eq.mp hfmt
  split at hstep
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    obtain ⟨x, hx, hnx⟩ := readERealOpnd_of_hasFloatOrNegInf hc.1 ht
    obtain ⟨y, hy, hny⟩ := readERealOpnd_of_hasFloatOrNegInf hc.2 ht
    obtain ⟨z, hz, hnz⟩ := addEReal_ni hnx hny
    exact ⟨_, hId (pure (PTX.next (setReg t d (Assumption.erealValue .f32 z)))) (by
      simp [Assumption.execIdealFloat, Assumption.bindRead, hx, hy, hz]),
      step1_post hf ht (erealValue_ni hnz)⟩
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    obtain ⟨x, hx, hnx⟩ := readERealOpnd_of_hasFloatOrNegInf hc.1 ht
    obtain ⟨y, hy⟩ := readERealOpnd_of_hasFloat hc.2 ht
    obtain ⟨z, hz, hnz⟩ := addEReal_ni hnx (Or.inr ⟨-y, (EReal.coe_neg y).symm⟩)
    exact ⟨_, hId (pure (PTX.next (setReg t d (Assumption.erealValue .f32 z)))) (by
      simp [Assumption.execIdealFloat, Assumption.bindRead, hx, hy, hz]),
      step1_post hf ht (erealValue_ni hnz)⟩
  · rename_i d a b c; split at hstep; swap; simp at hstep
    rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat hc.1.1 ht
    obtain ⟨y, hy⟩ := readERealOpnd_of_hasFloat hc.1.2 ht
    obtain ⟨z, hz, hnz⟩ := readERealOpnd_of_hasFloatOrNegInf hc.2 ht
    obtain ⟨w, hw, hnw⟩ := addEReal_ni (Or.inr ⟨x * y, rfl⟩) hnz
    have hw' : Assumption.addEReal ((x : EReal) * (y : EReal)) z = some w := by
      rw [← EReal.coe_mul]; exact hw
    exact ⟨_, hId (pure (PTX.next (setReg t d (Assumption.erealValue .f32 w)))) (by
      simp [Assumption.execIdealFloat, Assumption.bindRead, hx, hy, hz, mulEReal_coe, hw']),
      step1_post hf ht (erealValue_ni hnw)⟩
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    obtain ⟨x, hx, hnx⟩ := readERealOpnd_of_hasFloatOrNegInf hc.1 ht
    obtain ⟨y, hy, hny⟩ := readERealOpnd_of_hasFloatOrNegInf hc.2 ht
    exact ⟨_, hId (pure (PTX.next (setReg t d (Assumption.erealValue .f32 (min x y))))) (by
      simp [Assumption.execIdealFloat, Assumption.bindRead, hx, hy]),
      step1_post hf ht (erealValue_ni (min_ni hnx hny))⟩
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    obtain ⟨x, hx, hnx⟩ := readERealOpnd_of_hasFloatOrNegInf hc.1 ht
    obtain ⟨y, hy, hny⟩ := readERealOpnd_of_hasFloatOrNegInf hc.2 ht
    exact ⟨_, hId (pure (PTX.next (setReg t d (Assumption.erealValue .f32 (max x y))))) (by
      simp [Assumption.execIdealFloat, Assumption.bindRead, hx, hy]),
      step1_post hf ht (erealValue_ni (max_ni hnx hny))⟩
  · rename_i d a b c; split at hstep; swap; simp at hstep
    rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    obtain ⟨x, hx, hnx⟩ := readERealOpnd_of_hasFloatOrNegInf hc.1.1 ht
    obtain ⟨y, hy, hny⟩ := readERealOpnd_of_hasFloatOrNegInf hc.1.2 ht
    obtain ⟨z, hz, hnz⟩ := readERealOpnd_of_hasFloatOrNegInf hc.2 ht
    exact ⟨_, hId (pure (PTX.next (setReg t d
        (Assumption.erealValue .f32 (min (min x y) z))))) (by
      simp [Assumption.execIdealFloat, Assumption.bindRead, hx, hy, hz]),
      step1_post hf ht (erealValue_ni (min_ni (min_ni hnx hny) hnz))⟩
  · rename_i d a b c; split at hstep; swap; simp at hstep
    rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    obtain ⟨x, hx, hnx⟩ := readERealOpnd_of_hasFloatOrNegInf hc.1.1 ht
    obtain ⟨y, hy, hny⟩ := readERealOpnd_of_hasFloatOrNegInf hc.1.2 ht
    obtain ⟨z, hz, hnz⟩ := readERealOpnd_of_hasFloatOrNegInf hc.2 ht
    exact ⟨_, hId (pure (PTX.next (setReg t d
        (Assumption.erealValue .f32 (max (max x y) z))))) (by
      simp [Assumption.execIdealFloat, Assumption.bindRead, hx, hy, hz]),
      step1_post hf ht (erealValue_ni (max_ni (max_ni hnx hny) hnz))⟩
  · rename_i c _ d a b; split at hstep; swap; simp at hstep
    rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    obtain ⟨x, hx, -⟩ := readERealOpnd_of_hasFloatOrNegInf hc.1 ht
    obtain ⟨y, hy, -⟩ := readERealOpnd_of_hasFloatOrNegInf hc.2 ht
    exact ⟨_, hId (pure (PTX.next (setReg t d (.pred (Assumption.erealCompare c x y))))) (by
      simp only [Assumption.execIdealFloat, Assumption.bindRead, hx, hy]),
      step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i c _ d a b; split at hstep; swap; simp at hstep
    rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    obtain ⟨x, hx, -⟩ := readERealOpnd_of_hasFloatOrNegInf hc.1 ht
    obtain ⟨y, hy, -⟩ := readERealOpnd_of_hasFloatOrNegInf hc.2 ht
    exact ⟨_, hId (pure (PTX.next (setReg t d (.pred (Assumption.erealCompare c x y))))) (by
      simp only [Assumption.execIdealFloat, Assumption.bindRead, hx, hy]),
      step1_post hf ht ⟨_, rfl⟩⟩
  · rename_i d a b; split at hstep; swap; simp at hstep
    rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    obtain ⟨x0, x1, hx, hx0, hx1⟩ := readERealPair_of_hasPairNI (L := L) (g := g) hc.1 ht
    obtain ⟨y0, y1, hy, hy0, hy1⟩ := readERealPair_of_hasPairNI (L := L) (g := g) hc.2 ht
    obtain ⟨z0, hz0, hn0⟩ := addEReal_ni hx0 hy0
    obtain ⟨z1, hz1, hn1⟩ := addEReal_ni hx1 hy1
    exact ⟨_, hId (pure (PTX.next (setReg t d
      (.pair (Assumption.erealValue .f32 z0) (Assumption.erealValue .f32 z1))))) (by
      simp [Assumption.execIdealFloat, Assumption.bindRead, hx, hy, hz0, hz1]),
      step1_post hf ht ⟨_, _, rfl, erealValue_ni hn0, erealValue_ni hn1⟩⟩
  · rename_i d a b c; split at hstep; swap; simp at hstep
    rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    obtain ⟨x0, x1, hx⟩ := readERealPair_of_hasFloatPair (L := L) (g := g) hc.1.1 ht
    obtain ⟨y0, y1, hy⟩ := readERealPair_of_hasFloatPair (L := L) (g := g) hc.1.2 ht
    obtain ⟨z0, z1, hz, hz0, hz1⟩ := readERealPair_of_hasPairNI (L := L) (g := g) hc.2 ht
    obtain ⟨w0, hw0, hn0⟩ := addEReal_ni (Or.inr ⟨x0 * y0, rfl⟩) hz0
    obtain ⟨w1, hw1, hn1⟩ := addEReal_ni (Or.inr ⟨x1 * y1, rfl⟩) hz1
    have hw0' : Assumption.addEReal ((x0 : EReal) * (y0 : EReal)) z0 = some w0 := by
      rw [← EReal.coe_mul]; exact hw0
    have hw1' : Assumption.addEReal ((x1 : EReal) * (y1 : EReal)) z1 = some w1 := by
      rw [← EReal.coe_mul]; exact hw1
    exact ⟨_, hId (pure (PTX.next (setReg t d
      (.pair (Assumption.erealValue .f32 w0) (Assumption.erealValue .f32 w1))))) (by
      simp [Assumption.execIdealFloat, Assumption.bindRead, hx, hy, hz, mulEReal_coe, hw0',
        hw1']),
      step1_post hf ht ⟨_, _, rfl, erealValue_ni hn0, erealValue_ni hn1⟩⟩
  · simp at hstep

private theorem absStepOpIdealBase_sound {A : List Assumption} {L : Launch} {g : Nat}
    {ideal : List Assumption.FloatForm} {approx : List Assumption.ApproxForm}
    {env env' : List (Nat × VTag)} {ws : List Nat} {op : Op} {t : TState}
    (hstep : absStepOpIdealBase ideal approx env op = some (env', ws))
    (hId : ∀ f ∈ ideal, Assumption.IdealAt A f L g t)
    (hAp : ∀ f ∈ approx, Assumption.ApproxForm.ofOp op = some f →
      ∀ e, Assumption.execApproxExact t op = some e → execLocalA A L g t op = e)
    (hCore : Assumption.FloatForm.ofOp op = none → Assumption.ApproxForm.ofOp op = none →
      execLocalA A L g t op = execLocal L g t op)
    (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocalA A L g t op = .ok t1 ∧
      t1.pc = t.pc + 1 ∧ t1.fault = none ∧ EnvTyped env' t1 ∧
      (∀ r, r ∉ ws → t1.regs r = t.regs r) := by
  unfold absStepOpIdealBase at hstep
  cases hff : Assumption.FloatForm.ofOp op with
  | some ff =>
    simp only [hff] at hstep
    split at hstep; swap; simp at hstep
    rename_i hmem
    have hId_ff := hId ff (List.contains_iff_mem.mp hmem) op hff
    cases op with
    | float f =>
      rcases f with ⟨fop, ⟨fmt, lanes⟩, _, _, _, _, _, _, _, _, _, _, _, fd, fs⟩
      dsimp only at hstep
      split at hstep
      · rename_i d a b; simp only [Bool.and_eq_true] at hstep
        split at hstep; swap; simp at hstep
        rename_i hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat hab.1 ht
        obtain ⟨y, hy⟩ := readERealOpnd_of_hasFloat hab.2 ht
        exact ⟨_, hId_ff (pure (PTX.next (setReg t d (.float fmt (x + y))))) (by
          simp [Assumption.execIdealFloat, Assumption.bindRead, hx, hy,
            addEReal_coe, erealValue_add_coe]), step1_post hf ht ⟨x + y, rfl⟩⟩
      · rename_i d a b; simp only [Bool.and_eq_true] at hstep
        split at hstep; swap; simp at hstep
        rename_i hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat hab.1 ht
        obtain ⟨y, hy⟩ := readERealOpnd_of_hasFloat hab.2 ht
        exact ⟨_, hId_ff (pure (PTX.next (setReg t d (.float fmt (x - y))))) (by
          simp [Assumption.execIdealFloat, Assumption.bindRead, hx, hy,
            subEReal_coe, erealValue_sub_coe]), step1_post hf ht ⟨x - y, rfl⟩⟩
      · rename_i d a b; simp only [Bool.and_eq_true] at hstep
        split at hstep; swap; simp at hstep
        rename_i hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat hab.1 ht
        obtain ⟨y, hy⟩ := readERealOpnd_of_hasFloat hab.2 ht
        exact ⟨_, hId_ff (pure (PTX.next (setReg t d (.float fmt (x * y))))) (by
          simp [Assumption.execIdealFloat, Assumption.bindRead, hx, hy,
            mulEReal_coe, erealValue_mul_coe]), step1_post hf ht ⟨x * y, rfl⟩⟩
      · rename_i d a; split at hstep; swap; simp at hstep
        rename_i ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat ha ht
        exact ⟨_, hId_ff (pure (PTX.next (setReg t d (.float fmt (-x))))) (by
          simp [Assumption.execIdealFloat, Assumption.bindRead, hx,
            erealValue_neg_coe]), step1_post hf ht ⟨-x, rfl⟩⟩
      · rename_i d a b c; simp only [Bool.and_eq_true] at hstep
        split at hstep; swap; simp at hstep
        rename_i habc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat habc.1.1 ht
        obtain ⟨y, hy⟩ := readERealOpnd_of_hasFloat habc.1.2 ht
        obtain ⟨z, hz⟩ := readERealOpnd_of_hasFloat habc.2 ht
        exact ⟨_, hId_ff (pure (PTX.next (setReg t d (.float fmt (x * y + z))))) (by
          simp only [Assumption.execIdealFloat, Assumption.bindRead, hx, hy, hz,
            mulEReal_coe, Option.bind, addEReal_coe, Option.map, erealValue_coe]),
          step1_post hf ht ⟨x * y + z, rfl⟩⟩
      · rename_i d a b; simp only [Bool.and_eq_true] at hstep
        split at hstep; swap; simp at hstep
        rename_i hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat hab.1 ht
        obtain ⟨y, hy⟩ := readERealOpnd_of_hasFloat hab.2 ht
        exact ⟨_, hId_ff (pure (PTX.next (setReg t d (.float fmt (min x y))))) (by
          simp only [Assumption.execIdealFloat, Assumption.bindRead, hx, hy,
            beq_iff_eq, reduceCtorEq, ↓reduceIte, minEReal_coe, erealValue_coe]),
          step1_post hf ht ⟨min x y, rfl⟩⟩
      · rename_i d a b c; simp only [Bool.and_eq_true] at hstep
        split at hstep; swap; simp at hstep
        rename_i habc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat habc.1.1 ht
        obtain ⟨y, hy⟩ := readERealOpnd_of_hasFloat habc.1.2 ht
        obtain ⟨z, hz⟩ := readERealOpnd_of_hasFloat habc.2 ht
        exact ⟨_, hId_ff (pure (PTX.next (setReg t d (.float fmt (min (min x y) z))))) (by
          simp only [Assumption.execIdealFloat, Assumption.bindRead, hx, hy, hz,
            beq_iff_eq, reduceCtorEq, ↓reduceIte, minEReal_coe, erealValue_coe]),
          step1_post hf ht ⟨min (min x y) z, rfl⟩⟩
      · rename_i d a b; simp only [Bool.and_eq_true] at hstep
        split at hstep; swap; simp at hstep
        rename_i hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat hab.1 ht
        obtain ⟨y, hy⟩ := readERealOpnd_of_hasFloat hab.2 ht
        exact ⟨_, hId_ff (pure (PTX.next (setReg t d (.float fmt (max x y))))) (by
          simp only [Assumption.execIdealFloat, Assumption.bindRead, hx, hy,
            beq_self_eq_true, ↓reduceIte, maxEReal_coe, erealValue_coe]),
          step1_post hf ht ⟨max x y, rfl⟩⟩
      · rename_i d a b c; simp only [Bool.and_eq_true] at hstep
        split at hstep; swap; simp at hstep
        rename_i habc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat habc.1.1 ht
        obtain ⟨y, hy⟩ := readERealOpnd_of_hasFloat habc.1.2 ht
        obtain ⟨z, hz⟩ := readERealOpnd_of_hasFloat habc.2 ht
        exact ⟨_, hId_ff (pure (PTX.next (setReg t d (.float fmt (max (max x y) z))))) (by
          simp only [Assumption.execIdealFloat, Assumption.bindRead, hx, hy, hz,
            beq_self_eq_true, ↓reduceIte, maxEReal_coe, erealValue_coe]),
          step1_post hf ht ⟨max (max x y) z, rfl⟩⟩
      · rename_i c _ d a b; simp only [Bool.and_eq_true] at hstep
        split at hstep; swap; simp at hstep
        rename_i hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat hab.1 ht
        obtain ⟨y, hy⟩ := readERealOpnd_of_hasFloat hab.2 ht
        exact ⟨_, hId_ff (pure (PTX.next (setReg t d
          (.pred (Assumption.erealCompare c (x : EReal) (y : EReal)))))) (by
          simp only [Assumption.execIdealFloat, Assumption.bindRead, hx, hy]),
          step1_post hf ht ⟨_, rfl⟩⟩
      · rename_i c _ d a b; simp only [Bool.and_eq_true] at hstep
        split at hstep; swap; simp at hstep
        rename_i hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat hab.1 ht
        obtain ⟨y, hy⟩ := readERealOpnd_of_hasFloat hab.2 ht
        exact ⟨_, hId_ff (pure (PTX.next (setReg t d
          (.pred (Assumption.erealCompare c (x : EReal) (y : EReal)))))) (by
          simp only [Assumption.execIdealFloat, Assumption.bindRead, hx, hy]),
          step1_post hf ht ⟨_, rfl⟩⟩
      · rename_i d a b; simp only [Bool.and_eq_true] at hstep
        split at hstep; swap; simp at hstep
        rename_i hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x0, x1, hx⟩ := readERealPair_of_hasFloatPair (L := L) (g := g) hab.1 ht
        obtain ⟨y0, y1, hy⟩ := readERealPair_of_hasFloatPair (L := L) (g := g) hab.2 ht
        exact ⟨_, hId_ff (pure (PTX.next (setReg t d
          (.pair (.float .f32 (x0 + y0)) (.float .f32 (x1 + y1)))))) (by
          simp [Assumption.execIdealFloat, Assumption.bindRead, hx, hy,
            addEReal_coe, erealValue_add_coe]), step1_post hf ht ⟨x0 + y0, x1 + y1, rfl⟩⟩
      · rename_i d a b; simp only [Bool.and_eq_true] at hstep
        split at hstep; swap; simp at hstep
        rename_i hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x0, x1, hx⟩ := readERealPair_of_hasFloatPair (L := L) (g := g) hab.1 ht
        obtain ⟨y0, y1, hy⟩ := readERealPair_of_hasFloatPair (L := L) (g := g) hab.2 ht
        exact ⟨_, hId_ff (pure (PTX.next (setReg t d
          (.pair (.float .f32 (x0 - y0)) (.float .f32 (x1 - y1)))))) (by
          simp [Assumption.execIdealFloat, Assumption.bindRead, hx, hy,
            subEReal_coe, erealValue_sub_coe]), step1_post hf ht ⟨x0 - y0, x1 - y1, rfl⟩⟩
      · rename_i d a b; simp only [Bool.and_eq_true] at hstep
        split at hstep; swap; simp at hstep
        rename_i hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x0, x1, hx⟩ := readERealPair_of_hasFloatPair (L := L) (g := g) hab.1 ht
        obtain ⟨y0, y1, hy⟩ := readERealPair_of_hasFloatPair (L := L) (g := g) hab.2 ht
        exact ⟨_, hId_ff (pure (PTX.next (setReg t d
          (.pair (.float .f32 (x0 * y0)) (.float .f32 (x1 * y1)))))) (by
          simp [Assumption.execIdealFloat, Assumption.bindRead, hx, hy,
            mulEReal_coe, erealValue_mul_coe]), step1_post hf ht ⟨x0 * y0, x1 * y1, rfl⟩⟩
      · rename_i d a b c; simp only [Bool.and_eq_true] at hstep
        split at hstep; swap; simp at hstep
        rename_i habc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x0, x1, hx⟩ := readERealPair_of_hasFloatPair (L := L) (g := g) habc.1.1 ht
        obtain ⟨y0, y1, hy⟩ := readERealPair_of_hasFloatPair (L := L) (g := g) habc.1.2 ht
        obtain ⟨z0, z1, hz⟩ := readERealPair_of_hasFloatPair (L := L) (g := g) habc.2 ht
        exact ⟨_, hId_ff (pure (PTX.next (setReg t d
          (.pair (.float .f32 (x0 * y0 + z0)) (.float .f32 (x1 * y1 + z1)))))) (by
          simp only [Assumption.execIdealFloat, Assumption.bindRead, hx, hy, hz,
            mulEReal_coe, Option.bind, addEReal_coe, erealValue_coe]),
          step1_post hf ht ⟨x0 * y0 + z0, x1 * y1 + z1, rfl⟩⟩
      · simp at hstep
    | cvt c =>
      dsimp only at hstep
      cases hw : c.widenF16? with
      | some p =>
        rcases p with ⟨d, a⟩
        simp only [hw] at hstep
        split at hstep; swap; simp at hstep
        rename_i ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat ha ht
        have he : Assumption.execIdealFloat L g t (.cvt c) =
            some (pure (PTX.next (setReg t d (.float .f32 x)))) := by
          simp [Assumption.execIdealFloat, hw, Assumption.bindRead, hx, erealValue_coe]
        exact ⟨_, hId_ff _ he, step1_post hf ht ⟨x, rfl⟩⟩
      | none =>
        cases hp : c.packF16? with
        | none => simp [hw, hp] at hstep
        | some p =>
          rcases p with ⟨d, a, b⟩
          simp only [hw, hp, Bool.and_eq_true] at hstep
          split at hstep; swap; simp at hstep
          rename_i hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
          obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat hab.1 ht
          obtain ⟨y, hy⟩ := readERealOpnd_of_hasFloat hab.2 ht
          have he : Assumption.execIdealFloat L g t (.cvt c) =
              some (pure (PTX.next (setReg t d (.pair (.float .f16 y) (.float .f16 x))))) := by
            simp [Assumption.execIdealFloat, hw, hp, Assumption.bindRead, hx, hy, erealValue_coe]
          exact ⟨_, hId_ff _ he, step1_post hf ht ⟨y, x, rfl⟩⟩
    | _ => simp at hstep
  | none =>
    simp only [hff] at hstep
    cases haf : Assumption.ApproxForm.ofOp op with
    | some af =>
      simp only [haf] at hstep
      split at hstep; swap; simp at hstep
      rename_i hmem
      have hAp_af := hAp af (List.contains_iff_mem.mp hmem) haf
      cases op with
      | float f =>
        rcases f with ⟨fop, fty, _, _, _, _, _, _, _, _, _, _, _, fd, fs⟩
        dsimp only at hstep
        split at hstep
        · rename_i d a
          split at hstep; swap; simp at hstep
          rename_i ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
          obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat ha ht
          exact ⟨_, hAp_af (pure (PTX.next (setReg t d (.float fty.fmt (Real.rpow 2 x))))) (by
            simp [Assumption.execApproxExact, Assumption.readFinite, Assumption.bindRead, hx,
              EReal.coe_ne_top, EReal.coe_ne_bot, pure, Except.pure]),
            step1_post hf ht ⟨_, rfl⟩⟩
        · rename_i d a
          split at hstep; swap; simp at hstep
          rename_i ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
          obtain ⟨x, hx, hn⟩ := readFinite_of_hasFloatNonzero ha ht
          exact ⟨_, hAp_af (pure (PTX.next (setReg t d (.float fty.fmt (1 / x))))) (by
            simp [Assumption.execApproxExact, Assumption.bindRead, hx, hn, pure, Except.pure]),
            step1_post hf ht ⟨_, rfl⟩⟩
        · simp at hstep
      | _ => simp at hstep
    | none =>
      simp only [haf] at hstep
      rw [hCore hff haf]
      cases he : absStepOpExt env op with
      | some r =>
        simp only [he, Option.some_or, Option.some.injEq] at hstep
        subst hstep
        exact absStepOpExt_sound he hf ht
      | none =>
        simp only [he, Option.none_or] at hstep
        exact absStepOp_sound hstep hf ht

private theorem absStepApproxExtra_sound {A : List Assumption} {L : Launch} {g : Nat}
    {env env' : List (Nat × VTag)} {f : FloatInstr} {ws : List Nat} {t : TState}
    (hstep : absStepApproxExtra env f = some (env', ws))
    (hAp : ∀ e, Assumption.execApproxExact t (.float f) = some e →
      execLocalA A L g t (.float f) = e)
    (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocalA A L g t (.float f) = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 ∧ (∀ r, r ∉ ws → t1.regs r = t.regs r) := by
  rcases f with ⟨fop, fty, _, _, _, _, _, _, _, _, _, _, _, fd, fs⟩
  unfold absStepApproxExtra at hstep
  dsimp only at hstep
  split at hstep
  · rename_i d a b
    split at hstep; swap; simp at hstep
    rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    obtain ⟨x, hx⟩ := readERealOpnd_of_hasFloat hc.1 ht
    obtain ⟨y, hy, hn⟩ := readFinite_of_hasFloatNonzero hc.2 ht
    have hxF : Assumption.readFinite t fty.fmt a = some (.ok x) := by
      simp [Assumption.readFinite, Assumption.bindRead, hx, EReal.coe_ne_top, EReal.coe_ne_bot,
        pure, Except.pure]
    exact ⟨_, hAp (pure (PTX.next (setReg t d (.float fty.fmt (x / y))))) (by
      simp [Assumption.execApproxExact, Assumption.bindRead, hxF, hy, hn, pure, Except.pure]),
      step1_post hf ht ⟨_, rfl⟩⟩
  · simp at hstep

private theorem absStepOpIdealExact_sound {A : List Assumption} {L : Launch} {g : Nat}
    {ideal : List Assumption.FloatForm} {approx : List Assumption.ApproxForm}
    {env env' : List (Nat × VTag)} {ws : List Nat} {op : Op} {t : TState}
    (hstep : absStepOpIdealExact ideal approx env op = some (env', ws))
    (hId : ∀ f ∈ ideal, Assumption.IdealAt A f L g t)
    (hAp : ∀ f ∈ approx, Assumption.ApproxForm.ofOp op = some f →
      ∀ e, Assumption.execApproxExact t op = some e → execLocalA A L g t op = e)
    (hCore : Assumption.FloatForm.ofOp op = none → Assumption.ApproxForm.ofOp op = none →
      execLocalA A L g t op = execLocal L g t op)
    (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocalA A L g t op = .ok t1 ∧
      t1.pc = t.pc + 1 ∧ t1.fault = none ∧ EnvTyped env' t1 ∧
      (∀ r, r ∉ ws → t1.regs r = t.regs r) := by
  unfold absStepOpIdealExact at hstep
  cases hb : absStepOpIdealBase ideal approx env op with
  | some r =>
    simp only [hb, Option.some.injEq] at hstep
    subst hstep
    exact absStepOpIdealBase_sound hb hId hAp hCore hf ht
  | none =>
    simp only [hb] at hstep
    cases op with
    | float f =>
      cases hff : Assumption.FloatForm.ofOp (.float f) with
      | some ff =>
        simp only [hff] at hstep
        split at hstep; swap; simp at hstep
        rename_i hmem
        exact absStepFloatNegInf_sound hstep hff (hId ff (List.contains_iff_mem.mp hmem)) hf ht
      | none =>
        cases haf : Assumption.ApproxForm.ofOp (.float f) with
        | some af =>
          simp only [hff, haf] at hstep
          split at hstep; swap; simp at hstep
          rename_i hmem
          exact absStepApproxExtra_sound hstep (hAp af (List.contains_iff_mem.mp hmem) haf) hf ht
        | none => simp [hff, haf] at hstep
    | _ => simp at hstep

private theorem readPackedF32 {L : Launch} {g : Nat} {t : TState}
    {env : List (Nat × VTag)} {o : Opnd}
    (ht : EnvTyped env t) (ho : hasPackedF32 env o = true) :
    ∃ v, readValue L g t 64 o = .ok v ∧
      FloatDatum .f32 (splitValue 64 v).1 ∧ FloatDatum .f32 (splitValue 64 v).2 := by
  cases o with
  | reg r =>
    simp only [hasPackedF32, Bool.or_eq_true, beq_iff_eq] at ho
    rcases ho with ((hp | hb) | hd) | hn
    · obtain ⟨_, hr, x, y, rfl⟩ := ht r _ hp
      exact ⟨.pair (.float .f32 x) (.float .f32 y),
        by simp [readValue, readReg, hr, pure, Except.pure],
        Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨_, hr, x, rfl⟩ := ht r _ hb
      exact ⟨.bits 64 x, by simp [readValue, readReg, hr, pure, Except.pure],
        Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨_, hr, lo, hi, rfl, hl, hh⟩ := ht r _ hd
      exact ⟨.pair lo hi, by simp [readValue, readReg, hr, pure, Except.pure], hl, hh⟩
    · obtain ⟨_, hr, lo, hi, rfl, hl, hh⟩ := ht r _ hn
      exact ⟨.pair lo hi, by simp [readValue, readReg, hr, pure, Except.pure],
        Or.inl (negInfOrF32_bytes hl), Or.inl (negInfOrF32_bytes hh)⟩
  | _ => simp [hasPackedF32] at ho

private theorem readERealPair_of_packed {L : Launch} {g : Nat} {t : TState}
    {o : Opnd} {v : Value} {x y : FVal} (hv : readValue L g t 64 o = .ok v)
    (hx : classify .f32 (splitValue 64 v).1 = .ok x)
    (hy : classify .f32 (splitValue 64 v).2 = .ok y) :
    ∃ r : Option (EReal × EReal), Assumption.readERealPair L g t o = r.map Except.ok := by
  obtain ⟨rx, hrx⟩ := ideal_read_of_classify hx
  obtain ⟨ry, hry⟩ := ideal_read_of_classify hy
  refine ⟨rx.bind (fun x => ry.map (x, ·)), ?_⟩
  cases rx <;> cases ry <;> simp [Assumption.readERealPair, hv, hrx, hry, pure, Except.pure]

private theorem erealValue_floatDatum (x : EReal) :
    FloatDatum .f32 (Assumption.erealValue .f32 x) := by
  unfold Assumption.erealValue
  split
  · exact floatData_toValue _ _
  · split
    · exact floatData_toValue _ _
    · exact Or.inl ⟨rfl, rfl⟩

private theorem packedFma_core {L : Launch} {g d : Nat} {t : TState} {a b c : Opnd}
    {va vb vc : Value} {x0 x1 y0 y1 z0 z1 : FVal}
    (ha : readValue L g t 64 a = .ok va) (hb : readValue L g t 64 b = .ok vb)
    (hc : readValue L g t 64 c = .ok vc)
    (ha0 : classify .f32 (splitValue 64 va).1 = .ok x0)
    (ha1 : classify .f32 (splitValue 64 va).2 = .ok x1)
    (hb0 : classify .f32 (splitValue 64 vb).1 = .ok y0)
    (hb1 : classify .f32 (splitValue 64 vb).2 = .ok y1)
    (hc0 : classify .f32 (splitValue 64 vc).1 = .ok z0)
    (hc1 : classify .f32 (splitValue 64 vc).2 = .ok z1) :
    ∃ v, execLocal L g t (.float (packedFma d a b c)) = .ok (PTX.next (setReg t d v)) ∧
      (VTag.floatDataPair).sat v := by
  obtain ⟨r0, h0⟩ := roundVal_f32_total .rn ((x0.mul y0).add .rn z0)
  obtain ⟨r1, h1⟩ := roundVal_f32_total .rn ((x1.mul y1).add .rn z1)
  refine ⟨.pair (r0.toValue .f32) (r1.toValue .f32), ?_,
    _, _, rfl, floatData_toValue _ _, floatData_toValue _ _⟩
  rw [show execLocal L g t (.float (packedFma d a b c)) = execFloat L g t (packedFma d a b c) from
    rfl]
  have lane (x y z r : FVal)
      (hr : FloatFmt.f32.layout.roundVal .rn false ((x.mul y).add .rn z) = some r) :
      (packedFma d a b c).lane [x, y, z] = some (.val r) := by
    have hRule : (packedFma d a b c).rule = some .threadFloat := rfl
    rw [FloatInstr.lane, hRule]
    simp [packedFma, FloatInstr.ieee, FloatInstr.arith,
      FloatInstr.flushIn, FloatRound.mode, hr, guard]
  have hl0 := lane _ _ _ _ h0
  have hl1 := lane _ _ _ _ h1
  unfold packedFma at hl0 hl1
  simp only [execFloat, packedFma, boolCombine, FloatFmt.bytes, floatLane,
    ha, hb, hc, ha0, ha1, hb0, hb1, hc0, hc1, hl0, hl1, List.map, List.zip, List.zipWith,
    List.length_cons, List.length_nil, List.isEmpty_nil, List.mapM_cons, List.mapM_nil,
    List.range_succ, List.range_zero, List.nil_append, List.cons_append, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceEqDiff, bind, Except.bind, pure, Except.pure, ↓reduceIte]

private theorem absStepPackedFma_sound {A : List Assumption} {L : Launch} {g : Nat}
    {env env' : List (Nat × VTag)} {f : FloatInstr} {ws : List Nat} {t : TState}
    (hstep : absStepPackedFma env f = some (env', ws))
    (hI : Assumption.IdealAt A .fmaRnF32x2 L g t)
    (hD : Assumption.execIdealFloat L g t (.float f) = none →
      execLocalA A L g t (.float f) = execLocal L g t (.float f))
    (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocalA A L g t (.float f) = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 ∧ (∀ r, r ∉ ws → t1.regs r = t.regs r) := by
  unfold absStepPackedFma at hstep
  split at hstep; swap; contradiction
  rename_i d _
  split at hstep; swap; contradiction
  rename_i a b c _
  split at hstep; swap; contradiction
  rename_i h
  obtain ⟨⟨⟨he, ha⟩, hb⟩, hc⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
  subst f
  obtain ⟨va, hva, ha0, ha1⟩ := readPackedF32 (L := L) (g := g) ht ha
  obtain ⟨vb, hvb, hb0, hb1⟩ := readPackedF32 (L := L) (g := g) ht hb
  obtain ⟨vc, hvc, hc0, hc1⟩ := readPackedF32 (L := L) (g := g) ht hc
  obtain ⟨x0, hx0⟩ := classify_floatData ha0
  obtain ⟨x1, hx1⟩ := classify_floatData ha1
  obtain ⟨y0, hy0⟩ := classify_floatData hb0
  obtain ⟨y1, hy1⟩ := classify_floatData hb1
  obtain ⟨z0, hz0⟩ := classify_floatData hc0
  obtain ⟨z1, hz1⟩ := classify_floatData hc1
  obtain ⟨x, hx⟩ := readERealPair_of_packed hva hx0 hx1
  obtain ⟨y, hy⟩ := readERealPair_of_packed hvb hy0 hy1
  obtain ⟨z, hz⟩ := readERealPair_of_packed hvc hz0 hz1
  have post : IdealTagPost t d .floatDataPair
      (Assumption.execIdealFloat L g t (.float (packedFma d a b c))) := by
    cases x <;> cases y <;> cases z
    all_goals
      simp only [Assumption.execIdealFloat, packedFma, hx, hy, hz, Option.map, Assumption.bindRead,
        pure, Except.pure]
      first
      | exact Or.inl rfl
      | (split <;> first
          | exact Or.inl rfl
          | exact Or.inr ⟨_, rfl, _, _, rfl, erealValue_floatDatum _, erealValue_floatDatum _⟩)
  rcases post with hn | ⟨v, hv, hval⟩
  · obtain ⟨v, hv, hval⟩ := packedFma_core (d := d) hva hvb hvc hx0 hx1 hy0 hy1 hz0 hz1
    exact ⟨_, (hD hn).trans hv, step1_post hf ht hval⟩
  · exact ⟨_, hI _ rfl _ hv, step1_post hf ht hval⟩

private theorem packedAdd_core {L : Launch} {g d : Nat} {t : TState} {a b : Opnd}
    {va vb : Value} {x0 x1 y0 y1 : FVal}
    (ha : readValue L g t 64 a = .ok va) (hb : readValue L g t 64 b = .ok vb)
    (ha0 : classify .f32 (splitValue 64 va).1 = .ok x0)
    (ha1 : classify .f32 (splitValue 64 va).2 = .ok x1)
    (hb0 : classify .f32 (splitValue 64 vb).1 = .ok y0)
    (hb1 : classify .f32 (splitValue 64 vb).2 = .ok y1) :
    ∃ v, execLocal L g t (.float (packedAdd d a b)) = .ok (PTX.next (setReg t d v)) ∧
      (VTag.floatDataPair).sat v := by
  obtain ⟨r0, h0⟩ := roundVal_f32_total .rn (x0.add .rn y0)
  obtain ⟨r1, h1⟩ := roundVal_f32_total .rn (x1.add .rn y1)
  refine ⟨.pair (r0.toValue .f32) (r1.toValue .f32), ?_,
    _, _, rfl, floatData_toValue _ _, floatData_toValue _ _⟩
  rw [show execLocal L g t (.float (packedAdd d a b)) = execFloat L g t (packedAdd d a b) from
    rfl]
  have lane (x y r : FVal)
      (hr : FloatFmt.f32.layout.roundVal .rn false (x.add .rn y) = some r) :
      (packedAdd d a b).lane [x, y] = some (.val r) := by
    have hRule : (packedAdd d a b).rule = some .threadFloat := rfl
    rw [FloatInstr.lane, hRule]
    simp [packedAdd, FloatInstr.ieee, FloatInstr.arith,
      FloatInstr.flushIn, FloatRound.mode, hr, guard]
  have hl0 := lane _ _ _ h0
  have hl1 := lane _ _ _ h1
  unfold packedAdd at hl0 hl1
  simp only [execFloat, packedAdd, boolCombine, FloatFmt.bytes, floatLane,
    ha, hb, ha0, ha1, hb0, hb1, hl0, hl1, List.map, List.zip, List.zipWith,
    List.length_cons, List.length_nil, List.isEmpty_nil, List.mapM_cons, List.mapM_nil,
    List.range_succ, List.range_zero, List.nil_append, List.cons_append, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceEqDiff, bind, Except.bind, pure, Except.pure, ↓reduceIte]

private theorem absStepPackedAdd_sound {A : List Assumption} {L : Launch} {g : Nat}
    {env env' : List (Nat × VTag)} {f : FloatInstr} {ws : List Nat} {t : TState}
    (hstep : absStepPackedAdd env f = some (env', ws))
    (hI : Assumption.IdealAt A .addRnF32x2 L g t)
    (hD : Assumption.execIdealFloat L g t (.float f) = none →
      execLocalA A L g t (.float f) = execLocal L g t (.float f))
    (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocalA A L g t (.float f) = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 ∧ (∀ r, r ∉ ws → t1.regs r = t.regs r) := by
  unfold absStepPackedAdd at hstep
  split at hstep; swap; contradiction
  rename_i d _
  split at hstep; swap; contradiction
  rename_i a b _
  split at hstep; swap; contradiction
  rename_i h
  obtain ⟨⟨he, ha⟩, hb⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
  subst f
  obtain ⟨va, hva, ha0, ha1⟩ := readPackedF32 (L := L) (g := g) ht ha
  obtain ⟨vb, hvb, hb0, hb1⟩ := readPackedF32 (L := L) (g := g) ht hb
  obtain ⟨x0, hx0⟩ := classify_floatData ha0
  obtain ⟨x1, hx1⟩ := classify_floatData ha1
  obtain ⟨y0, hy0⟩ := classify_floatData hb0
  obtain ⟨y1, hy1⟩ := classify_floatData hb1
  obtain ⟨x, hx⟩ := readERealPair_of_packed hva hx0 hx1
  obtain ⟨y, hy⟩ := readERealPair_of_packed hvb hy0 hy1
  have post : IdealTagPost t d .floatDataPair
      (Assumption.execIdealFloat L g t (.float (packedAdd d a b))) := by
    cases x <;> cases y
    all_goals
      simp only [Assumption.execIdealFloat, packedAdd, hx, hy, Option.map, Assumption.bindRead,
        pure, Except.pure]
      first
      | exact Or.inl rfl
      | (split <;> first
          | exact Or.inl rfl
          | exact Or.inr ⟨_, rfl, _, _, rfl, erealValue_floatDatum _, erealValue_floatDatum _⟩)
  rcases post with hn | ⟨v, hv, hval⟩
  · obtain ⟨v, hv, hval⟩ := packedAdd_core (d := d) hva hvb hx0 hx1 hy0 hy1
    exact ⟨_, (hD hn).trans hv, step1_post hf ht hval⟩
  · exact ⟨_, hI _ rfl _ hv, step1_post hf ht hval⟩

private theorem packedMul_core {L : Launch} {g d : Nat} {t : TState} {a b : Opnd}
    {va vb : Value} {x0 x1 y0 y1 : FVal}
    (ha : readValue L g t 64 a = .ok va) (hb : readValue L g t 64 b = .ok vb)
    (ha0 : classify .f32 (splitValue 64 va).1 = .ok x0)
    (ha1 : classify .f32 (splitValue 64 va).2 = .ok x1)
    (hb0 : classify .f32 (splitValue 64 vb).1 = .ok y0)
    (hb1 : classify .f32 (splitValue 64 vb).2 = .ok y1) :
    ∃ v, execLocal L g t (.float (packedMul d a b)) = .ok (PTX.next (setReg t d v)) ∧
      (VTag.floatDataPair).sat v := by
  obtain ⟨r0, h0⟩ := roundVal_f32_total .rn (x0.mul y0)
  obtain ⟨r1, h1⟩ := roundVal_f32_total .rn (x1.mul y1)
  refine ⟨.pair (r0.toValue .f32) (r1.toValue .f32), ?_,
    _, _, rfl, floatData_toValue _ _, floatData_toValue _ _⟩
  rw [show execLocal L g t (.float (packedMul d a b)) = execFloat L g t (packedMul d a b) from
    rfl]
  have lane (x y r : FVal)
      (hr : FloatFmt.f32.layout.roundVal .rn false (x.mul y) = some r) :
      (packedMul d a b).lane [x, y] = some (.val r) := by
    have hRule : (packedMul d a b).rule = some .threadFloat := rfl
    rw [FloatInstr.lane, hRule]
    simp [packedMul, FloatInstr.ieee, FloatInstr.arith,
      FloatInstr.flushIn, FloatRound.mode, hr, guard]
  have hl0 := lane _ _ _ h0
  have hl1 := lane _ _ _ h1
  unfold packedMul at hl0 hl1
  simp only [execFloat, packedMul, boolCombine, FloatFmt.bytes, floatLane,
    ha, hb, ha0, ha1, hb0, hb1, hl0, hl1, List.map, List.zip, List.zipWith,
    List.length_cons, List.length_nil, List.isEmpty_nil, List.mapM_cons, List.mapM_nil,
    List.range_succ, List.range_zero, List.nil_append, List.cons_append, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceEqDiff, bind, Except.bind, pure, Except.pure, ↓reduceIte]

private theorem absStepPackedMul_sound {A : List Assumption} {L : Launch} {g : Nat}
    {env env' : List (Nat × VTag)} {f : FloatInstr} {ws : List Nat} {t : TState}
    (hstep : absStepPackedMul env f = some (env', ws))
    (hI : Assumption.IdealAt A .mulF32x2 L g t)
    (hD : Assumption.execIdealFloat L g t (.float f) = none →
      execLocalA A L g t (.float f) = execLocal L g t (.float f))
    (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocalA A L g t (.float f) = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 ∧ (∀ r, r ∉ ws → t1.regs r = t.regs r) := by
  unfold absStepPackedMul at hstep
  split at hstep; swap; contradiction
  rename_i d _
  split at hstep; swap; contradiction
  rename_i a b _
  split at hstep; swap; contradiction
  rename_i h
  obtain ⟨⟨he, ha⟩, hb⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
  subst f
  obtain ⟨va, hva, ha0, ha1⟩ := readPackedF32 (L := L) (g := g) ht ha
  obtain ⟨vb, hvb, hb0, hb1⟩ := readPackedF32 (L := L) (g := g) ht hb
  obtain ⟨x0, hx0⟩ := classify_floatData ha0
  obtain ⟨x1, hx1⟩ := classify_floatData ha1
  obtain ⟨y0, hy0⟩ := classify_floatData hb0
  obtain ⟨y1, hy1⟩ := classify_floatData hb1
  obtain ⟨x, hx⟩ := readERealPair_of_packed hva hx0 hx1
  obtain ⟨y, hy⟩ := readERealPair_of_packed hvb hy0 hy1
  have post : IdealTagPost t d .floatDataPair
      (Assumption.execIdealFloat L g t (.float (packedMul d a b))) := by
    cases x <;> cases y
    all_goals
      simp only [Assumption.execIdealFloat, packedMul, hx, hy, Option.map, Assumption.bindRead,
        pure, Except.pure]
      first
      | exact Or.inl rfl
      | (split <;> first
          | exact Or.inl rfl
          | exact Or.inr ⟨_, rfl, _, _, rfl, erealValue_floatDatum _, erealValue_floatDatum _⟩)
  rcases post with hn | ⟨v, hv, hval⟩
  · obtain ⟨v, hv, hval⟩ := packedMul_core (d := d) hva hvb hx0 hx1 hy0 hy1
    exact ⟨_, (hD hn).trans hv, step1_post hf ht hval⟩
  · exact ⟨_, hI _ rfl _ hv, step1_post hf ht hval⟩

private theorem absStepOpIdeal_sound {A : List Assumption} {L : Launch} {g : Nat}
    {ideal decline : List Assumption.FloatForm} {approx : List Assumption.ApproxForm}
    {env env' : List (Nat × VTag)} {op : Op} {ws : List Nat} {t : TState}
    (hstep : absStepOpIdealWith ideal approx env op decline = some (env', ws))
    (hId : ∀ f ∈ ideal, Assumption.IdealAt A f L g t)
    (hAp : ∀ f ∈ approx, Assumption.ApproxForm.ofOp op = some f →
      ∀ e, Assumption.execApproxExact t op = some e → execLocalA A L g t op = e)
    (hDecline : ∀ f ∈ decline, Assumption.FloatForm.ofOp op = some f →
      Assumption.execIdealFloat L g t op = none → execLocalA A L g t op = execLocal L g t op)
    (hCore : Assumption.FloatForm.ofOp op = none → Assumption.ApproxForm.ofOp op = none →
      execLocalA A L g t op = execLocal L g t op)
    (hf : t.fault = none) (ht : EnvTyped env t) :
    ∃ t1, execLocalA A L g t op = .ok t1 ∧ t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      EnvTyped env' t1 ∧ (∀ r, r ∉ ws → t1.regs r = t.regs r) := by
  unfold absStepOpIdealWith at hstep
  split at hstep
  · rename_i result hresult
    cases hstep
    exact absStepOpIdealExact_sound hresult hId hAp hCore hf ht
  · split at hstep; swap; contradiction
    rename_i f form hform
    split at hstep; swap; contradiction
    rename_i hmem
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hmem
    split at hstep
    · rename_i he
      obtain rfl := beq_iff_eq.mp he
      exact absStepPackedFma_sound hstep (hId _ hmem.1) (hDecline _ hmem.2 hform) hf ht
    · split at hstep
      · rename_i he
        obtain rfl := beq_iff_eq.mp he
        exact absStepPackedAdd_sound hstep (hId _ hmem.1) (hDecline _ hmem.2 hform) hf ht
      · split at hstep
        · rename_i he
          obtain rfl := beq_iff_eq.mp he
          exact absStepPackedMul_sound hstep (hId _ hmem.1) (hDecline _ hmem.2 hform) hf ht
        · exact absStepFloat_ideal_sound hstep hform (hId _ hmem.1) (hDecline _ hmem.2 hform)
            hf ht

private theorem lookup_filter_writes (r : Nat) (ws : List Nat)
    (env : List (Nat × VTag)) :
    (env.filter fun (key, _) => !ws.contains key).lookup r =
      if ws.contains r then none else env.lookup r := by
  induction env with
  | nil => simp
  | cons entry env ih =>
    obtain ⟨key, tag⟩ := entry
    by_cases he : r = key
    · subst key
      cases hw : ws.contains r
      · simp only [List.filter_cons, hw, Bool.not_false, ↓reduceIte, List.lookup_cons,
          beq_self_eq_true, Bool.false_eq_true]
      · simp only [List.filter_cons, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]
    · have hne : (r == key) = false := beq_eq_false_iff_ne.mpr he
      cases hw : ws.contains key
      · simp only [List.filter_cons, hw, Bool.not_false, ↓reduceIte, List.lookup_cons, hne, ih]
      · simp only [List.filter_cons, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.lookup_cons, hne, ih]

/-- The assumption dispatch laws needed at one ordinary instruction. A registered transfer
supplies its own dispatch proof. -/
structure TypedOpRules (A : List Assumption) (L : Launch) (g : Nat) (s : TState)
    (op : Op) (ideal decline : List Assumption.FloatForm) (approx : List Assumption.ApproxForm) :
    Prop where
  idealAt : ∀ f ∈ ideal, Assumption.IdealAt A f L g s
  approxAt : ∀ f ∈ approx, Assumption.ApproxForm.ofOp op = some f →
    ∀ e, Assumption.execApproxExact s op = some e → execLocalA A L g s op = e
  declineAt : ∀ f ∈ decline, Assumption.FloatForm.ofOp op = some f →
    Assumption.execIdealFloat L g s op = none → execLocalA A L g s op = execLocal L g s op
  core : Assumption.FloatForm.ofOp op = none → Assumption.ApproxForm.ofOp op = none →
    execLocalA A L g s op = execLocal L g s op

theorem runPath_typedIdealGo_rules_sound {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {ideal decline : List Assumption.FloatForm} {approx : List Assumption.ApproxForm}
    {rules : List (Nat × TypedLocalRule)} {siteInv : TState → Prop}
    {writes : List Nat} {envOut : List (Nat × VTag)} :
    ∀ {pc : Nat} {env : List (Nat × VTag)} {path : List (Nat × Instr)} {t : TState},
      checkCodeTable K path →
      checkTypedIdealGoWith ideal approx pc env writes path envOut rules decline = true →
      (∀ p ins rule, (p, ins) ∈ path → rules.lookup p = some rule →
        rule.Sound A L g p ins siteInv) →
      (∀ p ins, (p, ins) ∈ path → rules.lookup p = none →
        ∀ s, s.pc = p → TypedOpRules A L g s ins.op ideal decline approx) →
      (∀ n u, n < path.length → PTX.V5.Core.run K A L g n t = some u → siteInv u) →
      t.pc = pc → t.fault = none → EnvTyped env t →
      ∃ t', PTX.V5.Core.run K A L g path.length t = some t' ∧
        t'.pc = pc + typedPathSpan rules path ∧ t'.fault = none ∧ EnvTyped envOut t' ∧
        (∀ r, r ∉ writes → t'.regs r = t.regs r)
  | pc, env, [], t, _, hchk, _, _, _, hpc, hf, ht =>
    ⟨t, rfl, by simpa [typedPathSpan] using hpc, hf, envEntails_sound hchk ht, fun _ _ => rfl⟩
  | pc, env, (p, ins) :: rest, t, htbl, hchk, hRules, hOps, hReach, hpc, hf, ht => by
    have hhead : K.code[p]? = some ins := codeTable_getElem? htbl (by simp)
    have hrest : checkCodeTable K rest := by
      simp only [checkCodeTable, List.map_cons, List.cons.injEq] at htbl; exact htbl.2
    unfold checkTypedIdealGoWith at hchk; split at hchk; swap; simp at hchk
    rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨⟨rfl, hgd⟩, hloc⟩ := hcond
    have hOps' : ∀ p' ins', (p', ins') ∈ rest → rules.lookup p' = none →
        ∀ s, s.pc = p' → TypedOpRules A L g s ins'.op ideal decline approx :=
      fun p' ins' hm => hOps p' ins' (List.mem_cons_of_mem _ hm)
    have hRules' : ∀ p' ins' rule, (p', ins') ∈ rest →
        rules.lookup p' = some rule → rule.Sound A L g p' ins' siteInv :=
      fun p' ins' rule hm => hRules p' ins' rule (List.mem_cons_of_mem _ hm)
    cases hrule : rules.lookup p with
    | some rule =>
      simp only [hrule, Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨⟨_, hskip⟩, hneeds⟩, hws⟩, htail⟩ := hchk
      obtain ⟨t1, hex, hp1, hf1, hout, frame⟩ :=
        hRules p ins rule (by simp) hrule t hpc hf (hReach 0 t (by simp) rfl)
          (envEntails_sound hneeds ht)
      have htags : EnvTyped (rule.after env) t1 := by
        intro r tag hl
        simp only [TypedLocalRule.after, List.lookup_append, lookup_filter_writes] at hl
        cases hr : rule.outputs.lookup r with
        | some src => exact hout r tag (by simpa [hr] using hl)
        | none =>
          cases hw : rule.writes.contains r with
          | true => simp only [hr, hw, ↓reduceIte, Option.or_none, reduceCtorEq] at hl
          | false =>
            have hnot : r ∉ rule.writes := fun hm =>
              Bool.false_ne_true (hw.symm.trans (List.contains_iff_mem.mpr hm))
            rw [frame r hnot]
            exact ht r tag (by simpa only [hr, hw, Bool.false_eq_true, ↓reduceIte,
              Option.none_or] using hl)
      obtain ⟨u, htau, hpu, hfu, htu, hfru⟩ :=
        guarded_tau (hpc.symm ▸ hhead) hf hgd hloc ht hex hp1 hf1 htags frame (by
          intro hsome
          cases hgd' : ins.guard with
          | none => simp [hgd'] at hsome
          | some _ =>
            have hlen : rule.length = 1 := by simpa [hgd'] using hskip
            simp [hpc, hlen])
      change PTX.V5.Core.tauStep K A L g t = some u at htau
      obtain ⟨t', hrun', hpc', hf', ht', hfr'⟩ :=
        runPath_typedIdealGo_rules_sound hrest htail hRules' hOps'
          (fun n v hn hv => hReach (n + 1) v (by simpa using hn)
            (by simpa [PTX.V5.Core.run, htau] using hv)) hpu hfu htu
      refine ⟨t', by simp [PTX.V5.Core.run, htau, hrun'], ?_, hf', ht', fun r hr => ?_⟩
      · simpa [typedPathSpan, hrule, Nat.add_assoc] using hpc'
      · have hrws : r ∉ rule.writes := fun hm =>
          hr (List.contains_iff_mem.mp (List.all_eq_true.mp hws r hm))
        rw [hfr' r hr, hfru r hrws]
    | none =>
      simp only [hrule] at hchk
      cases hs : absStepOpIdealWith ideal approx env ins.op decline with
      | none => simp [hs] at hchk
      | some res =>
        rcases res with ⟨env', ws⟩
        simp only [hs, Bool.and_eq_true] at hchk; obtain ⟨hws, hchk'⟩ := hchk
        have laws := hOps p ins (by simp) hrule t hpc
        obtain ⟨t1, hex1, hpc1, hf1, ht1, hfr1⟩ :=
          absStepOpIdeal_sound hs laws.idealAt laws.approxAt laws.declineAt laws.core hf ht
        obtain ⟨u, htau, hpu, hfu, htu, hfru⟩ :=
          guarded_tau (hpc.symm ▸ hhead) hf hgd hloc ht hex1 hpc1 hf1 ht1 hfr1 (fun _ => rfl)
        change PTX.V5.Core.tauStep K A L g t = some u at htau
        obtain ⟨t', hrun', hpc', hf', ht', hfr'⟩ :=
          runPath_typedIdealGo_rules_sound hrest hchk' hRules' hOps'
            (fun n v hn hv => hReach (n + 1) v (by simpa using hn)
              (by simpa [PTX.V5.Core.run, htau] using hv)) (by simpa [hpc] using hpu) hfu htu
        refine ⟨t', by simp [PTX.V5.Core.run, htau, hrun'],
          by simpa [typedPathSpan, hrule, Nat.add_assoc] using hpc', hf', ht', fun r hr => ?_⟩
        have hrws : r ∉ ws := fun hmem =>
          hr (List.contains_iff_mem.mp (List.all_eq_true.mp hws r hmem))
        rw [hfr' r hr, hfru r hrws]

theorem runPath_typedIdealGo_sound {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {ideal : List Assumption.FloatForm} {approx : List Assumption.ApproxForm}
    {writes : List Nat} {envOut : List (Nat × VTag)} :
    ∀ {pc : Nat} {env : List (Nat × VTag)} {path : List (Nat × Instr)} {t : TState},
      checkCodeTable K path →
      checkTypedIdealGo ideal approx pc env writes path envOut = true →
      (∀ f ∈ ideal, Assumption.IdealFor A f) →
      (∀ f ∈ approx, ApproxFor A f) →
      (∀ p ins, (p, ins) ∈ path →
        Assumption.FloatForm.ofOp ins.op = none →
        Assumption.ApproxForm.ofOp ins.op = none →
        ∀ s, s.pc = p → execLocalA A L g s ins.op = execLocal L g s ins.op) →
      t.pc = pc → t.fault = none → EnvTyped env t →
      ∃ t', PTX.V5.Core.run K A L g path.length t = some t' ∧
        t'.pc = pc + path.length ∧ t'.fault = none ∧ EnvTyped envOut t' ∧
        (∀ r, r ∉ writes → t'.regs r = t.regs r) := by
  intro pc env path t htbl hchk hId hAp hCore hpc hf ht
  simpa using runPath_typedIdealGo_rules_sound (siteInv := fun _ => True) htbl hchk
    (by simp [List.lookup])
    (fun p ins hm _ s hp =>
      ⟨fun f h => (hId f h).at, fun f h => hAp f h L g s ins.op,
        by simp, fun hff haf => hCore p ins hm hff haf s hp⟩)
    (fun _ _ _ _ => trivial) hpc hf ht

/-- **Soundness of `checkTypedIdealPath`**: one `decide +kernel` check proves `run K A L g`
over mixed integer, packed `.pack`/`.unpack`, `idealReal` scalar and `.f32x2` float,
`widenF16`/`packF16` `cvt`, and `approxExact` `ex2` pipelines with automatic frame preservation. -/
theorem runPath_typed_ideal_sound {K : Kernel} {A : List Assumption} {L : Launch}
    {g startPc endPc : Nat} {ideal : List Assumption.FloatForm}
    {approx : List Assumption.ApproxForm} {envIn envOut : List (Nat × VTag)}
    {path : List (Nat × Instr)} {writes : List Nat} {t : TState}
    (htbl : checkCodeTable K path)
    (hchk : checkTypedIdealPath ideal approx envIn path writes envOut = true)
    (hId : ∀ f ∈ ideal, Assumption.IdealFor A f)
    (hAp : ∀ f ∈ approx, ApproxFor A f)
    (hCore : ∀ pc ins, (pc, ins) ∈ path →
      Assumption.FloatForm.ofOp ins.op = none →
      Assumption.ApproxForm.ofOp ins.op = none →
      ∀ s, s.pc = pc → execLocalA A L g s ins.op = execLocal L g s ins.op)
    (hstart : path.head?.map Prod.fst = some startPc ∨ path = [])
    (hend : endPc = startPc + path.length)
    (hpc : t.pc = startPc) (hf : t.fault = none) (ht : EnvTyped envIn t) :
    ∃ t', PTX.V5.Core.run K A L g path.length t = some t' ∧
      t'.pc = endPc ∧ t'.fault = none ∧ EnvTyped envOut t' ∧
      (∀ r, r ∉ writes → t'.regs r = t.regs r) := by
  cases path with
  | nil =>
    simp only [checkTypedIdealPath, checkTypedIdealPathWith] at hchk
    exact ⟨t, rfl, by simp [hend, hpc], hf, envEntails_sound hchk ht, fun _ _ => rfl⟩
  | cons hd tl =>
    rcases hd with ⟨pc0, ins0⟩
    simp only [List.head?_cons, Option.map_some, Option.some.injEq,
      reduceCtorEq, or_false] at hstart
    subst hstart
    obtain ⟨t', hrun, hpc', hf', ht', hfr⟩ :=
      runPath_typedIdealGo_sound htbl hchk hId hAp hCore hpc hf ht
    exact ⟨t', hrun, by rw [hend]; exact hpc', hf', ht', hfr⟩

end
end PTX.V5.Cert
