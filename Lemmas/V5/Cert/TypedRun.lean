-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.CodeCert
public import Lemmas.Flow.Run

@[expose] public section

/-! # Reflective type-tag abstract interpreter directly over `CodeCert` paths

Runs directly over `path : List (Nat × Instr)` with zero `Lemmas.Flow.Code` or `takeCode`
dependency. Supports common local ops (`int`, `mov`, `cvt`, `selp`) and returns `none` for
anything unsupported so soundness stays 100% airtight and extensible. -/

namespace PTX.V5.Cert
open PTX

/-! ## 1. Value Type Tags & Environment Invariant -/

inductive VTag where
  | pred
  | bits (w : Nat)
  | float (fmt : FloatFmt)
  | dat (bytes : Nat)
  deriving DecidableEq, Repr

def VTag.sat (v : Value) : VTag → Prop
  | .pred => ∃ b, v = .pred b
  | .bits w => ∃ x, v = .bits w x
  | .float fmt => ∃ x, v = .float fmt x
  | .dat bytes => v.bytes = bytes ∧ v.bitPattern.isSome = true

def VTag.bytes? : VTag → Option Nat
  | .pred => none
  | .bits w => some (w / 8)
  | .float fmt => some fmt.bytes
  | .dat b => some b

def VTag.sub (haveTag needTag : VTag) : Bool :=
  if haveTag == needTag then true
  else match haveTag, needTag with
    | .bits w, .dat b => w / 8 == b
    | .float fmt, .dat b => fmt.bytes == b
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

theorem VTag.sat_bytes {v : Value} {tg : VTag} {b : Nat}
    (hs : tg.sat v) (hb : tg.bytes? = some b) : v.bytes = b := by
  cases tg <;> simp [VTag.bytes?] at hb
  · obtain ⟨_, rfl⟩ := hs; simpa [Value.bytes] using hb
  · obtain ⟨_, rfl⟩ := hs; simpa [Value.bytes] using hb
  · subst hb; exact hs.1

theorem VTag.sub_sound {v : Value} {t1 t2 : VTag}
    (hsub : VTag.sub t1 t2 = true) (hs : t1.sat v) : t2.sat v := by
  unfold VTag.sub at hsub; split at hsub
  · rename_i h; exact beq_iff_eq.mp h ▸ hs
  · cases t1 <;> cases t2 <;> simp only [beq_iff_eq, Bool.false_eq_true] at hsub
    · obtain ⟨_, rfl⟩ := hs; exact ⟨by simpa [Value.bytes] using hsub, rfl⟩
    · obtain ⟨_, rfl⟩ := hs; exact ⟨by simpa [Value.bytes] using hsub, rfl⟩

theorem VTag.sat_dat_of_bytes {v : Value} {tg : VTag} {b : Nat}
    (hs : tg.sat v) (hb : tg.bytes? = some b) : (VTag.dat b).sat v := by
  cases tg <;> simp [VTag.bytes?] at hb
  · obtain ⟨_, rfl⟩ := hs; exact ⟨by simpa [Value.bytes] using hb, rfl⟩
  · obtain ⟨_, rfl⟩ := hs; exact ⟨by simpa [Value.bytes] using hb, rfl⟩
  · subst hb; exact hs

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
    | some (.bits _) | some (.float _) | some (.dat _) => true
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
  | _, _, _ => none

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
        else (opndTag env m.ty.width a).map fun tg => ((d, tg) :: env, [d])
      | _, _, _ => none
    else none
  | .cvt c =>
    if c.rule == some .threadCvt then
      match c.dst, c.src, c.srcs with
      | .int _ dw, .int _ sw, [a] =>
        if hasBits env sw a then some ((c.d, .bits (extWidth c.ext dw)) :: env, [c.d]) else none
      | _, _, _ => none
    else none
  | _ => none

def checkTypedGo (pc : Nat) (env : List (Nat × VTag)) (writes : List Nat) :
    List (Nat × Instr) → List (Nat × VTag) → Bool
  | [], envOut => envEntails env envOut
  | (p, ins) :: rest, envOut =>
    if p == pc && ins.guard.isNone && ins.op.isLocal then
      match absStepOp env ins.op with
      | some (env', ws) =>
        ws.all (fun r => writes.contains r) && checkTypedGo (pc + 1) env' writes rest envOut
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
      | pred => simp [hl] at hb
      | bits _ =>
        obtain ⟨x, rfl⟩ := hs
        exact ⟨_, by simp [readBits, readReg, hv, bind, Except.bind, pure, Except.pure]; rfl⟩
      | float _ =>
        obtain ⟨x, rfl⟩ := hs
        exact ⟨_, by
          simp [readBits, readReg, hv, Value.bitPattern,
            bind, Except.bind, pure, Except.pure]; rfl⟩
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
      | pred => simp [hl] at hb
      | bits _ | float _ => obtain ⟨_, h⟩ := hs; cases h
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
    split at hstep; swap; simp at hstep
    rename_i d a; split at hstep
    · rename_i hty; obtain rfl := beq_iff_eq.mp hty
      split at hstep; swap; simp at hstep
      rename_i ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
      obtain ⟨b, hb⟩ := readPred_of_hasPred (L := L) (g := g) ha ht
      exact ⟨_, by simp [execMove, hb, bind, Except.bind, pure, Except.pure],
        step1_post hf ht ⟨b, rfl⟩⟩
    · rename_i hty
      have hne : mty ≠ .pred := fun h => hty (beq_iff_eq.mpr h)
      cases htg : opndTag env mty.width a with
      | none => simp [htg] at hstep
      | some tg =>
        simp only [htg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        obtain ⟨v, hv, hs, hb⟩ := readValue_of_opndTag (L := L) (g := g) htg ht
        exact ⟨_, by simp [execMove, hne, hv, VTag.sat_bytes hs hb,
          bind, Except.bind, pure, Except.pure], step1_post hf ht hs⟩
  | cvt c =>
    simp only [absStepOp] at hstep; split at hstep; swap; simp at hstep
    rename_i hc
    rw [show execLocal L g t (.cvt c) = execCvt L g t c by
      simp [execLocal, Op.rule, beq_iff_eq.mp hc]]
    rcases c with ⟨dst, src, rnd, ftz, sat, relu, satf, pzo, sc, pk, d, ext, srcs⟩
    dsimp only at hstep; split at hstep; swap; simp at hstep
    rename_i dk dw sk sw a; split at hstep; swap; simp at hstep
    rename_i ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    obtain ⟨va, hva, hna⟩ := readValue_noPtr_of_hasBits (L := L) (g := g) ha ht
    obtain ⟨xa, hxa⟩ := readBits_of_hasBits (L := L) (g := g) ha ht
    obtain ⟨v, hcv, hv⟩ := execCvt_int_noPtr (dk := dk) (dw := dw) (sk := sk) (rnd := rnd)
      (ftz := ftz) (sat := sat) (relu := relu) (satf := satf) (pzo := pzo) (sc := sc) (pk := pk)
      (d := d) (ext := ext) hva hna hxa
    exact ⟨_, hcv, step1_post hf ht hv⟩
  | _ => simp [absStepOp] at hstep

theorem runPath_typedGo_sound {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {writes : List Nat} {envOut : List (Nat × VTag)} :
    ∀ {pc : Nat} {env : List (Nat × VTag)} {path : List (Nat × Instr)} {t : TState},
      checkCodeTable K path →
      checkTypedGo pc env writes path envOut = true →
      (∀ p ins, (p, ins) ∈ path → ∀ s, s.pc = p →
        execLocalA A L g s ins.op = execLocal L g s ins.op) →
      t.pc = pc → t.fault = none → EnvTyped env t →
      ∃ t', run K A L g path.length t = some t' ∧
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
      have hgdNone : ins.guard = none := Option.isNone_iff_eq_none.mp hgd
      have htau : tauStep K A L g t = some t1 := by
        simp only [tauStep, out, hf, hpc, hhead, hgdNone, guardHolds, hloc, ↓reduceIte, hlocA]
        rfl
      have hA' : ∀ p' ins', (p', ins') ∈ rest → ∀ s, s.pc = p' →
          execLocalA A L g s ins'.op = execLocal L g s ins'.op :=
        fun p' ins' hm => hA p' ins' (List.mem_cons_of_mem _ hm)
      obtain ⟨t', hrun', hpc', hf', ht', hfr'⟩ :=
        runPath_typedGo_sound hrest hchk' hA' (by omega) hf1 ht1
      refine ⟨t', by simp [run, htau, hrun'], by simp; omega, hf', ht', fun r hr => ?_⟩
      have hrws : r ∉ ws := fun hmem =>
        hr (List.contains_iff_mem.mp (List.all_eq_true.mp hws r hmem))
      rw [hfr' r hr, hfr1 r hrws]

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
    ∃ t', run K A L g path.length t = some t' ∧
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

end
end PTX.V5.Cert
