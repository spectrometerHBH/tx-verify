-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.Step.Matrix
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Arith
public import Lemmas.V5.Machine
public import Lemmas.Exec.Execution.EventFrame
public import Lemmas.Exec.Execution.EventFrameSource
public import Lemmas.Hw.Register.RegisterFrame
public import Lemmas.Exec.Assumption.Facts
public import Lemmas.Hw.Isa.Tmpl
public import Core.Data.Value
public import Kernels.FlashKdaFwd.Assumptions
public import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public meta import Mathlib.Tactic.IntervalCases
public meta import Lean
public import Kernels.FlashKdaFwd.Spec
public import Tactics.KernelRfl
public meta import Tactics.ExecRun
public import Lemmas.Hw.Isa.Rule
import Kernels.FlashKdaFwd.Proof.Cert.Exhaustive
public import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
public import Kernels.FlashKdaFwd.Proof.Ref.RegisterFacts

/-! # Local instruction semantics and register state -/

public section

namespace PTX
noncomputable abbrev tauStep := PTX.V5.Core.tauStep
noncomputable abbrev run := PTX.V5.Core.run
theorem run_comp {K : Kernel} {A : List Assumption} {L : Launch} {g m n : Nat}
    {t0 t1 t2 : TState} (h1 : run K A L g m t0 = some t1) (h2 : run K A L g n t1 = some t2) :
    run K A L g (m + n) t0 = some t2 :=
  V5.Core.run_comp h1 h2
theorem run_rtg {K : Kernel} {A : List Assumption} {L : Launch} {g n : Nat} {t t' : TState}
    (h : run K A L g n t = some t') : Relation.ReflTransGen (Tau K A L g) t t' :=
  V5.Core.run_rtg h
end PTX

namespace PTX.Assumption
open PTX
abbrev NoSegments := PTX.V5.Core.NoSegments
abbrev NoCommitOrder := PTX.V5.Core.NoCommitOrder
abbrev SegFreePc := PTX.V5.Core.SegFreePc
theorem noSegments_nil : NoSegments [] := V5.Core.noSegments_nil
theorem NoSegments.cons {a : Assumption} {A : List Assumption}
    (ha : ∀ L g t, a.segmentRule L g t = none) (hA : NoSegments A) : NoSegments (a :: A) :=
  V5.Core.NoSegments.cons ha hA
theorem NoSegments.tail {a : Assumption} {A : List Assumption} (h : NoSegments (a :: A)) :
    NoSegments A := V5.Core.NoSegments.tail h
theorem NoSegments.segFreePc {A : List Assumption} (h : NoSegments A) {pc : Nat} :
    SegFreePc A pc := V5.Core.NoSegments.segFreePc h
theorem NoSegments.exec {A : List Assumption} (h : NoSegments A) {L : Launch} {g : Nat}
    {t : TState} {op : Op} : execLocalA A L g t op = execLocalRule A L g t op :=
  V5.Core.NoSegments.exec h
end PTX.Assumption

namespace PTX.Proof
open PTX

@[expose] def Holds (R : Nat → Option Value) : List (Nat × Value) → Prop
  | [] => True
  | (r, v) :: rest => R r = some v ∧ Holds R rest

@[simp] theorem holds_nil (regs : Nat → Option Value) : Holds regs [] := trivial
@[simp] theorem holds_cons (regs : Nat → Option Value) (r : Nat) (v : Value)
    (l : List (Nat × Value)) : Holds regs ((r, v) :: l) ↔ regs r = some v ∧ Holds regs l :=
  Iff.rfl

theorem holds_lookup {R : Nat → Option Value} {l : List (Nat × Value)} (h : Holds R l)
    {r : Nat} {v : Value} (hl : l.lookup r = some v) : R r = some v := by
  induction l with
  | nil => simp at hl
  | cons p l ih =>
    obtain ⟨r', v'⟩ := p
    obtain ⟨h1, h2⟩ := h
    simp only [List.lookup] at hl
    split at hl
    · rename_i heq
      have hr : r = r' := beq_iff_eq.mp heq
      subst hr; rw [Option.some.inj hl] at h1; exact h1
    · exact ih h2 hl

theorem truncBits_ofNat {w n : Nat} (hn : n < 2 ^ w) (hw : w ≤ 64) :
    truncBits w (BitVec.ofNat 64 n) = BitVec.ofNat 64 n :=
  V5.Arith.truncBits_ofNat_of_lt hw hn

theorem valFloat_b32 {b : Nat} {q : ℚ} (hb : b < 2 ^ 64) (h : f32Value b = some q) :
    valFloat .f32 (.bits 32 (BitVec.ofNat 64 b)) = .ok (q : ℝ) := by
  rw [f32Value, FloatFmt.decode, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, hn⟩ := h
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 b)) = .ok x := by
    simpa [FloatFmt.bytes] using classify_bits (fmt := .f32) hb hx
  rw [valFloat_of_classify (fmt := .f32) (v := .bits 32 (BitVec.ofNat 64 b)) (x := x)
    (by intro f y hh; cases hh) hc]
  cases x with
  | zero _ => cases hn; simp [FVal.finite, pure, Except.pure]
  | fin _ => cases hn; rfl
  | inf _ => cases hn
  | nan => cases hn

@[expose] def At (t : TState) (pc : Nat) (F : List (Nat × Value)) : Prop :=
  t.pc = pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Holds t.regs F

theorem holds_mem {R : Nat → Option Value} :
    ∀ {F : List (Nat × Value)} {r : Nat} {v : Value}, Holds R F → (r, v) ∈ F → R r = some v
  | [], _, _, _, h => nomatch h
  | (_, _) :: _, _, _, ⟨h1, h2⟩, hm => by
    rcases List.mem_cons.mp hm with heq | hmem
    · cases heq; exact h1
    · exact holds_mem h2 hmem

theorem holds_append (R : Nat → Option Value) (F G : List (Nat × Value)) :
    Holds R (F ++ G) ↔ Holds R F ∧ Holds R G := by
  induction F with
  | nil => simp [Holds]
  | cons p rest ih =>
    obtain ⟨r, v⟩ := p
    simp only [List.cons_append, Holds, ih, and_assoc]

theorem holds_update {R : Nat → Option Value} {F : List (Nat × Value)} {r : Nat} {v : Value}
    (hF : Holds R F) (hne : ∀ q ∈ F, q.1 ≠ r) : Holds (Function.update R r (some v)) F := by
  induction F with
  | nil => trivial
  | cons p rest ih =>
    obtain ⟨k, w⟩ := p
    refine ⟨?_, ih hF.2 fun q hq => hne q (List.mem_cons_of_mem _ hq)⟩
    have hk : k ≠ r := hne (k, w) (by simp)
    simpa [Function.update, hk] using hF.1

theorem holds_of_mem {R : Nat → Option Value} :
    ∀ {H : List (Nat × Value)}, (∀ r v, (r, v) ∈ H → R r = some v) → Holds R H
  | [], _ => trivial
  | (r, v) :: H, h => ⟨h r v (by simp), holds_of_mem fun r' v' hm => h r' v' (by simp [hm])⟩

theorem At.mono {t : TState} {pc : Nat} {F G : List (Nat × Value)} (h : At t pc F)
    (hG : Holds t.regs G) : At t pc G :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hG⟩

theorem At.next {t : TState} {pc : Nat} {F : List (Nat × Value)} (h : At t pc F) :
    At (PTX.next t) (pc + 1) F :=
  ⟨congrArg (· + 1) h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem At.set {t : TState} {pc r : Nat} {v : Value} {F : List (Nat × Value)} (h : At t pc F)
    (hne : ∀ q ∈ F, q.1 ≠ r) : At (PTX.next (setReg t r v)) (pc + 1) ((r, v) :: F) :=
  ⟨congrArg (· + 1) h.1, h.2.1, h.2.2.1, h.2.2.2.1, Function.update_self ..,
    holds_update h.2.2.2.2 hne⟩

theorem afterLoad_ok {t : TState} {d : Nat} {bs : List (Option Byte)} {v : Value}
    (hs : t.sub = 0) (ha : t.acc = []) (hv : rebuild 3 bs = .ok v) :
    afterLoad t [d] bs = { setReg t d v with pc := t.pc + 1, sub := 0, acc := [] } :=
  V5.Core.afterLoad_ok (d := d) hs ha hv

theorem holds_cons_of {regs : Nat → Option Value} {r : Nat} {v v' : Value}
    {l : List (Nat × Value)} (h : regs r = some v') (e : v' = v) (rest : Holds regs l) :
    Holds regs ((r, v) :: l) := ⟨e ▸ h, rest⟩

macro "holds_facts" : tactic => `(tactic| repeat' (first
  | exact trivial
  | (refine holds_cons_of rfl ?_ ?_; try with_reducible rfl)))

end PTX.Proof

namespace PTX.PCC.Arith32
open PTX

abbrev r32 (x : BitVec 64) : BitVec 64 := truncBits 32 x
abbrev i32 (n : Int) : BitVec 64 := truncBits 32 (BitVec.ofInt 64 n)
abbrev add32 (x y : BitVec 64) : BitVec 64 := truncBits 32 (r32 x + r32 y)
abbrev addi (x : BitVec 64) (n : Int) : BitVec 64 := truncBits 32 (r32 x + i32 n)
abbrev sub32 (x y : BitVec 64) : BitVec 64 := truncBits 32 (r32 x - r32 y)
abbrev mul32 (x y : BitVec 64) : BitVec 64 := truncBits 32 (r32 x * r32 y)
abbrev mad32 (x y z : BitVec 64) : BitVec 64 := truncBits 32 (r32 x * r32 y + r32 z)
abbrev min32 (x y : BitVec 64) : BitVec 64 :=
  if compare .lt .s 32 (r32 x) (r32 y) then r32 x else r32 y
abbrev shrs (x : BitVec 64) (n : Int) : BitVec 64 :=
  truncBits 32 (BitVec.ofInt 64 (toSigned 32 (r32 x) / 2 ^ min (i32 n).toNat 32))
abbrev shru (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (i32 n).toNat ≥ 32 then 0 else r32 x >>> (i32 n).toNat
abbrev shl (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (i32 n).toNat ≥ 32 then 0 else truncBits 32 (r32 x <<< (i32 n).toNat)
abbrev andi (x : BitVec 64) (n : Int) : BitVec 64 := r32 x &&& i32 n
abbrev xor32 (x y : BitVec 64) : BitVec 64 := r32 x ^^^ r32 y
abbrev not32 (x : BitVec 64) : BitVec 64 := truncBits 32 (~~~ r32 x)
abbrev popc (x : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range 32).filter (r32 x).toNat.testBit).length
abbrev scmp (c : Cmp) (k : IType) (x y : BitVec 64) : Bool :=
  compare c k 32 (r32 x) (r32 y)
abbrev scmpi (c : Cmp) (k : IType) (x : BitVec 64) (n : Int) : Bool :=
  compare c k 32 (r32 x) (i32 n)
theorem scmpi_eq_setp (c : Cmp) (k : IType) (x : BitVec 64) (n : Int) :
    scmpi c k x n = compare c k 32 (truncBits 32 x) (truncBits 32 (BitVec.ofInt 64 n)) := rfl
abbrev sel (c : Bool) (x y : BitVec 64) : BitVec 64 := if c = true then x else y
abbrev or32 (x y : BitVec 64) : BitVec 64 := r32 x ||| r32 y
abbrev max32 (x y : BitVec 64) : BitVec 64 :=
  if PTX.compare .gt .s 32 (r32 x) (r32 y) then r32 x else r32 y
abbrev neg32 (x : BitVec 64) : BitVec 64 := truncBits 32 (-r32 x)
abbrev shlr (x y : BitVec 64) : BitVec 64 :=
  if (r32 y).toNat ≥ 32 then 0 else truncBits 32 (r32 x <<< (r32 y).toNat)
abbrev cvts8 (x : BitVec 64) : Value :=
  MemExt.same.extendBits 32 (cvtIntBits false .s 32 .s 8 (truncBits 8 x))
abbrev cvts8w (x : BitVec 64) : BitVec 64 :=
  truncBits 32 (cvtIntBits false .s 32 .s 8 (truncBits 8 x))
abbrev r64 (x : BitVec 64) : BitVec 64 := truncBits 64 x
abbrev mul64 (x y : BitVec 64) : BitVec 64 := truncBits 64 (r64 x * r64 y)
abbrev add64 (x y : BitVec 64) : BitVec 64 := truncBits 64 (r64 x + r64 y)
abbrev addi64 (x : BitVec 64) (n : Int) : BitVec 64 :=
  truncBits 64 (r64 x + truncBits 64 (BitVec.ofInt 64 n))
abbrev shl64 (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (i32 n).toNat ≥ 64 then 0 else truncBits 64 (r64 x <<< (i32 n).toNat)
abbrev sext (x : BitVec 64) : BitVec 64 :=
  truncBits 64 (cvtIntBits false .s 64 .s 32 (r32 x))
abbrev zext (x : BitVec 64) : BitVec 64 := truncBits 64 (r32 x)
abbrev mulhi (x : BitVec 64) (n : Int) : BitVec 64 :=
  truncBits 32 (BitVec.ofInt 64 ((if (some IType.s == some IType.s) = true then
    toSigned 32 (r32 x) * toSigned 32 (i32 n) else ↑(r32 x).toNat * ↑(i32 n).toNat) / 2 ^ 32))
abbrev shrur (x y : BitVec 64) : BitVec 64 :=
  if (r32 y).toNat ≥ 32 then 0 else r32 x >>> (r32 y).toNat
abbrev mulWide (k : IType) (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (some k == some IType.s) = true then
    truncBits (2 * 32) (BitVec.ofInt 64 (toSigned 32 (r32 x) * toSigned 32 (i32 n)))
  else BitVec.ofNat 64 ((r32 x).toNat * (i32 n).toNat)
abbrev mulWideR (k : IType) (x y : BitVec 64) : BitVec 64 :=
  if (some k == some IType.s) = true then
    truncBits (2 * 32) (BitVec.ofInt 64 (toSigned 32 (r32 x) * toSigned 32 (r32 y)))
  else BitVec.ofNat 64 ((r32 x).toNat * (r32 y).toNat)
abbrev i16 (n : Int) : BitVec 64 := truncBits 16 (BitVec.ofInt 64 n)
abbrev xor16 (x : BitVec 64) : BitVec 64 := truncBits 16 (truncBits 16 x ^^^ i16 1)
abbrev zext16 (x : BitVec 64) : BitVec 64 := truncBits 32 (truncBits 16 x)
abbrev zext16w (x : BitVec 64) : BitVec 64 := truncBits 32 x
abbrev sreg (n : Nat) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 n)
theorem zext16_eq_zext16w {x : BitVec 64} (h : x.toNat < 2 ^ 16) : zext16 x = zext16w x := by
  apply BitVec.eq_of_toNat_eq
  simp only [zext16, zext16w, truncBits, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := x.toNat % 2 ^ 16) (by omega), Nat.mod_eq_of_lt (a := x.toNat) h]

end PTX.PCC.Arith32

namespace PTX.PCC
open PTX PTX.Proof PTX.Assumption

noncomputable section

@[expose] def factsFrom (live : List Nat) (val : Nat → Value) : List (Nat × Value) :=
  live.map fun r => (r, val r)

theorem mem_factsFrom {live : List Nat} {val : Nat → Value} {r : Nat} (h : r ∈ live) :
    (r, val r) ∈ factsFrom live val := List.mem_map.mpr ⟨r, h, rfl⟩

theorem not_mem_factsFrom {live : List Nat} {val : Nat → Value} {r : Nat} (h : r ∉ live) :
    ∀ q ∈ factsFrom live val, q.1 ≠ r := by
  intro q hq heq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  exact h (heq ▸ hk)

theorem holds_of_pointwise {R : Nat → Option Value} {live : List Nat} {val : Nat → Value}
    (h : ∀ r ∈ live, R r = some (val r)) : Holds R (factsFrom live val) := by
  induction live with
  | nil => trivial
  | cons r rest ih => exact ⟨h r (by simp), ih fun r' hr' => h r' (by simp [hr'])⟩

theorem holds_factsFrom_mono {R : Nat → Option Value} {live live' : List Nat}
    {val : Nat → Value}
    (h : Holds R (factsFrom live val)) (hsub : ∀ r ∈ live', r ∈ live) :
    Holds R (factsFrom live' val) := by
  induction live' with
  | nil => trivial
  | cons r rest ih =>
    exact ⟨holds_mem h (mem_factsFrom (hsub r (by simp))),
      ih fun r' hr' => hsub r' (by simp [hr'])⟩

theorem not_mem_of_elem (r : Nat) (l : List Nat) (h : l.elem r = false) : r ∉ l := by
  intro hm; exact absurd (List.elem_eq_true_of_mem hm) (by rw [h]; decide)

namespace Machine
abbrev Dead {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} (u : TState) : Prop :=
  PTX.V5.Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u
theorem dead_of_ub {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {f : Fault} (h : out K A L g t = .ev (.ub f)) :
    Dead (K := K) (A := A) (L := L) (g := g) t :=
  ⟨t, f, .refl, h⟩
theorem dead_of_fault {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {f : Fault} (h : t.fault = some f) : Dead (K := K) (A := A) (L := L) (g := g) t :=
  ⟨t, f, .refl, by simp [out, h]⟩
end Machine

structure Code (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat) where
  D : Type
  init : D
  pc : D → Nat
  facts : D → List (Nat × Value)
  sub : D → Nat := fun _ => 0
  acc : D → List Value := fun _ => []
  inv : D → Prop
  next : D → Event → Option (Option D)

namespace Code
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} (C : Code K A L g)

@[expose] def AtD (d : C.D) (t : TState) : Prop :=
  t.pc = C.pc d ∧ t.sub = C.sub d ∧ t.acc = C.acc d ∧ t.fault = none ∧
    Holds t.regs (C.facts d)

@[expose] def GuardTrue (F : List (Nat × Value)) : Option (Nat × Bool) → Prop
  | none => True
  | some (p, neg) => (p, Value.pred (!neg)) ∈ F

@[expose] def Good : Option C.D → TState → Prop
  | none, t => ∃ m, out K A L g t = .ev m
  | some d, t => C.AtD d t ∧ C.inv d

structure StepAt (d : C.D) : Prop where
  site : C.inv d → ∃ ins, K.code[C.pc d]? = some ins ∧ ins.op.isLocal = false ∧
    GuardTrue (C.facts d) ins.guard
  step : ∀ {t e u} ins, C.AtD d t → C.inv d → K.code[C.pc d]? = some ins →
    Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) →
    (C.next d e = some none ∨
      ∃ d' t', C.next d e = some (some d') ∧ Relation.ReflTransGen (Tau K A L g) u t' ∧
        C.Good (some d') t') ∨
    (C.next d e = none ∧ Machine.Dead (K := K) (A := A) (L := L) (g := g) u)

structure Sound : Prop where
  start : ∃ t, Relation.ReflTransGen (Tau K A L g) {} t ∧ C.AtD C.init t ∧ C.inv C.init
  steps : ∀ d, C.StepAt d

variable {C}

theorem guardHolds_of {t : TState} {F : List (Nat × Value)} {gd : Option (Nat × Bool)}
    (hF : Holds t.regs F) (h : GuardTrue F gd) : guardHolds t gd = .ok true := by
  cases gd with
  | none => rfl
  | some pn =>
    obtain ⟨p, neg⟩ := pn
    have hr := holds_mem hF h
    simp [guardHolds, readReg, hr, bind, Except.bind, pure, Except.pure]

theorem guardTrue_factsFrom {live : List Nat} {v : Nat → Value} {p : Nat} {neg : Bool}
    (hm : p ∈ live) (hv : v p = Value.pred (!neg)) :
    GuardTrue (factsFrom live v) (some (p, neg)) := by
  show (p, Value.pred (!neg)) ∈ factsFrom live v
  rw [← hv]; exact mem_factsFrom hm

abbrev Cont (C : Code K A L g) (d : C.D) (e : Event) (u : TState) : Prop :=
  (C.next d e = some none ∨
    ∃ d' t', C.next d e = some (some d') ∧ Relation.ReflTransGen (Tau K A L g) u t' ∧
      C.Good (some d') t') ∨
  (C.next d e = none ∧ Machine.Dead (K := K) (A := A) (L := L) (g := g) u)

structure StepOk (C : Code K A L g) (d : C.D) : Prop where
  step : ∀ {t e u} ins, C.AtD d t → C.inv d → K.code[C.pc d]? = some ins →
    Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) → C.Cont d e u

theorem StepAt.of {d : C.D} (hsite : C.inv d → ∃ ins, K.code[C.pc d]? = some ins ∧
    ins.op.isLocal = false ∧ GuardTrue (C.facts d) ins.guard) (hok : C.StepOk d) :
    C.StepAt d := ⟨hsite, hok.step⟩

theorem at_of_atD {d : C.D} {t : TState} (h : C.AtD d t) (hs : C.sub d = 0) (ha : C.acc d = []) :
    At t (C.pc d) (C.facts d) :=
  ⟨h.1, h.2.1.trans hs, h.2.2.1.trans ha, h.2.2.2.1, h.2.2.2.2⟩

@[expose] def electFacts (dst : Option Nat) (ld : Nat) (F : List (Nat × Value)) :
    List (Nat × Value) :=
  match dst with
  | none => F
  | some r => (r, .bits 32 (BitVec.ofNat 64 ld)) :: F

@[expose] def dropReg (r : Nat) (F : List (Nat × Value)) : List (Nat × Value) :=
  F.filter fun q => q.1 != r

theorem dropReg_factsFrom (r : Nat) (live : List Nat) (val : Nat → Value) :
    dropReg r (factsFrom live val) = factsFrom (live.filter fun k => k != r) val := by
  induction live with
  | nil => rfl
  | cons k rest ih =>
    simp only [dropReg, factsFrom, List.map_cons, List.filter_cons]
    by_cases h : k = r
    · simp only [h, bne_self_eq_false]; exact ih
    · have hb : (k != r) = true := bne_iff_ne.mpr h
      simp only [hb]
      exact congrArg ((k, val k) :: ·) ih

theorem holds_dropReg {R : Nat → Option Value} {F : List (Nat × Value)} (r : Nat)
    (hF : Holds R F) : Holds R (dropReg r F) := by
  induction F with
  | nil => trivial
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    simp only [dropReg, List.filter_cons]
    by_cases h : k = r
    · simp only [h, bne_self_eq_false]; exact ih hF.2
    · have hb : (k != r) = true := bne_iff_ne.mpr h
      simp only [hb]; exact ⟨hF.1, ih hF.2⟩

@[expose] def vecFacts : List Nat → List Value → List (Nat × Value) → List (Nat × Value)
  | [], _, F => F
  | _, [], F => F
  | r :: rs, v :: vs, F => (r, v) :: vecFacts rs vs (dropReg r F)

private theorem setRegs_regs_of_not_mem : ∀ {rs : List Nat} {vs : List Value} {t : TState}
    {r : Nat}, r ∉ rs → (setRegs t rs vs).regs r = t.regs r
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | k :: ks, w :: ws, t, r, hr => by
    simp only [List.mem_cons, not_or] at hr
    rw [setRegs, setRegs_regs_of_not_mem hr.2]
    simp [setReg, Function.update, hr.1]

theorem holds_vecFacts : ∀ {rs : List Nat} {vs : List Value} {t : TState}
    {F : List (Nat × Value)}, rs.Nodup → Holds t.regs F →
    Holds (setRegs t rs vs).regs (vecFacts rs vs F)
  | [], _, _, _, _, hF => hF
  | _ :: _, [], _, _, _, hF => hF
  | r :: rs, v :: vs, t, F, hnd, hF => by
    obtain ⟨hr, hnd'⟩ := List.nodup_cons.mp hnd
    have h1 : Holds (setReg t r v).regs (dropReg r F) :=
      holds_update (holds_dropReg r hF) fun q hq => by
        simp only [dropReg, List.mem_filter, bne_iff_ne] at hq; exact hq.2
    refine ⟨?_, holds_vecFacts (t := setReg t r v) (rs := rs) (vs := vs) hnd' h1⟩
    rw [setRegs, setRegs_regs_of_not_mem hr]
    simp [setReg]

end Code

@[expose] def Seg (K : Kernel) (A : List Assumption) (L : Launch) (g n s : Nat)
    (F : List (Nat × Value)) (b : Nat) (G : List (Nat × Value)) : Prop :=
  ∀ t, At t s F → ∃ t', run K A L g n t = some t' ∧ At t' b G

namespace Seg
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
theorem refl (s : Nat) (F : List (Nat × Value)) : Seg K A L g 0 s F s F :=
  fun t h => ⟨t, rfl, h⟩
theorem comp {m n s p b : Nat} {F G H : List (Nat × Value)} (h1 : Seg K A L g m s F p G)
    (h2 : Seg K A L g n p G b H) : Seg K A L g (m + n) s F b H := by
  intro t h; obtain ⟨t1, hr1, h1'⟩ := h1 t h; obtain ⟨t2, hr2, h2'⟩ := h2 t1 h1'
  exact ⟨t2, run_comp hr1 hr2, h2'⟩
theorem comp_ex {s p b : Nat} {F G H : List (Nat × Value)}
    (h1 : ∃ m, Seg K A L g m s F p G) (h2 : ∃ n, Seg K A L g n p G b H) :
    ∃ k, Seg K A L g k s F b H := by
  obtain ⟨m, h1⟩ := h1; obtain ⟨n, h2⟩ := h2; exact ⟨m + n, h1.comp h2⟩
theorem weaken_end {n s b : Nat} {F G G' : List (Nat × Value)} (h : Seg K A L g n s F b G)
    (hG : ∀ R, Holds R G → Holds R G') : Seg K A L g n s F b G' := by
  intro t ht; obtain ⟨t', hr, h'⟩ := h t ht; exact ⟨t', hr, At.mono h' (hG _ h'.2.2.2.2)⟩
theorem weaken_start {n s b : Nat} {F F' G : List (Nat × Value)} (h : Seg K A L g n s F b G)
    (hF : ∀ R, Holds R F' → Holds R F) : Seg K A L g n s F' b G :=
  fun t ht => h t (At.mono ht (hF _ ht.2.2.2.2))
theorem rtg {n s b : Nat} {F G : List (Nat × Value)} (hs : Seg K A L g n s F b G)
    {t : TState} (h : At t s F) :
    ∃ t', Relation.ReflTransGen (Tau K A L g) t t' ∧ At t' b G := by
  obtain ⟨t', hr, h'⟩ := hs t h; exact ⟨t', run_rtg hr, h'⟩
end Seg

namespace Code
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {C : Code K A L g}
structure Lands (C : Code K A L g) (d : C.D) (s : Nat) (F : List (Nat × Value)) (d' : C.D) :
    Prop where
  seg : C.inv d → ∃ n, Seg K A L g n s F (C.pc d') (C.facts d')
  sub : C.sub d' = 0
  acc : C.acc d' = []
  inv : C.inv d → C.inv d'

theorem Lands.cont {d d' : C.D} {e : Event} {u : TState} {s : Nat} {F : List (Nat × Value)}
    (hl : C.Lands d s F d') (hi : C.inv d) (hn : C.next d e = some (some d')) (hu : At u s F) :
    C.Cont d e u := by
  obtain ⟨n, hs⟩ := hl.seg hi
  obtain ⟨t', hr, ht'⟩ := hs u hu
  exact .inl (.inr ⟨d', t', hn, run_rtg hr,
    ⟨⟨ht'.1, ht'.2.1.trans hl.sub.symm, ht'.2.2.1.trans hl.acc.symm,
      ht'.2.2.2.1, ht'.2.2.2.2⟩,
      hl.inv hi⟩⟩)
end Code

theorem dead_of_rtg {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {t t1 : TState}
    (h : Relation.ReflTransGen (Tau K A L g) t t1)
    (hd : Machine.Dead (K := K) (A := A) (L := L) (g := g) t1) :
    Machine.Dead (K := K) (A := A) (L := L) (g := g) t := by
  obtain ⟨s, f, hs, hf⟩ := hd; exact ⟨s, f, h.trans hs, hf⟩

theorem dead_of_run {K : Kernel} {A : List Assumption} {L : Launch} {g n : Nat} {t t1 : TState}
    (h : run K A L g n t = some t1)
    (hd : Machine.Dead (K := K) (A := A) (L := L) (g := g) t1) :
    Machine.Dead (K := K) (A := A) (L := L) (g := g) t :=
  dead_of_rtg (run_rtg h) hd

theorem dead_of_error {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {op : Op} {f : Fault} (hc : K.code[t.pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (hf : t.fault = none) (he : execLocalA A L g t op = .error f) :
    Machine.Dead (K := K) (A := A) (L := L) (g := g) t :=
  Machine.dead_of_ub (f := f) (by simp [out, hf, hc, guardHolds, hl, he, pure, Except.pure])

theorem tau_of_ok {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {t t1 : TState}
    {op : Op} (hc : K.code[t.pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (hf : t.fault = none) (he : execLocalA A L g t op = .ok t1) :
    out K A L g t = .tau t1 := by
  simp [out, hf, hc, guardHolds, hl, he, pure, Except.pure]

theorem run_local {K : Kernel} {A : List Assumption} {L : Launch} {g pc : Nat} {t t' : TState}
    {F : List (Nat × Value)} {op : Op} (hc : K.code[pc]? = some ⟨none, op⟩)
    (hl : op.isLocal = true) (h : At t pc F) (he : execLocalA A L g t op = .ok t') :
    run K A L g 1 t = some t' := by
  simp only [run, V5.Core.run, V5.Core.tauStep, out, h.2.2.2.1, h.1, hc, guardHolds, hl,
    ↓reduceIte, he]
  rfl

@[expose] def SegD (K : Kernel) (A : List Assumption) (L : Launch) (g n s : Nat)
    (F : List (Nat × Value)) (b : Nat) (G : List (Nat × Value)) (C : Prop) : Prop :=
  ∀ t, At t s F → (C → ∃ t', run K A L g n t = some t' ∧ At t' b G) ∧
    (¬ C → Machine.Dead (K := K) (A := A) (L := L) (g := g) t)

namespace SegD
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
theorem of_seg {n s b : Nat} {F G : List (Nat × Value)} (h : Seg K A L g n s F b G) :
    SegD K A L g n s F b G True := fun t ht => ⟨fun _ => h t ht, fun hc => absurd trivial hc⟩
theorem comp {m n s p b : Nat} {F G H : List (Nat × Value)} {C₁ C₂ : Prop}
    (h1 : SegD K A L g m s F p G C₁) (h2 : SegD K A L g n p G b H C₂) :
    SegD K A L g (m + n) s F b H (C₁ ∧ C₂) := by
  intro t ht
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨t1, hr1, h1'⟩ := (h1 t ht).1 hc.1
    obtain ⟨t2, hr2, h2'⟩ := (h2 t1 h1').1 hc.2
    exact ⟨t2, run_comp hr1 hr2, h2'⟩
  · by_cases hc1 : C₁
    · obtain ⟨t1, hr1, h1'⟩ := (h1 t ht).1 hc1
      exact dead_of_run hr1 ((h2 t1 h1').2 fun hc2 => hc ⟨hc1, hc2⟩)
    · exact (h1 t ht).2 hc1
theorem weaken_end {n s b : Nat} {F G G' : List (Nat × Value)} {C : Prop}
    (h : SegD K A L g n s F b G C) (hG : ∀ R, Holds R G → Holds R G') :
    SegD K A L g n s F b G' C := by
  intro t ht
  refine ⟨fun hc => ?_, (h t ht).2⟩
  obtain ⟨t', hr, h'⟩ := (h t ht).1 hc
  exact ⟨t', hr, At.mono h' (hG _ h'.2.2.2.2)⟩
theorem weaken_start {n s b : Nat} {F F' G : List (Nat × Value)} {C : Prop}
    (h : SegD K A L g n s F b G C) (hF : ∀ R, Holds R F' → Holds R F) :
    SegD K A L g n s F' b G C := fun t ht => h t (At.mono ht (hF _ ht.2.2.2.2))
theorem seg {n s b : Nat} {F G : List (Nat × Value)} {C : Prop}
    (h : SegD K A L g n s F b G C) (hc : C) : Seg K A L g n s F b G :=
  fun t ht => (h t ht).1 hc
theorem iff {n s b : Nat} {F G : List (Nat × Value)} {C C' : Prop}
    (h : SegD K A L g n s F b G C) (hC : C ↔ C') : SegD K A L g n s F b G C' :=
  fun t ht => ⟨fun hc => (h t ht).1 (hC.mpr hc), fun hc => (h t ht).2 (fun h' => hc (hC.mp h'))⟩
theorem comp_seg {m n s p b : Nat} {F G H : List (Nat × Value)} {C : Prop}
    (h1 : SegD K A L g m s F p G C) (h2 : Seg K A L g n p G b H) :
    SegD K A L g (m + n) s F b H C :=
  (h1.comp (of_seg h2)).iff ⟨And.left, fun h => ⟨h, trivial⟩⟩
end SegD

abbrev okPolls := PTX.V5.okPolls

@[expose] def DeadFrom (K : Kernel) (A : List Assumption) (L : Launch) (g s : Nat)
    (F : List (Nat × Value)) : Prop :=
  ∀ t, At t s F → Machine.Dead (K := K) (A := A) (L := L) (g := g) t

theorem DeadFrom.of_seg {K : Kernel} {A : List Assumption} {L : Launch} {g s b : Nat}
    {F G : List (Nat × Value)} (h1 : ∃ n, Seg K A L g n s F b G)
    (h2 : DeadFrom K A L g b G) : DeadFrom K A L g s F := by
  obtain ⟨n, h1⟩ := h1
  intro t ht; obtain ⟨t', hr, ht'⟩ := h1 t ht; exact dead_of_run hr (h2 t' ht')

theorem DeadFrom.local_error {K : Kernel} {A : List Assumption} {L : Launch} {g s : Nat}
    {F : List (Nat × Value)} {op : Op} (hc : K.code[s]? = some ⟨none, op⟩)
    (hl : op.isLocal = true)
    (he : ∀ R cf, Holds R F →
      ∃ f, execLocalA A L g ⟨s, R, cf, 0, [], none⟩ op = .error f) :
    DeadFrom K A L g s F := by
  intro t ht
  obtain ⟨pc, R, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hf, hR⟩ := ht
  simp only at hpc hsub hacc hf hR
  subst pc sub acc fault
  obtain ⟨f, hfe⟩ := he R cf hR
  exact dead_of_error hc hl rfl hfe

@[expose] def NoRuleAt (A : List Assumption) (L : Launch) (g pc : Nat) (op : Op) : Prop :=
  ∀ t : TState, t.pc = pc → ∀ a ∈ A, a.localRule L g t op = none

theorem execLocalA_core {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState} {op : Op}
    (hR : NoRuleAt A L g pc op) (hS : Assumption.SegFreePc A pc) (hpc : t.pc = pc) :
    execLocalA A L g t op = execLocal L g t op :=
  V5.Cert.execLocalA_of_noSeg_noRule (hS.at hpc) (hR t hpc)

@[expose] def noJump : Op → Bool
  | .bra .. | .brx .. => false
  | _ => true

@[expose] def frameB (ins : List Instr) (rs : List Nat) : Bool :=
  ins.all fun i => i.op.isLocal && noJump i.op && rs.all fun r => !(writesRegs i.op).contains r

private theorem nextPc_noJump {op : Op} (h : noJump op = true) (pc : Nat) :
    nextPc op pc = pc + 1 := by cases op <;> simp_all [noJump, nextPc]

private theorem brx_noJump {op : Op} (h : noJump op = true) (pc : Nat) :
    ¬ BrxTarget op pc := by cases op <;> simp_all [noJump, BrxTarget]

private theorem tau_frame {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    (hA : RulesFrame A) {t t1 : TState} {ins : Instr} (hc : K.code[t.pc]? = some ins)
    (hl : ins.op.isLocal = true) (hj : noJump ins.op = true)
    (hS : Assumption.SegFreePc A t.pc) (ht : tauStep K A L g t = some t1)
    (hf : t.fault = none) :
    t1.pc = t.pc + 1 ∧ t1.fault = none ∧
      ∀ r, r ∉ writesRegs ins.op → t1.regs r = t.regs r := by
  unfold tauStep V5.Core.tauStep out at ht
  rw [hf, hc] at ht; simp only at ht
  cases hg : guardHolds t ins.guard with
  | error e => rw [hg] at ht; cases ht
  | ok b =>
    rw [hg] at ht
    cases b with
    | false =>
      simp only [Option.some.injEq] at ht; subst ht; exact ⟨rfl, hf, fun _ _ => rfl⟩
    | true =>
      simp only [hl, ↓reduceIte] at ht
      cases he : execLocalA A L g t ins.op with
      | error e => rw [he] at ht; cases ht
      | ok t' =>
        rw [he] at ht; simp only [Option.some.injEq] at ht; subst ht
        have fr := execLocalA_frame hA he hS
        refine ⟨?_, fr.fault.trans hf, fr.regs⟩
        rcases fr.pc with h | h
        · rw [h, nextPc_noJump hj]
        · exact absurd h (brx_noJump hj _)

private theorem run_frame {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    (hA : RulesFrame A) {rs : List Nat} :
    ∀ (n : Nat) (s : Nat) (ins : List Instr) (t t' : TState),
      (K.code.drop s).take n = ins → ins.length = n → frameB ins rs = true →
      (∀ i < n, Assumption.SegFreePc A (s + i)) → t.pc = s → t.fault = none →
      run K A L g n t = some t' → ∀ r ∈ rs, t'.regs r = t.regs r
  | 0, _, _, t, t', _, _, _, _, _, _, h => by
    simp only [run, V5.Core.run, Option.some.injEq] at h; subst h; intros; rfl
  | n + 1, s, ins, t, t', hcode, hlen, hB, hS, hpc, hf, h => by
    simp only [run, V5.Core.run] at h
    cases ht : V5.Core.tauStep K A L g t with
    | none => rw [ht] at h; cases h
    | some t1 =>
      rw [ht, Option.bind_some] at h
      have hs : s < K.code.length := by
        have := congrArg List.length hcode
        simp only [List.length_take, List.length_drop, hlen] at this; omega
      rw [List.drop_eq_getElem_cons hs, List.take_succ_cons] at hcode; subst hcode
      have hk : K.code[s]? = some K.code[s] := List.getElem?_eq_getElem hs
      simp only [frameB, List.all_cons, Bool.and_eq_true] at hB
      obtain ⟨⟨⟨hl, hj⟩, hw⟩, hB⟩ := hB
      have hS0 := hS 0 (by omega); rw [Nat.add_zero, ← hpc] at hS0
      have hk' : K.code[t.pc]? = some K.code[s] := by rw [hpc]; exact hk
      obtain ⟨hpc1, hf1, hfr⟩ := tau_frame hA hk' hl hj hS0 ht hf
      have ih := run_frame hA n (s + 1) _ t1 t' rfl
        (by simp only [List.length_cons] at hlen; omega) hB
        (fun i hi => by rw [Nat.add_assoc, Nat.add_comm 1 i]; exact hS (i + 1) (by omega))
        (by rw [hpc1, hpc]) hf1 h
      intro r hr
      rw [ih r hr, hfr r]
      have := List.all_eq_true.mp hw r hr; simpa using this

theorem SegD.frame {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    (hA : RulesFrame A) {n s b : Nat} {F G H : List (Nat × Value)} {C : Prop}
    {ins : List Instr} (h : SegD K A L g n s F b G C) (hcode : (K.code.drop s).take n = ins)
    (hlen : ins.length = n) (hB : frameB ins (H.map Prod.fst) = true)
    (hS : ∀ i < n, Assumption.SegFreePc A (s + i)) :
    SegD K A L g n s (F ++ H) b (G ++ H) C := by
  intro t ht
  have hF : At t s F := At.mono ht ((holds_append _ _ _).mp ht.2.2.2.2).1
  refine ⟨fun hc => ?_, (h t hF).2⟩
  obtain ⟨t', hr, ht'⟩ := (h t hF).1 hc
  refine ⟨t', hr, ht'.1, ht'.2.1, ht'.2.2.1, ht'.2.2.2.1,
    (holds_append _ _ _).mpr ⟨ht'.2.2.2.2, ?_⟩⟩
  have hH := ((holds_append _ _ _).mp ht.2.2.2.2).2
  have hfr := run_frame hA n s ins t t' hcode hlen hB hS ht.1 ht.2.2.2.1 hr
  refine holds_of_mem fun r v hrv => ?_
  rw [hfr r (List.mem_map_of_mem (f := Prod.fst) hrv)]
  exact holds_mem hH hrv

@[expose] def valueEx (base : Nat → Value) (ex : List (Nat × Value)) (r : Nat) : Value :=
  (ex.lookup r).getD (base r)

theorem lookup_of_mem_keys {ys : List (Nat × Value)} {r : Nat} (h : r ∈ ys.map Prod.fst) :
    ∃ v, ys.lookup r = some v := by
  induction ys with
  | nil => cases h
  | cons p ys ih =>
    obtain ⟨k, w⟩ := p
    simp only [List.map_cons, List.mem_cons] at h
    simp only [List.lookup]
    by_cases hk : r = k
    · subst hk; exact ⟨w, by simp⟩
    · have : (r == k) = false := beq_false_of_ne hk
      rw [this]; exact ih (h.resolve_left hk)

theorem setRegs_skel (t : TState) : ∀ (rs : List Nat) (vs : List Value),
    (setRegs t rs vs).pc = t.pc ∧ (setRegs t rs vs).sub = t.sub ∧
      (setRegs t rs vs).acc = t.acc ∧ (setRegs t rs vs).fault = t.fault
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | _ :: _, [] => ⟨rfl, rfl, rfl, rfl⟩
  | r :: rs, v :: vs => setRegs_skel (setReg t r v) rs vs

abbrev matrixVals := PTX.V5.Step.matrixVals
abbrev matrixVals_length := @PTX.V5.Step.matrixVals_length
abbrev matrixVals_x4 := @PTX.V5.Step.matrixVals_x4
abbrev matrixVals_x1 := @PTX.V5.Step.matrixVals_x1
abbrev matrixVals_get := @PTX.V5.Step.matrixVals_get
abbrev ownBytes := PTX.V5.Step.ownBytes
abbrev rowVals := PTX.V5.Step.rowVals
abbrev reduceOption_all := @PTX.V5.Step.reduceOption_all
abbrev laneOf_lt_rows := @PTX.V5.Step.laneOf_lt_rows
theorem afterMatrix_ok {t : TState} {w : Nat} {ds : List Nat} {recv : List (Option Byte)}
    {vs : List Value} (h : matrixVals w ds.length recv = .ok vs) :
    afterMatrix t w ds recv = PTX.next (setRegs { t with sub := 0, acc := [] } ds vs) :=
  V5.Step.afterMatrix_ok h
theorem afterMatrix_fault {t : TState} {w : Nat} {ds : List Nat} {recv : List (Option Byte)}
    {f : Fault} (h : matrixVals w ds.length recv = .error f) :
    afterMatrix t w ds recv = { t with fault := some f } :=
  V5.Step.afterMatrix_fault (t := t) h

@[expose] def matrixDstBits : MatrixOp → Nat
  | .mma s => MmaSpec.regBits s.types.d
  | _ => 32

theorem Code.at_afterMatrix {t : TState} {s : Nat} {F : List (Nat × Value)} {ds : List Nat}
    {vs : List Value} (hpc : t.pc = s) (hfault : t.fault = none) (hF : Holds t.regs F)
    (hnd : ds.Nodup) :
    At (PTX.next (setRegs { t with sub := 0, acc := [] } ds vs)) (s + 1)
      (Code.vecFacts ds vs F) := by
  have hsk := setRegs_skel { t with sub := 0, acc := [] } ds vs
  refine ⟨?_, hsk.2.1, hsk.2.2.1, ?_, ?_⟩
  · show (setRegs { t with sub := 0, acc := [] } ds vs).pc + 1 = s + 1
    rw [hsk.1]; exact congrArg (· + 1) hpc
  · show (setRegs { t with sub := 0, acc := [] } ds vs).fault = none
    rw [hsk.2.2.2]; exact hfault
  · exact Code.holds_vecFacts (t := { t with sub := 0, acc := [] }) hnd hF

theorem afterStore_last {t : TState} {srcs : List Opnd} (h : ¬ t.sub + 1 < srcs.length) :
    afterStore t srcs = { t with pc := t.pc + 1, sub := 0 } := by
  simp [afterStore, h]

theorem fires_st {A : List Assumption} {L : Launch} {g : Nat} {t u : TState} {m : MemAccess}
    {pc : Nat} {e : Event} (hk : m.kind = .store)
    (hf : Fires pc (eventTmpl A L g t (.mem m)) e (some u)) :
    ∃ r bs, e = ⟨pc, .wr r bs⟩ ∧ u = afterStore t m.srcs :=
  V5.Core.fires_st hk hf

@[expose] def okVal (dflt : Value) : Exec Value → Value
  | .ok v => v
  | .error _ => dflt

theorem okVal_of_ok {dflt v : Value} {e : Exec Value} (h : e = .ok v) : okVal dflt e = v := by
  rw [h]; rfl

@[expose] def coreFloat (f : FloatInstr) (vs : List Value) : Exec Value := do
  let outs ← (List.range f.ty.lanes).mapM fun j => do
    let xs ← vs.mapM fun v => classify f.ty.fmt (floatLane f.ty v j)
    match f.lane xs with
    | some o => pure o
    | none => throw .noRule
  match outs with
  | [.val v] => pure (v.toValue f.ty.fmt)
  | [.val v0, .val v1] => pure (.pair (v0.toValue f.ty.fmt) (v1.toValue f.ty.fmt))
  | _ => throw .noRule

@[expose] def OpndIs (L : Launch) (g : Nat) (t : TState) (o : Opnd) (v : Value) : Prop :=
  readValue L g t 32 o = .ok v ∧ readERealOpnd t .f32 o = readEReal .f32 v

theorem OpndIs.reg {L : Launch} {g : Nat} {t : TState} {r : Nat} {v : Value}
    (h : t.regs r = some v) : OpndIs L g t (.reg r) v :=
  ⟨by simp [readValue, readReg, h, pure, Except.pure], V5.Step.readERealOpnd_reg h⟩

theorem OpndIs.imm {L : Launch} {g : Nat} {t : TState} {b : Nat} :
    OpndIs L g t (.f32imm b) (.bits 32 (BitVec.ofNat 64 b)) :=
  ⟨rfl, rfl⟩

abbrev ty1 (fmt : FloatFmt) : FTy := { fmt := fmt, lanes := 1 }
abbrev fmaI (rnd : FloatRound) (fz : Bool) : FloatInstr :=
  { op := .fma, ty := ty1 .f32, rnd := some rnd, ftz := fz, dsts := [], srcs := [] }
abbrev addI (fz : Bool) : FloatInstr :=
  { op := .add, ty := ty1 .f32, ftz := fz, dsts := [], srcs := [] }
abbrev mulI (fz : Bool) : FloatInstr :=
  { op := .mul, ty := ty1 .f32, ftz := fz, dsts := [], srcs := [] }
abbrev subI (fz : Bool) : FloatInstr :=
  { op := .sub, ty := ty1 .f32, ftz := fz, dsts := [], srcs := [] }
abbrev ex2I (fz : Bool) : FloatInstr :=
  { op := .ex2, ty := ty1 .f32, mode := .approx, ftz := fz, dsts := [], srcs := [] }
abbrev rcpI (fz : Bool) : FloatInstr :=
  { op := .rcp, ty := ty1 .f32, mode := .approx, ftz := fz, dsts := [], srcs := [] }

abbrev DeclineAt := PTX.V5.Step.DeclineAt
abbrev ApproxAt := PTX.V5.Step.ApproxAt
abbrev ApproxDeclineAt := PTX.V5.Step.ApproxDeclineAt

theorem declineAt_head {name why : String} {s : IdealScope} {A' : List Assumption}
    {f : FloatForm} {L : Launch} {g : Nat} {t : TState}
    (hL : ∀ a ∈ A', ∀ op, FloatForm.ofOp op = some f → a.localRule L g t op = none)
    (hS : SegFreePc A' t.pc) : DeclineAt (idealReal name s why :: A') f L g t := by
  intro op hf hn
  have hA : V5.Core.SegFreeAt (idealReal name s why :: A') L g t := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · exact hS.at rfl a ha
  rw [hA.exec]
  have hhead : (idealReal name s why).localRule L g t op = none := by
    simp only [idealReal, hf, hn]; split_ifs <;> rfl
  simp only [execLocalRule, List.findSome?_cons, hhead]
  have htail : A'.findSome? (fun a => a.localRule L g t op) = none := by
    clear hA hhead
    induction A' with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.findSome?_cons, hL b (by simp) op hf]
      exact ih (fun a ha => hL a (List.mem_cons_of_mem _ ha)) hS.tail
  rw [htail]

theorem readERealOpnd_reg {t : TState} {fmt : FloatFmt} {r : Nat} {v : Value}
    (h : t.regs r = some v) : readERealOpnd t fmt (.reg r) = readEReal fmt v :=
  V5.Step.readERealOpnd_reg h

theorem bindRead_ok {α β : Type} {x : Option (Exec α)} {k : α → Option (Exec β)} {v : β}
    (h : bindRead x k = some (.ok v)) : ∃ a, x = some (.ok a) ∧ k a = some (.ok v) := by
  cases hx : x with
  | none => rw [hx] at h; cases h
  | some r =>
    cases r with
    | error e => rw [hx] at h; cases h
    | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

theorem exec_bind_ok {α β : Type} {x : Exec α} {f : α → Exec β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem floatForm_none_of_approx {op : Op} {f : ApproxForm} (h : ApproxForm.ofOp op = some f) :
    FloatForm.ofOp op = none := by
  cases op with
  | float fi =>
    simp only [ApproxForm.ofOp] at h
    split_ifs at h
    rcases hop : fi.op <;> simp [hop] at h <;> simp [FloatForm.ofOp, hop]
  | _ => simp [ApproxForm.ofOp] at h

theorem approxForm_none_of_float {op : Op} {f : FloatForm} (h : FloatForm.ofOp op = some f) :
    ApproxForm.ofOp op = none := by
  cases hA : ApproxForm.ofOp op with
  | none => rfl
  | some f' => rw [floatForm_none_of_approx hA] at h; cases h

@[expose] def finiteVal (v : Value) : Option (Exec ℝ) :=
  bindRead (readEReal .f32 v) fun x => if x = ⊤ ∨ x = ⊥ then none else some (pure x.toReal)

theorem finiteVal_of {v : Value} {x : ℝ} (h : valFloat .f32 v = .ok x) :
    finiteVal v = some (.ok x) := by
  simp [finiteVal, V5.Step.readEReal_of_valFloat h, bindRead, pure, Except.pure]

theorem readFinite_of {t : TState} {a : Opnd} {v : Value}
    (h : readERealOpnd t .f32 a = readEReal .f32 v) :
    readFinite t .f32 a = finiteVal v := by
  simp only [readFinite, finiteVal, h]

@[expose] def pairRead (v : Value) : Option (Exec (EReal × EReal)) :=
  if v.bytes = 8 then
    let (lo, hi) := splitValue 64 v
    bindRead (readEReal .f32 lo) fun x0 =>
      bindRead (readEReal .f32 hi) fun x1 => some (pure (x0, x1))
  else some (throw .typeMismatch)

@[expose] def idealVal (f : FloatInstr) (vs : List Value) : Option (Exec Value) :=
  match f.op, f.ty, vs with
  | .fma, ⟨.f32, 1⟩, [va, vb, vc] =>
    bindRead (readEReal .f32 va) fun x => bindRead (readEReal .f32 vb) fun y =>
      bindRead (readEReal .f32 vc) fun z =>
        ((mulEReal x y).bind fun p => addEReal p z).map fun r => pure (erealValue .f32 r)
  | .add, ⟨.f32, 1⟩, [va, vb] =>
    bindRead (readEReal .f32 va) fun x => bindRead (readEReal .f32 vb) fun y =>
      (addEReal x y).map fun r => pure (erealValue .f32 r)
  | .mul, ⟨.f32, 2⟩, [va, vb] =>
    bindRead (pairRead va) fun (x0, x1) => bindRead (pairRead vb) fun (y0, y1) =>
      match mulEReal x0 y0, mulEReal x1 y1 with
      | some r0, some r1 => some (pure (.pair (erealValue .f32 r0) (erealValue .f32 r1)))
      | _, _ => none
  | _, _, _ => none

@[irreducible] def floatE (f : FloatInstr) (vs : List Value) : Exec Value :=
  match idealVal f vs with
  | some r => r
  | none => coreFloat f vs

@[expose] def idealMul (va vb : Value) : Option (Exec Value) :=
  bindRead (readEReal .f32 va) fun x => bindRead (readEReal .f32 vb) fun y =>
    (mulEReal x y).map fun r => pure (erealValue .f32 r)

@[expose] def idealSub (va vb : Value) : Option (Exec Value) :=
  bindRead (readEReal .f32 va) fun x => bindRead (readEReal .f32 vb) fun y =>
    (addEReal x (-y)).map fun r => pure (erealValue .f32 r)

@[expose] def ex2Val (va : Value) : Option (Exec Value) :=
  bindRead (finiteVal va) fun x => some (pure (.float .f32 (Real.rpow 2 x)))

@[expose] def rcpVal (va : Value) : Option (Exec Value) :=
  bindRead (finiteVal va) fun x =>
    some (if x = 0 then throw .badValue else pure (.float .f32 (1 / x)))

@[irreducible] def mulE (fz : Bool) (va vb : Value) : Exec Value :=
  match idealMul va vb with | some r => r | none => coreFloat (mulI fz) [va, vb]

@[irreducible] def subE (fz : Bool) (va vb : Value) : Exec Value :=
  match idealSub va vb with | some r => r | none => coreFloat (subI fz) [va, vb]

@[irreducible] def ex2E (fz : Bool) (va : Value) : Exec Value :=
  match ex2Val va with | some r => r | none => coreFloat (ex2I fz) [va]

@[irreducible] def rcpE (fz : Bool) (va : Value) : Exec Value :=
  match rcpVal va with | some r => r | none => coreFloat (rcpI fz) [va]

local macro "core_float_step" : tactic => `(tactic|
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat, ty1,
    FloatFmt.bytes, floatLane, bind, Except.bind, Except.map, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw, *])

theorem execLocal_fma_core {L : Launch} {g : Nat} {t : TState} {rnd : FloatRound} {fz : Bool}
    {d : Nat} {a b c : Opnd} {va vb vc : Value} (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb)
    (hc : OpndIs L g t c vc) :
    execLocal L g t (.float { fmaI rnd fz with dsts := [some d], srcs := [a, b, c] }) =
      (coreFloat (fmaI rnd fz) [va, vb, vc]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { fmaI rnd fz with dsts := [some d], srcs := [a, b, c] } =
      FloatInstr.lane (fmaI rnd fz) := rfl
  obtain ⟨ha, -⟩ := ha; obtain ⟨hb, -⟩ := hb; obtain ⟨hc, -⟩ := hc
  cases hxa : classify .f32 va with
  | error e => core_float_step
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float_step
  | ok xb =>
  cases hxc : classify .f32 vc with
  | error e => core_float_step
  | ok xc =>
  cases hlane : FloatInstr.lane (fmaI rnd fz) [xa, xb, xc] with
  | none => core_float_step
  | some o => cases o <;> core_float_step

private theorem execLocal_add_core {L : Launch} {g : Nat} {t : TState} {fz : Bool} {d : Nat}
    {a b : Opnd} {va vb : Value} (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocal L g t (.float { addI fz with dsts := [some d], srcs := [a, b] }) =
      (coreFloat (addI fz) [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { addI fz with dsts := [some d], srcs := [a, b] } =
      FloatInstr.lane (addI fz) := rfl
  obtain ⟨ha, -⟩ := ha; obtain ⟨hb, -⟩ := hb
  cases hxa : classify .f32 va with
  | error e => core_float_step
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float_step
  | ok xb =>
  cases hlane : FloatInstr.lane (addI fz) [xa, xb] with
  | none => core_float_step
  | some o => cases o <;> core_float_step

private theorem execLocal_mul_core {L : Launch} {g : Nat} {t : TState} {fz : Bool} {d : Nat}
    {a b : Opnd} {va vb : Value} (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocal L g t (.float { mulI fz with dsts := [some d], srcs := [a, b] }) =
      (coreFloat (mulI fz) [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { mulI fz with dsts := [some d], srcs := [a, b] } =
      FloatInstr.lane (mulI fz) := rfl
  obtain ⟨ha, -⟩ := ha; obtain ⟨hb, -⟩ := hb
  cases hxa : classify .f32 va with
  | error e => core_float_step
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float_step
  | ok xb =>
  cases hlane : FloatInstr.lane (mulI fz) [xa, xb] with
  | none => core_float_step
  | some o => cases o <;> core_float_step

private theorem execLocal_sub_core {L : Launch} {g : Nat} {t : TState} {fz : Bool} {d : Nat}
    {a b : Opnd} {va vb : Value} (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocal L g t (.float { subI fz with dsts := [some d], srcs := [a, b] }) =
      (coreFloat (subI fz) [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { subI fz with dsts := [some d], srcs := [a, b] } =
      FloatInstr.lane (subI fz) := rfl
  obtain ⟨ha, -⟩ := ha; obtain ⟨hb, -⟩ := hb
  cases hxa : classify .f32 va with
  | error e => core_float_step
  | ok xa =>
  cases hxb : classify .f32 vb with
  | error e => core_float_step
  | ok xb =>
  cases hlane : FloatInstr.lane (subI fz) [xa, xb] with
  | none => core_float_step
  | some o => cases o <;> core_float_step

private theorem execLocal_ex2_core {L : Launch} {g : Nat} {t : TState} {fz : Bool} {d : Nat}
    {a : Opnd} {va : Value} (ha : OpndIs L g t a va) :
    execLocal L g t (.float { ex2I fz with dsts := [some d], srcs := [a] }) =
      (coreFloat (ex2I fz) [va]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { ex2I fz with dsts := [some d], srcs := [a] } =
      FloatInstr.lane (ex2I fz) := rfl
  obtain ⟨ha, -⟩ := ha
  cases hxa : classify .f32 va with
  | error e => core_float_step
  | ok xa =>
  cases hlane : FloatInstr.lane (ex2I fz) [xa] with
  | none => core_float_step
  | some o => cases o <;> core_float_step

private theorem execLocal_rcp_core {L : Launch} {g : Nat} {t : TState} {fz : Bool} {d : Nat}
    {a : Opnd} {va : Value} (ha : OpndIs L g t a va) :
    execLocal L g t (.float { rcpI fz with dsts := [some d], srcs := [a] }) =
      (coreFloat (rcpI fz) [va]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { rcpI fz with dsts := [some d], srcs := [a] } =
      FloatInstr.lane (rcpI fz) := rfl
  obtain ⟨ha, -⟩ := ha
  cases hxa : classify .f32 va with
  | error e => core_float_step
  | ok xa =>
  cases hlane : FloatInstr.lane (rcpI fz) [xa] with
  | none => core_float_step
  | some o => cases o <;> core_float_step

theorem exec_mulE {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    (hI : IdealAt A (.mul .f32) L g t) (hD : DeclineAt A (.mul .f32) L g t) {fz : Bool} {d : Nat}
    {a b : Opnd} {va vb : Value} (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocalA A L g t (.float { mulI fz with dsts := [some d], srcs := [a, b] }) =
      (mulE fz va vb).map fun v => PTX.next (setReg t d v) := by
  have hf : FloatForm.ofOp (.float { mulI fz with dsts := [some d], srcs := [a, b] }) =
      some (.mul .f32) := by simp [FloatForm.ofOp]
  have hi : execIdealFloat L g t (.float { mulI fz with dsts := [some d], srcs := [a, b] }) =
      (idealMul va vb).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealMul, ha.2, hb.2, V5.Step.bindRead_map, Option.map_map,
      Function.comp_def, Except.map, pure, Except.pure]
  unfold mulE
  cases hv : idealMul va vb with
  | none => rw [hD _ hf (by rw [hi, hv]; rfl), execLocal_mul_core ha hb]
  | some r => rw [hI _ hf _ (by rw [hi, hv]; rfl)]

theorem exec_subE {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    (hI : IdealAt A (.subRn .f32) L g t) (hD : DeclineAt A (.subRn .f32) L g t) {fz : Bool}
    {d : Nat} {a b : Opnd} {va vb : Value} (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocalA A L g t (.float { subI fz with dsts := [some d], srcs := [a, b] }) =
      (subE fz va vb).map fun v => PTX.next (setReg t d v) := by
  have hf : FloatForm.ofOp (.float { subI fz with dsts := [some d], srcs := [a, b] }) =
      some (.subRn .f32) := by simp [FloatForm.ofOp]
  have hi : execIdealFloat L g t (.float { subI fz with dsts := [some d], srcs := [a, b] }) =
      (idealSub va vb).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealSub, ha.2, hb.2, V5.Step.bindRead_map, Option.map_map,
      Function.comp_def, Except.map, pure, Except.pure]
  unfold subE
  cases hv : idealSub va vb with
  | none => rw [hD _ hf (by rw [hi, hv]; rfl), execLocal_sub_core ha hb]
  | some r => rw [hI _ hf _ (by rw [hi, hv]; rfl)]

theorem exec_addE_at {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    (hI : IdealAt A (.add .f32) L g t) (hD : DeclineAt A (.add .f32) L g t) {fz : Bool} {d : Nat}
    {a b : Opnd} {va vb : Value} (ha : OpndIs L g t a va) (hb : OpndIs L g t b vb) :
    execLocalA A L g t (.float { addI fz with dsts := [some d], srcs := [a, b] }) =
      (floatE (addI fz) [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hf : FloatForm.ofOp (.float { addI fz with dsts := [some d], srcs := [a, b] }) =
      some (.add .f32) := by simp [FloatForm.ofOp]
  have hi : execIdealFloat L g t (.float { addI fz with dsts := [some d], srcs := [a, b] }) =
      (idealVal (addI fz) [va, vb]).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execIdealFloat, idealVal, ha.2, hb.2, V5.Step.bindRead_map, Option.map_map,
      Function.comp_def, Except.map, pure, Except.pure]
  unfold floatE
  cases hv : idealVal (addI fz) [va, vb] with
  | none => rw [hD _ hf (by rw [hi, hv]; rfl), execLocal_add_core ha hb]
  | some r => rw [hI _ hf _ (by rw [hi, hv]; rfl)]

theorem exec_ex2E {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    (hA : ApproxAt A (.ex2 .f32) L g t) (hD : ApproxDeclineAt A (.ex2 .f32) L g t)
    {fz : Bool} {d : Nat} {a : Opnd} {va : Value} (ha : OpndIs L g t a va) :
    execLocalA A L g t (.float { ex2I fz with dsts := [some d], srcs := [a] }) =
      (ex2E fz va).map fun v => PTX.next (setReg t d v) := by
  have hf : ApproxForm.ofOp (.float { ex2I fz with dsts := [some d], srcs := [a] }) =
      some (.ex2 .f32) := by simp [ApproxForm.ofOp]
  have hI : execApproxExact t (.float { ex2I fz with dsts := [some d], srcs := [a] }) =
      (ex2Val va).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execApproxExact, ex2Val, readFinite_of ha.2, V5.Step.bindRead_map]
    rcases finiteVal va with _ | (e | x) <;> rfl
  unfold ex2E
  cases hv : ex2Val va with
  | none => rw [hD _ hf (by rw [hI, hv]; rfl), execLocal_ex2_core ha]
  | some r => rw [hA _ hf _ (by rw [hI, hv]; rfl)]

theorem exec_rcpE {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    (hA : ApproxAt A (.rcp .f32) L g t) (hD : ApproxDeclineAt A (.rcp .f32) L g t)
    {fz : Bool} {d : Nat} {a : Opnd} {va : Value} (ha : OpndIs L g t a va) :
    execLocalA A L g t (.float { rcpI fz with dsts := [some d], srcs := [a] }) =
      (rcpE fz va).map fun v => PTX.next (setReg t d v) := by
  have hf : ApproxForm.ofOp (.float { rcpI fz with dsts := [some d], srcs := [a] }) =
      some (.rcp .f32) := by simp [ApproxForm.ofOp]
  have hI : execApproxExact t (.float { rcpI fz with dsts := [some d], srcs := [a] }) =
      (rcpVal va).map (Except.map fun v => PTX.next (setReg t d v)) := by
    simp only [execApproxExact, rcpVal, readFinite_of ha.2, V5.Step.bindRead_map]
    rcases finiteVal va with _ | (e | x)
    · rfl
    · rfl
    simp only [bindRead]; split_ifs <;> rfl
  unfold rcpE
  cases hv : rcpVal va with
  | none => rw [hD _ hf (by rw [hI, hv]; rfl), execLocal_rcp_core ha]
  | some r => rw [hA _ hf _ (by rw [hI, hv]; rfl)]

theorem mulE_fin {fz : Bool} {va vb : Value} {x y : ℝ}
    (hx : valFloat .f32 va = .ok x) (hy : valFloat .f32 vb = .ok y) :
    mulE fz va vb = .ok (.float .f32 (x * y)) := by
  have hm : mulEReal (x : EReal) (y : EReal) = some ((x * y : ℝ) : EReal) :=
    V5.Step.mulEReal_coe x y
  unfold mulE
  simp only [idealMul, V5.Step.readEReal_of_valFloat hx, V5.Step.readEReal_of_valFloat hy,
    bindRead, hm, Option.map_some, V5.Step.erealValue_coe, V5.Core.f32, pure, Except.pure]

theorem floatE_add_fin {fz : Bool} {va vb : Value} {x y : ℝ}
    (hx : valFloat .f32 va = .ok x) (hy : valFloat .f32 vb = .ok y) :
    floatE (addI fz) [va, vb] = .ok (.float .f32 (x + y)) := by
  have ha : addEReal (x : EReal) (y : EReal) = some ((x + y : ℝ) : EReal) :=
    V5.Step.addEReal_coe x y
  unfold floatE
  simp only [idealVal, ty1, V5.Step.readEReal_of_valFloat hx,
    V5.Step.readEReal_of_valFloat hy, bindRead, ha, Option.map_some, V5.Step.erealValue_coe,
    V5.Core.f32, pure, Except.pure]

theorem floatE_fma_fin {rnd : FloatRound} {fz : Bool} {va vb vc : Value} {x y z : ℝ}
    (hx : valFloat .f32 va = .ok x) (hy : valFloat .f32 vb = .ok y)
    (hz : valFloat .f32 vc = .ok z) :
    floatE (fmaI rnd fz) [va, vb, vc] = .ok (.float .f32 (x * y + z)) := by
  have hm : mulEReal (x : EReal) (y : EReal) = some ((x * y : ℝ) : EReal) :=
    V5.Step.mulEReal_coe x y
  have ha : addEReal ((x * y : ℝ) : EReal) (z : EReal) = some ((x * y + z : ℝ) : EReal) :=
    V5.Step.addEReal_coe (x * y) z
  unfold floatE
  simp only [idealVal, ty1, V5.Step.readEReal_of_valFloat hx,
    V5.Step.readEReal_of_valFloat hy, V5.Step.readEReal_of_valFloat hz, bindRead, hm, ha,
    Option.bind_some, Option.map_some, V5.Step.erealValue_coe, V5.Core.f32, pure, Except.pure]

theorem rcpE_fin {fz : Bool} {va : Value} {x : ℝ} (hx : valFloat .f32 va = .ok x) (h0 : x ≠ 0) :
    rcpE fz va = .ok (.float .f32 (1 / x)) := by
  simp [rcpE, rcpVal, finiteVal_of hx, bindRead, h0, pure, Except.pure]

theorem ex2E_fin {fz : Bool} {va : Value} {x : ℝ} (hx : valFloat .f32 va = .ok x) :
    ex2E fz va = .ok (.float .f32 (Real.rpow 2 x)) := by
  simp [ex2E, ex2Val, finiteVal_of hx, bindRead, pure, Except.pure]

theorem subE_fin {fz : Bool} {va vb : Value} {x y : ℝ}
    (hx : valFloat .f32 va = .ok x) (hy : valFloat .f32 vb = .ok y) :
    subE fz va vb = .ok (.float .f32 (x - y)) := by
  have ha : addEReal (x : EReal) (-(y : EReal)) = some ((x - y : ℝ) : EReal) := by
    simpa [sub_eq_add_neg] using V5.Step.addEReal_coe x (-y)
  unfold subE
  simp only [idealSub, V5.Step.readEReal_of_valFloat hx, V5.Step.readEReal_of_valFloat hy,
    bindRead, ha, Option.map_some, V5.Step.erealValue_coe, V5.Core.f32, pure, Except.pure]

@[expose] def CoreMoves (A : List Assumption) : Prop :=
  ∀ (m : MoveInstr) (L : Launch) (g : Nat) (t : TState),
    ∀ a ∈ A, a.localRule L g t (.move m) = none

@[expose] def unpackE (w : Nat) (v : Value) : Exec (Value × Value) :=
  if v.bytes = w / 8 ∧ (splitValue w v).1.bytes = w / 16 ∧ (splitValue w v).2.bytes = w / 16
  then .ok (splitValue w v) else .error .typeMismatch

theorem unpackE_eq {w : Nat} {v : Value} {x : Value × Value} (h : unpackE w v = .ok x) :
    x = splitValue w v := by
  simp only [unpackE] at h; split_ifs at h
  exact (Option.some.inj (by simpa using h)).symm

theorem exec_unpackE {A : List Assumption} {L : Launch} {g : Nat} (hM : CoreMoves A)
    (hS : NoSegments A) {t : TState} {w lo hi a : Nat} {v : Value} (hw : w = 32 ∨ w = 64)
    (ha : t.regs a = some v) :
    execLocalA A L g t (.move ⟨.unpack, .int .b w, [some lo, some hi], [.reg a]⟩) =
      (unpackE w v).map fun p => PTX.next (setReg (setReg t lo p.1) hi p.2) := by
  rw [V5.Cert.execLocalA_of_noSeg_noRule hS.segFreeAt (hM _ L g t)]
  rcases hw with rfl | rfl
  · by_cases h1 : v.bytes = 4 <;>
    by_cases h2 : (splitValue 32 v).1.bytes = 2 ∧ (splitValue 32 v).2.bytes = 2 <;>
    simp [execLocal, Op.rule, MoveInstr.rule, execMove, DType.width, readValue, readReg, ha,
      h1, h2, unpackE, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, Except.map]
  · by_cases h1 : v.bytes = 8 <;>
    by_cases h2 : (splitValue 64 v).1.bytes = 4 ∧ (splitValue 64 v).2.bytes = 4 <;>
    simp [execLocal, Op.rule, MoveInstr.rule, execMove, DType.width, readValue, readReg, ha,
      h1, h2, unpackE, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, Except.map]

@[expose] def AdvancesOp : Op → Prop
  | .mbarInit .. | .fence .. | .fenceMbarInit | .cluster .. | .setMaxReg .. => True
  | .cpBulk c => c.multicast = none
  | .cpTensor _ _ _ _ _ _ _ _ none _ _ => True
  | .warp ⟨.barWarp, _, _, _, _⟩ => True
  | .mbarArrive _ _ _ _ _ _ _ none => True
  | _ => False

private theorem ofExec_next {t : TState} {r : Exec Tmpl}
    (h : EventFrame.AllOk (EventFrame.CallbackFrame (· = next t)) r) :
    EventFrame.CallbackFrame (· = next t) (ofExec r) :=
  EventFrame.ofExec_frame h

private theorem tmaTmpl_next {L : Launch} {g : Nat} {t : TState} {op : Op} (h : AdvancesOp op) :
    EventFrame.CallbackFrame (· = next t) (tmaTmpl L g t op) := by
  cases op
  case warp w => exact True.intro
  case cpBulk c =>
    simp only [AdvancesOp] at h
    simp only [tmaTmpl, bulkCopyTmpl, h]
    apply ofExec_next
    repeat' first
      | rfl
      | exact True.intro
      | (apply EventFrame.allOk_bind; intro v)
      | (split; try simp_all)
  all_goals (try (revert h; cases ‹Option Nat› <;> intro h))
  all_goals simp only [AdvancesOp] at h
  all_goals simp only [tmaTmpl]
  all_goals first | rfl | exact True.intro | apply ofExec_next
  all_goals repeat' first
    | rfl
    | exact True.intro
    | (apply EventFrame.allOk_bind; intro v)
    | split

private theorem fenceTmpl_next {L : Launch} {g : Nat} {t : TState} {f : FenceInstr} :
    EventFrame.CallbackFrame (· = next t) (fenceTmpl L g t (.fence f)) := by
  cases f with
  | thread sem scope => rfl
  | proxy k order addr =>
    cases addr with
    | none => rfl
    | some a =>
      simp only [fenceTmpl]
      repeat' split
      all_goals first | rfl | exact True.intro

private theorem tensorTmpl_next {L : Launch} {g : Nat} {t : TState} {ca grp : Bool} {dst mb : Nat}
    {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode} {policy : Option Opnd} :
    EventFrame.CallbackFrame (· = next t)
      (tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm policy)) := by
  simp only [tensorTmpl]
  apply ofExec_next
  repeat' first
    | rfl
    | exact True.intro
    | (apply EventFrame.allOk_bind; intro v)
    | split

private theorem widen_next {A : List Assumption} {P : TState → Prop} {site : Nat} {m : Tmpl}
    (h : EventFrame.CallbackFrame P m) :
    EventFrame.CallbackFrame P (widenMbarScope A site m) := by
  unfold widenMbarScope
  split
  · cases m
    all_goals try exact h
    case arrive m tx t count release scope => cases release <;> cases scope <;> exact h
    case wait m parity k acquire scope => cases acquire <;> cases scope <;> exact h
  · exact h

theorem fires_next {A : List Assumption} {L : Launch} {g : Nat} {t u : TState} {op : Op}
    {pc : Nat} {e : Event} (h : AdvancesOp op)
    (hf : Fires pc (eventTmpl A L g t op) e (some u)) : u = next t := by
  have hm : EventFrame.CallbackFrame (· = next t) (eventTmpl A L g t op) := by
    cases op
    case warp w =>
      rcases w with ⟨⟨⟩, _, _, _, _⟩ <;> simp only [AdvancesOp] at h
      simp only [eventTmpl, warpTmpl]
      split <;> (try unfold warpBarTmpl) <;> (repeat' split) <;> first | rfl | trivial
    all_goals (try (revert h; cases ‹Option Nat› <;> intro h))
    all_goals simp only [AdvancesOp] at h
    all_goals simp only [eventTmpl]
    case cpTensor mc _ _ =>
      cases mc with
      | none => exact tensorTmpl_next
      | some _ => exact h.elim
    case cluster => rfl
    case setMaxReg => unfold SetMaxNReg.tmpl; split <;> first | rfl | trivial
    case fence f => exact fenceTmpl_next
    case cpBulk c => exact widen_next (tmaTmpl_next (by simp only [AdvancesOp]; exact h))
    all_goals exact widen_next (tmaTmpl_next (by simp [AdvancesOp]))
  exact EventFrame.callbackFrame_fires (P := (· = next t)) hm hf

theorem fires_wait {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {p base : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope} {e : Event}
    (hf : Fires t.pc (eventTmpl A L g t (.mbarWait p base off par acq sc)) e (some u)) :
    ∃ m parity ok scope, e = ⟨t.pc, .wait m parity ok acq scope⟩ ∧
      u = next (setReg t p (.pred ok)) := by
  simp only [eventTmpl, tmaTmpl] at hf
  have h1 : ∀ {tm : Tmpl}, Fires t.pc (widenMbarScope A t.pc tm) e (some u) →
      (∀ m parity k sc', tm = .wait m parity k acq sc' →
        ∃ ok scope, e = ⟨t.pc, .wait m parity ok acq scope⟩ ∧ u = k ok) →
      ∀ m parity k sc', tm = .wait m parity k acq sc' →
        ∃ ok scope, e = ⟨t.pc, .wait m parity ok acq scope⟩ ∧ u = k ok :=
    fun _ h => h
  cases hm : mbarLoc L g t base off with
  | error f =>
    simp only [hm, bind, Except.bind, ofExec, widenMbarScope, ite_self, Fires] at hf; simp at hf
  | ok m =>
    cases hp : readBits L g t 32 par with
    | error f =>
      simp only [hm, hp, bind, Except.bind, ofExec, widenMbarScope, ite_self, Fires] at hf
      simp at hf
    | ok pv =>
      simp only [hm, hp, bind, Except.bind, pure, Except.pure, ofExec, widenMbarScope] at hf
      split at hf
      · cases acq <;> cases sc <;> simp only [Fires] at hf <;>
        · obtain ⟨ok, rfl, hu⟩ := hf
          exact ⟨m, pv.toNat % 2, ok, _, rfl, Option.some.inj hu⟩
      · obtain ⟨ok, rfl, hu⟩ := hf
        exact ⟨m, pv.toNat % 2, ok, sc, rfl, Option.some.inj hu⟩

private theorem loadTmpl_cases {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {sp : Space} {w : Nat} {ds : List Nat} {base : Nat} {off : Int} :
    (∃ f, loadTmpl A L g t sp false w ds base off = .ub f) ∨
      ∃ a, loadTmpl A L g t sp false w ds base off = .read a (afterLoad t ds) := by
  unfold loadTmpl; split
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

theorem fires_load {A : List Assumption} {L : Launch} {g : Nat} {t u : TState} {a : MemAccess}
    {pc : Nat} {e : Event} (hk : a.kind = .load) (hnc : a.nc = false)
    (hf : Fires pc (eventTmpl A L g t (.mem a)) e (some u)) (he : a.ext = .same := by rfl) :
    ∃ r bs, e = ⟨pc, .rd r bs⟩ ∧ u = afterLoad t a.regs bs := by
  have hl : ∀ {sp base ds} {m : Tmpl},
      (∀ r k, loadTmpl A L g t sp false a.elem.width ds base a.addr.off = .read r k →
        m = .read r k ∨ ∃ r', m = .read r' k) →
      (∀ f, loadTmpl A L g t sp false a.elem.width ds base a.addr.off = .ub f → m = .ub f) →
      Fires pc m e (some u) → ∃ r bs, e = ⟨pc, .rd r bs⟩ ∧ u = afterLoad t ds bs := by
    intro sp base ds m hr hu hf
    rcases loadTmpl_cases (A := A) (L := L) (g := g) (t := t) (sp := sp) (w := a.elem.width)
      (ds := ds) (base := base) (off := a.addr.off) with ⟨f, h⟩ | ⟨r, h⟩
    · rw [hu f h] at hf; exact absurd hf.2 (by simp)
    · rcases hr r _ h with rfl | ⟨r', rfl⟩ <;>
        obtain ⟨bs, -, rfl, hu⟩ := hf <;> exact ⟨_, bs, rfl, Option.some.inj hu⟩
  have hacc : Fires pc (accessTmpl A L g t a) e (some u) →
      ∃ r bs, e = ⟨pc, .rd r bs⟩ ∧ u = afterLoad t a.regs bs := by
    intro hf
    rcases accessTmpl_load (A := A) (L := L) (g := g) (t := t) hk with
      ⟨f, h⟩ | ⟨r, -, -, h⟩ | ⟨r, k, hn, -⟩
    · rw [h] at hf; exact absurd hf.2 (by simp)
    · rw [h, he, afterAccessLoad_same] at hf
      obtain ⟨bs, -, rfl, hu⟩ := hf; exact ⟨_, bs, rfl, Option.some.inj hu⟩
    · simp [hnc] at hn
  have hnotAtomic : a.rule ≠ some .threadAtomic := by
    rw [MemAccess.rule, hk]
    repeat' split
    all_goals simp_all
  simp only [eventTmpl, memTmpl] at hf
  split at hf
  · rename_i r sp? ab sp base w hr hloc hbase
    split at hf
    · rename_i k s ds srcs d hk' hsem hregs; rw [hregs]
      refine hl (sp := sp) (base := base) (fun r k h => ?_) (fun f h => ?_) hf <;>
        simp only [acquireLoadTmpl, h]
      exact .inr ⟨_, rfl⟩
    · rename_i k s ds srcs hk' hsem; rw [hnc] at hf
      exact hl (sp := sp) (base := base) (fun r k h => .inl h) (fun f h => h) hf
    · rename_i k s ds srcs v hk' hsem hsrcs; exact absurd (hk.symm.trans hk') (by simp)
    · rename_i k s ds srcs hk' hsem; exact absurd (hk.symm.trans hk') (by simp)
    · exact hacc hf
  · rename_i r sp? ab hrule; exact absurd hrule hnotAtomic
  · split at hf
    · exact hacc hf
    · exact absurd hf.2 (by simp)

theorem fires_shfl {A : List Assumption} {L : Launch} {g : Nat} {t u : TState} {mode : ShflMode}
    {d : Nat} {p : Option Nat} {a b c mask : Opnd} {pc : Nat} {e : Event} {ty : Option DType}
    (hf : Fires pc (eventTmpl A L g t
      (.warp ⟨.shfl mode, ty, some d :: (p.map some).toList, [a, b, c], some mask⟩)) e
      (some u)) :
    ∃ av bv cv recv ok, e = ⟨pc, .shfl mode av bv cv recv ok⟩ ∧
      u = next (p.elim (setReg t d recv) fun p => setReg (setReg t d recv) p (.pred ok)) := by
  simp only [eventTmpl] at hf
  rcases warpTmpl_shfl (L := L) (g := g) (t := t) (mode := mode) (ty := ty) (d := d)
    (ps := (p.map some).toList) (a := a) (b := b) (c := c) (mask := mask) with h | h <;>
    rw [h] at hf
  swap
  · exact absurd hf.2 (by simp)
  have hp : (p.map some).toList.head?.join = p := by cases p <;> rfl
  rw [hp] at hf; simp only [shflTmpl] at hf
  split at hf
  · split_ifs at hf
    · obtain ⟨recv, ok, rfl, hu⟩ := hf
      refine ⟨_, _, _, recv, ok, rfl, ?_⟩
      obtain rfl := Option.some.inj hu; cases p <;> rfl
    all_goals simp [Fires] at hf
  all_goals simp [Fires] at hf

theorem fires_elect {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {dst : Option Nat} {p : Nat} {mask : Opnd} {pc : Nat} {e : Event} {ty : Option DType}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.elect, ty, [dst, some p], [], some mask⟩)) e
      (some u)) :
    ∃ mk inst leader, e = ⟨pc, .elect mk inst leader⟩ ∧
      u = next (setReg (dst.elim t fun d => setReg t d (.bits 32 (BitVec.ofNat 64 leader))) p
        (.pred (laneOf L g == leader))) := by
  simp only [eventTmpl, warpTmpl_elect, electTmpl] at hf
  split at hf
  · simp [Fires] at hf
  · split_ifs at hf
    · obtain ⟨inst, leader, rfl, hu⟩ := hf
      refine ⟨_, inst, leader, rfl, ?_⟩
      obtain rfl := Option.some.inj hu; cases dst <;> rfl
    · simp [Fires] at hf

theorem Code.fires_arrive_next {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {base : Nat} {off : Int} {tx count : Opnd} {cluster release : Bool} {scope : MbarScope}
    {state : Option Nat} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t
      (.mbarArrive base off tx count cluster release scope state)) e (some u)) :
    u = PTX.next (mbarStateDest t state) := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure] at hf
  cases hm : (if cluster then mbarClusterLoc L g t base off else mbarLoc L g t base off) with
  | error f =>
    cases cluster <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;>
      simp only [Bool.false_eq_true, ↓reduceIte, hm, ofExec, widenMbarScope, ite_self,
        Fires] at hf <;> simp at hf
  | ok m =>
    cases hb : readBits L g t 32 tx with
    | error f =>
      cases cluster <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;>
        simp only [Bool.false_eq_true, ↓reduceIte, hm, hb, ofExec, widenMbarScope, ite_self,
          Fires] at hf <;> simp at hf
    | ok bytes =>
      cases hn : readBits L g t 32 count with
      | error f =>
        cases cluster <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;>
          simp only [Bool.false_eq_true, ↓reduceIte, hm, hb, hn, ofExec, widenMbarScope,
            ite_self, Fires] at hf <;> simp at hf
      | ok n =>
        cases cluster <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;>
          simp only [Bool.false_eq_true, ↓reduceIte, hm, hb, hn, ofExec] at hf <;>
          cases release <;> cases scope <;> simp only [widenMbarScope] at hf <;>
          split_ifs at hf <;> exact Option.some.inj hf.2

theorem Code.step_ldv_mid {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {C : Code K A L g} {d : C.D} {dok : Value → C.D} {gd : Option (Nat × Bool)} {a : MemAccess}
    (hc0 : K.code[C.pc d]? = some ⟨gd, .mem a⟩) (hk : a.kind = .load) (hnc : a.nc = false)
    (he : a.ext = .same) (hsub : C.sub d + 1 < a.regs.length)
    (hok : ∀ x bs v, rebuild 3 bs = .ok v →
      C.next d ⟨C.pc d, .rd x bs⟩ = some (some (dok v)))
    (herr : ∀ x bs f, rebuild 3 bs = .error f → C.next d ⟨C.pc d, .rd x bs⟩ = none)
    (hpc : ∀ v, C.pc (dok v) = C.pc d) (hs : ∀ v, C.sub (dok v) = C.sub d + 1)
    (ha : ∀ v, C.acc (dok v) = C.acc d ++ [v]) (hF : ∀ v, C.facts (dok v) = C.facts d)
    (hinv : ∀ v, C.inv d → C.inv (dok v)) : C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  obtain ⟨x, bs, rfl, rfl⟩ := fires_load hk hnc hf he
  cases hv : rebuild 3 bs with
  | error f =>
    exact .inr ⟨herr x bs f hv, Machine.dead_of_fault (f := f) (by simp [afterLoad, hv])⟩
  | ok v =>
    have hm : t.sub + 1 < a.regs.length := by rw [h.2.1]; exact hsub
    have hu : afterLoad t a.regs bs = { t with sub := t.sub + 1, acc := t.acc ++ [v] } := by
      simp [afterLoad, hv, hm]
    rw [hu]
    refine .inl (.inr ⟨dok v, _, hok x bs v hv, .refl,
      ⟨?_, ?_, ?_, h.2.2.2.1, ?_⟩, hinv v hi⟩)
    · exact h.1.trans (hpc v).symm
    · show t.sub + 1 = C.sub (dok v); rw [h.2.1, hs]
    · show t.acc ++ [v] = C.acc (dok v); rw [h.2.2.1, ha]
    · rw [hF]; exact h.2.2.2.2

private theorem fires_matrix_rule {L : Launch} {g pc : Nat} {t u : TState} {e : Event}
    {i : MatrixInstr} (hf : Fires pc (matrixTmpl L g t i) e (some u)) :
    L.block % 32 = 0 ∧ i.rule = some (match i.op with
      | .mma _ => .threadMma
      | _ => .threadMatrix) := by
  unfold matrixTmpl at hf
  split at hf
  · rename_i hb
    split at hf
    all_goals first
      | exact absurd hf.2 (by simp)
      | (refine ⟨hb, ?_⟩; simp only [*])
  · exact absurd hf.2 (by simp)

theorem fires_matrix_recv {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {pc : Nat} {e : Event} {i : MatrixInstr} (hop : ∀ m, i.op ≠ .move m)
    (hf : Fires pc (eventTmpl A L g t (.matrix i)) e (some u)) :
    ∃ own recv, e = ⟨pc, .matrix i.op own recv⟩ ∧
      u = afterMatrix t (matrixDstBits i.op) i.dsts recv := by
  obtain ⟨hb, hr⟩ := fires_matrix_rule hf
  obtain ⟨op, sp, ad, ds, srcs⟩ := i
  cases op with
  | move m => exact absurd rfl (hop m)
  | mma s =>
    simp only [eventTmpl, matrixTmpl, hb, ↓reduceIte, hr] at hf
    cases hown : mmaOwn L g t s srcs with
    | error f => rw [hown] at hf; exact absurd hf.2 (by simp)
    | ok own =>
      rw [hown] at hf; obtain ⟨recv, rfl, hu⟩ := hf
      exact ⟨own, recv, rfl, Option.some.inj hu⟩
  | transpose =>
    simp only [MatrixInstr.rule] at hr
    split at hr
    · rename_i _ _ d a
      simp only [eventTmpl, matrixTmpl, hb, ↓reduceIte, MatrixInstr.rule] at hf
      cases hown : regBytes L g t 32 [a] with
      | error f => rw [hown] at hf; exact absurd hf.2 (by simp)
      | ok own =>
        rw [hown] at hf; obtain ⟨recv, rfl, hu⟩ := hf
        exact ⟨own, recv, rfl, Option.some.inj hu⟩
    · cases hr

theorem fires_ldmatrix_rd {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {pc : Nat} {e : Event} {i : MatrixInstr} {m : MatrixMove} (hop : i.op = .move m)
    (hst : m.store = false) (hsup : laneOf L g < m.num * m.rows) (hs : t.sub = 0)
    (hf : Fires pc (eventTmpl A L g t (.matrix i)) e (some u)) :
    ∃ loc bs, matrixRowLoc L g t i = .ok loc ∧ bs.length = 16 ∧
      e = ⟨pc, .rd { loc := loc, size := 16 } bs⟩ ∧
      u = if bs.all Option.isSome = true then { t with sub := 1, acc := rowVals bs }
        else { t with fault := some .uninitialized } := by
  obtain ⟨hb, hr⟩ := fires_matrix_rule hf
  obtain ⟨op, sp, ad, ds, srcs⟩ := i
  dsimp only at hop; subst hop
  simp only [eventTmpl, matrixTmpl, hb, ↓reduceIte, hr, matrixMoveTmpl, hst,
    Bool.false_eq_true, ↓reduceIte, hsup, hs, and_self] at hf
  cases hloc : matrixRowLoc L g t ⟨.move m, sp, ad, ds, srcs⟩ with
  | error f => rw [hloc] at hf; exact absurd hf.2 (by simp)
  | ok loc =>
    rw [hloc] at hf
    obtain ⟨bs, hl, rfl, hu⟩ := hf
    refine ⟨loc, bs, rfl, hl, rfl, ?_⟩
    have hl' : bs.length = 16 := hl
    rw [Option.some.inj hu]; simp only [hl', true_and, rowVals, V5.Step.rowVals, hs]

theorem Code.step_ldmatrix_rd {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {C : Code K A L g} {d : C.D} {nv : List (Option Byte) → Option (Option C.D)}
    {gd : Option (Nat × Bool)} {i : MatrixInstr} {m : MatrixMove}
    (hc0 : K.code[C.pc d]? = some ⟨gd, .matrix i⟩) (hop : i.op = .move m)
    (hst : m.store = false) (hsup : laneOf L g < m.num * m.rows) (hs : C.sub d = 0)
    (hok : ∀ r bs, bs.length = 16 → bs.all Option.isSome = true →
      C.next d ⟨C.pc d, .rd r bs⟩ = nv bs)
    (herr : ∀ r bs, bs.length = 16 → bs.all Option.isSome = false →
      C.next d ⟨C.pc d, .rd r bs⟩ = none ∨ C.next d ⟨C.pc d, .rd r bs⟩ = some none)
    (hnn : ∀ bs, bs.length = 16 → bs.all Option.isSome = true → nv bs ≠ none)
    (hmid : ∀ bs d', bs.length = 16 → bs.all Option.isSome = true → nv bs = some (some d') →
      C.pc d' = C.pc d ∧ C.sub d' = 1 ∧ C.acc d' = rowVals bs ∧ C.facts d' = C.facts d ∧
        (C.inv d → C.inv d')) : C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  obtain ⟨loc, bs, -, hlen, rfl, rfl⟩ := fires_ldmatrix_rd hop hst hsup (h.2.1.trans hs) hf
  cases hall : bs.all Option.isSome with
  | false =>
    rcases herr _ bs hlen hall with hn | hn
    · exact .inr ⟨hn, Machine.dead_of_fault (f := .uninitialized) (by simp)⟩
    · exact .inl (.inl hn)
  | true =>
    have hn := hok { loc := loc, size := 16 } bs hlen hall
    rcases hnv : nv bs with _ | _ | d'
    · exact absurd hnv (hnn bs hlen hall)
    · exact .inl (.inl (hn.trans hnv))
    · obtain ⟨hpc, hsub, hacc, hF, hinv⟩ := hmid bs d' hlen hall hnv
      refine .inl (.inr ⟨d', _, hn.trans hnv, .refl, ⟨?_, ?_, ?_, ?_, ?_⟩, hinv hi⟩)
      · simpa using h.1.trans hpc.symm
      · simpa using hsub.symm
      · simpa using hacc.symm
      · simpa using h.2.2.2.1
      · rw [hF]; simpa using h.2.2.2.2

theorem fires_ldmatrix_mx {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {pc : Nat} {e : Event} {i : MatrixInstr} {m : MatrixMove} (hop : i.op = .move m)
    (hst : m.store = false) (hs : ¬ (laneOf L g < m.num * m.rows ∧ t.sub = 0))
    (hf : Fires pc (eventTmpl A L g t (.matrix i)) e (some u)) :
    ∃ recv, e = ⟨pc, .matrix (.move m)
        (if laneOf L g < m.num * m.rows then (t.acc.filterMap valueByte).map some else [])
        recv⟩ ∧
      u = afterMatrix t 32 i.dsts recv := by
  obtain ⟨hb, hr⟩ := fires_matrix_rule hf
  obtain ⟨op, sp, ad, ds, srcs⟩ := i
  dsimp only at hop; subst hop
  simp only [eventTmpl, matrixTmpl, hb, ↓reduceIte, hr, matrixMoveTmpl, hst,
    Bool.false_eq_true, ↓reduceIte] at hf
  by_cases h1 : laneOf L g < m.num * m.rows ∧ t.sub = 0
  · exact absurd h1 hs
  · simp only [h1, ↓reduceIte] at hf
    obtain ⟨recv, rfl, hu⟩ := hf; exact ⟨recv, rfl, Option.some.inj hu⟩

theorem fires_barSyncN_next {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {a b : Opnd} {al : Bool} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.barSyncN a b al)) e (some u)) : u = next t := by
  simp only [eventTmpl, barTmpl] at hf
  repeat' split at hf
  all_goals simp_all [Fires]

theorem fires_stmatrix_mx {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {pc : Nat} {e : Event} {i : MatrixInstr} {m : MatrixMove} (hop : i.op = .move m)
    (hst : m.store = true) (hs : t.sub = 0)
    (hf : Fires pc (eventTmpl A L g t (.matrix i)) e (some u)) :
    ∃ own recv, regBytes L g t 32 i.srcs = .ok own ∧
      e = ⟨pc, .matrix (.move m) own recv⟩ ∧
      u = if laneOf L g < m.num * m.rows then
          if recv.length = 16 ∧ recv.all Option.isSome = true then
            { t with sub := 1, acc := rowVals recv }
          else { t with fault := some .typeMismatch }
        else next t := by
  obtain ⟨hb, hr⟩ := fires_matrix_rule hf
  obtain ⟨op, sp, ad, ds, srcs⟩ := i
  dsimp only at hop; subst hop
  simp only [eventTmpl, matrixTmpl, hb, ↓reduceIte, hr, matrixMoveTmpl, hst,
    ↓reduceIte, hs] at hf
  cases hown : regBytes L g t 32 srcs with
  | error f => rw [hown] at hf; exact absurd hf.2 (by simp)
  | ok own =>
    rw [hown] at hf; obtain ⟨recv, rfl, hu⟩ := hf
    refine ⟨own, recv, rfl, rfl, ?_⟩
    rw [Option.some.inj hu]; simp only [rowVals, V5.Step.rowVals, hs]

theorem Code.step_stmatrix_mx {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {C : Code K A L g} {d : C.D} {nv : List (Option Byte) → Option (Option C.D)}
    {gd : Option (Nat × Bool)} {i : MatrixInstr} {m : MatrixMove}
    (hc0 : K.code[C.pc d]? = some ⟨gd, .matrix i⟩) (hop : i.op = .move m)
    (hst : m.store = true) (hsup : laneOf L g < m.num * m.rows) (hs : C.sub d = 0)
    (hok : ∀ own recv, recv.length = 16 → recv.all Option.isSome = true →
      C.next d ⟨C.pc d, .matrix (.move m) own recv⟩ = nv recv)
    (herr : ∀ own recv, ¬ (recv.length = 16 ∧ recv.all Option.isSome = true) →
      C.next d ⟨C.pc d, .matrix (.move m) own recv⟩ = none ∨
        C.next d ⟨C.pc d, .matrix (.move m) own recv⟩ = some none)
    (hnn : ∀ recv, recv.length = 16 → recv.all Option.isSome = true → nv recv ≠ none)
    (hmid : ∀ recv d', recv.length = 16 → recv.all Option.isSome = true →
      nv recv = some (some d') →
      C.pc d' = C.pc d ∧ C.sub d' = 1 ∧ C.acc d' = rowVals recv ∧ C.facts d' = C.facts d ∧
        (C.inv d → C.inv d')) : C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  obtain ⟨own, recv, -, rfl, rfl⟩ := fires_stmatrix_mx hop hst (h.2.1.trans hs) hf
  rw [ite_eq_left hsup]
  by_cases hr : recv.length = 16 ∧ recv.all Option.isSome = true
  · rw [ite_eq_left hr]
    have hn := hok own recv hr.1 hr.2
    rcases hnv : nv recv with _ | _ | d'
    · exact absurd hnv (hnn recv hr.1 hr.2)
    · exact .inl (.inl (hn.trans hnv))
    · obtain ⟨hpc, hsub, hacc, hF, hinv⟩ := hmid recv d' hr.1 hr.2 hnv
      refine .inl (.inr ⟨d', _, hn.trans hnv, .refl, ⟨?_, ?_, ?_, ?_, ?_⟩, hinv hi⟩)
      · exact h.1.trans hpc.symm
      · exact hsub.symm
      · exact hacc.symm
      · exact h.2.2.2.1
      · rw [hF]; exact h.2.2.2.2
  · rw [ite_eq_right hr]
    rcases herr own recv hr with hn | hn
    · exact .inr ⟨hn, Machine.dead_of_fault (f := .typeMismatch) rfl⟩
    · exact .inl (.inl hn)

theorem fires_stmatrix_wr {A : List Assumption} {L : Launch} {g : Nat} {t u : TState}
    {pc : Nat} {e : Event} {i : MatrixInstr} {m : MatrixMove} (hop : i.op = .move m)
    (hst : m.store = true) (hs : t.sub ≠ 0)
    (hf : Fires pc (eventTmpl A L g t (.matrix i)) e (some u)) :
    ∃ loc, matrixRowLoc L g t i = .ok loc ∧
      e = ⟨pc, .wr { loc := loc, size := 16 } (t.acc.filterMap valueByte)⟩ ∧
      u = next { t with sub := 0, acc := [] } := by
  obtain ⟨hb, hr⟩ := fires_matrix_rule hf
  obtain ⟨op, sp, ad, ds, srcs⟩ := i
  dsimp only at hop; subst hop
  simp only [eventTmpl, matrixTmpl, hb, ↓reduceIte, hr, matrixMoveTmpl, hst,
    ↓reduceIte, hs] at hf
  cases hloc : matrixRowLoc L g t ⟨.move m, sp, ad, ds, srcs⟩ with
  | error f => rw [hloc] at hf; exact absurd hf.2 (by simp)
  | ok loc =>
    rw [hloc] at hf; obtain ⟨rfl, hu⟩ := hf; exact ⟨loc, rfl, rfl, Option.some.inj hu⟩

theorem PcLocal.of_code {K : Kernel} {A : List Assumption} {L : Launch} {g pc : Nat}
    {ins : Instr} (hc : K.code[pc]? = some ins) (hl : ins.op.isLocal = true)
    (hS : Assumption.SegFreePc A pc) :
    ∀ t : TState, t.pc = pc → t.fault = none → guardHolds t ins.guard = .ok true →
      ∀ t', execLocalRule A L g t ins.op = .ok t' → tauStep K A L g t = some t' := by
  intro t hpc hf hg t' he
  have h1 : execLocalA A L g t ins.op = .ok t' := by rw [hS.exec hpc]; exact he
  simp [tauStep, V5.Core.tauStep, out, hf, hpc.symm ▸ hc, hg, hl, h1]

syntax "code_lookup" : tactic
syntax "sym_local_none" : tactic
syntax "sym_seg_free" : tactic

macro "no_segments" : tactic => `(tactic|
  repeat' (first
    | exact PTX.Assumption.noSegments_nil
    | refine PTX.Assumption.NoSegments.cons (fun _ _ _ => rfl) ?_))

macro "hooks_off" : tactic => `(tactic| first
  | assumption
  | rfl
  | (simp only [PTX.Assumption.NoSegments, PTX.Assumption.NoCommitOrder, PTX.V5.Core.NoSegments,
      PTX.V5.Core.NoCommitOrder, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
     repeat' constructor
     all_goals (intros; rfl)))

@[expose] def AllP {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => P x ∧ AllP P xs

theorem forall_mem_of_allP {α : Type} {P : α → Prop} :
    ∀ {xs : List α}, AllP P xs → ∀ x ∈ xs, P x
  | [], _, _, h => nomatch h
  | _ :: _, ⟨h1, h2⟩, _, hm => by
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact h1
    · exact forall_mem_of_allP h2 _ hmem

section MetaTools
open Lean Meta Elab Tactic

meta def regLit? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?

meta partial def regList (e : Expr) : MetaM (Array Nat) := do
  let e ← whnfD e
  if e.isAppOfArity ``List.cons 3 then
    let h ← whnfD (e.getArg! 1)
    let some s := regLit? h | throwError "replay: not a register id {h}"
    return #[s] ++ (← regList (e.getArg! 2))
  if e.isAppOfArity ``List.nil 1 then return #[]
  throwError "replay: not a list literal {e}"

meta def natValue (e : Expr) : MetaM Nat := do
  let e' ← whnfD (← instantiateMVars e)
  if let some n := e'.nat? <|> e'.rawNatLit? then return n
  let e'' ← reduce e' (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  if let some n := e''.nat? <|> e''.rawNatLit? then return n
  throwError "replay: not a number {e}"

elab_rules : tactic
  | `(tactic| code_lookup) => withMainContext do
    let goal ← getMainGoal
    let tgt ← instantiateMVars (← goal.getType)
    let some (_, lhs, _) := tgt.consumeMData.eq? | throwUnsupportedSyntax
    unless lhs.isAppOfArity ``GetElem?.getElem? 7 do throwUnsupportedSyntax
    let code := lhs.getArg! 5
    unless code.isAppOfArity ``PTX.Kernel.code 1 do throwUnsupportedSyntax
    let some k := code.appArg!.getAppFn.constName? | throwUnsupportedSyntax
    let pc ← natValue (lhs.getArg! 6)
    let lemmaName := k.getPrefix ++ `Flow ++ Name.mkSimple s!"code_{pc}"
    let env ← getEnv
    if env.contains lemmaName then
      let proof := mkConst lemmaName
      if ← withAssignableSyntheticOpaque (isDefEq tgt (← inferType proof)) then
        goal.assign proof
        return
    throwUnsupportedSyntax

meta def mkRegList (xs : Array Nat) : MetaM Expr :=
  mkListLit (mkConst ``Nat) (xs.toList.map mkNatLit)

meta structure SegInstr where
  succ : List Nat
  reads : Array Nat
  writes : Array Nat
  guarded : Bool

meta def instrAt (K code : Expr) (pc : Nat) : MetaM (Option Expr) := do
  let shard := `PTX.Kernels.FlashKdaFwd.Proof ++ Name.mkSimple s!"Shard{pc / 512}"
  let scodeName := shard ++ `shardCode
  if (← getEnv).contains scodeName then
    let o ← whnfD (← mkAppM ``GetElem?.getElem? #[mkConst scodeName, mkNatLit (pc % 512)])
    if o.isAppOfArity ``Option.some 2 then return some (o.getArg! 1)
  if let some k := K.getAppFn.constName? then
    let lemmaName := k.getPrefix ++ `Flow ++ Name.mkSimple s!"code_{pc}"
    if let some info := (← getEnv).find? lemmaName then
      if let some (_, _, rhs) := info.type.eq? then
        if rhs.isAppOfArity ``Option.some 2 then return some (rhs.getArg! 1)
  let o ← whnfD (← mkAppM ``GetElem?.getElem? #[code, mkNatLit pc])
  if o.isAppOfArity ``Option.some 2 then return some (o.getArg! 1)
  return none

meta def segInstr (K code : Expr) (pc : Nat) : MetaM (Option SegInstr) := do
  let some ins ← instrAt K code pc | return none
  let ins ← whnfD ins
  unless ins.isAppOfArity ``PTX.Instr.mk 2 do throwError "replay: instruction {pc} is {ins}"
  let guard ← whnfD (ins.getArg! 0)
  let op ← instantiateMVars (ins.getArg! 1)
  let opW ← whnfD op
  let writes ← regList (← mkAppM ``PTX.Proof.writesRegs #[op])
  let guardRegs : Array Nat ←
    if guard.isAppOfArity ``Option.some 2 then
      let p ← whnfD (← mkAppM ``Prod.fst #[guard.getArg! 1])
      pure (match regLit? p with | some s => #[s] | none => #[])
    else pure #[]
  let mut reads := #[]
  let occs ← regList (← mkAppM ``PTX.Proof.opRegs #[op])
  for r in occs do
    if reads.contains r then continue
    if occs.count r > writes.count r then reads := reads.push r
  for r in guardRegs do
    unless reads.contains r do reads := reads.push r
  let succ ←
    if opW.isAppOfArity ``PTX.Op.bra 2 then
      let t ← natValue (opW.getArg! 0)
      pure (if guardRegs.isEmpty then [t] else [pc + 1, t])
    else pure [pc + 1]
  return some { succ, reads, writes, guarded := !guardRegs.isEmpty }

meta abbrev SegM := StateRefT (Std.HashMap Nat (Option SegInstr)) MetaM

meta def segInstrM (K code : Expr) (pc : Nat) : SegM (Option SegInstr) := do
  if let some i := (← get)[pc]? then return i
  let i ← segInstr K code pc
  modify (·.insert pc i)
  return i

meta partial def segPaths (K code : Expr) (s n b : Nat) : SegM (List (List Nat)) := do
  if n = 0 then return if s = b then [[]] else []
  let some i ← segInstrM K code s | return []
  let mut out := []
  for t in i.succ do
    for p in ← segPaths K code t (n - 1) b do
      out := (s :: p) :: out
  return out

meta def segLengths (K code : Expr) (s b maxN limit : Nat) : SegM (Array Nat) := do
  let localAt (pc : Nat) : MetaM Bool := do
    let some ins ← instrAt K code pc | return false
    let ins ← whnfD ins
    unless ins.isAppOfArity ``PTX.Instr.mk 2 do return false
    if (← whnfD (ins.getArg! 0)).isAppOfArity ``Option.some 2 then return true
    let l ← whnfD (← mkAppM ``PTX.Op.isLocal #[ins.getArg! 1])
    return l.isConstOf ``Bool.true
  let mut cur : Array Nat := #[s]
  let mut out := #[]
  let mut locals : Std.HashMap Nat Bool := {}
  for k in [0:maxN + 1] do
    if cur.contains b then
      out := out.push k
      if out.size ≥ limit then break
    let mut nxt := #[]
    for pc in cur do
      let loc ← match locals[pc]? with
        | some l => pure l
        | none => do
          let l ← localAt pc
          locals := locals.insert pc l
          pure l
      unless loc do continue
      if let some i ← segInstrM K code pc then
        for t in i.succ do
          unless nxt.contains t do nxt := nxt.push t
    if nxt.isEmpty then break
    cur := nxt
  return out

meta def memProof (r : Nat) (l : List Nat) : MetaM Expr := do
  let some i := l.idxOf? r | throwError "replay: {r} is not in the list"
  let lE ← mkListLit (mkConst ``Nat) (l.map mkNatLit)
  let str := mkConst ``Nat
  let some' := mkApp2 (mkConst ``Option.some [.zero]) str (mkNatLit r)
  return mkApp5 (mkConst ``List.mem_of_getElem? [.zero]) str lE (mkNatLit i) (mkNatLit r)
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkApp (mkConst ``Option [.zero]) str) some')

meta def allPProof (xs : List Nat) (each : Nat → MetaM Expr) : MetaM Expr := do
  let mut acc := mkConst ``True.intro
  for x in xs.reverse do
    let px ← each x
    acc ← mkAppM ``And.intro #[px, acc]
  return acc

meta def subsetProof (l m : List Nat) : MetaM Expr := do
  let mE ← mkListLit (mkConst ``Nat) (m.map mkNatLit)
  let lE ← mkListLit (mkConst ``Nat) (l.map mkNatLit)
  let P ← withLocalDeclD `r (mkConst ``Nat) fun r => do
    mkLambdaFVars #[r] (← mkAppM ``Membership.mem #[mE, r])
  let all ← allPProof l (fun x => memProof x m)
  mkAppOptM ``PTX.PCC.forall_mem_of_allP #[some P, some lE, some all]

elab "lit_mem" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty := (← instantiateMVars (← goal.getType)).consumeMData
  let mem? (e : Expr) : Option (Expr × Expr) :=
    if e.isAppOfArity ``Membership.mem 5 then some (e.getArg! 3, e.getArg! 4) else none
  let proof ←
    if let some (l, a) := mem? ty then
      let some x := regLit? (← whnfD a) | throwError "lit_mem: not a literal {a}"
      memProof x (← regList l).toList
    else if let .forallE _ _ (.forallE _ prem concl _) _ := ty then
      let some (l', _) := mem? prem | throwError "lit_mem: expected ∀ r ∈ l', r ∈ l"
      let some (l, _) := mem? concl | throwError "lit_mem: expected ∀ r ∈ l', r ∈ l"
      subsetProof (← regList l').toList (← regList l).toList
    else throwError "lit_mem: expected a ∈ l or ∀ r ∈ l', r ∈ l"
  goal.assign (← mkExpectedTypeHint proof ty)
  replaceMainGoal []

syntax "fact_mem" : tactic
macro_rules
  | `(tactic| fact_mem) => `(tactic| first
    | exact List.mem_cons_self ..
    | (refine List.mem_cons_of_mem _ ?_; fact_mem)
    | exact PTX.PCC.mem_factsFrom (by lit_mem))

meta partial def lookupWalkRaw (key : Nat) (l : Expr) : MetaM (Option (Option Expr)) := do
  let l ← whnfD l
  if l.isAppOfArity ``List.nil 1 then return some none
  unless l.isAppOfArity ``List.cons 3 do return none
  let p ← whnfD (l.getArg! 1)
  unless p.isAppOfArity ``Prod.mk 4 do return none
  let some k := regLit? (← whnfD (p.getArg! 2)) | return none
  if k == key then return some (some (p.getArg! 3))
  lookupWalkRaw key (l.getArg! 2)

simproc_decl lookupLit (List.lookup _ _) := fun e => do
  unless e.isAppOfArity ``List.lookup 5 do return .continue
  let some key := regLit? (← whnfD (e.getArg! 3)) | return .continue
  let some r ← lookupWalkRaw key (e.getArg! 4) | return .continue
  let β := e.getArg! 1
  let res ← match r with
    | some v => mkAppOptM ``Option.some #[β, v]
    | none => mkAppOptM ``Option.none #[β]
  return .done { expr := res }

elab "lit_not_mem" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty := (← instantiateMVars (← goal.getType)).consumeMData
  let mem := if ty.isAppOfArity ``Not 1 then ty.appArg!.consumeMData else ty
  unless mem.isAppOfArity ``Membership.mem 5 do throwError "lit_not_mem: expected r ∉ l"
  let some r := regLit? (← whnfD (mem.getArg! 4)) | throwError "lit_not_mem: not a numeral"
  let l ← regList (mem.getArg! 3)
  if l.contains r then throwError "lit_not_mem: {r} is in the list"
  let lE ← mkRegList l
  let pf := mkApp3 (mkConst ``not_mem_of_elem) (mkNatLit r) lE
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false))
  goal.assign (← mkExpectedTypeHint pf ty)
  replaceMainGoal []

meta partial def listElemsOpt (e : Expr) : MetaM (Option (List Expr)) := do
  let e ← whnfD e
  if e.isAppOfArity ``List.nil 1 then return some []
  if e.isAppOfArity ``List.cons 3 then
    let some rest ← listElemsOpt (e.getArg! 2) | return none
    return some (e.getArg! 1 :: rest)
  return none

elab "vec_facts_norm" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let ty' ← Meta.transform ty (pre := fun e => do
    unless e.isAppOfArity ``PTX.PCC.Code.vecFacts 3 do return .continue
    let rs ← PTX.PCC.regList (e.getArg! 0)
    let some vs ← listElemsOpt (e.getArg! 1) | return .continue
    let pairTy ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``PTX.Value]
    let mut cells := #[]
    let mut F := e.getArg! 2
    for (r, v) in rs.toList.zip vs do
      cells := cells.push (← mkAppM ``Prod.mk #[mkNatLit r, v])
      F ← mkAppM ``PTX.PCC.Code.dropReg #[mkNatLit r, F]
    let out := cells.foldr (fun c acc => mkApp3 (mkConst ``List.cons [.zero]) pairTy c acc) F
    return .done out)
  if ty' != ty then replaceMainGoal [← goal.change ty']

meta def unfoldIteDefs (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    let some c := x.getAppFn.constName? | return .done x
    let env ← getEnv
    if env.isConstructor c || (← isProjectionFn c) then return .done x
    let some (.defnInfo info) := env.find? c | return .done x
    unless (info.value.find? (·.isAppOfArity ``ite 5)).isSome do return .done x
    match ← unfoldDefinition? x with
    | some x' =>
      let x' := x'.headBeta
      if x'.isAppOfArity ``ite 5 then return .done x' else return .done x
    | none => return .done x)

meta partial def symClose (fuel : Nat) : TacticM Unit := withMainContext do
  let saved ← saveState
  try
    tryCatchRuntimeEx (evalTactic (← `(tactic| rfl)))
      fun e => throwError "sym_close: {e.toMessageData}"
    return
  catch _ => saved.restore
  if fuel = 0 then throwError "sym_close: too many conditions"
  let ty ← instantiateMVars (← getMainTarget)
  let some (_, lhs, rhs) := ty.eq? | throwError "sym_close: not an equation"
  let rhs ← withTransparency .reducible <| Meta.reduce rhs (skipTypes := true)
  let ty ← mkEq lhs rhs
  replaceMainGoal [← (← getMainGoal).change ty]
  if rhs.isAppOfArity ``PTX.Value.pred 1 then
    evalTactic (← `(tactic| first
      | exact congrArg PTX.Value.pred (Eq.symm (by assumption))
      | exact congrArg PTX.Value.pred (Eq.symm (Bool.eq_false_iff.mpr (by assumption)))
      | exact congrArg PTX.Value.pred (by assumption)
      | fail "sym_close: no decision of the predicate"))
    return
  let rhs ← if (rhs.find? fun e => e.isAppOfArity ``ite 5 && !e.hasLooseBVars).isSome then
      pure rhs else do
    let rhs' ← unfoldIteDefs rhs
    if rhs' != rhs then replaceMainGoal [← (← getMainGoal).change (← mkEq lhs rhs')]
    pure rhs'
  let some it := rhs.find? (fun e => e.isAppOfArity ``ite 5 && !e.hasLooseBVars) |
    throwError m!"sym_close: the values differ: {ty}"
  let tc ← Term.exprToSyntax (it.getArg! 1)
  let hb := mkIdent (← mkFreshUserName `hb)
  evalTactic (← `(tactic| by_cases $hb:ident : $tc))
  let gs ← getGoals
  for (g, pos) in gs.zip [true, false] do
    setGoals [g]
    let s ← saveState
    try
      evalTactic (← if pos then `(tactic| rw [ite_eq_left $hb:ident]) else
        `(tactic| rw [ite_eq_right $hb:ident]))
      if !(← getGoals).isEmpty then symClose (fuel - 1)
    catch _ =>
      s.restore
      evalTactic (← `(tactic| first
        | exact absurd $hb:ident (by assumption)
        | exact absurd $hb:ident (Bool.eq_false_iff.mp (by assumption))
        | exact absurd (by assumption) $hb:ident
        | exact ($hb:ident (by assumption)).elim
        | exact ((by assumption : ¬ _) $hb:ident).elim
        | fail "sym_close: a branch that no hypothesis refutes"))

elab "sym_close" : tactic => symClose 8

syntax "seg_auto " "using " tacticSeq : tactic
elab_rules : tactic
  | `(tactic| seg_auto using $tac) => withMainContext do
    let ty ← instantiateMVars (← getMainTarget)
    let some (_, body) := ty.consumeMData.app2? ``Exists |
      throwError "seg_auto: expected ∃ n, Seg …, got {ty}"
    let .lam _ _ seg _ := body.consumeMData | throwError "seg_auto: expected ∃ n, Seg …"
    unless seg.isAppOfArity ``PTX.PCC.Seg 9 do throwError "seg_auto: expected ∃ n, Seg …"
    let K := seg.getArg! 0
    let s ← natValue (seg.getArg! 5)
    if ((seg.getArg! 7).find? fun e => e.isAppOf ``ite || e.isAppOf ``dite).isSome then
      throwError "seg_auto: the end of the segment is an `if`"
    let b ← natValue (seg.getArg! 7)
    let code ← mkAppM ``PTX.Kernel.code #[K]
    let ns ← (segLengths K code s b 64 2).run' {}
    if ns.isEmpty then throwError "seg_auto: no local path from {s} to {b}"
    let saved ← saveState
    let mut err : Option Exception := none
    for n in ns do
      try
        tryCatchRuntimeEx
          (evalTactic (← `(tactic| focus
            refine ⟨$(Syntax.mkNumLit (toString n)), ?_⟩
            ($tac)
            done)))
          fun e => throwError "seg_auto: {e.toMessageData}"
        return
      catch e =>
        err := some e
        saved.restore (restoreInfo := true)
    match err with
    | some e => throw e
    | none => throwError "seg_auto: no segment from {s} to {b}"

syntax "seg_sym " "using " tacticSeq : tactic

meta partial def segSymRun (fuel : Nat) (tac : TSyntax ``Lean.Parser.Tactic.tacticSeq) :
    TacticM Unit := withMainContext do
  if fuel > 0 then
    let ty ← instantiateMVars (← getMainTarget)
    if let some (_, body) := ty.consumeMData.app2? ``Exists then
      if let .lam _ _ seg _ := body.consumeMData then
        if seg.isAppOfArity ``PTX.PCC.Seg 9 then
          let b := seg.getArg! 7
          let gFacts := seg.getArg! 8
          let findCond (e : Expr) : MetaM (Option Expr) := do
            if let some it := e.find? fun x => x.isAppOfArity ``ite 5 && !x.hasLooseBVars then
              return some (it.getArg! 1)
            if let some s := e.find? fun x => x.isAppOfArity ``PTX.PCC.Arith32.sel 3 &&
                !x.hasLooseBVars then
              return some (← mkEq (s.getArg! 0) (mkConst ``Bool.true))
            return none
          let cond? ← match ← findCond b with
            | some c => pure (some c)
            | none => findCond gFacts
          if let some cond := cond? then
            let hb := mkIdent (← mkFreshUserName `hsplit)
            if let some (_, lhs, rhs) := cond.eq? then
              if rhs.isConstOf ``Bool.true then
                let cSyn ← Term.exprToSyntax lhs
                evalTactic (← `(tactic| cases $hb:ident : $cSyn))
                let gs ← getGoals
                for g in gs do
                  setGoals [g]
                  evalTactic (← `(tactic| (
                    try simp only [$hb:ident, PTX.PCC.Arith32.sel,
                      Bool.false_eq_true, ↓reduceIte])))
                  segSymRun (fuel - 1) tac
                return
            let tc ← Term.exprToSyntax cond
            evalTactic (← `(tactic| by_cases $hb:ident : $tc))
            let gs ← getGoals
            for g in gs do
              setGoals [g]
              evalTactic (← `(tactic| (try simp only [$hb:ident, ↓reduceIte])))
              segSymRun (fuel - 1) tac
            return
  evalTactic (← `(tactic| seg_auto using $tac))

elab_rules : tactic
  | `(tactic| seg_sym using $tac) => segSymRun 6 tac

end MetaTools

end
end PTX.PCC

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Proof PTX.PCC

noncomputable section

/-- A certified, unguarded local instruction that writes one register. -/
structure ScalarStep where
  op : Op
  dst : Nat
  reads : List Nat
  value : (Nat → Value) → Value
  accepts : (Nat → Value) → Prop

namespace ScalarStep

@[expose]
def fn (op : Op) (d : Nat) (rs : List Nat) (f : List Value → Exec Value) : ScalarStep :=
  ⟨op, d, rs, (fun V => okVal (.bits 32 0) (f (rs.map V))),
    fun V => ∃ v, f (rs.map V) = .ok v⟩

@[expose]
def mov (d a : Nat) : ScalarStep :=
  ⟨.move ⟨.scalar, .int .b 32, [some d], [.reg a]⟩, d, [a],
    (fun V => V a), fun V => (V a).bytes = 4⟩

@[expose]
def update (s : ScalarStep) (V : Nat → Value) : Nat → Value :=
  Function.update V s.dst (s.value V)

@[expose]
def Rule (A : List Assumption) (L : Launch) (g : Nat) (t : TState) (s : ScalarStep) : Prop :=
  ∀ V, (∀ r ∈ s.reads, t.regs r = some (V r)) →
    (s.accepts V → execLocalA A L g t s.op = .ok (PTX.next (setReg t s.dst (s.value V)))) ∧
    (¬ s.accepts V → ∃ f, execLocalA A L g t s.op = .error f)

@[expose]
def Writes (A : List Assumption) (L : Launch) (g : Nat) (t : TState) (op : Op)
    (d : Nat) (rs : List Nat) (f : List Value → Exec Value) : Prop :=
  ∀ V : Nat → Value, (∀ r ∈ rs, t.regs r = some (V r)) →
    execLocalA A L g t op = (f (rs.map V)).map fun v => PTX.next (setReg t d v)

theorem fn_rule {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {d : Nat} {rs : List Nat} {f : List Value → Exec Value}
    (h : Writes A L g t op d rs f) : (fn op d rs f).Rule A L g t := by
  intro V hV
  have he := h V hV
  cases hv : f (rs.map V) with
  | ok v =>
    refine ⟨fun _ => ?_, fun hn => (hn ⟨v, hv⟩).elim⟩
    simpa [fn, hv, okVal, Except.map] using he
  | error e =>
    refine ⟨fun ⟨v, hv'⟩ => ?_, fun _ => ⟨e, ?_⟩⟩
    · rw [hv] at hv'
      cases hv'
    · simpa [fn, hv, Except.map] using he

@[expose]
def mul (fz : Bool) (d a b : Nat) : ScalarStep :=
  fn (.float { mulI fz with dsts := [some d], srcs := [.reg a, .reg b] }) d [a, b]
    (fun vs => mulE fz (vs.getD 0 (.bits 32 0)) (vs.getD 1 (.bits 32 0)))

@[expose]
def sub (fz : Bool) (d a b : Nat) : ScalarStep :=
  fn (.float { subI fz with dsts := [some d], srcs := [.reg a, .reg b] }) d [a, b]
    (fun vs => subE fz (vs.getD 0 (.bits 32 0)) (vs.getD 1 (.bits 32 0)))

@[expose]
def ex2 (fz : Bool) (d a : Nat) : ScalarStep :=
  fn (.float { ex2I fz with dsts := [some d], srcs := [.reg a] }) d [a]
    (fun vs => ex2E fz (vs.getD 0 (.bits 32 0)))

end ScalarStep

/-- The value of the first fact for a register, with an unused default for unlisted keys. -/
@[expose]
def scalarLookup (F : List (Nat × Value)) (r : Nat) : Value :=
  (F.lookup r).getD (.bits 32 0)

theorem regsOfLookup {F : List (Nat × Value)} {R : Nat → Option Value} (hF : Holds R F) :
    ∀ r ∈ F.map Prod.fst, R r = some (scalarLookup F r) := by
  intro r hr
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hr
  cases hv : F.lookup r with
  | none =>
    have hn := List.lookup_eq_none_iff.mp hv p hp
    simp [he] at hn
  | some v =>
    obtain ⟨before, after, heq, _⟩ := List.lookup_eq_some_iff.mp hv
    rw [show scalarLookup F r = v by simp [scalarLookup, hv]]
    exact holds_mem hF (by simp [heq])

@[expose]
def scalarCondition (V : Nat → Value) : List ScalarStep → Prop
  | [] => True
  | s :: ss => s.accepts V ∧ scalarCondition (s.update V) ss

@[expose]
def scalarValues (V : Nat → Value) : List ScalarStep → Nat → Value
  | [] => V
  | s :: ss => scalarValues (s.update V) ss

@[expose]
def scalarReads (dom : List Nat) : List ScalarStep → Bool
  | [] => true
  | s :: ss => s.reads.all dom.contains && scalarReads (s.dst :: dom) ss

@[expose]
def scalarChecks (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat) :
    Nat → List ScalarStep → Prop
  | _, [] => True
  | pc, s :: ss =>
      (K.code[pc]? = some ⟨none, s.op⟩ ∧ s.op.isLocal = true ∧
        ∀ t : TState, t.pc = pc → s.Rule A L g t) ∧
        scalarChecks K A L g (pc + 1) ss

private theorem runScalar {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    (ss : List ScalarStep) (V : Nat → Value) (dom : List Nat) (t : TState)
    (hf : t.fault = none) (hregs : ∀ r ∈ dom, t.regs r = some (V r))
    (hreads : scalarReads dom ss = true) (hc : scalarChecks K A L g t.pc ss) :
    (scalarCondition V ss → ∃ u, run K A L g ss.length t = some u ∧
      u.pc = t.pc + ss.length ∧ u.sub = t.sub ∧ u.acc = t.acc ∧ u.fault = none ∧
      ∀ r ∈ ss.map ScalarStep.dst ++ dom, u.regs r = some (scalarValues V ss r)) ∧
    (¬ scalarCondition V ss → V5.Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) t) := by
  induction ss generalizing V dom t with
  | nil =>
    exact ⟨fun _ => ⟨t, rfl, rfl, rfl, rfl, hf, hregs⟩, fun h => (h trivial).elim⟩
  | cons s ss ih =>
    simp only [scalarReads, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hreads
    have he := hc.1.2.2 t rfl V (fun r hr => hregs r (hreads.1 r hr))
    have hs := V5.Step.localStep_or_dead (A := A) (L := L) (g := g) hc.1.1 rfl hf hc.1.2.1
    by_cases h : s.accepts V
    · let t' := PTX.next (setReg t s.dst (s.value V))
      rw [he.1 h] at hs
      have hrun : run K A L g 1 t = some t' := by
        exact congrArg (fun x => x.bind (PTX.run K A L g 0))
          (V5.Core.tauStep_iff.mpr hs)
      have hregs' : ∀ r ∈ s.dst :: dom, t'.regs r = some (s.update V r) := by
        intro r hr
        by_cases hrd : r = s.dst
        · subst r
          simp [t', PTX.next, setReg, ScalarStep.update]
        · have hm : r ∈ dom := by simpa [hrd] using hr
          simp [t', PTX.next, setReg, ScalarStep.update, Function.update, hrd, hregs r hm]
      have hrest := ih (s.update V) (s.dst :: dom) t' hf hregs' hreads.2 hc.2
      refine ⟨fun hs => ?_, fun hn => ?_⟩
      · obtain ⟨u, hu, hp, huSub, huAcc, huFault, huRegs⟩ := hrest.1 hs.2
        refine ⟨u, ?_, ?_, huSub, huAcc, huFault, fun r hr => huRegs r ?_⟩
        · rw [List.length_cons, Nat.add_comm]
          exact run_comp hrun hu
        · rw [hp, List.length_cons]
          change t.pc + 1 + ss.length = t.pc + (ss.length + 1)
          omega
        · simpa only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append,
            or_left_comm] using hr
      · exact V5.Core.Machine.dead_of_tau hs (hrest.2 fun hs' => hn ⟨h, hs'⟩)
    · obtain ⟨f, he⟩ := he.2 h
      rw [he] at hs
      exact ⟨fun h' => (h h'.1).elim, fun _ => hs⟩

/-- Replay the certified instructions and check the claimed live output register values. -/
theorem scalarRun {K : Kernel} {A : List Assumption} {L : Launch} {g pc : Nat}
    {F G : List (Nat × Value)} {steps : List ScalarStep}
    (hc : scalarChecks K A L g pc steps)
    (hreads : scalarReads (F.map Prod.fst) steps = true)
    (hcov : (G.map Prod.fst).all (fun r => (steps.map ScalarStep.dst ++ F.map Prod.fst).contains r)
      = true)
    (hG : factsFrom (G.map Prod.fst) (scalarValues (scalarLookup F) steps) = G) :
    SegD K A L g steps.length pc F (pc + steps.length) G
      (scalarCondition (scalarLookup F) steps) := by
  intro t ht
  have hregs := regsOfLookup ht.2.2.2.2
  have h := runScalar steps (scalarLookup F) (F.map Prod.fst) t ht.2.2.2.1 hregs hreads
    (ht.1.symm ▸ hc)
  refine ⟨fun hok => ?_, h.2⟩
  obtain ⟨u, hu, hp, hsub, hacc, hf, hregs'⟩ := h.1 hok
  refine ⟨u, hu, by rw [hp, ht.1], hsub.trans ht.2.1, hacc.trans ht.2.2.1, hf, ?_⟩
  rw [← hG]
  exact holds_of_pointwise fun r hr => hregs' r (List.contains_iff_mem.mp
    (List.all_eq_true.mp hcov r hr))

end
end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
end

open PTX.Kernels.FlashKdaFwd.Proof.Thread.Run (ScalarStep scalarLookup regsOfLookup)

elab_rules : tactic
  | `(tactic| code_lookup) => PTX.Kernels.FlashKdaFwd.Proof.evalCertifiedLookup

public section
namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open Lean Meta Elab Tactic
open PTX PTX.Proof PTX.PCC

/-- An inductive type without parameters whose constructors take no arguments: a finite
enumeration. -/
private meta def isEnumType (ty : Expr) : MetaM Bool := do
  let some n := (← whnfR ty).getAppFn.constName? | return false
  let some (.inductInfo iv) := (← getEnv).find? n | return false
  if iv.numParams != 0 || iv.numIndices != 0 || iv.isRec then return false
  iv.ctors.allM fun c => do
    let some (.ctorInfo ci) := (← getEnv).find? c | return false
    return ci.numFields == 0

/-- An inductive type without parameters whose constructors take `Fin`, `Bool` and enumeration
values only: the shape of a site type. -/
private meta def isSiteType (ty : Expr) : MetaM Bool := do
  let some n := (← whnfR ty).getAppFn.constName? | return false
  let some (.inductInfo iv) := (← getEnv).find? n | return false
  if iv.numParams != 0 || iv.numIndices != 0 || iv.isRec || iv.ctors.length < 2 then
    return false
  iv.ctors.allM fun c => do
    let some (.ctorInfo ci) := (← getEnv).find? c | return false
    forallTelescope ci.type fun xs _ => xs.allM fun x => do
      let t ← whnfR (← inferType x)
      return t.isAppOfArity ``Fin 1 || t.isConstOf ``Bool || (← isEnumType t)

/-- The projections of a site machine. -/
private meta def codeProjs : List Name :=
  [``Code.pc, ``Code.facts, ``Code.next, ``Code.inv, ``Code.sub, ``Code.acc]

/-- `site_norm`: reduce the machine's projections (`C.pc d` to the role's site table) and
evaluate the closed terms of a site type; `Fin` values become literals. A closed `Nat` or `Bool`
term built from a `Fin` literal (`elPc i` at a literal `i`, `k.val == 63`) becomes its literal when
it reduces to one. -/
elab "site_norm" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let cache ← IO.mkRef (∅ : Std.HashMap Name Bool)
  let siteTy (e : Expr) : MetaM Bool := do
    let t ← whnfR (← inferType e)
    let some n := t.getAppFn.constName? | return false
    if let some b := (← cache.get)[n]? then return b
    let b ← isSiteType t
    cache.modify (·.insert n b)
    return b
  let ty' ← Meta.transform ty (pre := fun e => do
    let f := e.getAppFn
    let some n := f.constName? | return .continue
    -- The legacy segment splitter expects a value function and its live keys separately.
    if n == `PTX.Kernels.FlashKdaFwd.Proof.Thread.factsAt then
      if let some facts ← unfoldDefinition? e then return .visit facts
    if e.isAppOfArity ``List.map 4 then
      let #[_, _, f, live] := e.getAppArgs | return .continue
      if let .lam x ty pair bi := f then
        if pair.isAppOfArity ``Prod.mk 4 && pair.getArg! 2 == .bvar 0 then
          if !live.hasLooseBVars then
            let value := Expr.lam x ty (pair.getArg! 3) bi
            return .done (← mkAppM ``factsFrom #[live, value])
    if codeProjs.contains n then
      let e' ← whnfR e
      if e' != e then return .visit e'
      return .continue
    if e.hasFVar || e.hasMVar || e.hasLooseBVars then return .continue
    if (← getEnv).isConstructor n then return .continue
    if ← siteTy e then
      return .done (← Meta.reduce e (skipProofs := true) (skipTypes := true))
    -- a closed number or Boolean built from a `Fin` literal (a pc table read at a family's
    -- index, a test of the index): its value, when it reduces to a literal
    -- (only an application with a `Fin` literal among its own arguments: a cheap test, since
    -- this runs at every closed subterm of the goal)
    unless e.getAppArgs.any (fun x => x.isAppOf ``Fin.mk ||
        (x.isAppOfArity ``OfNat.ofNat 3 && (x.getArg! 0).isAppOfArity ``Fin 1)) do
      return .continue
    let t ← whnfR (← inferType e)
    unless t.isConstOf ``Nat || t.isConstOf ``Bool do return .continue
    let r ← Meta.reduce e (skipProofs := true) (skipTypes := true)
    if let some k := r.rawNatLit? then return .done (mkNatLit k)
    if let some k := r.nat? then return .done (mkNatLit k)
    if r.isConstOf ``Bool.true || r.isConstOf ``Bool.false then return .done r
    return .continue)
  -- a change whose check runs away (a free word's arithmetic unfolded) is skipped
  if ty' != ty then
    let s0 ← saveState
    tryCatchRuntimeEx (replaceMainGoal [← goal.change ty']) fun _ => s0.restore
  evalTactic (← `(tactic| try dsimp only [Fin.reduceFinMk, Fin.isValue]))

/-- `rfl_assign`: close `a = b` by unification, assigning the named holes of `site_step`. -/
elab "rfl_assign" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← goal.getType))
  let some (_, a, b) := ty.eq? | throwError "rfl_assign: expected an equation, got {ty}"
  -- a unification that runs away (through the conditions of a successor) counts as a failure
  let ok ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := 2000000 })
      (withCurrHeartbeats (withAssignableSyntheticOpaque (isDefEq a b))))
    (fun _ => pure false)
  unless ok do
    throwError "rfl_assign: {a} and {b} do not unify"
  goal.assign (← mkEqRefl a)
  replaceMainGoal []

/-- `next_simp [lemmas]`: evaluate the machine's transition in an equation `C.next d e = …`
with the role's transition lemmas; the successor is then fixed by unification. -/
syntax "next_simp " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| next_simp [$ls,*]) => `(tactic| (
      site_norm
      try simp only [↓reduceIte, eq_self_iff_true, ne_eq,
        not_false_eq_true, Bool.false_eq_true, reduceCtorEq, Option.some.injEq, $ls,*]
      try rfl_assign))

/-- `drop_norm`: write the facts `dropReg r F` of a load (`step_load_sel`) whose `F` unfolds to
`factsFrom live val` as `factsFrom (live.filter (· != r)) val`, the form the segment walk reads. -/
elab "drop_norm" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let ty' ← Meta.transform ty (pre := fun e => do
    unless e.isAppOfArity ``PTX.PCC.Code.dropReg 2 do return .continue
    let mut f := e.getArg! 1
    for _ in [0:16] do
      if f.isAppOfArity ``factsFrom 2 then break
      match ← unfoldDefinition? f with
      | some f' => f := f'.headBeta
      | none => break
    unless f.isAppOfArity ``factsFrom 2 do return .continue
    return .done (← mkAppM ``PTX.PCC.Code.dropReg #[e.getArg! 0, f]))
  unless (ty'.find? fun e => e.isAppOfArity ``PTX.PCC.Code.dropReg 2).isSome do return
  if ty' != ty then replaceMainGoal [← goal.change ty']
  evalTactic (← `(tactic| simp only [PTX.PCC.Code.dropReg_factsFrom]))

/-- The successor obligations of a combinator: the segment (`seg`), sub-step and accumulator,
and the invariant (`inv`). -/
syntax "lands_auto " "(" tacticSeq ")" "(" tacticSeq ")" : tactic
macro_rules
  | `(tactic| lands_auto ($seg) ($inv)) => `(tactic| (
      intros
      refine ⟨?seg, ?sub, ?acc, ?inv⟩
      case sub => first | rfl | ((repeat' split) <;> rfl)
      case acc => first | rfl | ((repeat' split) <;> rfl)
      case seg =>
        intro _
        site_norm
        try dsimp only [PTX.PCC.Code.electFacts]
        try drop_norm
        -- the walk decides the segment's length, or where it must be cut, before any
        -- evaluation: no evaluation is started that a symbolic branch would stop
        first
          | seg_sym using $seg
          | seg_auto using $seg
      case inv =>
        site_norm
        ($inv)))

theorem replay_not_mem_of_elem {r : Nat} {l : List Nat} (h : l.elem r = false) : r ∉ l :=
  fun hm => by rw [List.elem_eq_true_of_mem hm] at h; cases h

/-- `lit_not_mem`: `r ∉ l` for a numeral `r` and a list that evaluates to a literal, by the
kernel's evaluation of `List.elem` (no auxiliary declaration, unlike `decide +kernel`, so the
proofs of a file stay checked in parallel). -/
elab "lit_not_mem" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty := (← instantiateMVars (← goal.getType)).consumeMData
  let mem := if ty.isAppOfArity ``Not 1 then ty.appArg!.consumeMData else ty
  unless mem.isAppOfArity ``Membership.mem 5 do throwError "lit_not_mem: expected r ∉ l"
  let some r := regLit? (← whnfD (mem.getArg! 4)) | throwError "lit_not_mem: not a numeral"
  let l ← regList (mem.getArg! 3)
  if l.contains r then throwError "lit_not_mem: {r} is in the list"
  let lE ← mkRegList l
  let pf := mkApp3 (mkConst ``replay_not_mem_of_elem) (mkNatLit r) lE
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false))
  goal.assign (← mkExpectedTypeHint pf ty)
  replaceMainGoal []

/-- A register outside the live set of the site's facts. -/
macro "fact_free" : tactic =>
  `(tactic| (site_norm; exact PTX.PCC.not_mem_factsFrom (by lit_not_mem)))

/-- The event instruction of a site and its guard: `guard` closes the value equation of a
guard predicate in the site's table. -/
syntax "site_guard " "(" tacticSeq ")" : tactic
macro_rules
  | `(tactic| site_guard ($gd)) => `(tactic| first
      | trivial
      | exact PTX.PCC.Code.guardTrue_factsFrom (by lit_mem) (by $gd))

/-- The `site` field of `StepAt`: the site is an event instruction whose guard holds. -/
syntax "site_event " "(" tacticSeq ")" : tactic
macro_rules
  | `(tactic| site_event ($gd)) => `(tactic| (
      intro _
      refine ⟨?ins, ?hc, ?hloc, ?hg⟩
      case hc => code_lookup
      case hloc => rfl
      case hg => site_guard ($gd)))

/-- A continuing issue at a FlashKDA site advances to its next instruction. -/
macro "advances" : tactic => `(tactic| first
  | exact fun hf => PTX.PCC.fires_barSyncN_next hf
  | exact fun hf => PTX.PCC.fires_next (by exact trivial) hf
  | exact fun hf => PTX.V5.Core.fires_async_next (by exact trivial) hf)

end PTX.Kernels.FlashKdaFwd.Proof.Thread
end

section

public section

/-! # Generic pieces of the data path that the library does not have

Nothing in this file names the kernel; every lemma is a candidate for `Lemmas/Flow/`.

A site machine that keeps loaded data as opaque values has, after most events, a local run that
continues only under a condition on those values (each floating outcome is no fault) and kills
the thread otherwise. The library's step combinators take the successor as `Code.Lands` (an
unconditional segment), with a dead branch only for scalar loads and shuffles. Here:

* `across P d'`: the successor across such a run, `some (some d')` under `P` and `none` (the
  thread is dead) otherwise; `cont_across` discharges `Code.Cont` from a conditional piece
  (`SegD`), `cont_seg` from a segment, `cont_at` where the thread is already at the successor.
* `SegD.run_land` (from `SegD.cross`): a generated run (`Tools/out_gen.py`, stated on its own
  registers) between the facts of a value function `W` on a live list and the facts of
  `valueEx W G0` (`G0` the run's end facts) on the successor's live list: the run's start facts
  are among the start's, the registers it does not write are carried (`SegD.frame`), and the
  successor's values are the run's end values or the carried ones. Every side condition is a
  Boolean check on literal register lists, written so that the kernel evaluates it in one pass
  (`subAsc`, `frameW`).
* `holds_vec`, `holds_after`: the facts after an event that wrote the registers `ds` with `vs`
  (`vecFacts ds vs (factsFrom live W)`) are facts of the value function `valueEx W (ds.zip vs)`.
* Step combinators in continuation form (the caller receives the state after the event with its
  facts and owes `Code.Cont`): `step_load_x` (a scalar load with or without extension:
  `fires_load_any`, `loadedValue`), `step_store_x`, `step_matrix_x` (`mma.sync`, `movmatrix`),
  `step_ldmatrix_mx_x`, `step_stmatrix_wr_x`.
* `unpack_piece`: `mov.b<w> {lo, hi}, a` as a one-instruction piece checked against stated
  values (the run items of `Lemmas/Flow/OutRun.lean` write one register, or are the 64-bit
  unpack). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.PCC PTX.PCC.Code

noncomputable section

/-! ### Value functions with explicit entries -/

/-- The low bits read by an integer instruction from a register value. -/
@[expose]
def readBitsOf (w : Nat) : Value → Exec (BitVec 64)
  | .bits _ x => .ok (truncBits w x)
  | .ptr .. | .policy => .error .noRule
  | v => match v.bitPattern with
    | some n => .ok (truncBits w (BitVec.ofNat 64 n))
    | none => .error .typeMismatch

theorem valueEx_nil (x : Nat → Value) : valueEx x [] = x := rfl

theorem lookup_of_mem : ∀ {E : List (Nat × Value)}, (E.map Prod.fst).Nodup →
    ∀ {q : Nat × Value}, q ∈ E → E.lookup q.1 = some q.2
  | [], _, _, hq => by cases hq
  | (r, v) :: E, hnd, q, hq => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hq with rfl | hm
    · simp
    · have hne : q.1 ≠ r := fun e => hnd.1 ⟨q, hm, e⟩
      have hb : (q.1 == r) = false := by simpa using hne
      simp only [List.lookup, hb]
      exact lookup_of_mem hnd.2 hm

theorem lookup_of_not_mem : ∀ {E : List (Nat × Value)} {r : Nat}, r ∉ E.map Prod.fst →
    E.lookup r = none
  | [], _, _ => rfl
  | (k, v) :: E, r, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hb : (r == k) = false := by simpa using h.1
    simp only [List.lookup, hb]
    exact lookup_of_not_mem h.2

/-- A listed register has its listed value. -/
theorem valueEx_of_mem {E : List (Nat × Value)} (hnd : (E.map Prod.fst).Nodup) {q : Nat × Value}
    (hq : q ∈ E) (x : Nat → Value) : valueEx x E q.1 = q.2 := by
  simp only [valueEx, lookup_of_mem hnd hq, Option.getD_some]

/-- An unlisted register keeps its value. -/
theorem valueEx_of_not_mem {E : List (Nat × Value)} {r : Nat} (h : r ∉ E.map Prod.fst)
    (x : Nat → Value) : valueEx x E r = x r := by
  simp only [valueEx, lookup_of_not_mem h, Option.getD_none]

/-- Explicit entries on disjoint registers commute. -/
theorem valueEx_comm {E C : List (Nat × Value)} (h : ∀ r ∈ E.map Prod.fst, r ∉ C.map Prod.fst)
    (x : Nat → Value) : valueEx (valueEx x E) C = valueEx (valueEx x C) E := by
  funext r
  by_cases hC : r ∈ C.map Prod.fst
  · have hE : r ∉ E.map Prod.fst := fun hE => h r hE hC
    rw [valueEx_of_not_mem hE]
    simp only [valueEx]
    obtain ⟨v, hv⟩ := lookup_of_mem_keys hC
    simp [hv]
  · rw [valueEx_of_not_mem hC]
    simp only [valueEx, lookup_of_not_mem hC, Option.getD_none]

theorem map_fst_factsFrom (live : List Nat) (V : Nat → Value) :
    (factsFrom live V).map Prod.fst = live := by
  simp [factsFrom, Function.comp_def]

/-- `keys ⊆ live` in one pass over `live`, for lists in the same (ascending) order: the checks
of this file compare live lists of about 200 registers, and the quadratic
`keys.all (live.contains ·)` costs the kernel 0.7 s where this costs 0.02 s. -/
@[expose]
def subAsc : List Nat → List Nat → Bool
  | keys, [] => keys.isEmpty
  | keys, b :: bs =>
    match keys with
    | [] => true
    | a :: as => bif Nat.beq a b then subAsc as bs else subAsc (a :: as) bs

theorem mem_of_subAsc : ∀ {live keys : List Nat}, subAsc keys live = true →
    ∀ r ∈ keys, r ∈ live
  | [], keys, h, r, hr => by
    cases keys with
    | nil => cases hr
    | cons a as => simp [subAsc] at h
  | b :: bs, [], _, r, hr => by cases hr
  | b :: bs, a :: as, h, r, hr => by
    simp only [subAsc] at h
    cases hab : Nat.beq a b with
    | true =>
      rw [hab] at h
      obtain rfl := Nat.eq_of_beq_eq_true hab
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_subAsc h r hr)
    | false =>
      rw [hab] at h
      exact List.mem_cons_of_mem _ (mem_of_subAsc h r hr)

/-- Facts of a value function on fewer registers. -/
theorem holds_sub {R : Nat → Option Value} {live keys : List Nat} {V : Nat → Value}
    (h : Holds R (factsFrom live V)) (hs : subAsc keys live = true) :
    Holds R (factsFrom keys V) :=
  holds_of_pointwise fun r hr => holds_mem h (mem_factsFrom (mem_of_subAsc hs r hr))

/-- `frameB` with each instruction's written registers computed once: the instructions are
local, no jump, and none writes a register of `rs`. (`frameB` asks, for each register of `rs`,
whether the instruction writes it, and so evaluates the instruction's writes once per register:
0.8 s in the kernel for 20 instructions and 176 registers, against 0.03 s here.) -/
@[expose]
def frameW (ins : List Instr) (rs : List Nat) : Bool :=
  ins.all fun i => i.op.isLocal && noJump i.op && (writesRegs i.op).all fun w => !rs.contains w

theorem frameB_of_frameW {ins : List Instr} {rs : List Nat} (h : frameW ins rs = true) :
    frameB ins rs = true := by
  unfold frameW at h
  unfold frameB
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi' := List.all_eq_true.mp h i hi
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hi' ⊢
  refine ⟨hi'.1, fun r hr => ?_⟩
  cases hc : (writesRegs i.op).contains r with
  | false => rfl
  | true =>
    have := hi'.2 r (List.contains_iff_mem.mp hc)
    rw [List.contains_iff_mem.mpr hr] at this
    cases this

/-! ### The facts after an event -/

/-- **The facts after an event that wrote `ds` with `vs`**, register by register: a written
register has the value written (the first, if listed twice), another its fact. -/
theorem holds_vec {R : Nat → Option Value} {W : Nat → Value} :
    ∀ {ds : List Nat} {vs : List Value} {live : List Nat}, ds.length = vs.length →
      Holds R (vecFacts ds vs (factsFrom live W)) →
      ∀ r, r ∈ ds ∨ r ∈ live → R r = some (valueEx W (ds.zip vs) r)
  | [], _, live, _, h, r, hr => by
    rcases hr with hr | hr
    · cases hr
    · exact holds_mem h (mem_factsFrom hr)
  | d :: ds, [], _, hl, _, _, _ => by cases hl
  | d :: ds, v :: vs, live, hl, h, r, hr => by
    have h' : Holds R ((d, v) :: vecFacts ds vs (factsFrom (live.filter fun x => x != d) W)) := by
      rw [← dropReg_factsFrom]; exact h
    by_cases e : r = d
    · subst e
      simp only [List.zip_cons_cons, valueEx, List.lookup, beq_self_eq_true, Option.getD_some]
      exact h'.1
    · have hb : (r == d) = false := by simpa using e
      have hv : valueEx W ((d :: ds).zip (v :: vs)) r = valueEx W (ds.zip vs) r := by
        simp only [List.zip_cons_cons, valueEx, List.lookup, hb]
      rw [hv]
      refine holds_vec (by simpa using hl) h'.2 r ?_
      rcases hr with hr | hr
      · exact .inl ((List.mem_cons.mp hr).resolve_left e)
      · exact .inr (List.mem_filter.mpr ⟨hr, by simpa using e⟩)

/-- The facts after an event, as facts of the updated value function on registers the event
wrote or the state has. -/
theorem holds_vec_keys {R : Nat → Option Value} {W : Nat → Value} {ds : List Nat}
    {vs : List Value} {live keys : List Nat} (hl : ds.length = vs.length)
    (h : Holds R (vecFacts ds vs (factsFrom live W)))
    (hk : keys.all (fun r => ds.contains r || live.contains r) = true) :
    Holds R (factsFrom keys (valueEx W (ds.zip vs))) :=
  holds_of_pointwise fun r hr => holds_vec hl h r (by
    have := List.all_eq_true.mp hk r hr
    simpa [Bool.or_eq_true] using this)

/-! ### Across a local run -/

/-- **The successor across a local run that may kill the thread**: the state `d'` when the
run's condition `P` holds, the end of the thread (`none`) otherwise. Never `some none`. -/
@[expose]
def across {D : Type} (P : Prop) (d' : D) : Option (Option D) :=
  haveI := Classical.propDecidable P
  if P then some (some d') else none

theorem across_pos {D : Type} {P : Prop} {d' : D} (h : P) : across P d' = some (some d') := by
  simp [across, h]

theorem across_neg {D : Type} {P : Prop} {d' : D} (h : ¬ P) : across P d' = none := by
  simp [across, h]

theorem across_ne {D : Type} (P : Prop) (d' : D) : across P d' ≠ some none := by
  by_cases hP : P
  · rw [across_pos hP]; simp
  · rw [across_neg hP]; simp

theorem across_eq_some {D : Type} {P : Prop} {d' d'' : D} (h : across P d' = some (some d'')) :
    P ∧ d'' = d' := by
  by_cases hP : P
  · rw [across_pos hP] at h
    exact ⟨hP, by simpa using h.symm⟩
  · rw [across_neg hP] at h
    cases h

theorem across_eq_none {D : Type} {P : Prop} {d' : D} (h : across P d' = none) : ¬ P := by
  intro hP
  rw [across_pos hP] at h
  cases h

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- **A generated run between the facts after an event and a successor's facts.** The event
wrote `ds` with `vs` on a state with the facts `factsFrom liveS W`; `V := valueEx W (ds.zip vs)`
are the values after it. The run `hrun` goes from `F0` to `G0` on its own registers; `F0` is
facts of `V` (`hF0`, by `rfl`) on registers the event wrote or the state has (`hk0`). The
registers `keysH` are carried over the run, whose code does not write them (`hB`); they are
among those the event wrote or the state has (`hkH`). The successor's facts
`factsFrom liveT Vt` are covered by the run's end facts and the carried ones (`hkT`), where
`Vt` has the run's end values (`hG`) and `V`'s on the carried registers (`hc`). -/
theorem SegD.cross (hA : RulesFrame A) {n s b : Nat} {F0 G0 : List (Nat × Value)} {P : Prop}
    {ins : List Instr} {ds : List Nat} {vs : List Value} {liveS liveT keysH : List Nat}
    {W Vt : Nat → Value}
    (hrun : SegD K A L g n s F0 b G0 P)
    (hcode : (K.code.drop s).take n = ins) (hlen : ins.length = n)
    (hS : ∀ i < n, Assumption.SegFreePc A (s + i))
    (hdv : ds.length = vs.length)
    (hF0 : factsFrom (F0.map Prod.fst) (valueEx W (ds.zip vs)) = F0)
    (hk0 : (F0.map Prod.fst).all (fun r => ds.contains r || liveS.contains r) = true)
    (hB : frameB ins keysH = true)
    (hkH : keysH.all (fun r => ds.contains r || liveS.contains r) = true)
    (hG : ∀ q ∈ G0, Vt q.1 = q.2) (hc : ∀ r ∈ keysH, Vt r = valueEx W (ds.zip vs) r)
    (hkT : liveT.all (fun r => (G0.map Prod.fst).contains r || keysH.contains r) = true) :
    SegD K A L g n s (vecFacts ds vs (factsFrom liveS W)) b (factsFrom liveT Vt) P := by
  have hfr := SegD.frame (H := factsFrom keysH (valueEx W (ds.zip vs))) hA hrun hcode hlen
    (by rw [map_fst_factsFrom]; exact hB) hS
  refine (hfr.weaken_start fun R hR => ?_).weaken_end fun R hR => ?_
  · refine (holds_append _ _ _).mpr ⟨?_, holds_vec_keys hdv hR hkH⟩
    rw [← hF0]
    exact holds_vec_keys hdv hR hk0
  · obtain ⟨h1, h2⟩ := (holds_append _ _ _).mp hR
    refine holds_of_pointwise fun r hr => ?_
    have h := List.all_eq_true.mp hkT r hr
    simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_map] at h
    rcases h with ⟨q, hq, rfl⟩ | hc'
    · rw [hG q hq]; exact holds_mem h1 hq
    · rw [hc r hc']; exact holds_mem h2 (mem_factsFrom hc')

/-- A piece without a run of its own registers: the facts after an event, restated as facts of
the updated value function on a live list they cover (for a successor reached by control code
only, or the checkpoint before it). -/
theorem holds_after {R : Nat → Option Value} {W Vt : Nat → Value} {ds : List Nat}
    {vs : List Value} {liveS liveT : List Nat} (hdv : ds.length = vs.length)
    (h : Holds R (vecFacts ds vs (factsFrom liveS W)))
    (hk : subAsc (liveT.filter fun r => !ds.contains r) liveS = true)
    (hV : ∀ r ∈ liveT, Vt r = valueEx W (ds.zip vs) r) : Holds R (factsFrom liveT Vt) := by
  refine holds_of_pointwise fun r hr => ?_
  rw [hV r hr]
  refine holds_vec hdv h r ?_
  by_cases hd : r ∈ ds
  · exact .inl hd
  · exact .inr (mem_of_subAsc hk r (List.mem_filter.mpr ⟨hr, by simpa using hd⟩))

variable {C : Code K A L g}

/-- **The step obligation across a conditional piece**: the thread is at `s` with facts `F`
after the event, the piece leads to the successor `d'` under `P` and kills the thread otherwise,
and the machine's transition is `across P d'`. -/
theorem cont_across {d d' : C.D} {e : Event} {u : TState} {s n : Nat}
    {F : List (Nat × Value)} {P : Prop} (hu : At u s F)
    (hseg : SegD K A L g n s F (C.pc d') (C.facts d') P)
    (hsub : C.sub d' = 0) (hacc : C.acc d' = []) (hinv : C.inv d')
    (hn : C.next d e = across P d') : C.Cont d e u := by
  by_cases hP : P
  · obtain ⟨t', hr, ht⟩ := (hseg u hu).1 hP
    exact .inl (.inr ⟨d', t', hn.trans (across_pos hP), run_rtg hr,
      ⟨⟨ht.1, ht.2.1.trans hsub.symm, ht.2.2.1.trans hacc.symm, ht.2.2.2.1, ht.2.2.2.2⟩, hinv⟩⟩)
  · exact .inr ⟨hn.trans (across_neg hP), (hseg u hu).2 hP⟩

/-- The step obligation across an unconditional segment. -/
theorem cont_seg {d d' : C.D} {e : Event} {u : TState} {s n : Nat}
    {F : List (Nat × Value)} (hu : At u s F)
    (hseg : Seg K A L g n s F (C.pc d') (C.facts d'))
    (hsub : C.sub d' = 0) (hacc : C.acc d' = []) (hinv : C.inv d')
    (hn : C.next d e = some (some d')) : C.Cont d e u := by
  obtain ⟨t', hr, ht⟩ := hseg u hu
  exact .inl (.inr ⟨d', t', hn, run_rtg hr,
    ⟨⟨ht.1, ht.2.1.trans hsub.symm, ht.2.2.1.trans hacc.symm, ht.2.2.2.1, ht.2.2.2.2⟩, hinv⟩⟩)

/-- The step obligation where the thread is already at the successor's site. -/
theorem cont_at {d d' : C.D} {e : Event} {u : TState}
    (hu : At u (C.pc d') (C.facts d')) (hsub : C.sub d' = 0) (hacc : C.acc d' = [])
    (hinv : C.inv d') (hn : C.next d e = some (some d')) : C.Cont d e u :=
  .inl (.inr ⟨d', u, hn, .refl,
    ⟨⟨hu.1, hu.2.1.trans hsub.symm, hu.2.2.1.trans hacc.symm, hu.2.2.2.1, hu.2.2.2.2⟩, hinv⟩⟩)

/-- **A generated run from the facts of a value function to the facts of the function with the
run's end values**, both on live lists: `SegD.cross` without an event, with the carried
registers computed (the target's live registers the run's end facts do not list). The side
conditions are Boolean checks on literal lists: the run's start registers are live at the start
(`hk0`), its end registers are distinct (`hnd`, decided), its code writes no carried register
(`hB`), and the carried registers are live at the start (`hkH`); `hk0` and `hkH` are one-pass
checks (`subAsc`), for which the lists are in ascending order, as the generators write them. -/
theorem SegD.run_land (hA : RulesFrame A) {n s b : Nat} {F0 G0 : List (Nat × Value)} {P : Prop}
    {ins : List Instr} {liveS liveT : List Nat} {W : Nat → Value}
    (hrun : SegD K A L g n s F0 b G0 P)
    (hcode : (K.code.drop s).take n = ins) (hlen : ins.length = n)
    (hS : ∀ i < n, Assumption.SegFreePc A (s + i))
    (hF0 : factsFrom (F0.map Prod.fst) W = F0)
    (hk0 : subAsc (F0.map Prod.fst) liveS = true)
    (hnd : decide (G0.map Prod.fst).Nodup = true)
    (hB : frameW ins (liveT.filter fun r => !(G0.map Prod.fst).contains r) = true)
    (hkH : subAsc (liveT.filter fun r => !(G0.map Prod.fst).contains r) liveS = true) :
    SegD K A L g n s (factsFrom liveS W) b (factsFrom liveT (valueEx W G0)) P := by
  refine SegD.cross (ds := []) (vs := []) (keysH := liveT.filter fun r =>
    !(G0.map Prod.fst).contains r) hA hrun hcode hlen hS rfl hF0 ?_ (frameB_of_frameW hB) ?_ ?_ ?_
    ?_
  · exact List.all_eq_true.mpr fun r hr => by simpa using mem_of_subAsc hk0 r hr
  · exact List.all_eq_true.mpr fun r hr => by simpa using mem_of_subAsc hkH r hr
  · exact fun q hq => valueEx_of_mem (of_decide_eq_true hnd) hq W
  · intro r hr
    have : r ∉ G0.map Prod.fst := by simpa using (List.mem_filter.mp hr).2
    rw [valueEx_of_not_mem this]
    rfl
  · refine List.all_eq_true.mpr fun r hr => ?_
    by_cases hG : r ∈ G0.map Prod.fst
    · exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr hG))
    · have : r ∈ liveT.filter fun r => !(G0.map Prod.fst).contains r :=
        List.mem_filter.mpr ⟨hr, by simpa using hG⟩
      exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr this))

/-! ### Scalar loads, with or without extension -/

/-- The value a scalar load of the bytes `bs` writes to its register: what the bytes rebuild to,
zero- or sign-extended when the register is wider than the element (then always an integer:
the bit pattern of what was read). -/
@[expose]
def loadedValue (a : MemAccess) (bs : List (Option Byte)) : Exec Value :=
  rebuild 3 bs >>= extendLoaded a.ext a.elem.width

theorem loadedValue_same {a : MemAccess} (he : a.ext = .same) (bs : List (Option Byte)) :
    loadedValue a bs = rebuild 3 bs := by
  unfold loadedValue
  rw [he]
  cases rebuild 3 bs <;> rfl

/-- After a load without `.nc` the thread is in `afterAccessLoad` for the bytes read, whatever
its extension (`fires_load` is the case without extension). -/
theorem fires_load_any {t u : TState} {a : MemAccess} {pc : Nat} {e : Event}
    (hk : a.kind = .load) (hnc : a.nc = false)
    (hf : Fires pc (eventTmpl A L g t (.mem a)) e (some u)) :
    ∃ r bs, e = ⟨pc, .rd r bs⟩ ∧ u = afterAccessLoad t a.ext a.elem.width a.regs bs := by
  by_cases he : a.ext = .same
  · obtain ⟨r, bs, rfl, rfl⟩ := fires_load hk hnc hf he
    exact ⟨r, bs, rfl, by rw [he, afterAccessLoad_same]⟩
  · have hloc : a.locSpace? = none := by
      simp [MemAccess.locSpace?, he]
    have hnotAtomic : a.rule ≠ some .threadAtomic := by
      rw [MemAccess.rule, hk]
      repeat' split
      all_goals simp_all
    have hacc : Fires pc (accessTmpl A L g t a) e (some u) → ∃ r bs, e = ⟨pc, .rd r bs⟩ ∧
        u = afterAccessLoad t a.ext a.elem.width a.regs bs := by
      intro hf
      rcases accessTmpl_load (A := A) (L := L) (g := g) (t := t) hk with ⟨f, h⟩ | ⟨r, -, -, h⟩ |
        ⟨r, k, hn, -⟩
      · rw [h] at hf
        exact absurd hf.2 (by simp)
      · rw [h] at hf
        obtain ⟨bs, -, rfl, hu⟩ := hf
        exact ⟨_, bs, rfl, Option.some.inj hu⟩
      · simp [hnc] at hn
    simp only [eventTmpl, memTmpl] at hf
    split at hf
    · rename_i hl _
      rw [hloc] at hl
      cases hl
    · rename_i hrule
      exact absurd hrule hnotAtomic
    · split at hf
      · exact hacc hf
      · exact absurd hf.2 (by simp)

/-- **A scalar load**, in continuation form: for bytes whose value is `v` (`loadedValue`) the
caller gets the state after the load with `v` at the destination and the other facts; bytes
without a value fault the thread, where the machine stops. -/
theorem step_load_x {d : C.D} {gd : Option (Nat × Bool)} {a : MemAccess} {r : Nat}
    (hc0 : K.code[C.pc d]? = some ⟨gd, .mem a⟩) (hk : a.kind = .load) (hnc : a.nc = false)
    (hregs : a.regs = [r]) (hs : C.sub d = 0) (ha : C.acc d = [])
    (hok : ∀ x bs v, loadedValue a bs = .ok v → C.inv d →
      ∀ u, At u (C.pc d + 1) (vecFacts [r] [v] (C.facts d)) → C.Cont d ⟨C.pc d, .rd x bs⟩ u)
    (herr : ∀ x bs f, loadedValue a bs = .error f → C.next d ⟨C.pc d, .rd x bs⟩ = none) :
    C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  have h0 := Code.at_of_atD h hs ha
  obtain ⟨x, bs, rfl, rfl⟩ := fires_load_any hk hnc hf
  rw [hregs]
  cases hv : loadedValue a bs with
  | error f =>
    refine .inr ⟨herr x bs f hv, Machine.dead_of_fault (f := f) ?_⟩
    have hv' : (rebuild 3 bs >>= extendLoaded a.ext a.elem.width) = .error f := hv
    simp only [afterAccessLoad, hv']
  | ok v =>
    have hv' : (rebuild 3 bs >>= extendLoaded a.ext a.elem.width) = .ok v := hv
    have hst : afterAccessLoad t a.ext a.elem.width [r] bs = PTX.next (setReg t r v) := by
      have hs0 := h0.2.1
      have ha0 := h0.2.2.1
      simp only [afterAccessLoad, hv']
      cases t
      simp_all [PTX.next, setReg, setRegs]
    rw [hst]
    have h1 : At t (C.pc d) (dropReg r (C.facts d)) := h0.mono (holds_dropReg r h0.2.2.2.2)
    have hr : ∀ q ∈ dropReg r (C.facts d), q.1 ≠ r := fun q hq => by
      simpa using (List.mem_filter.mp hq).2
    exact hok x bs v hv hi _ (At.set h1 hr)

/-! ### Stores -/

/-- **A scalar store (or the last element of a vector store)**, in continuation form. -/
theorem step_store_x {d : C.D} {gd : Option (Nat × Bool)} {a : MemAccess}
    (hc0 : K.code[C.pc d]? = some ⟨gd, .mem a⟩) (hk : a.kind = .store)
    (hsub : ¬ C.sub d + 1 < a.srcs.length) (ha : C.acc d = [])
    (hok : ∀ x bs, C.inv d → ∀ u, At u (C.pc d + 1) (C.facts d) →
      C.Cont d ⟨C.pc d, .wr x bs⟩ u) : C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  obtain ⟨x, bs, rfl, rfl⟩ := fires_st hk hf
  rw [afterStore_last (by rw [h.2.1]; exact hsub)]
  exact hok x bs hi _ ⟨by simp [h.1], rfl, h.2.2.1.trans ha, h.2.2.2.1, h.2.2.2.2⟩

/-! ### Warp matrix instructions -/

/-- The common part of `step_matrix_x` and `step_ldmatrix_mx_x`: a matrix event that continues
as `afterMatrix t w ds`, in continuation form. Received bytes that do not rebuild fault the
thread, where the machine stops. -/
theorem step_afterMatrix_x {d : C.D} {ins0 : Instr} {op : MatrixOp} {w : Nat} {ds : List Nat}
    (hc0 : K.code[C.pc d]? = some ins0)
    (hfire : ∀ {t e u}, C.AtD d t → Fires (C.pc d) (eventTmpl A L g t ins0.op) e (some u) →
      ∃ own recv, e = ⟨C.pc d, .matrix op own recv⟩ ∧ u = afterMatrix t w ds recv)
    (hnd : ds.Nodup)
    (hok : ∀ own recv vs, matrixVals w ds.length recv = .ok vs → C.inv d →
      ∀ u, At u (C.pc d + 1) (vecFacts ds vs (C.facts d)) →
        C.Cont d ⟨C.pc d, .matrix op own recv⟩ u)
    (herr : ∀ own recv f, matrixVals w ds.length recv = .error f →
      C.next d ⟨C.pc d, .matrix op own recv⟩ = none) : C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  obtain ⟨own, recv, rfl, rfl⟩ := hfire h hf
  cases hv : matrixVals w ds.length recv with
  | error f =>
    rw [afterMatrix_fault hv]
    exact .inr ⟨herr own recv f hv, Machine.dead_of_fault (f := f) rfl⟩
  | ok vs =>
    rw [afterMatrix_ok hv]
    exact hok own recv vs hv hi _ (at_afterMatrix h.1 h.2.2.2.1 h.2.2.2.2 hnd)

/-- **`mma.sync` and `movmatrix`** (one event), in continuation form: the caller gets the state
after the event with the rebuilt values `vs` at the destinations. -/
theorem step_matrix_x {d : C.D} {gd : Option (Nat × Bool)} {i : MatrixInstr} {w : Nat}
    (hc0 : K.code[C.pc d]? = some ⟨gd, .matrix i⟩) (hop : ∀ m, i.op ≠ .move m)
    (hw : matrixDstBits i.op = w) (hnd : i.dsts.Nodup)
    (hok : ∀ own recv vs, matrixVals w i.dsts.length recv = .ok vs → C.inv d →
      ∀ u, At u (C.pc d + 1) (vecFacts i.dsts vs (C.facts d)) →
        C.Cont d ⟨C.pc d, .matrix i.op own recv⟩ u)
    (herr : ∀ own recv f, matrixVals w i.dsts.length recv = .error f →
      C.next d ⟨C.pc d, .matrix i.op own recv⟩ = none) : C.StepOk d :=
  step_afterMatrix_x hc0 (fun _ hf => hw ▸ fires_matrix_recv hop hf) hnd hok herr

/-- **`ldmatrix`, second sub-step** (the matrix event), in continuation form. -/
theorem step_ldmatrix_mx_x {d : C.D} {gd : Option (Nat × Bool)} {i : MatrixInstr}
    {m : MatrixMove} (hc0 : K.code[C.pc d]? = some ⟨gd, .matrix i⟩) (hop : i.op = .move m)
    (hst : m.store = false) (hsub : C.sub d ≠ 0) (hnd : i.dsts.Nodup)
    (hok : ∀ own recv vs, matrixVals 32 i.dsts.length recv = .ok vs → C.inv d →
      ∀ u, At u (C.pc d + 1) (vecFacts i.dsts vs (C.facts d)) →
        C.Cont d ⟨C.pc d, .matrix (.move m) own recv⟩ u)
    (herr : ∀ own recv f, matrixVals 32 i.dsts.length recv = .error f →
      C.next d ⟨C.pc d, .matrix (.move m) own recv⟩ = none) : C.StepOk d :=
  step_afterMatrix_x hc0 (fun {t} _ _ h hf => by
    obtain ⟨recv, he, hu⟩ := fires_ldmatrix_mx hop hst
      (fun hc => hsub (h.2.1.symm.trans hc.2)) hf
    exact ⟨_, recv, he, hu⟩) hnd hok herr

/-- **`stmatrix`, second sub-step** (the row write), in continuation form. -/
theorem step_stmatrix_wr_x {d : C.D} {gd : Option (Nat × Bool)} {i : MatrixInstr}
    {m : MatrixMove} (hc0 : K.code[C.pc d]? = some ⟨gd, .matrix i⟩) (hop : i.op = .move m)
    (hst : m.store = true) (hsub : C.sub d ≠ 0)
    (hok : ∀ x bs, C.inv d → ∀ u, At u (C.pc d + 1) (C.facts d) →
      C.Cont d ⟨C.pc d, .wr x bs⟩ u) : C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  obtain ⟨loc, -, rfl, rfl⟩ := fires_stmatrix_wr hop hst (fun hc => hsub (h.2.1.symm.trans hc)) hf
  exact hok _ _ hi _ ⟨by simp [PTX.next, h.1], rfl, rfl, h.2.2.2.1, h.2.2.2.2⟩

/-! ### An unpack as a piece -/

/-- **`mov.b<w> {lo, hi}, a` as a piece checked against stated values**: from the facts `F` to
the facts `G`, which are checked by evaluation, when the value of `a`
unpacks; otherwise the thread is dead. -/
theorem unpack_piece (hM : CoreMoves A) (hS : Assumption.NoSegments A) {w pc lo hi a : Nat}
    {F G : List (Nat × Value)} (hw : w = 32 ∨ w = 64)
    (hc : K.code[pc]? = some ⟨none, .move ⟨.unpack, .int .b w, [some lo, some hi], [.reg a]⟩⟩)
    (ha : (F.map Prod.fst).contains a = true) (hne : (lo != hi) = true)
    (hcov : (G.map Prod.fst).all (fun r => r == lo || r == hi ||
      (F.map Prod.fst).contains r) = true)
    (hG : factsFrom (G.map Prod.fst) (valueEx (scalarLookup F)
      [(hi, (splitValue w (scalarLookup F a)).2), (lo, (splitValue w (scalarLookup F a)).1)]) = G) :
    SegD K A L g 1 pc F (pc + 1) G (∃ x, unpackE w (scalarLookup F a) = .ok x) := by
  intro t ht
  have hreg := regsOfLookup ht.2.2.2.2
  have hra := hreg a (by simpa using ha)
  have he := exec_unpackE (L := L) (g := g) (lo := lo) (hi := hi) hM hS hw hra
  have hlh : lo ≠ hi := by simpa using hne
  refine ⟨fun ⟨x, hx⟩ => ?_, fun hno => ?_⟩
  · rw [hx] at he
    have hxs := unpackE_eq hx
    refine ⟨_, run_local hc rfl ht he, by simp [PTX.next, setReg, ht.1], ht.2.1, ht.2.2.1,
      ht.2.2.2.1, ?_⟩
    rw [← hG]
    refine holds_of_pointwise fun r hr => ?_
    have hcr := List.all_eq_true.mp hcov r hr
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hcr
    by_cases e2 : r = hi
    · subst e2
      simp [PTX.next, setReg, valueEx, hxs]
    · by_cases e1 : r = lo
      · subst e1
        have hb : (r == hi) = false := by simpa using e2
        simp [PTX.next, setReg, valueEx, List.lookup, hb, Function.update_of_ne e2, hxs]
      · have hrF : r ∈ F.map Prod.fst := by
          rcases hcr with (h | h) | h
          · exact absurd h e1
          · exact absurd h e2
          · exact h
        have hb1 : (r == hi) = false := by simpa using e2
        have hb2 : (r == lo) = false := by simpa using e1
        simp only [PTX.next, setReg, Function.update_of_ne e2, Function.update_of_ne e1, valueEx,
          List.lookup, hb1, hb2, Option.getD_none]
        exact hreg r hrF
  · rcases hE : unpackE w (scalarLookup F a) with f | x
    · rw [hE] at he
      exact dead_of_error (hc.symm ▸ by rw [ht.1]) rfl ht.2.2.2.1 he
    · exact absurd ⟨x, hE⟩ hno

end
end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

/-! # The static kind of every register

The value a register holds has one form wherever the register is live: a predicate, an
integer of the declared width, the address of a by-value parameter object
(`mov.b64 %rd, <parameter>`) or its generic address (`cvta.param.u64`), or an opaque value
(what a load or a warp matrix instruction returned, what the data path computed from it,
and the cluster address a `mapa` wrote). The registers the 21 loads of the offsets array
write are 64-bit integers. Register ids follow the declaration order of the PTX. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread

inductive RegKind where
  | pred
  | word (bits : Nat)
  | paramPtr (i : Nat)
  /-- The generic address of the by-value parameter object `i` (`cvta.param.u64`). -/
  | gparamPtr (i : Nat)
  | opaque

/-- Bit `r % 64` of word `r / 64` is set when register `r` is opaque (2222
registers). -/
@[expose]
def opaqueWords : List Nat :=
  [0, 18446744069414584320, 18446744073709551615, 18446744073709551615, 1125899906842623, 0, 0, 0,
      1148417905382129664, 0, 0, 0, 0, 0, 0, 0, 0, 4123168604160, 16429131440588782592,
      18446497783104929791, 18446744043644780543, 18446744073705881599, 17437937757178560063,
      18446744073709551615, 18446744073607839743, 18446744073709027327, 18446743523953467135,
      18446743506773868015, 17293822533669224414, 17293822566888112125, 18446744073172680705,
      140735342968831, 0, 18446744073709551552, 18446744073709551615, 17275808170593223743,
      18433161789119069171, 18446744073709551615, 18446744073709551615, 18446744073709551615,
      18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615,
      36028797018963967, 18446744073709486080, 18446744073709551615, 18446744073709551615,
      18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615,
      18446744073709551615, 21990232817663]

/-- Whether register `r` is opaque. -/
@[expose]
def isOpaque (r : Nat) : Bool := Nat.testBit (opaqueWords.getD (r / 64) 0) (r % 64)

/-- The kind of a register that is not opaque, by its declaration. -/
@[expose]
def plainKind (r : Nat) : RegKind :=
  bif Nat.blt r 89 then .pred
  else bif Nat.blt r 306 then .word 16
  else bif Nat.blt r 2246 then .word 32
  else bif Nat.blt r 2251 then .word 64
  else bif Nat.blt r 2262 then .paramPtr (r - 2251)
  else bif Nat.blt r 2291 then .word 64
  else bif Nat.blt r 2292 then .gparamPtr 8
  else bif Nat.blt r 2873 then .word 64
  else bif Nat.blt r 2874 then .gparamPtr 0
  else bif Nat.blt r 2875 then .word 64
  else bif Nat.blt r 2876 then .gparamPtr 1
  else bif Nat.blt r 2877 then .gparamPtr 2
  else bif Nat.blt r 2878 then .gparamPtr 3
  else bif Nat.blt r 2879 then .gparamPtr 4
  else bif Nat.blt r 2880 then .gparamPtr 5
  else bif Nat.blt r 2881 then .gparamPtr 6
  else bif Nat.blt r 2882 then .gparamPtr 7
  else bif Nat.blt r 2883 then .gparamPtr 10
  else bif Nat.blt r 3410 then .word 64
  else bif Nat.blt r 3411 then .gparamPtr 9
  else bif Nat.blt r 3415 then .word 64
  else bif Nat.blt r 3416 then .word 32
  else bif Nat.blt r 3417 then .pred
  else bif Nat.blt r 3418 then .word 32
  else bif Nat.blt r 3419 then .pred
  else bif Nat.blt r 3420 then .word 32
  else bif Nat.blt r 3421 then .pred
  else bif Nat.blt r 3422 then .word 32
  else bif Nat.blt r 3423 then .pred
  else bif Nat.blt r 3424 then .word 32
  else bif Nat.blt r 3434 then .pred
  else bif Nat.blt r 3435 then .word 32
  else bif Nat.blt r 3436 then .pred
  else bif Nat.blt r 3437 then .word 32
  else .pred

theorem plainKind_ne (r : Nat) : plainKind r ≠ .opaque := by
  unfold plainKind
  cases Nat.blt r 89
  rotate_left
  · intro h; cases h
  cases Nat.blt r 306
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2246
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2251
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2262
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2291
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2292
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2873
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2874
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2875
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2876
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2877
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2878
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2879
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2880
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2881
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2882
  rotate_left
  · intro h; cases h
  cases Nat.blt r 2883
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3410
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3411
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3415
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3416
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3417
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3418
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3419
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3420
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3421
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3422
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3423
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3424
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3434
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3435
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3436
  rotate_left
  · intro h; cases h
  cases Nat.blt r 3437
  rotate_left
  · intro h; cases h
  intro h; cases h

/-- The kind of register `r`. -/
@[expose]
def kind (r : Nat) : RegKind := bif isOpaque r then .opaque else plainKind r

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

/-! # Generic thread-layer lemmas and tactics the library does not have

Candidates for `Lemmas/Flow/Step/` (nothing here names the kernel except the last section):

* `seg_ldParam`: a scalar `ld.param` as a one-step segment from a launch fact
  `L.params p = some x`. Evaluation cannot read `L.params` of a symbolic launch.
* `step_elect_rec`: the election combinator whose successors are functions of the elected lane
  (`Code.step_elect` fixes one successor per outcome, so a machine cannot record the leader).
* `lands_cut`: a successor reached through a checkpoint with stated facts.
* `seg_setp_word`, `dead_setp_noWord`: the first integer read (`setp` against an immediate) of
  a register holding any value an event returned: one step on its word (`wordOf`), or death.
* `shfl_word_step`: the step of a shuffle (with validity predicate) whose value that `setp`
  reads: continue with the word, or stop at a dead thread; the machine never gives up.
* `elect_step`: the `.elect` branch of `site_step` with `step_elect_rec` and a cut after the
  election's guarded moves.

The last section proves, for this kernel's assumption list, that no assumption takes a segment
(`segFree`) and gives `seg_sym` its two side-goal tactics (`sym_local_none`, `sym_seg_free`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.PCC

noncomputable section

abbrev wordOf := Value.bitPattern

theorem wordOf_bits (w : Nat) (x : BitVec 64) : wordOf (.bits w x) = some x.toNat := rfl

private theorem readBits_word {L : Launch} {g : Nat} {t : TState} {w r : Nat}
    {v : Value} {n : Nat} (hr : t.regs r = some v)
    (hn : wordOf v = some n) :
    readBits L g t w (.reg r) = .ok (truncBits w (BitVec.ofNat 64 n)) := by
  cases v <;> simp_all [readBits, readReg, wordOf, Value.bitPattern, bind, Except.bind, pure,
    Except.pure]
  subst hn
  simp

private theorem readBits_noWord {L : Launch} {g : Nat} {t : TState} {w r : Nat}
    {v : Value} (hr : t.regs r = some v)
    (hn : wordOf v = none) : ∃ f, readBits L g t w (.reg r) = .error f := by
  change v.bitPattern = none at hn
  cases v <;> try (simp [Value.bitPattern] at hn; done)
  all_goals simp only [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
  all_goals first | exact ⟨_, rfl⟩ | (rw [hn]; exact ⟨_, rfl⟩)

private theorem readBits_imm {L : Launch} {g : Nat} {t : TState} {w : Nat} {x : Int} :
    readBits L g t w (.imm x) = .ok (truncBits w (BitVec.ofInt 64 x)) := rfl

section Generic

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- **A scalar `ld.param` as a one-step segment**: the destination holds the parameter's bits,
given that the launch passes the parameter (`hx`), that no assumption gives the instruction a
rule (`hL`) and that none takes a segment there (`hA`). -/
theorem seg_ldParam {pc d w : Nat} {p : String} {x : BitVec 64} {ty : DType}
    {F : List (Nat × Value)}
    (hc : K.code[pc]? = some ⟨none, .mem
      { kind := .load, space := some .param, sem := .weak, elem := ty,
        addr := ⟨.param p false, 0⟩, dsts := [some d] }⟩)
    (hx : L.params p = some x) (hd : ∀ r ∈ F, r.1 ≠ d)
    (hL : NoRuleAt A L g pc (.mem
      { kind := .load, space := some .param, sem := .weak, elem := ty,
        addr := ⟨.param p false, 0⟩, dsts := [some d] }))
    (hA : Assumption.SegFreePc A pc) (hw : ty.width = w := by rfl)
    (hr : MemAccess.rule
      { kind := .load, space := some .param, sem := .weak, elem := ty,
        addr := ⟨.param p false, 0⟩, dsts := [some d] } = some .threadMove := by rfl) :
    Seg K A L g 1 pc F (pc + 1) ((d, .bits w (truncBits w x)) :: F) := by
  intro t h
  refine ⟨_, run_local hc rfl h ?_, At.set h hd⟩
  rw [V5.Core.execLocalA_of_noSeg_noRule (V5.Core.SegFreePc.at hA h.1) (hL t h.1)]
  rw [execLocal_mem hr]
  simp [execMove, MemAccess.regs, hx, hw, pure, Except.pure]

/-- **`setp` of a register that holds any value with a word, against an immediate**, as a
one-step segment: the comparison of the word (`wordOf`, the integer an integer instruction reads
from the value), whatever kind of value the register holds. The first integer read of a value an
event returned (a shuffle's, a load's) goes through this lemma, so that the machine need not
restrict the kind of the value. -/
theorem seg_setp_word {pc d r w : Nat} {c : Cmp} {k : IType} {imm : Int} {v : Value} {n : Nat}
    {F : List (Nat × Value)}
    (hc : K.code[pc]? = some ⟨none,
      .int ⟨.setp c none, .int k w, false, [some d], [.reg r, .imm imm]⟩⟩)
    (hr : (r, v) ∈ F) (hn : wordOf v = some n) (hd : ∀ q ∈ F, q.1 ≠ d)
    (hL : NoRuleAt A L g pc
      (.int ⟨.setp c none, .int k w, false, [some d], [.reg r, .imm imm]⟩))
    (hA : Assumption.SegFreePc A pc)
    (hrule : IntInstr.rule ⟨.setp c none, .int k w, false, [some d], [.reg r, .imm imm]⟩ =
      some .threadInt := by rfl) :
    Seg K A L g 1 pc F (pc + 1)
      ((d, .pred (compare c k w (truncBits w (BitVec.ofNat 64 n))
        (truncBits w (BitVec.ofInt 64 imm)))) :: F) := by
  intro t h
  have hreg := holds_mem h.2.2.2.2 hr
  have he : execLocalA A L g t
      (.int ⟨.setp c none, .int k w, false, [some d], [.reg r, .imm imm]⟩) =
      .ok (PTX.next (setReg t d (.pred (compare c k w (truncBits w (BitVec.ofNat 64 n))
        (truncBits w (BitVec.ofInt 64 imm)))))) := by
    rw [execLocalA_core hL hA h.1, execLocal_int hrule]
    simp [execInt, DType.width, DType.kind?, readBits_word hreg hn, readBits_imm, bind,
      Except.bind, pure, Except.pure]
  exact ⟨_, run_local hc rfl h he, At.set h hd⟩

/-- **`setp` of a register that holds a value without a word kills the thread** (a pointer, a
cache policy, a value without a bit pattern: the integer read faults). -/
theorem dead_setp_noWord {pc d r w : Nat} {c : Cmp} {k : IType} {imm : Int} {v : Value}
    {F : List (Nat × Value)}
    (hc : K.code[pc]? = some ⟨none,
      .int ⟨.setp c none, .int k w, false, [some d], [.reg r, .imm imm]⟩⟩)
    (hr : (r, v) ∈ F) (hn : wordOf v = none)
    (hL : NoRuleAt A L g pc
      (.int ⟨.setp c none, .int k w, false, [some d], [.reg r, .imm imm]⟩))
    (hA : Assumption.SegFreePc A pc)
    (hrule : IntInstr.rule ⟨.setp c none, .int k w, false, [some d], [.reg r, .imm imm]⟩ =
      some .threadInt := by rfl) :
    DeadFrom K A L g pc F := by
  refine DeadFrom.local_error hc rfl fun R cf hR => ?_
  obtain ⟨f, hf⟩ := readBits_noWord (L := L) (g := g) (t := ⟨pc, R, cf, 0, [], none⟩) (w := w)
    (holds_mem hR hr) hn
  refine ⟨f, ?_⟩
  rw [execLocalA_core hL hA rfl, execLocal_int hrule]
  simp [execInt, DType.width, hf, bind, Except.bind]

/-- The keys of facts with one more explicit fact in front are apart from `d`. -/
theorem keys_cons {F : List (Nat × Value)} {d k : Nat} {v : Value} (hk : k ≠ d)
    (h : ∀ q ∈ F, q.1 ≠ d) : ∀ q ∈ (k, v) :: F, q.1 ≠ d := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hk
  · exact h q hq

variable {C : Code K A L g}

/-- An election into predicate `p` and, if `dst` names one, the leader register, whose machine
records the elected lane: the elected lane continues to `dl ld`, the others to `ds ld`
(`Code.step_elect` with successors that depend on the leader). -/
theorem step_elect_rec {d : C.D} {dl ds : Nat → C.D} {gd : Option (Nat × Bool)}
    {ty : Option DType} {dst : Option Nat} {p : Nat} {mask : Opnd}
    (hc0 : K.code[C.pc d]? = some ⟨gd, .warp ⟨.elect, ty, [dst, some p], [], some mask⟩⟩)
    (hp : ∀ q ∈ C.facts d, q.1 ≠ p)
    (hd : ∀ r ∈ dst, (∀ q ∈ C.facts d, q.1 ≠ r) ∧ r ≠ p)
    (hnl : ∀ mk inst ld, laneOf L g = ld →
      C.next d ⟨C.pc d, .elect mk inst ld⟩ = some (some (dl ld)))
    (hns : ∀ mk inst ld, laneOf L g ≠ ld →
      C.next d ⟨C.pc d, .elect mk inst ld⟩ = some (some (ds ld)))
    (hs : C.sub d = 0) (ha : C.acc d = [])
    (hll : ∀ ld, C.Lands d (C.pc d + 1)
      ((p, .pred true) :: Code.electFacts dst ld (C.facts d)) (dl ld))
    (hls : ∀ ld, C.Lands d (C.pc d + 1)
      ((p, .pred false) :: Code.electFacts dst ld (C.facts d)) (ds ld)) : C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  have h0 := Code.at_of_atD h hs ha
  obtain ⟨mk, inst, ld, rfl, rfl⟩ := fires_elect hf
  have h1 : ∃ t1, At t1 (C.pc d) (Code.electFacts dst ld (C.facts d)) ∧
      (dst.elim t fun r => setReg t r (.bits 32 (BitVec.ofNat 64 ld))) = t1 := by
    cases dst with
    | none => exact ⟨t, h0, rfl⟩
    | some r =>
      obtain ⟨hr, -⟩ := hd r rfl
      exact ⟨setReg t r (.bits 32 (BitVec.ofNat 64 ld)), ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1,
        Function.update_self .., holds_update h0.2.2.2.2 hr⟩, rfl⟩
  obtain ⟨t1, ht1, he⟩ := h1
  rw [he]
  have hp' : ∀ q ∈ Code.electFacts dst ld (C.facts d), q.1 ≠ p := by
    cases dst with
    | none => exact hp
    | some r =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (hd r rfl).2
      · exact hp q hq
  by_cases hld : laneOf L g = ld
  · have hb : (laneOf L g == ld) = true := by simp [hld]
    rw [hb]
    exact (hll ld).cont hi (hnl mk inst ld hld) (At.set ht1 hp')
  · have hb : (laneOf L g == ld) = false := by simp [hld]
    rw [hb]
    exact (hls ld).cont hi (hns mk inst ld hld) (At.set ht1 hp')

/-- **A successor reached through a cut**: a segment to the checkpoint `q` with the facts `H`,
then the successor from there. -/
theorem lands_cut {d d' : C.D} {s q : Nat} {F H : List (Nat × Value)}
    (h1 : ∃ n, Seg K A L g n s F q H) (h2 : C.Lands d q H d') : C.Lands d s F d' :=
  ⟨fun hi => Seg.comp_ex h1 (h2.seg hi), h2.sub, h2.acc, h2.inv⟩

end Generic

/-- `elect_step q H trans [lemmas] seg_by (tac) inv_by (tac) guard_by (tac)`: the
obligation `C.StepAt d` of a literal election site whose successors record the elected lane
(`step_elect_rec`). The code after an election starts with guarded moves (`@%px mov.s32 %r, 1`),
which `seg_sym` does not walk; each successor's segment is cut at `q`, after them, with the facts
`H ld b` (`ld` the elected lane, `b` whether this lane is it): the piece to `q` is evaluated
(`seg_auto`, the guard being a literal there) and the rest goes as at any site (`lands_auto`). -/
syntax "elect_step " term:max term:max " trans " "[" Lean.Parser.Tactic.simpLemma,* "]"
  " seg_by " "(" tacticSeq ")" " inv_by " "(" tacticSeq ")" " guard_by " "(" tacticSeq ")" :
  tactic

macro_rules
  | `(tactic| elect_step $q $H trans [$ls,*] seg_by ($seg) inv_by ($inv)
      guard_by ($gd)) =>
    `(tactic| (
      refine PTX.PCC.Code.StepAt.of ?site ?_
      case site => site_event ($gd)
      refine' (PTX.Kernels.FlashKdaFwd.Proof.Thread.step_elect_rec (dl := ?dl) (ds := ?ds)
        ?hc ?hp ?hd ?hnl ?hns ?hs ?ha ?hll ?hls)
      case hc => code_lookup
      case hs => rfl
      case ha => rfl
      case hp => fact_free
      case hd =>
        intro r hr
        first | (cases hr; done) | (cases hr; exact ⟨by fact_free, by decide⟩)
      case hnl => intro mk inst ld hld; next_simp [hld, $ls,*]
      case hns => intro mk inst ld hld; next_simp [hld, $ls,*]
      case hll =>
        intro ld
        refine PTX.Kernels.FlashKdaFwd.Proof.Thread.lands_cut (q := $q) (H := $H ld true) ?_ ?_
        · site_norm
          dsimp only [PTX.PCC.Code.electFacts]
          seg_sym using $seg
        · lands_auto ($seg) ($inv)
      case hls =>
        intro ld
        refine PTX.Kernels.FlashKdaFwd.Proof.Thread.lands_cut (q := $q) (H := $H ld false) ?_ ?_
        · site_norm
          dsimp only [PTX.PCC.Code.electFacts]
          seg_sym using $seg
        · lands_auto ($seg) ($inv)))

section
section Generic
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {C : Code K A L g}

/-- A shuffle into register `r` and validity predicate `p` whose machine's successor is a
function `nv` of the received value and its validity. -/
theorem step_recorded_shuffle {d : C.D} {nv : Value → Bool → Option (Option C.D)}
    {gd : Option (Nat × Bool)} {mode : ShflMode} {ty : Option DType} {r p : Nat}
    {a b c mask : Opnd}
    (hc0 : K.code[C.pc d]? = some ⟨gd, .warp ⟨.shfl mode, ty, [some r, some p], [a, b, c],
      some mask⟩⟩)
    (hr : ∀ q ∈ C.facts d, q.1 ≠ r) (hp : ∀ q ∈ C.facts d, q.1 ≠ p) (hrp : r ≠ p)
    (hn : ∀ m av bv cv recv ok, C.next d ⟨C.pc d, .shfl m av bv cv recv ok⟩ = nv recv ok)
    (hs : C.sub d = 0) (ha : C.acc d = [])
    (hdead : ∀ recv ok u, nv recv ok = none →
      At u (C.pc d + 1) ((p, .pred ok) :: (r, recv) :: C.facts d) →
      Machine.Dead (K := K) (A := A) (L := L) (g := g) u)
    (hl : ∀ recv ok d', nv recv ok = some (some d') →
      C.Lands d (C.pc d + 1) ((p, .pred ok) :: (r, recv) :: C.facts d) d') : C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  have h0 := Code.at_of_atD h hs ha
  obtain ⟨av, bv, cv, recv, ok, rfl, rfl⟩ := fires_shfl (p := some p) hf
  have h1 : At (setReg t r recv) (C.pc d) ((r, recv) :: C.facts d) :=
    ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, Function.update_self .., holds_update h0.2.2.2.2 hr⟩
  have hp' : ∀ q ∈ (r, recv) :: C.facts d, q.1 ≠ p := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hrp
    · exact hp q hq
  have hu := At.set (v := .pred ok) h1 hp'
  have heq := hn mode av bv cv recv ok
  rcases hnv : nv recv ok with _ | _ | d'
  · exact .inr ⟨heq.trans hnv, hdead recv ok _ hnv hu⟩
  · exact .inl (.inl (heq.trans hnv))
  · exact (hl recv ok d' hnv).cont hi (heq.trans hnv) hu

end Generic
end

/-- `shfl_word_step trans [lemmas] seg_by (tac) inv_by (tac) guard_by (tac)`: the obligation
`C.StepAt d` of a literal shuffle site with a validity predicate whose received value the code
reads once, by the `setp` (register against immediate) right after the shuffle. The machine's
transition is `match wordOf v with | some n => some (some _) | none => none`: a value with a
word continues (the `setp` is one step by `seg_setp_word`, the rest as at any site), any other
value is dead at the `setp` (`dead_setp_noWord`). `site_step` has no branch for a shuffle with
a dead outcome and a validity predicate. -/
syntax "shfl_word_step " "trans " "[" Lean.Parser.Tactic.simpLemma,* "]"
  " seg_by " "(" tacticSeq ")" " inv_by " "(" tacticSeq ")" " guard_by " "(" tacticSeq ")" :
  tactic

macro_rules
  | `(tactic| shfl_word_step trans [$ls,*] seg_by ($seg) inv_by ($inv) guard_by ($gd)) =>
    `(tactic| (
      refine PTX.PCC.Code.StepAt.of ?site ?_
      case site => site_event ($gd)
      refine' (PTX.Kernels.FlashKdaFwd.Proof.Thread.step_recorded_shuffle (nv := ?nv)
        ?hc ?hr ?hp ?hrp ?hn ?hs ?ha ?hdead ?hl)
      case hc => code_lookup
      case hs => rfl
      case ha => rfl
      case hr => fact_free
      case hp => fact_free
      case hrp => decide
      case hn => intro m av bv cv recv ok; next_simp [$ls,*]; done
      case hdead =>
        intro v ok u hv
        beta_reduce at hv
        split at hv
        · cases hv
        · refine (show PTX.PCC.DeadFrom _ _ _ _ _ _ from ?_) u
          exact PTX.Kernels.FlashKdaFwd.Proof.Thread.dead_setp_noWord (by code_lookup)
            (List.mem_cons_of_mem _ List.mem_cons_self) (by assumption) (by sym_local_none)
            (by sym_seg_free)
      case hl =>
        intro v ok d' hv
        beta_reduce at hv
        split at hv
        · have hd := Option.some.inj (Option.some.inj hv)
          subst hd
          refine PTX.Kernels.FlashKdaFwd.Proof.Thread.lands_cut
            ⟨1, PTX.Kernels.FlashKdaFwd.Proof.Thread.seg_setp_word (by code_lookup)
              (List.mem_cons_of_mem _ List.mem_cons_self) (by assumption)
              (PTX.Kernels.FlashKdaFwd.Proof.Thread.keys_cons (by decide)
                (PTX.Kernels.FlashKdaFwd.Proof.Thread.keys_cons (by decide) (by fact_free)))
              (by sym_local_none) (by sym_seg_free)⟩ ?_
          try simp only [$ls,*]
          lands_auto ($seg) ($inv)
        · cases hv))

open Lean Meta Simp in
/-- `cmpLit`: a comparison of closed words (`PTX.compare c k w x y`, the term of `setp`, also
under the abbreviations `scmp`/`scmpi`) is its Boolean, by evaluation. A transition whose branch
condition is closed (a register the path set to a constant, compared with a constant) then has
no `if` for that branch. -/
dsimproc_decl cmpLit (PTX.compare _ _ _ _ _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  let r ← whnfD e
  if r.isConstOf ``Bool.true || r.isConstOf ``Bool.false then return .done r
  return .continue

/-! ### The kernel's assumptions at the thread layer's instructions -/

/-- No assumption of the kernel takes a segment as one step (each element by the library's
`seg_free_elem`, whatever the length of the list). -/
theorem noSegments : Assumption.NoSegments Assumptions.all := by
  unfold Assumptions.all
  no_segments

/-- No assumption takes a segment at any program counter. -/
theorem segFree {pc : Nat} : Assumption.SegFreePc Assumptions.all pc :=
  noSegments.segFreePc

/-- `asms_none`: no assumption of the kernel gives the instruction of the goal
(`NoRuleAt Assumptions.all L g pc op`, `op` a literal instruction) a rule of its own: each
assumption's hook evaluated on the instruction, whatever the length of the list. It fails on
the forms `sharedBits` reads through the state (`shr.u64 _, _, 3`, `xor.b64` of two registers)
and on the float forms of `idealArith`, `approx` and `narrow`, which have their own step lemmas. -/
macro "asms_none" : tactic => `(tactic| (
  intro t _
  simp only [PTX.Kernels.FlashKdaFwd.Assumptions.all, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true]
  repeat' constructor
  all_goals rfl))

macro_rules | `(tactic| sym_local_none) => `(tactic| asms_none)

macro_rules
  | `(tactic| sym_seg_free) => `(tactic| exact PTX.Kernels.FlashKdaFwd.Proof.Thread.segFree)

end
end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

/-! # Parameter names of the kernel, as literals

The decoded code names a kernel parameter by the mangled kernel name followed by `_param_<n>`
(1,425 characters). The thread machine states parameter pointers and parameter loads with
these names; a value equation of a segment is closed by `rfl` only when the name in the table
and the name in the code are the same literal. To relate the table to the specification,
`param_name_eq` uses the append theorem on the underlying character lists. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Kernels.FlashKdaFwd

/-- The name of parameter `i` (the by-value objects 0 to 10 and the scalars 11, 12, 13, 15 and
16, the parameters the code reads), as the literal the decoded code carries. -/
@[expose]
def paramName : Nat → String
  | 0 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90_\
    TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2EE\
    EENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJSB\
    _SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS5\
    _ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EEE\
    RKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEENS\
    8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EEE\
    S17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA_\
    EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS8\
    _IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_JN\
    S5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8_\
    IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEEE\
    EEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS1\
    _INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_T\
    1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_0"
  | 1 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90_\
    TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2EE\
    EENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJSB\
    _SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS5\
    _ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EEE\
    RKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEENS\
    8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EEE\
    S17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA_\
    EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS8\
    _IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_JN\
    S5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8_\
    IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEEE\
    EEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS1\
    _INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_T\
    1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_1"
  | 2 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90_\
    TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2EE\
    EENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJSB\
    _SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS5\
    _ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EEE\
    RKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEENS\
    8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EEE\
    S17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA_\
    EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS8\
    _IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_JN\
    S5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8_\
    IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEEE\
    EEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS1\
    _INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_T\
    1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_2"
  | 3 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90_\
    TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2EE\
    EENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJSB\
    _SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS5\
    _ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EEE\
    RKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEENS\
    8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EEE\
    S17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA_\
    EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS8\
    _IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_JN\
    S5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8_\
    IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEEE\
    EEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS1\
    _INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_T\
    1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_3"
  | 4 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90_\
    TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2EE\
    EENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJSB\
    _SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS5\
    _ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EEE\
    RKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEENS\
    8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EEE\
    S17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA_\
    EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS8\
    _IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_JN\
    S5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8_\
    IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEEE\
    EEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS1\
    _INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_T\
    1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_4"
  | 5 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90_\
    TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2EE\
    EENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJSB\
    _SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS5\
    _ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EEE\
    RKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEENS\
    8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EEE\
    S17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA_\
    EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS8\
    _IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_JN\
    S5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8_\
    IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEEE\
    EEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS1\
    _INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_T\
    1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_5"
  | 6 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90_\
    TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2EE\
    EENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJSB\
    _SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS5\
    _ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EEE\
    RKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEENS\
    8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EEE\
    S17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA_\
    EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS8\
    _IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_JN\
    S5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8_\
    IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEEE\
    EEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS1\
    _INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_T\
    1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_6"
  | 7 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90_\
    TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2EE\
    EENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJSB\
    _SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS5\
    _ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EEE\
    RKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEENS\
    8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EEE\
    S17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA_\
    EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS8\
    _IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_JN\
    S5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8_\
    IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEEE\
    EEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS1\
    _INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_T\
    1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_7"
  | 8 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90_\
    TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2EE\
    EENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJSB\
    _SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS5\
    _ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EEE\
    RKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEENS\
    8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EEE\
    S17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA_\
    EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS8\
    _IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_JN\
    S5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8_\
    IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEEE\
    EEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS1\
    _INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_T\
    1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_8"
  | 9 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90_\
    TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2EE\
    EENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJSB\
    _SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS5\
    _ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EEE\
    RKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEENS\
    8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EEE\
    S17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA_\
    EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS8\
    _IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_JN\
    S5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8_\
    IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEEE\
    EEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS1\
    _INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_T\
    1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_9"
  | 10 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90_\
    TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2EE\
    EENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJSB\
    _SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS5\
    _ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EEE\
    RKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEENS\
    8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EEE\
    S17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA_\
    EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS8\
    _IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_JN\
    S5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8_\
    IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEEE\
    EEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS1\
    _INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_T\
    1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_10"
  | 11 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90\
    _TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2E\
    EEENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJS\
    B_SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS\
    8_IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS\
    5_ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EE\
    ERKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEEN\
    S8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EE\
    ES17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA\
    _EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS\
    8_IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_J\
    NS5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEE\
    EEEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS\
    1_INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_\
    T1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_11"
  | 12 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90\
    _TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2E\
    EEENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJS\
    B_SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS\
    8_IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS\
    5_ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EE\
    ERKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEEN\
    S8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EE\
    ES17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA\
    _EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS\
    8_IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_J\
    NS5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEE\
    EEEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS\
    1_INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_\
    T1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_12"
  | 13 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90\
    _TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2E\
    EEENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJS\
    B_SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS\
    8_IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS\
    5_ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EE\
    ERKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEEN\
    S8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EE\
    ES17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA\
    _EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS\
    8_IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_J\
    NS5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEE\
    EEEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS\
    1_INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_\
    T1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_13"
  | 16 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90\
    _TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2E\
    EEENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJS\
    B_SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS\
    8_IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS\
    5_ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EE\
    ERKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEEN\
    S8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EE\
    ES17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA\
    _EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS\
    8_IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_J\
    NS5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEE\
    EEEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS\
    1_INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_\
    T1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_16"
  | 15 =>
    "_Z25_flash_kda_fwd_recurrenceIN4cute9TiledCopyINS0_9Copy_AtomIJNS0_11Copy_TraitsINS0_13SM90_\
    TMA_LOADEJNS0_1CILi2048EEENS0_12AuxTmaParamsINS0_5tupleIJNS0_11ScaledBasisINS5_ILi1EEEJLi2EE\
    EENS9_ISA_JLi1EEEENS9_IiJLi0EEEEEEERKNS0_6LayoutINS8_IJNS5_ILi8EEENS5_ILi16EEESA_EEENS8_IJSB\
    _SC_NS9_ISA_JLi0EEEEEEEEERKNS0_7SwizzleILi0ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSF_INS8\
    _IJSA_NS8_IJNS8_IJNS8_IJSG_SH_EEESH_EEEEEEEEENS8_IJNS5_ILi0EEENS8_IJNS8_IJNS8_IJSH_SA_EEENS5\
    _ILi128EEEEEEEEEEEEEENS8_IJSA_SH_S13_EEEEENS1_INS2_IJNS3_IS4_JNS5_ILi512EEENS7_INS8_IJSJ_EEE\
    RKNSF_INS8_IJNS5_ILi32EEEEEES1B_EESR_EEEEESV_EEENSF_INS8_IJSA_NS8_IJNS8_IJS1C_SA_EEEEEEEEENS\
    8_IJS11_NS8_IJNS8_IJSA_S11_EEEEEEEEEEES1D_EENS1_INS2_IJNS3_IS4_JS6_NS7_ISK_SN_SR_EEEEESV_EEE\
    S17_S18_EES1V_S1V_NS1_INS2_IJNS3_IS4_JNS5_ILi4096EEENS7_INS8_IJSC_SJ_EEERKNSF_INS8_IJS13_SA_\
    EEES1X_EESR_EEEEEfEEENSF_INS8_IJSA_NS8_IJS1Y_EEEEEES1P_EENS8_IJSA_S13_EEEEENS1_IS1U_NSF_INS8\
    _IJSA_NS8_IJNS8_IJSX_NS5_ILi2EEEEEEEEEEEES16_EENS8_IJSA_SH_SH_EEEEES2G_NS1_INS2_IJNS3_IS4_JN\
    S5_ILi32768EEENS7_ISK_RKNSF_INS8_IJSG_S13_SA_EEESK_EERKNSO_ILi1ELi4ELi3EEEEEEEEfEEENSF_INS8_\
    IJSA_NS8_IJNS8_IJNS8_IJSG_S13_EEESH_EEEEEEEEENS8_IJS11_NS8_IJNS8_IJS1Y_NS5_ILi1024EEEEEEEEEE\
    EEEENS8_IJSA_S13_S13_EEEEENS1_INS2_IJNS3_INS0_14SM90_TMA_STOREEJS2H_S2P_EEEfEEES30_S31_EENS1\
    _INS2_IJNS3_IS33_JS6_SS_EEESV_EEES17_S18_EELi16ELi128ELi3ELi2ELi192ELb1ELb1ELb1ELb1EEvT_T0_T\
    1_T2_T3_T4_T5_T6_T7_T8_T9_PSV_iiiPKli_param_15"
  | _ => ""

open Lean Meta Elab Tactic in
/-- Check a literal parameter name against the spec via `String.ofList_append`.
This leaves the kernel a list append to check, avoiding reduction of a long UTF-8 append. -/
elab "param_name_eq" : tactic => withMainContext do
  evalTactic (← `(tactic| (
    unfold param
    rw [String.append_assoc]
    simp only [String.reduceAppend])))
  let goal ← getMainGoal
  let some (_, _, rhs) := (← goal.getType).eq? | throwError "expected a parameter name equality"
  let_expr HAppend.hAppend _ _ _ _ stem suffix := rhs |
    throwError "expected a name and a parameter suffix"
  let chars (e : Expr) : MetaM Expr := do
    let .lit (.strVal s) ← whnf e | throwError "expected a string literal at {e}"
    return toExpr s.toList
  goal.assign (← mkAppOptM ``String.ofList_append #[← chars stem, ← chars suffix])
  replaceMainGoal []

/-- The literal of parameter 15 is the specification's name. -/
theorem paramName_15 : paramName 15 = param "15" := by param_name_eq

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

/-! # Integer forms of the kernel that the library's vocabulary does not have

The transition functions of the thread machine are written in the vocabulary of
`Lemmas/Flow/Arith32.lean` and `Arith32Wide.lean`: one reducible abbreviation per integer
instruction form, equal by unfolding to the term Core computes, so that the value equations of
a segment close by `rfl`. This file adds the forms this kernel uses and those files lack: a
64-bit immediate, `cvt.u32.u64` of a word, `max`, `min`, `mul.lo` and `mad.lo` with an immediate,
`and.b32` of two registers, and the 16-bit instructions of the conversion loop's block count. -/

namespace PTX.PCC.Arith32
open PTX

/-- The bits of a 64-bit immediate. -/
abbrev i64 (n : Int) : BitVec 64 := truncBits 64 (BitVec.ofInt 64 n)
/-- `cvt.u32.u64` of a 64-bit word. -/
abbrev low32 (x : BitVec 64) : BitVec 64 := truncBits 32 (truncBits 64 x)
/-- `max.s32` with an immediate. -/
abbrev maxi (x : BitVec 64) (n : Int) : BitVec 64 :=
  if PTX.compare .gt .s 32 (r32 x) (i32 n) then r32 x else i32 n
/-- `min.s32` with an immediate. -/
abbrev mini (x : BitVec 64) (n : Int) : BitVec 64 :=
  if PTX.compare .lt .s 32 (r32 x) (i32 n) then r32 x else i32 n
/-- `mul.lo.s32` with an immediate. -/
abbrev muli (x : BitVec 64) (n : Int) : BitVec 64 := truncBits 32 (r32 x * i32 n)
/-- `mad.lo.s32 d, x, <immediate>, z`. -/
abbrev madi (x : BitVec 64) (n : Int) (z : BitVec 64) : BitVec 64 :=
  truncBits 32 (r32 x * i32 n + r32 z)
/-- `and.b32` of two registers. -/
abbrev and32 (x y : BitVec 64) : BitVec 64 := r32 x &&& r32 y
/-- The bits a 16-bit operand reads. -/
abbrev r16 (x : BitVec 64) : BitVec 64 := truncBits 16 x
abbrev sub16 (x y : BitVec 64) : BitVec 64 := truncBits 16 (r16 x - r16 y)
abbrev and16 (x y : BitVec 64) : BitVec 64 := r16 x &&& r16 y
abbrev mul16 (x y : BitVec 64) : BitVec 64 := truncBits 16 (r16 x * r16 y)
abbrev shru16 (x y : BitVec 64) : BitVec 64 :=
  if (r16 y).toNat ≥ 16 then 0 else r16 x >>> (r16 y).toNat
abbrev scmp16 (c : Cmp) (x y : BitVec 64) : Bool := compare c .b 16 (r16 x) (r16 y)

/-! 16-bit forms as Core computes them, where the two-register forms above are not the code's:
`cvt.u16.u32` reads its source at 32 bits; an immediate operand is truncated once (`i16 n`, not
`r16 (i16 n)`), and a shift amount is read at 32 bits. The walk of a segment decides a branch
from a hypothesis up to reducible unfolding only, so a predicate computed from such terms must
be Core's term exactly. -/

abbrev low16 (x : BitVec 64) : BitVec 64 := truncBits 16 (truncBits 32 x)
abbrev subi16 (x : BitVec 64) (n : Int) : BitVec 64 := truncBits 16 (r16 x - i16 n)
abbrev isub16 (n : Int) (y : BitVec 64) : BitVec 64 := truncBits 16 (i16 n - r16 y)
abbrev andi16 (x : BitVec 64) (n : Int) : BitVec 64 := r16 x &&& i16 n
abbrev muli16 (x : BitVec 64) (n : Int) : BitVec 64 := truncBits 16 (r16 x * i16 n)
abbrev shrui16 (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (i32 n).toNat ≥ 16 then 0 else r16 x >>> (i32 n).toNat
abbrev scmpi16 (c : Cmp) (x : BitVec 64) (n : Int) : Bool := compare c .b 16 (r16 x) (i16 n)

end PTX.PCC.Arith32

end
end

section

public section

/-! # Paths of local code as outcomes

Generic lemmas and tactics of the thread layer (nothing here names the kernel's code).

After most events the local code up to the next site is not one evaluated segment: it meets an
instruction that evaluation cannot run (a parameter load, which needs a launch fact; a `mapa`,
which the launch may refuse), or a data run that continues only under a condition on opaque
values. Such a path is cut into pieces, and each piece is proved on its own.

* `Local C q F o`: the local code from program counter `q` with the facts `F` has the
  **outcome** `o : Option (Option C.D)`: `some (some d')` (local steps reach the site of the
  state `d'`, with its facts), `none` (every such thread is dead), `some none` (the machine
  stops following; nothing is claimed).
* The pieces: `Local.site` (evaluated code up to the successor's site), `Local.cut` (evaluated
  code up to a checkpoint, then the rest), `Local.run` (a conditional piece `SegD … P`, a data
  run, then the rest under `P`; the outcome is `under P o`), `Local.ite` / `Local.iteD` (a
  branch the file decides), `Local.ldParam`, `Local.ldParamObj`, `Local.mapa` (one local
  instruction each), `Local.onWord64` (the registers a 64-bit load wrote, when the machine
  follows integer values only), `Local.dead_of`.
* `Local.cont`: what a step obligation asks after the event (`Code.Cont`), from the outcome of
  the local code after it. The continuation-form combinators of `DataLib.lean` (`step_load_x`,
  `step_matrix_x`, …) hand the caller the state after the event and ask `Code.Cont`; with
  `Local.cont` the rest is a path of pieces.
* Step combinators in outcome form, one per event class (`step_issue_o`, `step_arrive_o`,
  `step_wait_o`, `step_elect_o`, `step_load_o`, `step_store_o`, `step_ldv_mid_o`,
  `step_ldv_last_o`), `step_trap`, and the tactics `ev_<class>` that apply them at a literal
  site. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.PCC PTX.PCC.Code

noncomputable section

section Generic

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {C : Code K A L g}

/-! ### Outcomes of local code -/

/-- **The outcome of the local code from `q` with the facts `F`**: `some (some d')` when local
steps reach the site of `d'` with its facts (at sub-step 0, with an empty accumulator, and
`d'`'s invariant), `none` when every such thread is dead. Nothing is asked of `some none` (the
machine stops following): a transition that never returns it never uses that case. -/
structure Local (C : Code K A L g) (q : Nat) (F : List (Nat × Value))
    (o : Option (Option C.D)) : Prop where
  seg : ∀ d', o = some (some d') →
    (∃ n, Seg K A L g n q F (C.pc d') (C.facts d')) ∧ C.sub d' = 0 ∧ C.acc d' = [] ∧ C.inv d'
  dead : o = none → DeadFrom K A L g q F

/-- What `StepAt.step` asks, from the outcome of the local code after the event. -/
theorem Local.cont {d : C.D} {e : Event} {u : TState} {s : Nat} {F : List (Nat × Value)}
    {o : Option (Option C.D)} (hl : Local C s F o) (hn : C.next d e = o) (hu : At u s F) :
    C.Cont d e u := by
  rcases o with _ | _ | d'
  · exact .inr ⟨hn, hl.dead rfl u hu⟩
  · exact .inl (.inl hn)
  · obtain ⟨⟨n, hseg⟩, hs, ha, hi⟩ := hl.seg d' rfl
    obtain ⟨t', hr, ht⟩ := hseg u hu
    exact .inl (.inr ⟨d', t', hn, run_rtg hr,
      ⟨⟨ht.1, ht.2.1.trans hs.symm, ht.2.2.1.trans ha.symm, ht.2.2.2.1, ht.2.2.2.2⟩, hi⟩⟩)

/-- The rest of the path is evaluated code up to the site of the successor. -/
theorem Local.site {q : Nat} {F : List (Nat × Value)} {d' : C.D}
    (hseg : ∃ n, Seg K A L g n q F (C.pc d') (C.facts d')) (hs : C.sub d' = 0)
    (ha : C.acc d' = []) (hi : C.inv d') : Local C q F (some (some d')) :=
  ⟨fun _ h => (by cases h; exact ⟨hseg, hs, ha, hi⟩), fun h => (by cases h)⟩

/-- Evaluated code up to the checkpoint `q'` with the facts `H`, then the rest. -/
theorem Local.cut {q q' : Nat} {F H : List (Nat × Value)} {o : Option (Option C.D)}
    (h1 : ∃ n, Seg K A L g n q F q' H) (h2 : Local C q' H o) : Local C q F o :=
  ⟨fun d' h => ⟨Seg.comp_ex h1 (h2.seg d' h).1, (h2.seg d' h).2⟩,
    fun h => DeadFrom.of_seg h1 (h2.dead h)⟩

/-- More or restated facts at the start. -/
theorem Local.weaken {q : Nat} {F F' : List (Nat × Value)} {o : Option (Option C.D)}
    (hF : ∀ R, Holds R F → Holds R F') (h : Local C q F' o) : Local C q F o :=
  ⟨fun d' hd => by
      obtain ⟨⟨n, hs⟩, hr⟩ := h.seg d' hd
      exact ⟨⟨n, hs.weaken_start hF⟩, hr⟩,
    fun hd u hu => h.dead hd u (At.mono hu (hF _ hu.2.2.2.2))⟩

/-- Every thread at `q` with the facts `F` is dead. -/
theorem Local.dead_of {q : Nat} {F : List (Nat × Value)} (h : DeadFrom K A L g q F) :
    Local C q F none :=
  ⟨fun _ h => (by cases h), fun _ => h⟩

/-- A branch the transition decides from the file: each side under its hypothesis (the walk of
the segment decides the branch's predicate with it). -/
theorem Local.ite {q : Nat} {F : List (Nat × Value)} {c : Bool} {o1 o2 : Option (Option C.D)}
    (h1 : c = true → Local C q F o1) (h2 : c = false → Local C q F o2) :
    Local C q F (if c = true then o1 else o2) := by
  cases c
  · simpa using h2 rfl
  · simpa using h1 rfl

/-- A branch of a transition whose two arms are states: each arm under its hypothesis. -/
theorem Local.iteD {q : Nat} {F : List (Nat × Value)} {c : Bool} {a b : C.D}
    (h1 : c = true → Local C q F (some (some a))) (h2 : c = false → Local C q F (some (some b))) :
    Local C q F (some (some (if c = true then a else b))) := by
  cases c
  · simpa using h2 rfl
  · simpa using h1 rfl

/-! ### Conditional pieces: data runs -/

/-- **An outcome under a condition**: `o` when `P` holds, a dead thread otherwise (the
generalization of `across P d'`, which is `under P (some (some d'))`). -/
@[expose]
def under {D : Type} (P : Prop) (o : Option (Option D)) : Option (Option D) :=
  haveI := Classical.propDecidable P
  if P then o else none

theorem under_pos {D : Type} {P : Prop} {o : Option (Option D)} (h : P) : under P o = o := by
  simp [under, h]

theorem under_neg {D : Type} {P : Prop} {o : Option (Option D)} (h : ¬ P) : under P o = none := by
  simp [under, h]

theorem under_ne {D : Type} {P : Prop} {o : Option (Option D)} (h : o ≠ some none) :
    under P o ≠ some none := by
  by_cases hP : P
  · rwa [under_pos hP]
  · rw [under_neg hP]; simp

theorem under_state {D : Type} (P : Prop) (d' : D) : under P (some (some d')) = across P d' :=
  rfl

/-- **A conditional piece, then the rest**: a piece that reaches the checkpoint `q'` with the
facts `H` under `P` and kills the thread otherwise (`SegD`, the form of a data run), then the
outcome `o` from there. -/
theorem Local.run {q q' n : Nat} {F H : List (Nat × Value)} {P : Prop}
    {o : Option (Option C.D)} (h1 : SegD K A L g n q F q' H P) (h2 : P → Local C q' H o) :
    Local C q F (under P o) := by
  by_cases hP : P
  · rw [under_pos hP]
    exact Local.cut ⟨n, h1.seg hP⟩ (h2 hP)
  · rw [under_neg hP]
    exact Local.dead_of fun u hu => (h1 u hu).2 hP

/-- The last piece of a path is a conditional piece to the successor's site (`across`). -/
theorem Local.across {q n : Nat} {F : List (Nat × Value)} {P : Prop} {d' : C.D}
    (h : SegD K A L g n q F (C.pc d') (C.facts d') P) (hs : C.sub d' = 0) (ha : C.acc d' = [])
    (hi : C.inv d') : Local C q F (across P d') := by
  by_cases hP : P
  · rw [across_pos hP]
    exact Local.site ⟨n, h.seg hP⟩ hs ha hi
  · rw [across_neg hP]
    exact Local.dead_of fun u hu => (h u hu).2 hP

/-! ### A loaded register the machine follows as a 64-bit word only -/

/-- **The transition after a load whose value the machine follows only when it is a 64-bit
integer** (the loads of the read-only offsets array, whose content an assumption pins): the
state `k x` for the integer `x`, and for any other value the machine stops following
(`some none`), the one give-up of the thread machine. -/
@[expose]
def onWord64 {D : Type} (v : Value) (k : BitVec 64 → D) : Option (Option D) :=
  match v with
  | .bits 64 x => some (some (k x))
  | _ => some none

theorem onWord64_bits {D : Type} (x : BitVec 64) (k : BitVec 64 → D) :
    onWord64 (.bits 64 x) k = some (some (k x)) := rfl

theorem onWord64_ne_none {D : Type} (v : Value) (k : BitVec 64 → D) : onWord64 v k ≠ none := by
  unfold onWord64; split <;> simp

/-- The machine stops following exactly on a value that is not a 64-bit integer. -/
theorem onWord64_eq_giveUp {D : Type} {v : Value} {k : BitVec 64 → D} :
    onWord64 v k = some none ↔ ∀ x, v ≠ .bits 64 x := by
  unfold onWord64
  split
  · simp
  · rename_i h
    simp only [true_iff]
    intro x hx
    exact h x hx

/-- **The transition at such a load**: the event is a read; bytes that do not rebuild fault the
thread (`none`), and a value that rebuilds is followed when it is a 64-bit integer
(`onWord64`). -/
@[expose]
def loadWord {D : Type} (e : Event) (k : BitVec 64 → D) : Option (Option D) :=
  match e.kind with
  | .rd _ bs =>
    match rebuild 3 bs with
    | .ok v => onWord64 v k
    | .error _ => none
  | _ => none

theorem loadWord_rd {D : Type} {pc : Nat} {a : Acc} {bs : List (Option Byte)} {v : Value}
    {k : BitVec 64 → D} (hv : rebuild 3 bs = .ok v) :
    loadWord ⟨pc, .rd a bs⟩ k = onWord64 v k := by
  simp only [loadWord, hv]

theorem loadWord_err {D : Type} {pc : Nat} {a : Acc} {bs : List (Option Byte)} {f : Fault}
    {k : BitVec 64 → D} (hv : rebuild 3 bs = .error f) : loadWord ⟨pc, .rd a bs⟩ k = none := by
  simp only [loadWord, hv]

/-- On bytes that rebuild to a 64-bit integer the machine follows the thread. -/
theorem loadWord_bits {D : Type} {pc : Nat} {a : Acc} {bs : List (Option Byte)} {x : BitVec 64}
    {k : BitVec 64 → D} (hv : rebuild 3 bs = .ok (.bits 64 x)) :
    loadWord ⟨pc, .rd a bs⟩ k = some (some (k x)) := by
  rw [loadWord_rd hv]; rfl

/-- **The machine stops following at such a load only on a read whose bytes rebuild to a value
that is not a 64-bit integer.** -/
theorem loadWord_giveUp {D : Type} {e : Event} {k : BitVec 64 → D}
    (h : loadWord e k = some none) :
    ∃ a bs v, e.kind = .rd a bs ∧ rebuild 3 bs = .ok v ∧ ∀ x, v ≠ .bits 64 x := by
  obtain ⟨pc, kind⟩ := e
  unfold loadWord at h
  split at h
  · rename_i a bs hk
    split at h
    · rename_i v hv
      exact ⟨a, bs, v, hk, hv, onWord64_eq_giveUp.mp h⟩
    · cases h
  · cases h

/-- The outcome after such a load: for an integer the rest of the path, with the destination
holding it; nothing is claimed for another value. -/
theorem Local.onWord64 {q r : Nat} {v : Value} {F : List (Nat × Value)} {k : BitVec 64 → C.D}
    (h : ∀ x, Local C q ((r, .bits 64 x) :: F) (some (some (k x)))) :
    Local C q ((r, v) :: F) (onWord64 v k) := by
  unfold PTX.Kernels.FlashKdaFwd.Proof.Thread.onWord64
  split
  · exact h _
  · exact ⟨fun _ h => (by cases h), fun h => (by cases h)⟩

/-! ### Parameters -/

/-- **A scalar `ld.param`**, then the rest. -/
theorem Local.ldParam {q d w : Nat} {p : String} {x : BitVec 64} {ty : DType}
    {F : List (Nat × Value)} {o : Option (Option C.D)}
    (hc : K.code[q]? = some ⟨none, .mem
      { kind := .load, space := some .param, sem := .weak, elem := ty,
        addr := ⟨.param p false, 0⟩, dsts := [some d] }⟩)
    (hx : L.params p = some x) (hd : ∀ r ∈ F, r.1 ≠ d)
    (hL : NoRuleAt A L g q (.mem
      { kind := .load, space := some .param, sem := .weak, elem := ty,
        addr := ⟨.param p false, 0⟩, dsts := [some d] }))
    (hA : Assumption.SegFreePc A q) (hw : ty.width = w)
    (hr : MemAccess.rule
      { kind := .load, space := some .param, sem := .weak, elem := ty,
        addr := ⟨.param p false, 0⟩, dsts := [some d] } = some .threadMove)
    (h : Local C (q + 1) ((d, .bits w (truncBits w x)) :: F) o) : Local C q F o :=
  Local.cut ⟨1, seg_ldParam hc hx hd hL hA hw hr⟩ h

/-- **`ld.param` of one field of a by-value parameter object, through a parameter pointer**
(`ld.param.b32 d, [r + off]` with `r` holding the object's address): one step to the
little-endian number of the field's bytes, given that the launch declares the object with the
field inside it and aligned, and supplies the field's bytes. -/
theorem Local.ldParamObj {q d r rw w off : Nat} {p : String} {ty : DType}
    {decl : ParamObjectDecl} {base : Nat} {F : List (Nat × Value)} {o : Option (Option C.D)}
    (hc : K.code[q]? = some ⟨none, .mem
      { kind := .load, space := some .param, sem := .weak, elem := ty,
        addr := ⟨.reg r rw, (off : Int)⟩, dsts := [some d] }⟩)
    (hr : (r, .ptr 64 false (.param p) 0) ∈ F) (hd : ∀ x ∈ F, x.1 ≠ d)
    (hobj : L.paramObjects p = some (decl, base)) (hin : off + w / 8 ≤ decl.bytes)
    (hal : 0 < w / 8 ∧ off % (w / 8) = 0 ∧ decl.alignment % (w / 8) = 0)
    (hsup : V5.Core.ParamSupplied L p off (w / 8)) (hne : w ≠ 128)
    (hL : NoRuleAt A L g q (.mem
      { kind := .load, space := some .param, sem := .weak, elem := ty,
        addr := ⟨.reg r rw, (off : Int)⟩, dsts := [some d] }))
    (hA : Assumption.SegFreePc A q) (hw : ty.width = w)
    (hrule : MemAccess.rule
      { kind := .load, space := some .param, sem := .weak, elem := ty,
        addr := ⟨.reg r rw, (off : Int)⟩, dsts := [some d] } = some .threadMove)
    (h : Local C (q + 1)
      ((d, .bits w (BitVec.ofNat 64 (V5.Core.paramNat L p off (w / 8)))) :: F) o) :
    Local C q F o := by
  refine Local.cut ⟨1, fun t ht => ⟨_, run_local hc rfl ht ?_, At.set ht hd⟩⟩ h
  subst hw
  have hreg := holds_mem ht.2.2.2.2 hr
  rw [execLocalA_core hL hA ht.1, execLocal_mem hrule]
  simp [execMove, MemAccess.regs, paramObjectOf, readReg, hreg, hobj, hin, hal,
    loadParamObject, V5.Core.paramObjectBits_eq hsup, paramElem_of_ne hne, bind, Except.bind, pure,
    Except.pure, Functor.map, Except.map]

/-! ### `mapa` -/

/-- The peer location `mapa.shared::cluster.u32 d, a, rank` names, for an address register
holding the word `xa` and a rank register holding `xr`, as Core's rule computes it: the thread
and its CTA are of the launch, and the launch maps the address into the CTA of that rank. -/
@[expose]
def mapaPeer (L : Launch) (g : Nat) (xa xr : BitVec 64) : Option Loc :=
  if g < L.threads ∧ g / L.block < L.grid then
    L.mapShared (g / L.block) (truncBits 32 xr).toNat
      ⟨.shared, g / L.block, (truncBits 32 xa).toNat⟩
  else none

/-- The pointer `mapa` writes for the peer location `peer`. -/
abbrev mapaVal (L : Launch) (g : Nat) (peer : Loc) : Value :=
  .ptr 32 false (.shared (g / L.block) peer.cta) (BitVec.ofNat 64 peer.addr)

/-- The transition after a `mapa`: the rest on the peer location, or a dead thread. -/
@[expose]
def mapaThen {D : Type} (L : Launch) (g : Nat) (xa xr : BitVec 64)
    (k : Loc → Option (Option D)) : Option (Option D) :=
  match mapaPeer L g xa xr with
  | some peer => k peer
  | none => none

theorem truncBits32_lt (x : BitVec 64) : (truncBits 32 x).toNat < 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

theorem execMapa {t : TState} {d a r wa wr : Nat} {xa xr : BitVec 64}
    (ha : t.regs a = some (.bits wa xa)) (hr : t.regs r = some (.bits wr xr)) :
    execSharedAddress L g t (.mapa false 32 d (.reg a) (.reg r)) =
      match mapaPeer L g xa xr with
      | some peer => .ok (PTX.next (setReg t d (mapaVal L g peer)))
      | none => .error .badValue := by
  have hlt := truncBits32_lt xa
  have hlt' : (truncBits 32 xa).toNat < 4294967296 := hlt
  unfold mapaPeer
  by_cases hg : g < L.threads ∧ g / L.block < L.grid
  · simp only [execSharedAddress, readSharedAddress, readValue, readReg, ha, hr, readBits, hg,
      bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    cases hm : L.mapShared (g / L.block) (truncBits 32 xr).toNat
        ⟨.shared, g / L.block, (truncBits 32 xa).toNat⟩ <;>
      simp [hlt', hm]
  · simp only [execSharedAddress, readSharedAddress, readValue, readReg, ha, hr, readBits,
      bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    simp [hg]

/-- **`mapa.shared::cluster.u32 d, a, rank` of two word registers**: one step to the peer
pointer in `d` and the rest, or a dead thread where the launch gives no peer location. -/
theorem Local.mapa {q d a r wa wr : Nat} {xa xr : BitVec 64} {F : List (Nat × Value)}
    {k : Loc → Option (Option C.D)}
    (hc : K.code[q]? = some ⟨none, .addr (.mapa false 32 d (.reg a) (.reg r))⟩)
    (ha : (a, .bits wa xa) ∈ F) (hr : (r, .bits wr xr) ∈ F) (hd : ∀ x ∈ F, x.1 ≠ d)
    (hL : NoRuleAt A L g q (.addr (.mapa false 32 d (.reg a) (.reg r))))
    (hA : Assumption.SegFreePc A q)
    (hk : ∀ peer, mapaPeer L g xa xr = some peer →
      Local C (q + 1) ((d, mapaVal L g peer) :: F) (k peer)) :
    Local C q F (mapaThen L g xa xr k) := by
  have hrule : (AddrInstr.mapa false 32 d (.reg a) (.reg r)).rule =
      some .threadSharedPointer := rfl
  have hex : ∀ t : TState, t.pc = q → Holds t.regs F →
      execLocalA A L g t (.addr (.mapa false 32 d (.reg a) (.reg r))) =
        match mapaPeer L g xa xr with
        | some peer => .ok (PTX.next (setReg t d (mapaVal L g peer)))
        | none => .error .badValue := by
    intro t htq hF
    rw [execLocalA_core hL hA htq, execLocal_shared hrule,
      execMapa (holds_mem hF ha) (holds_mem hF hr)]
  unfold mapaThen
  cases hm : mapaPeer L g xa xr with
  | none =>
    refine Local.dead_of (DeadFrom.local_error hc rfl fun R cf hR => ⟨.badValue, ?_⟩)
    rw [hex ⟨q, R, cf, 0, [], none⟩ rfl hR, hm]
  | some peer =>
    refine Local.cut ⟨1, fun t ht => ⟨_, run_local hc rfl ht ?_, At.set ht hd⟩⟩ (hk peer hm)
    rw [hex t ht.1 ht.2.2.2.2, hm]

theorem mapaThen_ne {D : Type} {L : Launch} {g : Nat} {xa xr : BitVec 64}
    {k : Loc → Option (Option D)} (h : ∀ peer, k peer ≠ some none) :
    mapaThen L g xa xr k ≠ some none := by
  unfold mapaThen
  split
  · exact h _
  · simp

/-! ### `trap` -/

/-- A `trap` instruction is undefined behaviour: a thread that reaches it is dead. -/
theorem deadFrom_trap {q : Nat} {F : List (Nat × Value)}
    (hc : K.code[q]? = some ⟨none, .trap⟩) : DeadFrom K A L g q F := by
  intro u hu
  refine Machine.dead_of_ub (f := .trap) ?_
  have hc' : K.code[u.pc]? = some ⟨none, .trap⟩ := by rw [hu.1]; exact hc
  simp [out, hu.2.2.2.1, hc', guardHolds, Op.isLocal, eventTmpl, pure, Except.pure]

/-- A `trap` fires no event that continues (the step obligation of a state at a `trap`). -/
theorem step_trap {d : C.D} {gd : Option (Nat × Bool)}
    (hc0 : K.code[C.pc d]? = some ⟨gd, .trap⟩) : C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  simp [eventTmpl, Fires] at hf

/-! ### Step combinators in outcome form -/

/-- An event that continues at the next instruction whatever it observed (`step_issue`), with
any outcome of the local code after it. -/
theorem step_issue_o {d : C.D} {o : Option (Option C.D)} {ins0 : Instr}
    (hc0 : K.code[C.pc d]? = some ins0)
    (hadv : ∀ {t e u}, Fires (C.pc d) (eventTmpl A L g t ins0.op) e (some u) → u = PTX.next t)
    (hn : ∀ e, C.next d e = o) (hs : C.sub d = 0) (ha : C.acc d = [])
    (hl : Local C (C.pc d + 1) (C.facts d) o) : C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  obtain rfl := hadv hf
  exact hl.cont (hn e) (At.next (at_of_atD h hs ha))

/-- An arrival without a state register (`step_arrive`), with any outcome after it. -/
theorem step_arrive_o {d : C.D} {o : Option (Option C.D)} {gd : Option (Nat × Bool)}
    {base : Nat} {off : Int} {tx count : Opnd} {cluster release : Bool} {sc : MbarScope}
    (hc0 : K.code[C.pc d]? = some ⟨gd, .mbarArrive base off tx count cluster release sc none⟩)
    (hn : ∀ e, C.next d e = o) (hs : C.sub d = 0) (ha : C.acc d = [])
    (hl : Local C (C.pc d + 1) (C.facts d) o) : C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  obtain rfl := fires_arrive_next hf
  exact hl.cont (hn e) (At.next (at_of_atD h hs ha))

/-- An mbarrier poll into predicate `p` (`step_wait`): the successor is any function `ov` of
whether the phase was found complete. -/
theorem step_wait_o {d : C.D} {ov : Bool → Option (Option C.D)} {gd : Option (Nat × Bool)}
    {p base : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope}
    (hc0 : K.code[C.pc d]? = some ⟨gd, .mbarWait p base off par acq sc⟩)
    (hp : ∀ q ∈ C.facts d, q.1 ≠ p)
    (hn : ∀ m q ok a s, C.next d ⟨C.pc d, .wait m q ok a s⟩ = ov ok)
    (hs : C.sub d = 0) (ha : C.acc d = [])
    (hl : ∀ ok, Local C (C.pc d + 1) ((p, .pred ok) :: C.facts d) (ov ok)) : C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  have h0 := Code.at_of_atD h hs ha
  rw [← h.1] at hf
  obtain ⟨m, q, ok, s, rfl, rfl⟩ := fires_wait hf
  rw [h.1]
  exact (hl ok).cont (hn m q ok acq s) (At.set (r := p) (v := .pred ok) h0 hp)

/-- An election into predicate `p` and the leader register `r` (`step_elect`): the successor is
any function `ov` of the elected lane and of whether this lane is it. -/
theorem step_elect_o {d : C.D} {ov : Nat → Bool → Option (Option C.D)}
    {gd : Option (Nat × Bool)} {ty : Option DType} {r p : Nat} {mask : Opnd}
    (hc0 : K.code[C.pc d]? = some ⟨gd, .warp ⟨.elect, ty, [some r, some p], [], some mask⟩⟩)
    (hp : ∀ q ∈ C.facts d, q.1 ≠ p) (hr : ∀ q ∈ C.facts d, q.1 ≠ r) (hrp : r ≠ p)
    (hn : ∀ mk inst ld, C.next d ⟨C.pc d, .elect mk inst ld⟩ = ov ld (laneOf L g == ld))
    (hs : C.sub d = 0) (ha : C.acc d = [])
    (hl : ∀ ld b, Local C (C.pc d + 1)
      ((p, .pred b) :: (r, .bits 32 (BitVec.ofNat 64 ld)) :: C.facts d) (ov ld b)) :
    C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  have h0 := Code.at_of_atD h hs ha
  obtain ⟨mk, inst, ld, rfl, rfl⟩ := fires_elect hf
  have h1 : At (setReg t r (.bits 32 (BitVec.ofNat 64 ld))) (C.pc d)
      ((r, .bits 32 (BitVec.ofNat 64 ld)) :: C.facts d) :=
    ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, Function.update_self .., holds_update h0.2.2.2.2 hr⟩
  exact (hl ld (laneOf L g == ld)).cont (hn mk inst ld)
    (At.set h1 (keys_cons hrp hp))

/-- A scalar load into register `r` (`step_load_dead`): the successor is any function `nv` of
the value read; bytes that do not rebuild fault the thread. -/
theorem step_load_o {d : C.D} {nv : Value → Option (Option C.D)} {gd : Option (Nat × Bool)}
    {a : MemAccess} {r : Nat} (hc0 : K.code[C.pc d]? = some ⟨gd, .mem a⟩)
    (hk : a.kind = .load) (hnc : a.nc = false) (he : a.ext = .same) (hregs : a.regs = [r])
    (hr : ∀ q ∈ C.facts d, q.1 ≠ r)
    (hok : ∀ x bs v, rebuild 3 bs = .ok v → C.next d ⟨C.pc d, .rd x bs⟩ = nv v)
    (herr : ∀ x bs f, rebuild 3 bs = .error f → C.next d ⟨C.pc d, .rd x bs⟩ = none)
    (hs : C.sub d = 0) (ha : C.acc d = [])
    (hl : ∀ v, Local C (C.pc d + 1) ((r, v) :: C.facts d) (nv v)) : C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  have h0 := Code.at_of_atD h hs ha
  obtain ⟨x, bs, rfl, rfl⟩ := fires_load hk hnc hf he
  rw [hregs]
  cases hv : rebuild 3 bs with
  | error f =>
    exact .inr ⟨herr x bs f hv, Machine.dead_of_fault (f := f) (by simp [afterLoad, hv])⟩
  | ok v =>
    have hst : { setReg t r v with pc := t.pc + 1, sub := 0, acc := [] } =
        PTX.next (setReg t r v) := by
      have hs0 := h0.2.1
      have ha0 := h0.2.2.1
      cases t
      simp_all [PTX.next, setReg]
    rw [afterLoad_ok h0.2.1 h0.2.2.1 hv, hst]
    exact (hl v).cont (hok x bs v hv) (At.set h0 hr)

/-- The last element of a store (`step_vec_last`), with any outcome after it. -/
theorem step_store_o {d : C.D} {o : Option (Option C.D)} {gd : Option (Nat × Bool)}
    {a : MemAccess} (hc0 : K.code[C.pc d]? = some ⟨gd, .mem a⟩) (hk : a.kind = .store)
    (hsub : ¬ C.sub d + 1 < a.srcs.length) (hn : ∀ e, C.next d e = o)
    (ha : C.acc d = []) (hl : Local C (C.pc d + 1) (C.facts d) o) : C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  obtain ⟨x, bs, rfl, rfl⟩ := fires_st hk hf
  rw [afterStore_last (by rw [h.2.1]; exact hsub)]
  exact hl.cont (hn _) ⟨by simp [h.1], rfl, h.2.2.1.trans ha, h.2.2.2.1, h.2.2.2.2⟩

/-- An element of a vector load other than the last (`step_ldv_mid`): the machine moves to
`dok v`, the state at the same instruction one sub-step later that has accumulated `v`. -/
theorem step_ldv_mid_o {d : C.D} {dok : Value → C.D} {gd : Option (Nat × Bool)}
    {a : MemAccess} (hc0 : K.code[C.pc d]? = some ⟨gd, .mem a⟩) (hk : a.kind = .load)
    (hnc : a.nc = false) (he : a.ext = .same) (hsub : C.sub d + 1 < a.regs.length)
    (hok : ∀ x bs v, rebuild 3 bs = .ok v →
      C.next d ⟨C.pc d, .rd x bs⟩ = some (some (dok v)))
    (herr : ∀ x bs f, rebuild 3 bs = .error f → C.next d ⟨C.pc d, .rd x bs⟩ = none)
    (hpc : ∀ v, C.pc (dok v) = C.pc d) (hs : ∀ v, C.sub (dok v) = C.sub d + 1)
    (ha : ∀ v, C.acc (dok v) = C.acc d ++ [v]) (hF : ∀ v, C.facts (dok v) = C.facts d)
    (hinv : ∀ v, C.inv d → C.inv (dok v)) : C.StepOk d :=
  step_ldv_mid hc0 hk hnc he hsub hok herr hpc hs ha hF hinv

/-- The last element of a vector load (`step_ldv_last_sel`): the destinations receive the
accumulated values and the last one, and the successor is any function `nv` of the value read,
with any outcome of the local code after the load. -/
theorem step_ldv_last_o {d : C.D} {nv : Value → Option (Option C.D)}
    {gd : Option (Nat × Bool)} {a : MemAccess}
    (hc0 : K.code[C.pc d]? = some ⟨gd, .mem a⟩) (hk : a.kind = .load) (hnc : a.nc = false)
    (he : a.ext = .same) (hsub : ¬ C.sub d + 1 < a.regs.length) (hnd : a.regs.Nodup)
    (hok : ∀ x bs v, rebuild 3 bs = .ok v → C.next d ⟨C.pc d, .rd x bs⟩ = nv v)
    (herr : ∀ x bs f, rebuild 3 bs = .error f → C.next d ⟨C.pc d, .rd x bs⟩ = none)
    (hl : ∀ v, Local C (C.pc d + 1) (vecFacts a.regs (C.acc d ++ [v]) (C.facts d)) (nv v)) :
    C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  obtain ⟨x, bs, rfl, rfl⟩ := fires_load hk hnc hf he
  cases hv : rebuild 3 bs with
  | error f =>
    exact .inr ⟨herr x bs f hv, Machine.dead_of_fault (f := f) (by simp [afterLoad, hv])⟩
  | ok v =>
    have hm : ¬ t.sub + 1 < a.regs.length := by rw [h.2.1]; exact hsub
    have hu : afterLoad t a.regs bs =
        { setRegs t a.regs (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] } := by
      simp [afterLoad, hv, hm]
    rw [hu]
    have hsk := setRegs_skel t a.regs (t.acc ++ [v])
    refine (hl v).cont (hok x bs v hv) ⟨?_, rfl, rfl, ?_, ?_⟩
    · show t.pc + 1 = C.pc d + 1
      rw [h.1]
    · show (setRegs t a.regs (t.acc ++ [v])).fault = none
      rw [hsk.2.2.2]; exact h.2.2.2.1
    · show Holds (setRegs t a.regs (t.acc ++ [v])).regs _
      rw [h.2.2.1]; exact holds_vecFacts hnd h.2.2.2.2

/-- **The last element of a vector load**, in continuation form (as `step_load_x`): for bytes
that rebuild to `v` the caller gets the state after the load, where the destinations hold the
accumulated values and `v`; bytes that do not rebuild fault the thread. -/
theorem step_ldv_last_x {d : C.D} {gd : Option (Nat × Bool)} {a : MemAccess}
    (hc0 : K.code[C.pc d]? = some ⟨gd, .mem a⟩) (hk : a.kind = .load) (hnc : a.nc = false)
    (he : a.ext = .same) (hsub : ¬ C.sub d + 1 < a.regs.length) (hnd : a.regs.Nodup)
    (hok : ∀ x bs v, rebuild 3 bs = .ok v → C.inv d →
      ∀ u, At u (C.pc d + 1) (vecFacts a.regs (C.acc d ++ [v]) (C.facts d)) →
        C.Cont d ⟨C.pc d, .rd x bs⟩ u)
    (herr : ∀ x bs f, rebuild 3 bs = .error f → C.next d ⟨C.pc d, .rd x bs⟩ = none) :
    C.StepOk d := by
  constructor
  intro t e u ins h hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  obtain ⟨x, bs, rfl, rfl⟩ := fires_load hk hnc hf he
  cases hv : rebuild 3 bs with
  | error f =>
    exact .inr ⟨herr x bs f hv, Machine.dead_of_fault (f := f) (by simp [afterLoad, hv])⟩
  | ok v =>
    have hm : ¬ t.sub + 1 < a.regs.length := by rw [h.2.1]; exact hsub
    have hu : afterLoad t a.regs bs =
        { setRegs t a.regs (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] } := by
      simp [afterLoad, hv, hm]
    rw [hu]
    have hsk := setRegs_skel t a.regs (t.acc ++ [v])
    refine hok x bs v hv hi _ ⟨?_, rfl, rfl, ?_, ?_⟩
    · show t.pc + 1 = C.pc d + 1
      rw [h.1]
    · show (setRegs t a.regs (t.acc ++ [v])).fault = none
      rw [hsk.2.2.2]; exact h.2.2.2.1
    · show Holds (setRegs t a.regs (t.acc ++ [v])).regs _
      rw [h.2.2.1]; exact holds_vecFacts hnd h.2.2.2.2

end Generic

end

/-! ### Tactics -/

private theorem certHolds {R : Nat → Option Value} {F : List (Nat × Value)} :
    Holds R F → V5.Cert.Holds R F := by
  induction F with
  | nil => exact id
  | cons p xs ih =>
    obtain ⟨r, v⟩ := p
    exact fun h => ⟨h.1, ih h.2⟩

private theorem v5Run_eq {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    (n : Nat) (t : TState) : V5.Core.run K A L g n t = run K A L g n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    change (tauStep K A L g t).bind (V5.Core.run K A L g n) =
      (tauStep K A L g t).bind (run K A L g n)
    cases tauStep K A L g t with
    | none => rfl
    | some t' => exact ih t'

/-- Run a certified V5 path over the starting register facts and the original register file. -/
theorem code_at_eq {K : Kernel} {a b : Nat} {ins : Instr}
    (h : K.code[a]? = some ins) (hab : a = b) : K.code[b]? = some ins := hab ▸ h

theorem truncBits_ite {w : Nat} {c : Prop} [Decidable c] {a b : BitVec 64} :
    truncBits w (if c then a else b) = if c then truncBits w a else truncBits w b := by
  split <;> rfl

theorem min_beq_max (a b : Bool) : (IntOp.min a == IntOp.max b) = false := by
  cases a <;> cases b <;> rfl

theorem some_u_beq_s : (some IType.u == some IType.s) = false := rfl

theorem shl_4 (x : BitVec 64) :
    PTX.PCC.Arith32.shl x 4 = truncBits 32 (truncBits 32 x <<< 4) := rfl

theorem checkCodeTable_nil (K : Kernel) : V5.Cert.checkCodeTable K [] := rfl

theorem checkCodeTable_cons {K : Kernel} {pc : Nat} {ins : Instr} {rest : List (Nat × Instr)}
    (h1 : K.code[pc]? = some ins) (h2 : V5.Cert.checkCodeTable K rest) :
    V5.Cert.checkCodeTable K ((pc, ins) :: rest) := by
  simp only [V5.Cert.checkCodeTable, List.map_cons, h1, List.cons.injEq, true_and]
  exact h2

theorem replaySegment {K : Kernel} {A : List Assumption} {L : Launch} {g a b : Nat}
    {path : List (Nat × Instr)} {F G : List (Nat × Value)}
    (hc : V5.Cert.checkCodeTable K path)
    (he : ∀ regs cf, ∃ u,
      V5.Cert.execPath A L g path ⟨a, V5.Cert.toRegsOver F regs, cf, 0, [], none⟩ = some u ∧
      At u b G) :
    PTX.PCC.Seg K A L g path.length a F b G := by
  intro t ht
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hf, hregs⟩ := ht
  simp only at hpc hsub hacc hf hregs
  subst pc sub acc fault
  obtain ⟨u, hu, ha⟩ := he regs cf
  rw [V5.Cert.toRegsOver_eq_of_holds (certHolds hregs)] at hu
  exact ⟨u, v5Run_eq _ _ ▸ V5.Cert.runPath_generic hc hu, ha⟩

/-- The word file `w` with the registers of `l` rewritten. -/
@[expose]
def setW (l : List (Nat × BitVec 64)) (w : Nat → BitVec 64) : Nat → BitVec 64 :=
  fun r => (l.lookup r).getD (w r)

/-- The predicate file `p` with the registers of `l` rewritten. -/
@[expose]
def setP (l : List (Nat × Bool)) (p : Nat → Bool) : Nat → Bool :=
  fun r => (l.lookup r).getD (p r)

/-- A read of a rewritten file at a register (for `simp`, at literal registers with the
library's `lookupLit`). -/
theorem setW_apply (l : List (Nat × BitVec 64)) (w : Nat → BitVec 64) (r : Nat) :
    setW l w r = (l.lookup r).getD (w r) := rfl

theorem setP_apply (l : List (Nat × Bool)) (p : Nat → Bool) (r : Nat) :
    setP l p r = (l.lookup r).getD (p r) := rfl

open Lean Meta Elab Tactic in
/-- Build a literal `(pc, ins)` path and its `checkCodeTable` proof using `Shard*` slices. -/
private meta def buildCertifiedPath (K code : Expr) (pcs : List Nat) :
    MetaM (Expr × Expr) := do
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
    (mkConst ``Nat) (mkConst ``PTX.Instr)
  let nilPath := mkApp (mkConst ``List.nil [Level.zero]) pairTy
  let nilProof := mkApp (mkConst ``checkCodeTable_nil) K
  let mut entries : List (Nat × Expr × Expr) := []
  let env ← getEnv
  for pc in pcs do
    let shard := `PTX.Kernels.FlashKdaFwd.Proof ++ Name.mkSimple s!"Shard{pc / 512}"
    let scodeName := shard ++ `shardCode
    let (ins, h1) ← if env.contains scodeName then do
      let scode := mkConst scodeName
      let valid := mkConst (shard ++ `shardCode_ok)
      let i := mkNatLit (pc % 512)
      let entry ← whnfD (← mkAppM ``GetElem?.getElem? #[scode, i])
      unless entry.isAppOfArity ``Option.some 2 do
        throwError "No certified instruction at PC {pc}"
      let ins := entry.appArg!
      let hRaw ← mkAppOptM ``PTX.V5.Cert.codeSlice_at #[none, none, none, some valid, some i,
        some ins, some (← mkEqRefl entry)]
      let h ← mkAppOptM ``code_at_eq #[none, none, some (mkNatLit pc), some ins,
        some hRaw, some (← mkEqRefl (mkNatLit pc))]
      pure (ins, h)
    else do
      let entry ← whnfD (← mkAppM ``GetElem?.getElem? #[code, mkNatLit pc])
      unless entry.isAppOfArity ``Option.some 2 do
        throwError "No instruction at PC {pc}"
      pure (entry.appArg!, ← mkEqRefl entry)
    entries := (pc, ins, h1) :: entries
  let mut pathExpr := nilPath
  let mut hcExpr := nilProof
  for (pc, ins, h1) in entries do
    let pair := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
      (mkConst ``Nat) (mkConst ``PTX.Instr) (mkNatLit pc) ins
    pathExpr := mkApp3 (mkConst ``List.cons [Level.zero]) pairTy pair pathExpr
    hcExpr ← mkAppOptM ``checkCodeTable_cons
      #[some K, some (mkNatLit pc), some ins, none, some h1, some hcExpr]
  return (pathExpr, hcExpr)

open Lean Meta Elab Tactic in
/-- Replay a local segment along a certified path of the requested length. -/
elab "replay_path" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOfArity ``PTX.PCC.Seg 9 do
    throwError "Expected a local segment, got {target}"
  let #[K, _, _, _, count, startExpr, _, stopExpr, _] := target.getAppArgs |
    throwError "Expected a local segment, got {target}"
  let count ← PTX.PCC.natValue count
  let start ← PTX.PCC.natValue startExpr
  let stop ← PTX.PCC.natValue stopExpr
  let code ← mkAppM ``PTX.Kernel.code #[K]
  let paths ← (PTX.PCC.segPaths K code start count stop).run' {}
  -- Normalize inaccessible, negated, and `!e` Bool hypotheses into accessible `e = true/false`.
  let mut extraIdx : Nat := 0
  let assertEq (lhs : Expr) (b : Bool) (prf : Expr) (idx : Nat) : TacticM Nat := do
    let nm := Name.mkSimple s!"_rp_h{idx}"
    let newTy ← mkEq lhs (mkConst (if b then ``Bool.true else ``Bool.false))
    liftMetaTactic fun g => do
      let (_, g') ← (← g.assert nm newTy prf).intro1P
      return [g']
    return idx + 1
  let lctx0 ← getLCtx
  for d in lctx0 do
    if d.isImplementationDetail then continue
    let dty ← instantiateMVars d.type
    let mut eqInfo : Option (Expr × Bool × Expr) := none
    if let some (_, lhs, rhs) := dty.eq? then
      if rhs.isConstOf ``Bool.true then
        eqInfo := some (lhs, true, mkFVar d.fvarId)
      else if rhs.isConstOf ``Bool.false then
        eqInfo := some (lhs, false, mkFVar d.fvarId)
    else if let some neg := dty.not? then
      if let some (_, lhs, rhs) := neg.eq? then
        if rhs.isConstOf ``Bool.true then
          let iff ← mkAppOptM ``Bool.eq_false_iff #[some lhs]
          let prf ← mkAppOptM ``Iff.mpr #[none, none, some iff, some (mkFVar d.fvarId)]
          eqInfo := some (lhs, false, prf)
    if let some (lhs, b, prf) := eqInfo then
      if lhs.isAppOfArity ``Bool.not 1 then
        let inner := lhs.appArg!
        let eqNm := if b then ``Bool.not_eq_true' else ``Bool.not_eq_false'
        let iff ← mkAppOptM eqNm #[some inner]
        let prf' ← mkAppOptM ``Eq.mp #[none, none, some iff, some prf]
        extraIdx ← assertEq inner (!b) prf' extraIdx
      else if d.userName.hasMacroScopes || !dty.eq?.isSome then
        extraIdx ← assertEq lhs b prf extraIdx
  withMainContext do
    -- Substitute literal predicate hypotheses `p k = true/false` directly into `p` once.
    for d in ← getLCtx do
      if d.isImplementationDetail || d.userName.hasMacroScopes then continue
      let dty ← instantiateMVars d.type
      if let some (_, lhs, rhs) := dty.eq? then
        if rhs.isConstOf ``Bool.true || rhs.isConstOf ``Bool.false then
          if lhs.isApp && lhs.appFn!.isFVar then
            let pDecl := (← getLCtx).getFVar! lhs.appFn!
            if !pDecl.userName.hasMacroScopes then
              if let some k := PTX.PCC.regLit? (← whnfD lhs.appArg!) then
                let pId := mkIdent pDecl.userName
                let hId := mkIdent d.userName
                let kLit := Syntax.mkNumLit (toString k)
                let bSyn ← if rhs.isConstOf ``Bool.true then `(term| true) else `(term| false)
                let sP ← saveState
                try
                  evalTactic (← `(tactic| (
                    have hpfun : $pId = fun r => if r == $kLit then $bSyn else $pId r := by
                      funext r; by_cases hr : r = $kLit
                      · subst hr; simp [$hId:ident]
                      · simp [beq_false_of_ne hr]
                    rw [hpfun]
                    clear hpfun)))
                catch _ => sP.restore (restoreInfo := true)
    let mut boolHyps : Array Ident := #[]
    let mut boolSimp : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || d.userName.hasMacroScopes then continue
      let dty ← instantiateMVars d.type
      if let some (_, _, rhs) := dty.eq? then
        if rhs.isConstOf ``Bool.true || rhs.isConstOf ``Bool.false then
          let id := mkIdent d.userName
          boolHyps := boolHyps.push id
          boolSimp := boolSimp.push (← `(Lean.Parser.Tactic.simpLemma| $id:ident))
          let sN ← saveState
          try
            evalTactic (← `(tactic|
              simp only [PTX.PCC.Arith32.scmpi, PTX.PCC.Arith32.scmp, PTX.PCC.Arith32.r32,
                PTX.PCC.Arith32.i32, PTX.PCC.Arith32.andi, PTX.PCC.Arith32.addi,
                PTX.PCC.Arith32.add32, PTX.PCC.Arith32.sub32, PTX.PCC.Arith32.mul32,
                PTX.PCC.Arith32.mad32, PTX.PCC.Arith32.min32, PTX.PCC.Arith32.max32,
                PTX.PCC.Arith32.shrs, PTX.PCC.Arith32.shru, shl_4, PTX.PCC.Arith32.shl,
                PTX.PCC.Arith32.xor32, PTX.PCC.Arith32.not32, PTX.PCC.Arith32.or32,
                PTX.PCC.Arith32.sel, PTX.PCC.Arith32.sreg, setW_apply, setP_apply,
                PTX.PCC.lookupLit, Option.getD_some, Option.getD_none, truncBits_ite,
                PTX.V5.Core.truncBits_idem, Bool.not_true, Bool.not_false] at $id:ident))
          catch _ => sN.restore (restoreInfo := true)
    let curTarget ← instantiateMVars (← getMainTarget)
    let #[K, A, L, g, _, startExpr, fExpr, stopExpr, gExpr] :=
        curTarget.consumeMData.getAppArgs |
      throwError "Expected a local segment, got {curTarget}"
    let saved ← saveState
    for path in paths do
      try
        Tactic.withoutRecover <| do
          let (pathExpr, hcExpr) ← buildCertifiedPath K code path
          let appTerm ← mkAppOptM ``replaySegment
            #[some K, some A, some L, some g, some startExpr, some stopExpr,
              some pathExpr, some fExpr, some gExpr, some hcExpr]
          liftMetaTactic fun g => g.apply appTerm
          evalTactic (← `(tactic| (
            intro R cf
            refine ⟨?_, ?_, ?_⟩
            rotate_left)))
          let nGoals := (← getGoals).length
          let mut closed := false
          for _ in [0:24] do
            evalTactic (← `(tactic| conv => lhs; whnf))
            if (← getGoals).length < nGoals then
              closed := true
              break
            let gty ← instantiateMVars (← getMainTarget)
            if let some (_, lhs, _) := gty.eq? then
              if lhs.isAppOfArity ``Option.some 2 then
                evalTactic (← `(tactic| rfl))
                closed := true
                break
              if lhs.isAppOfArity ``Option.none 1 then
                break
            evalTactic (← `(tactic|
              try simp only [PTX.DType.width, PTX.DType.kind?, Option.getD,
                PTX.PCC.Arith32.scmpi, PTX.PCC.Arith32.scmp, PTX.PCC.Arith32.r32,
                PTX.PCC.Arith32.i32, PTX.PCC.Arith32.andi, PTX.PCC.Arith32.addi,
                PTX.PCC.Arith32.add32, PTX.PCC.Arith32.sub32, PTX.PCC.Arith32.mul32,
                PTX.PCC.Arith32.mad32, PTX.PCC.Arith32.min32, PTX.PCC.Arith32.max32,
                PTX.PCC.Arith32.shrs, PTX.PCC.Arith32.shru, shl_4, PTX.PCC.Arith32.shl,
                PTX.PCC.Arith32.xor32, PTX.PCC.Arith32.not32, PTX.PCC.Arith32.or32,
                PTX.PCC.Arith32.sel, PTX.PCC.Arith32.sreg,
                truncBits_ite, PTX.V5.Core.truncBits_idem, min_beq_max, some_u_beq_s,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, setW_apply, setP_apply,
                PTX.PCC.lookupLit, Option.getD_some, Option.getD_none, Bool.not_true,
                Bool.not_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false,
                Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false]))
            let mut rewrote := false
            for h in boolHyps do
              let s1 ← saveState
              try
                evalTactic (← `(tactic| rw [$h:ident]))
                rewrote := true
                break
              catch _ => s1.restore (restoreInfo := true)
            unless rewrote do break
          unless closed do throwError "path did not evaluate to some"
          evalTactic (← `(tactic| (
            refine ⟨rfl, rfl, rfl, rfl, ?_⟩
            holds_facts <;> first
              | rfl
              | ((conv => lhs; whnf)
                 simp only [$boolSimp,*, PTX.PCC.Arith32.scmpi, PTX.PCC.Arith32.scmp,
                  PTX.PCC.Arith32.r32, PTX.PCC.Arith32.i32, PTX.PCC.Arith32.andi,
                  PTX.PCC.Arith32.addi, PTX.PCC.Arith32.add32, PTX.PCC.Arith32.sub32,
                  PTX.PCC.Arith32.mul32, PTX.PCC.Arith32.mad32, PTX.PCC.Arith32.min32,
                  PTX.PCC.Arith32.max32, PTX.PCC.Arith32.shrs, PTX.PCC.Arith32.shru,
                  shl_4, PTX.PCC.Arith32.shl, PTX.PCC.Arith32.xor32, PTX.PCC.Arith32.not32,
                  PTX.PCC.Arith32.or32, PTX.PCC.Arith32.sel, PTX.PCC.Arith32.sreg,
                  setW_apply, setP_apply, PTX.PCC.lookupLit, Option.getD_some,
                  Option.getD_none, truncBits_ite, PTX.V5.Core.truncBits_idem,
                  min_beq_max, some_u_beq_s, beq_self_eq_true, Bool.not_true,
                  Bool.not_false, Bool.false_eq_true, ↓reduceIte]; rfl)
              | sym_close
            done)))
        return
      catch _ => saved.restore (restoreInfo := true)
    throwError "No certified replay from PC {start} to {stop} in {count} steps"

/-- Prove a local continuation between cut points by replaying its certified pieces. -/
macro "lseg" : tactic => `(tactic| (
  site_norm
  try drop_norm
  first
    | seg_sym using replay_path
    | seg_auto using replay_path))

/-- `∀ x ∈ F, x.1 ≠ d` for facts `F` that are explicit facts in front of a table: the register
`d` is none of the explicit keys and is not live in the table. -/
macro "fresh_key" : tactic => `(tactic| (
  site_norm
  repeat (first
    | exact PTX.PCC.not_mem_factsFrom (by lit_not_mem)
    | refine PTX.Kernels.FlashKdaFwd.Proof.Thread.keys_cons (by decide) ?_)))

/-- `ev_issue o hl trans [lemmas]`: the obligation `C.StepAt d` of a literal site whose event
continues at the next instruction whatever it observed (an initialization, a fence, a copy
issue, a barrier, a commit, a group wait), with the outcome `o` of the local code after it,
proved by `hl : Local C (pc + 1) (C.facts d) o`. -/
syntax "ev_issue " term:max term:max " trans " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ev_issue $o $hl trans [$ls,*]) => `(tactic| (
      refine PTX.PCC.Code.StepAt.of ?site ?_
      case site => site_event (trivial)
      refine' (PTX.Kernels.FlashKdaFwd.Proof.Thread.step_issue_o (o := $o)
        ?hc ?hadv ?hn ?hs ?ha ?hl)
      case hc => code_lookup
      case hadv => advances
      case hs => rfl
      case ha => rfl
      case hn => intro e; next_simp [$ls,*]; done
      case hl => site_norm; exact $hl))

/-- `ev_arrive o hl trans [lemmas]`: the same for an mbarrier arrival without a state
register. -/
syntax "ev_arrive " term:max term:max " trans " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ev_arrive $o $hl trans [$ls,*]) => `(tactic| (
      refine PTX.PCC.Code.StepAt.of ?site ?_
      case site => site_event (trivial)
      refine' (PTX.Kernels.FlashKdaFwd.Proof.Thread.step_arrive_o (o := $o)
        ?hc ?hn ?hs ?ha ?hl)
      case hc => code_lookup
      case hs => rfl
      case ha => rfl
      case hn => intro e; next_simp [$ls,*]; done
      case hl => site_norm; exact $hl))

/-- `ev_store o hl trans [lemmas]`: the same for a scalar store. -/
syntax "ev_store " term:max term:max " trans " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ev_store $o $hl trans [$ls,*]) => `(tactic| (
      refine PTX.PCC.Code.StepAt.of ?site ?_
      case site => site_event (trivial)
      refine' (PTX.Kernels.FlashKdaFwd.Proof.Thread.step_store_o (o := $o)
        ?hc ?hk ?hsub ?hn ?ha ?hl)
      case hc => code_lookup
      case hk => rfl
      case hsub => exact of_decide_eq_false rfl
      case ha => rfl
      case hn => intro e; next_simp [$ls,*]; done
      case hl => site_norm; exact $hl))

/-- `ev_wait ov hl trans [lemmas]`: the obligation of a literal `mbarrier.try_wait` site whose
successor is the function `ov` of the poll's outcome, with
`hl : ∀ ok, Local C (pc + 1) ((p, .pred ok) :: C.facts d) (ov ok)`. -/
syntax "ev_wait " term:max term:max " trans " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ev_wait $ov $hl trans [$ls,*]) => `(tactic| (
      refine PTX.PCC.Code.StepAt.of ?site ?_
      case site => site_event (trivial)
      refine' (PTX.Kernels.FlashKdaFwd.Proof.Thread.step_wait_o (ov := $ov)
        ?hc ?hp ?hn ?hs ?ha ?hl)
      case hc => code_lookup
      case hp => fact_free
      case hs => rfl
      case ha => rfl
      case hn => intro m q ok a s; next_simp [$ls,*]; done
      case hl => site_norm; exact $hl))

/-- `ev_elect ov hl trans [lemmas]`: the obligation of a literal election site whose successor
is the function `ov` of the elected lane and of whether this lane is it, with
`hl : ∀ ld b, Local C (pc + 1) ((px, .pred b) :: (rx, leader) :: C.facts d) (ov ld b)`. -/
syntax "ev_elect " term:max term:max " trans " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ev_elect $ov $hl trans [$ls,*]) => `(tactic| (
      refine PTX.PCC.Code.StepAt.of ?site ?_
      case site => site_event (trivial)
      refine' (PTX.Kernels.FlashKdaFwd.Proof.Thread.step_elect_o (ov := $ov)
        ?hc ?hp ?hr ?hrp ?hn ?hs ?ha ?hl)
      case hc => code_lookup
      case hp => fact_free
      case hr => fact_free
      case hrp => decide
      case hs => rfl
      case ha => rfl
      case hn => intro mk inst ld; next_simp [$ls,*]; done
      case hl => site_norm; exact $hl))

/-- `ev_load nv hl trans [lemmas]`: the obligation of a literal scalar load site whose
successor is the function `nv` of the value read, with
`hl : ∀ v, Local C (pc + 1) ((r, v) :: C.facts d) (nv v)`. -/
syntax "ev_load " term:max term:max " trans " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ev_load $nv $hl trans [$ls,*]) => `(tactic| (
      refine PTX.PCC.Code.StepAt.of ?site ?_
      case site => site_event (trivial)
      refine' (PTX.Kernels.FlashKdaFwd.Proof.Thread.step_load_o (nv := $nv)
        ?hc ?hk ?hnc ?he ?hregs ?hr ?hok ?herr ?hs ?ha ?hl)
      case hc => code_lookup
      case hk => rfl
      case hnc => rfl
      case he => rfl
      case hregs => rfl
      case hs => rfl
      case ha => rfl
      case hr => fact_free
      case hok => intro x bs v hv; next_simp [hv, $ls,*]; done
      case herr => intro x bs f hv; next_simp [hv, $ls,*]; done
      case hl => site_norm; exact $hl))

/-- `ev_ldv_mid dok trans [lemmas]`: the obligation of a literal state at an element of a
vector load other than the last; `dok v` is the state one sub-step later. -/
syntax "ev_ldv_mid " term:max " trans " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ev_ldv_mid $dok trans [$ls,*]) => `(tactic| (
      refine PTX.PCC.Code.StepAt.of ?site ?_
      case site => site_event (trivial)
      refine' (PTX.Kernels.FlashKdaFwd.Proof.Thread.step_ldv_mid_o (dok := $dok)
        ?hc ?hk ?hnc ?he ?hsub ?hok ?herr ?hpc ?hs ?ha ?hF ?hinv)
      case hc => code_lookup
      case hk => rfl
      case hnc => rfl
      case he => rfl
      case hsub => exact of_decide_eq_true rfl
      case hok => intro x bs v hv; next_simp [hv, $ls,*]; done
      case herr => intro x bs f hv; next_simp [hv, $ls,*]; done
      case hpc => intro v; rfl
      case hs => intro v; rfl
      case ha => intro v; rfl
      case hF => intro v; rfl
      case hinv => intro v _; trivial))

/-- `ev_ldv_last nv hl trans [lemmas]`: the obligation of a literal state at the last element
of a vector load, whose successor is the function `nv` of the value read, with `hl` the outcome
of the local code from the facts after the load (`vecFacts`, written out by `vec_facts_norm`). -/
syntax "ev_ldv_last " term:max term:max " trans " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ev_ldv_last $nv $hl trans [$ls,*]) => `(tactic| (
      refine PTX.PCC.Code.StepAt.of ?site ?_
      case site => site_event (trivial)
      refine' (PTX.Kernels.FlashKdaFwd.Proof.Thread.step_ldv_last_o (nv := $nv)
        ?hc ?hk ?hnc ?he ?hsub ?hnd ?hok ?herr ?hl)
      case hc => code_lookup
      case hk => rfl
      case hnc => rfl
      case he => rfl
      case hsub => exact of_decide_eq_false rfl
      case hnd => decide
      case hok => intro x bs v hv; next_simp [hv, $ls,*]; done
      case herr => intro x bs f hv; next_simp [hv, $ls,*]; done
      case hl => intro v; site_norm; vec_facts_norm; exact $hl v))

/-- `ev_trap`: the obligation of a literal state at a `trap` (no event continues). -/
macro "ev_trap" : tactic => `(tactic| (
  refine PTX.PCC.Code.StepAt.of ?site ?_
  case site => site_event (trivial)
  refine' (PTX.Kernels.FlashKdaFwd.Proof.Thread.step_trap ?hc)
  case hc => code_lookup))

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

/-! # How the kernel's assumptions read each local data instruction

The lemmas `Tools/out_gen.py` names in the run declarations of this kernel
(`Kernels/FlashKdaFwd/Gen/Out/runs_*.json`,
written by `Gen/thread.py`), and the outcome functions the generated values are written
with. They are stated for the kernel's whole assumption list `Assumptions.all`.

Only the first four assumptions of the list have a local rule (`idealArith`, `approx`, `narrow`,
`sharedBits`); the others restrict executions (`wf`, `ub`) and cannot change a local step. The
list enters the proofs in three places only, so that appending an assumption without a local rule
changes nothing here: `noSegments` (no assumption takes a segment), `inert_none` (the assumptions
after the fourth have no local rule) and `all_eq` (the list is the four, then those).

The local instruction forms that touch a register holding loaded data, and their reading:

| form | outcome on the values of the sources | rule lemma |
| --- | --- | --- |
| `mul.ftz.f32 d, a, b` | `mulE true va vb` | `rule_mul` |
| `mul.ftz.f32 d, a, 0f…` | `mulKE k [va]` | `rule_mulK` |
| `sub.ftz.f32 d, a, b` | `subE true va vb` | `rule_sub` |
| `add.ftz.f32 d, a, b` | `floatE (addI true) [va, vb]` | `rule_add` |
| `add.ftz.f32 d, a, 0f…` | `addKE k [va]` | `rule_addK` |
| `fma.rn.ftz.f32 d, a, b, c` | `fmaE [va, vb, vc]` | `rule_fma` |
| `ex2.approx.ftz.f32 d, a` | `ex2E true va` | `rule_ex2` |
| `rcp.approx.ftz.f32 d, a` | `rcpFE [va]` | `rule_rcp` |
| `cvt.rn.bf16.f32 d, a` | `narrowE [va]` | `rule_narrow` |
| `mov.b32 d, a` | `va` when it has four bytes | `rule_mov` |
| `mov.b32 d, {lo, hi}` | `pack32E [vlo, vhi]` | `rule_pack32` |
| `mov.b32 {lo, hi}, a` | `unpackE 32 va` | `unpack32_piece` |
| `shl.b32 d, a, n` | `shlKE n [va]` | `rule_shl` |
| `cvt.u32.u16 d, a` | `zext16E [va]` | `rule_zext16` |

Each outcome is an `Exec Value`: the value written, or the fault with which the instruction (and
so the thread) stops. For every outcome function the `_fin` lemma gives its value on operands
that are numbers (`valFloat … = .ok x`), which is what the layer above uses once it knows the
loaded data. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules
open PTX PTX.Proof PTX.PCC PTX.Assumption PTX.Kernels.FlashKdaFwd

noncomputable section

variable {L : Launch} {g : Nat}

/-! ### The assumption list -/

/-- **No assumption takes a segment.** -/
theorem noSegments : NoSegments Assumptions.all := by
  unfold Assumptions.all
  hooks_off

/-- No assumption takes a segment at any program counter. -/
theorem segFree (pc : Nat) : SegFreePc Assumptions.all pc := noSegments.segFreePc

/-- No assumption takes a segment in a range of program counters. -/
theorem segFree_range (s n : Nat) : ∀ i < n, SegFreePc Assumptions.all (s + i) :=
  fun _ _ => segFree _

/-- The assumptions without a local rule: those after the first four. -/
abbrev inert : List Assumption := Assumptions.all.drop 4

/-- The list is the four assumptions with a local rule, then the others. -/
theorem all_eq : Assumptions.all =
    Assumptions.idealArith :: Assumptions.approx :: Assumptions.narrow ::
      Assumptions.sharedBits :: inert := rfl

/-- **The assumptions after the fourth have no local rule.** -/
theorem inert_none : ∀ a ∈ inert, ∀ (L : Launch) (g : Nat) (t : TState) (op : Op),
    a.localRule L g t op = none := by
  simp only [inert, Assumptions.all, List.drop_succ_cons, List.drop_zero, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  repeat' constructor
  all_goals (intros; rfl)

/-- An operation that none of the four rule-carrying assumptions selects has no local rule in
the list. -/
theorem all_none {t : TState} {op : Op}
    (h1 : Assumptions.idealArith.localRule L g t op = none)
    (h2 : Assumptions.approx.localRule L g t op = none)
    (h3 : Assumptions.narrow.localRule L g t op = none)
    (h4 : Assumptions.sharedBits.localRule L g t op = none) :
    ∀ a ∈ Assumptions.all, a.localRule L g t op = none := by
  intro a ha
  rw [all_eq] at ha
  simp only [List.mem_cons] at ha
  rcases ha with rfl | rfl | rfl | rfl | ha
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact inert_none a ha L g t op

/-- The assumptions after `idealArith` have no local rule for an operation that `approx`,
`narrow` and `sharedBits` do not select. -/
theorem tail_none {t : TState} {op : Op}
    (h2 : Assumptions.approx.localRule L g t op = none)
    (h3 : Assumptions.narrow.localRule L g t op = none)
    (h4 : Assumptions.sharedBits.localRule L g t op = none) :
    ∀ a ∈ Assumptions.all.tail, a.localRule L g t op = none := by
  intro a ha
  rw [all_eq] at ha
  simp only [List.tail_cons, List.mem_cons] at ha
  rcases ha with rfl | rfl | rfl | ha
  · exact h2
  · exact h3
  · exact h4
  · exact inert_none a ha L g t op

/-- The local step of an operation without a local rule in the list is the Core rule's. -/
theorem exec_core {t : TState} {op : Op}
    (h : ∀ a ∈ Assumptions.all, a.localRule L g t op = none) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  rw [noSegments.exec, execLocalRule_of_none h]

/-- The local step where the first assumption with a rule is the `k`-th of the four: stated for
the two cases the kernel has (`approx` and `narrow`), with the assumptions before it silent. -/
theorem exec_at_approx {t : TState} {op : Op}
    (h1 : Assumptions.idealArith.localRule L g t op = none) :
    execLocalA Assumptions.all L g t op =
      match Assumptions.approx.localRule L g t op with
      | some r => r
      | none => execLocalRule Assumptions.all.tail.tail L g t op := by
  rw [noSegments.exec]
  simp only [execLocalRule, all_eq, List.findSome?_cons, h1, List.tail_cons]
  cases Assumptions.approx.localRule L g t op <;> rfl

theorem exec_at_narrow {t : TState} {op : Op}
    (h1 : Assumptions.idealArith.localRule L g t op = none)
    (h2 : Assumptions.approx.localRule L g t op = none)
    (h4 : Assumptions.sharedBits.localRule L g t op = none) :
    execLocalA Assumptions.all L g t op =
      match Assumptions.narrow.localRule L g t op with
      | some r => r
      | none => execLocal L g t op := by
  rw [noSegments.exec]
  have hI : inert.findSome? (fun a => a.localRule L g t op) = none :=
    List.findSome?_eq_none_iff.mpr fun a ha => inert_none a ha L g t op
  simp only [execLocalRule, all_eq, List.findSome?_cons, h1, h2, h4, hI]
  cases Assumptions.narrow.localRule L g t op <;> rfl

/-! ### The ideal reading of `mul`, `sub`, `add` and `fma` -/

/-- The floating forms of the data path that `idealArith` reads. -/
abbrev idealForms : List FloatForm := [.mul .f32, .subRn .f32, .add .f32, .fma .f32]

/-- An operation of one of these forms is a floating instruction. -/
theorem float_of_form {op : Op} {f : FloatForm} (hf : f ∈ idealForms)
    (ho : FloatForm.ofOp op = some f) : ∃ fi, op = .float fi := by
  cases op with
  | float fi => exact ⟨fi, rfl⟩
  | cvt c =>
    simp only [FloatForm.ofOp] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> split_ifs at ho <;> cases ho
  | _ => cases ho

/-- **The scalar FP32 arithmetic is exact real arithmetic** at every state, and where the ideal
rule declines (a NaN operand, `∞ - ∞`, `0 · ∞`) the Core rule applies. -/
theorem forms {t : TState} {f : FloatForm} (hf : f ∈ idealForms) :
    IdealAt Assumptions.all f L g t ∧ DeclineAt Assumptions.all f L g t := by
  have hS : SegFreePc Assumptions.all.tail t.pc := (noSegments.tail).segFreePc
  show IdealAt (Assumptions.idealArith :: Assumptions.all.tail) f L g t ∧
    DeclineAt (Assumptions.idealArith :: Assumptions.all.tail) f L g t
  unfold Assumptions.idealArith
  refine ⟨idealAt_head ?_ hS, declineAt_head (fun a ha op ho => ?_) hS⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    tauto
  obtain ⟨fi, rfl⟩ := float_of_form hf ho
  refine tail_none (approxExact_localRule_none fun x hx => ?_) rfl rfl a ha
  rw [approxForm_none_of_float ho] at hx
  cases hx

/-- The ideal reading at a state at `pc` (the form `out_gen.py` asks for). -/
theorem rule_mul {fz : Bool} {d a b : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc → (ScalarStep.mul fz d a b).Rule Assumptions.all L g s := by
  intro t _
  apply ScalarStep.fn_rule
  intro V hV
  exact exec_mulE (fz := fz) (d := d) (forms (by simp)).1 (forms (by simp)).2
    (OpndIs.reg (hV a (by simp))) (OpndIs.reg (hV b (by simp)))

theorem rule_sub {fz : Bool} {d a b : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc → (ScalarStep.sub fz d a b).Rule Assumptions.all L g s := by
  intro t _
  apply ScalarStep.fn_rule
  intro V hV
  exact exec_subE (fz := fz) (d := d) (forms (by simp)).1 (forms (by simp)).2
    (OpndIs.reg (hV a (by simp))) (OpndIs.reg (hV b (by simp)))

/-! #### An immediate second operand -/

/-- The value of a `0f…` constant with the bits `k`. -/
abbrev immV (k : Nat) : Value := .bits 32 (BitVec.ofNat 64 k)

/-- `mul.ftz.f32 d, a, 0f…`. -/
@[expose]
def mulKOp (k : Nat) (d : Nat) (s : List Nat) : Op :=
  .float { mulI true with dsts := [some d], srcs := [.reg (s.getD 0 0), .f32imm k] }

/-- The outcome of `mul.ftz.f32 d, a, 0f…` on the value of `a`. -/
@[expose]
def mulKE (k : Nat) : List Value → Exec Value
  | [va] => mulE true va (immV k)
  | _ => .error .typeMismatch

theorem rule_mulK {k d a : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc →
      ScalarStep.Writes Assumptions.all L g s (mulKOp k d [a]) d [a] (mulKE k) := by
  intro t _ W hW
  exact exec_mulE (fz := true) (d := d) (forms (by simp)).1 (forms (by simp)).2
    (OpndIs.reg (hW a (by simp))) OpndIs.imm

/-- `add.ftz.f32 d, a, 0f…`. -/
@[expose]
def addKOp (k : Nat) (d : Nat) (s : List Nat) : Op :=
  .float { addI true with dsts := [some d], srcs := [.reg (s.getD 0 0), .f32imm k] }

/-- The outcome of `add.ftz.f32 d, a, 0f…` on the value of `a`. -/
@[expose]
def addKE (k : Nat) : List Value → Exec Value
  | [va] => floatE (addI true) [va, immV k]
  | _ => .error .typeMismatch

theorem rule_addK {k d a : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc →
      ScalarStep.Writes Assumptions.all L g s (addKOp k d [a]) d [a] (addKE k) := by
  intro t _ W hW
  exact exec_addE_at (fz := true) (d := d) (forms (by simp)).1 (forms (by simp)).2
    (OpndIs.reg (hW a (by simp))) OpndIs.imm

/-! #### The scalar fused multiply-add -/

/-- `fma.rn.ftz.f32 d, a, b, c`. -/
@[expose]
def fmaOp (d : Nat) (s : List Nat) : Op :=
  .float { fmaI .rn true with
    dsts := [some d], srcs := [.reg (s.getD 0 0), .reg (s.getD 1 0), .reg (s.getD 2 0)] }

/-- The outcome of `fma.rn.ftz.f32 d, a, b, c` on the values of its sources. -/
@[expose]
def fmaE : List Value → Exec Value
  | [va, vb, vc] => floatE (fmaI .rn true) [va, vb, vc]
  | _ => .error .typeMismatch

theorem rule_fma {d a b c : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc →
      ScalarStep.Writes Assumptions.all L g s (fmaOp d [a, b, c]) d [a, b, c] fmaE := by
  intro t _ W hW
  have ha : OpndIs L g t (.reg a) (W a) := .reg (hW a (by simp))
  have hb : OpndIs L g t (.reg b) (W b) := .reg (hW b (by simp))
  have hc : OpndIs L g t (.reg c) (W c) := .reg (hW c (by simp))
  have hform := forms (L := L) (g := g) (t := t) (f := .fma .f32) (by simp)
  have hdecline : V5.Step.DeclineAt Assumptions.all (.fma .f32) L g t := hform.2
  change execLocalA Assumptions.all L g t (.float
    { fmaI .rn true with dsts := [some d], srcs := [.reg a, .reg b, .reg c] }) =
    (floatE (fmaI .rn true) [W a, W b, W c]).map (fun v => PTX.next (setReg t d v))
  have he : floatE (fmaI .rn true) [W a, W b, W c] =
      V5.Step.idealOr (idealVal (fmaI .rn true) [W a, W b, W c])
        (coreFloat (fmaI .rn true) [W a, W b, W c]) := by
    unfold floatE V5.Step.idealOr
    cases idealVal (fmaI .rn true) [W a, W b, W c] <;> rfl
  rw [he]
  refine V5.Step.execLocalA_idealOr ?_ hform.1 hdecline ?_ ?_
  · rfl
  · simp only [execIdealFloat, idealVal,
      ha.2, hb.2, hc.2, V5.Step.bindRead_map, Option.map_map, Function.comp_def, Except.map,
      pure, Except.pure]
  · exact execLocal_fma_core (rnd := .rn) (fz := true) (d := d) ha hb hc

/-! ### The exact reading of `ex2.approx` and `rcp.approx` -/

/-- The approximate forms of the data path. -/
abbrev approxForms : List ApproxForm := [.ex2 .f32, .rcp .f32]

/-- **`ex2.approx.f32` and `rcp.approx.f32` are their exact functions** on a finite operand, and
an infinite or NaN operand is left to the Core rule (the table of special values). -/
theorem approxRule {t : TState} {f : ApproxForm} (hf : f ∈ approxForms) :
    ApproxAt Assumptions.all f L g t ∧ ApproxDeclineAt Assumptions.all f L g t := by
  have key (op : Op) (ho : ApproxForm.ofOp op = some f) :
      execLocalA Assumptions.all L g t op =
        (execApproxExact t op).getD (execLocal L g t op) := by
    have hi : Assumptions.idealArith.localRule L g t op = none :=
      idealReal_localRule_none fun f' hf' => by
        rw [floatForm_none_of_approx ho] at hf'; cases hf'
    have ha : Assumptions.approx.localRule L g t op = execApproxExact t op :=
      approxExact_localRule_of ho hf
    have hfl : ∃ fi, op = .float fi := by
      cases op with
      | float fi => exact ⟨fi, rfl⟩
      | _ => cases ho
    obtain ⟨fi, rfl⟩ := hfl
    rw [exec_at_approx hi, ha]
    cases execApproxExact t (.float fi) with
    | some r => rfl
    | none =>
      show execLocalRule Assumptions.all.tail.tail L g t (.float fi) = _
      refine execLocalRule_of_none fun a ha' => ?_
      rw [all_eq] at ha'
      simp only [List.tail_cons, List.mem_cons] at ha'
      rcases ha' with rfl | rfl | ha'
      · rfl
      · rfl
      · exact inert_none a ha' L g t _
  exact ⟨fun op ho e he => by rw [key op ho, he]; rfl,
    fun op ho he => by rw [key op ho, he]; rfl⟩

theorem rule_ex2 {fz : Bool} {d a : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc → (ScalarStep.ex2 fz d a).Rule Assumptions.all L g s := by
  intro t _
  apply ScalarStep.fn_rule
  intro V hV
  exact exec_ex2E (fz := fz) (d := d) (approxRule (by simp)).1 (approxRule (by simp)).2
    (OpndIs.reg (hV a (by simp)))

/-- `rcp.approx.ftz.f32 d, a`. -/
@[expose]
def rcpOp (d : Nat) (s : List Nat) : Op :=
  .float { rcpI true with dsts := [some d], srcs := [.reg (s.getD 0 0)] }

/-- The outcome of `rcp.approx.ftz.f32 d, a` on the value of `a`. -/
@[expose]
def rcpFE : List Value → Exec Value
  | [va] => rcpE true va
  | _ => .error .typeMismatch

theorem rule_rcp {d a : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc →
      ScalarStep.Writes Assumptions.all L g s (rcpOp d [a]) d [a] rcpFE := by
  intro t _ W hW
  exact exec_rcpE (fz := true) (d := d) (approxRule (by simp)).1 (approxRule (by simp)).2
    (OpndIs.reg (hW a (by simp)))

/-! ### Moves -/

/-- **No assumption has a local rule for a move**: the Core rule applies. -/
theorem moveNone (t : TState) (m : MoveInstr) :
    ∀ a ∈ Assumptions.all, a.localRule L g t (.move m) = none :=
  all_none rfl rfl rfl rfl

theorem coreMoves : CoreMoves Assumptions.all := fun m _ _ t => moveNone t m

theorem rule_mov {d a : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc → (ScalarStep.mov d a).Rule Assumptions.all L g s := by
  intro t ht V hV
  have ha := hV a (by simp [ScalarStep.mov])
  have he : execLocalA Assumptions.all L g t (ScalarStep.mov d a).op =
      if (V a).bytes = 4 then .ok (PTX.next (setReg t d (V a))) else .error .typeMismatch := by
    change execLocalA Assumptions.all L g t (.move ⟨.scalar, .int .b 32, [some d], [.reg a]⟩)
      = _
    rw [V5.Cert.execLocalA_of_noSeg_noRule
      (fun x hx => segFree pc x hx L g t ht) (moveNone t _)]
    simp only [execLocal, Op.rule, MoveInstr.rule, execMove, readValue, readReg]
    by_cases h : (V a).bytes = 4 <;>
      simp [h, ha, DType.width, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw]
  constructor
  · intro h
    exact he.trans (ite_eq_left h)
  · intro h
    exact ⟨.typeMismatch, he.trans (ite_eq_right h)⟩

/-- `mov.b32 d, {lo, hi}`. -/
@[expose]
def pack32Op (d : Nat) (s : List Nat) : Op :=
  .move ⟨.pack, .int .b 32, [some d], [.reg (s.getD 0 0), .reg (s.getD 1 0)]⟩

/-- The outcome of `mov.b32 d, {lo, hi}` on the values of `lo` and `hi`: their pair, when both
have two bytes. -/
@[expose]
def pack32E : List Value → Exec Value
  | [va, vb] => if va.bytes = 2 ∧ vb.bytes = 2 then .ok (joinValue va vb) else .error .typeMismatch
  | _ => .error .typeMismatch

theorem rule_pack32 {d a b : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc →
      ScalarStep.Writes Assumptions.all L g s (pack32Op d [a, b]) d [a, b] pack32E := by
  intro t _ W hW
  have ha := hW a (by simp)
  have hb := hW b (by simp)
  show execLocalA Assumptions.all L g t
      (.move ⟨.pack, .int .b 32, [some d], [.reg a, .reg b]⟩) = _
  rw [exec_core (moveNone t _)]
  by_cases h2 : (W a).bytes = 2 ∧ (W b).bytes = 2 <;>
    simp [execLocal, Op.rule, MoveInstr.rule, execMove, DType.width, readValue, readReg, ha, hb,
      h2, pack32E, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      Except.map]

/-- The local step of `mov.b32 {lo, hi}, a`: the two halves of the value of `a`, when it has
four bytes and its halves two each. -/
theorem exec_unpack32 {t : TState} {lo hi a : Nat} {v : Value} (h : t.regs a = some v) :
    execLocalA Assumptions.all L g t (.move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg a]⟩) =
      (unpackE 32 v).map fun x => PTX.next (setReg (setReg t lo x.1) hi x.2) :=
  exec_unpackE coreMoves noSegments (.inl rfl) h

/-! ### Integer instructions on data -/

private theorem readBits_reg_bitsOf {t : TState} {w r : Nat} {v : Value}
    (h : t.regs r = some v) : readBits L g t w (.reg r) = readBitsOf w v := by
  cases v <;> simp [readBits, readReg, h, readBitsOf, bind, Except.bind, pure, Except.pure] <;> rfl

/-- `shl.b32 d, a, n`. -/
@[expose]
def shlOp (n : Int) (d : Nat) (s : List Nat) : Op :=
  .int ⟨.shl, .int .b 32, false, [some d], [.reg (s.getD 0 0), .imm n]⟩

/-- The outcome of `shl.b32 d, a, n` on the value of `a`: its bit pattern shifted, a fault for a
value without one. -/
@[expose]
def shlKE (n : Int) : List Value → Exec Value
  | [va] => do
    let x ← readBitsOf 32 va
    let shift := (truncBits 32 (BitVec.ofInt 64 n)).toNat
    pure (.bits 32 (if shift ≥ 32 then 0 else truncBits 32 (x <<< shift)))
  | _ => .error .typeMismatch

theorem rule_shl {n : Int} {d a : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc →
      ScalarStep.Writes Assumptions.all L g s (shlOp n d [a]) d [a] (shlKE n) := by
  intro t _ W hW
  have ha := hW a (by simp)
  show execLocalA Assumptions.all L g t
      (.int ⟨.shl, .int .b 32, false, [some d], [.reg a, .imm n]⟩) = _
  rw [exec_core (all_none rfl rfl rfl rfl), execLocal_int (by rfl)]
  simp only [execInt, DType.width, readBits_reg_bitsOf ha, List.map_cons, List.map_nil, shlKE]
  cases readBitsOf 32 (W a)
  · rfl
  · simp [readBits, bind, Except.bind, pure, Except.pure, Except.map]

/-- `cvt.u32.u16 d, a`. -/
@[expose]
def zext16Op (d : Nat) (s : List Nat) : Op :=
  .cvt { dst := .int .u 32, src := .int .u 16, d := d, srcs := [.reg (s.getD 0 0)] }

/-- The outcome of `cvt.u32.u16 d, a` on the value of `a`: the low 16 bits of its bit pattern as
a 32-bit word; a 16-bit shared or parameter pointer that is not generic keeps its tag; every
other pointer and a value without a bit pattern fault. -/
@[expose]
def zext16E : List Value → Exec Value
  | [.ptr w generic sp off] =>
    if w = 16 ∧ generic = false then .ok (.ptr 32 generic sp off) else .error .noRule
  | [va] => (readBitsOf 16 va).map fun x => .bits 32 (truncBits 32 x)
  | _ => .error .typeMismatch

theorem rule_zext16 {d a : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc →
      ScalarStep.Writes Assumptions.all L g s (zext16Op d [a]) d [a] zext16E := by
  intro t _ W hW
  have ha := hW a (by simp)
  show execLocalA Assumptions.all L g t
      (.cvt { dst := .int .u 32, src := .int .u 16, d := d, srcs := [.reg a] }) = _
  rw [exec_core (all_none rfl rfl rfl rfl), execLocal_cvt (by rfl)]
  simp only [execCvt, readValue, readReg, ha, bind, Except.bind, pure, Except.pure,
    List.map_cons, List.map_nil]
  cases hv : W a with
  | ptr w generic sp off =>
    by_cases hc : w = 16 ∧ generic = false
    · obtain ⟨rfl, rfl⟩ := hc
      simp [zext16E, Except.map]
    · simp only [zext16E, hc, ↓reduceIte, Except.map]
      rw [ite_eq_right]
      · rfl
      · rintro ⟨-, -, -, -, rfl, h | ⟨rfl, -, -⟩⟩
        · omega
        · exact hc ⟨rfl, rfl⟩
  | _ =>
    simp only [zext16E, readBits_reg_bitsOf ha, hv]
    generalize readBitsOf 16 _ = e
    rcases e with e | x <;> rfl

/-! ### The kernel rule `narrow`: `cvt.rn.bf16.f32` -/

/-- `cvt.rn.bf16.f32 d, a`. -/
abbrev narrowC (d a : Nat) : CvtInstr :=
  { dst := .float .bf16, src := .float .f32, rnd := some .rn, d := d, srcs := [.reg a] }

/-- `cvt.rn.bf16.f32 d, a`, as a run item's instruction. -/
@[expose]
def narrowOp (d : Nat) (s : List Nat) : Op := .cvt (narrowC d (s.getD 0 0))

/-- The value the Core rule (THREAD-CVT) writes for `cvt.rn.bf16.f32` of a register that holds
`v`: its `.f32` datum rounded to the nearest `.bf16`. -/
@[expose]
def coreNarrow (v : Value) : Exec Value :=
  (if 4 < v.bytes then lowValue 4 v >>= classify .f32 else classify .f32 v) >>= fun x =>
    cvtNum (narrowC 0 0) .bf16 FloatFmt.bf16.layout .rn false 1 x >>= fun y =>
      pure (y.toValue .bf16)

theorem execLocal_narrow_core {t : TState} {d a : Nat} {v : Value} (h : t.regs a = some v) :
    execLocal L g t (.cvt (narrowC d a)) =
      (coreNarrow v).map fun w => PTX.next (setReg t d w) := by
  have hc : cvtNum (narrowC d a) = cvtNum (narrowC 0 0) := rfl
  have hr : (Op.cvt (narrowC d a)).rule = some .threadCvt := rfl
  simp only [execLocal, hr]
  simp [execCvt, readCvtFloat, readReg, h, FType.fmt?, CvtRnd.mode?, hc, coreNarrow, bind,
    Except.bind, Except.map, pure, Except.pure]
  rw [show FloatFmt.f32.bytes = 4 from rfl]
  split_ifs
  · cases lowValue 4 v with
    | error e => rfl
    | ok w =>
      dsimp only
      cases classify .f32 w with
      | error e => rfl
      | ok x =>
        dsimp only
        cases cvtNum (narrowC 0 0) .bf16 FloatFmt.bf16.layout .rn false 1 x <;> rfl
  · cases classify .f32 v with
    | error e => rfl
    | ok x =>
      dsimp only
      cases cvtNum (narrowC 0 0) .bf16 FloatFmt.bf16.layout .rn false 1 x <;> rfl

/-- **The outcome of `cvt.rn.bf16.f32`** on the value `v` of its operand, under the kernel rule
`narrow`: a finite operand is the `bf16` payload of the same real (no rounding); an operand the
rule cannot read as `.f32` (another width, no bit pattern) is that read's fault; an infinite or
NaN operand makes the rule decline, and the Core conversion gives the result (`coreNarrow`). -/
@[expose]
def narrowV (v : Value) : Exec Value :=
  match finiteVal v with
  | some (.ok x) => .ok (.float .bf16 x)
  | some (.error e) => .error e
  | none => coreNarrow v

/-- `narrowV` as a run item's outcome function. -/
@[expose]
def narrowE : List Value → Exec Value
  | [va] => narrowV va
  | _ => .error .typeMismatch

/-- The rule `narrow` at `cvt.rn.bf16.f32 d, a` on the value of `a`. -/
theorem narrow_localRule {t : TState} {d a : Nat} {v : Value} (h : t.regs a = some v) :
    Assumptions.narrow.localRule L g t (.cvt (narrowC d a)) =
      bindRead (finiteVal v) fun x => some (pure (next (setReg t d (.float .bf16 x)))) := by
  simp [Assumptions.narrow, Assumptions.narrowOperands, CvtInstr.plain,
    readFinite_of (readERealOpnd_reg h), bind, Option.bind]

/-- **The local step of `cvt.rn.bf16.f32 d, a`** writes the outcome `narrowV` of the value of
`a` or faults. -/
theorem exec_narrow {t : TState} {d a : Nat} {v : Value} (h : t.regs a = some v) :
    execLocalA Assumptions.all L g t (.cvt (narrowC d a)) =
      (narrowV v).map fun w => PTX.next (setReg t d w) := by
  rw [exec_at_narrow rfl rfl rfl, narrow_localRule h]
  unfold narrowV
  rcases finiteVal v with _ | (e | x)
  · exact execLocal_narrow_core h
  · rfl
  · rfl

theorem rule_narrow {d a : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc →
      ScalarStep.Writes Assumptions.all L g s (narrowOp d [a]) d [a] narrowE :=
  fun _ _ W hW => exec_narrow (hW a (by simp))

/-- **A finite operand narrows to the payload of the same real.** -/
theorem narrowV_fin {v : Value} {x : ℝ} (hx : valFloat .f32 v = .ok x) :
    narrowV v = .ok (.float .bf16 x) := by
  simp only [narrowV, finiteVal_of hx]

theorem narrowE_fin {v : Value} {x : ℝ} (hx : valFloat .f32 v = .ok x) :
    narrowE [v] = .ok (.float .bf16 x) := narrowV_fin hx

/-- An operand that the rule cannot read as `.f32` faults with that read's fault. -/
theorem narrowV_error {v : Value} {e : Fault} (h : finiteVal v = some (.error e)) :
    narrowV v = .error e := by
  simp only [narrowV, h]

/-- Where the rule declines (an infinite or NaN operand), the outcome is the Core rule's. -/
theorem narrowV_decline {v : Value} (h : finiteVal v = none) : narrowV v = coreNarrow v := by
  simp only [narrowV, h]

/-- **The Core rule has no value for an infinite operand** (`cvt` to `.bf16` without
`.satfinite`): the thread faults. -/
theorem coreNarrow_inf {v : Value} {neg : Bool} (hb : ¬ 4 < v.bytes)
    (h : classify .f32 v = .ok (.inf neg)) : coreNarrow v = .error .noRule := by
  simp [coreNarrow, hb, h, cvtNum, cvtSpecial, bind, Except.bind]
  rfl

/-- **The Core rule converts a NaN operand to the opaque `bf16` NaN**: the thread continues. -/
theorem coreNarrow_nan {v : Value} {p : Option Nat} (hb : ¬ 4 < v.bytes)
    (h : classify .f32 v = .ok (.nan p)) : coreNarrow v = .ok (.nan .bf16) := by
  simp [coreNarrow, hb, h, cvtNum, cvtSpecial, cvtFinish, FloatFmt.layout, bind, Except.bind,
    pure, Except.pure]
  rfl

/-- A value that is no `.f32` payload and whose datum is an infinity is declined by the rule. -/
theorem finiteVal_inf {v : Value} {neg : Bool} (hv : ∀ x, v ≠ .float .f32 x)
    (h : classify .f32 v = .ok (.inf neg)) : finiteVal v = none := by
  have hr : readEReal .f32 v = some (pure (if neg then ⊥ else ⊤)) := by
    cases v with
    | float f x =>
      by_cases hf : f = .f32
      · subst hf; exact absurd rfl (hv x)
      · simp only [readEReal, hf, ↓reduceIte, h, readEReal.ofDatum]
    | _ => simp only [readEReal, h, readEReal.ofDatum]
  simp only [finiteVal, hr, bindRead, pure, Except.pure]
  cases neg <;> simp

/-- A value whose datum is a NaN is declined by the rule. -/
theorem finiteVal_nan {v : Value} {p : Option Nat} (hv : ∀ x, v ≠ .float .f32 x)
    (h : classify .f32 v = .ok (.nan p)) : finiteVal v = none := by
  have hr : readEReal .f32 v = none := by
    cases v with
    | float f x =>
      by_cases hf : f = .f32
      · subst hf; exact absurd rfl (hv x)
      · simp only [readEReal, hf, ↓reduceIte, h, readEReal.ofDatum]
    | _ => simp only [readEReal, h, readEReal.ofDatum]
  simp only [finiteVal, hr, bindRead]

/-- **An infinite operand kills the thread** at `cvt.rn.bf16.f32`. -/
theorem narrowV_inf {v : Value} {neg : Bool} (hv : ∀ x, v ≠ .float .f32 x)
    (hb : ¬ 4 < v.bytes) (h : classify .f32 v = .ok (.inf neg)) :
    narrowV v = .error .noRule := by
  rw [narrowV_decline (finiteVal_inf hv h), coreNarrow_inf hb h]

/-- **A NaN operand narrows to the opaque `bf16` NaN.** -/
theorem narrowV_nan {v : Value} {p : Option Nat} (hv : ∀ x, v ≠ .float .f32 x)
    (hb : ¬ 4 < v.bytes) (h : classify .f32 v = .ok (.nan p)) :
    narrowV v = .ok (.nan .bf16) := by
  rw [narrowV_decline (finiteVal_nan hv h), coreNarrow_nan hb h]

/-- **Every value of a narrowing has two bytes** (so a pack of two narrowed values is
accepted). -/
theorem narrowV_bytes {v w : Value} (h : narrowV v = .ok w) : w.bytes = 2 := by
  unfold narrowV at h
  split at h
  · cases h; rfl
  · cases h
  · unfold coreNarrow at h
    obtain ⟨x, -, h⟩ := exec_bind_ok h
    obtain ⟨y, -, h⟩ := exec_bind_ok h
    cases h
    exact PTX.V5.Step.toValue_bf16_bytes _

/-! ### Unpacks -/

/-- **`mov.b32 {lo, hi}, a` as a piece checked against stated values** (the form
`Tools/out_gen.py` writes for the kind `unpack32`). -/
theorem unpack32_piece {K : Kernel} {pc lo hi a : Nat} {F G : List (Nat × Value)}
    (hc : K.code[pc]? = some ⟨none, .move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg a]⟩⟩)
    (ha : (F.map Prod.fst).contains a = true) (hne : (lo != hi) = true)
    (hcov : (G.map Prod.fst).all (fun r => r == lo || r == hi ||
      (F.map Prod.fst).contains r) = true)
    (hG : factsFrom (G.map Prod.fst) (valueEx (scalarLookup F)
      [(hi, (splitValue 32 (scalarLookup F a)).2),
       (lo, (splitValue 32 (scalarLookup F a)).1)]) = G) :
    SegD K Assumptions.all L g 1 pc F (pc + 1) G (∃ x, unpackE 32 (scalarLookup F a) = .ok x) :=
  unpack_piece coreMoves noSegments (.inl rfl) hc ha hne hcov hG

/-- A pair of two-byte halves unpacks into its halves. -/
theorem unpackE32_pair {a b : Value} (ha : a.bytes = 2) (hb : b.bytes = 2) :
    unpackE 32 (.pair a b) = .ok (a, b) := by
  simp [unpackE, splitValue, Value.bytes, ha, hb]

/-- A 32-bit word unpacks into its two 16-bit halves. -/
theorem unpackE32_bits (x : BitVec 64) :
    unpackE 32 (.bits 32 x) = .ok (.bits 16 (truncBits 16 x),
      .bits 16 (truncBits 16 (BitVec.ofNat 64 (x.toNat / 2 ^ 16)))) := by
  simp [unpackE, splitValue, Value.bytes]

/-! ### The outcomes on numbers and words -/

/-- **A product with a constant**, of numbers, is the exact product. -/
theorem mulKE_fin {k : Nat} {va : Value} {x y : ℝ} (hx : valFloat .f32 va = .ok x)
    (hk : valFloat .f32 (immV k) = .ok y) : mulKE k [va] = .ok (.float .f32 (x * y)) :=
  mulE_fin hx hk

/-- **A sum with a constant**, of numbers, is the exact sum. -/
theorem addKE_fin {k : Nat} {va : Value} {x y : ℝ} (hx : valFloat .f32 va = .ok x)
    (hk : valFloat .f32 (immV k) = .ok y) : addKE k [va] = .ok (.float .f32 (x + y)) :=
  floatE_add_fin hx hk

/-- **A fused multiply-add of numbers** is the exact `x * y + z`. -/
theorem fmaE_fin {va vb vc : Value} {x y z : ℝ} (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) (hz : valFloat .f32 vc = .ok z) :
    fmaE [va, vb, vc] = .ok (.float .f32 (x * y + z)) :=
  floatE_fma_fin hx hy hz

/-- **The reciprocal of a nonzero number** is the exact one. -/
theorem rcpFE_fin {va : Value} {x : ℝ} (hx : valFloat .f32 va = .ok x) (h0 : x ≠ 0) :
    rcpFE [va] = .ok (.float .f32 (1 / x)) :=
  rcpE_fin hx h0

/-- **The reciprocal of zero faults** (`badValue`): the thread is dead. -/
theorem rcpFE_zero {va : Value} (hx : valFloat .f32 va = .ok 0) :
    rcpFE [va] = .error .badValue := by
  simp [rcpFE, rcpE, rcpVal, finiteVal_of hx, bindRead, throw, throwThe, MonadExceptOf.throw]

/-- A pack of two two-byte values is their pair. -/
theorem pack32E_ok {va vb : Value} (ha : va.bytes = 2) (hb : vb.bytes = 2) :
    pack32E [va, vb] = .ok (joinValue va vb) := by
  simp [pack32E, ha, hb]

/-- A pack of two `bf16` payloads is the pair of the payloads. -/
theorem pack32E_bf16 (x y : ℝ) :
    pack32E [.float .bf16 x, .float .bf16 y] = .ok (.pair (.float .bf16 x) (.float .bf16 y)) := by
  rw [pack32E_ok rfl rfl]; rfl

/-- The shift by 16 of a word (the bits of a `bf16` moved to the high half of an `f32`). -/
theorem shlKE_16_bits {w : Nat} (x : BitVec 64) :
    shlKE 16 [.bits w x] = .ok (.bits 32 (truncBits 32 (truncBits 32 x <<< 16))) := rfl

/-- The zero-extension of a word is the word of its low 16 bits. -/
theorem zext16E_bits {w : Nat} (x : BitVec 64) :
    zext16E [.bits w x] = .ok (.bits 32 (truncBits 32 (truncBits 16 x))) := rfl

/-! ### The local rules write only their instruction's registers -/

theorem frame_next_setReg {op : Op} {t : TState} {d : Nat} {v : Value}
    (hpc : nextPc op t.pc = t.pc + 1) (hd : d ∈ writesRegs op) :
    LocalFrame op t (next (setReg t d v)) :=
  ⟨.inl hpc.symm, rfl, rfl, rfl, fun r hr =>
    Function.update_of_ne (fun e => hr (by subst e; exact hd)) _ _⟩

theorem narrow_frame {t t' : TState} {op : Op}
    (h : Assumptions.narrow.localRule L g t op = some (.ok t')) : LocalFrame op t t' := by
  simp only [Assumptions.narrow] at h
  cases hop : Assumptions.narrowOperands op with
  | none => simp [hop, bind, Option.bind] at h
  | some p =>
    obtain ⟨d, a⟩ := p
    have hc : ∃ c, op = .cvt c ∧ c.d = d := by
      unfold Assumptions.narrowOperands at hop
      split at hop
      · rename_i c
        split at hop
        · split_ifs at hop
          simp only [Option.some.injEq, Prod.mk.injEq] at hop
          exact ⟨c, rfl, hop.1⟩
        · cases hop
      · cases hop
    obtain ⟨c, rfl, rfl⟩ := hc
    simp only [hop, bind, Option.bind] at h
    obtain ⟨x, -, hx⟩ := bindRead_ok h
    simp only [Option.some.injEq, pure, Except.pure, Except.ok.injEq] at hx
    subst hx
    exact frame_next_setReg rfl (by simp [writesRegs])

theorem sharedBits_frame {t t' : TState} {op : Op}
    (h : Assumptions.sharedBits.localRule L g t op = some (.ok t')) : LocalFrame op t t' := by
  change Assumptions.sharedBitsRule t op = some (.ok t') at h
  unfold Assumptions.sharedBitsRule at h
  split at h
  · rename_i d r hsh
    have hop : op = .int ⟨.shr, .int .u 64, false, [some d], [.reg r, .imm 3]⟩ := by
      unfold Assumptions.swizzleShift at hsh
      split at hsh
      · simp only [Option.some.injEq, Prod.mk.injEq] at hsh
        obtain ⟨rfl, rfl⟩ := hsh
        rfl
      · cases hsh
    subst hop
    split at h
    · simp only [Option.some.injEq, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact frame_next_setReg rfl (by simp [writesRegs])
    · cases h
  · split at h
    · rename_i d m r hx
      have hop : op = .int ⟨.xor, .int .b 64, false, [some d], [.reg m, .reg r]⟩ := by
        unfold Assumptions.swizzleXor at hx
        split at hx
        · simp only [Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl, rfl⟩ := hx
          rfl
        · cases hx
      subst hop
      split at h
      · split_ifs at h
        simp only [Option.some.injEq, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact frame_next_setReg rfl (by simp [writesRegs])
      · cases h
    · cases h

/-- **Every local rule of the kernel's assumptions writes only its instruction's registers**
(what `SegD.frame` needs to carry facts over a run). -/
theorem rulesFrame : RulesFrame Assumptions.all := by
  intro a ha
  rw [all_eq] at ha
  simp only [List.mem_cons] at ha
  rcases ha with rfl | rfl | rfl | rfl | ha
  · exact fun _ _ _ _ _ => idealReal_frame
  · exact fun _ _ _ _ _ => approxExact_frame
  · exact fun _ _ _ _ _ => narrow_frame
  · exact fun _ _ _ _ _ => sharedBits_frame
  · intro L g t op t' h
    rw [inert_none a ha L g t op] at h
    cases h

end
end PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules

end
end

section

public section

/-! # The sites of the thread machine

One constructor per kind of event site of the decoded kernel, indexed by the
site's ordinal among the sites of its kind, in program order. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread

inductive Site where
  | elect (j : Fin 5)
  | shfl (j : Fin 3)
  | mbarInit (j : Fin 11)
  | fenceMbarInit (j : Fin 3)
  | bar (j : Fin 10)
  | load (j : Fin 178)
  | mbarArrive (j : Fin 7)
  | tensorCopy (j : Fin 258)
  | mbarWait (j : Fin 10)
  | fenceProxy (j : Fin 4)
  | store (j : Fin 146)
  | trap (j : Fin 14)
  | matrixLoad (j : Fin 44)
  | warpMma (j : Fin 104)
  | matrixMove (j : Fin 16)
  | matrixStore (j : Fin 18)
  | bulkCommit (j : Fin 2)
  | bulkWait (j : Fin 2)
  | exit (j : Fin 1)
  /-- The second event of the `matrixLoad` site `j`, with the 16 bytes of the first. -/
  | matrixLoadMx (j : Fin 44) (row : List (Option Byte))
  /-- The second event of the `matrixStore` site `j`, with the 16 bytes of the first. -/
  | matrixStoreWr (j : Fin 18) (row : List (Option Byte))
  /-- Element 1 of the vector load `j`, with the values read before it. -/
  | loadEl1 (j : Fin 1) (v0 : PTX.Value)
  /-- Element 2 of the vector load `j`, with the values read before it. -/
  | loadEl2 (j : Fin 1) (v0 v1 : PTX.Value)
  /-- Element 3 of the vector load `j`, with the values read before it. -/
  | loadEl3 (j : Fin 1) (v0 v1 v2 : PTX.Value)

/-- Sites are compared classically: a second event carries bytes, whose equality is not
computable. -/
noncomputable instance : DecidableEq Site := Classical.decEq _

/-- The program counter of a site, in program order within each kind. -/
@[expose]
def Site.pc : Site → Nat
  | .elect j => [32, 52, 61, 93, 312].getD j.val 0
  | .shfl j => [48, 55, 87].getD j.val 0
  | .mbarInit j => [69, 72, 74, 76,
      78, 80, 101, 104, 106,
      108, 324].getD j.val 0
  | .fenceMbarInit j => [81, 109,
      325].getD j.val 0
  | .bar j => [85, 110, 379, 620, 621, 1402, 2913,
      3113, 3775, 3834].getD j.val 0
  | .load j => [115, 116, 126, 131, 141, 150,
      159, 168, 177, 186, 196, 215, 216,
      226, 235, 245, 260, 264, 265,
      276, 291, 426, 443, 473, 490,
      513, 530, 553, 570, 593, 610,
      765, 770, 775, 780, 785, 790,
      795, 800, 805, 810, 815, 820,
      825, 830, 835, 840, 845, 850,
      855, 860, 865, 870, 875, 880,
      885, 890, 895, 900, 905, 910,
      915, 920, 925, 930, 935, 940,
      945, 950, 955, 960, 965, 970,
      975, 980, 985, 990, 995, 1000,
      1005, 1010, 1015, 1020, 1025, 1030,
      1035, 1040, 1045, 1050, 1055, 1060,
      1065, 1070, 1075, 1080, 1085, 1090,
      1095, 1100, 1105, 1110, 1115, 1120,
      1125, 1130, 1135, 1140, 1145, 1150,
      1155, 1160, 1165, 1170, 1175, 1180,
      1185, 1190, 1195, 1200, 1205, 1210,
      1215, 1220, 1225, 1230, 1235, 1240,
      1245, 1250, 1255, 1260, 1265, 1270,
      1275, 1280, 1285, 1290, 1295, 1300,
      1305, 1310, 1315, 1320, 1325, 1330,
      1335, 1340, 1345, 1350, 1355, 1360,
      1365, 1370, 1375, 1380, 1385, 1390,
      1395, 1400, 2315, 2321, 2513, 2514,
      2521, 2522, 2571, 2572, 2621, 2622,
      2671, 2672, 2721, 2722, 2771, 2772,
      2821, 2822, 3020].getD j.val 0
  | .mbarArrive j => [327, 1451, 1658, 1877,
      2920, 2928, 3101].getD j.val 0
  | .tensorCopy j => [333, 336, 339, 342,
      345, 348, 351, 354, 357,
      360, 363, 366, 369,
      372, 375, 378, 1470,
      1473, 1476, 1479, 1482,
      1485, 1488, 1491, 1494,
      1497, 1500, 1503, 1506,
      1509, 1512, 1515, 1519,
      1521, 1524, 1527, 1530,
      1533, 1536, 1539, 1542,
      1545, 1548, 1551, 1554,
      1557, 1560, 1563, 1566,
      1568, 1570, 1572, 1574,
      1576, 1578, 1580, 1582,
      1584, 1586, 1588, 1590,
      1592, 1594, 1596, 1598,
      1600, 1602, 1604, 1606,
      1608, 1610, 1612, 1614,
      1616, 1618, 1620, 1622,
      1624, 1626, 1628, 1630,
      1632, 1634, 1636, 1638,
      1640, 1678, 1681, 1684,
      1687, 1690, 1693, 1696,
      1699, 1702, 1705, 1708,
      1711, 1714, 1717, 1720,
      1723, 1727, 1729, 1732,
      1735, 1738, 1741, 1744,
      1747, 1750, 1753, 1756,
      1759, 1762, 1765, 1768,
      1771, 1774, 1776, 1778,
      1780, 1782, 1784, 1786,
      1788, 1790, 1792, 1794,
      1796, 1798, 1800, 1802,
      1804, 1806, 1808, 1810,
      1812, 1814, 1816, 1818,
      1820, 1822, 1824, 1826,
      1828, 1830, 1832, 1834,
      1836, 1838, 1840, 1842,
      1844, 1846, 1848, 1897,
      1900, 1903, 1906, 1909,
      1912, 1915, 1918, 1921,
      1924, 1927, 1930, 1933,
      1936, 1939, 1942, 1946,
      1948, 1951, 1954, 1957,
      1960, 1963, 1966, 1969,
      1972, 1975, 1978, 1981,
      1984, 1987, 1990, 1993,
      1995, 1997, 1999, 2001,
      2003, 2005, 2007, 2009,
      2011, 2013, 2015, 2017,
      2019, 2021, 2023, 2025,
      2027, 2029, 2031, 2033,
      2035, 2037, 2039, 2041,
      2043, 2045, 2047, 2049,
      2051, 2053, 2055, 2057,
      2059, 2061, 2063, 2065,
      2067, 3052, 3054, 3056,
      3058, 3060, 3062, 3064,
      3066, 3068, 3070, 3072,
      3074, 3076, 3078, 3080,
      3082, 3786, 3789, 3792,
      3795, 3798, 3801, 3804,
      3807, 3810, 3813, 3816,
      3819, 3822, 3825, 3828,
      3831].getD j.val 0
  | .mbarWait j => [384, 1443, 1650, 1869,
      2081, 2092, 2103, 2144, 2186,
      2987].getD j.val 0
  | .fenceProxy j => [387, 1401, 2914,
      3774].getD j.val 0
  | .store j => [430, 447, 477, 494, 517, 534,
      557, 574, 597, 614, 3025, 3026,
      3027, 3028, 3029, 3030, 3031, 3032,
      3132, 3137, 3142, 3147, 3152, 3157,
      3162, 3167, 3172, 3177, 3182, 3187,
      3192, 3197, 3202, 3207, 3212, 3217,
      3222, 3227, 3232, 3237, 3242, 3247,
      3252, 3257, 3262, 3267, 3272, 3277,
      3282, 3287, 3292, 3297, 3302, 3307,
      3312, 3317, 3322, 3327, 3332, 3337,
      3342, 3347, 3352, 3357, 3362, 3367,
      3372, 3377, 3382, 3387, 3392, 3397,
      3402, 3407, 3412, 3417, 3422, 3427,
      3432, 3437, 3442, 3447, 3452, 3457,
      3462, 3467, 3472, 3477, 3482, 3487,
      3492, 3497, 3502, 3507, 3512, 3517,
      3522, 3527, 3532, 3537, 3542, 3547,
      3552, 3557, 3562, 3567, 3572,
      3577, 3582, 3587, 3592, 3597,
      3602, 3607, 3612, 3617, 3622,
      3627, 3632, 3637, 3642, 3647,
      3652, 3657, 3662, 3667, 3672,
      3677, 3682, 3687, 3692, 3697,
      3702, 3707, 3712, 3717, 3722,
      3727, 3732, 3737, 3742, 3747,
      3752, 3757, 3762, 3767].getD j.val 0
  | .trap j => [1454, 1456, 1660, 1662, 1880, 1882,
      2075, 2138, 2148, 2916, 2922, 2930, 2981,
      3095].getD j.val 0
  | .matrixLoad j => [2194, 2196, 2197, 2198,
      2205, 2207, 2208, 2213, 2219,
      2221, 2222, 2227, 2233,
      2235, 2236, 2241, 2247,
      2249, 2250, 2255, 2261,
      2263, 2264, 2269, 2275,
      2277, 2278, 2283, 2289,
      2291, 2292, 2297, 2309,
      2311, 2313, 2460, 2510,
      2520, 2570, 2620, 2670,
      2720, 2770, 2820].getD j.val 0
  | .warpMma j => [2200, 2201, 2202, 2203, 2209,
      2210, 2211, 2212, 2214, 2215,
      2216, 2217, 2223, 2224, 2225,
      2226, 2228, 2229, 2230, 2231,
      2237, 2238, 2239, 2240, 2242,
      2243, 2244, 2245, 2251, 2252,
      2253, 2254, 2256, 2257, 2258,
      2259, 2265, 2266, 2267, 2268,
      2270, 2271, 2272, 2273, 2279,
      2280, 2281, 2282, 2284, 2285,
      2286, 2287, 2293, 2294, 2295,
      2296, 2298, 2299, 2300, 2301,
      2302, 2303, 2304, 2305, 2379,
      2380, 2445, 2446, 2465, 2466,
      2483, 2484, 2515, 2516, 2517,
      2518, 2565, 2566, 2567, 2568,
      2615, 2616, 2617, 2618, 2665,
      2666, 2667, 2668, 2715, 2716,
      2717, 2718, 2765, 2766, 2767,
      2768, 2815, 2816, 2817, 2818,
      2865, 2866, 2867, 2868].getD j.val 0
  | .matrixMove j => [2375, 2376, 2377, 2378,
      2441, 2442, 2443, 2444, 2461,
      2462, 2463, 2464, 2479,
      2480, 2481, 2482].getD j.val 0
  | .matrixStore j => [2503, 2505, 2543,
      2564, 2593, 2614, 2643,
      2664, 2693, 2714, 2743,
      2764, 2793, 2814, 2843,
      2864, 2889, 2910].getD j.val 0
  | .bulkCommit j => [3083, 3832].getD j.val 0
  | .bulkWait j => [3093, 3833].getD j.val 0
  | .exit j => [3835].getD j.val 0
  | .matrixLoadMx j _ => [2194, 2196, 2197,
      2198, 2205, 2207, 2208, 2213,
      2219, 2221, 2222, 2227,
      2233, 2235, 2236, 2241,
      2247, 2249, 2250, 2255,
      2261, 2263, 2264, 2269,
      2275, 2277, 2278, 2283,
      2289, 2291, 2292, 2297,
      2309, 2311, 2313, 2460,
      2510, 2520, 2570, 2620,
      2670, 2720, 2770, 2820].getD j.val 0
  | .matrixStoreWr j _ => [2503, 2505, 2543,
      2564, 2593, 2614, 2643,
      2664, 2693, 2714, 2743,
      2764, 2793, 2814, 2843,
      2864, 2889, 2910].getD j.val 0
  | .loadEl1 j _ => [3020].getD j.val 0
  | .loadEl2 j _ _ => [3020].getD j.val 0
  | .loadEl3 j _ _ _ => [3020].getD j.val 0

private theorem cert_exhaustive : PTX.V5.Cert.checkSiteExhaustiveLinear
    PTX.Kernels.FlashKdaFwd.Decoded.kernel Exhaustive.sitePcs = true :=
  Exhaustive.siteExhaustive_ok

/-- The sub-step of a site: 1 at the second event of an `ldmatrix` or `stmatrix`, `k` at
element `k` of a vector load. -/
@[expose]
def Site.sub : Site → Nat
  | .matrixLoadMx _ _ | .matrixStoreWr _ _ => 1
  | .loadEl1 _ _ => 1
  | .loadEl2 _ _ _ => 2
  | .loadEl3 _ _ _ _ => 3
  | _ => 0

/-- The accumulator of a site: at a second event, the bytes of the first; at a later
element of a vector load, the values read before it. -/
@[expose]
def Site.acc : Site → List PTX.Value
  | .matrixLoadMx _ row | .matrixStoreWr _ row => PTX.V5.Step.rowVals row
  | .loadEl1 _ v0 => [v0]
  | .loadEl2 _ v0 v1 => [v0, v1]
  | .loadEl3 _ v0 v1 v2 => [v0, v1, v2]
  | _ => []

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

/-! # The register file of the thread machine

One site machine follows every thread of the kernel. Its state is a site (`Site`, generated from
the flow table) and a **register file** with three parts:

* `w`: one 64-bit word per integer register (the bits Core stores, zero-extended);
* `p`: one Boolean per predicate register;
* `x`: one value per *opaque* register (a slot; slots are rewritten with the library's
  `valueEx x l`). A register is opaque when its content derives from
  memory: what a load or a warp matrix instruction returned, and what floating-point
  instructions computed from that. The machine records such a value as it is and never judges
  it: the thread keeps its control flow and its addresses whatever the data are.

The kind of a register is static (`kind`, generated), so the value of a register at a state is
its kind applied to the file (`valueOf`), and the facts of a state are the registers live at its
site, each with that value. The transition functions (generated, `After/`) rewrite the file with
the arithmetic the local instructions perform, in the vocabulary of `Lemmas/Flow/Arith32.lean`,
so that the segment equations close by `rfl`. Nothing is derived here: no closed form, no
invariant. The machine follows every returned value, or says the thread is dead exactly when
Core faults, with one exception: at the 21 loads of the read-only offsets array it follows a
64-bit integer only and stops following (`next d e = some none`) on any other value
(`loadWord`; `Never.lean` states that this is the only case). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32

noncomputable section

/-- A state: the site and the register file. -/
structure D where
  site : Site
  /-- Integer registers of any width, by register id: the bits Core stores (zero-extended). -/
  w : Nat → BitVec 64
  /-- Predicate registers, by register id. -/
  p : Nat → Bool
  /-- Opaque registers, by register id: the value as an event returned it or as the data path
  computed it. -/
  x : Nat → Value

/-- A read of rewritten opaque slots (the library's `valueEx x l`: the slots of `l` rewritten). -/
theorem valueEx_apply (l : List (Nat × Value)) (x : Nat → Value) (r : Nat) :
    valueEx x l r = (l.lookup r).getD (x r) := rfl

/-- The value of register `r` at state `d`. -/
@[expose]
def valueOf (d : D) (r : Nat) : Value :=
  match kind r with
  | .pred => .pred (d.p r)
  | .word n => .bits n (d.w r)
  | .paramPtr i => .ptr 64 false (.param (paramName i)) 0
  | .gparamPtr i => .ptr 64 true (.param (paramName i)) 0
  | .opaque => d.x r

/-- An opaque register's value is its slot. -/
theorem valueOf_opaque {d : D} {r : Nat} (h : isOpaque r = true) : valueOf d r = d.x r := by
  simp only [valueOf, kind, h, Bool.cond_true]

/-- A register that is not opaque does not read the slots. -/
theorem valueOf_not_opaque {s s' : Site} {w : Nat → BitVec 64} {p : Nat → Bool}
    {x x' : Nat → Value} {r : Nat} (h : isOpaque r = false) :
    valueOf ⟨s, w, p, x⟩ r = valueOf ⟨s', w, p, x'⟩ r := by
  simp only [valueOf, kind, h, Bool.cond_false]
  have hk := plainKind_ne r
  cases hK : plainKind r <;> first | rfl | exact absurd hK hk

/-- **Slots written by an event or a run**: the values of the file with the slots of `E`
rewritten are the values of the file, rewritten at `E`, when `E` names opaque registers only (a
Boolean check on the literal register list). -/
theorem valueOf_ex {s : Site} {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
    {E : List (Nat × Value)} (hE : (E.map Prod.fst).all isOpaque = true) :
    valueOf ⟨s, w, p, valueEx x E⟩ = valueEx (valueOf ⟨s, w, p, x⟩) E := by
  funext r
  by_cases hr : r ∈ E.map Prod.fst
  · have ho : isOpaque r = true := List.all_eq_true.mp hE r hr
    obtain ⟨v, hv⟩ := lookup_of_mem_keys hr
    rw [valueOf_opaque ho]
    simp [valueEx, hv]
  · rw [valueEx_of_not_mem hr]
    cases ho : isOpaque r
    · exact valueOf_not_opaque ho
    · rw [valueOf_opaque ho, valueOf_opaque ho]
      exact valueEx_of_not_mem hr x

/-- `valueOf_ex` for the registers an event wrote with the values `vs`. -/
theorem valueOf_zip {s : Site} {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
    {ds : List Nat} {vs : List Value} (hds : ds.all isOpaque = true) :
    valueOf ⟨s, w, p, valueEx x (ds.zip vs)⟩ = valueEx (valueOf ⟨s, w, p, x⟩) (ds.zip vs) :=
  valueOf_ex (List.all_eq_true.mpr fun r hr => by
    obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp hr
    exact List.all_eq_true.mp hds a (List.of_mem_zip hm).1)

/-- The value a scalar load of `w` bits with extension `ext` writes for the bytes `bs`
(`loadedValue` of the instruction, by `rfl`). -/
abbrev ldVal (ext : MemExt) (w : Nat) (bs : List (Option Byte)) : Exec Value :=
  rebuild 3 bs >>= extendLoaded ext w

/-- The state after the row read of an `ldmatrix`: the second-event site `s` with the row (an
unknown byte faults the thread). -/
@[expose]
def ldRow (d : D) (bs : List (Option Byte)) (s : List (Option Byte) → Site) :
    Option (Option D) :=
  if bs.all Option.isSome then some (some ⟨s bs, d.w, d.p, d.x⟩) else none

/-- The state after the matrix event of an `stmatrix`: the second-event site `s` with the 16
bytes received (anything else faults the thread). -/
@[expose]
def stRecv (d : D) (recv : List (Option Byte)) (s : List (Option Byte) → Site) :
    Option (Option D) :=
  if recv.length = 16 ∧ recv.all Option.isSome then some (some ⟨s recv, d.w, d.p, d.x⟩) else none

theorem ldRow_ne (d : D) (bs : List (Option Byte)) (s : List (Option Byte) → Site) :
    ldRow d bs s ≠ some none := by
  unfold ldRow; split_ifs <;> simp

theorem stRecv_ne (d : D) (recv : List (Option Byte)) (s : List (Option Byte) → Site) :
    stRecv d recv s ≠ some none := by
  unfold stRecv; split_ifs <;> simp

/-- The facts of the file of `d` at program counter `pc`: the registers live there, valued by
the file. -/
abbrev factsAt (pc : Nat) (d : D) : List (Nat × Value) :=
  (Ref.live pc).map fun r => (r, valueOf d r)

/-- The facts of a state: those of its file at its site. -/
abbrev facts (d : D) : List (Nat × Value) := factsAt d.site.pc d

-- A special register's word, as `mov.u32` reads it.
export PTX.PCC.Arith32 (sreg)

/-- The bits of the scalar parameter `i` (0 when the launch does not pass it). -/
@[expose]
def paramBits (L : Launch) (i : Nat) : BitVec 64 := (L.params (paramName i)).getD 0

/-- The 32-bit field at byte 128 of the by-value parameter object `i`, as `ld.param.b32 r,
[obj + 128]` reads it through the object's address (the objects 0 and 10 hold there the scale of
their tensor map's first coordinate). -/
@[expose]
def objField (L : Launch) (i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (V5.Core.paramNat L (paramName i) 128 (32 / 8))

/-- **The launch facts the thread machine needs**: the launch passes the scalar parameters the
code loads (11: the output pointer, 12: the number of tokens, 13: the number of heads, 15: the
offsets pointer, 16: the number of tiles), and declares the by-value parameter objects 0 and 10
with the four bytes at offset 128 inside them, 4-byte aligned, and supplied. Nothing is needed
for the special registers, for the addresses of the parameter objects, or for the operands of the
events. `Start.lean` proves these facts from the specification's precondition. -/
structure Launched (L : Launch) : Prop where
  param : ∀ i ∈ [11, 12, 13, 15, 16], ∃ x, L.params (paramName i) = some x
  obj : ∀ i ∈ [0, 10], ∃ decl base, L.paramObjects (paramName i) = some (decl, base) ∧
    128 + 32 / 8 ≤ decl.bytes ∧ decl.alignment % (32 / 8) = 0
  bytes : ∀ i ∈ [0, 10], V5.Core.ParamSupplied L (paramName i) 128 (32 / 8)

theorem Launched.p {L : Launch} (h : Launched L) {i : Nat} (hi : i ∈ [11, 12, 13, 15, 16]) :
    L.params (paramName i) = some (paramBits L i) := by
  obtain ⟨x, hx⟩ := h.param i hi
  rw [paramBits, hx]; rfl

theorem Launched.p11 {L : Launch} (h : Launched L) :
    L.params (paramName 11) = some (paramBits L 11) := h.p (by decide)
theorem Launched.p12 {L : Launch} (h : Launched L) :
    L.params (paramName 12) = some (paramBits L 12) := h.p (by decide)
theorem Launched.p13 {L : Launch} (h : Launched L) :
    L.params (paramName 13) = some (paramBits L 13) := h.p (by decide)
theorem Launched.p15 {L : Launch} (h : Launched L) :
    L.params (paramName 15) = some (paramBits L 15) := h.p (by decide)
theorem Launched.p16 {L : Launch} (h : Launched L) :
    L.params (paramName 16) = some (paramBits L 16) := h.p (by decide)

/-- `C.sub d' = 0` or `C.acc d' = []` for a successor that is a literal state or a decision
tree of literal states. -/
macro "sub0" : tactic => `(tactic| first | rfl | ((repeat' split) <;> rfl))

/-- The last piece of a path: evaluated code up to the successor's site (`Local.site`). -/
macro "lsite" : tactic =>
  `(tactic| exact PTX.Kernels.FlashKdaFwd.Proof.Thread.Local.site (by lseg) (by sub0) (by sub0)
    trivial)

/-- `th_trap`: the state at a `brkpt` (decoded as `trap`): no event that continues fires. -/
macro "th_trap" : tactic => `(tactic| ev_trap)

/-- `th_load64 k hl [lemmas]`: one of the 21 loads of the offsets array, whose transition is
`loadWord e k` (`k x` the state after the code that follows the load, for the loaded 64-bit
integer `x`); `hl x` proves the outcome of that code. -/
syntax "th_load64 " term:max term:max " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| th_load64 $k $hl [$ls,*]) => `(tactic| (
      refine PTX.PCC.Code.StepAt.of ?site ?_
      case site => site_event (trivial)
      refine' (PTX.Kernels.FlashKdaFwd.Proof.Thread.step_load_o
        (nv := fun v => PTX.Kernels.FlashKdaFwd.Proof.Thread.onWord64 v $k)
        ?hc ?hk ?hnc ?he ?hregs ?hr ?hok ?herr ?hs ?ha ?hl)
      case hc => code_lookup
      case hk => rfl
      case hnc => rfl
      case he => rfl
      case hregs => rfl
      case hs => rfl
      case ha => rfl
      case hr => fact_free
      case hok =>
        intro x bs v hv
        site_norm
        simp only [$ls,*]
        exact PTX.Kernels.FlashKdaFwd.Proof.Thread.loadWord_rd hv
      case herr =>
        intro x bs f hv
        site_norm
        simp only [$ls,*]
        exact PTX.Kernels.FlashKdaFwd.Proof.Thread.loadWord_err hv
      case hl =>
        intro v
        site_norm
        exact PTX.Kernels.FlashKdaFwd.Proof.Thread.Local.onWord64 $hl))

/-- The 21 load sites of the offsets array. -/
@[expose]
def offsetLoads : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

/-! # How the kernel's assumptions read the arithmetic on generic shared pointers

The kernel addresses its FP32 state buffer through generic pointers: `cvta.shared.u64` makes a
generic pointer of the shared window's base (four instructions), `add.s64` moves it by a word
or a constant, and the swizzle `shr.u64 x, p, 3`, `and.b64 y, x, 16`, `xor.b64 q, y, p` (266
triples, read by the assumption `sharedBits`) gives the pointer a generic `ld.b32` or `st.b32`
uses. A pointer register is an opaque slot of the thread machine, and each of these
instructions has an outcome function on any values of its sources,
as in `Rules.lean`:

| form | outcome on the values of the sources | rule lemma |
| --- | --- | --- |
| `cvta.shared.u64 d, a` | `cvtaSharedE L g [va]` | `rule_cvtaShared` |
| `add.s64 d, a, k` | `add64KE k [va]` | `rule_add64K` |
| `add.s64 d, a, b` | `add64E [va, vb]` | `rule_add64` |
| `shr.u64 d, a, 3` | `swShrE [va]` | `rule_swShr` |
| `and.b64 d, a, k` | `and64E k [va]` | `rule_and64` |
| `xor.b64 d, m, a` | `swXorE [vm, va]` | `rule_swXor` |

An outcome is a fault exactly where the instruction faults, and then the thread is dead: a
pointer moved out of `[0, 2^32)` (`offsetPointer`), a `cvta.shared.u64` of a thread that is not
launched or of an address of `2^32` or more, an integer read of a pointer that `sharedBits`
does not select. The second part of the file evaluates the outcomes on a generic pointer into
the thread's own shared window (`…_ptr`, `swizzle_eval`), which is what the layers above
compute addresses with. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules
open PTX PTX.Proof PTX.PCC PTX.Assumption PTX.Kernels.FlashKdaFwd

noncomputable section

variable {L : Launch} {g : Nat}

/-- The local step of an operation that only `sharedBits` may select: its rule where it
applies, the Core rule otherwise. -/
theorem exec_at_shared {t : TState} {op : Op}
    (h1 : Assumptions.idealArith.localRule L g t op = none)
    (h2 : Assumptions.approx.localRule L g t op = none)
    (h3 : Assumptions.narrow.localRule L g t op = none) :
    execLocalA Assumptions.all L g t op =
      match Assumptions.sharedBitsRule t op with
      | some r => r
      | none => execLocal L g t op := by
  rw [noSegments.exec]
  have hI : inert.findSome? (fun a => a.localRule L g t op) = none :=
    List.findSome?_eq_none_iff.mpr fun a ha => inert_none a ha L g t op
  have h4 : Assumptions.sharedBits.localRule L g t op = Assumptions.sharedBitsRule t op := rfl
  simp only [execLocalRule, all_eq, List.findSome?_cons, h1, h2, h3, h4, hI]
  cases Assumptions.sharedBitsRule t op <;> rfl

/-- A value is a generic pointer into a shared window, or it is not. -/
theorem genShared_cases (v : Value) :
    (∃ o c off, v = .ptr 64 true (.shared o c) off) ∨
      ∀ o c off, v ≠ .ptr 64 true (.shared o c) off := by
  by_cases h : ∃ o c off, v = .ptr 64 true (.shared o c) off
  · exact .inl h
  · exact .inr fun o c off e => h ⟨o, c, off, e⟩

/-! ### `and.b64 d, a, k` -/

/-- `and.b64 d, a, k`. -/
@[expose]
def and64Op (k : Int) (d : Nat) (s : List Nat) : Op :=
  .int ⟨.and, .int .b 64, false, [some d], [.reg (s.getD 0 0), .imm k]⟩

/-- The outcome of `and.b64 d, a, k` on the value of `a`: the bit pattern masked; a pointer and
a value without a bit pattern fault. -/
@[expose]
def and64V (k : Int) (va : Value) : Exec Value :=
  (readBitsOf 64 va).map fun (x : BitVec 64) => .bits 64 (x &&& truncBits 64 (BitVec.ofInt 64 k))

@[expose]
def and64E (k : Int) : List Value → Exec Value
  | [va] => and64V k va
  | _ => .error .typeMismatch

theorem rule_and64 {k : Int} {d a : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc →
      ScalarStep.Writes Assumptions.all L g s (and64Op k d [a]) d [a] (and64E k) := by
  intro t _ W hW
  have ha := hW a (by simp)
  show execLocalA Assumptions.all L g t
      (.int ⟨.and, .int .b 64, false, [some d], [.reg a, .imm k]⟩) = _
  rw [exec_core (all_none rfl rfl rfl rfl), execLocal_int (by rfl)]
  simp only [execInt, DType.width, readBits_reg_bitsOf ha, and64E, and64V, List.map_cons,
    List.map_nil]
  rcases readBitsOf 64 (W a) with e | x
  · rfl
  · simp [readBits, bind, Except.bind, pure, Except.pure, Except.map]

/-! ### `shr.u64 d, a, 3` -/

/-- `shr.u64 d, a, 3`. -/
@[expose]
def swShrOp (d : Nat) (s : List Nat) : Op :=
  .int ⟨.shr, .int .u 64, false, [some d], [.reg (s.getD 0 0), .imm 3]⟩

/-- The Core rule of `shr.u64 d, a, 3` on the value of `a` (an integer read: a pointer
faults). -/
@[expose]
def coreShr3 (va : Value) : Exec Value :=
  (readBitsOf 64 va).map fun (x : BitVec 64) => .bits 64
    (if 64 ≤ (truncBits 32 (BitVec.ofInt 64 3)).toNat then 0
      else x >>> (truncBits 32 (BitVec.ofInt 64 3)).toNat)

/-- The outcome of `shr.u64 d, a, 3` on the value of `a`: `sharedBits` reads a generic shared
pointer as its offset, shifted; every other value goes to the Core rule. -/
@[expose]
def swShrV (va : Value) : Exec Value :=
  match va with
  | .ptr 64 true (.shared _ _) off => .ok (.bits 64 (off >>> 3))
  | v => coreShr3 v

@[expose]
def swShrE : List Value → Exec Value
  | [va] => swShrV va
  | _ => .error .typeMismatch

theorem swShrV_other {v : Value} (hn : ∀ o c off, v ≠ .ptr 64 true (.shared o c) off) :
    swShrV v = coreShr3 v := by
  unfold swShrV
  split
  · exact absurd rfl (hn _ _ _)
  · rfl

theorem execInt_shr3 {t : TState} {d a : Nat} {v : Value} (h : t.regs a = some v) :
    execInt L g t ⟨.shr, .int .u 64, false, [some d], [.reg a, .imm 3]⟩ =
      (coreShr3 v).map fun x => PTX.next (setReg t d x) := by
  simp only [execInt, DType.width, DType.kind?, readBits_reg_bitsOf h, coreShr3]
  rcases readBitsOf 64 v with e | x
  · rfl
  · simp [readBits, bind, Except.bind, pure, Except.pure, Except.map]

theorem rule_swShr {d a : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc →
      ScalarStep.Writes Assumptions.all L g s (swShrOp d [a]) d [a] swShrE := by
  intro t _ W hW
  have ha := hW a (by simp)
  show execLocalA Assumptions.all L g t
      (.int ⟨.shr, .int .u 64, false, [some d], [.reg a, .imm 3]⟩) = (swShrV (W a)).map _
  rw [exec_at_shared rfl rfl rfl]
  rcases genShared_cases (W a) with ⟨o, c, off, hv⟩ | hn
  · rw [hv] at ha ⊢
    simp [Assumptions.sharedBitsRule, Assumptions.swizzleShift, ha, swShrV, Except.map, pure,
      Except.pure]
  · have hr : Assumptions.sharedBitsRule t
        (.int ⟨.shr, .int .u 64, false, [some d], [.reg a, .imm 3]⟩) = none := by
      simp only [Assumptions.sharedBitsRule, Assumptions.swizzleShift, ha]
      split
      · rename_i h
        exact absurd (Option.some.inj h) (hn _ _ _)
      · rfl
    rw [hr, swShrV_other hn, execLocal_int (by rfl)]
    exact execInt_shr3 ha

/-! ### `xor.b64 d, m, a` -/

/-- `xor.b64 d, m, a`. -/
@[expose]
def swXorOp (d : Nat) (s : List Nat) : Op :=
  .int ⟨.xor, .int .b 64, false, [some d], [.reg (s.getD 0 0), .reg (s.getD 1 0)]⟩

/-- The Core rule of `xor.b64` on the values of its sources (integer reads). -/
@[expose]
def coreXor (vm va : Value) : Exec Value := do
  let x ← readBitsOf 64 vm
  let y ← readBitsOf 64 va
  pure (.bits 64 (x ^^^ y))

/-- The outcome of `xor.b64 d, m, a`: `sharedBits` flips the bits `0` or `16` of the offset of
a generic shared pointer `a`; everything else goes to the Core rule (where a pointer faults). -/
@[expose]
def swXorV (vm va : Value) : Exec Value :=
  match vm, va with
  | .bits 64 bits, .ptr 64 true (.shared o c) off =>
    if bits = 0 ∨ bits = 16 then .ok (.ptr 64 true (.shared o c) (off ^^^ bits))
    else coreXor vm va
  | _, _ => coreXor vm va

@[expose]
def swXorE : List Value → Exec Value
  | [vm, va] => swXorV vm va
  | _ => .error .typeMismatch

theorem execInt_xor64 {t : TState} {d m a : Nat} {vm va : Value} (hm : t.regs m = some vm)
    (ha : t.regs a = some va) :
    execInt L g t ⟨.xor, .int .b 64, false, [some d], [.reg m, .reg a]⟩ =
      (coreXor vm va).map fun x => PTX.next (setReg t d x) := by
  simp only [execInt, DType.width, readBits_reg_bitsOf hm, readBits_reg_bitsOf ha, coreXor]
  rcases readBitsOf 64 vm with e | x
  · rfl
  rcases readBitsOf 64 va with e | y
  · rfl
  · simp [bind, Except.bind, pure, Except.pure, Except.map]

theorem rule_swXor {d m a : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc →
      ScalarStep.Writes Assumptions.all L g s (swXorOp d [m, a]) d [m, a] swXorE := by
  intro t _ W hW
  have hm := hW m (by simp)
  have ha := hW a (by simp)
  show execLocalA Assumptions.all L g t
      (.int ⟨.xor, .int .b 64, false, [some d], [.reg m, .reg a]⟩) = (swXorV (W m) (W a)).map _
  rw [exec_at_shared rfl rfl rfl]
  have hcore : execLocal L g t (.int ⟨.xor, .int .b 64, false, [some d], [.reg m, .reg a]⟩) =
      (coreXor (W m) (W a)).map fun x => PTX.next (setReg t d x) := by
    rw [execLocal_int (by rfl)]
    exact execInt_xor64 hm ha
  by_cases h : ∃ bits o c off, W m = .bits 64 bits ∧ W a = .ptr 64 true (.shared o c) off
  · obtain ⟨bits, o, c, off, h1, h2⟩ := h
    rw [h1] at hm
    rw [h2] at ha
    rw [h1, h2] at hcore ⊢
    by_cases hb : bits = 0 ∨ bits = 16
    · have e : (bits = 0 ∨ bits = 16) = True := eq_true hb
      simp only [Assumptions.sharedBitsRule, Assumptions.swizzleShift, Assumptions.swizzleXor, hm,
        ha, swXorV, e, ite_true, Except.map, pure, Except.pure]
    · have e : (bits = 0 ∨ bits = 16) = False := eq_false hb
      have hr : Assumptions.sharedBitsRule t
          (.int ⟨.xor, .int .b 64, false, [some d], [.reg m, .reg a]⟩) = none := by
        simp only [Assumptions.sharedBitsRule, Assumptions.swizzleShift, Assumptions.swizzleXor,
          hm, ha, e, ite_false]
      have hv : swXorV (.bits 64 bits) (.ptr 64 true (.shared o c) off) =
          coreXor (.bits 64 bits) (.ptr 64 true (.shared o c) off) := by
        simp only [swXorV, e, ite_false]
      rw [hr, hv, hcore]
  · have hr : Assumptions.sharedBitsRule t
        (.int ⟨.xor, .int .b 64, false, [some d], [.reg m, .reg a]⟩) = none := by
      simp only [Assumptions.sharedBitsRule, Assumptions.swizzleShift, Assumptions.swizzleXor,
        hm, ha]
      split
      · rename_i h1 h2
        exact absurd ⟨_, _, _, _, Option.some.inj h1, Option.some.inj h2⟩ h
      · rfl
    have hv : swXorV (W m) (W a) = coreXor (W m) (W a) := by
      unfold swXorV
      split
      · exact absurd ⟨_, _, _, _, by assumption, by assumption⟩ h
      · rfl
    rw [hr, hv, hcore]

/-! ### `add.s64 d, a, b` and `add.s64 d, a, k` -/

/-- The outcome of a 64-bit `add` on the values of its operands (Core's rule: no assumption
selects it): a pointer into a shared window, the local frame or the constant space moves by the
other operand's word and stays within `[0, 2^32)`, else the thread faults (`offsetPointer`);
two words add; every other pointer and a value without a bit pattern fault. -/
@[expose]
def add64V (va vb : Value) : Exec Value :=
  match va, vb with
  | .ptr _ _ (.shared ..) _, .bits _ _ | .ptr _ _ (.local _) _, .bits _ _
  | .ptr _ _ .const _, .bits _ _ =>
    readBitsOf 64 vb >>= fun delta => offsetPointer 64 va (toSigned 64 delta)
  | .bits _ _, .ptr _ _ (.shared ..) _ | .bits _ _, .ptr _ _ (.local _) _
  | .bits _ _, .ptr _ _ .const _ =>
    readBitsOf 64 va >>= fun delta => offsetPointer 64 vb (toSigned 64 delta)
  | _, _ => do
    let x ← readBitsOf 64 va
    let y ← readBitsOf 64 vb
    pure (.bits 64 (truncBits 64 (x + y)))

theorem execInt_add64 {t : TState} {d a b : Nat} {va vb : Value} (ha : t.regs a = some va)
    (hb : t.regs b = some vb) :
    execInt L g t ⟨.add, .int .s 64, false, [some d], [.reg a, .reg b]⟩ =
      (add64V va vb).map fun x => PTX.next (setReg t d x) := by
  have h1 : ∀ va vb : Value,
      (readBitsOf 64 vb >>= fun delta => offsetPointer 64 va (toSigned 64 delta) >>= fun v =>
        (pure (PTX.next (setReg t d v)) : Exec TState)) =
      (readBitsOf 64 vb >>= fun delta => offsetPointer 64 va (toSigned 64 delta)).map
        fun x => PTX.next (setReg t d x) := by
    intro va vb
    rcases readBitsOf 64 vb with e | y
    · rfl
    · show (offsetPointer 64 va (toSigned 64 y) >>= _) = Except.map _ (offsetPointer 64 va _)
      rcases offsetPointer 64 va (toSigned 64 y) with e | v <;> rfl
  have h3 : ∀ va vb : Value,
      (readBitsOf 64 va >>= fun x => readBitsOf 64 vb >>= fun y =>
        (pure (PTX.next (setReg t d (.bits 64 (truncBits 64 (x + y))))) : Exec TState)) =
      (readBitsOf 64 va >>= fun x => readBitsOf 64 vb >>= fun y =>
        (pure (.bits 64 (truncBits 64 (x + y))) : Exec Value)).map
        fun x => PTX.next (setReg t d x) := by
    intro va vb
    rcases readBitsOf 64 va with e | x
    · rfl
    · show (readBitsOf 64 vb >>= _) = Except.map _ (readBitsOf 64 vb >>= _)
      rcases readBitsOf 64 vb with e | y <;> rfl
  simp only [execInt, DType.width, readValue, readReg, ha, hb, readBits_reg_bitsOf ha,
    readBits_reg_bitsOf hb, add64V]
  cases va <;> cases vb <;> (try cases ‹PtrTarget›) <;> (try cases ‹PtrTarget›) <;>
    (simp only [pure_bind]; first | exact h1 _ _ | exact h3 _ _)

set_option linter.unusedTactic false in
theorem execInt_add64K {t : TState} {d a : Nat} {k : Int} {va : Value}
    (ha : t.regs a = some va) :
    execInt L g t ⟨.add, .int .s 64, false, [some d], [.reg a, .imm k]⟩ =
      (add64V va (.bits 64 (BitVec.ofInt 64 k))).map fun x => PTX.next (setReg t d x) := by
  have hi : readBits L g t 64 (.imm k) = .ok (truncBits 64 (BitVec.ofInt 64 k)) := rfl
  simp only [execInt, DType.width, readValue, readReg, ha, readBits_reg_bitsOf ha, hi, add64V]
  cases va <;> (try cases ‹PtrTarget›) <;> simp only [pure_bind] <;>
    first
    | rfl
    | (simp only [bind, Except.bind, pure, Except.pure, readBitsOf]
       generalize offsetPointer 64 _ _ = E
       rcases E with e | v <;> rfl)
    | (simp only [bind, Except.bind, pure, Except.pure]
       generalize readBitsOf 64 _ = E
       rcases E with e | x <;> rfl)

/-- `add.s64 d, a, b`. -/
@[expose]
def add64Op (d : Nat) (s : List Nat) : Op :=
  .int ⟨.add, .int .s 64, false, [some d], [.reg (s.getD 0 0), .reg (s.getD 1 0)]⟩

@[expose]
def add64E : List Value → Exec Value
  | [va, vb] => add64V va vb
  | _ => .error .typeMismatch

theorem rule_add64 {d a b : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc →
      ScalarStep.Writes Assumptions.all L g s (add64Op d [a, b]) d [a, b] add64E := by
  intro t _ W hW
  show execLocalA Assumptions.all L g t
      (.int ⟨.add, .int .s 64, false, [some d], [.reg a, .reg b]⟩) = (add64V (W a) (W b)).map _
  rw [exec_core (all_none rfl rfl rfl rfl), execLocal_int (by rfl)]
  exact execInt_add64 (hW a (by simp)) (hW b (by simp))

/-- `add.s64 d, a, k`. -/
@[expose]
def add64KOp (k : Int) (d : Nat) (s : List Nat) : Op :=
  .int ⟨.add, .int .s 64, false, [some d], [.reg (s.getD 0 0), .imm k]⟩

@[expose]
def add64KE (k : Int) : List Value → Exec Value
  | [va] => add64V va (.bits 64 (BitVec.ofInt 64 k))
  | _ => .error .typeMismatch

theorem rule_add64K {k : Int} {d a : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc →
      ScalarStep.Writes Assumptions.all L g s (add64KOp k d [a]) d [a] (add64KE k) := by
  intro t _ W hW
  show execLocalA Assumptions.all L g t
      (.int ⟨.add, .int .s 64, false, [some d], [.reg a, .imm k]⟩) = _
  rw [exec_core (all_none rfl rfl rfl rfl), execLocal_int (by rfl)]
  exact execInt_add64K (hW a (by simp))

/-! ### `cvta.shared.u64 d, a` -/

/-- `cvta.shared.u64 d, a`. -/
@[expose]
def cvtaSharedOp (d : Nat) (s : List Nat) : Op :=
  .addr (.cvta false (.shared .cta) 64 d (.reg (s.getD 0 0)))

/-- A state whose registers all hold `v`: Core's shared-address rule reads its operand's value
only, so it is stated on this state. -/
@[expose]
def regsAll (v : Value) : TState := { regs := fun _ => some v }

/-- The outcome of `cvta.shared.u64 d, a` on the value of `a`, for thread `g` of launch `L`: the
generic pointer to the shared address the value names in the thread's own window
(`readSharedAddress`: the thread is launched, its CTA is in the grid, the address is below
`2^32`), else the fault. -/
@[expose]
def cvtaSharedV (L : Launch) (g : Nat) (v : Value) : Exec Value :=
  (readSharedAddress L g (regsAll v) 64 false false (.reg 0)).map fun loc =>
    .ptr 64 true (.shared (g / L.block) loc.cta) (BitVec.ofNat 64 loc.addr)

@[expose]
def cvtaSharedE (L : Launch) (g : Nat) : List Value → Exec Value
  | [va] => cvtaSharedV L g va
  | _ => .error .typeMismatch

theorem rule_cvtaShared {d a : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc →
      ScalarStep.Writes Assumptions.all L g s (cvtaSharedOp d [a]) d [a] (cvtaSharedE L g) := by
  intro t _ W hW
  have ha := hW a (by simp)
  show execLocalA Assumptions.all L g t (.addr (.cvta false (.shared .cta) 64 d (.reg a))) =
    (cvtaSharedV L g (W a)).map _
  rw [exec_core (all_none rfl rfl rfl rfl), execLocal_cvta (by rfl), execCvta_shared]
  have h : readSharedAddress L g t 64 false false (.reg a) =
      readSharedAddress L g (regsAll (W a)) 64 false false (.reg 0) := by
    simp only [readSharedAddress, readValue, readReg, ha, regsAll]
  show (readSharedAddress L g t 64 false false (.reg a) >>= fun loc =>
      (pure (PTX.next (setReg t d (.ptr 64 true (.shared (g / L.block) loc.cta)
        (BitVec.ofNat 64 loc.addr)))) : Exec TState)) = _
  rw [h, cvtaSharedV]
  rcases readSharedAddress L g (regsAll (W a)) 64 false false (.reg 0) with e | loc <;> rfl

/-! ### The outcomes on a generic pointer into the thread's own shared window

What the layers above compute addresses with. Every lemma is about the outcome functions only:
the rule lemmas above hold at every program counter (the rule of `sharedBits` selects by form,
not by site), so no site condition is needed here. -/

/-- A 64-bit word is its own 64-bit truncation. -/
theorem truncBits_64 (y : BitVec 64) : truncBits 64 y = y := by
  simp [truncBits, Nat.mod_eq_of_lt y.isLt]

theorem and16_nat (n : Nat) : n &&& 16 = 0 ∨ n &&& 16 = 16 := by
  have h16 : ∀ i, Nat.testBit 16 i = decide (4 = i) := fun i => by
    rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_two_pow]
  cases hb : n.testBit 4
  · left
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : 4 = i
    · subst hi; simp [Nat.testBit_and, hb]
    · simp [Nat.testBit_and, h16, hi]
  · right
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : 4 = i
    · subst hi; simp [Nat.testBit_and, hb, h16]
    · simp [Nat.testBit_and, h16, hi]

/-- The swizzle mask is 0 or 16. -/
theorem and16_cases (y : BitVec 64) : y &&& 16#64 = 0#64 ∨ y &&& 16#64 = 16#64 := by
  have h : (y &&& 16#64).toNat = y.toNat &&& 16 := BitVec.toNat_and y 16#64
  rcases and16_nat y.toNat with h0 | h0
  · left; apply BitVec.eq_of_toNat_eq; rw [h, h0]; rfl
  · right; apply BitVec.eq_of_toNat_eq; rw [h, h0]; rfl

/-- **`cvta.shared.u64` of a word, for a launched thread**: the generic pointer to that address
of the thread's own shared window. -/
theorem cvtaSharedV_bits {w : Nat} {x : BitVec 64} (hg : g < L.threads)
    (hc : g / L.block < L.grid) (hx : (truncBits 64 x).toNat < 2 ^ 32) :
    cvtaSharedV L g (.bits w x) =
      .ok (.ptr 64 true (.shared (g / L.block) (g / L.block))
        (BitVec.ofNat 64 (truncBits 64 x).toNat)) := by
  have hx' : (truncBits 64 x).toNat < 4294967296 := hx
  simp [cvtaSharedV, readSharedAddress, readValue, readReg, regsAll, hg, hc, hx', bind,
    Except.bind, pure, Except.pure, Except.map]

/-- **The dead side of `cvta.shared.u64`**: a thread that is not launched, or whose CTA is
outside the grid, faults. -/
theorem cvtaSharedV_dead {w : Nat} {x : BitVec 64} (h : ¬ (g < L.threads ∧ g / L.block < L.grid)) :
    cvtaSharedV L g (.bits w x) = .error .badValue := by
  simp [cvtaSharedV, readSharedAddress, readValue, readReg, regsAll, h, bind, Except.bind,
    pure, Except.pure, Except.map, throw, throwThe, MonadExceptOf.throw]

/-- **A generic shared pointer plus a word**, under the two range conditions: the pointer moved
by the word (read as a signed 64-bit number). For `add.s64 d, a, k` the word is
`BitVec.ofInt 64 k`. -/
theorem add64V_ptr {o c : Nat} {off delta : BitVec 64} {w : Nat} (h0 : off.toNat < 2 ^ 32)
    (h1 : 0 ≤ (off.toNat : Int) + toSigned 64 (truncBits 64 delta))
    (h2 : (off.toNat : Int) + toSigned 64 (truncBits 64 delta) < 2 ^ 32) :
    add64V (.ptr 64 true (.shared o c) off) (.bits w delta) =
      .ok (.ptr 64 true (.shared o c)
        (BitVec.ofInt 64 ((off.toNat : Int) + toSigned 64 (truncBits 64 delta)))) := by
  have eN : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  have eZ : (2 : Int) ^ 32 = 4294967296 := by norm_num
  rw [eN] at h0
  rw [eZ] at h2
  simp [add64V, readBitsOf, offsetPointer, h0, h1, h2, bind, Except.bind, pure, Except.pure]

/-- **The dead side of a pointer addition**: outside the range conditions the thread faults. -/
theorem add64V_ptr_dead {o c : Nat} {off delta : BitVec 64} {w : Nat}
    (h : ¬ (off.toNat < 2 ^ 32 ∧ 0 ≤ (off.toNat : Int) + toSigned 64 (truncBits 64 delta) ∧
      (off.toNat : Int) + toSigned 64 (truncBits 64 delta) < 2 ^ 32)) :
    add64V (.ptr 64 true (.shared o c) off) (.bits w delta) = .error .noRule := by
  have eN : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  have eZ : (2 : Int) ^ 32 = 4294967296 := by norm_num
  rw [eN, eZ] at h
  simp only [add64V, readBitsOf, offsetPointer, bind, Except.bind, pure, Except.pure, throw,
    throwThe, MonadExceptOf.throw]
  simp
  exact fun a b => not_lt.mp fun hc => h ⟨a, b, hc⟩

/-- **The whole swizzle** `shr.u64 x, p, 3; and.b64 y, x, 16; xor.b64 q, y, p` on a generic
shared pointer `p` of offset `off`: the three outcomes are values, and `q` is the pointer with
offset `off ^^^ ((off >>> 3) &&& 16)`. No side condition: the mask is always 0 or 16. -/
theorem swizzle_eval (o c : Nat) (off : BitVec 64) :
    swShrV (.ptr 64 true (.shared o c) off) = .ok (.bits 64 (off >>> 3)) ∧
    and64V 16 (.bits 64 (off >>> 3)) = .ok (.bits 64 ((off >>> 3) &&& 16#64)) ∧
    swXorV (.bits 64 ((off >>> 3) &&& 16#64)) (.ptr 64 true (.shared o c) off) =
      .ok (.ptr 64 true (.shared o c) (off ^^^ ((off >>> 3) &&& 16#64))) := by
  refine ⟨rfl, ?_, ?_⟩
  · have e : truncBits 64 (BitVec.ofInt 64 16) = 16#64 := by decide
    simp only [and64V, readBitsOf, Except.map, truncBits_64, e]
  · have e : ((off >>> 3) &&& 16#64 = 0 ∨ (off >>> 3) &&& 16#64 = 16) = True :=
      eq_true (and16_cases _)
    simp only [swXorV, e, ite_true]

/-- **The dead side of the swizzle**: the shift and the `xor` of a pointer that is no generic
shared pointer are integer reads of a pointer, which fault (`noRule`). -/
theorem swShrV_ptr_dead {w : Nat} {gen : Bool} {sp : PtrTarget} {off : BitVec 64}
    (hn : ∀ o c off', Value.ptr w gen sp off ≠ .ptr 64 true (.shared o c) off') :
    swShrV (.ptr w gen sp off) = .error .noRule := by
  rw [swShrV_other hn]
  rfl

/-! ### The shift in the form of a run declaration

`Tools/out_gen.py` writes a form whose last source is a constant as `.fn (op k d [srcs]) d
[srcs] (f k)`; the shift's constant is always 3 and is part of `swShrOp`, so these names take
and ignore it. A declaration whose `shr.u64` has another constant fails at the instruction
check of its piece. -/

abbrev swShrOpK (_k : Int) (d : Nat) (s : List Nat) : Op := swShrOp d s

abbrev swShrEK (_k : Int) : List Value → Exec Value := swShrE

theorem rule_swShrK {k : Int} {d a : Nat} (pc : Nat) :
    ∀ s : TState, s.pc = pc →
      ScalarStep.Writes Assumptions.all L g s (swShrOpK k d [a]) d [a] (swShrEK k) :=
  rule_swShr pc

/-! ### `cvta.shared.u64` as a piece of its own

The conversion uses a launch-dependent outcome to turn a shared address into a pointer.
Its code certificate proves the single local step on the supplied register. -/

/-- An unguarded instruction writes its evaluated result or ends in a fault. -/
theorem fn_piece {K : Kernel} {A : List Assumption} {pc d : Nat} {srcs : List Nat} {op : Op}
    {f : List Value → Exec Value} (hcode : K.code[pc]? = some ⟨none, op⟩)
    (hloc : op.isLocal = true)
    (hR : ∀ s : TState, s.pc = pc → ScalarStep.Writes A L g s op d srcs f)
    (V : Nat → Value) :
    SegD K A L g 1 pc (factsFrom srcs V) (pc + 1)
      [(d, okVal (.bits 32 0) (f (srcs.map V)))] (∃ v, f (srcs.map V) = .ok v) := by
  intro t h
  have he := hR t h.1 V fun r hr => holds_mem h.2.2.2.2 (mem_factsFrom hr)
  have hc : K.code[t.pc]? = some ⟨none, op⟩ := by rw [h.1]; exact hcode
  refine ⟨fun ⟨v, hv⟩ => ?_, fun hn => ?_⟩
  · rw [hv] at he
    refine ⟨PTX.next (setReg t d v), ?_, ?_, h.2.1, h.2.2.1, h.2.2.2.1, ?_, trivial⟩
    · simp only [run, V5.Core.run, V5.Core.tauStep, tau_of_ok hc hloc h.2.2.2.1 he]
      rfl
    · simp [PTX.next, setReg, h.1]
    · simp [PTX.next, setReg, hv, okVal]
  · cases hE : f (srcs.map V) with
    | ok v => exact absurd ⟨v, hE⟩ hn
    | error e =>
      rw [hE] at he
      exact dead_of_error hc hloc h.2.2.2.1 he

/-- The value `cvta.shared.u64` writes, from the values `V` (its fallback is never read: the
piece continues under `cvtaCond` only). -/
abbrev cvtaVal (L : Launch) (g : Nat) (V : Nat → Value) (a : Nat) : Value :=
  okVal (.bits 32 0) (cvtaSharedE L g [V a])

/-- The condition of a `cvta.shared.u64` of register `a`: the conversion is no fault. -/
abbrev cvtaCond (L : Launch) (g : Nat) (V : Nat → Value) (a : Nat) : Prop :=
  ∃ v, cvtaSharedE L g [V a] = .ok v

/-- **`cvta.shared.u64 d, a` at `pc` as a piece**: from the value of `a` to the value of `d`,
under `cvtaCond`; otherwise the thread is dead. -/
theorem cvta_piece {K : Kernel} {pc d a : Nat}
    (hcode : K.code[pc]? = some ⟨none, cvtaSharedOp d [a]⟩) (L : Launch) (g : Nat)
    (V : Nat → Value) :
    SegD K Assumptions.all L g 1 pc [(a, V a)] (pc + 1) [(d, cvtaVal L g V a)]
      (cvtaCond L g V a) :=
  fn_piece (srcs := [a]) hcode rfl (rule_cvtaShared pc) V

end
end PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules

end
end

section

public section

/-! # Addresses in closed form: the pointer runs on a generic shared pointer

The thread machine carries a generic shared pointer in an opaque slot and continues a pointer
run under the run's condition (each outcome is no fault). For the layers above, which know
the pointers, this file evaluates the pieces of the kernel's pointer runs, once:

* `ksax_eval`: `add.s64 p', base, k`, then the swizzle `shr.u64 x, p', 3`, `and.b64 y, x, 16`,
  `xor.b64 q, y, p'` (254 runs: the address of every carry load and of every final store but
  the first of each group);
* `r_eval`: `add.s64 p, base, word` (the base pointer `%rd4` of the carries, and the first
  instruction of 11 runs: the conversion loops and the first final store);
* `cvta_eval`: `cvta.shared.u64` of an integer, for a launched thread.

Where the base holds a generic shared pointer of offset `off` and each move stays in the
window (`MoveOk`, `MoveOkW`), the four or five outcomes are no fault, and the last one is the
pointer of the same window with the swizzled offset `swz (movedOff off k)`. The generated file
`RunPtr.lean` instantiates these for every pointer run of the kernel, as its condition and its
end facts. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules
open PTX PTX.Proof PTX.PCC PTX.Assumption PTX.Kernels.FlashKdaFwd

/-- The offset of a pointer with offset `off` moved by the bits `delta` (read as a signed
64-bit integer), as `add.s64` computes it. -/
@[expose]
def movedBy (off delta : BitVec 64) : BitVec 64 :=
  BitVec.ofInt 64 ((off.toNat : Int) + toSigned 64 (truncBits 64 delta))

/-- The offset of a pointer with offset `off` moved by the constant `k`. -/
abbrev movedOff (off : BitVec 64) (k : Int) : BitVec 64 := movedBy off (BitVec.ofInt 64 k)

/-- A pointer with offset `off` moved by the bits `delta` stays in the 32-bit window: the
condition under which `add.s64` on a shared pointer is no fault. -/
@[expose]
def MoveOkW (off delta : BitVec 64) : Prop :=
  off.toNat < 2 ^ 32 ∧ 0 ≤ (off.toNat : Int) + toSigned 64 (truncBits 64 delta) ∧
    (off.toNat : Int) + toSigned 64 (truncBits 64 delta) < 2 ^ 32

/-- The same for a constant `k`. -/
abbrev MoveOk (off : BitVec 64) (k : Int) : Prop := MoveOkW off (BitVec.ofInt 64 k)

/-- The swizzled offset: bit 4 is flipped when bit 7 is set. -/
@[expose]
def swz (off : BitVec 64) : BitVec 64 := off ^^^ ((off >>> 3) &&& 16#64)

/-- **A constant move and the swizzle on a generic shared pointer**: every outcome is no
fault, the moved pointer has the offset `movedOff off k`, and the last outcome is the pointer
with the swizzled offset. The terms are those a generated run has for `add.s64`,
`shr.u64 …, 3`, `and.b64 …, 16`, `xor.b64`. -/
theorem ksax_eval {k : Int} {vb : Value} {o c : Nat} {off : BitVec 64}
    (hb : vb = .ptr 64 true (.shared o c) off) (hk : MoveOk off k) :
    ((∃ v, add64KE k [vb] = .ok v) ∧
      (∃ v, swShrEK 3 [okVal (.bits 32 0) (add64KE k [vb])] = .ok v) ∧
      (∃ v, and64E 16 [okVal (.bits 32 0)
        (swShrEK 3 [okVal (.bits 32 0) (add64KE k [vb])])] = .ok v) ∧
      (∃ v, swXorE [okVal (.bits 32 0) (and64E 16 [okVal (.bits 32 0)
        (swShrEK 3 [okVal (.bits 32 0) (add64KE k [vb])])]),
          okVal (.bits 32 0) (add64KE k [vb])] = .ok v)) ∧
    okVal (.bits 32 0) (add64KE k [vb]) = .ptr 64 true (.shared o c) (movedOff off k) ∧
    okVal (.bits 32 0) (swXorE [okVal (.bits 32 0) (and64E 16 [okVal (.bits 32 0)
        (swShrEK 3 [okVal (.bits 32 0) (add64KE k [vb])])]),
          okVal (.bits 32 0) (add64KE k [vb])]) =
      .ptr 64 true (.shared o c) (swz (movedOff off k)) := by
  obtain ⟨h0, h1, h2⟩ := hk
  have a1 : add64KE k [vb] = .ok (.ptr 64 true (.shared o c) (movedOff off k)) := by
    rw [add64KE, hb, add64V_ptr h0 h1 h2]
    rfl
  have sw := swizzle_eval o c (movedOff off k)
  rw [okVal_of_ok a1]
  have a2 : swShrEK 3 [.ptr 64 true (.shared o c) (movedOff off k)] =
      .ok (.bits 64 (movedOff off k >>> 3)) := sw.1
  rw [okVal_of_ok a2]
  have a3 : and64E 16 [.bits 64 (movedOff off k >>> 3)] =
      .ok (.bits 64 ((movedOff off k >>> 3) &&& 16#64)) := sw.2.1
  rw [okVal_of_ok a3]
  have a4 : swXorE [.bits 64 ((movedOff off k >>> 3) &&& 16#64),
      .ptr 64 true (.shared o c) (movedOff off k)] =
        .ok (.ptr 64 true (.shared o c) (swz (movedOff off k))) := sw.2.2
  exact ⟨⟨⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a3⟩, ⟨_, a4⟩⟩, rfl, okVal_of_ok a4⟩

/-- **A move by a word on a generic shared pointer**: the outcome of `add.s64 p, base, word`
where the base holds a generic shared pointer and the word register an integer. -/
theorem r_eval {vb vw : Value} {o c : Nat} {off delta : BitVec 64} {n : Nat}
    (hb : vb = .ptr 64 true (.shared o c) off) (hw : vw = .bits n delta)
    (hd : MoveOkW off delta) :
    add64E [vb, vw] = .ok (.ptr 64 true (.shared o c) (movedBy off delta)) := by
  obtain ⟨h0, h1, h2⟩ := hd
  rw [add64E, hb, hw, add64V_ptr h0 h1 h2]
  rfl

/-- **`cvta.shared.u64` of an integer, for a launched thread**: the condition of the piece
holds and it writes the generic pointer into the thread's own shared window at the integer's
offset. -/
theorem cvta_eval {L : Launch} {g : Nat} {V : Nat → Value} {a w : Nat} {x : BitVec 64}
    (hV : V a = .bits w x) (hg : g < L.threads) (hc : g / L.block < L.grid)
    (hx : (truncBits 64 x).toNat < 2 ^ 32) :
    cvtaCond L g V a ∧ cvtaVal L g V a =
      .ptr 64 true (.shared (g / L.block) (g / L.block))
        (BitVec.ofNat 64 (truncBits 64 x).toNat) := by
  have h : cvtaSharedE L g [V a] = .ok (.ptr 64 true (.shared (g / L.block) (g / L.block))
      (BitVec.ofNat 64 (truncBits 64 x).toNat)) := by
    rw [cvtaSharedE, hV, cvtaSharedV_bits hg hc hx]
  exact ⟨⟨_, h⟩, okVal_of_ok h⟩

/-- The bits of a natural number as an integer immediate. -/
theorem ofInt_natCast (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- A constant that is a natural number below `2 ^ 63` is read as itself. -/
theorem toSigned_nat {k : Nat} (hk : k < 2 ^ 63) :
    toSigned 64 (truncBits 64 (BitVec.ofInt 64 (k : Int))) = (k : Int) := by
  rw [ofInt_natCast]
  simp only [toSigned, truncBits, BitVec.toNat_ofNat]
  split <;> omega

/-- **A constant that is a small natural number moves the offset by itself**: the form of the
kernel's 262 constant moves (all between 32768 and 97760). -/
theorem movedOff_nat {off : BitVec 64} {k : Nat} (hk : k < 2 ^ 63)
    (h : off.toNat + k < 2 ^ 32) :
    movedOff off (k : Int) = BitVec.ofNat 64 (off.toNat + k) ∧ MoveOk off (k : Int) := by
  have ht := toSigned_nat hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : ((off.toNat : Int) + (k : Int)) = ((off.toNat + k : Nat) : Int) := by omega
    rw [movedOff, movedBy, ht, e, ofInt_natCast]
  · omega
  · rw [ht]; omega
  · rw [ht]; omega

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules

end
