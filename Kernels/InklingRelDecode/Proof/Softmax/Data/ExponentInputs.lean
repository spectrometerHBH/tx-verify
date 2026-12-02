-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Softmax.ControlStep
public import Kernels.InklingRelDecode.Proof.Softmax.Data.ExponentWindow

/-! ## Softmax.Data.PkKinds -/

section

public section

/-! # The probability pack gives pairs of `bf16` numbers

At the update of the next round (pc 949) the exponentials of the last round are in the registers
1994 to 2017 (pairs of numbers) and 508 to 523 (numbers). The pack of pcs 951 to 1007 turns them
into the 32 words the store of pc 1009 writes (registers 1677 to 1708), each a pair of `bf16`
numbers. The update of the running maximum and sum (pcs 949 and 950) is not part of the run. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (okVal)
open RegisterFacts (factsFrom)
open LocalFacts (SegU)
open PTX PTX.Proof PTX.Assumption

noncomputable section
variable {L : Launch} {g : Nat}

/-- **What the pack reads**: the exponentials, the pairs and the singles. -/
structure PkIn (V : Nat → Value) : Prop where
  pr : ∀ r, 1994 ≤ r → r < 2018 → (Kd.pr .fl).Has (V r)
  sg : ∀ r, 508 ≤ r → r < 524 → (Kd.s .fl).Has (V r)

private theorem pack_has {a b : Value} (ha : (Kd.s .fl).Has a) (hb : (Kd.s .fl).Has b) :
    BfNum (okVal (.bits 32 0) (PTX.V5.Step.bf2E a b)) := by
  obtain ⟨-, x, hx⟩ := ha
  obtain ⟨-, y, hy⟩ := hb
  rw [Gen.packProbability_of hx hy]
  exact ⟨y, x, rfl⟩

/-- **The first pack run's words** are pairs of `bf16` numbers. -/
theorem k1_has {V : Nat → Value} (h : PkIn V) : ∀ p ∈ Gen.pk1_facts2 V, BfNum p.2 := by
  intro p hp
  simp only [Gen.pk1_facts2, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with rfl | hp
  all_goals
    refine pack_has ?_ ?_ <;>
    first
      | exact split1_has (h.pr _ (by decide) (by decide))
      | exact split2_has (h.pr _ (by decide) (by decide))

/-- **The second pack run's words** are pairs of `bf16` numbers. -/
theorem k2_has {V : Nat → Value} (h : PkIn V) : ∀ p ∈ Gen.pk2_facts1 V, BfNum p.2 := by
  intro p hp
  simp only [Gen.pk2_facts1, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with rfl | hp
  all_goals exact pack_has (h.sg _ (by decide) (by decide)) (h.sg _ (by decide) (by decide))

/-! ### The runs on a register file -/

@[expose] def vP1 (V : Nat → Value) : Nat → Value := runK1.V' V
@[expose] def vP2 (V : Nat → Value) : Nat → Value := runK2.V' V

/-- **The pack before the barrier** (pcs 951 to 998), from any registers that hold its inputs. -/
theorem pk1_seg {K : List Nat} (hK : runK1.live.all (fun r => K.contains r) = true)
    (V : Nat → Value) :
    SegU kernel Assumptions.all L g 951 (factsFrom K V) 999 (factsFrom (runK1.K' K) (vP1 V)) :=
  runK1.adv (L := L) (g := g) (K := K) runK1_ok V hK

/-- **The pack after the barrier** (pcs 1000 to 1007). -/
theorem pk2_seg {K : List Nat} (hK : runK2.live.all (fun r => K.contains r) = true)
    (V : Nat → Value) :
    SegU kernel Assumptions.all L g 1000 (factsFrom K V) 1008 (factsFrom (runK2.K' K) (vP2 V)) :=
  runK2.adv (L := L) (g := g) (K := K) runK2_ok V hK

theorem pk1_typed {V : Nat → Value} (h : PkIn V) {r : Nat} (hr : r ∈ runK1.outs) :
    BfNum (vP1 V r) := V'_out runK1 runK1_ok (P := fun _ => BfNum) (k1_has h) hr

theorem pk2_typed {V : Nat → Value} (h : PkIn V) {r : Nat} (hr : r ∈ runK2.outs) :
    BfNum (vP2 V r) := V'_out runK2 runK2_ok (P := fun _ => BfNum) (k2_has h) hr

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.CodeS -/

section

public section

/-! # Softmax window inputs and results

The first window reads the launch constants, score pairs and bias words at the score wait.
The exponent window reads the rescale result and the registers the first window produced. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (factsFrom lookupD)
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.EventFrame Control

noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The register that holds the words past the first token. -/
abbrev pastReg : Nat := 482

/-- The signed quotient of the words past the first token by 128 (as the prologue computes it). -/
@[expose] def pastDiv (p : BitVec 64) : BitVec 64 :=
  Loader.Word32.shrs (Loader.Word32.add32 p (Loader.Word32.shru (Loader.Word32.shrs p 31) 25)) 7

/-- The blocks that hold no bias (as the prologue computes it, register 483 = `r22`). -/
@[expose] def pastBlocks (p : BitVec 64) : BitVec 64 :=
  let x := Loader.Word32.addi p (-1023)
  Loader.Word32.shru (if Loader.Word32.scmpi .gt .s x 0 then Loader.Word32.r32 x else 0) 7

/-- **The constants of the entry**: registers 482, 484 and 483, and the bias words' default
(register 199, a 16-bit zero, set at pc 386). -/
@[expose] def startF (e : Entry) : List (Nat × Value) :=
  [(482, e.prior), (484, .bits 32 (pastDiv (Lib.word e.prior))),
   (483, .bits 32 (pastBlocks (Lib.word e.prior))), (199, .bits 16 0)]

/-- The destination registers of the score load (pc 1265). -/
@[expose] def sRegs : List Nat := (List.range 64).map (876 + ·)

/-- **The pairs of scores**: register `2447 + m` holds the join of words `2m` and `2m + 1`. -/
@[expose] def spF (s : List Value) : List (Nat × Value) :=
  (List.range 32).map fun m =>
    (2447 + m, joinValue (s.getD (2 * m) (b32 0)) (s.getD (2 * m + 1) (b32 0)))

/-- The facts of the pairs of scores: at the wait of the score load only. -/
@[expose] def pF (d : D) : List (Nat × Value) := if d.c.site = .waitLd then spF d.v.s else []

/-- The control registers in the first window's score-wait input. -/
@[expose] def waitControlRegs : List Nat :=
  [3, 175, 177, 462, 463, 464, 478, 483, 486, 491, 496, 497, 500, 501, 502, 503, 504,
    505, 506, 532, 533, 610, 623, 624, 666, 1533, 1676, 1912, 1913, 1956, 1957, 1958,
    1959, 1993, 2023, 2024, 2446]

@[expose] def waitControlFacts (e : Entry) (L : Launch) (g : Nat) (d : Control.D) :
    List (Nat × Value) :=
  factsFrom waitControlRegs (Control.valueOf e L g d)

/-- The inputs before the first window runs. -/
@[expose] def baseF (e : Entry) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  waitControlFacts e L g d.c ++ dF L d ++ (startF e ++ (derF e L g d.c.site ++ (pF d ++ wF d)))

/-- The wait of the score load that a state of the round stands for: the words and the round's
counter that the first window reads (not the words that the events of the round brought). -/
@[expose] def canon (d : D) : D :=
  ⟨{ site := .waitLd, i := d.c.i }, { m := m0 d, cur := d.v.cur, ld := d.v.ld, s := d.v.s }⟩

/-- The values of the registers the first window reads, from the facts of the wait before it. -/
@[expose] def w1V (e : Entry) (L : Launch) (g : Nat) (d : D) : Nat → Value :=
  lookupD (baseF e L g ⟨{(canon d).c with site := .waitLd}, (canon d).v⟩)

/-- The registers of the exponent window that the later code reads: the exponentials, the
selected singles and the row sum. -/
@[expose] def xKeys : List Nat := runE2.outs

/-- The registers of the pack's words after the first run, and the singles the second reads. -/
@[expose] def kB20 : List Nat := runK1.outs ++ runK2.live

/-- The registers of the 32 words the probability store writes. -/
@[expose] def kTm : List Nat := runK1.outs ++ runK2.outs

/-- **The registers the exponent window reads**, from the round's words: the running maximum, the
scale, the test and the maximum used (the rescale run's), the negated scale, and the scores and
predicates the first window left. -/
@[expose] def xV (e : Entry) (L : Launch) (g : Nat) (d : D) (r : Nat) : Value :=
  if r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523 then Lib.alphaVal (scaleW L) (m0 d) d.v.mx r
  else if r = 499 then derV e L g 499 else vFin (w1V e L g d) r

/-- The exponent window's registers after it. -/
@[expose] def xE (e : Entry) (L : Launch) (g : Nat) (d : D) : Nat → Value := vE3 (xV e L g d)

/-- The facts of the exponent window and the pack at a site: from the shuffle of pc 2234 to the
barrier of pc 999 the exponentials; at the barrier the first pack's words and the singles; at the
store of pc 1009 the 32 words. -/
@[expose] def xF0 (e : Entry) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  if inRound d.c.site then factsFrom xKeys (xE e L g d)
  else if d.c.site = .bar20 then factsFrom kB20 (vP1 (xE e L g d))
  else if d.c.site = .tmemSt then factsFrom kTm (vP2 (vP1 (xE e L g d))) else []

open Classical in
/-- **The facts of the exponent window and the pack**, when the window's inputs are typed (the
window's software `exp2` blocks are then the segments the assumptions take): none otherwise. -/
@[expose] def xF (e : Entry) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  if ExpIn (xV e L g d) then xF0 e L g d else []

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.DerivedStep -/

section

public section

/-! # The derived constants after the entry and after the last preload

The barrier of pc 575 and the last preload (pc 806) are followed by the generated runs of
`WindowValues.lean`; the first stop after them is a preload (only after the barrier) or a loop
site, whose constants are `derF`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (Holds)
open PTX.V5.Core (Stops)
open RegisterFacts (factsFrom holds_factsFrom_mono)
open PhaseFacts (TabGood phi rtg_tableJ)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The table's facts hold at the first stop, or the thread is dead. -/
theorem derived_goal {u : TState} {q : Nat} {F : List (Nat × Value)}
    (hu : TabGood kernel ivsD tk (fun _ => false) (derV e L g) (derV e L g) u)
    (hstops : (∀ t'', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t'' →
      Stops kernel Assumptions.all L g t'' → t''.pc = q) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u)
    (hconv : ∀ R, Holds R (factsFrom (tk q) (derV e L g)) → Holds R F) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Holds t'.regs F) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  by_cases hD : V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u
  · exact .inr hD
  refine .inl fun t' hr hs => ?_
  rcases hstops with hst | hd
  · rcases rtg_tableJ Lib.rulesFrame tk_scan tk_seg
      (fun pc hsp hp t hpc hf hT => by
        simp only [tkSpec, Bool.or_eq_true, decide_eq_true_eq] at hsp
        rcases hsp with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl
        exacts [jmp_en hpc hf hT, jmp_dv hpc hf hT, jmp_e8 hpc hf hT, jmp_ng hpc hf hT,
          jmp_ie hpc hf hT, jmp_io hpc hf hT])
      hu hr hs with ⟨-, -, -, hh⟩ | hd
    · rw [hst t' hr hs] at hh
      exact hconv _ (by simpa [phi] using hh)
    · exact absurd hd hD
  · exact absurd hd hD

/-- The facts of a stop's site follow from the table at its position. -/
theorem conv_der {d' : D} (hd : d'.c.site = .pre 0 ∨ d'.c.site = .nxt 0 ∨ d'.c.site = .waitS ∨
    d'.c.site = .epilogue) {R : Nat → Option Value}
    (h : Holds R (factsFrom (tk d'.c.site.pc) (derV e L g))) :
    Holds R (derF e L g d'.c.site) := by
  rcases hd with h1 | h1 | h1 | h1 <;> rw [h1] at h ⊢
  · exact holds_factsFrom_mono h (by decide)
  · exact holds_factsFrom_mono h (by decide)
  · exact holds_factsFrom_mono h (by decide)
  · trivial

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.Pairs -/

section

public section

/-! # The pairs of scores at the wait of the score load

The load of pc 1265 returns the 64 score words of the thread's row into registers 876 to 939
(`Vals.s`); the 32 moves of pcs 1266 to 1297 join them in pairs (registers 2447 to 2478), the
facts the first window reads at the wait of pc 1298. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

theorem spF_keys (s : List Value) :
    (spF s).map Prod.fst = (List.range 32).map (2447 + ·) := by
  simp [spF, List.map_map, Function.comp_def]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.PkTyped -/

section

public section

/-! # The 32 words the probability store writes are pairs of `bf16` numbers

From typed inputs of the exponent window (`ExpIn`) its outputs are typed (`exp_typed`), the pack of
the exponentials gives the 32 words of the store of pc 1009 (registers 1677 to 1708): each a pair
of `bf16` numbers. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (valueEx)
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- A run leaves the registers it does not write. -/
theorem V'_notin (r : RunData) (ok : r.Ok) (W : Nat → Value) {x : Nat} (hx : x ∉ r.outs) :
    r.V' W x = W x := by
  unfold RunData.V' valueEx
  have : (r.fs1 W).lookup x = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    have hk : p.1 ∈ r.outs := by rw [← ok.h1 W]; exact List.mem_map_of_mem hp
    simpa using fun h : x = p.1 => hx (h ▸ hk)
  rw [this]
  rfl

theorem pkIn_of {V : Nat → Value} (h : ExpIn V) : PkIn (vE3 V) :=
  ⟨fun r h1 h2 => by
    have hr : r ∈ runE2.outs := by
      have : ∀ x, 1994 ≤ x → x < 2018 → x ∈ runE2.outs := by decide +kernel
      exact this r h1 h2
    simpa [ExpTy, h1, h2] using exp_typed h hr,
   fun r h1 h2 => by
    have hr : r ∈ runE2.outs := by
      have : ∀ x, 508 ≤ x → x < 524 → x ∈ runE2.outs := by decide +kernel
      exact this r h1 h2
    have := exp_typed h hr
    simpa [ExpTy, show ¬(1994 ≤ r ∧ r < 2018) by omega] using this⟩

theorem pkIn_p1 {W : Nat → Value} (h : PkIn W) : PkIn (vP1 W) := by
  have n1 : ∀ x, 1994 ≤ x → x < 2018 → x ∉ runK1.outs := by decide +kernel
  have n2 : ∀ x, 508 ≤ x → x < 524 → x ∉ runK1.outs := by decide +kernel
  exact ⟨fun r h1 h2 => by rw [vP1, V'_notin runK1 runK1_ok W (n1 r h1 h2)]; exact h.pr r h1 h2,
    fun r h1 h2 => by rw [vP1, V'_notin runK1 runK1_ok W (n2 r h1 h2)]; exact h.sg r h1 h2⟩

/-- **The 32 words of the store are pairs of `bf16` numbers.** -/
theorem tm_typed {V : Nat → Value} (h : ExpIn V) : ∀ r ∈ kTm, BfNum (vP2 (vP1 (vE3 V)) r) := by
  intro r hr
  have hp := pkIn_of h
  rcases List.mem_append.mp hr with h1 | h2
  · have hn : r ∉ runK2.outs := by
      have : ∀ x ∈ runK1.outs, x ∉ runK2.outs := by decide +kernel
      exact this r h1
    rw [vP2, V'_notin runK2 runK2_ok _ hn]
    exact pk1_typed hp h1
  · exact pk2_typed (pkIn_p1 hp) h2

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end
