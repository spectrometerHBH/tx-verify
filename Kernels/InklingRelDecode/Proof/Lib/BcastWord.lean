-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Lib.RawArith
public import Kernels.InklingRelDecode.Proof.Lib.FloatRules
public import Lemmas.Flow.PollRounds
public import Lemmas.Protocol.Poller
public import Lemmas.Protocol.ReachJoint

public section

/-! # The static form of the `tcgen05` collectives

Lane `g` made, as its `n`-th shuffle, the broadcast at `pc` that received `w` (`ShflAt`). Of the
collective `tcgen05` events, what the lanes of a warp must agree on (`tcStatic`) is a function of
the position, the round `i` of the Softmax loop and the word `w` the warp's broadcast delivered
(`opStatic`): the Tensor Memory address of a load or store is the object's base plus the round's
buffer offset plus the word's low two bits scaled by `2^21`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

noncomputable section

/-- Lane `g` made, as its `n`-th shuffle, the index shuffle of lane zero at `pc` that received
`w`. -/
@[expose] def ShflAt (X : Execution) (g pc n : Nat) (w : Value) : Prop :=
  ∃ j a ok, X.get (g,j) = some ⟨pc,.shfl .idx a 0 31 w ok⟩ ∧
    ((X.tr g).take j).countP Execution.isShfl = n

/-- The positions whose address depends on a broadcast. -/
@[expose] def addrPcs : List Nat := [1265,2260,2328,1009,2607]

/-- The broadcast that decides the address of the collective at `pc`. -/
@[expose] def bcastPc (pc : Nat) : Nat := if pc = 2607 then 2603 else 1261

/-- The offset the broadcast word adds to a Tensor Memory address. -/
@[expose] def bcastOffset (w : Value) : Nat := (word w).toNat % 4 * 2^21

/-- The collective `tcgen05` event of a CTA's thread at `pc`, in round `i`, with the broadcast
word `w`, as the lanes of a warp must agree on it. -/
@[expose] def opStatic (L : Launch) (cta pc i : Nat) (w : Value) : TcKind :=
  if pc = 1265 then .ld (i%2*128 + bcastOffset w) [] (.s16x32bx2 64)
  else if pc = 2260 then .ld (256 + bcastOffset w) [] (.s16x32bx2 64)
  else if pc = 2328 then .st (256 + bcastOffset w) [] (.s16x32bx2 64)
  else if pc = 1009 then .st (i%2*128 + bcastOffset w) [] (.s16x32bx2 32)
  else if pc = 2607 then .ld (256 + bcastOffset w) [] (.s16x32bx2 64)
  else if pc = 1298 ∨ pc = 2261 ∨ pc = 2608 then .waitLd
  else if pc = 2329 ∨ pc = 1010 then .waitSt
  else if pc = 11 then .resource .one (some ⟨.shared, cta, L.sharedBase⟩) (.alloc 512)
  else if pc = 15 then .resource .one none .relinquish
  else .resource .one none (.dealloc 0 512)

end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof

/-- A `mul.lo.s32` of two registers; an operand without an integer reading ends the thread. -/
theorem mulStep {L : Launch} {g pc : Nat} {dst a b : Nat} {F G : List (Nat × Value)}
    {va vb : Value}
    (hc : kernel.code[pc]? = some ⟨none, .int ⟨.mul .lo, .int .s 32, false, [some dst],
      [.reg a, .reg b]⟩⟩)
    (hs : Assumptions.emuSites.contains pc = false)
    (ha : (a, va) ∈ F) (hb : (b, vb) ∈ F)
    (hwrite : ∀ R, Holds R F → Holds (Function.update R dst (some (.bits 32
      (truncBits 32 (word va * word vb))))) G) :
    SegU kernel Assumptions.all L g pc F (pc + 1) G := by
  apply scalarStepU hc rfl rfl hs
  · intro t u hF he
    simp only [execInt, DType.width, bind, Except.bind, pure, Except.pure] at he
    cases h1 : readBits L g t 32 (.reg a) <;> rw [h1] at he <;> try contradiction
    cases h2 : readBits L g t 32 (.reg b) <;> rw [h2] at he <;> try contradiction
    rw [readBits_eq_pattern (holds_mem hF ha) h1,
      readBits_eq_pattern (holds_mem hF hb) h2] at he
    exact (Except.ok.inj he).symm
  · exact hwrite

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof PTX.Assumption

/-- No assumption has a local rule for a move away from the float sites. -/
theorem moveNone {L : Launch} {g : Nat} {t : TState} (h1 : t.pc ≠ 2562) (h2 : t.pc ≠ 600)
    (h3 : t.pc ≠ 807) (m : MoveInstr) : ∀ a ∈ Assumptions.all, a.localRule L g t (.move m) = none :=
  fun a ha => by
  by_cases hd : a ∈ Assumptions.all.drop 2
  · exact other_rules_none h1 h2 h3 (t := t) (op := .move m) (fun c hc => nomatch hc) a hd
  · simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false, List.drop_succ_cons,
      List.drop_zero] at ha hd
    rcases ha with rfl | rfl | ha'
    · exact idealReal_localRule_none fun f hf => by simp [FloatForm.ofOp] at hf
    · exact approxExact_localRule_none fun f hf => by simp [ApproxForm.ofOp] at hf
    · exact absurd ha' hd

/-- A one-register move. A failed evaluation gives the terminal alternative in `SegU`. -/
theorem moveStepU {L : Launch} {g pc : Nat} {m : MoveInstr} {F G : List (Nat × Value)} {r : Nat}
    {v : Value} (hc : kernel.code[pc]? = some ⟨none, .move m⟩) (hl : (Op.move m).isLocal = true)
    (hr : m.rule = some .threadMove)
    (hs : Assumptions.emuSites.contains pc = false) (h1 : pc ≠ 2562) (h2 : pc ≠ 600)
    (h3 : pc ≠ 807)
    (hex : ∀ t u, Holds t.regs F → execMove L g t (.move m) = .ok u →
      u = PTX.next (setReg t r v))
    (hw : ∀ R, Holds R F → Holds (Function.update R r (some v)) G) :
    SegU kernel Assumptions.all L g pc F (pc + 1) G := by
  intro t ht
  obtain ⟨hp, hsub, hacc, hf, hF⟩ := ht
  have heval : execLocalA Assumptions.all L g t (.move m) = execMove L g t (.move m) := by
    rw [(segFree hs).exec hp, execLocalRule_of_none (moveNone (hp ▸ h1) (hp ▸ h2) (hp ▸ h3) m),
      execLocal_move hr]
  cases he : execMove L g t (.move m) with
  | error fault => exact .inr (dead_of_error (hp ▸ hc) hl hf (heval.trans he))
  | ok u =>
    have htau := tau_of_ok (K := kernel) (hp ▸ hc) hl hf (heval.trans he)
    obtain rfl := hex t u hF he
    exact .inl ⟨_, .single htau, congrArg (· + 1) hp, hsub, hacc, hf, hw _ hF⟩

/-- A scalar `mov` of an operand whose value the facts determine. -/
theorem movScalarStep {L : Launch} {g pc : Nat} {r : Nat} {ty : DType} {a : Opnd}
    {F G : List (Nat × Value)} {v : Value}
    (hc : kernel.code[pc]? = some ⟨none, .move ⟨.scalar, ty, [some r], [a]⟩⟩)
    (hty : ty ≠ .pred) (hl : (Op.move ⟨.scalar, ty, [some r], [a]⟩).isLocal = true)
    (hr : (MoveInstr.mk .scalar ty [some r] [a]).rule = some .threadMove)
    (hs : Assumptions.emuSites.contains pc = false) (h1 : pc ≠ 2562) (h2 : pc ≠ 600)
    (h3 : pc ≠ 807) (hread : ∀ t : TState, Holds t.regs F → readValue L g t ty.width a = .ok v)
    (hb : v.bytes = ty.width / 8)
    (hw : ∀ R, Holds R F → Holds (Function.update R r (some v)) G) :
    SegU kernel Assumptions.all L g pc F (pc + 1) G := by
  refine moveStepU hc hl hr hs h1 h2 h3 (fun t u hF he => ?_) hw
  simp only [execMove, hty, ite_false, hread t hF, bind, Except.bind, hb, ite_true, pure,
    Except.pure] at he
  exact (Except.ok.inj he).symm

/-- A pack of two registers. -/
theorem movPackStep {L : Launch} {g pc : Nat} {r a b : Nat} {ty : DType}
    {F G : List (Nat × Value)} {x y : Value}
    (hc : kernel.code[pc]? = some ⟨none, .move ⟨.pack, ty, [some r], [.reg a, .reg b]⟩⟩)
    (hl : (Op.move ⟨.pack, ty, [some r], [.reg a, .reg b]⟩).isLocal = true)
    (hr : (MoveInstr.mk .pack ty [some r] [.reg a, .reg b]).rule = some .threadMove)
    (hs : Assumptions.emuSites.contains pc = false) (h1 : pc ≠ 2562) (h2 : pc ≠ 600)
    (h3 : pc ≠ 807) (ha : (a, x) ∈ F) (hb : (b, y) ∈ F)
    (hw : ∀ R, Holds R F → Holds (Function.update R r (some (joinValue x y))) G) :
    SegU kernel Assumptions.all L g pc F (pc + 1) G := by
  refine moveStepU hc hl hr hs h1 h2 h3 (fun t u hF he => ?_) hw
  have hxa : t.regs a = some x := holds_mem hF ha
  have hyb : t.regs b = some y := holds_mem hF hb
  simp only [execMove, readValue, readReg, hxa, hyb, bind, Except.bind, pure, Except.pure] at he
  split_ifs at he
  exact (Except.ok.inj he).symm

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- Shuffles of the Softmax rounds before round `i`: three in round zero, nine in each later
round. -/
@[expose] def shflBase (i : Nat) : Nat := if i=0 then 0 else 9*i-6

theorem shflBase_lt {a b : Nat} (h : a < b) : shflBase a < shflBase b := by
  unfold shflBase
  split <;> split <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib.PollEvent
open PTX PTX.Flow

theorem at_iff {e : Event} {pc : Nat} : okPollAt pc e = true ↔
    ∃ l q acq sc, e = ⟨pc,.wait l q true acq sc⟩ := by
  obtain ⟨p,k⟩ := e
  cases k <;> simp [okPollAt]
  case wait _ _ ok _ _ => cases ok <;> simp

theorem obj_iff {e : Event} {l : Loc} : okPoll l e = true ↔
    ∃ pc q acq sc, e = ⟨pc,.wait l q true acq sc⟩ := by
  obtain ⟨p,k⟩ := e
  cases k <;> simp [okPoll,sourceWaitSuccess]
  case wait _ _ ok _ _ => cases ok <;> simp

/-- Count the successful polls of one object along a cyclic sequence of objects. -/
theorem count_index {es : List Event} {l : Loc} {pc : Nat} (index : Nat → Bool)
    (visits : Nat → Nat) (seed : visits 0=0)
    (incr : ∀ n, visits (n+1)=visits n + if index n then 1 else 0)
    (classify : ∀ k e, es[k]?=some e →
      (okPoll l e=true ↔ okPollAt pc e=true ∧ index (pollRound pc (es.take k))=true)) (k : Nat) :
    okPolls l (es.take k)=visits (pollRound pc (es.take k)) := by
  induction k with
  | zero => simp [okPolls, pollRound, seed]
  | succ k ih =>
    by_cases hk : k < es.length
    · have h := classify k es[k] (List.getElem?_eq_getElem hk)
      rw [List.take_succ_eq_append_getElem hk, okPolls_snoc, ih]
      simp only [pollRound, List.countP_append, List.countP_singleton]
      cases hpc : okPollAt pc es[k] <;> simp only [hpc, Bool.false_eq_true, ite_true,
        ite_false, Nat.add_zero] at h ⊢
      · have hn : ¬ okPoll l es[k] = true := fun he => (h.mp he).1
        simp [hn]
      · rw [incr]
        simp only [true_and, pollRound] at h
        by_cases ho : okPoll l es[k] = true
        · simp [ho,h.mp ho]
        · simp [ho]; exact Bool.eq_false_iff.mpr (fun ha => ho (h.mpr ha))
    · rw [List.take_of_length_le (by omega : es.length ≤ k + 1)]
      simpa only [List.take_of_length_le (by omega : es.length ≤ k)] using ih

end PTX.Kernels.InklingRelDecode.Proof.Lib.PollEvent
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- A node of the dependency order: an issue or a return of a thread event or of its
asynchronous part. -/
abbrev DepNode := AsyncCopy.Ref × Bool

end PTX.Kernels.InklingRelDecode.Proof.Lib
end
