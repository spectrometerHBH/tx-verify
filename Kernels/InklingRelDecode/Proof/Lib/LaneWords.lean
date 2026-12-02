-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.Word32

/-! ## Lib.BcastWord -/

section

public section

/-! # The static form of the `tcgen05` collectives

Lane `g` made, as its `n`-th shuffle, the broadcast at `pc` that received `w` (`ShflAt`). Of the
collective `tcgen05` events, what the lanes of a warp must agree on (`tcStatic`) is a function of
the position, the round `i` of the Softmax loop and the word `w` the warp's broadcast delivered
(`opStatic`): the Tensor Memory address of a load or store is the object's base plus the round's
buffer offset plus the word's low two bits scaled by `2^21`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open RegisterFacts (holds_mem)
open LocalFacts (SegU dead_of_error tau_of_ok)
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
open PTX.V5.Cert (Holds)
open RegisterFacts (holds_mem)
open LocalFacts (SegU dead_of_error tau_of_ok)
open PTX PTX.Proof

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
open PTX.V5.Cert (Holds)
open RegisterFacts (holds_mem)
open LocalFacts (SegU dead_of_error tau_of_ok)
open PTX PTX.Proof PTX.Assumption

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
open PTX.V5.Cert (Holds)
open RegisterFacts (holds_mem)
open LocalFacts (SegU dead_of_error tau_of_ok)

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
open PTX.V5.Cert (Holds)
open RegisterFacts (holds_mem)
open LocalFacts (SegU dead_of_error tau_of_ok)
open PTX

theorem at_iff {e : Event} {pc : Nat} : V5.okPollAt pc e = true ↔
    ∃ l q acq sc, e = ⟨pc,.wait l q true acq sc⟩ := by
  obtain ⟨p,k⟩ := e
  cases k <;> simp [V5.okPollAt]
  case wait _ _ ok _ _ => cases ok <;> simp

theorem obj_iff {e : Event} {l : Loc} : V5.okPoll l e = true ↔
    ∃ pc q acq sc, e = ⟨pc,.wait l q true acq sc⟩ := by
  obtain ⟨p,k⟩ := e
  cases k <;> simp [V5.okPoll,sourceWaitSuccess]
  case wait _ _ ok _ _ => cases ok <;> simp

/-- Count the successful polls of one object along a cyclic sequence of objects. -/
theorem count_index {es : List Event} {l : Loc} {pc : Nat} (index : Nat → Bool)
    (visits : Nat → Nat) (seed : visits 0=0)
    (incr : ∀ n, visits (n+1)=visits n + if index n then 1 else 0)
    (classify : ∀ k e, es[k]?=some e →
      (V5.okPoll l e=true ↔ V5.okPollAt pc e=true ∧
        index (V5.pollRound pc (es.take k))=true)) (k : Nat) :
    V5.okPolls l (es.take k)=visits (V5.pollRound pc (es.take k)) := by
  induction k with
  | zero => simp [V5.okPolls, V5.pollRound, seed]
  | succ k ih =>
    by_cases hk : k < es.length
    · have h := classify k es[k] (List.getElem?_eq_getElem hk)
      rw [List.take_succ_eq_append_getElem hk, V5.okPolls_snoc, ih]
      simp only [V5.pollRound, List.countP_append, List.countP_singleton]
      cases hpc : V5.okPollAt pc es[k] <;> simp only [hpc, Bool.false_eq_true, ite_true,
        ite_false, Nat.add_zero] at h ⊢
      · have hn : ¬ V5.okPoll l es[k] = true := fun he => (h.mp he).1
        simp [hn]
      · rw [incr]
        simp only [true_and, V5.pollRound] at h
        by_cases ho : V5.okPoll l es[k] = true
        · simp [ho,h.mp ho]
        · simp [ho]; exact Bool.eq_false_iff.mpr (fun ha => ho (h.mpr ha))
    · rw [List.take_of_length_le (by omega : es.length ≤ k + 1)]
      simpa only [List.take_of_length_le (by omega : es.length ≤ k)] using ih

end PTX.Kernels.InklingRelDecode.Proof.Lib.PollEvent
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open RegisterFacts (holds_mem)
open LocalFacts (SegU dead_of_error tau_of_ok)

/-- A node of the dependency order: an issue or a return of a thread event or of its
asynchronous part. -/
abbrev DepNode := AsyncCopy.Ref × Bool

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

/-! ## Lib.LaneField -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open RegisterFacts (factsFrom holds_mem mem_factsFrom)
open LocalFacts (SegU)
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32

/-- Softmax and epilogue shift the received warp word by 21 before masking its lane field. -/
theorem shift_lane_word (v : Value) :
    .bits 32 (shl ((Ref.Mma.wordBits v).getD 0) 21) = b32 ((word v).toNat * 2097152 % 2^32) := by
  apply congrArg (Value.bits 32)
  apply BitVec.eq_of_toNat_eq
  change (truncBits 32 (word v <<< 21)).toNat = _
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- The mask keeps bits 21 and 22 of the shifted word. -/
theorem and_lane (m : Nat) :
    (m * 2097152 % 4294967296 &&& 6291456) % 4294967296 = m % 4 * 2097152 := by
  have h1 : m * 2097152 % 4294967296 = (m % 2048) <<< 21 := by
    rw [Nat.shiftLeft_eq]
    omega
  have h2 : (6291456 : Nat) = 3 <<< 21 := by rw [Nat.shiftLeft_eq]
  have h3 : (m % 2048) &&& 3 = m % 4 := by
    have := Nat.and_two_pow_sub_one_eq_mod (m % 2048) 2
    norm_num at this
    rw [this]
  rw [h1,h2,← Nat.shiftLeft_and_distrib,h3,Nat.shiftLeft_eq]
  have := Nat.mod_lt m (by decide : 0 < 4)
  norm_num
  omega

/-- The mask instruction shared by the broadcasts at PCs 1261 and 2603.
Only these lane bits of the received value survive into the TMEM operand. -/
theorem lane_mask_step {L : Launch} {g pc dst src : Nat} {rs rs' : List Nat}
    (val : Nat → Value) (m : Nat)
    (hc : kernel.code[pc]? = some ⟨none,.int ⟨.and,.int .b 32,false,[some dst],
      [.reg src,.imm 6291456]⟩⟩) (hs : Assumptions.emuSites.contains pc = false)
    (hr : src ∈ rs) (srcVal : val src = b32 (m * 2097152 % 2^32))
    (dstVal : val dst = b32 (m % 4 * 2097152))
    (live : ∀ r ∈ rs', r = dst ∨ r ∈ rs) :
    SegU kernel Assumptions.all L g pc (factsFrom rs val) (pc+1) (factsFrom rs' val) := by
  apply scalarStepU hc rfl rfl hs (v := val dst) _ (fun _ => writeLive live)
  intro t u regs he
  have h := srcVal ▸ holds_mem regs (mem_factsFrom hr)
  have hb := Ref.Mma.readBits_word (L := L) (g := g) (w := 32) h
    (show _ = some (BitVec.ofNat 64 _) from rfl)
  have imm : readBits L g t 32 (.imm 6291456) = .ok (BitVec.ofNat 64 6291456) := rfl
  simp only [execInt,DType.width,show ¬ (32 : Nat) = 1 by decide,↓reduceIte,hb,imm,
    pure,Except.pure,bind,Except.bind] at he
  rw [← Except.ok.inj he,dstVal]
  apply congrArg (fun v => PTX.next (setReg t dst v))
  apply congrArg (Value.bits 32)
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits,BitVec.toNat_and,BitVec.toNat_ofNat]
  have hm := and_lane m
  have hbound : (m * 2097152 % 4294967296 &&& 6291456) ≤ 6291456 := Nat.and_le_right
  norm_num only [Nat.reducePow, Nat.reduceMod] at *
  have small : m * 2097152 % 4294967296 < 18446744073709551616 := by omega
  simp only [Nat.mod_eq_of_lt small,Nat.mod_mod]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The word arithmetic of the exact pieces of the lane-field address

The evaluator's forms of the mask and of the sum of two small words, as the words the control table
holds. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open RegisterFacts (factsFrom holds_mem mem_factsFrom)
open LocalFacts (SegU)
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32

theorem mask_bits (n : Nat) :
    Value.bits 32 (truncBits 32 (BitVec.ofNat 64 (n * 2 ^ 21 % 2 ^ 32)) &&&
      truncBits 32 (BitVec.ofInt 64 6291456)) = b32 (n % 4 * 2 ^ 21) := by
  change _ = Value.bits 32 _
  congr 1
  apply BitVec.eq_of_toNat_eq
  have h := and_lane n
  have h1 : (BitVec.ofInt 64 6291456).toNat = 6291456 := by decide
  simp only [truncBits, BitVec.toNat_and, BitVec.toNat_ofNat, h1]
  have e1 : n * 2 ^ 21 % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = n * 2097152 % 4294967296 := by
    omega
  have e2 : 6291456 % 2 ^ 32 % 2 ^ 64 = 6291456 := by norm_num
  have hb : (n * 2097152 % 4294967296 &&& 6291456) ≤ 6291456 := Nat.and_le_right
  rw [e1, e2]
  omega

theorem sum_bits (a b : Nat) :
    Value.bits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) +
      truncBits 32 (BitVec.ofNat 64 b)))
      = b32 ((a + b) % 2 ^ 32) := by
  change _ = Value.bits 32 _
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The state before the last event of a run is a state of the lane -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open RegisterFacts (factsFrom holds_mem mem_factsFrom)
open LocalFacts (SegU)
open PTX.V5.Core (b32)
open PTX

variable {L : Launch} {g : Nat}

/-- The state before an event is a state of the lane. -/
theorem lane_pre {X : Execution} {k : Nat} {e : Event} {t : TState}
    (hk : (X.tr g)[k]? = some e)
    (hr : Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1)) (some t)) :
    ∃ s, Iface.LaneState L X g s ∧ EStep kernel Assumptions.all L g s e (some t) := by
  rw [List.take_add_one, hk, Option.toList_some] at hr
  obtain ⟨u, s, hu, hus, hes⟩ := Frame5.run_unsnoc _ e hr
  exact ⟨s, ⟨k, u, hu, hus⟩, hes⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # An event of a consistent execution fires from a state of the lane -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open RegisterFacts (factsFrom holds_mem mem_factsFrom)
open LocalFacts (SegU)
open PTX.V5.Core (b32)
open PTX

variable {L : Launch} {g : Nat} {m : Mem0} {X : Execution}

/-- **An event that does not end the thread fires from a state of the lane.** -/
theorem lane_of_event (hX : Consistent L kernel Assumptions.all m X) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hne : ¬ V5.EventEnds e) :
    ∃ s u, Iface.LaneState L X g s ∧ EStep kernel Assumptions.all L g s e (some u) := by
  have hg := V5.Frame.lt_of_get hX he
  have hk : (X.tr g)[k]? = some e := he
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨o, hr⟩ := hX.thr g hg
  have hsplit : (X.tr g).take (k + 1) ++ (X.tr g).drop (k + 1) = X.tr g := List.take_append_drop _ _
  rw [← hsplit] at hr
  obtain ⟨o1, h1⟩ := V5.Core.run_prefix hr
  cases o1 with
  | none =>
    obtain ⟨e', hl, hend⟩ := V5.run_ended_last h1
    have : e' = e := by
      rw [List.getLast?_eq_getElem?, List.length_take_of_le (by omega)] at hl
      simp only [List.getElem?_take, Nat.add_sub_cancel, Nat.lt_succ_self, ↓reduceIte] at hl
      exact Option.some.inj (hl.symm.trans hk)
    subst this
    exact absurd hend hne
  | some u =>
    rw [List.take_add_one, hk, Option.toList_some] at h1
    obtain ⟨u0, s, hu, hus, hes⟩ := Frame5.run_unsnoc _ e h1
    exact ⟨s, u, ⟨k, u0, by simpa using hu, hus⟩, hes⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end
