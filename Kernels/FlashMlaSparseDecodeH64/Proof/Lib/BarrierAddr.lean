-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Arith
import Lemmas.V5.Core.Tmpl

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- The 32-bit shared-window address named by a word and offset. -/
@[expose]
def smLoc (L : Launch) (g : Nat) (x : BitVec 64) (off : Int) : Loc :=
  ⟨.shared, g / L.block, (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat⟩

variable {L : Launch} {g : Nat} {t : TState}

private theorem wordMbarLoc {r width : Nat} {x : BitVec 64} {off : Int}
    (hr : t.regs r = some (.bits width x)) :
    mbarLoc L g t r off =
      if (smLoc L g x off).addr % 8 = 0 then .ok (smLoc L g x off) else .error .misaligned := by
  simp only [mbarLoc, effAddr, sharedEffAddr, readReg, readBits, hr, smLoc, bind, Except.bind,
    pure, Except.pure]
  split_ifs with ha
  · simp [ha]
  · simp [ha]
    rfl

/-- An aligned address word and offset resolve to the barrier at that CTA address. -/
theorem mbarLoc_word {r w : Nat} {off : Int} {x : BitVec 64}
    (hr : t.regs r = some (.bits w x)) (h8 : wrapAddr 32 (truncBits 32 x) off % 8 = 0) :
    mbarLoc L g t r off = .ok ⟨.shared, g / L.block, wrapAddr 32 (truncBits 32 x) off⟩ :=
  (wordMbarLoc hr).trans (ite_eq_left h8)

/-- The 32-bit shared-address wrap preserves eight-byte alignment. -/
theorem wrap_aligned8 {x : BitVec 64} {off : Int} (hx : x.toNat % 8 = 0) (ho : off % 8 = 0) :
    wrapAddr 32 (truncBits 32 x) off % 8 = 0 := by
  simp only [wrapAddr, PTX.V5.Arith.truncBits_toNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

/-- A poll on a known address word and parity word reports its object and parity.
A fault is possible only when the object address is misaligned. -/
theorem pollAtWord {A : List Assumption} {p base par : Nat} {off : Int}
    {acq : Bool} {sc : MbarScope} {pc : Nat} {e : Event} {o : Option TState}
    {x q : BitVec 64} {wx wq : Nat} (hA : A.any (·.clusterScopeMbar t.pc) = false)
    (hb : t.regs base = some (.bits wx x)) (hq : t.regs par = some (.bits wq q))
    (hf : Fires pc (eventTmpl A L g t (.mbarWait p base off (.reg par) acq sc)) e o) :
    (∃ ok, e.kind = .wait (smLoc L g x off) ((truncBits 32 q).toNat % 2) ok acq sc) ∨
      ∃ f, e.kind = .ub f ∧ (smLoc L g x off).addr % 8 ≠ 0 := by
  have hbits : readBits L g t 32 (.reg par) = .ok (truncBits 32 q) := by
    simp [readBits, readReg, hq, bind, Except.bind, pure, Except.pure]
  simp only [eventTmpl, V5.Core.widenMbarScope_eq_self hA, tmaTmpl, wordMbarLoc hb, hbits] at hf
  split_ifs at hf with h
  · obtain ⟨ok, he, -⟩ := hf
    exact .inl ⟨ok, congrArg Event.kind he⟩
  · exact .inr ⟨_, congrArg Event.kind hf.1, h⟩


/-- An arrival to a resolved CTA barrier preserves the instruction's release and scope. -/
theorem arriveAt {A : List Assumption} {base : Nat} {off : Int} {tx count : Opnd}
    {rel : Bool} {sc : MbarScope} {pc : Nat} {e : Event} {o : Option TState}
    {m : Loc} {b n : BitVec 64}
    (hA : A.any (·.clusterScopeMbar t.pc) = false) (hb : readBits L g t 32 tx = .ok b)
    (hn : readBits L g t 32 count = .ok n) (hm : mbarLoc L g t base off = .ok m)
    (hf : Fires pc (eventTmpl A L g t (.mbarArrive base off tx count false rel sc none)) e o) :
    e.kind = .arrive m b.toNat n.toNat rel sc := by
  simp only [eventTmpl, V5.Core.widenMbarScope_eq_self hA, tmaTmpl, Bool.false_eq_true,
    ↓reduceIte, hm, hb, hn, bind, Except.bind, pure, Except.pure, ofExec] at hf
  exact congrArg Event.kind hf.1

/-- **A poll at an aligned word is no fault.** -/
theorem poll_nonub {A : List Assumption} {p base par : Nat} {off : Int} {acq : Bool}
    {sc : MbarScope} {pc : Nat} {e : Event} {o : Option TState} {x q : BitVec 64} {wx wq : Nat}
    (hA : A.any (·.clusterScopeMbar t.pc) = false)
    (hb : t.regs base = some (.bits wx x)) (hq : t.regs par = some (.bits wq q))
    (hal : (smLoc L g x off).addr % 8 = 0)
    (hf : Fires pc (eventTmpl A L g t (.mbarWait p base off (.reg par) acq sc)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  rcases pollAtWord hA hb hq hf with ⟨ok, hk⟩ | ⟨f, -, hn⟩
  · rw [hk]; intro f h; cases h
  · exact absurd hal hn


end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
