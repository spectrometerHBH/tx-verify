-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.Flow.Regs
public import Lemmas.CtaBarrier.CtaBarrierIdSourceCount
public import Lemmas.Protocol.SingleTmaRing.Order
public import Lemmas.Flow.Next
public import Lemmas.Flow.AccessLocal
public import Lemmas.Flow.LoadAt
public import Lemmas.Flow.MemTmpl
import Lemmas.Flow.Step.ShapeRegs

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof

/-- Whether the rescale decision of a sent and a received word skips the rescale: the minimum
and the compare at pc 2256 and 2257, run on a lane that holds only the two words. -/
@[expose] noncomputable def rescaleSkip (L : Launch) (sent recv : Value) : Bool := Id.run do
  let t : TState := {pc := 2256, regs := fun r =>
    if r = 1544 then some sent else if r = 1545 then some recv else none}
  let some mi := kernel.code[2256]? | return false
  let some cmp := kernel.code[2257]? | return false
  let .ok u := execLocalA Assumptions.all L 0 t mi.op | return false
  let .ok s := execLocalA Assumptions.all L 0 u cmp.op | return false
  return decide (s.regs 170 = some (.pred true))

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

/-- **The evidence that lane `h`, at index `t`, took the rescale decision the other way** from the
lane at index `j` of lane `g`: its skipping shuffle at the same barrier ordinal, or its store wait
as its last collective event. -/
@[expose] def Dissent (L : Launch) (X : Execution) (g j h t : Nat) : Prop :=
  (∃ v a b c r ok, X.get (h, v) = some ⟨2255, .shfl .bfly a b c r ok⟩ ∧
    rescaleSkip L a r = true ∧ ((X.tr h).take v).countP (Execution.isBarId 0) =
      ((X.tr g).take j).countP (Execution.isBarId 0)) ∨
  ∃ u kd, X.get (h, u) = some ⟨2329, kd⟩ ∧
    ((X.tr h).take u).countP isTcColl + 1 = ((X.tr h).take t).countP isTcColl

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

/-- **The evidence that lane `h`, at index `t`, is past the rescale decision of its round**: its
last barrier-zero event is the optional rendezvous, or it skipped the rescale with no barrier-zero
event since. -/
@[expose] def PostVisit (L : Launch) (X : Execution) (h t : Nat) : Prop :=
  (∃ u kd, X.get (h, u) = some ⟨2326, kd⟩ ∧ ((X.tr h).take u).countP (Execution.isBarId 0) + 1 =
    ((X.tr h).take t).countP (Execution.isBarId 0)) ∨
  ∃ v a b c r ok, X.get (h, v) = some ⟨2255, .shfl .bfly a b c r ok⟩ ∧
    rescaleSkip L a r = true ∧ ((X.tr h).take v).countP (Execution.isBarId 0) =
      ((X.tr h).take t).countP (Execution.isBarId 0)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- The use of slot `S` that a tensor copy's write is of. -/
@[expose] noncomputable def copyUseOf (X : Execution) (S : SingleTmaRing.Slot) : AsyncCopy.Ref → Nat
  | .thread _ => 0
  | .async e _ => SingleTmaRing.copyUse X S e

/-- The use of slot `S` that an MMA operand read is of. -/
@[expose] noncomputable def readUseOf (X : Execution) (S : SingleTmaRing.Slot) : AsyncCopy.Ref → Nat
  | .thread _ => 0
  | .async e _ => SingleTmaRing.readUse X S e

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- The swizzled byte offset of a thread's row inside one 2048-byte group of the query tile. -/
@[expose] def qSwz (t : Nat) : Nat := ((16 * t) &&& 2032) ^^^ ((2 * t) &&& 112)

/-- The group (a multiple of 2048 bytes from the tile base) of the `m`-th query store. -/
@[expose] def qGroup (m : Nat) : Nat := m % 2 * 4 + m / 2

theorem qSwz_spec : ∀ t < 128, qSwz t < 2048 ∧ qSwz t % 16 = 0 := by decide +kernel

theorem qGroup_lt : ∀ m < 8, qGroup m < 8 := by decide +kernel

theorem qGroup_inj : ∀ m < 8, ∀ m' < 8, qGroup m = qGroup m' → m = m' := by
  decide

theorem qSwz_inj : ∀ t < 128, ∀ t' < 128, qSwz t = qSwz t' → t = t' := by
  decide +kernel

/-- **The offset of a query store's byte determines the thread, the store and the element.** -/
theorem qOff_inj {m m' t t' w w' b b' : Nat} (hm : m < 8) (hm' : m' < 8) (ht : t < 128)
    (ht' : t' < 128) (hw : w < 4) (hw' : w' < 4) (hb : b < 4) (hb' : b' < 4)
    (h : 2048 * qGroup m + qSwz t + 4 * w + b =
      2048 * qGroup m' + qSwz t' + 4 * w' + b') :
    t = t' ∧ m = m' ∧ w = w' := by
  obtain ⟨s1, s2⟩ := qSwz_spec t ht
  obtain ⟨s1', s2'⟩ := qSwz_spec t' ht'
  have hg : qGroup m = qGroup m' := by omega
  have hs : qSwz t = qSwz t' := by omega
  exact ⟨qSwz_inj t ht t' ht' hs, qGroup_inj m hm m' hm' hg, by omega⟩

theorem qSwz_onto : ∀ s < 128, ∃ t < 128, qSwz t = 16 * s := by decide +kernel

theorem qGroup_onto : ∀ g < 8, ∃ m < 8, qGroup m = g := by decide

/-- **Every byte of the query tile is a byte of one query store.** -/
theorem qOff_onto {off : Nat} (h : off < 16384) : ∃ t m w b, t < 128 ∧ m < 8 ∧ w < 4 ∧ b < 4 ∧
    off = 2048 * qGroup m + qSwz t + 4 * w + b := by
  obtain ⟨m, hm, hg⟩ := qGroup_onto (off / 2048) (by omega)
  obtain ⟨t, ht, hs⟩ := qSwz_onto (off % 2048 / 16) (by omega)
  exact ⟨t, m, off % 16 / 4, off % 4, ht, hm, by omega, by omega, by omega⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

/-- The own operand a shuffle with immediate lane offset `n` records is the register it names; a
shuffle that fires has read it. -/
theorem shfl_operand {L : Launch} {g : Nat} {t : TState} {o : Option TState} {e : Event}
    {mode mode0 : ShflMode} {a w : Value} {b c src dst bv : Nat} {m} {n : Int} {pc : Nat}
    {ok : Bool}
    (one : readBits L g t 32 (.imm n) = .ok m) (tn : m.toNat = bv)
    (hf : Fires pc (shflTmpl L g t mode0 dst none (.reg src) (.imm n) (.imm 31) (.imm (-1))) e o)
    (kind : e.kind = .shfl mode a b c w ok) :
    t.regs src = some a ∧ mode = mode0 ∧ b = bv ∧ c = 31 := by
  have mask : readBits L g t 32 (.imm (-1)) = .ok 4294967295 := rfl
  have clamp : readBits L g t 32 (.imm 31) = .ok 31 := rfl
  have bad {f} (h : e.kind = .ub f) : False := by rw [kind] at h; cases h
  cases ha : t.regs src with
  | none =>
    have h : readValue L g t 32 (.reg src) = .error .uninitialized := by
      simp [readValue,readReg,ha]; rfl
    simp only [shflTmpl,mask,one,clamp,h] at hf
    exact (bad (congrArg Event.kind hf.1)).elim
  | some x =>
    have h : readValue L g t 32 (.reg src) = .ok x := by simp [readValue,readReg,ha]; rfl
    simp only [shflTmpl,mask,one,clamp,h] at hf
    split_ifs at hf <;> try exact (bad (congrArg Event.kind hf.1)).elim
    obtain ⟨_,_,eq,_⟩ := hf
    rw [eq] at kind
    cases kind
    exact ⟨rfl,rfl,tn,rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof

/-- The code at `pc` is a plain global load of `w / 8` bytes through the 64-bit register `base`
with offset zero. -/
@[expose] def globalLoad (pc base w : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨_, .mem a⟩ =>
    a.rule == some .threadAccess && a.locSpace? == some .global &&
      a.addr.base == .reg base 64 && a.kind == .load && a.sem == .weak && !a.nc &&
      a.addr.off == 0 && a.elem.width == w
  | _ => false

theorem global_load_at {pc base w : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (h : globalLoad pc base w = true) :
    ∃ a : MemAccess, ins.op = .mem a ∧ a.rule = some .threadAccess ∧
      a.locSpace? = some .global ∧ a.addr.base = .reg base 64 ∧ a.kind = .load ∧
      a.sem = .weak ∧ a.nc = false ∧ a.addr.off = 0 ∧ a.elem.width = w := by
  unfold globalLoad at h
  rw [hc] at h
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [] at h <;> try contradiction
  rename_i a
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨a, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **A plain global load through a register reads at the register's address.** -/
theorem global_load_loc {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {pc base w x : Nat} {ins : Instr} {e : Event} {o : Option TState} {acc : Acc}
    {bs : List (Option Byte)}
    (hc : kernel.code[pc]? = some ins) (h : globalLoad pc base w = true) (hsub : t.sub = 0)
    (reg : t.regs base = some (b64 x)) (hx : x < 2 ^ 64)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) (hk : e.kind = .rd acc bs) :
    acc.loc = ⟨.global, 0, x⟩ ∧ acc.size = w / 8 := by
  obtain ⟨a, hop, hr, hl, hb, hkd, hs, hnc, hoff, hw⟩ := global_load_at hc h
  rw [hop] at hf
  have hm : eventTmpl A L g t (.mem a) = loadTmpl A L g t .global false w a.regs base 0 := by
    change memTmpl A L g t a = _
    rw [memTmpl_direct_weakLoad hr hl hb hkd hs, hnc, hw, hoff]
  rw [hm] at hf
  have hea := effAddr_global (L := L) (g := g) reg hx
  obtain ⟨h1, h2⟩ := loadTmpl_rd hea hf hk
  refine ⟨?_, h2⟩
  rw [hsub] at h1
  simpa [Loc.at] using h1

/-- **A plain global load reads, or faults.** -/
theorem global_load_kind {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {pc base w : Nat} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[pc]? = some ins) (h : globalLoad pc base w = true)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    (∃ a bs, e.kind = .rd a bs) ∨ ∃ f, e.kind = .ub f := by
  obtain ⟨a, hop, hr, hl, hb, hkd, hs, hnc, hoff, hw⟩ := global_load_at hc h
  rw [hop, eventTmpl, memTmpl_direct_weakLoad hr hl hb hkd hs, hnc, hw, hoff] at hf
  exact fires_load_kind hf

end PTX.Kernels.InklingRelDecode.Proof.Lib
end
