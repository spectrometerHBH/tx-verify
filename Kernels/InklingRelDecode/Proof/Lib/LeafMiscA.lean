-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Spec
public import Core.Tc.TcMmaCollector
public import Lemmas.Flow.LoopGlue
public import Lemmas.Flow.CodeU
public import Lemmas.Flow.Roles
public import Lemmas.Flow.OpPcsFast
public import Lemmas.Flow.NotTensor
public import Kernels.InklingRelDecode.Assumptions
public import Core.Tc.TcMmaValue
public import Lemmas.Protocol.UnitReachBlocker
public import Lemmas.Protocol.UnitsTrace
public import Lemmas.Tcgen05.TcMmaF16Sum
public import Lemmas.Flow.PollMeet
public import Lemmas.Kernel.Progress.NextEv
import Lemmas.V5.Cert.StaticTc
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lemmas.Flow.NotObject
import Lemmas.Execution.ShapeExecution

public section

/-! # No MMA of the code reuses a collector buffer

A static scan: every `tcgen05.mma` of the code has the collector usage `fill` or `discard` for A
and B, so every issue's `Collectors` reuse nothing and `CollectorSafe` holds
(`collectorSafe_of_scan`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.V5.Cert

noncomputable section

private theorem noReuseCode : kernel.code.all (fun i => noReuseOp i.op) = true := by
  decide +kernel

/-- **No MMA issue reuses a collector buffer.** -/
theorem mmaNoReuse {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) {i : EvId} {dst : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i dst s acc mask) :
    s.collector.a.reuses = false ∧ s.collector.b.reuses = false :=
  mmaNoReuse_of_scan hX noReuseCode hi

/-- **`CollectorSafe`**: no issue reuses a buffer. -/
theorem collectorSafe_mma {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}
    (hX : Consistent l kernel A m X) : TcMma.CollectorSafe X :=
  collectorSafe_of_scan hX noReuseCode

end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- **Eight disjoint 8192-byte boxes inside the K and V tiles of a slot cover them.** Counting:
the boxes hold 65536 bytes and the two tiles have no more. -/
theorem boxes_cover {kb vb : Nat} (hkv : kb + 32768 ≤ vb) (a : Fin 8 → Nat)
    (hin : ∀ i, ∀ t < 8192, (kb ≤ a i + t ∧ a i + t < kb + 32768) ∨
      (vb ≤ a i + t ∧ a i + t < vb + 32768))
    (hd : ∀ i j, i ≠ j → a i + 8192 ≤ a j ∨ a j + 8192 ≤ a i) {x : Nat}
    (hx : (kb ≤ x ∧ x < kb + 32768) ∨ (vb ≤ x ∧ x < vb + 32768)) :
    ∃ i, a i ≤ x ∧ x < a i + 8192 := by
  by_contra none
  push Not at none
  let T : Finset Nat := (Finset.Ico kb (kb + 32768) ∪ Finset.Ico vb (vb + 32768)).erase x
  have hT : T.card = 65535 := by
    have hx' : x ∈ Finset.Ico kb (kb + 32768) ∪ Finset.Ico vb (vb + 32768) := by
      simp only [Finset.mem_union, Finset.mem_Ico]
      exact hx
    rw [Finset.card_erase_of_mem hx', Finset.card_union_of_disjoint]
    · simp
    · exact Finset.disjoint_left.mpr fun y h1 h2 => by
        simp only [Finset.mem_Ico] at h1 h2
        omega
  have hS : (Finset.univ.biUnion fun i : Fin 8 => Finset.Ico (a i) (a i + 8192)).card = 65536 := by
    rw [Finset.card_biUnion]
    · simp
    · intro i _ j _ ne
      exact Finset.disjoint_left.mpr fun y h1 h2 => by
        simp only [Finset.mem_Ico] at h1 h2
        rcases hd i j ne with h | h <;> omega
  have sub : (Finset.univ.biUnion fun i : Fin 8 => Finset.Ico (a i) (a i + 8192)) ⊆ T := by
    intro y hy
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_univ, true_and] at hy
    obtain ⟨i, h1, h2⟩ := hy
    have := hin i (y - a i) (by omega)
    simp only [T, Finset.mem_erase, Finset.mem_union, Finset.mem_Ico]
    refine ⟨fun h => ?_, ?_⟩
    · have := none i
      omega
    · omega
  have := Finset.card_le_card sub
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib

noncomputable section

open PTX PTX.Flow PTX.Proof PTX.Flow.Code

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}


variable {P : Code K A L g} {ι : Type} {R : ι → Code K A L g} {exit : P.D → Option ι}
  {back : (i : ι) → (R i).D → Option P.D}

/-- **The UB-tolerant step obligations of the loop glue.** -/
theorem loopGlue_stepsU (hP : ∀ d, exit d = none → P.StepAtU d)
    (hR : ∀ i d, back i d = none → (R i).StepAtU d) (hglue : Handoff P R exit)
    (hback : Back P R back) (hinit : ∀ i, back i (R i).init = none) :
    ∀ d, (loopGlue P R exit back).StepAtU d := by
  intro d
  cases d with
  | inl d =>
    by_cases hx : exit d = none
    · have hs := hP d hx
      refine ⟨fun hinv => hs.site hinv.1, ?_⟩
      intro t e u ins hat hinv hc hf
      rcases hs.step ins hat hinv.1 hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | ⟨hn, hd⟩
      · exact .inl (.inl (by show (P.next d e).map _ = _; rw [hn]; rfl))
      · exact .inl (.inr ⟨enter P R exit d', t', by show (P.next d e).map _ = _; rw [hn]; rfl,
          hl, hg.imp (good_enter_loop hglue hinit) id⟩)
      · exact .inr ⟨by show (P.next d e).map _ = _; rw [hn]; rfl, hd⟩
    · exact ⟨fun hinv => absurd hinv.2 hx, fun _ _ hinv => absurd hinv.2 hx⟩
  | inr s =>
    obtain ⟨i, d⟩ := s
    by_cases hb : back i d = none
    · have hs := hR i d hb
      refine ⟨fun hinv => hs.site hinv.1, ?_⟩
      intro t e u ins hat hinv hc hf
      rcases hs.step ins hat hinv.1 hc hf with (hn | ⟨d', t', hn, hl, hg⟩) | ⟨hn, hd⟩
      · exact .inl (.inl (by show ((R i).next d e).map _ = _; rw [hn]; rfl))
      · exact .inl (.inr ⟨backEnter P R exit back i d', t',
          by show ((R i).next d e).map _ = _; rw [hn]; rfl, hl,
          hg.imp (good_backEnter hglue hback hinit) id⟩)
      · exact .inr ⟨by show ((R i).next d e).map _ = _; rw [hn]; rfl, hd⟩
    · exact ⟨fun hinv => absurd hinv.2 hb, fun _ _ hinv => absurd hinv.2 hb⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! Tensor copies target the shared memory of the issuing CTA. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

/-- A tensor copy to the CTA's own shared memory without multicast. -/
@[expose] def localCopyOp : Op → Bool
  | .cpTensor false _ _ _ _ _ _ _ none _ _ => true
  | _ => false

/-- **Every tensor copy of the code is a local copy.** -/
theorem kernel_copy_local :
    OpPcsFast kernel.code (fun op => tensorOp op && !localCopyOp op) [] = true := by
  decide +kernel

/-- The destination of a tensor copy without cluster addressing is in the thread's own CTA. -/
theorem tensorLoadCopy_base {L : Launch} {g : Nat} {t : TState} {grp : Bool} {dst mb : Nat}
    {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode} {a : Nat}
    {s : TensorCopy.Spec}
    (h : tensorLoadCopy L g t false grp dst off map cs mb moff lm = .ok (a, s)) :
    s.sharedBase.cta = g / L.block := by
  unfold tensorLoadCopy at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    Bool.false_eq_true, ↓reduceIte] at h
  repeat' (first | split at h | (cases h; done))
  all_goals (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h)
  all_goals exact (sharedEffAddr_local ‹sharedEffAddr L g t false dst off = .ok _›).2

/-- **The shared base of a local copy's issue is in its issuer's CTA.** -/
theorem fires_copy_base {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hl : localCopyOp op = true)
    (hf : Fires pc (eventTmpl A L g t op) e o) {a : Nat} {s : TensorCopy.Spec}
    (hk : e.kind = .tensorIssue a s) : s.sharedBase.cta = g / L.block := by
  cases op with
  | cpTensor cl grp dst off map cs mb moff mc mode pol =>
    cases cl
    · cases mc
      · simp only [eventTmpl, tensorTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at hf
        cases hp : cachePolicyRead L g t pol with
        | error f =>
          simp only [hp, ofExec, Fires] at hf
          rw [hf.1] at hk
          cases hk
        | ok u =>
          simp only [hp] at hf
          cases hc : tensorLoadCopy L g t false grp dst off map cs mb moff mode with
          | error f =>
            simp only [hc, ofExec, Fires] at hf
            rw [hf.1] at hk
            cases hk
          | ok p =>
            obtain ⟨a', s'⟩ := p
            simp only [hc] at hf
            split at hf
            · simp only [ofExec, Fires] at hf
              rw [hf.1] at hk
              cases hk
              exact tensorLoadCopy_base hc
            · simp only [ofExec, Fires] at hf
              rw [hf.1] at hk
              cases hk
      · simp [localCopyOp] at hl
    · simp [localCopyOp] at hl
  | _ => simp [localCopyOp] at hl

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The Tensor Memory words that stores, copies and shifts leave are 4 bytes wide

A `tcgen05.st` of the program never has the packed 16-bit shape (a static scan), so it stores
4-byte values (`tcSt_value_bytes_of_scan`); a `tcgen05.cp` word is four bytes (`cpWord_bytes`);
the program issues no `tcgen05.shift` (a static scan). So every Tensor Memory write leaves a
4-byte word as soon as the MMA results do (`tmem_words`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.V5.Cert TcMma
open PTX.Kernels.InklingRelDecode

variable {l : Launch} {m : Mem0} {X : Execution}

private theorem notPackedCode : kernel.code.all (fun i => notPackedTcSt i.op) = true := by
  decide +kernel

private theorem noShiftCode : kernel.code.all (fun ins => !tcShiftOp ins.op) = true := by
  decide +kernel

/-- **A copy's word is four bytes wide.** -/
theorem cpWord_bytes {c : TcCopy.Spec} {bytes : List (Option Byte)} {row col : Nat} {v : Value}
    (h : TcCopy.cpWord c bytes row col = some v) : v.bytes = 4 :=
  PTX.V5.Cert.cpWord_bytes h

/-- **A store's value is four bytes wide.** -/
theorem tcSt_value_bytes (hX : Consistent l kernel Assumptions.all m X) {st : EvId} {a : Nat}
    {vals : List Value} {sh : TcShape} (hs : X.TSt st a vals sh) {v : Value} (hv : v ∈ vals) :
    v.bytes = 4 :=
  tcSt_value_bytes_of_scan hX notPackedCode hs hv

/-- An MMA cell of kind `f16` with bf16 inputs and an f32 accumulator is evaluated by the ideal
real rule (`idealArith`, the first assumption), whose results are f32 words. -/
theorem eval_bytes {d : Descriptor} (hk : d.kind = .f16 .bf16 .f32) {acc : Bool}
    {a b : List (Option Byte)} {old : Option Value} {row col : Nat} {v : Value}
    (h : eval Assumptions.all d acc a b old row col = .ok v) : v.bytes = 4 := by
  simp only [eval, hk, Assumptions.all, Assumptions.idealArith, Assumption.idealReal,
    List.findSome?_cons, List.mem_cons, List.not_mem_nil, or_false, ↓reduceIte,
    Option.getD_some] at h
  simp only [Assumption.execIdealMma, hk, bind, Except.bind, pure, Except.pure] at h
  repeat' (first | split at h | cases h)
  all_goals rfl

/-- **The MMA results are 4-byte words** when every MMA has kind `f16` with an f32
accumulator. -/
theorem result_bytes
    (hkind : ∀ i d s acc mask, X.MmaIssue i d s acc mask → s.descriptor.kind = .f16 .bf16 .f32) :
    ∀ s cell v, Result l Assumptions.all X s cell v → v.bytes = 4 := by
  intro s cell v h
  cases h with
  | overwrite hi _ _ he => exact eval_bytes (hkind _ _ _ _ _ hi) he
  | accumulate hi _ _ _ _ he => exact eval_bytes (hkind _ _ _ _ _ hi) he
  | accumulateStored hi _ _ _ _ he => exact eval_bytes (hkind _ _ _ _ _ hi) he

/-- **Every Tensor Memory write leaves a 4-byte word**, given that every MMA has kind `f16` with
an f32 accumulator. -/
theorem tmem_words (hX : Consistent l kernel Assumptions.all m X)
    (hkind : ∀ i d s acc mask, X.MmaIssue i d s acc mask → s.descriptor.kind = .f16 .bf16 .f32) :
    ∀ s cell v, Wrote l Assumptions.all X s cell v → v.bytes = 4 := by
  intro s cell v h
  rcases h with h | ⟨a, vals, sh, j, hs, hj, -⟩ |
    ⟨c, k, cta, ops, row, col, lane, h1, h2, h3, h4, h5, h6, h7, hw⟩ | ⟨-, -, ⟨⟨sp, hsp, -⟩, -⟩, -⟩
  · exact result_bytes hkind s cell v h
  · exact tcSt_value_bytes hX hs (List.mem_of_getElem? hj)
  · exact cpWord_bytes hw
  · obtain ⟨pc, he⟩ := hsp
    exact (no_shift_of_code hX noShiftCode he sp rfl).elim

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.MBarrier PTX.MbarRing

/-- A single producer's arrival events cover every completed phase. This needs
only its unit-object history and fault-free records, independently of its consumers. -/
theorem unit_phase_le {K A L m X l g δ st} (hX : Consistent L K A m X)
    (o : Unit.Obj X l 1 (fun _ => g) δ) (free : ∀ r ∈ X.objects l, r.fault=none)
    (hs : stateBefore (X.objects l) (X.objects l).length=some st) :
    st.phase≤arrivals l (X.tr g) := by
  have units : arrivalUnits (X.objects l) = (X.objects l).countP (Unit.unitsOf g) := by
    rw [arrivalUnits_eq_length (fun r hr c tx _ ha =>
      (o.arrive_rec (List.mem_iff_getElem?.mp hr).choose_spec ha).1),
      ←List.countP_eq_length_filter]
    apply List.countP_congr
    intro r hr
    by_cases counted : countedArrive r=true
    · obtain ⟨_,c,tx,act⟩ := countedArrive_iff.mp counted
      obtain ⟨_,_,_,j,_,_,id,_⟩ := o.arrive_rec (List.mem_iff_getElem?.mp hr).choose_spec act
      simp only [Unit.unitsOf,counted,objectThreadSelected_iff.mpr ⟨j,id⟩,Bool.true_and]
    · simp [Unit.unitsOf,Bool.eq_false_iff.mpr counted]
  have ⟨pending,account⟩ := ((X.objects_checked hX l).accounted o.noInval le_rfl).2 st hs
  rw [PairTmaRing.expected_of_init hX o.init o.noInval hs] at pending account
  rw [unitsBefore,List.take_length,units,Unit.unitsOf_eq_arrivals hX free] at account
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.TcMma

/-- The 16-bit zero reads as the bf16 number 0. -/
theorem valFloat_bf16_zero : valFloat .bf16 (.bits 16 (BitVec.ofNat 64 0)) = .ok 0 := by
  have h : FloatFmt.bf16.layout.decode 0 = some (.zero false) := by
    simp [FloatFmt.layout, Layout.decode, Layout.fieldVal]
  have hc : classify .bf16 (.bits 16 (BitVec.ofNat 64 0)) = .ok (.zero false) := by
    simpa [FloatFmt.bytes] using classify_bits (fmt := .bf16) (n := 0) (by norm_num) h
  rw [valFloat_of_classify (fmt := .bf16) (x := .zero false) (by intro f y hh; cases hh) hc]
  simp [FVal.finite, pure, Except.pure]

/-- **An element whose two bytes are a half of the 32-bit zero is the bf16 number 0.** -/
theorem zero_elem {o : FloatFmt} {op : Operand} {bytes : List (Option Byte)} {row k p : Nat}
    (hp : p = 0 ∨ p = 2)
    (h0 : bytes[2 * (row * 16 + k)]? = some (some (.bits 32 (BitVec.ofNat 64 0), p)))
    (h1 : bytes[2 * (row * 16 + k) + 1]? = some (some (.bits 32 (BitVec.ofNat 64 0), p + 1))) :
    Assumption.idealMmaElement (.f16 .bf16 o) op bytes row k = .ok 0 := by
  have hb : elementBytes (.f16 .bf16 o) bytes row k =
      [some (.bits 32 (BitVec.ofNat 64 0), p), some (.bits 32 (BitVec.ofNat 64 0), p + 1)] := by
    rw [← take_two h0 h1]
    simp [elementBytes, Kind.k, Kind.width, Nat.mul_comm]
  have hr : rebuild 1 [some ((Value.bits 32 (BitVec.ofNat 64 0)), p),
      some ((Value.bits 32 (BitVec.ofNat 64 0)), p + 1)] = .ok (.bits 16 (BitVec.ofNat 64 0)) := by
    rcases hp with rfl | rfl <;>
      simp [rebuild, rebuild.halves, rebuildBits, littleEndianBits, byteBits, intByte,
        Value.bitPattern, Value.bytes, Value.toBytes, Value.byteAt] <;> rfl
  unfold Assumption.idealMmaElement
  dsimp only
  rw [hb, hr]
  exact valFloat_bf16_zero

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

/-- Before a later event the issuer's completed full-mask shuffles are also present
in each live peer. A peer with a next-event witness cannot satisfy the mask by an exit. -/
public theorem shuffle_credit {L K A m X g h k e ev} (hX : Consistent L K A m X)
    (hw : SameWarp L g h) (hn : Sched.NextEv L K A m X g e) (he : X.get (h,k)=some ev) :
    ((X.tr h).take k).countP Execution.isShfl ≤ (X.tr g).countP Execution.isShfl := by
  by_contra! lt
  let c := (X.tr g).countP Execution.isShfl
  have count := countP_take_mono Execution.isShfl (X.tr h)
    (List.getElem?_eq_some_iff.mp he).1.le
  rw [List.take_length] at count
  dsimp only at count
  obtain ⟨b,hb⟩ := Step.exists_shflK (X := X)
    (show c+1≤(X.tr h).countP Execution.isShfl by dsimp [c]; omega)
  obtain ⟨⟨_,_,_,_,_,_,_,get⟩,nb⟩ := id hb
  have b_lt := pos_before nb lt
  have ready : Ready L X (h,b) := hX.dependency.ready _ (by simp [Returned,get,Kind.resume])
  have lane : laneOf L g<32 := Nat.mod_lt _ (by decide)
  have need := maskNeeds_mem L shflClass X (h,b) get rfl lane
    (Nat.testBit_two_pow_sub_one 32 _ ▸ decide_eq_true lane)
  have need' : Need.node (fun t => ∃ j, t=.thread (warpLane L h (laneOf L g),j) ∧
      MaskWait L shflClass X (warpLane L h (laneOf L g),j) (h,b)) ∈ Needs L X (h,b) := by
    simpa only [Needs,get,KindNeeds] using need
  obtain ⟨_,_,j,rfl,mask⟩ := ready _ need'
  rw [Step.warpLane_of_sameWarp (sameWarp_symm hw)] at mask
  obtain ⟨_,_,_,_,atb,hj⟩ := mask
  obtain ⟨rfl,sh⟩ := (maskK_shflClass _ _ _ _).mp atb.1
  rcases hj with vote|⟨_,ex⟩
  · obtain ⟨_,⟨⟨_,_,_,_,_,_,_,hj⟩,ord⟩⟩ := (maskK_shflClass _ _ _ _).mp vote.1
    have num := sh.2.symm.trans nb
    have next := countP_take_succ (p := Execution.isShfl) hj rfl
    have len := (List.getElem?_eq_some_iff.mp hj).1
    have max := countP_take_mono Execution.isShfl (X.tr g) (Nat.succ_le_of_lt len)
    rw [List.take_length] at max
    dsimp only at next max ord
    dsimp [c] at num
    change ((X.tr g).take (j+1)).countP Execution.isShfl ≤ (X.tr g).countP Execution.isShfl at max
    exact (Nat.not_lt_of_ge max) (by omega)
  · obtain ⟨p,exit,_⟩ := (maskExitK_shflClass _ _ _ _).mp ex
    obtain ⟨Y,hY,pref,later⟩ := hn
    have len := (List.getElem?_eq_some_iff.mp exit).1
    have keep : Y.get (g,j)=some ⟨p,.exit⟩ := by
      change (Y.tr g)[j]?=_
      change (X.tr g)[j]?=_ at exit
      rw [←pref,List.getElem?_take,ite_eq_left len] at exit
      exact exit
    have last := Execution.exit_last hY hw.1.1 keep
    have more := (List.getElem?_eq_some_iff.mp later).1
    dsimp only at len more last
    omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end
