-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Core.Tmpl
import Lemmas.V5.Step.Matrix
public import Lemmas.V5.Domain.Ops
public import Lemmas.V5.Progress.Warp
public import Lemmas.V5.Domain.Trace
public import Lemmas.V5.NotEvent
public import Lemmas.V5.Machine
public import Lemmas.Isa.Tmpl
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.V5.Kernel.Descent
public import Lemmas.Tmem.PairProtocol
public import Kernels.InklingRelDecode.Spec
import Kernels.InklingRelDecode.Proof.Lib.Frame5
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Frame
public import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Lemmas.V5.Cert.SymExec
import Kernels.InklingRelDecode.Proof.Ref.Mma
public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Core.Async.Tensor.TensorSwizzle
public import Lemmas.Protocol.CountNth
public import Lemmas.V5.Kernel.Next
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Mathlib.Tactic.IntervalCases
import Lemmas.Step.CommitOrderExtend
public import Core.Thread.Access
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Havoc
import Kernels.InklingRelDecode.Proof.Ref.EpiFloatExecV5

/-! ## Lib.TcOperands -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.TcOperands
open PTX PTX.V5.Core
open PTX.V5.Domain (isTcData)

variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState}

/-- Invert a store event to the Core store template, ignoring any preceding load wait. -/
private theorem fires_tcSt_core {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {ta pc : Nat} {ss : List Opnd} {sh : TcShape} {a : Nat} {vs : List Value} {shape : TcShape}
    {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t (.tcSt ta ss sh)) e o)
    (hk : e.kind = .tc (.st a vs shape)) :
    ∃ u, (u = t ∨ u = { t with sub := 0 }) ∧
      Fires pc (tcTmpl L g u (.tcSt ta ss sh)) e o := by
  simp only [eventTmpl, tcStTmpl] at hf
  split at hf
  · split at hf
    · split at hf
      · rw [hf.1] at hk
        cases hk
      · rw [hf.1] at hk
        cases hk
    · exact ⟨{ t with sub := 0 }, .inr rfl, hf⟩
  · exact ⟨t, .inl rfl, hf⟩

/-- An unpacked store reads one value per source operand. -/
theorem store_operands {ta a pc : Nat} {ss : List Opnd} {sh sh' : TcShape}
    {e : Event} {o : Option TState} {vals : List Value}
    (hsh : ∀ s, sh ≠ .packed16 s)
    (hf : Fires pc (eventTmpl A L g t (.tcSt ta ss sh)) e o)
    (hk : e.kind = .tc (.st a vals sh')) :
    List.Forall₂ (fun op v => readValue L g t 32 op = .ok v) ss vals := by
  obtain ⟨u, step, fire⟩ := fires_tcSt_core hf hk
  rw [tcTmpl_tcSt_plain hsh] at fire
  cases ha : readBits L g u 32 (.reg ta) <;> cases hm : ss.mapM (readValue L g u 32) <;>
    simp only [ofExec, ha, hm, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at fire <;>
    split_ifs at fire <;> simp only [Fires] at fire <;> rw [fire.1] at hk <;>
    simp only [reduceCtorEq, Kind.tc.injEq, TcKind.st.injEq] at hk
  rw [← hk.2.1]
  have read : readValue L g u 32 = readValue L g t 32 := by
    rcases step with rfl | rfl
    · rfl
    · funext op
      cases op <;> rfl
  rw [read] at hm
  exact V5.Step.mapM_ok_iff.mp hm

theorem fires_tcSt_valsAny {ta a pc : Nat} {ss : List Opnd} {sh sh' : TcShape}
    {e : Event} {o : Option TState} {vals : List Value}
    (hsh : ∀ s, sh ≠ .packed16 s)
    (hf : Fires pc (eventTmpl A L g t (.tcSt ta ss sh)) e o)
    (hk : e.kind = .tc (.st a vals sh')) :
    vals.length = ss.length ∧
      ∀ i (hi : i < vals.length) r, ss[i]? = some (.reg r) → t.regs r = some vals[i] := by
  have hr := store_operands hsh hf hk
  refine ⟨hr.length_eq.symm, fun i hi r hs => ?_⟩
  have hj : i < ss.length := by rw [hr.length_eq]; exact hi
  have read := hr.get hj hi
  have hreg : ss[i] = .reg r := by
    simpa only [List.getElem?_eq_getElem hj, Option.some.injEq] using hs
  change readValue L g t 32 ss[i] = .ok vals[i] at read
  rw [hreg] at read
  simp only [readValue, readReg] at read
  cases h : t.regs r <;> simp_all [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

theorem fires_tcSt_word {ta a pc : Nat} {ss : List Opnd} {sh sh' : TcShape}
    {e : Event} {o : Option TState} {vals : List Value}
    (hsh : ∀ s, sh ≠ .packed16 s)
    (hf : Fires pc (eventTmpl A L g t (.tcSt ta ss sh)) e o) (hk : e.kind = .tc (.st a vals sh'))
    {p r : Nat} {v : Value} (hs : ss[p]? = some (.reg r)) (hv : t.regs r = some v) :
    vals[p]? = some v := by
  obtain ⟨hl, hr⟩ := fires_tcSt_valsAny hsh hf hk
  have hi : p < vals.length := hl.symm ▸ (List.getElem?_eq_some_iff.mp hs).1
  rw [List.getElem?_eq_getElem hi]
  exact (hr p hi r hs).symm.trans hv

/-- **The event of a Tensor Memory load**, at a site no assumption selects with `tcLdWait`. -/
theorem fires_tcLd_kind {ds : List Nat} {ta : Nat} {sh : TcShape} {pc : Nat}
    {e : Event} {o : Option TState}
    (hsh : ∀ s, sh ≠ .packed16 s)
    (hf : Fires pc (eventTmpl A L g t (.tcLd ds ta sh)) e o)
    (hw : A.any (·.tcLdWait t.pc) = false) (hu : ∀ f, e.kind ≠ .ub f) :
    ∃ a vals, vals.length = ds.length ∧ e = ⟨pc, .tc (.ld a vals sh)⟩ := by
  rw [eventTmpl_tcLd_noWait hw, tcTmpl_tcLd_none hsh] at hf
  cases ha : readBits L g t 32 (.reg ta) with
  | error f =>
    simp [ofExec, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hf
    split_ifs at hf <;> simp only [Fires] at hf <;>
      (obtain ⟨rfl, -⟩ := hf; exact absurd rfl (hu _))
  | ok a =>
    simp [ofExec, ha, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hf
    split_ifs at hf <;> simp only [Fires] at hf
    all_goals first
      | (obtain ⟨rfl, -⟩ := hf; exact absurd rfl (hu _))
      | (obtain ⟨vals, hl, rfl, -⟩ := hf; exact ⟨_, vals, hl, rfl⟩)


/-- A store template that reads its address from register `ta` fires the store at the address
that register holds. -/
private theorem fires_tcSt_ofTmpl {L : Launch} {g : Nat} {t : TState}
    {ss : List Opnd} {ta a : Nat} {sh : TcShape} {pc : Nat}
    {e : Event} {o : Option TState} (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32)
    (hd : isTcData e = true)
    (hf : Fires pc (ofExec (do
      unless L.block % 32 = 0 do throw .noRule
      unless sh.countOk ss.length do throw .noRule
      let v ← readBits L g t 32 (.reg ta)
      unless tcDataAddressOk L g sh v.toNat do throw .noRule
      let vals ← ss.mapM (readValue L g t 32)
      unless vals.all (·.bytes = 4) do throw .typeMismatch
      pure (.tc (.st v.toNat vals sh) (next t)))) e o) :
    ∃ vals, e = ⟨pc, .tc (.st a vals sh)⟩ := by
  simp [ofExec, readBits_b32 hr ha, V5.Core.toNat_ofNat_lt (show a < 2 ^ 64 by omega),
    bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hf
  generalize List.mapM (readValue L g t 32) ss = r at hf
  cases r with
  | error x =>
    split_ifs at hf <;> simp only [Fires] at hf <;>
      (obtain ⟨rfl, -⟩ := hf; simp [isTcData] at hd)
  | ok vals =>
    by_cases hb : ∀ x ∈ vals, x.bytes = 4
    · split_ifs at hf <;> dsimp only at hf <;> (try simp only [eq_true hb, ↓reduceIte] at hf) <;>
        simp only [Fires] at hf
      all_goals first
        | (obtain ⟨rfl, -⟩ := hf; exact ⟨vals, rfl⟩)
        | (obtain ⟨rfl, -⟩ := hf; simp [isTcData] at hd)
    · split_ifs at hf <;> dsimp only at hf <;>
        (try simp only [eq_false hb, ↓reduceIte] at hf) <;>
        simp only [Fires] at hf <;>
      (obtain ⟨rfl, -⟩ := hf; simp [isTcData] at hd)

/-- A data event of a Tensor Memory store, at a site with no implicit wait, is the store at the
address its register holds, with the shape of the instruction. -/
theorem fires_tcSt_addr {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {ss : List Opnd} {ta : Nat} {sh : TcShape} {a pc : Nat} {e : Event} {o : Option TState}
    (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32)
    (hf : Fires pc (eventTmpl A L g t (.tcSt ta ss sh)) e o) (hd : isTcData e = true)
    (hnp : ∀ s, sh ≠ .packed16 s) (hw : A.any (·.tcStWaitLd t.pc) = false) :
    ∃ vals, e = ⟨pc, .tc (.st a vals sh)⟩ := by
  rw [eventTmpl_tcSt_noWait hw, tcTmpl_tcSt_plain hnp] at hf
  exact fires_tcSt_ofTmpl hr ha hd hf

/-- A Tensor Memory store wait fires its event, in a block of whole warps. -/
theorem fires_tcWaitSt_kind {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {pc : Nat}
    {e : Event} {o : Option TState} (hb : L.block % 32 = 0)
    (hf : Fires pc (eventTmpl A L g t .tcWaitSt) e o) : e = ⟨pc, .tc .waitSt⟩ := by
  simp only [eventTmpl, tcTmpl, hb, ofExec, pure, Except.pure, ↓reduceIte] at hf
  exact hf.1


/-- A Tensor Memory load template of `n` values of shape `sh` that reads its address from register
`ta` fires the load of `n` values at the address that register holds. -/
private theorem fires_tcLd_ofTmpl {L : Launch} {g : Nat} {t : TState}
    {ds : List Nat} {ta a n : Nat} {sh : TcShape} {k : List Value → TState} {pc : Nat} {e : Event}
    {o : Option TState} (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32) (hd : isTcData e = true)
    (hf : Fires pc (ofExec (do
      unless L.block % 32 = 0 do throw .noRule
      unless sh.countOk ds.length do throw .noRule
      let v ← readBits L g t 32 (.reg ta)
      unless tcDataAddressOk L g sh v.toNat do throw .noRule
      pure (.tcLd v.toNat n sh k))) e o) :
    ∃ vals, vals.length = n ∧ e = ⟨pc, .tc (.ld a vals sh)⟩ := by
  simp [ofExec, readBits_b32 hr ha, V5.Core.toNat_ofNat_lt (show a < 2 ^ 64 by omega),
    bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hf
  split_ifs at hf <;> simp only [Fires] at hf
  all_goals first
    | (obtain ⟨rfl, -⟩ := hf; simp [isTcData] at hd)
    | (obtain ⟨vals, hl, rfl, -⟩ := hf; exact ⟨vals, hl, rfl⟩)

/-- A data event of a Tensor Memory load, at a site with no implicit wait, is the load at the
address its register holds. -/
theorem fires_tcLd_addr {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {ds : List Nat} {ta : Nat} {sh : TcShape} {a pc : Nat} {e : Event} {o : Option TState}
    (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32)
    (hf : Fires pc (eventTmpl A L g t (.tcLd ds ta sh)) e o) (hd : isTcData e = true)
    (hw : A.any (·.tcLdWait t.pc) = false) :
    ∃ vals, e = ⟨pc, .tc (.ld a vals sh)⟩ := by
  rw [eventTmpl_tcLd_noWait hw] at hf
  cases sh with
  | s32x32b | s16x64b | s16x128b | s16x256b | s16x32bx2 n =>
    rw [tcTmpl_tcLd_none (by intro s hs; cases hs)] at hf
    obtain ⟨vals, -, he⟩ := fires_tcLd_ofTmpl hr ha hd hf
    exact ⟨vals, he⟩
  | packed16 s =>
    simp only [tcTmpl] at hf
    obtain ⟨vals, -, he⟩ := fires_tcLd_ofTmpl (n := 2 * ds.length) (sh := .packed16 s)
      (k := fun vals => ldResult (next t) ds none (TcPack16.pack vals)) hr ha hd hf
    exact ⟨vals, he⟩

end PTX.Kernels.InklingRelDecode.Proof.TcOperands

end
end

/-! ## Lib.WarpShape5 -/

section

public section

/-! # An instruction's warp collective, and its static part (V5)

The facts of `Lemmas/Flow/NotWarpColl.lean` the kernel uses, over the V5 warp collectives
(`V5.Progress.isWarpColl`, `V5.Progress.CollShape`): a warp collective is fired only by a warp
instruction (`warp_of_coll`, from `V5.fires_eventClass`), and when the operands of the static part
are immediates, the static part is a function of the instruction (`opShapeV`, `warpOp_tmplV`). -/

namespace PTX.Kernels.InklingRelDecode.Proof

open PTX PTX.V5.Progress

/-- Whether an operation is a warp instruction. -/
@[expose] def isWarpInstruction : Op → Bool
  | .warp _ => true
  | _ => false

/-- The value of an immediate 32-bit operand. -/
@[expose] def immNat : Opnd → Option Nat
  | .imm v => some (truncBits 32 (BitVec.ofInt 64 v)).toNat
  | _ => none

/-- The static part of a warp instruction with immediate operands. -/
@[expose] def opShapeV : Op → Option CollShape
  | .warp w => match w.kind, w.srcs, w.mask with
    | .shfl m, [_, b, c], _ => match immNat b, immNat c with
      | some b', some c' => some (.shfl m b' c')
      | _, _ => none
    | .elect, _, some mask => (immNat mask).map .elect
    | .barWarp, _, some mask => (immNat mask).map .warpBar
    | .vote .ballot _, _, some mask => (immNat mask).map .vote
    | _, _, _ => none
  | _ => none

theorem readBits_immNat {L : Launch} {g : Nat} {t : TState} {o : Opnd} {x : BitVec 64} {n : Nat}
    (h : readBits L g t 32 o = .ok x) (hi : immNat o = some n) : x.toNat = n := by
  cases o <;> simp [immNat] at hi
  simp only [readBits, pure, Except.pure, Except.ok.injEq] at h
  rw [← hi, ← h]

/-- **The static part of a warp instruction's template** is the instruction's. -/
theorem warpTmpl_shapeV {L : Launch} {g : Nat} {t : TState} {w : WarpInstr} {s s' : CollShape}
    (hs : opShapeV (.warp w) = some s) (hm : tmplShape (warpTmpl L g t w) = some s') :
    s' = s := by
  unfold warpTmpl at hm
  split at hm
  · rename_i m d p a b c mask hr hk hd hsr hmk
    simp only [opShapeV, hk, hsr] at hs
    unfold shflTmpl at hm
    split at hm
    · rename_i x1 x2 x3 x4 e1 e2 e3 e4
      split at hm
      · split at hm
        · simp only [tmplShape, Option.some.injEq] at hm
          cases hb : immNat b <;> cases hc : immNat c <;> simp [hb, hc] at hs
          rw [← hm, ← hs, readBits_immNat e3 hb, readBits_immNat e4 hc]
        · cases hm
      · cases hm
    all_goals cases hm
  · rename_i neg d a mask hr hk hd hsr hmk
    simp only [opShapeV, hk, hmk] at hs
    unfold voteTmpl at hm
    split at hm
    · rename_i x1 x2 e1 e2
      split at hm
      · simp only [tmplShape, Option.some.injEq] at hm
        cases hb : immNat mask <;> simp [hb] at hs
        rw [← hm, ← hs, readBits_immNat e1 hb]
      · cases hm
    all_goals cases hm
  · unfold voteModeTmpl at hm
    split at hm
    · split at hm
      · split at hm <;> cases hm
      · cases hm
    all_goals cases hm
  · unfold reduxTmpl at hm
    repeat' split at hm
    all_goals cases hm
  · unfold matchTmpl at hm
    repeat' split at hm
    all_goals cases hm
  · simp [activemaskTmpl, tmplShape] at hm
  · rename_i d p mask hr hk hd hsr hmk
    simp only [opShapeV, hk, hmk] at hs
    unfold electTmpl at hm
    split at hm
    · cases hm
    · rename_i x1 e1
      split at hm
      · simp only [tmplShape, Option.some.injEq] at hm
        cases hb : immNat mask <;> simp [hb] at hs
        rw [← hm, ← hs, readBits_immNat e1 hb]
      · cases hm
  · rename_i mask hr hk hd hsr hmk
    simp only [opShapeV, hk, hmk] at hs
    unfold warpBarTmpl at hm
    split at hm
    · cases hm
    · rename_i x1 e1
      split at hm
      · simp only [tmplShape, Option.some.injEq] at hm
        cases hb : immNat mask <;> simp [hb] at hs
        rw [← hm, ← hs, readBits_immNat e1 hb]
      · cases hm
  · cases hm

/-- The template at a warp instruction with a static part. -/
theorem warpOp_tmplV {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {s : CollShape} (hs : opShapeV op = some s) :
    (∃ f, eventTmpl A L g t op = .ub f) ∨ tmplShape (eventTmpl A L g t op) = some s := by
  cases op <;> simp only [opShapeV, reduceCtorEq] at hs
  rename_i w
  rcases V5.Domain.eventTmpl_opTmpl (A := A) (L := L) (g := g) (t := t) (.warp w) with hf | hm
  · exact .inl hf
  · right
    have key : ∃ s', tmplShape (eventTmpl A L g t (.warp w)) = some s' := by
      simp only [V5.Domain.OpEv] at hm
      cases hk : w.kind <;> simp only [hk] at hm
      case shfl | elect | barWarp =>
        all_goals first
          | (obtain ⟨_, _, _, _, _, hm⟩ := hm; rw [hm]; exact ⟨_, rfl⟩)
          | (obtain ⟨_, _, hm⟩ := hm; rw [hm]; exact ⟨_, rfl⟩)
      case vote md neg =>
        cases md <;> simp only at hm
        case ballot => obtain ⟨_, _, _, hm⟩ := hm; rw [hm]; exact ⟨_, rfl⟩
        all_goals simp [hk] at hs
      all_goals simp [hk] at hs
    obtain ⟨s', hs'⟩ := key
    rw [hs', warpTmpl_shapeV (L := L) (g := g) (t := t) hs hs']

/-- The class of a warp collective's kind. -/
private theorem class_of_coll {c : V5.EventClass} {e : Event} (hc : isWarpColl e = true)
    (h : V5.EventInClass c e.kind) :
    c = .shfl ∨ c = .elect ∨ c = .warpBar ∨ c = .vote := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp only [isWarpColl, Bool.false_eq_true] at hc <;>
    cases c <;> simp_all [V5.EventInClass]

/-- An instruction of a warp-collective class is a warp instruction. -/
private theorem warp_of_class {op : Op}
    (h : V5.opEventClass op = .shfl ∨ V5.opEventClass op = .elect ∨
      V5.opEventClass op = .warpBar ∨ V5.opEventClass op = .vote) : ∃ w, op = .warp w := by
  cases op
  case warp w => exact ⟨w, rfl⟩
  case mem a => cases ha : a.kind <;> simp [V5.opEventClass, ha] at h
  case fence f => cases f <;> simp [V5.opEventClass] at h
  all_goals simp [V5.opEventClass] at h

/-- **A warp collective is fired only by a warp instruction.** -/
theorem warp_of_coll {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState} {op : Op}
    {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    (hc : isWarpColl e = true) : ∃ w, op = .warp w :=
  warp_of_class (class_of_coll hc (V5.fires_eventClass hf))

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Lib.NoUb5 -/

section

public section

/-! # Templates that are not undefined behaviour, and event shapes (`Lib/NoUb5.lean`)

Small facts about instruction templates over the native V5 vocabulary: the immediate-operand
barrier and the 512-column deallocation are not undefined behaviour, the event an instruction other
than an exit fires either continues the thread or is undefined behaviour (`shape_cont`), and a
plain load fires a read (`fires_accessLoad` and `read_live`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.NoUb5
open PTX PTX.V5 PTX.V5.Core

noncomputable section

variable {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState}

theorem readBits_bits {w r n : Nat} {x : BitVec 64} (hr : t.regs r = some (.bits n x)) :
    readBits L g t w (.reg r) = .ok (truncBits w x) := by
  simp [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]

theorem barSync_imm_ok {id : Nat} {al : Bool} (hid : id < 16) (f : Fault) :
    eventTmpl A L g t (.barSync (.imm id) al) ≠ .ub f := by
  have hid' : (truncBits 32 (BitVec.ofInt 64 (id : Int))).toNat = id := by
    simp [truncBits]; omega
  simp only [eventTmpl, barTmpl, readBits, pure, Except.pure, hid']
  simp [show ¬ 16 ≤ id by omega]

theorem tcDealloc_imm_ok {grp : CtaGroup} {ra n : Nat} {x : BitVec 64}
    (hb : L.block % 32 = 0) (hra : t.regs ra = some (.bits n x)) (f : Fault) :
    eventTmpl A L g t (.tcDealloc grp (.reg ra) (.imm 512)) ≠ .ub f := by
  simp only [eventTmpl, tcTmpl, readBits_bits hra, hb, bind, Except.bind, pure, Except.pure]
  have h : readBits L g t 32 (.imm 512) = .ok (BitVec.ofNat 64 512) := rfl
  rw [h]
  simp [Tmem.validColumns, ofExec]

theorem fires_pc {m : Tmpl} {e : Event} {o : Option TState} (h : Fires pc m e o) : e.pc = pc := by
  cases m <;> simp only [Fires] at h <;> aesop

/-- The event of an instruction other than an exit: one that continues the thread, or undefined
behaviour. -/
theorem shape_cont {P : Event → Prop} {op : Op} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o)
    (hop : op ≠ .ret ∧ op ≠ .exit) (hs : ∀ u, Fires pc (eventTmpl A L g t op) e (some u) → P e)
    (hub : ∀ f, P ⟨pc, .ub f⟩) : P e := by
  cases o with
  | some u => exact hs u hf
  | none =>
    have hpc := fires_pc hf
    rcases fires_none_ends hf with ⟨f, hk⟩ | hk
    · obtain ⟨epc, k⟩ := e
      simp only at hk hpc
      subst hk hpc
      exact hub f
    · rcases PTX.V5.Domain.fires_exit_op hf hk with h | h
      · exact absurd h hop.1
      · exact absurd h hop.2

/-- After a load that no direct location rule covers and without `.nc`, the thread is in
`afterAccessLoad t a.ext a.elem.width a.regs bs` for the bytes read. -/
theorem fires_accessLoad {u : TState} {a : MemAccess} {e : Event}
    (hk : a.kind = .load) (hnc : a.nc = false) (hsp : a.locSpace? = none)
    (hf : Fires pc (eventTmpl A L g t (.mem a)) e (some u)) :
    ∃ r bs, e = ⟨pc, .rd r bs⟩ ∧ u = afterAccessLoad t a.ext a.elem.width a.regs bs := by
  have hnotAtomic : a.rule ≠ some .threadAtomic := by
    rw [MemAccess.rule, hk]
    repeat' split
    all_goals simp_all
  have hacc : Fires pc (accessTmpl A L g t a) e (some u) →
      ∃ r bs, e = ⟨pc, .rd r bs⟩ ∧ u = afterAccessLoad t a.ext a.elem.width a.regs bs := by
    intro hf
    rcases accessTmpl_load (A := A) (L := L) (g := g) (t := t) hk with ⟨f, h⟩ | ⟨r, -, -, h⟩ |
      ⟨r, k, hn, -⟩
    · rw [h] at hf
      exact absurd hf.2 (by simp)
    · rw [h] at hf
      obtain ⟨bs, -, rfl, hu⟩ := hf
      exact ⟨_, bs, rfl, Option.some.inj hu⟩
    · simp [hnc] at hn
  simp only [eventTmpl, memTmpl, hsp] at hf
  split at hf
  · simp_all
  · simp_all
  · split at hf
    · exact hacc hf
    · exact absurd hf.2 (by simp)

/-- A full-mask warp barrier is not undefined behaviour. -/
theorem warpBar_ok {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {ty : Option DType}
    (f : Fault) :
    eventTmpl A L g t (.warp ⟨.barWarp, ty, [], [], some (.imm (-1))⟩) ≠ .ub f := by
  have hm := electMember_full (Nat.mod_lt (g % L.block) (show 0 < 32 by decide))
  simp only [eventTmpl, warpTmpl_barWarp, warpBarTmpl, readBits, pure, Except.pure]
  rw [show (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 4294967295 by decide]
  simp [laneOf, hm]

/-- A full-mask election with an immediate mask is not undefined behaviour. -/
theorem elect_imm_ok {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {dst : Option Nat} {p : Nat} {ty : Option DType} (f : Fault) :
    eventTmpl A L g t (.warp ⟨.elect, ty, [dst, some p], [], some (.imm (-1))⟩) ≠ .ub f := by
  have hm := electMember_full (Nat.mod_lt (g % L.block) (show 0 < 32 by decide))
  simp only [eventTmpl, warpTmpl_elect, electTmpl, readBits, pure, Except.pure]
  rw [show (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 4294967295 by decide]
  simp [laneOf, hm]

/-- A full-mask shuffle of a 32-bit register with immediate lane and clamp is not undefined
behaviour, in a launch of whole warps. -/
theorem shfl_imm_ok {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {mode : ShflMode} {d : Nat} {p : Option Nat} {r : Nat} {b c : Int} {x : BitVec 64}
    (hm : mode = .bfly ∨ mode = .idx) (hb : L.block % 32 = 0)
    (hr : t.regs r = some (.bits 32 x)) (f : Fault) :
    eventTmpl A L g t (.warp { kind := .shfl mode, ty := some (.int .b 32),
                               dsts := some d :: (p.map some).toList,
                               srcs := [.reg r, .imm b, .imm c], mask := some (.imm (-1)) }) ≠
      .ub f := by
  have hrule : WarpInstr.rule { kind := .shfl mode, ty := some (.int .b 32),
                                dsts := some d :: (p.map some).toList,
                                srcs := [.reg r, .imm b, .imm c], mask := some (.imm (-1)) } =
      some .threadShfl := by
    rcases hm with rfl | rfl <;> cases p <;> rfl
  simp only [eventTmpl, warpTmpl, hrule, shflTmpl, readValue, readReg, hr, readBits, pure,
    Except.pure]
  rw [show (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 2 ^ 32 - 1 by decide]
  simp [hb, Value.bytes]

/-- A weak load of an aligned shared symbol has a read template. -/
theorem ldSharedSym_ok {t : TState} {m : MemAccess} {o : Nat} {w : SharedWindow}
    (hk : m.kind = .load) (hsem : m.sem = .weak) (hsp : m.space = some (.shared w))
    (hb : m.addr.base = .sharedSym o) (hnc : m.nc = false)
    (hrule : m.rule = some .threadAccess) (hloc : m.locSpace? = none)
    (hglob : (m.hints.globalOnly || m.vec == 8 || (m.vec == 4 && m.elem.width == 64)) = false)
    (hw : m.elem.width / 8 ≠ 0)
    (hal : wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + o)) m.addr.off %
      (m.elem.width / 8 * m.vec) = 0) (f : Fault) :
    eventTmpl A L g t (.mem m) ≠ .ub f := by
  simp only [eventTmpl]
  unfold memTmpl
  rw [hrule, hloc]
  simp only [ite_true]
  unfold accessTmpl
  rw [hk, accessAcc_of_weak hsem]
  simp only [accessLoc, hsp, hb, hnc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
    Except.pure, elemAcc]
  simp only [Bool.false_or, hglob, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hw, hal,
    ne_eq, not_true_eq_false, or_self]
  intro h
  cases h

/-- After an election the thread's predicate says whether it is the leader. -/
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
      obtain rfl := Option.some.inj hu
      cases dst <;> rfl
    · simp [Fires] at hf

/-- A nonfaulting scalar load fires a read that can be rebuilt as a word. -/
theorem read_live {pc : Nat} {ins : Instr} {a : MemAccess} {t : TState}
    {o : Option TState} {v : Event} (hop : ins.op = .mem a) (hk : a.kind = .load)
    (hnc : a.nc = false) (hsp : a.locSpace? = none)
    (hf : Fires pc (eventTmpl A L g t ins.op) v o) (hu : ∀ f, v.kind ≠ .ub f)
    (rebuilds : ∀ ac bs, v.kind = .rd ac bs → ∃ x, rebuild 3 bs = .ok x) :
    ∃ ac bs, v.kind = .rd ac bs ∧ (rebuild 3 bs).toOption.isSome = true := by
  rw [hop] at hf
  refine shape_cont (P := fun e => (∀ f, e.kind ≠ .ub f) →
    (∀ ac bs, e.kind = .rd ac bs → ∃ x, rebuild 3 bs = .ok x) →
    ∃ ac bs, e.kind = .rd ac bs ∧ (rebuild 3 bs).toOption.isSome = true) hf
    ⟨nofun, nofun⟩ ?_ (fun f hu' => absurd rfl (hu' f)) hu rebuilds
  intro u hf' hu' rebuilds'
  obtain ⟨ac, bs, rfl, -⟩ := fires_accessLoad hk hnc hsp hf'
  obtain ⟨x, hx⟩ := rebuilds' ac bs rfl
  exact ⟨ac, bs, rfl, by rw [hx]; rfl⟩

end
end PTX.Kernels.InklingRelDecode.Proof.NoUb5

end
end

/-! ## Lib.TcDataEvent -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Tmem.Pair
open PTX.V5 (EventInClass fires_eventClass opEventClass)
open PTX.V5.Domain (tcDataOp isTcData fires_tcData_op)

/-- The positions of the program's `tcgen05.ld`, `tcgen05.st` and their waits: the Softmax
loop's eight and the epilogue's two. -/
@[expose] def dataPcs : List Nat := [1265,1298,2260,2261,2328,2329,1009,1010,2607,2608]

private theorem shapes : dataPcs.all (fun p => (kernel.code[p]?).any (fun ins =>
    tcDataOp ins.op)) = true := by decide +kernel

private theorem only : kernel.code.zipIdx.all
    (fun x => !tcDataOp x.1.op || decide (x.2 ∈ dataPcs)) = true := by decide +kernel

private theorem tcData_of_class {op : Op} {e : Event}
    (hop : tcDataOp op = true) (hc : EventInClass (opEventClass op) e.kind)
    (nu : ∀ f, e.kind ≠ .ub f) : isTcData e = true := by
  cases op <;> simp [tcDataOp] at hop
  all_goals
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp [opEventClass, EventInClass] at hc
    case ub f => exact (nu f rfl).elim
    case tc kd => cases kd <;> simp [isTcData] at hc ⊢

/-- **A data event without undefined behaviour is at a data position, and the other way round.** -/
theorem tcdata_event {L m X i e} (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get i = some e) (nu : ∀ f, e.kind ≠ .ub f) :
    isTcData e = decide (e.pc ∈ dataPcs) := by
  obtain ⟨f,bad⟩|⟨t,ins,o,tpc,code,fire⟩ := V5.Core.get_source hX get
  · exact (nu f bad).elim
  cases test : decide (e.pc ∈ dataPcs) with
  | false =>
    cases s : isTcData e with
    | false => rfl
    | true =>
      have op := fires_tcData_op fire s
      have h := List.all_eq_true.mp only (ins,e.pc) (List.mem_zipIdx_iff_getElem?.mpr code)
      simp only [op,Bool.not_true,Bool.false_or] at h
      exact absurd (of_decide_eq_true h) (of_decide_eq_false test)
  | true =>
    have hit := List.all_eq_true.mp shapes e.pc (of_decide_eq_true test)
    rw [code] at hit
    simp only [Option.any_some] at hit
    exact tcData_of_class hit (fires_eventClass fire) nu

/-- **A warp-collective `tcgen05` event without undefined behaviour is a resource operation or at
a data position.** -/
theorem tcColl_event {L m X i e} (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get i = some e) (nu : ∀ f, e.kind ≠ .ub f) :
    isTcColl e = (isTmemOp e || decide (e.pc ∈ dataPcs)) := by
  rw [← tcdata_event hX get nu]
  obtain ⟨pc, k⟩ := e
  cases k <;> simp only [isTcColl, isTmemOp, isTcData, Bool.false_or]
  rename_i k
  cases k <;> simp only [Bool.false_or, Bool.true_or]

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The counts of the data positions before a `tcgen05` event

`tcVec pc i R e` is the list of the numbers of earlier events at the positions of `dataPcs`, in
that order, for a lane about to make a collective `tcgen05` event at `pc`: in round `i` of the
Softmax loop with `R` visits of the optional rendezvous (pc 2326) counted; in the epilogue
(`i` is the launch's loop count); at the deallocation (pc 2851) with `e` the number of the
epilogue's loads. Startup events have no earlier data event. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib

@[expose] def tcVec (pc i R e : Nat) : List Nat :=
  if pc = 1265 then [i,i,R,R,R,R,i,i,0,0]
  else if pc = 1298 then [i+1,i,R,R,R,R,i,i,0,0]
  else if pc = 2260 then [i+1,i+1,R,R,R,R,i,i,0,0]
  else if pc = 2261 then [i+1,i+1,R+1,R,R,R,i,i,0,0]
  else if pc = 2328 then [i+1,i+1,R,R,R-1,R-1,i,i,0,0]
  else if pc = 2329 then [i+1,i+1,R,R,R,R-1,i,i,0,0]
  else if pc = 1009 then [i+1,i+1,R,R,R,R,i,i,0,0]
  else if pc = 1010 then [i+1,i+1,R,R,R,R,i+1,i,0,0]
  else if pc = 2607 then [i,i,R,R,R,R,i,i,0,0]
  else if pc = 2608 then [i,i,R,R,R,R,i,i,1,0]
  else if pc = 2851 then [i,i,R,R,R,R,i,i,e,e]
  else [0,0,0,0,0,0,0,0,0,0]

/-- The positions of the collective `tcgen05` events that have earlier data events. -/
@[expose] def tcVecPcs : List Nat := dataPcs ++ [2851]

theorem tcVec_off {pc i R e : Nat} (h : pc ∉ tcVecPcs) :
    tcVec pc i R e = [0,0,0,0,0,0,0,0,0,0] := by
  simp only [tcVecPcs,dataPcs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    not_or] at h
  unfold tcVec
  obtain ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩,h11⟩ := h
  simp only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,↓reduceIte]

/-- The loop's collective positions. -/
@[expose] def loopTcPcs : List Nat := [1265,1298,2260,2261,2328,2329,1009,1010]

/-- The mandatory rendezvous passed before a Tensor Memory collective of the loop, beyond four per
earlier round and less the two the first round omits: the score load sits before the round's first
one (after both omitted ones in round zero), the accumulator load and store before the third, the
probability store before the last. -/
@[expose] def softPos (pc i : Nat) : Nat :=
  if pc = 1265 then (if i = 0 then 2 else 0) else if pc = 1009 then 3 else 2

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

@[expose] def preloadPcs : List Nat := [211,217,226,231,253,259,268,273,295,301,310,315]

private def workerPcs : List Nat := [2389,2391,2394,2396,2404,2406,2410,2412]

private theorem all_sites :
    V5.Domain.OpPcsFast kernel.code V5.Cert.Scan.tensorOp (preloadPcs ++ workerPcs) = true := by
  decide +kernel

theorem tensor_issue_site {L m X g k pc addr sp}
    (hX : Consistent L kernel Assumptions.all m X)
    (event : X.get (g,k)=some ⟨pc,.tensorIssue addr sp⟩) :
    pc ∈ preloadPcs ∨ pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412] := by
  obtain ⟨_,bad⟩|⟨_,ins,_,_,code,fire⟩ := V5.Core.get_source hX event
  · cases bad
  exact List.mem_append.mp (V5.Domain.OpPcsFast.mem all_sites code (fires_tensor_op fire rfl))

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- The program counter of the `j`-th QK issue of the MMA warp. -/
@[expose] def qkIssue (j : Fin 8) : Nat := [2483,2486,2488,2490,2492,2494,2496,2498].getD j.val 0

/-- The program counter of the `j`-th PV issue of the MMA warp. -/
@[expose] def pvIssue (j : Fin 8) : Nat := [2530,2533,2535,2537,2539,2541,2543,2545].getD j.val 0

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

open PTX.V5.Domain (tmemOp fires_resource_op fires_exit_op)

@[expose] def resPcs : List Nat := [11, 15, 2851, 2854]

/-- **The kernel's paired Tensor Memory instructions are at four positions.** -/
theorem kernel_res_pcs : V5.Domain.OpPcsFast kernel.code tmemOp resPcs = true := by decide +kernel

/-- A `ret` or `exit` instruction. -/
@[expose] def isRet : Op → Bool
  | .ret => true
  | .exit => true
  | _ => false

/-- The position of the kernel's return. -/
@[expose] def retPcs : List Nat := [2855]

/-- **The kernel's only return is at pc 2855.** -/
theorem kernel_ret_pcs : V5.Domain.OpPcsFast kernel.code isRet retPcs = true := by decide +kernel

/-- The positions of both lists. -/
@[expose] def specialPcs : List Nat := resPcs ++ retPcs

/-- A resource event's instruction is at a position of `resPcs`. -/
theorem res_pc' {g : Nat} {t : TState} {pc : Nat} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) {grp : CtaGroup}
    {dst : Option Loc} {act : Tmem.Request} (hk : e.kind = .tc (.resource grp dst act)) :
    pc ∈ resPcs :=
  V5.Domain.OpPcsFast.mem kernel_res_pcs hc (fires_resource_op hf hk)

/-- A resource event's instruction is at a special position. -/
theorem res_pc {g : Nat} {t : TState} {pc : Nat} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) {grp : CtaGroup}
    {dst : Option Loc} {act : Tmem.Request} (hk : e.kind = .tc (.resource grp dst act)) :
    pc ∈ specialPcs :=
  List.mem_append_left _ (res_pc' hc hf hk)

/-- An exit event's instruction is the return. -/
theorem ret_pc' {g : Nat} {t : TState} {pc : Nat} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) (hk : e.kind = .exit) :
    pc ∈ retPcs := by
  refine V5.Domain.OpPcsFast.mem kernel_ret_pcs hc ?_
  rcases fires_exit_op hf hk with h | h <;> rw [h] <;> rfl

/-- An exit event's instruction is at a special position. -/
theorem ret_pc {g : Nat} {t : TState} {pc : Nat} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) (hk : e.kind = .exit) :
    pc ∈ specialPcs :=
  List.mem_append_right _ (ret_pc' hc hf hk)

section
variable {L : Launch} {m : Mem0} {X : Execution} {g j : Nat}

private theorem fixed_source (hX : Consistent L kernel Assumptions.all m X)
    {pc : Nat} {k : TcKind} {ins : Instr} (he : X.get (g, j) = some ⟨pc, .tc k⟩)
    (hc : kernel.code[pc]? = some ins) :
    ∃ t o, Fires pc (eventTmpl Assumptions.all L g t ins.op) ⟨pc, .tc k⟩ o := by
  rcases V5.Core.get_source hX he with ⟨f, hf⟩ | ⟨t, instr, o, -, code, fires⟩
  · cases hf
  · obtain rfl := Option.some.inj (code.symm.trans hc)
    exact ⟨t, o, fires⟩

private theorem load_count (hX : Consistent L kernel Assumptions.all m X)
    {pc a addr : Nat} {ds : List Nat} {vals : List Value} {sh : TcShape} {ins : Instr}
    (he : X.get (g, j) = some ⟨pc, .tc (.ld a vals sh)⟩)
    (hc : kernel.code[pc]? = some ins) (hop : ins.op = .tcLd ds addr sh none)
    (hsh : ∀ s, sh ≠ .packed16 s) : vals.length = ds.length := by
  obtain ⟨t, o, hf⟩ := fixed_source hX he hc
  rw [hop] at hf
  exact V5.Domain.fires_tcLd_len hsh hf rfl

private theorem store_count (hX : Consistent L kernel Assumptions.all m X)
    {pc a addr : Nat} {src : List Opnd} {vals : List Value} {sh : TcShape} {ins : Instr}
    (he : X.get (g, j) = some ⟨pc, .tc (.st a vals sh)⟩)
    (hc : kernel.code[pc]? = some ins) (hop : ins.op = .tcSt addr src sh)
    (hsh : ∀ s, sh ≠ .packed16 s) : vals.length = src.length := by
  obtain ⟨t, o, hf⟩ := fixed_source hX he hc
  rw [hop] at hf
  exact (TcOperands.store_operands hsh hf rfl).length_eq.symm

theorem load_count_at (hX : Consistent L kernel Assumptions.all m X)
    {pc a : Nat} {vals : List Value}
    (he : X.get (g, j) = some ⟨pc, .tc (.ld a vals (.s16x32bx2 64))⟩)
    (hpc : pc = 1265 ∨ pc = 2260 ∨ pc = 2607) : vals.length = 64 := by
  rcases hpc with rfl | rfl | rfl
  · exact load_count hX he (code_at% 1265) rfl (fun _ h => by cases h)
  · exact load_count hX he (code_at% 2260) rfl (fun _ h => by cases h)
  · exact load_count hX he (code_at% 2607) rfl (fun _ h => by cases h)

theorem store_count_2328 (hX : Consistent L kernel Assumptions.all m X)
    {a : Nat} {vals : List Value}
    (he : X.get (g, j) = some ⟨2328, .tc (.st a vals (.s16x32bx2 64))⟩) :
    vals.length = 64 :=
  store_count hX he (code_at% 2328) rfl (fun _ h => by cases h)

theorem store_count_1009 (hX : Consistent L kernel Assumptions.all m X)
    {a : Nat} {vals : List Value}
    (he : X.get (g, j) = some ⟨1009, .tc (.st a vals (.s16x32bx2 32))⟩) :
    vals.length = 32 :=
  store_count hX he (code_at% 1009) rfl (fun _ h => by cases h)

end

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

/-! ## Lib.Block -/

section

public section

/-! # The events that can block, and the ones that precede a warp collective

`blockPcs`: every instruction whose event the progress layer may find unreleased (barrier, register
request, paired Tensor Memory operation, collective `tcgen05` data event). `pairs`: the ones that
directly precede a warp collective (pc 14, 15 before the startup shuffle, the prologue's
barriers, the Softmax's `wait::ld` and barrier, the MMA warp's first barrier). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX
open PTX.V5 (EventClass EventInClass fires_eventClass opEventClass)
open PTX.V5.Domain (isTcData)

private def pairClass : EventClass → Bool
  | .barSync | .barArrive | .tcAlloc | .tcResource | .tcLd | .tcWaitLd | .tcSt | .tcWaitSt =>
    true
  | _ => false

private def blockClass : EventClass → Bool
  | .setMaxReg | .bulkWait | .cluster | .asyncWait => true
  | c => pairClass c

private def blockOp (op : Op) : Bool := blockClass (opEventClass op)

@[expose]
def blockPcs : List Nat := [11, 12, 14, 15, 27, 180, 192, 201, 212, 222, 227, 236, 243, 254, 264,
  269, 278, 285, 296, 306, 311, 573, 574, 575, 999, 1009, 1010, 1012, 1265, 1298, 2241, 2251, 2260,
  2261, 2326, 2328, 2329, 2333, 2334, 2335, 2336, 2337, 2338, 2344, 2346, 2419, 2420, 2422, 2424,
  2554, 2555, 2557, 2558, 2607, 2608, 2846, 2847, 2849, 2850, 2851, 2853, 2854]

/-- The blocking events that directly precede a warp collective, with the collective's pc. -/
@[expose]
def pairs : List (Nat × Nat) := [(14, 17), (15, 17), (201, 202), (212, 213), (222, 223), (227, 228),
  (243, 244), (254, 255), (264, 265), (269, 270), (285, 286), (296, 297), (306, 307), (311, 312),
  (1298, 1838), (2241, 2242), (2424, 2461), (2424, 2509), (2424, 2550)]

private theorem kernel_block_pcs : V5.Domain.OpPcsFast kernel.code blockOp blockPcs = true := by
  decide +kernel

/-- **A fault-free event that may block is at one of the blocking positions.** -/
theorem blocked_pc {L m X i e} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get i = some e) (hu : ∀ f, e.kind ≠ .ub f) (hb : ¬ V5.Progress.Unblocking e.kind) :
    e.pc ∈ blockPcs := by
  obtain ⟨_, bad⟩ | ⟨t, ins, o, hpc, code, fire⟩ := V5.Core.get_source hX he
  · exact absurd bad (hu _)
  refine V5.Domain.OpPcsFast.mem kernel_block_pcs code ?_
  have hc := fires_eventClass fire
  obtain ⟨pc, kd⟩ := e
  change EventInClass (opEventClass ins.op) kd at hc
  cases kd <;> simp only [V5.Progress.Unblocking, not_true_eq_false] at hb
  case bar id cnt md =>
    cases md <;> cases h : opEventClass ins.op <;>
      simp [h, EventInClass, blockOp, blockClass, pairClass] at hc ⊢
  case tc tk =>
    cases tk <;> simp [isTcColl] at hb
    all_goals cases h : opEventClass ins.op <;>
      simp [h, EventInClass, blockOp, blockClass, pairClass] at hc ⊢
  all_goals cases h : opEventClass ins.op <;>
    simp [h, EventInClass, blockOp, blockClass] at hc ⊢

/-- No blocking instruction is a warp instruction. -/
theorem blockPcs_not_warp : ∀ pc ∈ blockPcs,
    (kernel.code[pc]?.any fun ins => isWarpInstruction ins.op) = false := by
  decide +kernel

/-- The instructions that directly precede a warp collective are barriers, paired Tensor Memory
operations and collective `tcgen05` data instructions. -/
private def pairOp (op : Op) : Bool := pairClass (opEventClass op)

private theorem pairs_op : ∀ pc ∈ pairs.map Prod.fst,
    (kernel.code[pc]?.any fun ins => pairOp ins.op) = true := by
  decide +kernel

/-- **A blocking event before a warp collective is a barrier, a paired Tensor Memory operation or
a `tcgen05` data event.** -/
theorem pairs_kind {L m X i e c} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get i = some e) (hu : ∀ f, e.kind ≠ .ub f) (hb : ¬ V5.Progress.Unblocking e.kind)
    (hp : (e.pc, c) ∈ pairs) :
    (∃ id cnt md, e.kind = .bar id cnt md) ∨
      (∃ grp dst act, e.kind = .tc (.resource grp dst act)) ∨ isTcData e = true := by
  obtain ⟨_, bad⟩ | ⟨t, ins, o, hpc, code, fire⟩ := V5.Core.get_source hX he
  · exact absurd bad (hu _)
  have hop := pairs_op e.pc (List.mem_map.mpr ⟨_, hp, rfl⟩)
  rw [code] at hop
  simp only [Option.any_some] at hop
  have hc := fires_eventClass fire
  obtain ⟨pc, kd⟩ := e
  change EventInClass (opEventClass ins.op) kd at hc
  cases kd <;> simp only [V5.Progress.Unblocking, not_true_eq_false] at hb
  case bar => exact .inl ⟨_, _, _, rfl⟩
  case tc tk =>
    cases tk <;> simp [isTcColl] at hb
    case resource => exact .inr (.inl ⟨_, _, _, rfl⟩)
    all_goals exact .inr (.inr rfl)
  all_goals cases h : opEventClass ins.op <;> simp [h, EventInClass, pairOp, pairClass] at hc hop

/-- A lane's machine is at a state with the property `P` before its `j`-th event. -/
@[expose] def StateAt {mode : V5.SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
    (C : (g : Nat) → V5.SiteMachine mode K A L g) (X : Execution) (g j : Nat)
    (P : (C g).D → Prop) : Prop :=
  ∃ σ, V5.Frame.stateAt C X g j = some (some σ) ∧ P σ

/-- A lane's machine has stopped by its `j`-th event. -/
@[expose] def StateGone {mode : V5.SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
    (C : (g : Nat) → V5.SiteMachine mode K A L g) (X : Execution) (g j : Nat) : Prop :=
  V5.Frame.stateAt C X g j = none

/-- What follows the blocking event `e` of lane `g` at its `k`-th place: the machine was not at a
collective, has not stopped, and is at a collective only after the events of `pairs`. -/
@[expose] def BlockFacts {mode : V5.SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
    (C : (g : Nat) → V5.SiteMachine mode K A L g) (AtColl : ∀ g, (C g).D → Prop) (X : Execution)
    (g k : Nat) (e : Event) : Prop :=
  StateAt C X g k (fun σ0 => ¬ AtColl g σ0) ∧ ¬ StateGone C X g (k + 1) ∧
    ∀ c, StateAt C X g (k + 1) (fun σ' => AtColl g σ' ∧ (C g).pc σ' = c) → (e.pc, c) ∈ pairs

/-- The facts of a blocking event from the states before and after it. -/
theorem BlockFacts.of_step {mode : V5.SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
    {C : (g : Nat) → V5.SiteMachine mode K A L g} {AtColl : ∀ g, (C g).D → Prop} {X : Execution}
    {g k : Nat} {e : Event} {σ0 σ' : (C g).D}
    (h0 : V5.Frame.stateAt C X g k = some (some σ0))
    (hn : ¬ AtColl g σ0) (h1 : V5.Frame.stateAt C X g (k + 1) = some (some σ'))
    (hp : AtColl g σ' → (e.pc, (C g).pc σ') ∈ pairs) : BlockFacts C AtColl X g k e := by
  refine ⟨⟨_, h0, hn⟩, fun h => ?_, fun c ⟨_, h2, hcc, e'⟩ => ?_⟩
  · unfold StateGone at h; rw [h1] at h; cases h
  · rw [h1] at h2; cases h2
    exact e' ▸ hp hcc

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.LeafMiscB -/

section

public section

/-! # Equal counts before two collective events fix the position, up to one decision

Two lanes of a warp at their `k`-th collective `tcgen05` event have made the same events before:
the counts of the data positions agree (`tcVec`), and so do the paired Tensor Memory operations.
`TcFacts` collects what is known of one lane's event. The counts fix the position, but for the
Softmax loop's rescale decision: the O load (pc 2260) and the P store (pc 1009) of one round
follow the same events. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)

/-- What is known of a lane's collective event at `pc`: its round `i`, the visits `R`, the number
`e` of the epilogue's loads, the launch's loop count `lm`, whether it is in warp zero (`w0`) and
the number `tm` of earlier paired Tensor Memory operations. -/
structure TcFacts (pc i R e lm tm : Nat) (w0 : Bool) : Prop where
  mem : pc = 11 ∨ pc = 15 ∨ pc ∈ tcVecPcs
  loop : pc ∈ loopTcPcs → i < lm
  prev : pc = 2260 ∨ pc = 2261 ∨ pc = 2328 ∨ pc = 2329 → 1 ≤ i
  visit : pc = 2328 ∨ pc = 2329 → 1 ≤ R
  epi : pc = 2607 ∨ pc = 2608 ∨ pc = 2851 → i = lm
  load : pc = 2607 ∨ pc = 2608 → lm ≠ 0
  dealloc : pc = 2851 → e = if lm = 0 then 0 else 1
  warp : pc = 11 ∨ pc = 15 ∨ pc = 2851 → w0 = true
  alloc : pc = 11 → tm = 0
  relinq : pc = 15 → tm = 1
  other : pc ≠ 11 → pc ≠ 15 → tm = if w0 then 2 else 0

/-- **No collective event follows a lane's exit**: the lane's whole run is counted before its exit.
A lane that exits after the counts `tmf` and `lm` and a later event of its warp are at once
impossible when the later event's counts cover the exit's. -/
theorem tcExit_clash {pe ie Re ee lm tm Rf ef tmf : Nat} {w0 : Bool}
    (hx : TcFacts pe ie Re ee lm tm w0)
    (hle : List.Forall₂ (· ≤ ·) (tcVec 2851 lm Rf ef) (tcVec pe ie Re ee))
    (hef : ef = if lm = 0 then 0 else 1) (hw : tmf = if w0 then 3 else 0) (htm : tmf ≤ tm) :
    False := by
  have mx := hx.mem
  obtain ⟨-,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10⟩ := hx
  simp only [tcVecPcs,dataPcs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mx
  rcases mx with rfl|rfl|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|rfl <;>
  first
    | (simp (config := {decide := true}) [tcVec] at *
       all_goals (try split_ifs at *)
       all_goals omega)

theorem tcVec_cases {px py ix iy Rx Ry ex ey lm tm : Nat} {w0 : Bool}
    (hx : TcFacts px ix Rx ex lm tm w0) (hy : TcFacts py iy Ry ey lm tm w0)
    (hvec : tcVec px ix Rx ex = tcVec py iy Ry ey) :
    px = py ∨ (px = 2260 ∧ py = 1009 ∧ ix = iy ∧ Rx = Ry) ∨
      (px = 1009 ∧ py = 2260 ∧ ix = iy ∧ Rx = Ry) := by
  have mx := hx.mem
  have my := hy.mem
  obtain ⟨-,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10⟩ := hx
  obtain ⟨-,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := hy
  simp only [tcVecPcs,dataPcs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mx my
  rcases mx with rfl|rfl|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|rfl <;>
  rcases my with rfl|rfl|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|rfl <;>
  first
    | (left; rfl)
    | (simp (config := {decide := true}) [tcVec] at *
       all_goals (try split_ifs at *)
       all_goals omega)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The maximum and the sum of a row's fold do not depend on the output dimension

The fold's maximum and sum read the scores only; the values (the second components of the pairs)
enter the numerator alone. The sum is nonnegative, and a positive sum has a finite maximum. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib.SoftRow
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open SoftFold

theorem step_vals {α : Type} (sl : ℝ) (K : List α) (a b b' : α → ℝ) (st : St) :
    (step sl (K.map fun k => (a k, b k)) st).m = (step sl (K.map fun k => (a k, b' k)) st).m ∧
    (step sl (K.map fun k => (a k, b k)) st).l = (step sl (K.map fun k => (a k, b' k)) st).l := by
  have e : ∀ c : α → ℝ, blockMax (K.map fun k => (a k, c k)) =
      K.foldr (fun x y => max (a x : EReal) y) ⊥ := fun c => by
    unfold blockMax; rw [List.foldr_map]
  simp only [step]
  rw [e b, e b']
  simp [List.map_map, Function.comp_def]

theorem step_ml (sl : ℝ) (blk : List (ℝ × ℝ)) {st st' : St} (hm : st.m = st'.m)
    (hl : st.l = st'.l) : (step sl blk st).m = (step sl blk st').m ∧
      (step sl blk st).l = (step sl blk st').l := by
  obtain ⟨m, l, o⟩ := st
  obtain ⟨m', l', o'⟩ := st'
  dsimp only at hm hl
  subst hm hl
  exact ⟨rfl, rfl⟩

theorem kBlk_vals (P : Params) (r s tok h d i : Nat) :
    ∃ (K : List Nat) (a : Nat → ℝ) (b : Nat → ℝ),
      kBlk P r s tok h d i = K.map (fun k => (a k, b k)) ∧
      ∀ d', ∃ b' : Nat → ℝ, kBlk P r s tok h d' i = K.map (fun k => (a k, b' k)) :=
  ⟨_, fun k => (pair P r tok h d k).1 / P.scale, fun k => (pair P r tok h d k).2,
    by simp only [kBlk, blockList, List.map_map]; rfl,
    fun d' => ⟨fun k => (pair P r tok h d' k).2, by simp only [kBlk, blockList, List.map_map]; rfl⟩⟩

/-- **The maximum and the sum of the fold are the same for every output dimension.** -/
theorem kSt_ml_d (P : Params) (r s tok h d d' : Nat) (n : Nat) :
    (kSt P r s tok h d n).m = (kSt P r s tok h d' n).m ∧
      (kSt P r s tok h d n).l = (kSt P r s tok h d' n).l := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [kSt_succ, kSt_succ]
    obtain ⟨K, a, b, h1, h2⟩ := kBlk_vals P r s tok h d n
    obtain ⟨b', h3⟩ := h2 d'
    have e := step_vals (P.scale * log2eF32) K a b b' (kSt P r s tok h d n)
    rw [h1, h3]
    have f := step_ml (P.scale * log2eF32) (K.map fun k => (a k, b' k)) ih.1 ih.2
    exact ⟨e.1.trans f.1, e.2.trans f.2⟩

/-- **The sum of the fold is nonnegative, and a positive sum has a finite maximum.** -/
theorem kSt_l_pos (P : Params) (hs : 0 < P.scale * log2eF32) (r s tok h d n : Nat) :
    0 ≤ (kSt P r s tok h d n).l ∧
      (0 < (kSt P r s tok h d n).l → ∃ M : ℝ, (kSt P r s tok h d n).m = (M : EReal)) := by
  have I := run_inv (P.scale * log2eF32) hs ((List.range n).map (kBlk P r s tok h d))
  change Inv _ _ (kSt P r s tok h d n) at I
  by_cases hA : ((List.range n).map (kBlk P r s tok h d)).flatten = []
  · rw [I.1 hA]
    exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨M, hm, hl, -, -⟩ := I.2 hA
    refine ⟨?_, fun _ => ⟨M, hm⟩⟩
    rw [hl]
    exact List.sum_nonneg fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      positivity

end PTX.Kernels.InklingRelDecode.Proof.Lib.SoftRow
end

public section

/-! # The cell of a QK result element

Element `(row, col)` of the `64 × 128` result of a QK MMA is written to the lane
`32 (row / 16) + row % 16` of the Tensor Memory of its CTA, at the column `dst + col`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX

theorem desc_cell {D : TcMma.Descriptor} {s : TcMma.OperandSpec} {dst row col : Nat}
    {mask : List Nat} {cell : TcMma.Cell} (hv : TcMma.Valid D) (hn : D.n = 128) (hM : D.m = 64)
    (rc : TcMma.resultColumns D = 128) (hd128 : TcMma.halfDatapath D = true)
    (gs : D.group.size = 1) (hmv : TcMma.OutputMaskValid D.group [0, 0, 0, 0])
    (hD : s.descriptor = D) (hb : dst ≤ 384) (hm : mask = [0, 0, 0, 0])
    (h : TcMma.writeCell s dst mask row col = some cell) :
    row < 64 ∧ col < 128 ∧ cell = ⟨s.lowCta, 32 * (row / 16) + row % 16, dst + col⟩ := by
  unfold TcMma.writeCell TcMma.resultCell at h
  simp only [hD, hm] at h
  have e0 : dst / 2 ^ 16 = 0 := by omega
  have e1 : dst % 2 ^ 16 = dst := by omega
  by_cases hr : row < 64
  · by_cases hc : col < 128
    · have hcond : TcMma.Valid D ∧ TcMma.LaneAligned D (dst / 2 ^ 16) ∧
          row < D.m ∧ col < D.n ∧ dst % 2 ^ 16 + TcMma.resultColumns D ≤ 512 :=
        ⟨hv, Or.inl e0, by omega, by omega, by rw [rc]; omega⟩
      have gm2 : ¬ D.m = 128 * D.group.size := by omega
      simp only [hmv, not_true_eq_false, hcond, ↓reduceIte, hd128, gs, hM, e0, e1] at h
      have hc2 : True ∧ TcMma.LaneAligned D 0 ∧ row < 64 ∧ True ∧
          dst + TcMma.resultColumns D ≤ 512 :=
        ⟨trivial, Or.inl rfl, hr, trivial, by rw [rc]; omega⟩
      have rd : row / 64 = 0 := by omega
      have idx : ((row % 16 + 32 * (row / 16)) / 32) < 4 := by omega
      simp only [hc2, ↓reduceIte, rd, show ¬ (64 = 128 * 1) by decide, Nat.zero_mul,
        Nat.zero_add, Nat.div_one, Nat.mod_eq_of_lt hr] at h
      have gi : ([0, 0, 0, 0] : List ℕ)[(row % 16 + 32 * (row / 16)) / 32]? = some 0 := by
        generalize (row % 16 + 32 * (row / 16)) / 32 = n at idx
        interval_cases n <;> rfl
      simp only [and_self, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, gi] at h
      simp only [Nat.zero_div, Nat.zero_mod, ↓reduceIte] at h
      obtain rfl := Option.some.inj h
      exact ⟨hr, hc, by simp [Nat.add_comm]⟩
    · simp [hn, hc] at h
  · simp [hM, hr] at h

theorem qk_cell {s : TcMma.OperandSpec} {dst b row col : Nat} {mask : List Nat} {cell : TcMma.Cell}
    (hD : s.descriptor = qkDesc) (hd : dst = 128 * (b % 2)) (hm : mask = [0, 0, 0, 0])
    (h : TcMma.writeCell s dst mask row col = some cell) :
    row < 64 ∧ col < 128 ∧ cell = ⟨s.lowCta, 32 * (row / 16) + row % 16, dst + col⟩ :=
  desc_cell qkDesc_valid rfl rfl (by decide) (by decide) rfl (by decide) hD (by omega) hm h

theorem pv_cell {s : TcMma.OperandSpec} {row col : Nat} {mask : List Nat} {cell : TcMma.Cell}
    (hD : s.descriptor = pvDesc) (hm : mask = [0, 0, 0, 0])
    (h : TcMma.writeCell s 256 mask row col = some cell) :
    row < 64 ∧ col < 128 ∧ cell = ⟨s.lowCta, 32 * (row / 16) + row % 16, 256 + col⟩ :=
  desc_cell pvDesc_valid rfl rfl (by decide) (by decide) rfl (by decide) hD (by omega) hm h

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The 128-byte swizzle of a tile

The swizzled offset moves with the tile by whole 1024-byte units (eight 128-byte rows keep the
XOR mask), and on a fixed tile it is one to one. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX

/-- **Shifting a tile by `1024 t` bytes shifts the offset by `1024 t`**. -/
theorem b128_shift (base v t : Nat) :
    TensorSwizzle.offset .b128 base (v + 1024 * t) =
      TensorSwizzle.offset .b128 (base + 1024 * t) v + 1024 * t := by
  have e1 : BitVec.ofNat 3 ((v + 1024 * t) / 16) = BitVec.ofNat 3 (v / 16) :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
  have e2 : BitVec.ofNat 3 ((base / 128 + (v + 1024 * t) / 128) % 8) =
      BitVec.ofNat 3 (((base + 1024 * t) / 128 + v / 128) % 8) :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
  simp only [TensorSwizzle.offset, TensorSwizzle.chunk, TensorSwizzle.mask,
    TensorSwizzle.sectors, e1, e2]
  omega

/-- **The offset of a fixed tile is one to one.** -/
theorem b128_inj (base : Nat) {v w : Nat}
    (h : TensorSwizzle.offset .b128 base v = TensorSwizzle.offset .b128 base w) : v = w := by
  simp only [TensorSwizzle.offset, TensorSwizzle.chunk, TensorSwizzle.mask,
    TensorSwizzle.sectors] at h
  have bv := BitVec.isLt (BitVec.ofNat 3 (v / 16) ^^^ BitVec.ofNat 3 ((base / 128 + v / 128) % 8))
  have bw := BitVec.isLt (BitVec.ofNat 3 (w / 16) ^^^ BitVec.ofNat 3 ((base / 128 + w / 128) % 8))
  have q : v / 128 = w / 128 := by omega
  rw [← q] at h
  have c : (BitVec.ofNat 3 (v / 16) ^^^ BitVec.ofNat 3 ((base / 128 + v / 128) % 8)) =
      (BitVec.ofNat 3 (w / 16) ^^^ BitVec.ofNat 3 ((base / 128 + v / 128) % 8)) :=
    BitVec.eq_of_toNat_eq (by omega)
  have c2 : BitVec.ofNat 3 (v / 16) = BitVec.ofNat 3 (w / 16) := by
    simpa [BitVec.xor_assoc] using congrArg (· ^^^ BitVec.ofNat 3 ((base / 128 + v / 128) % 8)) c
  have c3 := congrArg BitVec.toNat c2
  simp only [BitVec.toNat_ofNat] at c3
  omega

/-- **The offset stays in the 128-byte row of its byte.** -/
theorem b128_range (base v : Nat) :
    128 * (v / 128) ≤ TensorSwizzle.offset .b128 base v ∧
      TensorSwizzle.offset .b128 base v < 128 * (v / 128) + 128 := by
  have b := BitVec.isLt (BitVec.ofNat 3 (v / 16) ^^^
    BitVec.ofNat 3 ((base / 128 + v / 128) % 8))
  simp only [TensorSwizzle.offset, TensorSwizzle.chunk, TensorSwizzle.mask,
    TensorSwizzle.sectors]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The sum of a round's block, by halves

The sum of the exponentials of a round's block of the lane's row (relative to the maximum the
round uses) is the sum of the two halves' words: the lane's 64 columns and the other half's. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX Finset SoftRow SoftFold Classical

/-- The sum of the round `i`'s block of the lane's row relative to the maximum the round uses. -/
@[expose] noncomputable def laneSum (Q : Params) (L : Launch) (g i : Nat) : ℝ :=
  ((laneBlk Q L g i).map (pExp (Q.scale * log2eF32)
    (mUseOf (Q.scale * log2eF32) (laneBlk Q L g i) (laneSt Q L g i)))).sum

theorem laneSum_fold (Q : Params) (L : Launch) (g i : Nat) :
    laneSum Q L g i = ∑ κ ∈ range 128, foldPw Q L (g / L.block) i (softRow (g % L.block)) κ := by
  unfold laneSum laneBlk
  rw [kBlk_sum]
  rw [← sum_block Q ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)
    (softRow (g % L.block) / 6) i]
  refine sum_congr rfl fun κ _ => ?_
  unfold foldPw laneHead laneSt
  rfl

/-- **The two halves' sums add up to the block's.** The partner `gp` is in the same CTA and row,
on the other half. -/
theorem laneSum_halves (Q : Params) (L : Launch) {g gp : Nat} (i : Nat) (hs : 0 < Q.splits)
    (hsc : 0 < Q.scale)
    (hi : i < Q.numIters ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x))
    (hc : gp / L.block = g / L.block) (hr : softRow (gp % L.block) = softRow (g % L.block))
    (hh : gp % L.block / 16 % 2 = 1 - g % L.block / 16 % 2) :
    (∑ c ∈ range 64, lanePw Q L g i c) + ∑ c ∈ range 64, lanePw Q L gp i c =
      laneSum Q L g i := by
  have hi' : i < Q.numIters ((L.ctaidOf (gp / L.block)).get .z)
      ((L.ctaidOf (gp / L.block)).get .x) := by rw [hc]; exact hi
  have e1 : ∑ c ∈ range 64, lanePw Q L g i c = ∑ c ∈ range 64,
      foldPw Q L (g / L.block) i (softRow (g % L.block)) (64 * (g % L.block / 16 % 2) + c) :=
    sum_congr rfl fun c hc' => lanePw_eq Q L g i c hs hsc hi (mem_range.mp hc')
  have e2 : ∑ c ∈ range 64, lanePw Q L gp i c = ∑ c ∈ range 64,
      foldPw Q L (g / L.block) i (softRow (g % L.block))
        (64 * (1 - g % L.block / 16 % 2) + c) := by
    refine sum_congr rfl fun c hc' => ?_
    rw [lanePw_eq Q L gp i c hs hsc hi' (mem_range.mp hc'), hc, hr, hh]
  rw [e1, e2, laneSum_fold, show (128 : Nat) = 64 + 64 from rfl, sum_range_add]
  rcases Nat.mod_two_eq_zero_or_one (g % L.block / 16) with h | h <;> rw [h]
  · simp
  · simp [add_comm]

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX PTX.V5.Progress

theorem count_of_occurrences {X : Execution} {g n : Nat} {f : Event → Bool}
    (label : Nat → Event → Nat)
    (hits : ∀ i : Fin n, ∃ k e, X.get (g,k)=some e ∧ f e ∧ label k e=i.val) :
    n≤(X.tr g).countP f := by
  classical
  choose idx ev get use tag using hits
  have bound : (Finset.univ (α := Fin n)).card ≤ ((Finset.range (X.tr g).length).filter
      fun k => ((X.tr g)[k]?).any f).card := by
    apply Finset.card_le_card_of_injOn idx
    · intro i _
      have atIdx : (X.tr g)[idx i]?=some (ev i) := get i
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp atIdx).1,
        by simpa only [atIdx,Option.any_some] using use i⟩
    · intro i _ j _ equal
      have a := get i
      rw [equal,get j] at a
      apply Fin.ext
      rw [←tag i,←tag j,equal,Option.some.inj a]
  rw [←MbarRing.Slot.countP_take_card,List.take_length] at bound
  simpa using bound

/-- After the last real slot there are no waiters. Assign this suffix a
time beyond the producer clock so the unconditional early row still holds. -/
theorem producer_lag {mode K A L} (M : Timed mode K A L) (X : Execution) (m : Loc)
    (y δ U : Nat) (slot : Nat → Nat) (cons : Nat → Prop) (cnt : Event → Bool)
    (mono : Monotone slot) (wait : ∀ g, cons g →
      let j := V5.okPolls m (X.tr g)
      j<U+δ ∧ slot j≤threadTime M X g)
    (due : ∀ j<U, (∃ k pc, X.get (y,k)=some ⟨pc,.exit⟩) ∨
      slot (j+δ)≤threadTime M X y → j+1≤(X.tr y).countP cnt) :
    ∃ τ, LagN M X m δ (·=y) cons τ U cnt := by
  let late := max (slot (U+δ)) (threadTime M X y)+1
  refine ⟨fun j => if j<U+δ then slot j else late,?_,?_,?_,?_,fun g h => (wait g h).1⟩
  · intro a b ab
    split_ifs <;> first | exact mono ab | omega |
      (apply Nat.le_trans (mono (show a≤U+δ by omega)); dsimp [late]; omega)
  · intro g h
    rw [ite_eq_left (wait g h).1]
    exact (wait g h).2
  · rintro _ rfl _
    split
    · rename_i short
      by_contra! behind
      have := due _ (by omega) (.inr behind)
      omega
    · dsimp [late]; omega
  · rintro _ k pc rfl ex
    by_contra! short
    have := due _ short (.inl ⟨k,pc,ex⟩)
    omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The assumptions at pc 2602 read the reciprocal as its exact function

`rcp.approx.f32` at pc 2602 is read by the approximation assumption; no other assumption of the
kernel applies at that pc. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- At pc 2602 the kernel's assumptions read `rcp.approx.f32` as its exact function, or leave it
to the Core rule. -/
theorem approx_2602 {L : Launch} {g : Nat} {t : TState} (h : t.pc = 2602) :
    ApproxAt Assumptions.all (.rcp .f32) L g t ∧ ApproxDeclineAt Assumptions.all (.rcp .f32) L g t
    := by
  have key : ∀ op, ApproxForm.ofOp op = some (.rcp .f32) →
      execLocalA Assumptions.all L g t op = match execApproxExact t op with
        | some r => r
        | none => execLocal L g t op := by
    intro op hf
    have hseg : SegFreePc Assumptions.all t.pc :=
      Kernels.InklingRelDecode.Proof.segFree (by rw [h]; decide +kernel)
    have h1 : Assumptions.idealArith.localRule L g t op = none :=
      idealReal_localRule_none fun f' h' => by
        rw [Lib.floatForm_none_of_approx hf] at h'; cases h'
    have h3 : Assumptions.approx.localRule L g t op = execApproxExact t op :=
      approxExact_localRule_of hf (by simp)
    have h4 : (Assumptions.swExp2 kernel).localRule L g t op = none := rfl
    have h5 : Assumptions.lg2Exact.localRule L g t op = none := by
      simp [Assumptions.lg2Exact, Assumptions.lg2Sites, h]
    have h6 : Assumptions.divFullExact.localRule L g t op = none := by
      simp [Assumptions.divFullExact, Assumptions.divFullSites, h]
    have h7 : Assumptions.negExact.localRule L g t op = none := by
      simp [Assumptions.negExact, Assumptions.negSites, h]
    have h8 : Assumptions.bf16Exact.localRule L g t op = none := by
      simp only [Assumptions.bf16Exact]
      cases op <;> simp_all [ApproxForm.ofOp]
    rw [hseg.exec rfl]
    simp only [execLocalRule, Assumptions.all, List.findSome?, h1, h3, h4, h5, h6, h7, h8]
    rcases hE : execApproxExact t op with _ | r <;> rfl
  exact ⟨fun op hf e he => by rw [key op hf, he], fun op hf he => by rw [key op hf, he]⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX

public theorem assumptions_step {L : Launch} {m : Mem0} :
    Assumption.WfStep (fun _ => true) L kernel m Assumptions.all := by
  intro X Y hX hle hord hr a ha
  have hw := hX.asm a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  repeat' rcases ha with rfl | ha
  all_goals first
    | trivial
    | exact Assumption.commitPerformedAt_extend (fun _ _ => rfl) hw hX.tcCommit hle hord
    | exact fun e pc a bs he hs => hw e pc a bs (hr e _ he rfl) hs

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX PTX.Proof

section
variable {A : List Assumption} {L : Launch} {g : Nat} {t u : TState} {pc : Nat} {e : Event}

private theorem memTmpl_sharedSym {a : MemAccess} {o : Nat}
    (hr : a.rule = some .threadAccess) (hb : a.addr.base = .sharedSym o) :
    memTmpl A L g t a = accessTmpl A L g t a := by
  unfold memTmpl
  rw [hr, hb]
  split <;> simp_all

/-- **A vector load from a shared symbol.** Element `t.sub` of a 32-bit weak load from
`global_smem + o + off` reads four bytes at that address plus `4 t.sub`, as element `t.sub` of
the vector. -/
private theorem fires_ldv_sharedSym {a : MemAccess} {o off : Nat}
    (hr : a.rule = some .threadAccess) (hb : a.addr.base = .sharedSym o)
    (ho : a.addr.off = (off : Int)) (hk : a.kind = .load) (hnc : a.nc = false)
    (hsp : a.space = some (.shared .cta)) (hsem : a.sem = .weak)
    (hglob : (a.nc || a.hints.globalOnly || a.vec == 8 ||
      (a.vec == 4 && a.elem.width == 64)) = false)
    (hw : a.elem.width = 32) (hb32 : L.sharedBase + o + off < 2 ^ 32)
    (hf : Fires pc (eventTmpl A L g t (.mem a)) e (some u)) :
    ∃ ac bs, e = ⟨pc, .rd ac bs⟩ ∧
      ac.loc = ⟨.shared, g / L.block, L.sharedBase + o + off + 4 * t.sub⟩ ∧
      ac.size = 4 ∧ ac.elem = t.sub := by
  simp only [eventTmpl, memTmpl_sharedSym hr hb, accessTmpl, hk, hnc] at hf
  rw [accessAcc_of_weak hsem] at hf
  simp only [accessLoc, hsp, hb, pure, Except.pure, bind, Except.bind, hglob, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte] at hf
  split at hf
  · simp [Fires] at hf
  · rename_i ac hE
    simp only [Fires] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    refine ⟨ac, bs, he, ?_⟩
    unfold elemAcc at hE
    split_ifs at hE
    cases hE
    refine ⟨?_, by simp [hw], rfl⟩
    simp only [Loc.at, wrapAddr, ho, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
      BitVec.toNat_ofInt]
    have ho' : ((off : Int) % ((2 ^ 64 : Nat) : Int)).toNat = off := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
    simp only [ho', hw]
    simp only [Nat.mod_eq_of_lt (show L.sharedBase + o < 2 ^ 64 by omega)]
    rw [Nat.mod_eq_of_lt (show L.sharedBase + o + off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt (show L.sharedBase + o + off < 2 ^ 64 by omega)]


end

@[expose] def countLoad (p : Nat) : MemAccess :=
  { kind := .load, space := some (.shared .cta), sem := .weak, elem := .int .b 32,
    addr := ⟨.sharedSym 0, if p=2345 then 212992 else 212996⟩,
    vec := if p=2345 then 2 else 1, dsts := if p=2345 then [some 1905,some 467] else [some 471],
    srcs := [] }

theorem count_load_shape {A L g t p a bs o Q m} (hp : Pre Q L m)
    (site : p=2345 ∨ p=2423)
    (fire : Fires p (eventTmpl A L g t (.mem (countLoad p))) ⟨p,.rd a bs⟩ o) :
    a.loc=⟨.shared,g/L.block,L.sharedBase+(if p=2345 then 212992 else 212996)+4*t.sub⟩ ∧
    a.size=4 := by
  cases o with
  | none => rcases V5.fires_none_ends fire with ⟨_,bad⟩|bad <;> cases bad
  | some u =>
    have lim := hp.sharedRange
    change L.sharedBase+213340≤2^18 at lim
    let off := if p=2345 then 212992 else 212996
    have small : L.sharedBase+0+off < 2^32 := by dsimp [off]; split <;> omega
    have shape := fires_ldv_sharedSym (a := countLoad p) (L := L) (g := g) (A := A) (t := t)
      (pc := p) (e := ⟨p,.rd a bs⟩) (u := u) (o := 0) (off := off)
    obtain ⟨_,_,eq,addr,size,_⟩ := shape (by rcases site with rfl|rfl <;> rfl)
      rfl (by rcases site with rfl|rfl <;> rfl) rfl rfl rfl rfl
      (by rcases site with rfl|rfl <;> rfl) rfl small fire
    cases eq
    exact ⟨addr,size⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! Every election uses a full warp mask. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}

/-- Every `elect.sync` of the code has the immediate `-1` as its mask operand. -/
@[expose] def electMaskOk (code : List Instr) : Bool :=
  code.all fun ins =>
    match ins.op with
    | .warp ⟨.elect, _, _, _, some (.imm v)⟩ => v == -1
    | .warp ⟨.elect, _, _, _, _⟩ => false
    | _ => true

theorem kernel_electMaskOk : electMaskOk kernel.code = true := by
  decide +kernel

/-- **Every election event of a consistent execution has the full mask** (`4294967295`). -/
theorem elect_full {A : List Assumption} (hX : Consistent L kernel A mem0 X) {e : EvId}
    {pc mask inst l : Nat} (he : X.Elect e pc mask inst l) : mask = 4294967295 := by
  obtain ⟨g, j⟩ := e
  have hget : (X.tr g)[j]? = some ⟨pc, .elect mask inst l⟩ := he
  have hg : g < L.threads := by
    by_contra h
    rw [hX.outside g (by omega)] at hget
    simp at hget
  have hmem : (⟨pc, .elect mask inst l⟩ : Event) ∈ X.tr g := List.mem_of_getElem? hget
  obtain ⟨ins, ty, d, p, mk, hc, hop, t, bits, hb, hbm⟩ :=
    V5.Domain.elect_mask (hX.thr g hg) hmem (e := ⟨pc, .elect mask inst l⟩) rfl
  have hins : ins ∈ kernel.code := List.mem_of_getElem? hc
  have hall := List.all_eq_true.mp kernel_electMaskOk ins hins
  rw [hop] at hall
  cases mk <;> simp at hall
  rename_i v
  have hv : v = -1 := by simpa using hall
  subst hv
  simp only [readBits, truncBits, pure, Except.pure] at hb
  cases hb
  rw [← hbm]
  rfl

/-- **A thread with an election returning its lane led every election.** -/
theorem electLead_of_elected {A : List Assumption} (hX : Consistent L kernel A mem0 X)
    (hel : Elected (X.tr g) (laneOf L g)) : ElectLead L g (X.tr g) := by
  intro e he mask inst ld hk
  obtain ⟨j, hj⟩ := elect_of_mem he hk
  obtain ⟨e', he', mask', inst', hk'⟩ := hel
  obtain ⟨j', hj'⟩ := elect_of_mem he' hk'
  have hg := (hX.elect.1 _ _ _ _ _ hj).1
  have hm := elect_full hX hj
  have hm' := elect_full hX hj'
  subst mask mask'
  exact hX.elect.2.2 _ _ _ _ _ _ _ _ _ hj hj' ⟨⟨hg, hg, rfl⟩, rfl⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # A strict `add.s32` of a word with a small constant register

`raw_add` (`AddBase.lean`) says what a successful evaluation writes; here the evaluation succeeds
when the base is a value with integer bits (not a pointer), and the piece is an exact segment. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX PTX.Proof Loader.Word32

variable {L : Launch} {g r dst δ : Nat} {t : TState} {w : Value} {op : Opnd}

theorem add_exec (flip : Bool) (hr : t.regs r = some w) (hw : (Ref.Mma.wordBits w).isSome)
    (hv : readValue L g t 32 op = .ok (b32 δ))
    (hb : readBits L g t 32 op = .ok (BitVec.ofNat 64 δ)) :
    ∃ u, execInt L g t ⟨.add, .int .s 32, false, [some dst],
      if flip then [op,.reg r] else [.reg r,op]⟩ = .ok u := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hw
  have hv' : readValue L g t 32 (.reg r) = .ok w := by simp [readValue,readReg,hr]; rfl
  have hrx := Ref.Mma.readBits_word (w := 32) (L := L) (g := g) hr hx
  cases w <;> first
    | (simp [Ref.Mma.wordBits] at hx; done)
    | (cases flip <;>
        simp [execInt, DType.width, hv', hv, hrx, hb, b32, bind, Except.bind, pure, Except.pure])

/-- **The strict `add.s32`**: an exact segment of one instruction. -/
theorem add_seg {K : Kernel} {A : List Assumption} {pc : Nat} {F G : List (Nat × Value)}
    (flip : Bool) (hδ : δ < 2 ^ 31)
    (hc : K.code[pc]? = some ⟨none, .int ⟨.add, .int .s 32, false, [some dst],
      if flip then [op,.reg r] else [.reg r,op]⟩⟩)
    (hx : ∀ t, t.pc = pc → execLocalA A L g t (.int ⟨.add, .int .s 32, false, [some dst],
      if flip then [op,.reg r] else [.reg r,op]⟩) = execInt L g t ⟨.add, .int .s 32, false,
      [some dst], if flip then [op,.reg r] else [.reg r,op]⟩)
    (hl : (Op.int ⟨.add, .int .s 32, false, [some dst],
      if flip then [op,.reg r] else [.reg r,op]⟩).isLocal = true)
    (hw : (Ref.Mma.wordBits w).isSome) (hr : ∀ R, Holds R F → R r = some w)
    (hOp : ∀ t, Holds t.regs F → readValue L g t 32 op = .ok (b32 δ) ∧
      readBits L g t 32 op = .ok (BitVec.ofNat 64 δ))
    (hG : ∀ R, Holds R F → Holds (Function.update R dst (some (addBase w δ))) G) :
    Seg K A L g 1 pc F (pc + 1) G := by
  intro t ht
  obtain ⟨hp, hsub, hacc, hfl, hF⟩ := ht
  obtain ⟨hv, hb⟩ := hOp t hF
  have hr' := hr _ hF
  obtain ⟨u, he⟩ := add_exec (dst := dst) flip hr' hw hv hb
  have hu := raw_add flip hr' hδ hv hb he
  refine ⟨u, run_local hc hl ⟨hp, hsub, hacc, hfl, hF⟩ ((hx t hp).trans he), ?_⟩
  subst hu
  exact ⟨by simp [PTX.next, setReg, hp], hsub, hacc, hfl, hG _ hF⟩

/-- At a worker `selp` the move evaluator determines the written word. -/
theorem workerSelp {pc : Nat} {ii : IntInstr} (hr : ii.rule = some .threadMove)
    (hp : t.pc = pc) (hs : Assumptions.emuSites.contains pc = false) :
    execLocalA Assumptions.all L g t (.int ii) = execMove L g t (.int ii) := by
  rw [(segFree hs).exec hp, execLocalRule_of_none (fun a ha => intRules a ha), execLocal_selp hr]

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

/-! ## Lib.KvGeom -/

section

public section

/-! # Where the copy of a block lands against where an MMA reads

The copy of a K or V box writes element `(x, y)` at `dst + offset dst (128 y + 2 x + z)`; the QK
MMA reads element `(row, kk)` of step `j` at the swizzle of `start + 128 row + 32 (j % 4) +
2 kk + z` with the start of the K tile of its slot and half `j / 4`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- **The location a K/V copy writes**. -/
theorem kv_loc (Q : Params) (cta col row dst : Nat) (bar : Loc) {x y z : Nat} (hx : x < 64)
    (hy : y < 64) (hz : z < 2) :
    TensorCopy.writeLoc (kvCopySpec Q cta col row dst bar) x y z =
      some ⟨.shared, cta, dst + TensorSwizzle.offset .b128 dst (128 * y + 2 * x + z)⟩ :=
  box_writeLoc2 (R := 64)
    (by simp [kvCopySpec, mapKv, TensorTile.count, TensorTile.step])
    (by simp [kvCopySpec, mapKv, TensorTile.rows, TensorTile.rowsOf, TensorTile.count,
      TensorTile.step])
    (by simp [kvCopySpec, mapKv, TensorDescriptor.Format.bytes]) rfl hx hy hz

/-- **A byte of a QK MMA's B operand written by a copy**: the copy's box and the byte's place in it
are those of the key row and column. -/
theorem qk_b_geom {Q : Params} {bar : Loc} {cta col row sb σ j rw kk byte isV h hh x y z : Nat}
    (hsb : sb % 1024 = 0) (hj : j < 8) (hrw : rw < 128) (hkk : kk < 16)
    (hb : byte < 2) (hV : isV ≤ 1) (hH : h ≤ 1) (hhh : hh ≤ 1) (hx : x < 64) (hy : y < 64)
    (hz : z < 2)
    (hw : TensorCopy.writeLoc (kvCopySpec Q cta col row
      (sb + 32768 * σ + 16384 * hh + 98304 * isV + 8192 * h) bar) x y z =
      some ⟨.shared, cta, TensorSwizzle.offset .b128 0 (sb + 32768 * σ + 32 * (j % 4) +
        16384 * (j / 4) + (128 * (rw % 8) + 1024 * (rw / 8) + 2 * kk) + byte)⟩) :
    isV = 0 ∧ hh = j / 4 ∧ h = rw / 64 ∧ y = rw % 64 ∧ x = 16 * (j % 4) + kk ∧ z = byte := by
  rw [kv_loc Q cta col row _ bar hx hy hz] at hw
  have addr := Loc.mk.inj (Option.some.inj hw)
  obtain ⟨-, -, addr⟩ := addr
  obtain ⟨t, ht⟩ : ∃ t, sb + 32768 * σ + 16384 * (j / 4) = 1024 * t := ⟨(sb + 32768 * σ +
    16384 * (j / 4)) / 1024, by omega⟩
  have mma : sb + 32768 * σ + 32 * (j % 4) + 16384 * (j / 4) +
      (128 * (rw % 8) + 1024 * (rw / 8) + 2 * kk) + byte =
      (128 * rw + (32 * (j % 4) + 2 * kk + byte)) + 1024 * t := by omega
  rw [mma, b128_shift, Nat.zero_add] at addr
  have r1 := b128_range (1024 * t) (128 * rw + (32 * (j % 4) + 2 * kk + byte))
  have r2 := b128_range (sb + 32768 * σ + 16384 * hh + 98304 * isV + 8192 * h)
    (128 * y + 2 * x + z)
  have hrow : 128 * ((128 * rw + (32 * (j % 4) + 2 * kk + byte)) / 128) = 128 * rw := by omega
  have hrow2 : 128 * ((128 * y + 2 * x + z) / 128) = 128 * y := by omega
  rw [hrow] at r1
  rw [hrow2] at r2
  have pin : isV = 0 ∧ hh = j / 4 ∧ h = rw / 64 := by omega
  obtain ⟨rfl, rfl, rfl⟩ := pin
  have shift := b128_shift (1024 * t) (128 * (rw % 64) + (32 * (j % 4) + 2 * kk + byte))
    (8 * (rw / 64))
  rw [show 128 * (rw % 64) + (32 * (j % 4) + 2 * kk + byte) + 1024 * (8 * (rw / 64)) =
    128 * rw + (32 * (j % 4) + 2 * kk + byte) by omega,
    show 1024 * t + 1024 * (8 * (rw / 64)) = sb + 32768 * σ + 16384 * (j / 4) + 98304 * 0 +
    8192 * (rw / 64) by omega] at shift
  rw [shift] at addr
  have inj := b128_inj _ (show TensorSwizzle.offset .b128
      (sb + 32768 * σ + 16384 * (j / 4) + 98304 * 0 + 8192 * (rw / 64)) (128 * y + 2 * x + z) =
      TensorSwizzle.offset .b128
      (sb + 32768 * σ + 16384 * (j / 4) + 98304 * 0 + 8192 * (rw / 64))
      (128 * (rw % 64) + (32 * (j % 4) + 2 * kk + byte)) by omega)
  omega

/-- **The address of a byte of a QK MMA's B operand** (K-major, 128-byte swizzle). -/
theorem qk_b_addr {s : TcMma.OperandSpec} {st rw kk byte : Nat} (hD : s.descriptor = qkDesc)
    (hs : s.b = ⟨st, 0, 1024, 0, false, false, .b128⟩) (hr : rw < 128) (hk : kk < 16)
    (hb : byte < 2) :
    ∃ cta, s.byteLoc .b (2 * (rw * 16 + kk) + byte) = some ⟨.shared, cta,
      TensorSwizzle.offset .b128 0 (st + (128 * (rw % 8) + 1024 * (rw / 8) + 2 * kk) + byte)⟩ := by
  have hv := qkDesc_valid
  simp only [qkDesc] at hv
  unfold TcMma.OperandSpec.byteLoc
  simp only [hD, qkDesc, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size,
    TcMma.Kind.k, TcMma.Kind.width, hs]
  simp [hv]
  have e1 : (2 * (rw * 16 + kk) + byte) / 32 = rw := by omega
  have e2 : (2 * (rw * 16 + kk) + byte) / 2 % 16 = kk := by omega
  have e3 : byte % 2 = byte := by omega
  have e4 : rw % 128 = rw := by omega
  simp only [e1, e2, e3, e4]
  refine ⟨hr, s.lowCta, ?_⟩
  unfold TcShared.byteAddress
  simp [hr, hb, TcShared.linear, TcShared.Swizzle.sectors, TcShared.Swizzle.offset]

/-- **The address of a byte of a PV MMA's B operand** (MN-major, 128-byte swizzle): the V column
`rw` is the byte `2 (rw % 64)` of the 128-byte row of the token `kk`, in the half `rw / 64`. -/
theorem pv_b_addr {s : TcMma.OperandSpec} {st rw kk byte : Nat} (hD : s.descriptor = pvDesc)
    (hs : s.b = ⟨st, 16384, 1024, 0, false, false, .b128⟩) (hr : rw < 128) (hk : kk < 16)
    (hb : byte < 2) :
    ∃ cta, s.byteLoc .b (2 * (rw * 16 + kk) + byte) = some ⟨.shared, cta,
      TensorSwizzle.offset .b128 0 (st + (2 * (rw % 64) + 16384 * (rw / 64) + 128 * kk) +
        byte)⟩ := by
  have hv := pvDesc_valid
  simp only [pvDesc] at hv
  unfold TcMma.OperandSpec.byteLoc
  simp only [hD, pvDesc, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size,
    TcMma.Kind.k, TcMma.Kind.width, hs]
  simp [hv]
  have e1 : (2 * (rw * 16 + kk) + byte) / 32 = rw := by omega
  have e2 : (2 * (rw * 16 + kk) + byte) / 2 % 16 = kk := by omega
  have e3 : byte % 2 = byte := by omega
  have e4 : rw % 128 = rw := by omega
  simp only [e1, e2, e3, e4]
  refine ⟨hr, s.lowCta, ?_⟩
  unfold TcShared.byteAddress
  simp [hr, hb, TcShared.linear, TcShared.Swizzle.sectors, TcShared.Swizzle.offset]
  congr 1
  omega

/-- **A byte of a PV MMA's B operand written by a copy**: the V box of the token's slab half, at
the token's row and the column's place. -/
theorem pv_b_geom {Q : Params} {bar : Loc} {cta col row sb σ j rw kk byte isV h hh x y z : Nat}
    (hsb : sb % 1024 = 0) (hj : j < 8) (hrw : rw < 128) (hkk : kk < 16)
    (hb : byte < 2) (hV : isV ≤ 1) (hH : h ≤ 1) (hhh : hh ≤ 1) (hx : x < 64) (hy : y < 64)
    (hz : z < 2)
    (hw : TensorCopy.writeLoc (kvCopySpec Q cta col row
      (sb + 32768 * σ + 16384 * hh + 98304 * isV + 8192 * h) bar) x y z =
      some ⟨.shared, cta, TensorSwizzle.offset .b128 0 (sb + 98304 + 32768 * σ + 2048 * j +
        (2 * (rw % 64) + 16384 * (rw / 64) + 128 * kk) + byte)⟩) :
    isV = 1 ∧ hh = rw / 64 ∧ h = j / 4 ∧ y = 16 * (j % 4) + kk ∧ x = rw % 64 ∧ z = byte := by
  rw [kv_loc Q cta col row _ bar hx hy hz] at hw
  obtain ⟨-, -, addr⟩ := Loc.mk.inj (Option.some.inj hw)
  obtain ⟨t, ht⟩ : ∃ t, sb + 98304 + 32768 * σ + 16384 * (rw / 64) = 1024 * t :=
    ⟨(sb + 98304 + 32768 * σ + 16384 * (rw / 64)) / 1024, by omega⟩
  have mma : sb + 98304 + 32768 * σ + 2048 * j + (2 * (rw % 64) + 16384 * (rw / 64) + 128 * kk) +
      byte = (128 * (16 * j + kk) + (2 * (rw % 64) + byte)) + 1024 * t := by omega
  rw [mma, b128_shift, Nat.zero_add] at addr
  have r1 := b128_range (1024 * t) (128 * (16 * j + kk) + (2 * (rw % 64) + byte))
  have r2 := b128_range (sb + 32768 * σ + 16384 * hh + 98304 * isV + 8192 * h)
    (128 * y + 2 * x + z)
  have hrow : 128 * ((128 * (16 * j + kk) + (2 * (rw % 64) + byte)) / 128) =
      128 * (16 * j + kk) := by omega
  have hrow2 : 128 * ((128 * y + 2 * x + z) / 128) = 128 * y := by omega
  rw [hrow] at r1
  rw [hrow2] at r2
  have pin : isV = 1 ∧ hh = rw / 64 ∧ h = j / 4 := by omega
  obtain ⟨rfl, rfl, rfl⟩ := pin
  have shift := b128_shift (1024 * t) (128 * (16 * (j % 4) + kk) + (2 * (rw % 64) + byte))
    (8 * (j / 4))
  rw [show 128 * (16 * (j % 4) + kk) + (2 * (rw % 64) + byte) + 1024 * (8 * (j / 4)) =
    128 * (16 * j + kk) + (2 * (rw % 64) + byte) by omega,
    show 1024 * t + 1024 * (8 * (j / 4)) = sb + 32768 * σ + 16384 * (rw / 64) + 98304 * 1 +
    8192 * (j / 4) by omega] at shift
  rw [shift] at addr
  have inj := b128_inj _ (show TensorSwizzle.offset .b128
      (sb + 32768 * σ + 16384 * (rw / 64) + 98304 * 1 + 8192 * (j / 4)) (128 * y + 2 * x + z) =
      TensorSwizzle.offset .b128
      (sb + 32768 * σ + 16384 * (rw / 64) + 98304 * 1 + 8192 * (j / 4))
      (128 * (16 * (j % 4) + kk) + (2 * (rw % 64) + byte)) by omega)
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end
end

/-! ## Lib.QkAGeom -/

section

public section

/-! # Where a QK MMA reads the query tile against where the prologue stored it

The A operand of step `j` reads element `(row, kk)` at the swizzle of `start + 128 row +
32 (j % 4) + 2 kk + z` of the tile; the prologue lane `t` stores its word `w` of the store `i` at
`2048 (4 (i % 2) + i / 2) + swz t + 4 w`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX

/-- **The address of a byte of a QK MMA's A operand** (K-major, 128-byte swizzle). -/
theorem qk_a_addr {s : TcMma.OperandSpec} {st rw kk byte : Nat} (hD : s.descriptor = qkDesc)
    (haT : s.aTmem = none) (hs : s.a = ⟨st, 0, 1024, 0, false, false, .b128⟩) (hr : rw < 64)
    (hk : kk < 16) (hb : byte < 2) :
    s.byteLoc .a (2 * (rw * 16 + kk) + byte) = some ⟨.shared, s.lowCta,
      TensorSwizzle.offset .b128 0 (st + (128 * (rw % 8) + 1024 * (rw / 8) + 2 * kk) + byte)⟩ := by
  have hv := qkDesc_valid
  simp only [qkDesc] at hv
  unfold TcMma.OperandSpec.byteLoc
  simp only [hD, qkDesc, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size,
    TcMma.Kind.k, TcMma.Kind.width, hs, haT]
  simp [hv]
  have e1 : (2 * (rw * 16 + kk) + byte) / 32 = rw := by omega
  have e2 : (2 * (rw * 16 + kk) + byte) / 2 % 16 = kk := by omega
  have e3 : byte % 2 = byte := by omega
  have e4 : rw % 64 = rw := by omega
  simp only [e1, e2, e3, e4]
  refine ⟨hr, ?_⟩
  unfold TcShared.byteAddress
  simp [hr, hb, TcShared.linear, TcShared.Swizzle.sectors, TcShared.Swizzle.offset]

theorem b128_eq (base v : Nat) : TensorSwizzle.offset .b128 base v =
    128 * (v / 128) + 16 * ((v / 16 % 8) ^^^ ((base / 128 + v / 128) % 8)) + v % 16 := by
  simp only [TensorSwizzle.offset, TensorSwizzle.chunk, TensorSwizzle.mask,
    TensorSwizzle.sectors, BitVec.toNat_xor, BitVec.toNat_ofNat]
  simp

theorem qSwz_eq : ∀ t < 128, qSwz t = 128 * (t / 8) + 16 * ((t % 8) ^^^ (t / 8 % 8)) := by
  decide +kernel

theorem xor_lt : ∀ a < 8, ∀ b < 8, (a ^^^ b) < 8 := by decide

theorem xor_cancel : ∀ a < 8, ∀ b < 8, ∀ c < 8, (a ^^^ c) = (b ^^^ c) → a = b := by decide

/-- **The prologue store of a byte of the A operand**: the thread, store and word of the store
whose location is the byte's. -/
theorem qk_a_geom {sb j rw kk byte t i w b : Nat} (hsb : sb % 1024 = 0) (hj : j < 8)
    (hrw : rw < 64) (hkk : kk < 16) (hb : byte < 2) (ht : t < 128) (hi : i < 8) (hw : w < 4)
    (hb' : b < 4)
    (h : TensorSwizzle.offset .b128 0 (((sb + 196608) / 16 + (2 * (j % 4) + 512 * (j / 4))) * 16 +
      (128 * (rw % 8) + 1024 * (rw / 8) + 2 * kk) + byte) =
      sb + qSwz t + (196608 + 2048 * qGroup i) + 4 * w + b) :
    i = 2 * (rw / 16) + j / 4 ∧ t = 8 * (rw % 16) + (2 * (j % 4) + kk / 8) ∧
      w = kk % 8 / 2 ∧ b = 2 * (kk % 2) + byte := by
  obtain ⟨u, hu⟩ : ∃ u, sb + 196608 = 1024 * u := ⟨(sb + 196608) / 1024, by omega⟩
  have mma : ((sb + 196608) / 16 + (2 * (j % 4) + 512 * (j / 4))) * 16 +
      (128 * (rw % 8) + 1024 * (rw / 8) + 2 * kk) + byte =
      (128 * rw + 32 * (j % 4) + 2 * kk + byte) + 1024 * (u + 8 * (j / 4)) := by omega
  rw [mma, b128_shift, b128_eq, Nat.zero_add] at h
  have e1 : (128 * rw + 32 * (j % 4) + 2 * kk + byte) / 128 = rw := by omega
  have e2 : (128 * rw + 32 * (j % 4) + 2 * kk + byte) / 16 % 8 = 2 * (j % 4) + kk / 8 := by
    omega
  have e3 : (1024 * (u + 8 * (j / 4))) / 128 = 8 * (u + 8 * (j / 4)) := by omega
  have e4 : (8 * (u + 8 * (j / 4)) + rw) % 8 = rw % 8 := by omega
  rw [e1, e3, e4, e2] at h
  rw [qSwz_eq t ht] at h
  have x1 := xor_lt (2 * (j % 4) + kk / 8) (by omega) (rw % 8) (by omega)
  have x2 := xor_lt (t % 8) (by omega) (t / 8 % 8) (by omega)
  have g1 := qGroup_lt i hi
  have hg : qGroup i = i % 2 * 4 + i / 2 := rfl
  have step : (2 * (j % 4) + kk / 8) ^^^ (rw % 8) = (t % 8) ^^^ (t / 8 % 8) ∧
      8 * (rw / 8) + rw % 8 = rw ∧ t / 8 = rw % 16 := by
    refine ⟨by omega, by omega, by omega⟩
  obtain ⟨hx, -, ht8⟩ := step
  have : t / 8 % 8 = rw % 8 := by omega
  rw [this] at hx
  have := xor_cancel _ (by omega) _ (by omega) _ (by omega) hx.symm
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **The element the lane's store holds**: half `n` of a lane at the tile position of the
element `(row, 16 j + kk)`. -/
theorem qElem_pos {Q : Params} {L : Launch} {g j row kk : Nat} (hj : j < 8) (hrow : row < 64)
    (hkk : kk < 16) (ht : g % L.block = 8 * (row % 16) + (2 * (j % 4) + kk / 8)) :
    qElem Q L g (8 * (2 * (row / 16) + j / 4) + 2 * (kk % 8 / 2) + kk % 2) =
      qMat Q L (g / L.block) row (16 * j + kk) := by
  unfold qElem
  generalize g % L.block = t at ht ⊢
  have hn : (8 * (2 * (row / 16) + j / 4) + 2 * (kk % 8 / 2) + kk % 2) / 16 = row / 16 := by
    rcases (by omega : j / 4 = 0 ∨ j / 4 = 1) with h | h <;> rw [h] <;> omega
  have ht8 : t / 8 = row % 16 := by omega
  congr 1
  · unfold qTileRow
    rw [hn, ht8]
    omega
  · unfold qDim
    omega

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.RescaleWord -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof PTX.Assumption
open Ref.Softmax (coreMin minV minI)

noncomputable section

/-- The value register 1544 holds after the first minimum of the rescale decision. -/
@[expose] def minWord (x y : Value) : Value := (minV x y).toOption.getD (V5.Core.b32 0)

private theorem lane_min (x y : FVal) :
    minI.lane [x, y] = some (.val (FVal.minMax false false x y)) := by
  simp [FloatInstr.lane, FloatInstr.rule, FloatInstr.ieee, FloatInstr.flushIn, minMaxOp]

private theorem coreMin_eval (a b : Value) : coreMin a b = (do
    let x ← classify .f32 a
    let y ← classify .f32 b
    pure ((FVal.minMax false false x y).toValue .f32)) := by
  simp only [coreMin, floatLane, ite_true]
  cases classify .f32 a <;> cases classify .f32 b <;>
    simp [bind, Except.bind, lane_min]

private theorem rebuild_scalar {v : Value} (hv : v.bytes = 4)
    (h : (∃ w x, v = .bits w x) ∨ (∃ f x, v = .float f x) ∨ ∃ f, v = .nan f) :
    rebuild 3 (v.toBytes.map some) = .ok v := by
  have e : v.toBytes = [(v, 0), (v, 1), (v, 2), (v, 3)] := by
    rcases h with ⟨w, x, rfl⟩ | ⟨f, x, rfl⟩ | ⟨f, rfl⟩ <;>
      simp_all [Value.toBytes, Value.byteAt, List.range_succ]
  simp [rebuild, hv, e]
  rfl

private theorem rebuild_datum (c : FVal) :
    rebuild 3 ((c.toValue .f32).toBytes.map some) = .ok (c.toValue .f32) := by
  apply rebuild_scalar (Ref.Epilogue.d32_toValue c).2.1
  rcases c with s | r | s | p
  · cases s <;> simp [FVal.toValue]
  · simp [FVal.toValue]
  · cases s <;> simp [FVal.toValue]
  · cases p <;> simp [FVal.toValue]

private theorem rebuild_real (r : EReal) :
    rebuild 3 ((erealValue .f32 r).toBytes.map some) = .ok (erealValue .f32 r) := by
  unfold erealValue
  split_ifs
  · exact rebuild_datum _
  · exact rebuild_datum _
  · exact rebuild_scalar rfl (.inr (.inl ⟨_, _, rfl⟩))

/-- A minimum of scalar data is stored and rebuilt as a single scalar datum. -/
theorem minWord_rebuild {a b : Value} (ha : Ref.Epilogue.D32 a) (hb : Ref.Epilogue.D32 b) :
    Ref.Epilogue.D32 (minWord a b) ∧
      rebuild 3 ((minWord a b).toBytes.map some) = .ok (minWord a b) := by
  have core (h : V5.Step.idealBin (fun x y => some (min x y)) a b = none) :
      Ref.Epilogue.D32 (minWord a b) ∧
        rebuild 3 ((minWord a b).toBytes.map some) = .ok (minWord a b) := by
    obtain ⟨x, hx⟩ := ha.1
    obtain ⟨y, hy⟩ := hb.1
    rw [minWord, minV, V5.Step.idealOr, h, Option.getD_none, coreMin_eval]
    simp only [hx, hy, bind, Except.bind, pure, Except.pure, Except.toOption, Option.getD_some]
    exact ⟨Ref.Epilogue.d32_toValue _, rebuild_datum _⟩
  rcases Ref.Epilogue.readEReal_d32 ha.1 with hx | ⟨x, hx⟩
  · exact core (by simp [V5.Step.idealBin, hx, bindRead])
  rcases Ref.Epilogue.readEReal_d32 hb.1 with hy | ⟨y, hy⟩
  · exact core (by simp [V5.Step.idealBin, hx, hy, bindRead])
  rw [minWord, minV]
  simp only [V5.Step.idealOr, V5.Step.idealBin, hx, hy, bindRead, Option.map_some,
    Option.getD_some, Except.toOption]
  exact ⟨Ref.Epilogue.d32_erealValue _, rebuild_real _⟩

theorem minWord_dat {a b : Value} (ha : Ref.Epilogue.D32 a) (hb : Ref.Epilogue.D32 b) :
    Ref.Epilogue.D32 (minWord a b) := (minWord_rebuild ha hb).1

private theorem classify_of_read_error {v : Value} {e : Fault}
    (h : readEReal .f32 v = some (.error e)) : classify .f32 v = .error e := by
  unfold readEReal at h
  split at h
  · split_ifs at h
    · simp [pure, Except.pure] at h
    · simp only [readEReal.ofDatum] at h
      split at h <;> simp_all [pure, Except.pure]
  · simp only [readEReal.ofDatum] at h
    split at h <;> simp_all [pure, Except.pure]

private theorem classify_nan_of_read {a : Value} {x : FVal} (h : readEReal .f32 a = none)
    (hc : classify .f32 a = .ok x) : x.isNaN = true := by
  unfold readEReal at h
  split at h
  · split_ifs at h
    rw [hc] at h
    cases x <;> simp_all [FVal.isNaN, readEReal.ofDatum]
  · rw [hc] at h
    cases x <;> simp_all [FVal.isNaN, readEReal.ofDatum]

private theorem coreMin_swap (a b : Value)
    (h : readEReal .f32 a = none ∨ readEReal .f32 b = none) :
    (coreMin a b).toOption = (coreMin b a).toOption := by
  rw [coreMin_eval, coreMin_eval]
  rcases ha : classify .f32 a with f | x <;> rcases hb : classify .f32 b with f' | y <;>
    simp only [bind, Except.bind, pure, Except.pure, Except.toOption]
  case ok.ok =>
    have hn : x.isNaN = true ∨ y.isNaN = true := by
      rcases h with h | h
      · exact .inl (classify_nan_of_read h ha)
      · exact .inr (classify_nan_of_read h hb)
    cases hx : x.isNaN <;> cases hy : y.isNaN <;> simp_all [FVal.minMax]

private theorem coreMin_error_second (a b : Value) {f : Fault}
    (h : classify .f32 b = .error f) : (coreMin a b).toOption = none := by
  rw [coreMin_eval, h]
  cases classify .f32 a <;> rfl

/-- The native minimum has the same outcome in either order when read as an optional value. -/
theorem minV_swap (a b : Value) : (minV a b).toOption = (minV b a).toOption := by
  unfold minV V5.Step.idealOr V5.Step.idealBin
  rcases ha : readEReal .f32 a with _ | (ea | x) <;>
    rcases hb : readEReal .f32 b with _ | (eb | y) <;>
    simp only [bindRead, Option.map_some, Option.getD_none, Option.getD_some, Except.toOption]
  all_goals first
    | exact coreMin_swap a b (.inl ha)
    | exact coreMin_swap a b (.inr hb)
    | simp only [min_comm _ _]
    | exact (coreMin_error_second b a (classify_of_read_error ha)).symm
    | exact coreMin_error_second a b (classify_of_read_error hb)

end
end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end
