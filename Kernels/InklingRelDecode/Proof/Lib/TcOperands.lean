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
public import Lemmas.Hw.Isa.Tmpl
public import Lemmas.V5.Kernel.Descent
public import Lemmas.Hw.Tmem.PairProtocol
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Frame
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Cert.SymExec
public import Core.Async.Tensor.TensorSwizzle
public import Lemmas.Protocol.CountNth
public import Lemmas.V5.Kernel.Next
import Mathlib.Tactic.IntervalCases
import Lemmas.Hw.Step.CommitOrderExtend
public import Core.Thread.Access
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec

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
