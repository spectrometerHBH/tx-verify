-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRoundsOps
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoftMath
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Cert.TypedRun
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Step.TypedBlock
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.Exec.Assumption.Facts
public import Kernels.TmlFa4Fwd.Proof.Ref.StrictEvent
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
public import Kernels.TmlFa4Fwd.Data.Shard0Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
public import Kernels.TmlFa4Fwd.Data.Shard3Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
public import Kernels.TmlFa4Fwd.Data.Shard4Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
public import Kernels.TmlFa4Fwd.Data.Shard5Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Tactics.KernelRfl
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxDataV5
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftStrictBase

public section


/-- Local lookup through the certified softmax instruction slices. -/
local notation "sAtS[" pc "]" => (
  ite (PTX.Kernels.TmlFa4Fwd.Proof.Cert.Shard6.basePc ≤ pc)
    (PTX.Kernels.TmlFa4Fwd.Proof.CodeLookup.shard6Instr pc)
    (ite (PTX.Kernels.TmlFa4Fwd.Proof.Cert.Shard5.basePc ≤ pc)
      (PTX.Kernels.TmlFa4Fwd.Proof.CodeLookup.shard5Instr pc)
      (ite (PTX.Kernels.TmlFa4Fwd.Proof.Cert.Shard4.basePc ≤ pc)
        (PTX.Kernels.TmlFa4Fwd.Proof.CodeLookup.shard4Instr pc)
        (PTX.Kernels.TmlFa4Fwd.Proof.CodeLookup.shard3Instr pc))))

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
noncomputable section
variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The registers `W` an event writes leave the provided and carried facts of site `s` alone. -/
@[expose] def wOkS (s : Nat) (W : List Nat) : Bool :=
  (atdES s).all (fun x => !W.contains x.1) && (atdXS s).all (fun x => !W.contains x.1) &&
    (qtS s).all (fun x => (provS s).contains x.1 || !W.contains x.1) &&
    (xtS s).all (fun x => (provS s).contains x.1 || !W.contains x.1)

theorem not_mem_of_contains {W : List Nat} {r : Nat} (h : (!W.contains r) = true) : r ∉ W :=
  fun hm => by simp at h; exact h hm

theorem not_mem_of_prov {P W : List Nat} {r : Nat} (h : (P.contains r || !W.contains r) = true)
    (hp : (!P.contains r) = true) : r ∉ W := by
  simp only [Bool.not_eq_true'] at hp
  rw [hp, Bool.false_or] at h
  exact not_mem_of_contains h

/-- **The input facts of a crossing** after an event that writes only `W`. -/
theorem inS_typed {s : Nat} {W : List Nat} {t u : TState} (hok : wOkS s W = true)
    (hq : EnvTyped (qtS s) t) (hx : XTyped p (xtS s) t) (ha : EnvTyped (atdES s) t)
    (hax : XTyped p (atdXS s) t) (hev : EnvTyped (evTS s) u) (hevx : XTyped p (evXS s) u)
    (hfr : ∀ r, r ∉ W → u.regs r = t.regs r) :
    EnvTyped (inS s).1 u ∧ XTyped p (inS s).2 u := by
  simp only [wOkS, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨⟨hA, hAX⟩, hQ⟩, hX⟩ := hok
  constructor
  · intro r tg hl
    simp only [inS, StrictEvent.lookup_append] at hl
    cases h1 : (evTS s).lookup r with
    | some tg1 => rw [h1] at hl; cases hl; exact hev r _ h1
    | none =>
      rw [h1, Option.none_or] at hl
      cases h2 : (atdES s).lookup r with
      | some tg2 =>
        rw [h2] at hl
        cases hl
        rw [hfr r (not_mem_of_contains (hA _ (StrictEvent.mem_of_lookup h2)))]
        exact ha r _ h2
      | none =>
        rw [h2, Option.none_or,
          StrictEvent.lookup_filter_key (q := fun r => !(provS s).contains r)] at hl
        split at hl
        · rename_i hpv
          rw [hfr r (not_mem_of_prov (hQ _ (StrictEvent.mem_of_lookup hl)) hpv)]
          exact hq r _ hl
        · cases hl
  · intro r c hm
    simp only [inS, List.mem_append, List.mem_filter] at hm
    rcases hm with (h | h) | ⟨h, hpv⟩
    · exact hevx r c h
    · rw [hfr r (not_mem_of_contains (hAX _ h))]; exact hax r c h
    · rw [hfr r (not_mem_of_prov (hX _ h) hpv)]; exact hx r c h

/-- **The crossing after a site's event**: its post-state continues at `s + 1` with the input
facts. -/
theorem cross {s : Nat} (hN : LandAfter p L g s) {W : List Nat} {t u : TState}
    (hok : wOkS s W = true) (hq : EnvTyped (qtS s) t) (hx : XTyped p (xtS s) t)
    (ha : EnvTyped (atdES s) t) (hax : XTyped p (atdXS s) t) (hev : EnvTyped (evTS s) u)
    (hevx : XTyped p (evXS s) u) (hfr : ∀ r, r ∉ W → u.regs r = t.regs r)
    (hpc : u.pc = s + 1) (hf : u.fault = none) (hsub : u.sub = 0) (hac : u.acc = [])
    (hT : Term L g u) : LandS p L g u :=
  have h := inS_typed hok hq hx ha hax hev hevx hfr
  hN hpc hf hsub hac h.1 h.2 hT

/-- The carried facts of site `s` avoid the registers `W`. -/
@[expose] def hereOk (s : Nat) (W : List Nat) : Bool :=
  nlOk s && (qtS s).all (fun x => !W.contains x.1) && (xtS s).all (fun x => !W.contains x.1)

/-- **A midway sub-step lands at its own site** with the carried facts. -/
theorem landHere {s : Nat} {W : List Nat} (hc : hereOk s W = true) {t u : TState}
    (hpc : u.pc = s) (hf : u.fault = none) (hq : EnvTyped (qtS s) t) (hx : XTyped p (xtS s) t)
    (hfr : ∀ r, r ∉ W → u.regs r = t.regs r) : LandS p L g u := by
  simp only [hereOk, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨hnl, hQ⟩, hX⟩ := hc
  unfold nlOk at hnl
  cases hs : sAtS[s] with
  | none => rw [hs] at hnl; cases hnl
  | some ins =>
    rw [hs] at hnl
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hnl
    refine ⟨u, ins, .refl, hf, by rw [hpc]; exact sAtS_kernel hs, hnl.1, ?_, ?_, ?_⟩
    · rw [hnl.2]; rfl
    · rw [hpc]
      intro r tg hl
      rw [hfr r (not_mem_of_contains (hQ _ (StrictEvent.mem_of_lookup hl)))]
      exact hq r tg hl
    · rw [hpc]
      intro r c hm
      rw [hfr r (not_mem_of_contains (hX _ hm))]
      exact hx r c hm

/-! ## Frames of the events that write no carried register -/

/-- The post-state of a one-step event: the next instruction, the sub-step, the read buffer and
the fault kept, and the registers outside `W`. -/
@[expose] def NF (t : TState) (W : List Nat) (u : TState) : Prop :=
  u.fault = t.fault ∧ u.pc = t.pc + 1 ∧ u.sub = t.sub ∧ u.acc = t.acc ∧
    ∀ r, r ∉ W → u.regs r = t.regs r

theorem nf_next {t : TState} {W : List Nat} : NF t W (next t) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem nf_bar {t : TState} {a : Opnd} {b : Option Opnd} {md : BarMode} {W : List Nat} :
    PTX.EventFrame.CallbackFrame (NF t W) (barTmpl L g t a b md) := by
  unfold barTmpl
  repeat' split
  all_goals first | trivial | exact nf_next

theorem nf_mbar {t : TState} {base : Nat} {off : Int} {tx cnt : Opnd}
    {cl rel : Bool} {sc : MbarScope} {st : Option Nat} :
    PTX.EventFrame.CallbackFrame (NF t (StrictEvent.nwW (.mbarArrive base off tx cnt cl rel sc st)))
      (tmaTmpl L g t (.mbarArrive base off tx cnt cl rel sc st)) := by
  simp only [tmaTmpl]
  apply PTX.EventFrame.ofExec_frame
  repeat' first | (apply PTX.EventFrame.allOk_bind; intro _) | split
  all_goals first
    | (cases st with
        | none => exact nf_next
        | some d =>
          refine ⟨rfl, rfl, rfl, rfl, fun r hr => ?_⟩
          simp only [StrictEvent.nwW, List.mem_cons, List.not_mem_nil, or_false] at hr
          simp [next, mbarStateDest, Function.update_of_ne hr])

theorem nf_fence {t : TState} {op : Op} {W : List Nat} :
    PTX.EventFrame.CallbackFrame (NF t W) (fenceTmpl L g t op) := by
  unfold fenceTmpl
  repeat' (first | split | dsimp only)
  all_goals first | trivial | exact nf_next

theorem nf_waitSt {t : TState} {W : List Nat} :
    PTX.EventFrame.CallbackFrame (NF t W) (tcTmpl L g t .tcWaitSt) := by
  simp only [tcTmpl]
  apply PTX.EventFrame.ofExec_frame
  repeat' first | (apply PTX.EventFrame.allOk_bind; intro _) | split | exact nf_next

theorem nf_warpBar {t : TState} {w : WarpInstr} {W : List Nat} (hk : w.kind = .barWarp) :
    PTX.EventFrame.CallbackFrame (NF t W) (warpTmpl L g t w) := by
  unfold warpTmpl
  split
  all_goals first
    | trivial
    | (simp_all; done)
    | (unfold warpBarTmpl; repeat' split
       all_goals first | trivial | exact nf_next)

/-- The non-local instructions whose events write no register but the state register of an
arrival. -/
@[expose] def nwOpS : Op → Bool
  | .mem a => a.kind == .store && a.srcs.length == 1
  | .warp w => w.kind == .barWarp
  | .barSyncN .. | .barArrive .. | .mbarArrive .. | .fence _ | .tcWaitSt | .tcSt ..
  | .setMaxReg .. => true
  | _ => false

theorem nw_fires {s : Nat} {t u : TState} {e : Event} {op : Op} (h : nwOpS op = true)
    (hsub : t.sub = 0)
    (hw : ∀ ta ss sh, op = .tcSt ta ss sh → Assumptions.all.any (·.tcStWaitLd t.pc) = false)
    (hf : Fires s (eventTmpl Assumptions.all L g t op) e (some u)) :
    NF t (StrictEvent.nwW op) u := by
  cases op <;> simp only [nwOpS, Bool.false_eq_true] at h
  case mem a =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨r, bs, -, rfl⟩ := fires_st h.1 hf
    unfold afterStore
    rw [h.2, hsub]
    simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte]
    exact ⟨rfl, rfl, hsub.symm, rfl, fun _ _ => rfl⟩
  case warp w =>
    simp only [beq_iff_eq] at h
    simp only [eventTmpl] at hf
    exact PTX.EventFrame.callbackFrame_fires (nf_warpBar h) hf
  case barSyncN a b al =>
    simp only [eventTmpl] at hf; exact PTX.EventFrame.callbackFrame_fires nf_bar hf
  case barArrive a b al =>
    simp only [eventTmpl] at hf; exact PTX.EventFrame.callbackFrame_fires nf_bar hf
  case mbarArrive base off tx cnt cl rel sc st =>
    simp only [eventTmpl] at hf
    exact PTX.EventFrame.callbackFrame_fires (StrictEvent.widen_cb nf_mbar) hf
  case fence f =>
    simp only [eventTmpl] at hf; exact PTX.EventFrame.callbackFrame_fires nf_fence hf
  case tcWaitSt =>
    simp only [eventTmpl] at hf; exact PTX.EventFrame.callbackFrame_fires nf_waitSt hf
  case tcSt ta ss sh =>
    obtain ⟨-, -, -, rfl⟩ := fires_tcSt hf (hw ta ss sh rfl)
    exact nf_next
  case setMaxReg inc n =>
    refine PTX.EventFrame.callbackFrame_fires ?_ hf
    simp only [eventTmpl, SetMaxNReg.tmpl]
    split
    · exact nf_next
    · trivial

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Br2 =====
/-! # Bridging the softmax data steps to the generated crossings, part 2:
the event classes of the softmax sites -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The facts at a softmax site before its event. -/
structure PreS (p : Params) (s : Nat) (t : TState) : Prop where
  pc : t.pc = s
  f : t.fault = none
  q : EnvTyped (qtS s) t
  x : XTyped p (xtS s) t
  a : EnvTyped (atdES s) t
  ax : XTyped p (atdXS s) t

theorem ins_ofT {s : Nat} {i ins : Instr} (hs : sAtS[s] = some i)
    (hc : kernel.code[s]? = some ins) : ins = i :=
  Option.some.inj (hc.symm.trans (sAtS_kernel hs))

theorem envTyped_nil' {u : TState} : EnvTyped [] u := fun _ _ h => by simp at h

theorem envTyped_cons {r : Nat} {tg : VTag} {env : List (Nat × VTag)} {u : TState}
    (h1 : ∃ v, u.regs r = some v ∧ tg.sat v) (h2 : EnvTyped env u) :
    EnvTyped ((r, tg) :: env) u := by
  intro r' tg' hl
  simp only [List.lookup_cons] at hl
  split at hl
  · rename_i h; cases hl; simp only [beq_iff_eq] at h; subst h; exact h1
  · exact h2 r' tg' hl

/-! ## Events that write no carried register -/

/-- A site whose event writes no register but an arrival's state register. -/
@[expose] def nwQ (s : Nat) : Bool :=
  match sAtS[s] with
  | some i => nwOpS i.op && (evTS s).isEmpty && (evXS s).isEmpty &&
      wOkS s (StrictEvent.nwW i.op) && !(Assumptions.all.any (·.tcStWaitLd s))
  | none => false

theorem land_nw {s : Nat} (hs : nwQ s = true) (hN : LandAfter p L g s) {t u : TState}
    {e : Event} {ins : Instr} (hP : PreS p s t) (hsub : t.sub = 0) (hac : t.acc = [])
    (hc : kernel.code[s]? = some ins)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hT : Term L g u) :
    LandS p L g u := by
  unfold nwQ at hs
  split at hs
  · rename_i i hi
    obtain rfl := ins_ofT hi hc
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hs
    obtain ⟨⟨⟨⟨hnw, hev⟩, hevx⟩, hok⟩, hsw⟩ := hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := nw_fires hnw hsub (fun _ _ _ _ => by rw [hP.pc]; exact hsw) hf
    exact cross hN hok hP.q hP.x hP.a hP.ax (by rw [hev]; exact envTyped_nil')
      (by rw [hevx]; exact xTyped_nil) h5 (by rw [h2, hP.pc]) (h1.trans hP.f)
      (h3.trans hsub) (h4.trans hac) hT
  · cases hs

/-! ## Events that write one register -/

/-- A site whose event writes the register `d` only, with the tag `tg`. -/
@[expose] def oneQ (s d : Nat) (tg : VTag) : Bool :=
  evTS s == [(d, tg)] && (evXS s).isEmpty && wOkS s [d]

theorem land_one {s d : Nat} {tg : VTag} (hs : oneQ s d tg = true) (hN : LandAfter p L g s)
    {t u : TState} (hP : PreS p s t) (hT : Term L g u) {v : Value} (hv : tg.sat v)
    (hu : u.regs d = some v) (hfr : ∀ r, r ∉ [d] → u.regs r = t.regs r)
    (hpc : u.pc = s + 1) (hf : u.fault = none) (hsub : u.sub = 0) (hac : u.acc = []) :
    LandS p L g u := by
  simp only [oneQ, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hs
  obtain ⟨⟨hev, hevx⟩, hok⟩ := hs
  have he : EnvTyped (evTS s) u := by rw [hev]; exact envTyped_cons ⟨v, hu, hv⟩ envTyped_nil'
  exact cross hN hok hP.q hP.x hP.a hP.ax he (by rw [hevx]; exact xTyped_nil) hfr hpc hf hsub
    hac hT

theorem next_setReg_frame {t : TState} {d : Nat} {v : Value} :
    ∀ r, r ∉ [d] → (next (setReg t d v)).regs r = t.regs r := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp [next, setReg, Function.update_of_ne hr]

theorem next_setReg_self {t : TState} {d : Nat} {v : Value} :
    (next (setReg t d v)).regs d = some v := by
  simp [next, setReg]

/-- A scalar load. -/
@[expose] def ldQ (s d : Nat) : Bool :=
  match sAtS[s] with
  | some i => StrictEvent.ldOk i d && oneQ s d (.bits 32)
  | none => false

theorem land_ld {s d : Nat} (hs : ldQ s d = true) (hN : LandAfter p L g s) {t u : TState}
    {e : Event} {ins : Instr} (hP : PreS p s t) (hsub : t.sub = 0) (hac : t.acc = [])
    (hc : kernel.code[s]? = some ins)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hT : Term L g u)
    (htag : ∀ acc bs, e = ⟨s, .rd acc bs⟩ → ∃ x, rebuild 3 bs = .ok (.bits 32 x)) :
    LandS p L g u := by
  unfold ldQ at hs
  split at hs
  · rename_i i hi
    obtain rfl := ins_ofT hi hc
    simp only [Bool.and_eq_true] at hs
    obtain ⟨acc, bs, he, rfl⟩ := StrictEvent.fires_ld hs.1 hf
    obtain ⟨x, hrb⟩ := htag acc bs he
    rw [afterLoad_ok hsub hac hrb] at hT ⊢
    refine land_one hs.2 hN hP hT ⟨x, rfl⟩ (by simp [setReg]) (fun r hr => ?_)
      (by simp [hP.pc]) (by simp [setReg, hP.f]) rfl rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp [setReg, Function.update_of_ne hr]
  · cases hs

/-- A shuffle. -/
@[expose] def shQ (s d : Nat) : Bool :=
  match sAtS[s] with
  | some i => StrictEvent.shOk i d && oneQ s d (.bits 32)
  | none => false

theorem land_sh {s d : Nat} (hs : shQ s d = true) (hN : LandAfter p L g s) {t u : TState}
    {e : Event} {ins : Instr} (hP : PreS p s t) (hsub : t.sub = 0) (hac : t.acc = [])
    (hc : kernel.code[s]? = some ins)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hT : Term L g u)
    (htag : ∀ md a b c recv ok, e = ⟨s, .shfl md a b c recv ok⟩ → ∃ x, recv = .bits 32 x) :
    LandS p L g u := by
  unfold shQ at hs
  split at hs
  · rename_i i hi
    obtain rfl := ins_ofT hi hc
    simp only [Bool.and_eq_true] at hs
    obtain ⟨md, a, b, c, recv, ok, he, rfl⟩ := StrictEvent.fires_sh hs.1 hf
    obtain ⟨x, rfl⟩ := htag md a b c _ ok he
    exact land_one hs.2 hN hP hT ⟨x, rfl⟩ next_setReg_self next_setReg_frame
      (by simp [next, setReg, hP.pc]) (by simp [next, setReg, hP.f]) hsub hac
  · cases hs

/-- A ballot. -/
@[expose] def vtQ (s d : Nat) : Bool :=
  match sAtS[s] with
  | some i => StrictEvent.vtOk i d && oneQ s d (.bits 32)
  | none => false

theorem land_vt {s d : Nat} (hb32 : L.block % 32 = 0) (hs : vtQ s d = true)
    (hN : LandAfter p L g s) {t u : TState} {e : Event} {ins : Instr} (hP : PreS p s t)
    (hsub : t.sub = 0) (hac : t.acc = []) (hc : kernel.code[s]? = some ins)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hT : Term L g u) :
    LandS p L g u := by
  unfold vtQ at hs
  split at hs
  · rename_i i hi
    obtain rfl := ins_ofT hi hc
    simp only [Bool.and_eq_true] at hs
    obtain ⟨b, rfl⟩ := StrictEvent.fires_vt hb32 hs.1 hf
    exact land_one hs.2 hN hP hT ⟨_, rfl⟩ next_setReg_self next_setReg_frame
      (by simp [next, setReg, hP.pc]) (by simp [next, setReg, hP.f]) hsub hac
  · cases hs

/-- An mbarrier poll. -/
@[expose] def wtQ (s d : Nat) : Bool :=
  match sAtS[s] with
  | some i => StrictEvent.wtOk i d && oneQ s d .pred
  | none => false

theorem land_wt {s d : Nat} (hs : wtQ s d = true) (hN : LandAfter p L g s) {t u : TState}
    {e : Event} {ins : Instr} (hP : PreS p s t) (hsub : t.sub = 0) (hac : t.acc = [])
    (hc : kernel.code[s]? = some ins)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hT : Term L g u) :
    LandS p L g u := by
  unfold wtQ at hs
  split at hs
  · rename_i i hi
    obtain rfl := ins_ofT hi hc
    simp only [Bool.and_eq_true] at hs
    obtain ⟨b, rfl⟩ := StrictEvent.fires_wt hs.1 hf
    exact land_one hs.2 hN hP hT ⟨_, rfl⟩ next_setReg_self next_setReg_frame
      (by simp [next, setReg, hP.pc]) (by simp [next, setReg, hP.f]) hsub hac
  · cases hs

/-! ## Elections -/

/-- An election into the leader register `d` and the predicate `pr`. -/
@[expose] def elQ (s d pr : Nat) : Bool :=
  match sAtS[s] with
  | some ⟨_, .warp w⟩ => w.kind == .elect && w.dsts == [some d, some pr] && w.srcs.isEmpty &&
      w.mask.isSome && d != pr && evTS s == [(d, .bits 32), (pr, .pred)] && (evXS s).isEmpty &&
      wOkS s [d, pr]
  | _ => false

theorem land_el {s d pr : Nat} (hs : elQ s d pr = true) (hN : LandAfter p L g s) {t u : TState}
    {e : Event} {ins : Instr} (hP : PreS p s t) (hsub : t.sub = 0) (hac : t.acc = [])
    (hc : kernel.code[s]? = some ins)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hT : Term L g u) :
    LandS p L g u := by
  unfold elQ at hs
  split at hs
  · rename_i gd w hi
    obtain rfl := ins_ofT hi hc
    obtain ⟨k, ty, dsts, srcs, mask⟩ := w
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Option.isSome_iff_exists,
      bne_iff_ne, ne_eq] at hs
    obtain ⟨⟨⟨⟨⟨⟨⟨hk, hd⟩, hsr⟩, ⟨mk, rfl⟩⟩, hne⟩, hev⟩, hevx⟩, hok⟩ := hs
    subst hk hd hsr
    have hf' : Fires s (electTmpl L g t (some d) pr mk) e (some u) := hf
    unfold electTmpl at hf'
    split at hf'
    · simp [Fires] at hf'
    · split_ifs at hf'
      · simp only [Fires] at hf'
        obtain ⟨inst, leader, -, hu⟩ := hf'
        obtain rfl := Option.some.inj hu
        refine cross hN hok hP.q hP.x hP.a hP.ax ?_ (by rw [hevx]; exact xTyped_nil)
          (fun r hr => ?_) (by simp [next, setReg, hP.pc]) (by simp [next, setReg, hP.f])
          hsub hac hT
        · rw [hev]
          refine envTyped_cons ⟨.bits 32 (BitVec.ofNat 64 leader), ?_, _, rfl⟩
            (envTyped_cons ⟨.pred (laneOf L g == leader), ?_, _, rfl⟩ envTyped_nil')
          · simp [next, setReg, Function.update_of_ne hne]
          · simp [next, setReg]
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [next, setReg, Function.update_of_ne hr.1, Function.update_of_ne hr.2]
      · simp [Fires] at hf'
  · cases hs

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Br3 =====
/-! # Bridging the softmax data steps to the generated crossings, part 3:
Tensor Memory loads and stores, Bias loads -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem setRegs_sa {t : TState} {ds : List Nat} {vals : List Value} :
    (setRegs t ds vals).sub = t.sub ∧ (setRegs t ds vals).acc = t.acc := by
  induction ds generalizing t vals with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    cases vals with
    | nil => exact ⟨rfl, rfl⟩
    | cons v vs =>
      simp only [setRegs]
      exact ⟨ih.1.trans rfl, ih.2.trans rfl⟩

theorem setRegs_sat {P : Value → Prop} {t : TState} {ds : List Nat} {vals : List Value}
    (hnd : ds.Nodup) (hlen : vals.length = ds.length) (hall : ∀ v ∈ vals, P v) :
    ∀ r ∈ ds, ∃ v, (setRegs t ds vals).regs r = some v ∧ P v := by
  induction ds generalizing t vals with
  | nil => intro r hr; simp at hr
  | cons d ds ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      intro r hr
      simp only [setRegs]
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [StrictEvent.setRegs_notMem hnd.1]
        exact ⟨v, by simp [setReg], hall v List.mem_cons_self⟩
      · exact ih hnd.2 hlen (fun w hw => hall w (List.mem_cons_of_mem _ hw)) r hr

/-! ## Tensor Memory loads -/

/-- A score load without a wait. -/
@[expose] def tlQ (s : Nat) : Bool :=
  match sAtS[s] with
  | some ⟨_, .tcLd ds _ .s32x32b none⟩ => !(Assumptions.all.any (·.tcLdWait s)) &&
      evTS s == ds.map (·, .float .f32) && (evXS s).isEmpty && decide ds.Nodup && wOkS s ds
  | _ => false

theorem land_tl {s : Nat} (hs : tlQ s = true) (hN : LandAfter p L g s) {t u : TState}
    {e : Event} {ins : Instr} (hP : PreS p s t) (hsub : t.sub = 0) (hac : t.acc = [])
    (hc : kernel.code[s]? = some ins)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hT : Term L g u)
    (htag : ∀ a vals sh, e = ⟨s, .tc (.ld a vals sh)⟩ → ∀ v ∈ vals, ∃ x, v = .float .f32 x) :
    LandS p L g u := by
  unfold tlQ at hs
  split at hs
  · rename_i gd ds ta hi
    obtain rfl := ins_ofT hi hc
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
      List.isEmpty_iff] at hs
    obtain ⟨⟨⟨⟨hw, hev⟩, hevx⟩, hnd⟩, hok⟩ := hs
    obtain ⟨a, vals, hlen, he, rfl⟩ :=
      fires_tcLd (fun _ h => by cases h) hf (by rw [hP.pc]; exact hw)
    refine cross hN hok hP.q hP.x hP.a hP.ax ?_ (by rw [hevx]; exact xTyped_nil)
      (fun r hr => by rw [StrictEvent.setRegs_notMem hr]; rfl)
      (by rw [StrictEvent.setRegs_skel.1]; simp [next, hP.pc])
      (by rw [StrictEvent.setRegs_skel.2]; exact hP.f) (setRegs_sa.1.trans hsub)
      (setRegs_sa.2.trans hac) hT
    rw [hev]
    exact StrictEvent.setRegs_f32 hnd hlen (htag a vals .s32x32b he)
  · cases hs

/-- A plain-round score load with its implicit wait. -/
@[expose] def rlQ (s : Nat) : Bool :=
  match sAtS[s] with
  | some ⟨_, .tcLd ds _ .s32x32b none⟩ => Assumptions.all.any (·.tcLdWait s) && hereOk s ds &&
      evTS s == ds.map (·, .float .f32) && (evXS s).isEmpty && wOkS s []
  | _ => false

/-- **The load of a plain-round chunk** stays at its site with the carried facts. -/
theorem land_rl {s : Nat} (hs : rlQ s = true) {t u : TState} {e : Event} {ins : Instr}
    (hP : PreS p s t) (hsub : t.sub = 0) (hc : kernel.code[s]? = some ins)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) : LandS p L g u := by
  unfold rlQ at hs
  split at hs
  · rename_i gd ds ta hi
    obtain rfl := ins_ofT hi hc
    simp only [Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨hw, hh⟩, -⟩, -⟩, -⟩ := hs
    obtain ⟨vals, rfl⟩ := StrictEvent.fires_rld (by rw [hP.pc]; exact hw) hsub hf
    exact landHere hh hP.pc (by rw [StrictEvent.setRegs_skel.2]; exact hP.f) hP.q hP.x
      (fun r hr => by rw [StrictEvent.setRegs_notMem hr]; rfl)
  · cases hs

/-- **The implicit wait of a plain-round chunk**, then its crossing. -/
theorem land_rw {s : Nat} (hs : rlQ s = true) (hN : LandAfter p L g s) {t u : TState}
    {e : Event} {ins : Instr} (hP : PreS p s t) (hsub : t.sub ≠ 0) (hac : t.acc = [])
    (hc : kernel.code[s]? = some ins)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hT : Term L g u)
    (hev : ∀ ds, (∃ gd ta, sAtS[s] = some ⟨gd, .tcLd ds ta .s32x32b none⟩) →
      ∀ r ∈ ds, ∃ x, t.regs r = some (.float .f32 x)) :
    LandS p L g u := by
  unfold rlQ at hs
  split at hs
  · rename_i gd ds ta hi
    obtain rfl := ins_ofT hi hc
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hs
    obtain ⟨⟨⟨⟨hw, -⟩, hevt⟩, hevx⟩, hok⟩ := hs
    obtain ⟨-, rfl⟩ := fires_tcLd_wait (by rw [hP.pc]; exact hw) hsub hf
    refine cross hN hok hP.q hP.x hP.a hP.ax ?_ (by rw [hevx]; exact xTyped_nil)
      (fun _ _ => rfl) (by simp [next, hP.pc]) hP.f rfl hac hT
    rw [hevt]
    exact envTyped_regs' rfl (StrictEvent.envTyped_f32 (hev ds ⟨gd, ta, hi⟩))
  · cases hs

/-! ## Delayed Tensor Memory stores -/

/-- A P store issued after a wait for the earlier loads. -/
@[expose] def dsQ (s : Nat) : Bool :=
  match sAtS[s] with
  | some ⟨_, .tcSt _ _ _⟩ => Assumptions.all.any (·.tcStWaitLd s) && hereOk s [] &&
      (evTS s).isEmpty && (evXS s).isEmpty && wOkS s []
  | _ => false

theorem land_ds0 {s : Nat} (hs : dsQ s = true) (hb32 : L.block % 32 = 0) {t u : TState}
    {e : Event} {ins : Instr} (hP : PreS p s t) (hsub : t.sub = 0)
    (hc : kernel.code[s]? = some ins)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) : LandS p L g u := by
  unfold dsQ at hs
  split at hs
  · rename_i gd ta ss sh hi
    obtain rfl := ins_ofT hi hc
    simp only [Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨hw, hh⟩, -⟩, -⟩, -⟩ := hs
    simp only at hf
    rw [eventTmpl_tcSt_wait (by rw [hP.pc]; exact hw) hsub hb32] at hf
    obtain rfl := Option.some.inj hf.2
    exact landHere hh hP.pc hP.f hP.q hP.x (fun _ _ => rfl)
  · cases hs

theorem land_ds1 {s : Nat} (hs : dsQ s = true) (hN : LandAfter p L g s) {t u : TState}
    {e : Event} {ins : Instr} (hP : PreS p s t) (hsub : t.sub ≠ 0) (hac : t.acc = [])
    (hc : kernel.code[s]? = some ins)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hT : Term L g u) :
    LandS p L g u := by
  unfold dsQ at hs
  split at hs
  · rename_i gd ta ss sh hi
    obtain rfl := ins_ofT hi hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hs
    obtain ⟨⟨⟨⟨hw, -⟩, hev⟩, hevx⟩, hok⟩ := hs
    simp only at hf
    rw [eventTmpl_tcSt_afterWait (by rw [hP.pc]; exact hw) hsub] at hf
    have hres : ∃ m, (∃ a vals, m = .tc (.st a vals sh) (next { t with sub := 0 })) ∧
        Fires s m e (some u) := by
      cases sh <;> (
        simp only [tcTmpl] at hf
        exact allOk_fires_some
          (by repeat' first | (apply PTX.EventFrame.allOk_bind; intro _) | split |
            exact ⟨_, _, rfl⟩) hf)
    obtain ⟨m, ⟨a, vals, rfl⟩, hm⟩ := hres
    obtain rfl := Option.some.inj hm.2
    exact cross hN hok hP.q hP.x hP.a hP.ax (by rw [hev]; exact envTyped_nil')
      (by rw [hevx]; exact xTyped_nil) (fun _ _ => rfl) (by simp [next, hP.pc]) hP.f rfl hac hT
  · cases hs

/-! ## Bias loads -/

/-- A weak vector load into `ds` located directly. -/
@[expose] def ldNOk (ins : Instr) (ds : List Nat) : Bool :=
  match ins.op with
  | .mem a => a.rule == some .threadAccess && a.locSpace?.isSome && a.kind == .load &&
      a.sem == .weak && !a.nc && a.regs == ds &&
      match a.addr.base with
      | .reg _ _ => true
      | _ => false
  | _ => false

theorem fires_ldN {s : Nat} {ds : List Nat} {t u : TState} {e : Event} {ins : Instr}
    (hok : ldNOk ins ds = true)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    ∃ acc bs, e = ⟨s, .rd acc bs⟩ ∧ u = afterLoad t ds bs := by
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [ldNOk, Bool.false_eq_true] at hok
  rename_i a
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isSome_iff_exists] at hok
  obtain ⟨⟨⟨⟨⟨⟨hr, sp, hsp⟩, hk⟩, hsem⟩, hnc⟩, hd⟩, hb⟩ := hok
  split at hb
  · rename_i b bw hbase
    simp only at hf
    simp only [eventTmpl] at hf
    rw [memTmpl_direct_weakLoad hr hsp hbase hk hsem, hnc, hd] at hf
    simp only [loadTmpl, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hf
    cases heff : effAddr L g t sp b a.addr.off with
    | error f => simp only [heff, Fires] at hf; cases hf.2
    | ok loc =>
      simp only [heff] at hf
      cases ha : elemAcc loc (a.elem.width / 8) ds.length t.sub with
      | error f => simp only [ha, Fires] at hf; cases hf.2
      | ok acc =>
        simp only [ha, Fires] at hf
        obtain ⟨bs, -, he, ho⟩ := hf
        exact ⟨acc, bs, he, Option.some.inj ho⟩
  · cases hb

/-- A Bias load of four words. -/
@[expose] def bldQ (s : Nat) : Bool :=
  match sAtS[s] with
  | some i => match i.op with
    | .mem a => ldNOk i a.regs && a.regs.length == 4 && decide a.regs.Nodup &&
        evXS s == a.regs.map (·, .bw) && (evTS s).isEmpty && wOkS s a.regs && hereOk s []
    | _ => false
  | none => false

theorem land_bld {s : Nat} (hs : bldQ s = true) (hN : LandAfter p L g s) {t u : TState}
    {e : Event} {ins : Instr} (hP : PreS p s t) (hlen : t.acc.length = t.sub) (h4 : t.sub < 4)
    (hacc : ∀ v ∈ t.acc, Softmax.biasOk v = true) (hc : kernel.code[s]? = some ins)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) (hT : Term L g u)
    (htag : ∀ acc bs, e = ⟨s, .rd acc bs⟩ → ∃ x, rebuild 3 bs = .ok x ∧ Softmax.biasOk x = true) :
    LandS p L g u := by
  unfold bldQ at hs
  split at hs
  · rename_i i hi
    obtain rfl := ins_ofT hi hc
    split at hs
    · rename_i a ha
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at hs
      obtain ⟨⟨⟨⟨⟨⟨hok, hl4⟩, hnd⟩, hevx⟩, hev⟩, hw⟩, hh⟩ := hs
      obtain ⟨acc, bs, he, rfl⟩ := fires_ldN hok hf
      obtain ⟨x, hrb, hx⟩ := htag acc bs he
      unfold afterLoad at hT ⊢
      rw [hrb] at hT ⊢
      simp only at hT ⊢
      split
      · exact landHere hh hP.pc hP.f hP.q hP.x (fun _ _ => rfl)
      · rename_i hge
        simp only [hge, ↓reduceIte] at hT
        have h3 : t.sub = 3 := by omega
        refine cross hN hw hP.q hP.x hP.a hP.ax (by rw [hev]; exact envTyped_nil') ?_
          (fun r hr => by simp only; rw [StrictEvent.setRegs_notMem hr])
          (by simp [hP.pc]) (by simp only; rw [StrictEvent.setRegs_skel.2]; exact hP.f) rfl rfl hT
        rw [hevx]
        intro r c hm
        simp only [List.mem_map, Prod.mk.injEq] at hm
        obtain ⟨r', hr', rfl, rfl⟩ := hm
        exact setRegs_sat (P := fun v => Softmax.biasOk v = true) hnd
          (by simp [hl4, hlen, h3]) (fun v hv => by
            rcases List.mem_append.mp hv with hv | hv
            · exact hacc v hv
            · simp at hv; subst hv; exact hx) r' hr'
    · cases hs
  · cases hs

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Br4 =====
/-! # Bridging the softmax data steps to the generated crossings, part 4:
the site-provided facts, the termination of the post-states, the decided site table -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-! ## Destination registers read through the shards -/

/-- The destination register of an instruction (as `Softmax.dstAt`). -/
@[expose] def dstOfI (ins : Instr) : Nat :=
  match ins.op with
  | .move m => match m.dsts with | some r :: _ => r | _ => 0
  | .int i => match i.dsts with | some r :: _ => r | _ => 0
  | .warp w => match w.dsts with | some r :: _ => r | _ => 0
  | .mem m => match m.dsts with | some r :: _ => r | _ => 0
  | .float f => match f.dsts with | some r :: _ => r | _ => 0
  | .cvt c => c.d
  | .addr (.cvta _ _ _ d _) => d
  | .addr (.mapa _ _ d _ _) => d
  | .addr (.isspacep _ d _) => d
  | .addr (.getctarank _ _ d _) => d
  | .mbarWait r .. => r
  | _ => 0

/-- The second destination register of an instruction (as `Softmax.dst1At`). -/
@[expose] def dst1OfI (ins : Instr) : Nat :=
  match ins.op with
  | .move m => (m.dsts[1]?).join.getD 0
  | .mem m => (m.dsts[1]?).join.getD 0
  | .warp w => (w.dsts[1]?).join.getD 0
  | _ => 0

/-- The destination register at `pc`, read through the shards. -/
@[expose] def dstT (pc : Nat) : Nat := ((sAtS[pc]).map dstOfI).getD 0

/-- The second destination register at `pc`, read through the shards. -/
@[expose] def dst1T (pc : Nat) : Nat := ((sAtS[pc]).map dst1OfI).getD 0

theorem dstAt_T {pc : Nat} (h : (sAtS[pc]).isSome = true) : Softmax.dstAt pc = dstT pc := by
  cases hs : sAtS[pc] with
  | none => rw [hs] at h; cases h
  | some ins =>
    have hc : Decoded.kernel.code[pc]? = some ins := sAtS_kernel hs
    simp only [dstT, hs, Option.map_some, Option.getD_some]
    cases ins with
    | mk gd op => cases op <;> simp only [Softmax.dstAt, dstOfI, hc] <;> rfl

theorem dst1At_T {pc : Nat} (h : (sAtS[pc]).isSome = true) : Softmax.dst1At pc = dst1T pc := by
  cases hs : sAtS[pc] with
  | none => rw [hs] at h; cases h
  | some ins =>
    have hc : Decoded.kernel.code[pc]? = some ins := sAtS_kernel hs
    simp only [dst1T, hs, Option.map_some, Option.getD_some]
    cases ins with
    | mk gd op => cases op <;> simp only [Softmax.dst1At, dst1OfI, hc]

/-! ## The startup registers -/

/-- The startup registers' tags. -/
@[expose] def startEnvS : List (Nat × VTag) :=
  [(1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]

/-- The startup registers through the first shard. -/
@[expose] def startPcs : List (Nat × Nat) :=
  [(35, 1062), (133, 1069), (174, 1072), (131, 2390), (25, 2535), (102, 6495), (149, 6497),
    (11, 7500), (10, 7501), (12, 7502), (13, 7503), (19, 7506)]

private theorem startPcs_ok : startPcs.all (fun x =>
    match shardInstr Shard0.shardCode Shard0.basePc x.1 with
    | some ins => dstOfI ins == x.2
    | none => false) = true := by decide +kernel

theorem dstAt_start {pc r : Nat} (h : (pc, r) ∈ startPcs) : Softmax.dstAt pc = r := by
  have h1 := List.all_eq_true.mp startPcs_ok _ h
  simp only at h1
  split at h1
  · rename_i ins hs
    simp only [beq_iff_eq] at h1
    have hc : Decoded.kernel.code[pc]? = some ins := shard_code Shard0.shardCode_ok hs
    subst h1
    cases ins with
    | mk gd op => cases op <;> simp only [Softmax.dstAt, dstOfI, hc] <;> rfl
  · cases h1

theorem startEnv_of {t : TState} (hst : Softmax.Control.StartRegs p L g t) :
    EnvTyped startEnvS t := by
  simp only [Softmax.Control.StartRegs, dstAt_start (by decide : (35, 1062) ∈ startPcs),
    dstAt_start (by decide : (133, 1069) ∈ startPcs),
    dstAt_start (by decide : (174, 1072) ∈ startPcs),
    dstAt_start (by decide : (131, 2390) ∈ startPcs),
    dstAt_start (by decide : (25, 2535) ∈ startPcs),
    dstAt_start (by decide : (102, 6495) ∈ startPcs),
    dstAt_start (by decide : (149, 6497) ∈ startPcs),
    dstAt_start (by decide : (11, 7500) ∈ startPcs),
    dstAt_start (by decide : (10, 7501) ∈ startPcs),
    dstAt_start (by decide : (12, 7502) ∈ startPcs),
    dstAt_start (by decide : (13, 7503) ∈ startPcs),
    dstAt_start (by decide : (19, 7506) ∈ startPcs)] at hst
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hst
  intro r tg hl
  have hm := StrictEvent.mem_of_lookup hl
  simp only [startEnvS, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, h1, _, rfl⟩
  · exact ⟨_, h2, _, rfl⟩
  · exact ⟨_, h3, _, rfl⟩
  · exact ⟨_, h4, _, rfl⟩
  · exact ⟨_, h5, _, rfl⟩
  · exact ⟨_, h6, _, rfl⟩
  · exact ⟨_, h7, _, rfl⟩
  · exact ⟨_, h8, _, rfl⟩
  · exact ⟨_, h9, _, rfl⟩
  · exact ⟨_, h10, _, rfl⟩
  · exact ⟨_, h11, _, rfl⟩
  · exact ⟨_, h12, _, rfl⟩

theorem atdEL_ok : atdEL.all (fun x => x.2 == startEnvS ||
    ((x.1 == 3102 || x.1 == 3103) && x.2 == (7247, .bits 32) :: startEnvS)) = true := by
  decide +kernel

theorem lookup_mem_pair {α : Type} {l : List (Nat × α)} {a : Nat} {b : α}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hk; cases h; simp only [beq_iff_eq] at hk; subst hk; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- **The site-provided tags** from the startup registers (and the batch word at the first two
sites). -/
theorem atdES_of {s : Nat} {t : TState} (hst : Softmax.Control.StartRegs p L g t)
    (h7 : s = 3102 ∨ s = 3103 → ∃ x, t.regs 7247 = some (.bits 32 x)) :
    EnvTyped (atdES s) t := by
  have hse := startEnv_of hst
  unfold atdES
  cases hl : atdEL.lookup s with
  | none => exact envTyped_nil'
  | some l =>
    have h := List.all_eq_true.mp atdEL_ok _ (lookup_mem_pair hl)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Option.getD_some]
    rcases h with h | ⟨h1, h2⟩
    · rw [h]; exact hse
    · rw [h2]
      obtain ⟨x, hx⟩ := h7 h1
      exact envTyped_cons ⟨_, hx, x, rfl⟩ hse

/-! ## The Bias halves -/

/-- The Bias half registers of the round `b`, through the shards. -/
@[expose] def halfT (b : Bool) (c : Fin 16) (h : Fin 8) : Nat :=
  if h.val % 2 = 0 then dstT ((Softmax.Site.bld b c).pc + 4 - h.val / 2)
  else dst1T ((Softmax.Site.bld b c).pc + 4 - h.val / 2)

/-- The Bias half facts of the round `b`. -/
@[expose] def halfL (b : Bool) : List (Nat × XC) :=
  (List.finRange 16).flatMap fun c => (List.finRange 8).map fun h => (halfT b c h, .half)

theorem halfPc_some (b : Bool) (c : Fin 16) (h : Fin 8) :
    (sAtS[(Softmax.Site.bld b c).pc + 4 - h.val / 2]).isSome = true := by
  revert c h; cases b <;> decide +kernel

theorem rBiasHalf_T (b : Bool) (c : Fin 16) (h : Fin 8) :
    Softmax.Data.rBiasHalf b c h = halfT b c h := by
  unfold Softmax.Data.rBiasHalf halfT
  split
  · exact dstAt_T (halfPc_some b c h)
  · exact dst1At_T (halfPc_some b c h)

theorem atdXL_ok : atdXL.all (fun x =>
    ([3581, 3583, 3590].contains x.1 && x.2 == halfL false) ||
    ([5269, 5271, 5278].contains x.1 && x.2 == halfL true)) = true := by decide +kernel

theorem halfL_typed {b : Bool} {v : Softmax.V} {t : TState}
    (h : Softmax.Data.BiasHalvesPrefix b v 16 t) : XTyped p (halfL b) t := by
  intro r c hm
  simp only [halfL, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨c', -, h', -, rfl, rfl⟩ := hm
  have hr := h c' c'.isLt h'
  rw [rBiasHalf_T] at hr
  refine ⟨_, hr, ?_⟩
  cases v.bk c' h'.val
  · exact .inr rfl
  · exact .inl ⟨_, rfl⟩

/-- **The site-provided Bias half facts.** -/
theorem atdXS_of {s : Nat} {t : TState} {b : Bool} {v : Softmax.V}
    (hb : s ∈ [3581, 3583, 3590] ∨ s ∈ [5269, 5271, 5278] → b = (decide (5000 < s)))
    (h : (s ∈ [3581, 3583, 3590] ∨ s ∈ [5269, 5271, 5278]) →
      Softmax.Data.BiasHalvesPrefix b v 16 t) : XTyped p (atdXS s) t := by
  unfold atdXS
  cases hl : atdXL.lookup s with
  | none => exact xTyped_nil
  | some l =>
    have hh := List.all_eq_true.mp atdXL_ok _ (lookup_mem_pair hl)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hh
    simp only [Option.getD_some]
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hb (.inl h1)
      have hs : decide (5000 < s) = false := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl <;> rfl
      rw [hs] at this; subst this
      rw [h2]; exact halfL_typed (h (.inl h1))
    · have := hb (.inr h1)
      have hs : decide (5000 < s) = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl <;> rfl
      rw [hs] at this; subst this
      rw [h2]; exact halfL_typed (h (.inr h1))

/-! ## The post-states' local runs stop -/

/-- **Every continuing post-state's local run stops** (the data step lands on a successor state
or on undefined behaviour). -/
theorem term_of (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    {d d' : Softmax.D} {e : Event} (hn : (Softmax.Data.code p L g).next d e = some (some d'))
    {t u : TState} {ins : Instr} (ha : (Softmax.Data.code p L g).AtD d t)
    (hi : (Softmax.Data.code p L g).inv d)
    (hc : kernel.code[(Softmax.Data.code p L g).pc d]? = some ins)
    (hf : Fires ((Softmax.Data.code p L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e
      (some u)) : Term L g u := by
  rcases (Softmax.Data.stepAt hp hg hw d).step ins ha hi hc hf with
    (h | ⟨d1, t1, -, hr, hgd⟩) | ⟨h, -⟩
  · rw [hn] at h; cases h
  · rcases hgd with ⟨ha1, hi1⟩ | ⟨f, ho⟩
    · obtain ⟨ins1, hc1, hl1, hg1⟩ := (Softmax.Data.stepAt hp hg hw d1).site hi1
      have ho := out_event (K := kernel) (A := Assumptions.all) (L := L) (g := g) ha1.1.2.1
        (by rw [ha1.1.1]; exact hc1) (by simp only at hg1; rw [hg1]; rfl) hl1
      exact ⟨t1, hr, _, ho⟩
    · exact ⟨t1, hr, _, ho⟩
  · rw [hn] at h; cases h

/-! ## The decided site table -/

/-- The softmax sites with generated crossings (`landN<s>`). -/
@[expose] def landSites : List Nat :=
  [3102, 3103, 3110, 3111, 3130, 3134, 3138, 3142, 3146, 3150, 3169, 3171, 3192, 3195, 3198,
    3201, 3204, 3207, 3220, 3227, 3369, 3370, 3373, 3420, 3425, 3428, 3446, 3463, 3481, 3498,
    3501, 3506, 3511, 3516, 3521, 3526, 3531, 3536, 3541, 3546, 3551, 3556, 3561, 3566, 3571,
    3576, 3581, 3583, 3590, 4397, 4826, 4835, 4844, 4845, 4847, 4856, 4857, 4858, 4859, 4867,
    4874, 5109, 5112, 5129, 5146, 5163, 5181, 5189, 5194, 5199, 5204, 5209, 5214, 5219, 5224,
    5229, 5234, 5239, 5244, 5249, 5254, 5259, 5264, 5269, 5271, 5278, 5682, 5683, 6508, 6517,
    6526, 6527, 6532, 6541, 6542, 6543, 6544, 6552, 6558, 6676, 6679, 6696, 6713, 6730, 6890,
    6891, 7416, 7425, 7434, 7435, 7437, 7446, 7447, 7448, 7449, 7457, 7463, 7614, 7615, 7616,
    7621, 7622, 7642, 7645, 7648, 7651, 7654, 7657, 7677, 7679, 7700, 7703, 7706, 7709, 7712,
    7715, 7726, 7731, 7732, 7738, 7741]

/-- A generated site away from the startup sites, without Bias half facts. -/
@[expose] def baseOk (s : Nat) : Bool :=
  landSites.contains s && (atdXS s).isEmpty && s != 3102 && s != 3103

/-- **The facts before a site's event** at a generated site. -/
theorem preS_of {s : Nat} (hs : baseOk s = true) {t : TState} (hpc : t.pc = s)
    (hf : t.fault = none) (hq : QS p g t) (hst : Softmax.Control.StartRegs p L g t) :
    PreS p s t := by
  simp only [baseOk, Bool.and_eq_true, List.isEmpty_iff, bne_iff_ne, ne_eq] at hs
  obtain ⟨⟨⟨-, hx⟩, h1⟩, h2⟩ := hs
  refine ⟨hpc, hf, ?_, ?_, atdES_of hst (fun h => by omega), by rw [hx]; exact xTyped_nil⟩
  · have := hq.1; rw [hpc] at this; exact this
  · have := hq.2; rw [hpc] at this; exact this

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Br5 =====
/-! # Bridging the softmax data steps to the generated crossings, part 5:
the site classes at a state's program counter, and the event facts of the successor -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-! ## Event facts from the successor -/

theorem word_of {v : Value} {f : BitVec 64 → Softmax.Control.D} {c : Softmax.Control.D}
    (h : Softmax.Control.word32 v f = some (some c)) : ∃ x, v = .bits 32 x := by
  unfold Softmax.Control.word32 at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

theorem ctl_of {s : Softmax.Site} {v : Softmax.V} {k : Fin 4} {acc : List Value} {e : Event}
    {d' : Softmax.D} (hd : Softmax.Data.dataTag s = none)
    (hn : Softmax.Data.succ p L g ⟨s, v, k, acc⟩ e = some (some d')) :
    ∃ c, Softmax.Control.succ p L g ⟨s, v.ctl, k, acc⟩ e = some (some c) := by
  unfold Softmax.Data.succ at hn
  simp only [hd] at hn
  cases hc : Softmax.Control.succ p L g (Softmax.erase ⟨s, v, k, acc⟩) e with
  | none => rw [hc] at hn; cases hn
  | some o =>
    cases o with
    | none => rw [hc] at hn; cases hn
    | some c => exact ⟨c, hc⟩

theorem flAll_f32 {vals : List Value} {xs : Nat → ℝ} (h : Softmax.flAll vals = some xs) :
    ∀ v ∈ vals, ∃ x, v = .float .f32 x := by
  intro v hv
  unfold Softmax.flAll at h
  split at h
  · rename_i ha
    have h1 := List.all_eq_true.mp ha v hv
    unfold Softmax.fl32 at h1
    split at h1
    · exact ⟨_, rfl⟩
    · cases h1
  · cases h

/-! ## The site classes -/

theorem lA {s : Nat} (hb : baseOk s = true) (hN : ∀ s ∈ landSites, LandAfter p L g s) :
    LandAfter p L g s := by
  simp only [baseOk, Bool.and_eq_true, List.contains_iff_mem] at hb
  exact hN s hb.1.1.1

@[expose] def kNw (s : Nat) : Bool := baseOk s && nwQ s
@[expose] def kLd (s : Nat) : Bool := baseOk s && ldQ s (dstT s)
@[expose] def kSh (s : Nat) : Bool := baseOk s && shQ s (dstT s)
@[expose] def kVt (s : Nat) : Bool := baseOk s && vtQ s (dstT s)
@[expose] def kWt (s : Nat) : Bool := baseOk s && wtQ s (dstT s)
@[expose] def kEl (s : Nat) : Bool := baseOk s && elQ s (dstT s) (dst1T s)
@[expose] def kTl (s : Nat) : Bool := baseOk s && tlQ s
@[expose] def kRl (s : Nat) : Bool := baseOk s && rlQ s
@[expose] def kDs (s : Nat) : Bool := baseOk s && dsQ s
@[expose] def kBld (s : Nat) : Bool := baseOk s && bldQ s

section cls
variable {t u : TState} {e : Event} {ins : Instr} (hN : ∀ s ∈ landSites, LandAfter p L g s)
  (hf : t.fault = none) (hq : QS p g t) (hst : Softmax.Control.StartRegs p L g t)
  (hc : kernel.code[t.pc]? = some ins)
  (hfi : Fires t.pc (eventTmpl Assumptions.all L g t ins.op) e (some u))

include hN hf hq hst hc hfi

theorem k_nw (hk : kNw t.pc = true) (hsub : t.sub = 0) (hac : t.acc = []) (hT : Term L g u) :
    LandS p L g u := by
  simp only [kNw, Bool.and_eq_true] at hk
  exact land_nw hk.2 (lA hk.1 hN) (preS_of hk.1 rfl hf hq hst) hsub hac hc hfi hT

theorem k_ld (hk : kLd t.pc = true) (hsub : t.sub = 0) (hac : t.acc = []) (hT : Term L g u)
    (htag : ∀ acc bs, e = ⟨t.pc, .rd acc bs⟩ → ∃ x, rebuild 3 bs = .ok (.bits 32 x)) :
    LandS p L g u := by
  simp only [kLd, Bool.and_eq_true] at hk
  exact land_ld hk.2 (lA hk.1 hN) (preS_of hk.1 rfl hf hq hst) hsub hac hc hfi hT htag

theorem k_sh (hk : kSh t.pc = true) (hsub : t.sub = 0) (hac : t.acc = []) (hT : Term L g u)
    (htag : ∀ md a b c recv ok, e = ⟨t.pc, .shfl md a b c recv ok⟩ → ∃ x, recv = .bits 32 x) :
    LandS p L g u := by
  simp only [kSh, Bool.and_eq_true] at hk
  exact land_sh hk.2 (lA hk.1 hN) (preS_of hk.1 rfl hf hq hst) hsub hac hc hfi hT htag

theorem k_vt (hb32 : L.block % 32 = 0) (hk : kVt t.pc = true) (hsub : t.sub = 0)
    (hac : t.acc = []) (hT : Term L g u) : LandS p L g u := by
  simp only [kVt, Bool.and_eq_true] at hk
  exact land_vt hb32 hk.2 (lA hk.1 hN) (preS_of hk.1 rfl hf hq hst) hsub hac hc hfi hT

theorem k_wt (hk : kWt t.pc = true) (hsub : t.sub = 0) (hac : t.acc = []) (hT : Term L g u) :
    LandS p L g u := by
  simp only [kWt, Bool.and_eq_true] at hk
  exact land_wt hk.2 (lA hk.1 hN) (preS_of hk.1 rfl hf hq hst) hsub hac hc hfi hT

theorem k_el (hk : kEl t.pc = true) (hsub : t.sub = 0) (hac : t.acc = []) (hT : Term L g u) :
    LandS p L g u := by
  simp only [kEl, Bool.and_eq_true] at hk
  exact land_el hk.2 (lA hk.1 hN) (preS_of hk.1 rfl hf hq hst) hsub hac hc hfi hT

theorem k_tl (hk : kTl t.pc = true) (hsub : t.sub = 0) (hac : t.acc = []) (hT : Term L g u)
    (htag : ∀ a vals sh, e = ⟨t.pc, .tc (.ld a vals sh)⟩ → ∀ v ∈ vals, ∃ x, v = .float .f32 x) :
    LandS p L g u := by
  simp only [kTl, Bool.and_eq_true] at hk
  exact land_tl hk.2 (lA hk.1 hN) (preS_of hk.1 rfl hf hq hst) hsub hac hc hfi hT htag

omit hN in
theorem k_rl (hk : kRl t.pc = true) (hsub : t.sub = 0) : LandS p L g u := by
  simp only [kRl, Bool.and_eq_true] at hk
  exact land_rl hk.2 (preS_of hk.1 rfl hf hq hst) hsub hc hfi

theorem k_rw (hk : kRl t.pc = true) (hsub : t.sub ≠ 0) (hac : t.acc = []) (hT : Term L g u)
    (hev : ∀ ds, (∃ gd ta, sAtS[t.pc] = some ⟨gd, .tcLd ds ta .s32x32b none⟩) →
      ∀ r ∈ ds, ∃ x, t.regs r = some (.float .f32 x)) : LandS p L g u := by
  simp only [kRl, Bool.and_eq_true] at hk
  exact land_rw hk.2 (lA hk.1 hN) (preS_of hk.1 rfl hf hq hst) hsub hac hc hfi hT hev

omit hN in
theorem k_ds0 (hb32 : L.block % 32 = 0) (hk : kDs t.pc = true) (hsub : t.sub = 0) :
    LandS p L g u := by
  simp only [kDs, Bool.and_eq_true] at hk
  exact land_ds0 hk.2 hb32 (preS_of hk.1 rfl hf hq hst) hsub hc hfi

theorem k_ds1 (hk : kDs t.pc = true) (hsub : t.sub ≠ 0) (hac : t.acc = []) (hT : Term L g u) :
    LandS p L g u := by
  simp only [kDs, Bool.and_eq_true] at hk
  exact land_ds1 hk.2 (lA hk.1 hN) (preS_of hk.1 rfl hf hq hst) hsub hac hc hfi hT

theorem k_bld (hk : kBld t.pc = true) (hlen : t.acc.length = t.sub) (h4 : t.sub < 4)
    (hacc : ∀ v ∈ t.acc, Softmax.biasOk v = true) (hT : Term L g u)
    (htag : ∀ acc bs, e = ⟨t.pc, .rd acc bs⟩ →
      ∃ x, rebuild 3 bs = .ok x ∧ Softmax.biasOk x = true) : LandS p L g u := by
  simp only [kBld, Bool.and_eq_true] at hk
  exact land_bld hk.2 (lA hk.1 hN) (preS_of hk.1 rfl hf hq hst) hlen h4 hacc hc hfi hT htag

/-- The startup sites (`setmax`, `bar1`): the batch word is provided. -/
theorem k_st (hk : (landSites.contains t.pc && (atdXS t.pc).isEmpty && nwQ t.pc) = true)
    (h7 : ∃ x, t.regs 7247 = some (.bits 32 x)) (hsub : t.sub = 0) (hac : t.acc = [])
    (hT : Term L g u) : LandS p L g u := by
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.isEmpty_iff] at hk
  obtain ⟨⟨hl, hx⟩, hnw⟩ := hk
  refine land_nw hnw (hN _ hl) ⟨rfl, hf, hq.1, hq.2, atdES_of hst (fun _ => h7), ?_⟩ hsub hac
    hc hfi hT
  rw [hx]; exact xTyped_nil

/-- The sites after the Bias loads of round `b` (fence, barrier, arrival): the Bias halves
are provided. -/
theorem k_bh {b : Bool} {v : Softmax.V}
    (hk : (landSites.contains t.pc && nwQ t.pc && t.pc != 3102 && t.pc != 3103 &&
      (t.pc ∈ [3581, 3583, 3590] ∨ t.pc ∈ [5269, 5271, 5278] → b = decide (5000 < t.pc))) =
        true)
    (hh : Softmax.Data.BiasHalvesPrefix b v 16 t) (hsub : t.sub = 0) (hac : t.acc = [])
    (hT : Term L g u) : LandS p L g u := by
  simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨hl, hnw⟩, h1⟩, h2⟩, hb⟩ := hk
  refine land_nw hnw (hN _ hl) ⟨rfl, hf, hq.1, hq.2, atdES_of hst (fun h => by omega),
    atdXS_of hb (fun _ => hh)⟩ hsub hac hc hfi hT

end cls

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Br6 =====
/-! # Bridging the softmax data steps to the generated crossings, part 6:
the decided site classes of the softmax families -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Kernels.TmlFa4Fwd.Proof
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

theorem c_st : ∀ s : Softmax.Site, s = .setmax ∨ s = .bar1 →
    (landSites.contains s.pc && (atdXS s.pc).isEmpty && nwQ s.pc) = true := by
  rintro s (rfl | rfl) <;> decide +kernel

theorem c_7247 : dstT 3101 = 7247 ∧ (sAtS[3101]).isSome = true := by decide +kernel

theorem c_word : ∀ k, kLd (Softmax.Site.pc (.word k)) = true := by
  intro k; cases k <;> decide +kernel

theorem c_down : ∀ k, kSh (Softmax.Site.pc (.down k)) = true := by
  intro k; cases k <;> decide +kernel

theorem c_up : ∀ k j, kSh (Softmax.Site.pc (.up k j)) = true := by
  intro k; cases k <;> decide +kernel

theorem c_total : ∀ k, kSh (Softmax.Site.pc (.total k)) = true := by
  intro k; cases k <;> decide +kernel

theorem c_vote : ∀ l, kVt (Softmax.Site.pc (.vote l)) = true := by decide +kernel

theorem c_pre : ∀ l, kSh (Softmax.Site.pc (.pre l)) = true := by decide +kernel

theorem c_tiles : kSh (Softmax.Site.pc (.tiles true)) = true := by decide +kernel

theorem c_q : kLd (Softmax.Site.pc .q0) = true ∧ kLd (Softmax.Site.pc .q1) = true ∧
    kLd (Softmax.Site.pc .uk) = true := by
  decide +kernel

theorem c_wt : kWt (Softmax.Site.pc .wq) = true ∧ (∀ r, kWt (Softmax.Site.pc (.ws r)) = true) ∧
    (∀ b, kWt (Softmax.Site.pc (.wb b)) = true) ∧
    (∀ r, kWt (Softmax.Site.pc (.pwend r)) = true) ∧
    (∀ l, kWt (Softmax.Site.pc (.wend l)) = true) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel⟩ <;>
    intro r <;> cases r <;> decide +kernel

theorem c_tl : ∀ c, kTl (Softmax.Site.pc (.sld .first c)) = true ∧
    kTl (Softmax.Site.pc (.sld .bias c)) = true := by
  decide +kernel

theorem c_rl : ∀ c, kRl (Softmax.Site.pc (.sld .plain c)) = true ∧
    kRl (Softmax.Site.pc (.sldw c)) = true := by
  decide +kernel

theorem c_bld : ∀ b c, kBld (Softmax.Site.pc (.bld b c)) = true := by decide +kernel

theorem c_el : ∀ r, kEl (Softmax.Site.pc (.pel r)) = true := by
  intro r; cases r <;> decide +kernel

theorem c_ds : kDs (Softmax.Site.pc (.pst .first 0)) = true ∧
    kDs (Softmax.Site.pc (.pst .bias 0)) = true := by
  decide +kernel

theorem c_nw1 : (∀ pl, kNw (Softmax.Site.pc (.stat pl)) = true) ∧
    kNw (Softmax.Site.pc .finarr) = true ∧ (∀ k, kNw (Softmax.Site.pc (.fin k)) = true) ∧
    (∀ l, kNw (Softmax.Site.pc (.barEnd l)) = true) := by
  decide +kernel

theorem c_nw2 : ∀ r, kNw (Softmax.Site.pc (.narr r)) = true ∧
    (∀ k, kNw (Softmax.Site.pc (.pwst r k)) = true) ∧
    kNw (Softmax.Site.pc (.parr r)) = true ∧ kNw (Softmax.Site.pc (.parr2 r)) = true ∧
    kNw (Softmax.Site.pc (.pws r)) = true ∧
    (∀ q, (r = .plain ∨ q ≠ 0) → kNw (Softmax.Site.pc (.pst r q)) = true) := by
  intro r; cases r <;> decide +kernel

end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Br7 =====
/-! # Bridging the softmax data steps to the generated crossings, part 7:
the landing of every continuing softmax data step (`SoftLandQ`) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-! ## Remaining decided facts -/

theorem c_bh : ∀ b : Bool, ∀ s : Softmax.Site, s = .fence b ∨ s = .bsync b ∨ s = .barr b →
    (landSites.contains s.pc && nwQ s.pc && s.pc != 3102 && s.pc != 3103 &&
      (s.pc ∈ [3581, 3583, 3590] ∨ s.pc ∈ [5269, 5271, 5278] → b = decide (5000 < s.pc))) =
        true := by
  rintro b s (rfl | rfl | rfl) <;> cases b <;> decide +kernel

/-- The plain score loads write 32 registers. -/
@[expose] def ldLen (s : Nat) : Bool :=
  match sAtS[s] with
  | some ⟨_, .tcLd ds _ _ _⟩ => ds.length == 32
  | _ => false

theorem c_len : ∀ c : Fin 4, ldLen (Softmax.Site.pc (.sldw c)) = true ∧
    Softmax.Site.pc (.sld .plain c) = Softmax.Site.pc (.sldw c) := by decide +kernel

theorem c_3231 : (match sAtS[3231] with
    | some i => StrictEvent.shOk i 2730 | none => false) = true := by decide +kernel

/-! ## Event facts -/

theorem sldw_ev {c : Fin 4} {v : Softmax.V} {t : TState}
    (hl : Softmax.Data.LoadedChunk v c t) (hpc : t.pc = Softmax.Site.pc (.sldw c)) :
    ∀ ds, (∃ gd ta, sAtS[t.pc] = some ⟨gd, .tcLd ds ta .s32x32b none⟩) →
      ∀ r ∈ ds, ∃ x, t.regs r = some (.float .f32 x) := by
  rintro ds ⟨gd, ta, hs⟩ r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hlen : ds.length = 32 := by
    have h := (c_len c).1
    unfold ldLen at h
    rw [← hpc, hs] at h
    simpa using h
  have h := hl ⟨i, by omega⟩
  have hk : Decoded.kernel.code[(Softmax.Site.sld .plain c).pc]? =
      some ⟨gd, .tcLd ds ta .s32x32b none⟩ := by
    rw [(c_len c).2, ← hpc]; exact sAtS_kernel hs
  simp only [Softmax.Data.rLoaded, Softmax.tcDstAt, hk] at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  exact ⟨_, h⟩

theorem inv0 {s : Softmax.Site} {v : Softmax.Control.V} {k : Fin 4} {acc : List Value}
    (hi : Softmax.Control.Inv ⟨s, v, k, acc⟩) (hm : ∀ k acc, ¬ Softmax.Control.midOk s k acc)
    (hb : ∀ b c, s ≠ .bld b c) : k = 0 ∧ acc = [] := by
  unfold Softmax.Control.Inv at hi
  split at hi
  next b c h => exact absurd h (hb b c)
  next =>
    rcases hi with ⟨h1, h2, -⟩ | h
    · exact ⟨h1, h2⟩
    · exact absurd h (hm _ _)

theorem midOk_pst {r : Softmax.Rd} {q : Fin 4} {k : Fin 4} {acc : List Value} (hq : q ≠ 0) :
    ¬ Softmax.Control.midOk (.pst r q) k acc := by
  intro h
  unfold Softmax.Control.midOk at h
  split at h <;> simp_all

theorem afterTiles_ok {cd : Softmax.Control.D} {x : BitVec 64} {c : Softmax.Control.D}
    (h : Option.map some (Softmax.Control.afterTiles p L g cd x) = some (some c)) :
    Arith32.divOk (Softmax.coords p L g { cd.v.sc with nt := x }).n1
      (Softmax.coords p L g { cd.v.sc with nt := x }).d1 = true ∧
    Arith32.divOk (Softmax.coords p L g { cd.v.sc with nt := x }).n2
      (Softmax.coords p L g { cd.v.sc with nt := x }).d2 = true := by
  cases hat : Softmax.Control.afterTiles p L g cd x with
  | none => rw [hat] at h; cases h
  | some c1 =>
    unfold Softmax.Control.afterTiles at hat
    simp only at hat
    split_ifs at hat with h1 h2
    exact ⟨h1, h2⟩

theorem inv_bld {b : Bool} {c : Fin 16} {v : Softmax.Control.V} {k : Fin 4} {acc : List Value}
    (hi : Softmax.Control.Inv ⟨.bld b c, v, k, acc⟩) : acc.length = k.val := hi

/-! ## The landing of a continuing step -/

/-- **The landing of every continuing softmax data step** (the event-bridging obligation of
`codeStrictQ_soft`), from the generated crossings. -/
theorem softLand_of_tiles (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (hTiles : TileCountLand p L g) (hN : ∀ s ∈ landSites, LandAfter p L g s)
    {d d' : Softmax.D} {e : Event}
    (hn : (Softmax.Data.code p L g).next d e = some (some d')) :
    SoftLandQ p L g (QS p g) d e := by
  intro t u ins ha hi hc hq hf
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hT := term_of hp hg hw hn ha hi hc hf
  suffices h : LandS p L g u from h
  obtain ⟨⟨hpc, hfl, hsub, hac, hst, hsr⟩, hd0, -⟩ := ha
  have hc' : kernel.code[t.pc]? = some ins := by rw [hpc]; exact hc
  have hf' : Fires t.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) := by
    rw [hpc]; exact hf
  have hn' : Softmax.Data.succ p L g d e = some (some d') := hn
  clear hc hf hn
  obtain ⟨site, v, k, acc⟩ := d
  have hi' : Softmax.Control.Inv ⟨site, v.ctl, k, acc⟩ := hi
  clear hi
  have K := fun (hk : kNw t.pc = true) (h0 : t.sub = 0) (h1 : t.acc = []) =>
    k_nw hN hfl hq hst hc' hf' hk h0 h1 hT
  have Z : ∀ {s : Softmax.Site}, Softmax.Control.Inv ⟨s, v.ctl, k, acc⟩ →
      (∀ k acc, ¬ Softmax.Control.midOk s k acc) → (∀ b c, s ≠ .bld b c) → k = 0 ∧ acc = [] :=
    fun h hm hb => inv0 h hm hb
  cases site with
  | setmax =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    have h7 : ∃ x, t.regs 7247 = some (.bits 32 x) := by
      have h : t.regs (Softmax.dstAt 3101) = some (b32 p.batch) := hsr
      rw [dstAt_T c_7247.2, c_7247.1] at h
      exact ⟨_, h⟩
    exact k_st hN hfl hq hst hc' hf' (by rw [hpc]; exact c_st _ (.inl rfl)) h7 hsub hac hT
  | bar1 =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    have h7 : ∃ x, t.regs 7247 = some (.bits 32 x) := by
      have h : t.regs (Softmax.dstAt 3101) = some (b32 p.batch) := hsr
      rw [dstAt_T c_7247.2, c_7247.1] at h
      exact ⟨_, h⟩
    exact k_st hN hfl hq hst hc' hf' (by rw [hpc]; exact c_st _ (.inr rfl)) h7 hsub hac hT
  | word sk =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    refine k_ld hN hfl hq hst hc' hf' (by rw [hpc]; exact c_word sk) hsub hac hT ?_
    intro a bs he; subst he
    obtain ⟨c', h⟩ := ctl_of rfl hn'
    simp only [Softmax.Control.succ] at h
    split at h
    next w hw => obtain ⟨x, rfl⟩ := word_of h; exact ⟨x, hw⟩
    next => cases h
  | down sk =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    refine k_sh hN hfl hq hst hc' hf' (by rw [hpc]; exact c_down sk) hsub hac hT ?_
    intro md a b c recv ok he; subst he
    obtain ⟨c', h⟩ := ctl_of rfl hn'
    simp only [Softmax.Control.succ] at h
    exact word_of h
  | up sk j =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    refine k_sh hN hfl hq hst hc' hf' (by rw [hpc]; exact c_up sk j) hsub hac hT ?_
    intro md a b c recv ok he; subst he
    obtain ⟨c', h⟩ := ctl_of rfl hn'
    simp only [Softmax.Control.succ] at h
    exact word_of h
  | total sk =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    refine k_sh hN hfl hq hst hc' hf' (by rw [hpc]; exact c_total sk) hsub hac hT ?_
    intro md a b c recv ok he; subst he
    obtain ⟨c', h⟩ := ctl_of rfl hn'
    simp only [Softmax.Control.succ] at h
    exact word_of h
  | vote l =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact k_vt hN hfl hq hst hc' hf' hb32 (by rw [hpc]; exact c_vote l) hsub hac hT
  | pre l =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    refine k_sh hN hfl hq hst hc' hf' (by rw [hpc]; exact c_pre l) hsub hac hT ?_
    intro md a b c recv ok he; subst he
    obtain ⟨c', h⟩ := ctl_of rfl hn'
    simp only [Softmax.Control.succ] at h
    exact word_of h
  | tiles l =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    cases l with
    | true =>
      refine k_sh hN hfl hq hst hc' hf' (by rw [hpc]; exact c_tiles) hsub hac hT ?_
      intro md a b c recv ok he; subst he
      obtain ⟨c', h⟩ := ctl_of rfl hn'
      simp only [Softmax.Control.succ] at h
      split at h
      next x => exact ⟨x, rfl⟩
      next => cases h
    | false =>
      have hpc3 : t.pc = 3231 := hpc
      have h3 := c_3231
      split at h3
      next i hs3 =>
        obtain rfl := ins_ofT hs3 (hpc3 ▸ hc')
        obtain ⟨md, a, b, c, recv, ok, rfl, rfl⟩ := StrictEvent.fires_sh h3 hf'
        obtain ⟨c', h⟩ := ctl_of rfl hn'
        simp only [Softmax.Control.succ] at h
        split at h
        next x =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨h1, h2⟩ := afterTiles_ok h
          exact hTiles (cd := ⟨.tiles false, v.ctl, 0, []⟩) rfl hpc3 hfl hsub hac hst
            hsr h1 h2
        next => cases h
      next => cases h3
  | q0 =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    refine k_ld hN hfl hq hst hc' hf' (by rw [hpc]; exact c_q.1) hsub hac hT ?_
    intro a bs he; subst he
    obtain ⟨c', h⟩ := ctl_of rfl hn'
    simp only [Softmax.Control.succ] at h
    split at h
    next w hw => obtain ⟨x, rfl⟩ := word_of h; exact ⟨x, hw⟩
    next => cases h
  | q1 =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    refine k_ld hN hfl hq hst hc' hf' (by rw [hpc]; exact c_q.2.1) hsub hac hT ?_
    intro a bs he; subst he
    obtain ⟨c', h⟩ := ctl_of rfl hn'
    simp only [Softmax.Control.succ] at h
    split at h
    next w hw => obtain ⟨x, rfl⟩ := word_of h; exact ⟨x, hw⟩
    next => cases h
  | uk =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    refine k_ld hN hfl hq hst hc' hf' (by rw [hpc]; exact c_q.2.2) hsub hac hT ?_
    intro a bs he; subst he
    obtain ⟨c', h⟩ := ctl_of rfl hn'
    simp only [Softmax.Control.succ] at h
    split at h
    next w hw => obtain ⟨x, rfl⟩ := word_of h; exact ⟨x, hw⟩
    next => cases h
  | wq =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact k_wt hN hfl hq hst hc' hf' (by rw [hpc]; exact c_wt.1) hsub hac hT
  | ws r =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact k_wt hN hfl hq hst hc' hf' (by rw [hpc]; exact c_wt.2.1 r) hsub hac hT
  | sld r c =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    cases r with
    | plain => exact k_rl hfl hq hst hc' hf' (by rw [hpc]; exact (c_rl c).1) hsub
    | first =>
      refine k_tl hN hfl hq hst hc' hf' (by rw [hpc]; exact (c_tl c).1) hsub hac hT ?_
      intro a vals sh he; subst he
      simp only [Softmax.Data.succ, Softmax.Data.dataTag] at hn'
      split at hn'
      next xs hx => exact flAll_f32 hx
      next => cases hn'
    | bias =>
      refine k_tl hN hfl hq hst hc' hf' (by rw [hpc]; exact (c_tl c).2) hsub hac hT ?_
      intro a vals sh he; subst he
      simp only [Softmax.Data.succ, Softmax.Data.dataTag] at hn'
      split at hn'
      next xs hx => exact flAll_f32 hx
      next => cases hn'
  | sldw c =>
    have hk1 : k = 1 ∧ acc = [] := by
      rcases hi' with ⟨-, -, h⟩ | h
      · cases h
      · exact h
    obtain ⟨rfl, rfl⟩ := hk1
    obtain ⟨hl, -⟩ := hd0
    exact k_rw hN hfl hq hst hc' hf' (by rw [hpc]; exact (c_rl c).2)
      (by rw [hsub]; exact Nat.one_ne_zero)
      hac hT (sldw_ev hl hpc)
  | wb b =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact k_wt hN hfl hq hst hc' hf' (by rw [hpc]; exact c_wt.2.2.1 b) hsub hac hT
  | bld b c =>
    have hlen : acc.length = k.val := hi'
    obtain ⟨hall, -⟩ := hd0
    refine k_bld hN hfl hq hst hc' hf' (by rw [hpc]; exact c_bld b c)
      (by rw [hac, hsub]; exact hlen) (by rw [hsub]; exact k.isLt)
      (by rw [hac]; exact fun x hx => List.all_eq_true.mp hall x hx) hT ?_
    intro a bs he; subst he
    simp only [Softmax.Data.succ, Softmax.Data.dataTag] at hn'
    split at hn'
    next x hx =>
      split at hn'
      next hb => exact ⟨x, hx, hb⟩
      next => cases hn'
    next => cases hn'
  | fence b =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    obtain ⟨-, hh, -⟩ := hd0
    exact k_bh hN hfl hq hst hc' hf' (by rw [hpc]; exact c_bh b _ (.inl rfl)) hh hsub hac hT
  | bsync b =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    obtain ⟨-, hh, -⟩ := hd0
    exact k_bh hN hfl hq hst hc' hf' (by rw [hpc]; exact c_bh b _ (.inr (.inl rfl))) hh hsub
      hac hT
  | barr b =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    obtain ⟨-, hh, -⟩ := hd0
    exact k_bh hN hfl hq hst hc' hf' (by rw [hpc]; exact c_bh b _ (.inr (.inr rfl))) hh hsub
      hac hT
  | stat pl =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact K (by rw [hpc]; exact c_nw1.1 pl) hsub hac
  | narr r =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact K (by rw [hpc]; exact (c_nw2 r).1) hsub hac
  | pst r q =>
    by_cases hq0 : r = .plain ∨ q ≠ 0
    · have hm : ∀ k acc, ¬ Softmax.Control.midOk (.pst r q) k acc := by
        rcases hq0 with rfl | hq0
        · exact fun _ _ h => h
        · exact fun _ _ => midOk_pst hq0
      obtain ⟨rfl, rfl⟩ := Z hi' hm (by intro _ _ h; cases h)
      exact K (by rw [hpc]; exact (c_nw2 r).2.2.2.2.2 q hq0) hsub hac
    · simp only [not_or, ne_eq, not_not] at hq0
      obtain ⟨hr, rfl⟩ := hq0
      have hds : kDs (Softmax.Site.pc (.pst r 0)) = true := by
        cases r with
        | first => exact c_ds.1
        | bias => exact c_ds.2
        | plain => exact absurd rfl hr
      rcases hi' with ⟨rfl, rfl, -⟩ | h
      · exact k_ds0 hfl hq hst hc' hf' hb32 (by rw [hpc]; exact hds) hsub
      · have hk1 : k = 1 ∧ acc = [] := by
          cases r with
          | first => exact h
          | bias => exact h
          | plain => exact absurd rfl hr
        obtain ⟨rfl, rfl⟩ := hk1
        exact k_ds1 hN hfl hq hst hc' hf' (by rw [hpc]; exact hds)
          (by rw [hsub]; exact Nat.one_ne_zero) hac hT
  | pwst r j =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact K (by rw [hpc]; exact (c_nw2 r).2.1 j) hsub hac
  | parr r =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact K (by rw [hpc]; exact (c_nw2 r).2.2.1) hsub hac
  | pws r =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact K (by rw [hpc]; exact (c_nw2 r).2.2.2.2.1) hsub hac
  | pel r =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact k_el hN hfl hq hst hc' hf' (by rw [hpc]; exact c_el r) hsub hac hT
  | parr2 r =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact K (by rw [hpc]; exact (c_nw2 r).2.2.2.1) hsub hac
  | pwend r =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact k_wt hN hfl hq hst hc' hf' (by rw [hpc]; exact c_wt.2.2.2.1 r) hsub hac hT
  | fin j =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact K (by rw [hpc]; exact c_nw1.2.2.1 j) hsub hac
  | finarr =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact K (by rw [hpc]; exact c_nw1.2.1) hsub hac
  | wend l =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact k_wt hN hfl hq hst hc' hf' (by rw [hpc]; exact c_wt.2.2.2.2 l) hsub hac hT
  | barEnd l =>
    obtain ⟨rfl, rfl⟩ := Z hi' (fun _ _ h => h) (by intro _ _ h; cases h)
    exact K (by rw [hpc]; exact c_nw1.2.2.2 l) hsub hac
  | exit l =>
    obtain ⟨c', h⟩ := ctl_of rfl hn'
    simp [Softmax.Control.succ] at h

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Br8 =====
/-! # Bridging the softmax data steps to the generated crossings, part 8:
the generated crossings collected, and the event-bridging premise of `codeStrictQ_soft` -/
