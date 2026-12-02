-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Time
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data.Trace
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
import Lemmas.V5.Cert.StaticSafe
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.TcOrd
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc
import Lemmas.V5.NotEvent
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbMem
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Ref
public import Lemmas.Protocol.NamedBarArrive
import Lemmas.Hw.Step.CtaBarNamed
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Roles

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.VProgress

open PTX NamedBar CtaBarrier

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
  {count : Option Nat} {p : Finset Nat} {id : Nat}

/-- **A released `bar.sync` releases a lane of the CTA with the same ordinal.** -/
theorem bar_released_of_mate (hX : Consistent L K A mem0 X) (hS : Sources L X count p id)
    (hG : Shape L count p id) {g h pc pc' : Nat} {cnt cnt' : Option Nat}
    (hh : h < L.threads) (hc : g / L.block = h / L.block)
    (hlg : X.get (g, (X.tr g).length - 1) = some ⟨pc, .bar id cnt .sync⟩)
    (hlh : X.get (h, (X.tr h).length - 1) = some ⟨pc', .bar id cnt' .sync⟩)
    (hord : ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) =
      ((X.tr h).take ((X.tr h).length - 1)).countP (Execution.isBarId id))
    (hrel : Step.Released L X g) : Step.Released L X h := by
  have hid := hG.id_lt
  have hrdy := hrel.ready pc _ hlg rfl
  have hcond := hrdy (.cond (∃ key, CtaBarK L X (g, (X.tr g).length - 1) key ∧
    CtaBarDone L X (g / L.block) key)) (by
      simp [Needs, hlg, KindNeeds, ctaBarNeeds])
  obtain ⟨key, hk, hd⟩ := hcond
  have hkey := hS.arrival_key hX hG hlg (CtaBarK.arrival hk)
  subst hkey
  simp only at hd
  unfold CtaBarDone at hd
  rw [show (id + 16 * ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id)) % 16
      = id by omega,
    show (id + 16 * ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id)) / 16
      = ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) by omega] at hd
  rw [hc, hord] at hd
  have hkh := hS.key_of_released hX hG (e := (h, (X.tr h).length - 1)) hlh hh hd
  refine ⟨fun pc2 k hget _ => ?_⟩
  rw [hlh] at hget
  cases hget
  refine ready_of_released hX.ctaBar hlh
    (key := id + 16 * ((X.tr h).take ((X.tr h).length - 1)).countP (Execution.isBarId id))
    ⟨hkh.1, ⟨cnt', pc', ?_⟩, hkh.2.2⟩ ?_
  · rw [show (id + 16 * ((X.tr h).take ((X.tr h).length - 1)).countP (Execution.isBarId id)) % 16
      = id by omega]
    exact hlh
  · unfold CtaBarDone
    rw [show (id + 16 * ((X.tr h).take ((X.tr h).length - 1)).countP (Execution.isBarId id)) % 16
      = id by omega,
      show (id + 16 * ((X.tr h).take ((X.tr h).length - 1)).countP (Execution.isBarId id)) / 16
      = ((X.tr h).take ((X.tr h).length - 1)).countP (Execution.isBarId id) by omega]
    exact hd

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.VProgress

end

section

public section

/-! # A warpgroup-2 lane's states

For warpgroup 2's time exports (`Dequant/Export/Time.lean`, which import this file privately):
under `Follow`, a state of a lane of warps 8–11 at any prefix of its trace is a startup state
before time `100` (the glue never rests at a startup state that hands over, `glue_gate`) or a
warpgroup-2 state with the role's reference invariant (`deq_state`); the state behind an `exit`
of such a lane is warpgroup 2's exit, with the reference invariant at the prefix counts and the
CTA's block count (`deq_exit_at`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private theorem startup_enter_inl {K : Kernel} {A : List Assumption} {C : SiteFacts K A L g}
    {ι : Type}
    {R : ι → SiteFacts K A L g} {ex : C.D → Option ι} {d0 d : C.D}
    (h : enterTable C R ex d0 = .inl d) : ex d = none := by
  unfold enterTable V5.SiteMachine.enter at h
  split at h
  · cases h
  · rename_i hx
    cases h
    exact hx

/-- **The glue rests at a startup state only before its hand-over.** -/
theorem glue_gate {i : Nat} {d : Startup.D} {n : Cls → Nat}
    (h : threadStateAt P L X g i = some (some (.inl d, n))) :
    startupEnter P L g d = none := by
  induction i generalizing d n with
  | zero =>
    rw [threadState_zero, Option.some.injEq, Option.some.injEq] at h
    have h1 : enterTable (startupCode P L g) (threadPartTable P L g)
        (selectRole (startupEnter P L g) (sel P L g)) (startupCode P L g).init = .inl d :=
      congrArg Prod.fst h
    exact selectRole_none.mp (startup_enter_inl h1)
  | succ i ih =>
    cases hf : (X.tr g)[i]? with
    | none =>
      have hl : (X.tr g).length ≤ i := List.getElem?_eq_none_iff.mp hf
      rw [threadState_of_le (by omega), ← threadState_of_le hl] at h
      exact ih h
    | some f =>
      rw [threadState_succ (P := P) (L := L) hf] at h
      cases hs : threadStateAt P L X g i with
      | none => rw [hs] at h; cases h
      | some o =>
        rw [hs] at h
        cases o with
        | none => simp [V5.SiteMachine.toMachine] at h
        | some σ =>
          obtain ⟨s, n0⟩ := σ
          rcases s with d0 | ⟨j, d0⟩
          · change (thread P L g).next (.inl d0, n0) f = _ at h
            obtain ⟨_, _, he⟩ := role_next_start (R := threadParts P L g) h
            rw [threadEnter_eq] at he
            exact selectRole_none.mp (startup_enter_inl he.symm)
          · change (thread P L g).next (.inr ⟨j, d0⟩, n0) f = _ at h
            obtain ⟨_, _, he⟩ := role_next_role (R := threadParts P L g) h
            cases he

/-- **A state of a lane of warps 8–11**: a startup state before time `100`, or a warpgroup-2
state with the role's reference invariant at its counts. -/
theorem deq_state (hFw : Follow P L X) (hw : 8 ≤ warp L g ∧ warp L g < 12) (hg : g < L.threads)
    {i : Nat} {σ : (thread P L g).D} (hσ : threadStateAt P L X g i = some (some σ)) :
    time P L g σ < 100 ∨ ∃ d n, σ = (.inr ⟨.inl .dequant, d⟩, n) ∧
      (n .ub = 0 → Dequant.Ref L g d (fun c => n (.dequant c))) := by
  have hJ := (follow_iff.mp hFw g hg i).2 σ hσ
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨e | r, d⟩
  · left
    have hx : Startup.exitOf d = none := by simpa [startupEnter] using glue_gate hσ
    exact Startup.time_lt hx
  · cases e with
    | dequant =>
      obtain ⟨-, hR, -, -⟩ := hJ
      exact .inr ⟨d, n, rfl, hR⟩
    | wg0 | wg1 =>
      obtain ⟨-, -, -, h⟩ := hJ
      simp only [Entry.wg, wgOf, tidOf] at h
      simp only [warp] at hw
      omega
  · exact hJ.elim

/-- **The state behind an `exit` of a lane of warps 8–11** is warpgroup 2's exit, with the
reference invariant at the prefix counts and the CTA's block count. -/
theorem deq_exit_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : 8 ≤ warp L g ∧ warp L g < 12) {k pc : Nat}
    (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    ∃ d : Dequant.Control.D,
      Dequant.Ref L g d (fun c => ((X.tr g).take k).countP (Dequant.cls c)) ∧
      d.site = .exit ∧ Dequant.rounds d.l0 d.l1 = blocksOf P L (g / L.block) := by
  have h103 := startup_exit hp hX hFw he
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he (fun _ h => by cases h)
  have h := state_role hJ hi
  rw [← hpc] at h
  simp only at h
  cases h with
  | dequant d n hR _ hpc' hr =>
    rcases hr with hr | ⟨hs, -⟩
    · have := Dequant.ev_class hp (e := ⟨pc, .exit⟩) hev (fun _ h => by cases h) hr.2
      simp [Dequant.PcClass] at this
    · refine ⟨d, ?_, hs, deq_rounds hp hX hσ (by rw [hs]; rfl)⟩
      have hc : (fun c => n (.dequant c)) =
          fun c => ((X.tr g).take k).countP (Dequant.cls c) :=
        funext fun c => state_count hσ (.dequant c)
      rw [← hc]
      exact hR (state_ub hX hσ he)
  | startup _ _ _ _ _ _ hr => omega
  | head _ _ _ _ _ _ hw' => omega
  | idle _ _ _ hw' => simp only [warp] at hw; simp only [warpOf, tidOf] at hw'; omega
  | index _ _ _ hw' => omega
  | mma _ _ _ _ _ hw' => omega
  | tma _ _ _ _ _ hw' => omega
  | wg0 _ _ _ hw' => omega

/-- **Warpgroup 2's machine moves on at its arrivals.** -/
theorem deq_arr_next {d : Dequant.Control.D} {n : Cls → Nat} {f : Event}
    (hs : d.site = .arrD ∨ d.site = .arrF) :
    (thread P L g).toMachine.next (some (.inr ⟨.inl .dequant, d⟩, n)) f ≠ none := by
  rcases hs with hs | hs <;>
    simp [V5.SiteMachine.toMachine, Dequant.Control.succ, hs]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section

-- domain: consistent
public section

/-! # The register requests on the time table

Every warpgroup's first state is its `setmaxnreg` site (warpgroup 0 at pc 103, warpgroup 1's
head at pc 1842, warpgroup 2 at pc 2606), the only states of the warpgroups at the glued measure
`fragBase` (`low_req`: their places are `0`); the startup's states are below it. The glued measure
never falls along a followed thread and rises at every counted event (`Common/Bound.lean`), so:

* `low_or_req`: a state of a prefix is at most at `fragBase`, or the prefix has a request;
* `req_low`: a request is fired at measure `fragBase` and time `regT L g` (`100` for warpgroups 0
  and 1, `132` for warpgroup 2); the state after it is later (`req_after`);
* `req_first`: a request is its thread's first (a second one would be fired at a higher measure);
* `low_time`: a state at most at `fragBase` is no later than `regT L g`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The time of a warp's register request: `100` (warpgroups 0 and 1), `132` (warpgroup 2). -/
@[expose]
def regT (L : Launch) (g : Nat) : Nat := if wgOf L g = 2 then 132 else 100

/-! ### The sites at place 0 -/

theorem wg0_place0 {d : Wg0.Control.D} (h : Wg0.place d = 0) : d.site = Wg0.Site.smr := by
  have h1 : 0 < wg0Blk0 ∧ 0 < wg0EpiBlk0 ∧ 0 < Wg0.endPlace := by decide
  obtain ⟨h1, h2, h3⟩ := h1
  unfold Wg0.place at h
  cases hs : d.site <;> simp only [hs, Wg0.regPlace, Wg0.Site.reg, Wg0.Site.ord, w0ArrL] at h <;>
    first | rfl | omega

theorem deq_place0 {d : Dequant.Control.D} (h : Dequant.place d = 0) :
    d.site = Dequant.Site.smr := by
  have h1 : 0 < deqBlk0 ∧ 0 < Dequant.endPlace := by decide
  unfold Dequant.place at h
  cases hs : d.site <;> simp only [hs] at h <;> first | rfl | omega

theorem wg1_time0 {s : Wg1.Site} (h : Wg1.time s = 0) : s = .smr := by
  cases s <;> simp only [Wg1.time] at h <;> first | rfl | omega

theorem wg0_pc103 {s : Wg0.Site} (h : s.pc = 103) : s = .smr := by
  cases s with
  | sld a k => revert a k h; decide
  | pst k | pld k => revert k h; decide
  | ost c | rld c | rldw c | rst c | rstw c | old c | oldw c | ofpx c | obar c | oel c
    | otma c => revert c h; decide
  | ost2 c k => revert c k h; decide
  | _ => revert h; decide

theorem deq_pc2606 {s : Dequant.Site} (h : s.pc = 2606) : s = .smr := by
  cases s with
  | scale r => revert r h; decide
  | raw r s | store r s => revert r s h; decide
  | _ => revert h; decide

/-- The static check: the `setmaxnreg` instructions are at pcs 103, 1842 and 2606. -/
private theorem smr_code : kernel.code.zipIdx.all (fun x =>
    !PTX.V5.Cert.Scan.setMaxRegOp x.1.op || x.2 == 103 || x.2 == 1842 || x.2 == 2606) = true := by
  decide +kernel

theorem smr_pc {p n : Nat} {inc : Bool} {ins : Instr} (hc : kernel.code[p]? = some ins)
    (hop : ins.op = .setMaxReg inc n) : p = 103 ∨ p = 1842 ∨ p = 2606 := by
  have h := List.all_eq_true.mp smr_code (ins, p) (List.mem_zipIdx_iff_getElem?.mpr hc)
  simp only [hop, PTX.V5.Cert.Scan.setMaxRegOp, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, beq_iff_eq] at h
  omega

/-! ### The measure at the warpgroups' first states -/

theorem init_measure (i : Entry) (n : Cls → Nat) :
    measure P L g (.inr ⟨.inl i, (frag P L g i).init⟩, n) = fragBase := by
  cases i <;> rfl

/-- **A state at most at `fragBase`** is no later than the warp's request. -/
theorem low_time {k : Nat} {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g k = some (some σ)) (hJ : (table P L).J g σ)
    (hm : measure P L g σ ≤ fragBase) : time P L g σ ≤ regT L g := by
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨i | r, d⟩
  · have hx : Startup.exitOf d = none := by simpa [startupEnter] using glue_gate hσ
    have := Startup.time_lt hx
    simp only [time, regT]
    split_ifs <;> omega
  · cases i with
    | wg0 =>
      obtain ⟨-, -, -, hw⟩ := hJ
      have h0 : Wg0.place d = 0 := by
        simp only [measure, fragMeasure, wg0Measure, Wg0.measure] at hm
        have : 0 < Wg0.top := by simp only [Wg0.top]; omega
        omega
      have hT : regT L g = 100 := by rw [regT, hw]; rfl
      simp only [time, fragTime, wg0Time, Wg0.time, h0, hT, roleBase]
      omega
    | dequant =>
      obtain ⟨-, -, -, hw⟩ := hJ
      have h0 : Dequant.place d = 0 := by
        simp only [measure, fragMeasure, dequantMeasure, Dequant.measure] at hm
        have : 0 < Dequant.top := by simp only [Dequant.top]; omega
        omega
      have hT : regT L g = 132 := by rw [regT, hw]; rfl
      simp only [time, fragTime, dequantTime, Dequant.time, h0, hT, idleBase, roleBase]
      omega
    | wg1 =>
      obtain ⟨-, -, -, hw⟩ := hJ
      rcases d with s | ⟨j | r, d⟩
      · have hT : regT L g = 100 := by rw [regT, hw]; rfl
        simp only [measure, fragMeasure, wg1Measure, Wg1.measure] at hm
        simp only [time, fragTime, wg1Time, hT, roleBase]
        omega
      · cases j <;> simp only [measure, fragMeasure, wg1Measure] at hm <;> omega
      · simp only [measure, fragMeasure, wg1Measure] at hm
        omega
  · exact hJ.elim

/-- **A state above `fragBase`** is later than the warp's request. -/
theorem high_time {σ : (thread P L g).D} (hJ : (table P L).J g σ)
    (hm : fragBase < measure P L g σ) : regT L g < time P L g σ := by
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨i | r, d⟩
  · have := Startup.measure_le d
    simp only [measure, fragBase] at hm
    omega
  · cases i with
    | wg0 =>
      obtain ⟨-, -, -, hw⟩ := hJ
      have h0 : 0 < Wg0.place d := by
        simp only [measure, fragMeasure, wg0Measure, Wg0.measure] at hm
        omega
      have hT : regT L g = 100 := by rw [regT, hw]; rfl
      simp only [time, fragTime, wg0Time, Wg0.time, hT, roleBase]
      omega
    | dequant =>
      obtain ⟨-, -, -, hw⟩ := hJ
      have h0 : 0 < Dequant.place d := by
        simp only [measure, fragMeasure, dequantMeasure, Dequant.measure] at hm
        omega
      have hT : regT L g = 132 := by rw [regT, hw]; rfl
      simp only [time, fragTime, dequantTime, Dequant.time, hT, idleBase, roleBase]
      omega
    | wg1 =>
      obtain ⟨-, -, -, hw⟩ := hJ
      have hT : regT L g = 100 := by rw [regT, hw]; rfl
      rw [hT]
      rcases d with s | ⟨j | r, d⟩
      · simp only [measure, fragMeasure, wg1Measure, Wg1.measure] at hm
        simp only [time, fragTime, wg1Time, roleBase]
        omega
      · cases j <;> simp only [time, fragTime, wg1Time, mmaTime, tmaTime, indexTime, idleBase,
          roleBase] <;> try omega
        cases d <;> simp only [idleTime, Wg1.itime, idleBase, roleBase, endSlot, loopBase,
          stride, blockCap] <;> omega
      · simp only [time, fragTime, wg1Time, idleBase, roleBase]
        omega
  · exact hJ.elim

/-! ### Along the trace -/

/-- A state after an event follows a state before it. -/
theorem prev_state {k : Nat} {e : Event} {σ' : (thread P L g).D} (he : (X.tr g)[k]? = some e)
    (h : threadStateAt P L X g (k + 1) = some (some σ')) :
    ∃ σ, threadStateAt P L X g k = some (some σ) ∧
      (thread P L g).next σ e = some (some σ') := by
  rw [threadState_succ (P := P) (L := L) he] at h
  cases hk : threadStateAt P L X g k with
  | none => rw [hk] at h; cases h
  | some o =>
    cases o with
    | none => rw [hk] at h; simp [V5.SiteMachine.toMachine] at h
    | some σ => rw [hk] at h; exact ⟨σ, rfl, h⟩

/-- **The measure does not fall along the trace.** -/
theorem meas_mono (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
    (hnu : ¬ HasUb X) (hg : g < L.threads) {i : Nat} {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g i = some (some σ)) :
    ∀ j, i + j ≤ (X.tr g).length → ∀ σ', threadStateAt P L X g (i + j) = some (some σ') →
      measure P L g σ ≤ measure P L g σ' := by
  intro j
  induction j with
  | zero =>
    intro _ σ' h
    rw [Nat.add_zero, hσ] at h
    cases h
    exact Nat.le_refl _
  | succ j ih =>
    intro hl σ' h
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[i + j]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨σm, hm, hn⟩ := prev_state he (by rw [← Nat.add_assoc] at h; exact h)
    exact (ih (by omega) σm hm).trans
      (measure_raise hX hFw hg he hm (noUb_kind hnu he) hn).1

/-- **At measure `fragBase` a warpgroup's event is its request.** -/
theorem low_req (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {k : Nat} {e : Event} {σ : (thread P L g).D}
    (he : X.get (g, k) = some e) (hσ : threadStateAt P L X g k = some (some σ))
    (hm : measure P L g σ = fragBase) (hs : ∀ d n, σ ≠ (.inl d, n)) :
    SetMaxNReg.isRequest e = true := by
  obtain ⟨σ0, hσ0, hJ, -, hev, -⟩ := ev_at hp hX hFw he (noUb_kind hnu he)
  rw [hσ] at hσ0
  cases hσ0
  have hreq : ∀ inc n inst, e.kind = .setMaxReg inc n inst → SetMaxNReg.isRequest e = true := by
    intro inc n inst hk
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    rfl
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨i | r, d⟩
  · exact absurd rfl (hs d n)
  · cases i with
    | wg0 =>
      have h0 : Wg0.place d = 0 := by
        simp only [measure, fragMeasure, wg0Measure, Wg0.measure] at hm
        have : 0 < Wg0.top := by simp only [Wg0.top]; omega
        omega
      have hsite := wg0_place0 h0
      have hev' : wg0Ev P L g d e := hev
      unfold wg0Ev at hev'
      obtain ⟨-, hk⟩ := hev'
      unfold Wg0.EvK at hk
      rw [hsite] at hk
      obtain ⟨inst, hk⟩ := hk
      exact hreq _ _ _ hk
    | dequant =>
      have h0 : Dequant.place d = 0 := by
        simp only [measure, fragMeasure, dequantMeasure, Dequant.measure] at hm
        have : 0 < Dequant.top := by simp only [Dequant.top]; omega
        omega
      have hsite := deq_place0 h0
      have hev' : Dequant.Ev L g d e := hev
      obtain ⟨-, hk⟩ := hev'
      unfold Dequant.EvK at hk
      rw [hsite] at hk
      obtain ⟨inst, hk⟩ := hk
      exact hreq _ _ _ hk
    | wg1 =>
      rcases d with s | ⟨j | r, d⟩
      · simp only [measure, fragMeasure, wg1Measure, Wg1.measure] at hm
        have hsite := wg1_time0 (by omega : Wg1.time s = 0)
        subst hsite
        have hev' : Wg1.Ev L g .smr e := hev
        obtain ⟨inst, hk⟩ := hev'
        exact hreq _ _ _ hk
      · cases j <;> simp only [measure, fragMeasure, wg1Measure] at hm <;> omega
      · simp only [measure, fragMeasure, wg1Measure] at hm
        omega
  · exact hJ.elim

/-- The count of a prefix does not fall when the prefix grows. -/
theorem count_take_mono (p : Event → Bool) {j k : Nat} (h : j ≤ k) :
    ((X.tr g).take j).countP p ≤ ((X.tr g).take k).countP p := by
  have : (X.tr g).take j = ((X.tr g).take k).take j := by
    rw [List.take_take, Nat.min_eq_left h]
  rw [this]
  exact (List.take_sublist _ _).countP_le

/-- The startup's states and the warpgroups' first states are at most at `fragBase`. -/
theorem enter_measure (d : Startup.D) (n : Cls → Nat) :
    measure P L g (enterTable (startupCode P L g) (threadPartTable P L g)
      (selectRole (startupEnter P L g) (sel P L g)) d, n) ≤ fragBase := by
  unfold enterTable V5.SiteMachine.enter
  split
  · rename_i x _
    rcases x with j | r
    · exact (init_measure j _).le
    · exact Nat.le_refl _
  · have := Startup.measure_le d
    simp only [measure, fragBase]
    omega

/-- **A state of a prefix is at most at `fragBase`, or the prefix has a request.** -/
theorem low_or_req (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hg : g < L.threads) :
    ∀ i, i ≤ (X.tr g).length → ∀ σ, threadStateAt P L X g i = some (some σ) →
      measure P L g σ ≤ fragBase ∨ 0 < ((X.tr g).take i).countP SetMaxNReg.isRequest := by
  intro i
  induction i with
  | zero =>
    intro _ σ h
    rw [threadState_zero] at h
    cases h
    rw [thread_init]
    left
    exact Nat.le_trans (Startup.measure_le _) (by decide)
  | succ i ih =>
    intro hl σ' h
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[i]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨σ, hσ, hn⟩ := prev_state he h
    have hc : ((X.tr g).take i).countP SetMaxNReg.isRequest ≤
        ((X.tr g).take (i + 1)).countP SetMaxNReg.isRequest := count_take_mono _ (Nat.le_succ i)
    rcases ih (by omega) σ hσ with hlow | hreq
    · by_cases hlow' : measure P L g σ' ≤ fragBase
      · exact .inl hlow'
      right
      have hR := measure_raise hX hFw hg he hσ (noUb_kind hnu he) hn
      have hreq : SetMaxNReg.isRequest e = true := by
        obtain ⟨s, n⟩ := σ
        rcases s with d | ⟨j | r, d⟩
        · -- the startup enters a warpgroup at its first state, or a stub
          exfalso
          rw [next_startup] at hn
          obtain ⟨d', -, hd'⟩ := map_some hn
          subst hd'
          exact hlow' (enter_measure d' _)
        all_goals refine low_req hp hX hFw hnu he hσ ?_ (fun _ _ h => by cases h)
        all_goals have := hR.1
        all_goals (simp only [measure, fragMeasure] at hlow ⊢; try omega)
      have h1 : ((X.tr g).take (i + 1)).countP SetMaxNReg.isRequest =
          ((X.tr g).take i).countP SetMaxNReg.isRequest + 1 := by
        rw [List.take_add_one, he, Option.toList_some, List.countP_append]
        simp [hreq]
      omega
    · exact .inr (by omega)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Warpgroup 0's barrier events by barrier

A lane of warps 0–3 counts its role's barrier events in its ledger (`w0BarCnt`: barriers 9 to
12, none of the startup's); at a state the count is the state's ordinal (`Wg0.BarOk`). Its
`o`-th role barrier event is on barrier `Wg0.idAt R p o` (`Wg0.bar_kind`, `R` the CTA's blocks,
`p` the warp's parity), so the events of a prefix on barrier `id` (9 to 12) are the ordinals
below the count with that barrier (`w0_idCnt`, by induction along the trace).

`w0_bst`: a state of such a lane is the startup's or warpgroup 0's with the role's invariants at
the prefix's counts. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

/-- The role's barrier events of lane `y`'s prefix `i` (its ledger's barriers 9 to 12). -/
@[expose]
def w0BarCnt (X : Execution) (y i : Nat) : Nat :=
  Wg0.barTot fun c => ((X.tr y).take i).countP (Wg0.cls c)

/-- The ordinals below `B` whose barrier is `id`. -/
@[expose]
def w0IdCnt (R p id B : Nat) : Nat :=
  ((List.range B).filter fun o => Wg0.idAt R p o = id).length

theorem w0IdCnt_succ (R p id B : Nat) :
    w0IdCnt R p id (B + 1) = w0IdCnt R p id B + if Wg0.idAt R p B = id then 1 else 0 := by
  simp only [w0IdCnt, List.range_succ, List.filter_append, List.length_append]
  split_ifs with h <;> simp [h]

theorem w0IdCnt_mono {R p id B B' : Nat} (h : B ≤ B') : w0IdCnt R p id B ≤ w0IdCnt R p id B' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [w0IdCnt_succ]; omega

/-- A prefix of a lane that has no `ub` event counts none of a class of `ub` events. -/
theorem w0_noUbTakeW_pre {c : Event → Bool} (hc : ∀ f, c f = true → ∃ fl, f.kind = .ub fl)
    {i : Nat} (hal : LaneUbFree X y i) : ((X.tr y).take i).countP c = 0 :=
  List.countP_eq_zero.mpr fun f hf hcl => by
    obtain ⟨j, hji, hj⟩ := get_lt_of_mem_take hf
    obtain ⟨fl, hk⟩ := hc f hcl
    obtain ⟨pc, kd⟩ := f
    simp only at hk
    subst hk
    exact hal j hji pc fl hj

/-- **A state of a lane of warps 0–3** is the startup's, or warpgroup 0's with the role's
invariants at the prefix's counts. -/
theorem w0_bst_pre (hFw : Follow P L X) {i : Nat} (hal : LaneUbFree X y i)
    (hw : warp L y < 4) (hy : y < L.threads) {σ : (thread P L y).D}
    (hσ : threadStateAt P L X y i = some (some σ)) :
    (∃ d n, σ = (.inl d, n) ∧ Startup.exitOf d = none) ∨
      ∃ d n, σ = (.inr ⟨.inl .wg0, d⟩, n) ∧
        Wg0.RefCore L y d (fun c => ((X.tr y).take i).countP (Wg0.cls c)) ∧
        Wg0.LaunchOk P L y d ∧ Wg0.BarOk d (fun c => ((X.tr y).take i).countP (Wg0.cls c)) := by
  have hJ := (follow_iff.mp hFw y hy i).2 σ hσ
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨e | r, d⟩
  · exact .inl ⟨d, n, rfl, by simpa [startupEnter] using glue_gate hσ⟩
  · cases e with
    | wg0 =>
      obtain ⟨-, ⟨hR, -⟩, -, -⟩ := hJ
      have hc : (fun c => n (.wg0 c)) = fun c => ((X.tr y).take i).countP (Wg0.cls c) :=
        funext fun c => state_count hσ (.wg0 c)
      have hu : n .ub = 0 := (state_count hσ .ub).trans
        (w0_noUbTakeW_pre (fun f h => by obtain ⟨pc, kd⟩ := f; cases kd <;> simp [cls] at h ⊢) hal)
      have hR' := hR hu
      rw [hc] at hR'
      obtain ⟨hC, hL, hB⟩ := hR' (w0_noUbTakeW_pre (fun f h => by
        obtain ⟨pc, kd⟩ := f
        cases kd with
        | ub fl => exact ⟨fl, rfl⟩
        | wait l q ok a sc => cases ok <;> simp [Wg0.cls, Wg0.kindOf] at h
        | tc t => cases t <;> simp [Wg0.cls, Wg0.kindOf] at h
        | _ => simp [Wg0.cls, Wg0.kindOf] at h) hal)
      exact .inr ⟨d, n, rfl, hC, hL, hB⟩
    | dequant | wg1 =>
      obtain ⟨-, -, -, h⟩ := hJ
      simp only [Entry.wg, wgOf, tidOf] at h
      simp only [warp] at hw
      omega
  · exact hJ.elim

theorem w0_bst (hFw : Follow P L X) (hnu : NoUbWg0 L X) (hw : warp L y < 4) (hy : y < L.threads)
    {i : Nat} {σ : (thread P L y).D} (hσ : threadStateAt P L X y i = some (some σ)) :
    (∃ d n, σ = (.inl d, n) ∧ Startup.exitOf d = none) ∨
      ∃ d n, σ = (.inr ⟨.inl .wg0, d⟩, n) ∧
        Wg0.RefCore L y d (fun c => ((X.tr y).take i).countP (Wg0.cls c)) ∧
        Wg0.LaunchOk P L y d ∧ Wg0.BarOk d (fun c => ((X.tr y).take i).countP (Wg0.cls c)) :=
  w0_bst_pre hFw (LaneUbFree.of_noUbWg0 hnu hw i) hw hy hσ

/-- **A role barrier event of a lane of warps 0–3** (barriers 9 to 12) is at a pc of warpgroup
0's code. -/
theorem w0_barPc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {j pc id : Nat} {cnt : Option Nat} {md : BarMode}
    (he : X.get (y, j) = some ⟨pc, .bar id cnt md⟩) (h9 : 9 ≤ id) : 103 ≤ pc ∧ pc < 1842 := by
  rcases wg0_barRole hp hX hFw hw he rfl with h | h
  · obtain ⟨-, hk⟩ := barRow_startup hp hX hFw (V5.Frame.lt_of_get hX he) he h rfl
    have hk' : Kind.bar id cnt md = .bar 0 none .sync := hk
    simp only [Kind.bar.injEq] at hk'
    omega
  · simp only [Wg0.inRole, decide_eq_true_eq] at h; omega

/-- **The role's barrier events by barrier**: a lane of warps 0–3 has, in prefix `i`, as many
events on barrier `id` (9 to 12) as ordinals below its role's barrier count have barrier `id`. -/
theorem w0_idCnt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {id : Nat} (h9 : 9 ≤ id) (h12 : id ≤ 12) (i : Nat)
    (hal : LaneUbFree X y i) : ((X.tr y).take i).countP (Execution.isBarId id) =
      w0IdCnt (blocksOf P L (y / L.block)) (warp L y % 2) id (w0BarCnt X y i) := by
  induction i with
  | zero => simp [w0BarCnt, Wg0.barTot, w0IdCnt]
  | succ i ih =>
    have ih := ih (hal.mono (Nat.le_succ i))
    rcases hk : (X.tr y)[i]? with _ | e
    · have h1 : (X.tr y).take (i + 1) = (X.tr y).take i := by
        rw [List.take_add_one, hk]; simp
      simp only [w0BarCnt, h1] at ih ⊢
      exact ih
    have hget : X.get (y, i) = some e := hk
    have hT : ∀ c : Event → Bool, ((X.tr y).take (i + 1)).countP c =
        ((X.tr y).take i).countP c + if c e then 1 else 0 := fun c => by
      rw [List.take_add_one, hk, Option.toList_some, List.countP_append]
      simp [List.countP_singleton]
    by_cases hb : Execution.isBar e = true
    · have hub : ∀ fl, e.kind ≠ .ub fl := NoUbBefore.ne hal (Nat.lt_succ_self i) hget
      rcases wg0_barRole hp hX hFw hw hget hb with hlo | hr
      · have hc : ∀ c, Wg0.cls c e = false := fun c => by
          cases c <;> simp [Wg0.cls, Wg0.inRole] <;> omega
        obtain ⟨-, hk⟩ := barRow_startup hp hX hFw (V5.Frame.lt_of_get hX hget) hget hlo hb
        have hk' : e.kind = .bar 0 none .sync := hk
        have hi : Execution.isBarId id e = false := by
          simp only [Execution.isBarId, hk', beq_eq_false_iff_ne]
          omega
        simp only [w0BarCnt, hT, hc, hi, Wg0.barTot] at ih ⊢
        simpa using ih
      · have hr' : 103 ≤ e.pc ∧ e.pc < 1842 := by
          simp only [Wg0.inRole, decide_eq_true_eq] at hr; omega
        obtain ⟨d, hRf, hE, -⟩ := wg0_at hp hX hFw hget hub hr'
        obtain ⟨hC, hL, -, ht⟩ := hRf (wg0_take_noUb hX hget)
        obtain ⟨-, hK⟩ := hE
        obtain ⟨c, hk⟩ := Wg0.bar_kind hub hK hb hC hL
        rw [Wg0.barW_warp hp, Nat.add_sub_cancel_left] at hk
        have h2 := Nat.mod_lt (warp L y) (show 0 < 2 by omega)
        have hid : 9 ≤ Wg0.idAt (blocksOf P L (y / L.block)) (warp L y % 2) (Wg0.barOrd d) ∧
            Wg0.idAt (blocksOf P L (y / L.block)) (warp L y % 2) (Wg0.barOrd d) ≤ 12 := by
          unfold Wg0.idAt; split_ifs <;> omega
        simp only [Wg0.barTot] at ht
        rw [w0BarCnt, Wg0.barTot] at ih
        generalize hI : Wg0.idAt (blocksOf P L (y / L.block)) (warp L y % 2) (Wg0.barOrd d) = I
          at hk hid
        have hcl : ∀ j, Wg0.cls (.bar j) e = decide (I = j) := fun j => by
          simp [Wg0.cls, Wg0.kindOf, hk, hr]
        have hi : Execution.isBarId id e = decide (I = id) := by
          by_cases h : I = id <;> simp [Execution.isBarId, hk, h]
        rw [w0BarCnt, Wg0.barTot]
        simp only [hT, hcl, hi, decide_eq_true_eq]
        rw [ht] at ih
        have hs : ∀ a b c' d' : Nat, a + b + c' + d' = Wg0.barOrd d →
            a + (if I = 9 then 1 else 0) + (b + if I = 10 then 1 else 0) +
              (c' + if I = 11 then 1 else 0) + (d' + if I = 12 then 1 else 0) =
              Wg0.barOrd d + 1 := fun a b c' d' h => by split_ifs <;> omega
        rw [hs _ _ _ _ ht, w0IdCnt_succ, hI, ← ih]
    · have hc : ∀ j, Wg0.cls (.bar j) e = false := fun j => by
        obtain ⟨pc, kd⟩ := e
        cases kd with
        | bar => simp [Execution.isBar] at hb
        | wait l q ok a sc => cases ok <;> simp [Wg0.cls, Wg0.kindOf]
        | tc t => cases t <;> simp [Wg0.cls, Wg0.kindOf]
        | _ => simp [Wg0.cls, Wg0.kindOf]
      have hi : Execution.isBarId id e = false := by
        obtain ⟨pc, kd⟩ := e
        cases kd <;> simp_all [Execution.isBarId, Execution.isBar]
      simp only [w0BarCnt, hT, hc, hi, Wg0.barTot] at ih ⊢
      simpa using ih

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The state before a state of warpgroup 0

A followed lane of warps 0-3 that is in warpgroup 0's machine at a position `t` came from a state
at the position before it, by the machine's step at that position's event (`wg0_pred`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {X : Execution}

/-- **The predecessor of a state of warpgroup 0**: the state at the position before it, and the
machine's step at that position's event; or the machine's first state (`smr`), entered from the
startup. -/
theorem wg0_pred_pre (hFw : Follow P L X) {y : Nat} {t : Nat} (hal : LaneUbFree X y t)
    (hw : warp L y < 4) (hy : y < L.threads) (ht : t ≤ (X.tr y).length) {d : Wg0.Control.D}
    {n : Cls → Nat}
    (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n))) :
    (∃ t', t = t' + 1 ∧ ∃ (d' : Wg0.Control.D) (n' : Cls → Nat) (e : Event),
      (X.tr y)[t']? = some e ∧
      threadStateAt P L X y t' = some (some (.inr ⟨.inl .wg0, d'⟩, n')) ∧
      Wg0.Control.succ P L y (warpW L y) d' e = some (some d)) ∨ d.site = .smr := by
  rcases t with _ | t
  · rw [threadState_zero, thread_init] at hσ
    cases hσ
  obtain ⟨e, he⟩ : ∃ e, (X.tr y)[t]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [threadState_succ (P := P) (L := L) he] at hσ
  rcases hs : threadStateAt P L X y t with _ | _ | σ
  · rw [hs] at hσ; cases hσ
  · rw [hs] at hσ; simp [V5.SiteMachine.toMachine] at hσ
  rw [hs] at hσ
  rcases w0_bst_pre hFw (hal.mono (by omega)) hw hy hs with ⟨dS, n0, rfl, -⟩ | ⟨d0, n0, rfl, -⟩
  · change (thread P L y).next (.inl dS, n0) e = _ at hσ
    rw [next_startup] at hσ
    rcases hS : Startup.succ L y dS e with _ | _ | d1 <;> rw [hS] at hσ <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hσ
    obtain ⟨hσ1, -⟩ := Prod.mk.inj hσ
    unfold enterTable V5.SiteMachine.enter at hσ1
    split at hσ1
    · simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at hσ1
      obtain ⟨rfl, h2⟩ := hσ1
      cases eq_of_heq h2
      exact .inr rfl
    · cases hσ1
  · change (thread P L y).next (.inr ⟨.inl .wg0, d0⟩, n0) e = _ at hσ
    rw [next_frag] at hσ
    rcases hS : (frag P L y .wg0).next d0 e with _ | _ | d1 <;> rw [hS] at hσ <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hσ
    obtain ⟨hσ1, -⟩ := Prod.mk.inj hσ
    simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hσ1
    subst hσ1
    exact .inl ⟨t, rfl, d0, n0, e, he, hs, hS⟩


theorem wg0_pred (hFw : Follow P L X) (hnu : NoUbWg0 L X) {y : Nat} (hw : warp L y < 4)
    (hy : y < L.threads) {t : Nat} (ht : t ≤ (X.tr y).length) {d : Wg0.Control.D}
    {n : Cls → Nat}
    (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n))) :
    (∃ t', t = t' + 1 ∧ ∃ (d' : Wg0.Control.D) (n' : Cls → Nat) (e : Event),
      (X.tr y)[t']? = some e ∧
      threadStateAt P L X y t' = some (some (.inr ⟨.inl .wg0, d'⟩, n')) ∧
      Wg0.Control.succ P L y (warpW L y) d' e = some (some d)) ∨ d.site = .smr :=
  wg0_pred_pre hFw (LaneUbFree.of_noUbWg0 hnu hw t) hw hy ht hσ

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The register requests' facts for the progress template

From the measure facts (`Common/RegTime.lean`), over a followed consistent execution without
undefined behaviour:

* `req_state`: a request is fired at measure `fragBase`, at pc 103 (warps 0–3), 1842 (warps
  4–7) or 2606 (warps 8–11), from the instruction at its pc (`req_op`);
* `req_first`: a request is its thread's first; `req_after`: the state after it is later than
  `regT`; `req_exit`: an `exit` follows a request; `req_before`: a thread without a request is no
  later than `regT`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **A request is fired by the `setmaxnreg` at its pc.** -/
theorem req_op (hX : Consistent L kernel Assumptions.all m X) {k pc n inst : Nat} {inc : Bool}
    (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) :
    ∃ ins, kernel.code[pc]? = some ins ∧ ins.op = .setMaxReg inc n := by
  rcases PTX.V5.Core.get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hc, hf⟩
  · cases hf
  have hOp : PTX.V5.opEventClass ins.op = .setMaxReg := by
    have h := PTX.V5.fires_eventClass hf
    generalize PTX.V5.opEventClass ins.op = c at h ⊢
    cases c <;> first | rfl | cases h
  refine ⟨ins, hc, ?_⟩
  cases hi : ins.op <;> simp only [hi, PTX.V5.opEventClass] at hOp
  all_goals try contradiction
  all_goals try (split at hOp <;> contradiction)
  simp only [hi, eventTmpl, SetMaxNReg.tmpl] at hf
  split at hf
  · obtain ⟨_, he, _⟩ := hf
    cases he
    rfl
  · have he : _ = Event.mk pc (.ub _) := hf.1
    cases he

/-- A state of a later prefix has a state at every earlier prefix. -/
private theorem state_before {i : Nat} :
    ∀ d, i + d ≤ (X.tr g).length → ∀ σ, threadStateAt P L X g (i + d) = some (some σ) →
      ∃ σ', threadStateAt P L X g i = some (some σ') := by
  intro d
  induction d with
  | zero => intro _ σ h; exact ⟨σ, h⟩
  | succ d ih =>
    intro hl σ h
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[i + d]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨σm, hm, -⟩ := prev_state he (by rw [← Nat.add_assoc] at h; exact h)
    exact ih (by omega) σm hm

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hnu : ¬ HasUb X)
include hp hX hFw hnu

omit hp hX hFw hnu in
/-- **A state at a `setmaxnreg` is at measure `fragBase`, at its warpgroup's pc.** -/
private theorem smr_state {σ : (thread P L g).D} {pc n : Nat} {inc : Bool} {ins : Instr}
    (hJ : (table P L).J g σ) (hi : (thread P L g).inv σ) (hpc0 : (thread P L g).pc σ = pc)
    (hc : kernel.code[pc]? = some ins) (hop : ins.op = .setMaxReg inc n) :
    measure P L g σ = fragBase ∧
      ((pc = 103 ∧ warp L g < 4) ∨ (pc = 1842 ∧ 4 ≤ warp L g ∧ warp L g < 8) ∨
        (pc = 2606 ∧ 8 ≤ warp L g ∧ warp L g < 12)) := by
  have hpc3 := smr_pc hc hop
  have h := state_role hJ hi
  rw [hpc0] at h
  cases h with
  | startup d n hR hW hx hpc' hr => omega
  | head s n hs hpc' hr hg hw =>
    have hs' : s = .smr := by
      rcases hs with rfl | rfl
      · rfl
      · simp only [Wg1.Site.pc] at hpc'; omega
    subst hs'
    simp only [Wg1.Site.pc] at hpc'
    exact ⟨rfl, .inr (.inl ⟨hpc', hw⟩)⟩
  | idle s n hpc' hw hr hret => have := idle_pc_ge s; omega
  | index d n hR hw hpc' hr => omega
  | mma d n hR hok hl hw hpc' hr => omega
  | tma d n hR hok hl hw hpc' hr => omega
  | dequant d n hR hw hpc' hr =>
    have hs : d.site = .smr := deq_pc2606 (by
      rcases hpc3 with h3 | h3 | h3 <;> rcases hr with hr | hr <;> omega)
    have h3 : pc = 2606 := by rw [hpc', hs]; rfl
    refine ⟨?_, .inr (.inr ⟨h3, hw⟩)⟩
    simp only [measure, fragMeasure, dequantMeasure, Dequant.measure, Dequant.place, hs]
    rfl
  | wg0 d n hR hw hpc' hr =>
    have hs : (d : Wg0.Control.D).site = .smr := wg0_pc103 (by
      rcases hpc3 with h3 | h3 | h3 <;> rcases hr with hr | hr <;> omega)
    have h3 : pc = 103 := by rw [hpc', hs]; rfl
    refine ⟨?_, .inl ⟨h3, hw⟩⟩
    simp only [measure, fragMeasure, wg0Measure, Wg0.measure, Wg0.place, hs, Wg0.regPlace,
      Wg0.Site.reg, Wg0.Site.ord]
    rfl

/-- **A request is fired at measure `fragBase`, at its warpgroup's pc.** -/
theorem req_state {k pc n inst : Nat} {inc : Bool}
    (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) :
    ∃ σ, threadStateAt P L X g k = some (some σ) ∧ measure P L g σ = fragBase ∧
      ((pc = 103 ∧ warp L g < 4) ∨ (pc = 1842 ∧ 4 ≤ warp L g ∧ warp L g < 8) ∨
        (pc = 2606 ∧ 8 ≤ warp L g ∧ warp L g < 12)) := by
  obtain ⟨ins, hc, hop⟩ := req_op hX he
  obtain ⟨σ, hσ, hJ, hi, -, hpc⟩ := ev_at hp hX hFw he (noUb_kind hnu he)
  exact ⟨σ, hσ, smr_state hJ hi hpc.symm hc hop⟩

/-- No request precedes a state at measure `fragBase`. -/
private theorem none_before {k : Nat} {σk : (thread P L g).D} (hg : g < L.threads)
    (hkl : k ≤ (X.tr g).length) (hσk : threadStateAt P L X g k = some (some σk))
    (hmk : measure P L g σk = fragBase) {j pc' : Nat} {inc' : Bool} {n' inst' : Nat}
    (hj : (X.tr g)[j]? = some ⟨pc', .setMaxReg inc' n' inst'⟩) (hjk : j < k) : False := by
  obtain ⟨σj, hσj, hmj, -⟩ := req_state hp hX hFw hnu hj
  obtain ⟨σ1, h1⟩ := state_before (P := P) (X := X) (g := g) (i := j + 1) (k - (j + 1))
    (by omega) σk (by rw [show j + 1 + (k - (j + 1)) = k by omega]; exact hσk)
  obtain ⟨σ0, h0, hn⟩ := prev_state hj h1
  rw [hσj] at h0
  cases h0
  have hR := measure_raise hX hFw hg hj hσj (noUb_kind hnu hj) hn
  have hlt := hR.2 rfl
  have hle := meas_mono hX hFw hnu hg h1 (k - (j + 1)) (by omega) σk
    (by rw [show j + 1 + (k - (j + 1)) = k by omega]; exact hσk)
  omega

/-- **A request is its thread's first.** -/
theorem req_first {k pc n inst : Nat} {inc : Bool}
    (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) :
    ((X.tr g).take k).countP SetMaxNReg.isRequest = 0 := by
  have hg := V5.Frame.lt_of_get hX he
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨σk, hσk, hmk, -⟩ := req_state hp hX hFw hnu he
  refine List.countP_eq_zero.mpr fun f hf hr => ?_
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hf
  have hjk : j < k := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  rw [List.getElem?_take_of_lt hjk] at hj
  obtain ⟨pc', kd⟩ := f
  cases kd with
  | setMaxReg inc' n' inst' => exact none_before hp hX hFw hnu hg hk.le hσk hmk hj hjk
  | _ => simp [SetMaxNReg.isRequest] at hr

/-- **A lane at the state of a `setmaxnreg` has made no request.** -/
theorem req_none_at {σ : (thread P L g).D} {ins : Instr}
    (hσ : threadStateAt P L X g (X.tr g).length = some (some σ))
    (hJ : (table P L).J g σ) (hi : (thread P L g).inv σ)
    (hc : kernel.code[(thread P L g).pc σ]? = some ins) (hop : VProgress.regOp ins.op = true) :
    ∀ j pc inc n inst, X.get (g, j) ≠ some ⟨pc, .setMaxReg inc n inst⟩ := by
  intro j pc inc n inst hj
  have hg := V5.Frame.lt_of_get hX hj
  have hjl : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [VProgress.regOp, Bool.false_eq_true] at hop
  obtain ⟨hm, -⟩ := smr_state hJ hi rfl hc rfl
  exact none_before hp hX hFw hnu hg le_rfl hσ hm hj hjl

omit hp hX hnu in
/-- The thread machine moves on from a state at measure `fragBase` that is no startup state. -/
private theorem low_next {σ : (thread P L g).D} {k : Nat} {e : Event}
    (hσ : threadStateAt P L X g k = some (some σ)) (hg : g < L.threads)
    (hm : measure P L g σ = fragBase) (hs : ∀ d n, σ ≠ (.inl d, n)) :
    ∃ σ', (thread P L g).next σ e = some (some σ') := by
  have hJ := (follow_iff.mp hFw g hg k).2 σ hσ
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨i | r, d⟩
  · exact absurd rfl (hs d n)
  · cases i with
    | wg0 =>
      have h0 : Wg0.place d = 0 := by
        simp only [measure, fragMeasure, wg0Measure, Wg0.measure] at hm
        have : 0 < Wg0.top := by simp only [Wg0.top]; omega
        omega
      have hsite := wg0_place0 h0
      rw [next_frag]
      show ∃ σ', (Wg0.Control.succ P L g (warpW L g) d e).map _ = _
      unfold Wg0.Control.succ
      rw [hsite]
      exact ⟨_, rfl⟩
    | dequant =>
      have h0 : Dequant.place d = 0 := by
        simp only [measure, fragMeasure, dequantMeasure, Dequant.measure] at hm
        have : 0 < Dequant.top := by simp only [Dequant.top]; omega
        omega
      have hsite := deq_place0 h0
      rw [next_frag]
      show ∃ σ', (Dequant.Control.succ P L g d e).map _ = _
      unfold Dequant.Control.succ
      rw [hsite]
      exact ⟨_, rfl⟩
    | wg1 =>
      rcases d with s | ⟨j | r, d⟩
      · simp only [measure, fragMeasure, wg1Measure, Wg1.measure] at hm
        have hsite := wg1_time0 (by omega : Wg1.time s = 0)
        subst hsite
        rw [next_head]
        exact ⟨_, rfl⟩
      · cases j <;> simp only [measure, fragMeasure, wg1Measure] at hm <;> omega
      · simp only [measure, fragMeasure, wg1Measure] at hm
        omega
  · exact hJ.elim

/-- **The state after a request is later than `regT`.** -/
theorem req_after {k pc n inst : Nat} {inc : Bool}
    (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) :
    ∃ σ', threadStateAt P L X g (k + 1) = some (some σ') ∧
      regT L g < time P L g σ' := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨σ, hσ, hm, -⟩ := req_state hp hX hFw hnu he
  have hs : ∀ d n, σ ≠ (.inl d, n) := by
    rintro d n rfl
    have := Startup.measure_le d
    simp only [measure, fragBase] at hm
    omega
  obtain ⟨σ', hn⟩ := low_next hFw hσ hg hm hs (e := ⟨pc, .setMaxReg inc n inst⟩)
  have hσ' : threadStateAt P L X g (k + 1) = some (some σ') := by
    rw [threadState_succ (P := P) (L := L) (show (X.tr g)[k]? = some _ from he), hσ]
    exact hn
  have hR := measure_raise hX hFw hg he hσ (noUb_kind hnu he) hn
  exact ⟨σ', hσ', high_time ((follow_iff.mp hFw g hg (k + 1)).2 σ' hσ') (by
    have := hR.2 rfl
    omega)⟩

/-- **An `exit` follows a request.** -/
theorem req_exit {k pc : Nat} (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    1 ≤ ((X.tr g).take k).countP SetMaxNReg.isRequest := by
  have hg := V5.Frame.lt_of_get hX he
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨σ, hσ, hJ, hi, hev, -⟩ := ev_at hp hX hFw he (noUb_kind hnu he)
  rcases low_or_req hp hX hFw hnu hg k hk.le σ hσ with hlow | hreq
  · exfalso
    obtain ⟨s, n⟩ := σ
    rcases s with d | r
    · have hx : Startup.exitOf d = none := by simpa [startupEnter] using glue_gate hσ
      exact (Startup.ev_quiet (hev : Startup.Ev L g d _) hx).2.1 rfl
    · have hm : measure P L g (.inr r, n) = fragBase := by
        rcases r with ⟨i | r, d⟩
        · simp only [measure] at hlow ⊢
          omega
        · rfl
      have := low_req hp hX hFw hnu he hσ hm (fun _ _ h => by cases h)
      simp [SetMaxNReg.isRequest] at this
  · omega

/-- **A thread without a request is no later than `regT`.** -/
theorem req_before (hg : g < L.threads)
    (hno : ∀ j pc inc n inst, X.get (g, j) ≠ some ⟨pc, .setMaxReg inc n inst⟩) :
    V5.Progress.threadTime (timed P L) X g ≤ regT L g := by
  have h0 : ∀ i, ((X.tr g).take i).countP SetMaxNReg.isRequest = 0 := fun i =>
    List.countP_eq_zero.mpr fun f hf hr => by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take hf)
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | setMaxReg inc n inst => exact hno j pc inc n inst hj
      | _ => simp [SetMaxNReg.isRequest] at hr
  have hlow : ∀ i σ, i ≤ (X.tr g).length → threadStateAt P L X g i = some (some σ) →
      measure P L g σ ≤ fragBase := fun i σ hi hσ => by
    rcases low_or_req hp hX hFw hnu hg i hi σ hσ with h | h
    · exact h
    · rw [h0] at h; omega
  refine time_last (Q := fun t => t ≤ regT L g) (Nat.zero_le _) (fun σ hs => ?_)
    (fun σ f hs hf hn => ?_)
  · exact low_time hs ((follow_iff.mp hFw g hg _).2 σ hs) (hlow _ σ (Nat.le_refl _) hs)
  · obtain ⟨s, n⟩ := σ
    rcases s with d | r
    · have hx : Startup.exitOf d = none := by simpa [startupEnter] using glue_gate hs
      have := Startup.time_lt hx
      simp only [time, regT]
      split_ifs <;> omega
    · exfalso
      have hm := hlow _ _ (Nat.sub_le _ _) hs
      have hm' : measure P L g (.inr r, n) = fragBase := by
        rcases r with ⟨i | r, d⟩
        · simp only [measure] at hm ⊢
          omega
        · rfl
      have := low_req hp hX hFw hnu hf hs hm' (fun _ _ h => by cases h)
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | setMaxReg inc n inst => exact hno _ pc inc n inst hf
      | _ => simp [SetMaxNReg.isRequest] at this

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Progress at a register request

A pending lane blocked at a `setmaxnreg` that not every lane of its warp has made steps
(`VProgress.reg_stepsW`). The requests of one warp match (`reg_match`: every request is
its thread's first, at its warpgroup's pc and count), an `exit` follows a request (`reg_exit`),
and on the time table a lane without a request is no later than its warp's request time and a
lane after it is later (`Common/RegReq.lean`, the state taken privately). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Lanes of one warp have one warp index. -/
private theorem warp_same (hp : Pre P L m) {g h : Nat} (hw : SameWarp L g h) :
    warp L g = warp L h := by
  obtain ⟨-, hs⟩ := hw
  simp only [warp, tidOf_x_eq hp, ← hp.block]
  exact hs

/-- **The register requests of one warp match.** -/
theorem reg_match (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) : VProgress.RegMatch L X := by
  intro e f pc pc' n n' inst inst' inc inc' _ _ hw he hf
  obtain ⟨g, k⟩ := e
  obtain ⟨h, j⟩ := f
  have hwe := warp_same hp hw
  obtain ⟨_, _, _, hpg⟩ := req_state hp hX hFw hnu he
  obtain ⟨_, _, _, hph⟩ := req_state hp hX hFw hnu hf
  simp only at hwe hpg hph
  have hpc : pc = pc' := by omega
  subst hpc
  obtain ⟨ins, hc, hop⟩ := req_op hX he
  obtain ⟨ins', hc', hop'⟩ := req_op hX hf
  rw [hc] at hc'
  cases hc'
  rw [hop] at hop'
  cases hop'
  refine ⟨hw, ?_, pc, inc, n, inst, inst', he, hf⟩
  show ((X.tr g).take k).countP SetMaxNReg.isRequest = ((X.tr h).take j).countP _
  rw [req_first hp hX hFw hnu he, req_first hp hX hFw hnu hf]

/-- **A thread exits after its register request.** -/
theorem reg_exit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) : VProgress.RegExit L X :=
  fun _ he => req_exit hp hX hFw hnu he

/-- **A lane blocked at a register request steps.** -/
theorem reg_steps (hp : Pre P L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hFw : Follow P L X) {g : Nat}
    (hpd : V5.Frame.Pending L X g) (hrel : ¬ Step.Released L X g) (hw : V5.Progress.RegWait L X g) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  have hX := hmax.1
  have hnu := V5.Progress.safe_noUb (hs.2 X hX)
  have hb : L.block % 32 = 0 := by rw [hp.block]
  refine VProgress.reg_stepsW (M := timed P L) hs (reg_match hp hX hFw hnu)
    (reg_exit hp hX hFw hnu) hb (regT L)
    (fun {g h} hw => ?_) (fun hh hno => req_before hp hX hFw hnu hh hno)
    (fun {g k pc n inst inc} _ he => ?_) hmax hpd hrel hw
  · have hwe := warp_same hp hw
    simp only [warp, tidOf_x_eq hp] at hwe
    simp only [regT, wgOf, tidOf, tidOf_x_eq hp]
    have : g % 384 / 128 = h % 384 / 128 := by omega
    rw [this]
  · obtain ⟨σ, hσ, hlt⟩ := req_after hp hX hFw hnu he
    rw [timed_eq]
    exact ⟨σ, hσ, hlt⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Barrier 0 comes first

Under `Follow`, over a launched thread of a consistent execution:

* `bar0_before`: an event past the startup's barrier (pc above 97, no undefined behaviour)
  follows a barrier-0 event of its thread: a state of any role but the startup's has passed it
  (the glued ledger, `state_role`);
* `bar0_next`: the same for a lane's next event (`VProgress.NextEv`);
* `bar0_exit`: the thread's `exit` follows a barrier-0 event (no startup event is `exit`,
  `startup_exit`);
* `bar_first`: the startup's barrier event is the thread's first barrier event;
* `bar_later`: every barrier event at pc 103 or later follows a barrier event of its thread. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- A state at prefix `k` whose event is past pc 97 has counted a barrier-0 event. -/
private theorem state_bar0 {k : Nat} {e : Event} {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g k = some (some σ)) (hJ : (table P L).J g σ)
    (hi : (thread P L g).inv σ) (hpc' : e.pc = (thread P L g).pc σ) (hpc : 97 < e.pc) :
    0 < ((X.tr g).take k).countP isBar0 := by
  obtain ⟨s, n⟩ := σ
  have hb : n .bar0 = ((X.tr g).take k).countP isBar0 := state_count hσ .bar0
  have h := state_role hJ hi
  rw [← hpc'] at h
  rcases s with d | ⟨i | r, d'⟩
  · cases h
    omega
  · have hJ' : 1 ≤ n .bar0 := by cases i <;> exact hJ.1
    omega
  · exact hJ.elim

/-- **An event past pc 97 follows a barrier-0 event of its thread.** -/
theorem bar0_before (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc : 97 < e.pc) : 0 < ((X.tr g).take k).countP isBar0 := by
  obtain ⟨σ, hσ, hJ, hi, -, hpc'⟩ := ev_at hp hX hFw he hub
  exact state_bar0 hσ hJ hi hpc' hpc

/-- **A lane whose next event is past pc 97 has a barrier-0 event.** -/
theorem bar0_next (hp : Pre P L m) (hFw : Follow P L X) {e : Event}
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc : 97 < e.pc) : 0 < (X.tr g).countP isBar0 := by
  obtain ⟨σ, hσ, hJ, hi, -, hpc'⟩ := next_state hp hFw hn hub
  have h := state_bar0 hσ hJ hi hpc' hpc
  rwa [List.take_length] at h

/-- **A thread's `exit` follows a barrier-0 event of it** (`Inputs.bar0Exit`). -/
theorem bar0_exit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {j pc : Nat} (he : X.get (g, j) = some ⟨pc, .exit⟩) :
    0 < ((X.tr g).take j).countP isBar0 :=
  bar0_before hp hX hFw he (fun _ h => by cases h) (by
    have := startup_exit hp hX hFw he
    simp only
    omega)

/-- A member of a prefix of the trace is an event of it before the prefix's end. -/
private theorem get_of_take {k : Nat} {f : Event} (hf : f ∈ (X.tr g).take k) :
    ∃ j < k, X.get (g, j) = some f := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hf
  rw [List.getElem?_take] at hj
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte] at hj
    exact ⟨j, hjk, hj⟩
  · simp [hjk] at hj

/-- A prefix count does not fall along the trace. -/
private theorem count_take_le (p : Event → Bool) {j k : Nat} (h : j ≤ k) :
    ((X.tr g).take j).countP p ≤ ((X.tr g).take k).countP p := by
  have : (X.tr g).take j = ((X.tr g).take k).take j := by
    rw [List.take_take, Nat.min_eq_left h]
  rw [this]
  exact (List.take_sublist _ _).countP_le

/-- **The startup's barrier event is its thread's first barrier event** (`BarInputs.first`). -/
theorem bar_first (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} {e : Event} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hat : MbarRow.StartupAt e.pc) (hb : Execution.isBar e = true) :
    ((X.tr g).take k).countP Execution.isBar = 0 := by
  obtain ⟨pc, kd⟩ := e
  have hub : ∀ f, kd ≠ .ub f := by
    rintro f rfl
    simp [Execution.isBar] at hb
  obtain ⟨-, -, -, -, -, h0, -⟩ := startup_at hp hX hFw he hub hat
  have h0' : ((X.tr g).take k).countP isBar0 = 0 := h0
  refine List.countP_eq_zero.mpr fun f hf hbf => ?_
  obtain ⟨j, hj, hfj⟩ := get_of_take hf
  obtain ⟨pcf, kf⟩ := f
  have hubf : ∀ f', kf ≠ .ub f' := by
    rintro f' rfl
    simp [Execution.isBar] at hbf
  by_cases hlo : pcf < 103
  · obtain ⟨-, hk⟩ := barRow_startup hp hX hFw hg hfj hlo hbf
    have hpos : 0 < ((X.tr g).take k).countP isBar0 :=
      List.countP_pos_iff.mpr ⟨_, hf, by simp only [BarRow.Cta] at hk; simp [isBar0, hk]⟩
    omega
  · have := bar0_before hp hX hFw hfj hubf (by simp only; omega)
    have := count_take_le isBar0 hj.le (X := X) (g := g)
    omega

/-- **A barrier event at pc 103 or later follows a barrier event of its thread**
(`BarInputs.later`). -/
theorem bar_later (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hpc : 103 ≤ e.pc)
    (hb : Execution.isBar e = true) : 0 < ((X.tr g).take k).countP Execution.isBar := by
  have hub : ∀ f, e.kind ≠ .ub f := by
    obtain ⟨pc, kd⟩ := e
    rintro f hk
    simp only at hk
    subst hk
    simp [Execution.isBar] at hb
  refine lt_of_lt_of_le (bar0_before hp hX hFw he hub (by omega)) (List.countP_mono_left ?_)
  intro x _ hx
  obtain ⟨pc, kd⟩ := x
  cases kd <;> simp_all [isBar0, Execution.isBar]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The collective events and votes of a lane of warps 0–3, by state

Along the trace of a lane of warps 0–3 (`w0_tc`, by induction): at a startup state its
collectives are its paired Tensor Memory operations (`Startup.ev_tc`); at a warpgroup-0 state
they are `tcBase` (warp 0's allocation and relinquishment) plus `Wg0.tcOrd` with the arms of the
lane's blocks (`armH`, from the results of its votes, `voteRes`), its votes are `Wg0.vOrd`, past
a block's vote the vote word is that vote's result, and in an arm the arm runs. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

/-- The collectives of lane `y`'s prefix `i`. -/
@[expose]
def tcCnt (X : Execution) (y i : Nat) : Nat := ((X.tr y).take i).countP isTcColl

/-- The full-mask votes of lane `y`'s prefix `i`. -/
@[expose]
def vCnt (X : Execution) (y i : Nat) : Nat := ((X.tr y).take i).countP (voteWith (2 ^ 32 - 1))

/-- The result of lane `y`'s `n`-th full-mask vote (`false` if it has none). -/
@[expose]
def voteRes (X : Execution) (y n : Nat) : Bool :=
  ((((X.tr y).filter (voteWith (2 ^ 32 - 1)))[n]?).map Wg0.vres).getD false

/-- The arms of lane `y`'s blocks below `r`: the blocks but the first whose vote is true. -/
@[expose]
def armH (X : Execution) (y r : Nat) : Nat :=
  ((List.range r).filter fun r' => r' != 0 && voteRes X y r').length

/-- Warp 0's allocation and relinquishment. -/
@[expose]
def tcBase (L : Launch) (y : Nat) : Nat := if scmpi .ne .b (warpW L y) 0 then 0 else 2

theorem armH_succ (r : Nat) :
    armH X y (r + 1) = armH X y r + if r ≠ 0 ∧ voteRes X y r = true then 1 else 0 := by
  simp only [armH, List.range_succ, List.filter_append, List.length_append]
  by_cases h : r ≠ 0 ∧ voteRes X y r = true <;> simp_all

/-- The vote at position `i` with `n` earlier ones is the `n`-th. -/
theorem voteRes_of {i n : Nat} {e : Event} (he : (X.tr y)[i]? = some e)
    (hv : voteWith (2 ^ 32 - 1) e = true) (hc : vCnt X y i = n) :
    voteRes X y n = Wg0.vres e := by
  have hi : i < (X.tr y).length := (List.getElem?_eq_some_iff.mp he).1
  have hsplit : X.tr y = (X.tr y).take i ++ e :: (X.tr y).drop (i + 1) := by
    conv => lhs; rw [← List.take_append_drop i (X.tr y)]
    rw [List.drop_eq_getElem_cons hi, (List.getElem?_eq_some_iff.mp he).2]
  have hl : (((X.tr y).take i).filter (voteWith (2 ^ 32 - 1))).length = n := by
    rw [← List.countP_eq_length_filter]; exact hc
  unfold voteRes
  rw [hsplit, List.filter_append, List.filter_cons_of_pos hv, List.getElem?_append_right
    (by omega), hl, Nat.sub_self]
  rfl

/-- **The facts at a state** of a lane of warps 0–3 at prefix `i`. -/
@[expose]
def W0Tc (P : Params) (L : Launch) (X : Execution) (y i : Nat) : (thread P L y).D → Prop
  | (.inl _, _) => tcCnt X y i = ((X.tr y).take i).countP Tmem.Pair.isTmemOp ∧ vCnt X y i = 0
  | (.inr ⟨.inl .wg0, d⟩, _) =>
      tcCnt X y i = tcBase L y + Wg0.tcOrd (warpW L y) d (armH X y) ∧ vCnt X y i = Wg0.vOrd d ∧
        Wg0.VtOk d (voteRes X y) ∧ Wg0.ArmOk d
  | _ => True

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **The facts hold at every state** of a lane of warps 0–3 whose events before `i` are no
undefined behaviour. -/
theorem w0_tc (hw : warp L y < 4) (hy : y < L.threads) :
    ∀ i, LaneUbFree X y i → ∀ σ, threadStateAt P L X y i = some (some σ) →
      W0Tc P L X y i σ := by
  intro i
  induction i with
  | zero =>
    intro hal σ hσ
    rcases w0_bst_pre hFw hal hw hy hσ with ⟨d, n, rfl, -⟩ | ⟨d, n, rfl, -⟩
    · simp [W0Tc, tcCnt, vCnt]
    · exfalso
      rw [threadState_zero] at hσ
      simp [thread, V5.SiteMachine.enter, selectRole, startupEnter, Startup.exitOf] at hσ
  | succ i ih =>
    intro hal σ' hσ'
    rcases hk : (X.tr y)[i]? with _ | e
    · have hl : (X.tr y).length ≤ i := List.getElem?_eq_none_iff.mp hk
      have h1 : (X.tr y).take (i + 1) = (X.tr y).take i := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le hl]
      rw [threadState_of_le (by omega), ← threadState_of_le hl] at hσ'
      have := ih (hal.mono (Nat.le_succ i)) σ' hσ'
      obtain ⟨s, n⟩ := σ'
      rcases s with d | ⟨i' | r, d⟩
      · simpa [W0Tc, tcCnt, vCnt, h1] using this
      · cases i' with
        | wg0 => simpa [W0Tc, tcCnt, vCnt, h1] using this
        | _ => trivial
      · trivial
    have hget : X.get (y, i) = some e := hk
    have hub := NoUbBefore.ne hal (Nat.lt_succ_self i) hget
    have hT : ∀ c : Event → Bool, ((X.tr y).take (i + 1)).countP c =
        ((X.tr y).take i).countP c + if c e then 1 else 0 := fun c => by
      rw [List.take_add_one, hk, Option.toList_some, List.countP_append]
      simp [List.countP_singleton]
    obtain ⟨σ, hσ, hn⟩ := prev_state hk hσ'
    obtain ⟨σ0, hσ0, -, -, hev, -⟩ := ev_at hp hX hFw hget hub
    rw [hσ] at hσ0
    cases hσ0
    have hal' := hal.mono (Nat.le_succ i)
    have IH := ih hal' σ hσ
    rcases w0_bst_pre hFw hal' hw hy hσ with ⟨d, n, rfl, hxd⟩ | ⟨d, n, rfl, hC, hL, -⟩
    · -- a startup state
      have hev' : Startup.Ev L y d e := hev
      have hx : ∀ r, d.site ≠ .enter r := fun r h => by simp [Startup.exitOf, h] at hxd
      obtain ⟨htc, hvt⟩ := Startup.ev_tc hx hev'
      obtain ⟨h1, h2⟩ := IH
      have hc1 : tcCnt X y (i + 1) = ((X.tr y).take (i + 1)).countP Tmem.Pair.isTmemOp := by
        simp only [tcCnt, hT, htc] at h1 ⊢; omega
      have hc2 : vCnt X y (i + 1) = 0 := by simp only [vCnt, hT, hvt] at h2 ⊢; simpa using h2
      rw [next_startup] at hn
      obtain ⟨d', -, hq⟩ := map_some hn
      subst hq
      unfold enterTable V5.SiteMachine.enter
      split
      · next ent hent =>
        rcases w0_bst_pre hFw hal hw hy hσ' with ⟨d2, n2, h2', -⟩ | ⟨d2, n2, h2', -⟩
        · simp only [V5.SiteMachine.enter, hent, Prod.mk.injEq, reduceCtorEq, false_and] at h2'
        · simp only [V5.SiteMachine.enter, hent, Prod.mk.injEq] at h2'
          obtain ⟨h3, -⟩ := h2'
          simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at h3
          obtain ⟨rfl, -⟩ := h3
          simp only [V5.SiteMachine.enter, hent] at hσ'
          have hJ : fragJ P L y .wg0 _ _ := (follow_iff.mp hFw y hy (i + 1)).2 _ hσ'
          obtain ⟨-, ⟨-, hTm⟩, -, -⟩ := hJ
          have hu : V5.SiteMachine.bump cls n e .ub = 0 := (state_count hσ' .ub).trans
            (w0_noUbTakeW_pre
              (fun f h => by obtain ⟨pc, kd⟩ := f; cases kd <;> simp [cls] at h ⊢) hal)
          have ht := hTm hu
          have hc := state_count hσ' .tmem
          simp only at hc
          rw [hc] at ht
          simp only [Wg0.TmemAt, cls] at ht
          refine ⟨?_, ?_, ?_, ?_⟩
          · show tcCnt X y (i + 1) = tcBase L y + Wg0.tcOrd (warpW L y) { site := .smr } _
            rw [hc1]
            simpa [tcBase, Wg0.tcOrd, Wg0.Site.reg] using ht
          · show vCnt X y (i + 1) = Wg0.vOrd { site := .smr }
            simpa [Wg0.vOrd, Wg0.Site.reg] using hc2
          · show Wg0.VtOk { site := .smr } _
            simp [Wg0.VtOk, Wg0.Site.reg]
          · show Wg0.ArmOk { site := .smr }
            simp [Wg0.ArmOk, Wg0.Site.isArm]
      · exact ⟨hc1, hc2⟩
    · -- a warpgroup-0 state
      obtain ⟨h1, h2, hV, hA⟩ := IH
      have hev' : Wg0.Ev P L y (warpW L y) d e := hev
      obtain ⟨-, hK⟩ := hev'
      have htc := Wg0.evK_tc hub hK
      have hvt := Wg0.evK_vote hub hK
      rw [next_frag] at hn
      obtain ⟨d', hs, rfl⟩ := map_some hn
      have hs' : Wg0.Control.succ P L y (warpW L y) d e = some (some d') := hs
      have hc1 : tcCnt X y (i + 1) = tcCnt X y i + if d.site.isTc then 1 else 0 := by
        simp only [tcCnt, hT, htc]
      have hc2 : vCnt X y (i + 1) = vCnt X y i + if d.site = .vote then 1 else 0 := by
        simp only [vCnt, hT, hvt]; split_ifs <;> simp_all
      show tcCnt X y (i + 1) = tcBase L y + Wg0.tcOrd (warpW L y) d' (armH X y) ∧
        vCnt X y (i + 1) = Wg0.vOrd d' ∧ Wg0.VtOk d' (voteRes X y) ∧ Wg0.ArmOk d'
      by_cases has : d.site = .arrS
      · have hC' := hC
        simp only [Wg0.RefCore, has, Wg0.Site.reg, Wg0.Site.idx, Wg0.RefAt] at hC'
        obtain ⟨r, ⟨-, hR, hrR, hbi, -⟩, -⟩ := hC'
        simp only [Wg0.Control.D.words] at hbi hR hrR
        have hr1 : d.bi.toNat = r + 1 := by rw [hbi]; exact toNat_W (by omega)
        have hvt' : d.vt = voteRes X y r := by
          have := hV (by rw [has]; rfl) (by rw [has]; decide)
          rwa [hr1, Nat.add_sub_cancel] at this
        have hav : Wg0.armV d = (r != 0 && voteRes X y r) := by
          simp only [Wg0.armV, hbi, scmpi_eq_b_W (n := 1) (show r + 1 < 2 ^ 32 by omega)
            (by omega) (by omega), hvt']
          cases voteRes X y r <;> by_cases h0 : r = 0 <;> simp [h0]
        have hH : armH X y (d.bi.toNat - 1 + 1) = armH X y (d.bi.toNat - 1) +
            if (r != 0 && voteRes X y r) then 1 else 0 := by
          rw [hr1, Nat.add_sub_cancel, armH_succ]
          cases voteRes X y r <;> by_cases h0 : r = 0 <;> simp [h0]
        obtain ⟨ht, hv, hVt, hA'⟩ := Wg0.arrS_tc has hC hs' hav hH
        simp only [has, Wg0.Site.isTc, reduceCtorEq, ite_false, Nat.add_zero] at hc1 hc2
        exact ⟨by rw [hc1, h1, ht], by rw [hc2, h2, hv], hVt _, hA'⟩
      · obtain ⟨ht, hv, hVt, hvote, hA'⟩ :=
          Wg0.succ_tc (batch_in hp y) has hs' hA (H := armH X y) rfl (voteRes X y)
        refine ⟨by rw [hc1, h1, ht]; omega, by rw [hc2, h2, hv], ?_, hA'⟩
        by_cases hvs : d.site = .vote
        · obtain ⟨h3, h4, h5⟩ := hvote hvs
          intro _ _
          rw [h3, h4]
          have hc : vCnt X y i = d.bi.toNat - 1 := by
            rw [h2]; simp [Wg0.vOrd, hvs, Wg0.Site.reg, Wg0.Site.ord]
          exact (voteRes_of hk (by rw [hvt]; simp [hvs]) hc).symm
        · exact hVt hvs hV

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The collectives of two lanes of a warp, from a classification of its states

`warpPair_of_cls`: the facts of two lanes of a warp (`VProgress.WarpPair`) from a classification of
the states of the warp's lanes by their collectives (`CollCls`). A warp's collectives are a list
of program counters in order (`cn`: the pc of the `n`-th collective, none past the last), the
number of collectives a state has made is `nc`, and the time table puts the state at the `n`-th
collective at the slot `slot n` and every earlier state of that count below it (`time_lt`).
The role supplies the five facts about its states; the rest (the one position and static part,
the release, the exit, the lag and the stopped lane) is here. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g h : Nat}

/-- A lane whose last event is a register request it does not wait for is released. -/
theorem released_of_setMax (hX : Consistent L kernel Assumptions.all m X) (hh : h < L.threads)
    {pc i n : Nat} {inc : Bool}
    (he : X.get (h, (X.tr h).length - 1) = some ⟨pc, .setMaxReg inc n i⟩)
    (hr : ¬ V5.Progress.RegWait L X h) : Step.Released L X h := by
  by_contra hnr
  rcases V5.Progress.thread_cases hX hh (fun pc n hk' => by
      rw [he] at hk'; cases hk') hnr with h | h | h | h | h | h | h
  · obtain ⟨pc, op, hk', -⟩ := h
    rw [he] at hk'; cases hk'
  · exact hr h
  · obtain ⟨pc, grp, dst, act, hk', -⟩ := h
    rw [he] at hk'; cases hk'
  · obtain ⟨id, c', pc, -, hk', -⟩ := h
    change X.get _ = _ at hk'
    rw [he] at hk'; cases hk'
  · obtain ⟨k, -, ⟨⟨ev, hk', hcl⟩, -⟩, -⟩ := h
    rw [he] at hk'; cases hk'
    cases hcl
  · obtain ⟨pc, id, c', hk', -⟩ := h
    rw [he] at hk'; cases hk'
  · obtain ⟨pc, md, n, hk', -⟩ := h
    rw [he] at hk'; cases hk'

/-- **The classification of the states of the lanes `A` of one warp** by their collectives. -/
structure CollCls (P : Params) (L : Launch) (X : Execution) (A : Nat → Prop)
    (S : ∀ g, (thread P L g).D → V5.Progress.CollShape) where
  /-- The program counter of the warp's `n`-th collective. -/
  cn : Nat → Option Nat
  /-- The time of the state at the `n`-th collective. -/
  slot : Nat → Nat
  /-- The number of collectives a state has made. -/
  nc : ∀ x, (thread P L x).D → Nat
  count : ∀ {x k σ}, A x → threadStateAt P L X x k = some (some σ) →
    ((X.tr x).take k).countP V5.Progress.isWarpColl = nc x σ
  /-- A state is at a collective exactly when its pc is the one of its count. -/
  at_ : ∀ {x k σ}, A x → threadStateAt P L X x k = some (some σ) →
    (CollAt P L x σ ↔ cn (nc x σ) = some ((thread P L x).pc σ))
  /-- A collective event is fired from a state at a collective. -/
  isP : ∀ {x k σ e}, A x → threadStateAt P L X x k = some (some σ) →
    X.get (x, k) = some e → V5.Progress.isWarpColl e = true → CollAt P L x σ
  slot_mono : ∀ {a b}, a < b → (cn b).isSome = true → slot a < slot b
  time_at : ∀ {x k σ}, A x → threadStateAt P L X x k = some (some σ) →
    CollAt P L x σ → time P L x σ = slot (nc x σ)
  time_lt : ∀ {x k σ}, A x → threadStateAt P L X x k = some (some σ) →
    ¬ CollAt P L x σ → ∀ n, (cn n).isSome = true → nc x σ ≤ n → time P L x σ < slot n
  static : ∀ {x y k k' σ σ'}, A x → A y → threadStateAt P L X x k = some (some σ) →
    threadStateAt P L X y k' = some (some σ') → CollAt P L x σ → CollAt P L y σ' →
    nc x σ = nc y σ' → S x σ = S y σ'
  /-- A lane exits after every collective of the warp. -/
  exit : ∀ {y k pc σ}, A y → threadStateAt P L X y k = some (some σ) →
    X.get (y, k) = some ⟨pc, .exit⟩ → ∀ n, (cn n).isSome = true → n < nc y σ
  /-- After a blocking event the machine runs on, to a state at no collective, or a register
  request to a collective at which every lane of the warp has made a request, or a `bar.sync`
  to a collective at which every lane of the warp has made its `bar.sync` of the same ordinal. -/
  last : ∀ {x k σ e}, A x → X.get (x, k) = some e →
    threadStateAt P L X x k = some (some σ) → ¬ V5.Progress.Unblocking e.kind →
    (thread P L x).next σ e ≠ none ∧ ∀ σ', (thread P L x).next σ e = some (some σ') →
      ¬ CollAt P L x σ' ∨ ((∃ inc n i, e.kind = .setMaxReg inc n i) ∧
        ∀ y σy, A y → SameWarp L y x →
          threadStateAt P L X y (X.tr y).length = some (some σy) → CollAt P L y σy →
          nc y σy = nc x σ' → ∃ j pc inc n i, X.get (y, j) = some ⟨pc, .setMaxReg inc n i⟩) ∨
      (∃ id cnt, e.kind = .bar id cnt .sync ∧
        ∀ y σy, A y → SameWarp L y x →
          threadStateAt P L X y (X.tr y).length = some (some σy) → CollAt P L y σy →
          nc y σy = nc x σ' → ∃ pc cnt', X.get (y, (X.tr y).length - 1) =
            some ⟨pc, .bar id cnt' .sync⟩ ∧
            ((X.tr y).take ((X.tr y).length - 1)).countP (Execution.isBarId id) =
              ((X.tr x).take k).countP (Execution.isBarId id))

/-- **The collectives of two lanes of a warp**, from a classification. -/
theorem warpPair_of_cls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X)
    (hgrp : ∀ {g i pc id : Nat} {cnt : Option Nat} {md : BarMode}, g < L.threads →
      X.get (g, i) = some ⟨pc, .bar id cnt md⟩ →
      ∃ q : Finset Nat, NamedBar.Shape L cnt q id ∧ NamedBar.Sources L X cnt q id)
    {A : Nat → Prop}
    {S : ∀ g, (thread P L g).D → V5.Progress.CollShape} (C : CollCls P L X A S)
    (hs : SameWarp L g h) (hAg : A g) (hAh : A h) :
    VProgress.WarpPair m ⟨threadSite P L, time P L⟩ X (CollAt P L) S g h := by
  have hg := hs.1.1
  have hh := hs.1.2.1
  have hF := follow_iff.mp hFw
  have hCnt : ∀ {x σ}, A x → threadStateAt P L X x (X.tr x).length = some (some σ) →
      (X.tr x).countP V5.Progress.isWarpColl = C.nc x σ := fun hA hσ => by
    have := C.count hA hσ
    rwa [List.take_length] at this
  have hPos : ∀ {x k σ}, A x → VProgress.CollPos ⟨threadSite P L, time P L⟩ X (CollAt P L) x k σ →
      C.cn (C.nc x σ) = some ((thread P L x).pc σ) := by
    rintro x k σ hA ⟨hσ, ⟨e, he, hc⟩ | ⟨-, hat⟩⟩
    · exact (C.at_ hA hσ).mp (C.isP hA hσ he hc)
    · exact (C.at_ hA hσ).mp hat
  refine ⟨fun {k k' σ σ'} hP hP' hn => ?_, fun {σ σ'} hσ hcg hσ' hch hn hrel => ?_,
    fun {k pc σ σ'} hσ hcg hσ' he => ?_, fun {σ} hσ hcg hle hno hnn => ?_, fun hph hσ' => ?_⟩
  · -- one position, one static part
    have hnc : C.nc g σ = C.nc h σ' := by
      have hgstate := hP.1
      have hhstate := hP'.1
      rw [← C.count hAg hgstate, ← C.count hAh hhstate, hn]
    have e1 := hPos hAg hP
    have e2 := hPos hAh hP'
    rw [hnc] at e1
    have hpc : (thread P L g).pc σ = (thread P L h).pc σ' := by
      have := e1.symm.trans e2
      exact Option.some.inj this
    rw [threadSite_pc, threadSite_pc]
    have hgstate := hP.1
    have hhstate := hP'.1
    refine ⟨hpc, C.static hAg hAh hgstate hhstate ?_ ?_ hnc⟩
    · exact (C.at_ hAg hgstate).mpr (by rw [hnc]; exact e1)
    · exact (C.at_ hAh hhstate).mpr e2
  · -- released
    left
    by_contra hnr
    have hlen : 0 < (X.tr h).length := by
      by_contra h0
      exact hnr (V5.Progress.released_nil (List.length_eq_zero_iff.mp
        (show (X.tr h).length = 0 by omega)))
    obtain ⟨e, he⟩ : ∃ e, X.get (h, (X.tr h).length - 1) = some e :=
      ⟨_, List.getElem?_eq_getElem
        (show (X.tr h).length - 1 < (X.tr h).length by omega)⟩
    have hne : ∀ f, e.kind ≠ .ub f := by
      intro f hf
      exact hub ⟨_, e.pc, f, by rw [he]; cases e; cases hf; rfl⟩
    obtain ⟨σ0, hσ0, -⟩ := thread_followed_state hp hX he hne (hFw h hh _)
    have hun : ¬ V5.Progress.Unblocking e.kind :=
      fun hu => hnr (V5.Progress.released_of_unblocking he hu)
    have hσ1 : threadStateAt P L X h ((X.tr h).length - 1 + 1) = some (some σ') := by
      rw [show (X.tr h).length - 1 + 1 = (X.tr h).length by omega]; exact hσ'
    rw [threadState_succ (P := P) (L := L) (show (X.tr h)[(X.tr h).length - 1]? = some e
        from he), hσ0] at hσ1
    rcases (C.last hAh he hσ0 hun).2 σ' hσ1 with h1 | ⟨⟨inc, nn, i, hk⟩, hreq⟩ |
        ⟨id, cnt, hk, hbar⟩
    · exact h1 hch
    · have hnc : C.nc g σ = C.nc h σ' := by rw [← hCnt hAg hσ, ← hCnt hAh hσ', hn]
      obtain ⟨j, pc', inc', n', i', hj⟩ := hreq g σ hAg hs hσ hcg hnc
      obtain ⟨pc, kd⟩ := e
      simp only at hk
      subst hk
      refine hnr (released_of_setMax hX hh he ?_)
      rintro ⟨pc2, inc2, nn2, inst2, hreq2, hnr2⟩
      have hsame := reg_match hp hX hFw hub (e := (g, j)) (f := (h, (X.tr h).length - 1))
        hg hh hs hj hreq2
      refine hnr2 (SetMaxNReg.ready_of_sameRequest hj hsame ?_)
      have hjl : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp hj).1
      rcases Nat.lt_or_ge (j + 1) (X.tr g).length with h1 | h1
      · exact hX.dependency.ready _ (by simp [Returned, hj, Kind.resume, h1])
      · obtain rfl : j = (X.tr g).length - 1 := by omega
        exact hrel.ready _ _ hj rfl
    · have hnc : C.nc g σ = C.nc h σ' := by rw [← hCnt hAg hσ, ← hCnt hAh hσ', hn]
      obtain ⟨pcg, cntg, hgl, hord⟩ := hbar g σ hAg hs hσ hcg hnc
      obtain ⟨pc, kd⟩ := e
      simp only at hk
      subst hk
      obtain ⟨q, hG, hS⟩ := hgrp hh he
      refine hnr (VProgress.bar_released_of_mate hX hS hG hh hs.1.2.2 hgl he ?_ hrel)
      exact hord
  · -- exit
    have hc := (C.at_ hAg hσ).mp hcg
    have := C.exit hAh hσ' he (C.nc g σ) (by rw [hc]; rfl)
    rw [← C.count hAh hσ'] at this
    rwa [hCnt hAg hσ]
  · -- lag
    have hc := (C.at_ hAg hσ).mp hcg
    cases hσ' : threadStateAt P L X h (X.tr h).length with
    | none => exact absurd hσ' hnn
    | some o =>
      cases o with
      | none => exact absurd hσ' (hF h hh _).1
      | some σ' =>
        refine lt_of_eq_of_lt
          (V5.Progress.threadTime_of (M := ⟨threadSite P L, time P L⟩)
            (hσ')) ?_
        show time P L h σ' < time P L g σ
        rw [C.time_at hAg hσ hcg]
        have hle' : C.nc h σ' ≤ C.nc g σ := by rw [← hCnt hAg hσ, ← hCnt hAh hσ']; exact hle
        by_cases hch : CollAt P L h σ'
        · have hne : C.nc h σ' ≠ C.nc g σ := fun heq =>
            hno ⟨by rw [hCnt hAg hσ, hCnt hAh hσ', heq], σ', hσ', hch⟩
          rw [C.time_at hAh hσ' hch]
          exact C.slot_mono (lt_of_le_of_ne hle' hne) (by rw [hc]; rfl)
        · exact C.time_lt hAh hσ' hch _ (by rw [hc]; rfl) hle'
  · -- a stopped lane is released
    by_contra hnr
    obtain ⟨i, σ, hi, h1, h2⟩ := V5.Frame.first_stop (C := threadSite P L)
      (fun x k hx => (hF x hx k).1) hh hσ'
    have hlt : i + 1 = (X.tr h).length := by
      by_contra hne
      obtain ⟨e, he⟩ : ∃ e, X.get (h, i + 1) = some e :=
        ⟨_, List.getElem?_eq_getElem (show i + 1 < (X.tr h).length by omega)⟩
      rcases V5.Frame.fired (C := threadSite P L) (fun _ _ => threadSite_sound hp) hX he with
        ⟨σ', o, h3, -⟩ | ⟨-, pc, f, rfl⟩
      · rw [h2] at h3; cases h3
      · exact hub ⟨_, pc, f, he⟩
    obtain ⟨e, he⟩ : ∃ e, X.get (h, i) = some e := ⟨_, List.getElem?_eq_getElem hi⟩
    have hun : ¬ V5.Progress.Unblocking e.kind := fun hu => hnr (V5.Progress.released_of_unblocking
      (show X.get (h, (X.tr h).length - 1) = some e by
        rw [show (X.tr h).length - 1 = i by omega]; exact he) hu)
    rw [V5.Frame.stateAt_succ (C := threadSite P L) (show (X.tr h)[i]? = some e from he),
      h1] at h2
    change (threadSite P L h).next σ e = none at h2
    rw [threadSite_next] at h2
    exact (C.last hAh he h1 hun).1 h2

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Warpgroup 0's barrier lag on the time table

A lane of warps 0–3 with at most `B` role barrier events (`B ≤ 3 R + 6`, the ordinal of barrier
12) has not exited (its `exit` follows all `3 R + 7`) and its time is at most the place of its
`B`-th barrier site (`w0_lagB`: its states are at most at their next barrier's place,
`Wg0.place_barPlace`). A role barrier event of such a lane is at that place of its count, on the
barrier `Wg0.idAt` of its count (`w0_atBar`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g y : Nat}

/-- The time of a warpgroup-0 state is its place from `wg0Org`. -/
theorem w0_time (d : (wg0Code P L y (warpW L y)).D) (n : Cls → Nat) :
    time P L y (.inr ⟨.inl .wg0, d⟩, n) = wg0Org + Wg0.place d := by
  simp only [time, fragTime, wg0Time, Wg0.time, roleBase, wg0Org]

/-- No startup state fires an `exit`. -/
theorem start_noExit {d : Startup.D} {e : Event} (hx : Startup.exitOf d = none)
    (hev : Startup.Ev L g d e) (hk : e.kind = .exit) : False := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | enter r => simp [Startup.exitOf] at hx
  | sh j => fin_cases j <;> obtain ⟨r, ok, h⟩ := hev <;> rw [hk] at h <;> cases h
  | elect j => obtain ⟨i, l, -, h⟩ := hev; rw [hk] at h; cases h
  | ld => rcases hev with ⟨a, bs, h, -⟩ | ⟨f, h⟩ <;> rw [hk] at h <;> cases h
  | allocSt => obtain ⟨c, -, h⟩ := hev; rw [hk] at h; cases h
  | _ => simp only [Startup.Ev] at hev; rw [hk] at hev; cases hev

/-- **A lane of warps 0–3 with at most `B` role barrier events** (`B ≤ 3 R + 6`) has not exited
and is no later than its `B`-th barrier site. -/
theorem w0_lagB (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) (hy : y < L.threads) {B : Nat}
    (hB : B ≤ 3 * blocksOf P L (y / L.block) + 6) (hle : w0BarCnt X y (X.tr y).length ≤ B)
    (hal : LaneUbFree X y (X.tr y).length) :
    (∀ k pc, X.get (y, k) ≠ some ⟨pc, .exit⟩) ∧
      V5.Progress.threadTime (timed P L) X y ≤
        wg0Org + Wg0.barPlace (blocksOf P L (y / L.block)) B := by
  have hmono : ∀ i, i ≤ (X.tr y).length → w0BarCnt X y i ≤ B := fun i hi => by
    refine Nat.le_trans ?_ hle
    simp only [w0BarCnt, Wg0.barTot]
    have := fun c => count_take_mono (X := X) (g := y) (Wg0.cls c) hi
    have h9 := this (.bar 9)
    have h10 := this (.bar 10)
    have h11 := this (.bar 11)
    have h12 := this (.bar 12)
    omega
  have h26 : blocksOf P L (y / L.block) < 2 ^ 26 :=
    Proof.Wg0.rounds_lt (lenWA P L (y / L.block)) (lenWB P L (y / L.block))
  have hbase : 100 ≤
        wg0Org + Wg0.barPlace (blocksOf P L (y / L.block)) B := by
    simp only [wg0Org]; omega
  refine ⟨fun k pc hx => ?_, ?_⟩
  · obtain ⟨σ, hσ, -, -, hev, -⟩ := ev_at hp hX hFw hx (fun _ h => by cases h)
    rcases w0_bst_pre hFw (hal.mono (List.getElem?_eq_some_iff.mp hx).1.le) hw hy hσ with
      ⟨d, n, rfl, hxd⟩ | ⟨d, n, rfl, hC, hL, -, ht⟩
    · exact start_noExit hxd hev rfl
    · obtain ⟨-, hK⟩ : Wg0.Ev P L y (warpW L y) d ⟨pc, .exit⟩ := hev
      have hs := Proof.Wg0.evK_exit hK rfl
      have hR := Wg0.rounds_blocks hL (by rw [hs]; decide)
      have ho : Wg0.barOrd d = 3 * blocksOf P L (y / L.block) + 7 := by
        simp only [Wg0.barOrd, hs, Wg0.Site.reg, Wg0.Site.bidx, hR]
      have := hmono k (List.getElem?_eq_some_iff.mp hx).1.le
      simp only [w0BarCnt] at this
      dsimp only at ht
      omega
  refine time_last (Q := fun t => t ≤ wg0Org + Wg0.barPlace (blocksOf P L (y / L.block)) B)
    (by omega) (fun σ hs => ?_) (fun σ f hs hf _ => ?_)
  · rcases w0_bst_pre hFw hal hw hy hs with ⟨d, n, rfl, hxd⟩ | ⟨d, n, rfl, hC, hL, -, ht⟩
    · have := Startup.time_lt hxd
      simp only [time] at this ⊢
      omega
    · obtain ⟨h1, -, -⟩ := Wg0.place_barPlace hC hL
      have hB' := hmono _ (Nat.le_refl _)
      simp only [w0BarCnt] at hB'
      have := Wg0.barPlace_mono (R := blocksOf P L (y / L.block)) h26
        (show Wg0.barOrd d ≤ B by omega) (by omega)
      rw [w0_time]
      split_ifs at h1 <;> omega
  · have hget : X.get (y, (X.tr y).length - 1) = some f := hf
    have hlen := (List.getElem?_eq_some_iff.mp hf).1
    have hub : ∀ u, f.kind ≠ .ub u := NoUbBefore.ne hal (by omega) hget
    have hpos : 0 < (X.tr y).length := by
      have := (List.getElem?_eq_some_iff.mp hf).1
      omega
    have hub : ∀ u, f.kind ≠ .ub u := NoUbBefore.ne hal (by omega) hget
    obtain ⟨σ', hσ', -, -, hev, -⟩ := ev_at hp hX hFw hget hub
    rw [hs] at hσ'
    cases hσ'
    rcases w0_bst_pre hFw (hal.mono (Nat.sub_le _ _)) hw hy hs with
      ⟨d, n, rfl, hxd⟩ | ⟨d, n, rfl, hC, hL, -, ht⟩
    · have := Startup.time_lt hxd
      simp only [time] at this ⊢
      omega
    · obtain ⟨h1, h2, -⟩ := Wg0.place_barPlace hC hL
      have hB' := hmono ((X.tr y).length - 1) (by omega)
      simp only [w0BarCnt] at hB'
      rw [w0_time]
      cases hsb : d.site.isBar
      · simp only [hsb, Bool.false_eq_true, ↓reduceIte] at h1
        have := Wg0.barPlace_mono (R := blocksOf P L (y / L.block)) h26
          (show Wg0.barOrd d ≤ B by omega) (by omega)
        omega
      · obtain ⟨h3, h4⟩ := h2 hsb
        obtain ⟨-, hK⟩ := hev
        have hb := Wg0.evK_barSite hsb hub hK
        have hlast := hmono _ (Nat.le_refl _)
        have hstep : w0BarCnt X y (X.tr y).length = w0BarCnt X y ((X.tr y).length - 1) + 1 := by
          obtain ⟨c, hk⟩ := Wg0.bar_kind hub hK hb hC hL
          rw [Wg0.barW_warp hp, Nat.add_sub_cancel_left] at hk
          have hI := Wg0.idAt_range (blocksOf P L (y / L.block)) (Wg0.barOrd d)
            (Nat.mod_lt (warp L y) (show 0 < 2 by omega))
          generalize Wg0.idAt (blocksOf P L (y / L.block)) (warp L y % 2) (Wg0.barOrd d) = I
            at hk hI
          have hr : Wg0.inRole f = true := by
            rcases wg0_barRole hp hX hFw hw hget hb with hlo | hr
            · obtain ⟨-, hk'⟩ := barRow_startup hp hX hFw (V5.Frame.lt_of_get hX hget) hget hlo hb
              have hk'' : f.kind = .bar 0 none .sync := hk'
              rw [hk] at hk''
              simp only [Kind.bar.injEq] at hk''
              omega
            · exact hr
          have hcl : ∀ j, Wg0.cls (.bar j) f = decide (I = j) := fun j => by
            simp [Wg0.cls, Wg0.kindOf, hk, hr]
          have hT : ∀ c : Event → Bool, ((X.tr y).take (X.tr y).length).countP c =
              ((X.tr y).take ((X.tr y).length - 1)).countP c + if c f then 1 else 0 := fun c => by
            conv => lhs; rw [show (X.tr y).length = (X.tr y).length - 1 + 1 by omega]
            rw [List.take_add_one, hf, Option.toList_some, List.countP_append]
            simp [List.countP_singleton]
          simp only [w0BarCnt, Wg0.barTot, hT, hcl, decide_eq_true_eq]
          split_ifs <;> omega
        simp only [w0BarCnt] at hlast hstep
        have := Wg0.barPlace_lt (R := blocksOf P L (y / L.block)) h26
          (show Wg0.barOrd d < B by omega) h4
        omega


/-- **A role barrier event of a lane of warps 0–3** is at the place of its count, which is at most
`3 R + 6`, on the barrier of its count. -/
theorem w0_atBar (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j pc id : Nat}
    {cnt : Option Nat} {md : BarMode} {σ : (thread P L g).D}
    (he : X.get (g, j) = some ⟨pc, .bar id cnt md⟩) (h103 : 103 ≤ pc)
    (hσ : threadStateAt P L X g j = some (some σ)) :
    time P L g σ = wg0Org + Wg0.barPlace (blocksOf P L (g / L.block)) (w0BarCnt X g j) ∧
      w0BarCnt X g j ≤ 3 * blocksOf P L (g / L.block) + 6 ∧
      id = Wg0.idAt (blocksOf P L (g / L.block)) (warp L g % 2) (w0BarCnt X g j) := by
  have hg := V5.Frame.lt_of_get hX he
  have hub : ∀ f, Kind.bar id cnt md ≠ .ub f := fun _ h => by cases h
  have hr : 103 ≤ pc ∧ pc < 1842 := by
    rcases wg0_barRole hp hX hFw hw he rfl with h | h
    · simp only at h; omega
    · simp only [Wg0.inRole, decide_eq_true_eq] at h; omega
  obtain ⟨σ', hσ', hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  rw [hσ] at hσ'
  cases hσ'
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc' hr
  rcases w0_bst_pre hFw (noUbBefore_of_get hX he) hw hg hσ with
      ⟨d', n', h, -⟩ | ⟨d', n', h, hC, hL, -, ht⟩
  · cases h
  cases h
  obtain ⟨-, hK⟩ := hE
  have hsb : d.site.isBar = true := Proof.Wg0.isBar_of_pc ((Proof.Wg0.evK_bar hub hK rfl).imp
    (fun h => h.1) fun h => h.imp (fun h => h.1) fun h => h.1)
  obtain ⟨c, hk⟩ := Wg0.bar_kind hub hK rfl hC hL
  rw [Wg0.barW_warp hp, Nat.add_sub_cancel_left] at hk
  simp only [Kind.bar.injEq] at hk
  obtain ⟨-, h2, -⟩ := Wg0.place_barPlace hC hL
  obtain ⟨h3, h4⟩ := h2 hsb
  have hB : w0BarCnt X g j = Wg0.barOrd d := ht
  rw [w0_time, hB]
  exact ⟨by rw [h3], h4, hk.1⟩

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- Barriers 9 and 12 are at the same ordinals for both parities. -/
theorem w0IdCnt_par {R id B p p' : Nat} (hid : id = 9 ∨ id = 12) (hp : p < 2) (hp' : p' < 2) :
    w0IdCnt R p id B = w0IdCnt R p' id B := by
  unfold w0IdCnt
  congr 1
  refine List.filter_congr fun o _ => ?_
  unfold Wg0.idAt
  split_ifs <;> simp only [decide_eq_decide] <;> omega

/-- **The lag at a role barrier of warpgroup 0**: a lane `y` of warps 0–3 of the CTA with no more
events on the barrier than `g` before its event (barrier 9, 12, or the pair's of the same parity)
has not exited and is no later than `g`'s state. -/
theorem w0_lagId (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hay : LaneUbFree X y (X.tr y).length) (hy : y < L.threads)
    (hc : y / L.block = g / L.block)
    (hwg : warp L g < 4) (hwy : warp L y < 4) {j pc id : Nat} {cnt : Option Nat} {md : BarMode}
    (hid : id = 9 ∨ id = 12 ∨ warp L y % 2 = warp L g % 2) {σ : (thread P L g).D}
    (he : X.get (g, j) = some ⟨pc, .bar id cnt md⟩) (h103 : 103 ≤ pc)
    (hσ : threadStateAt P L X g j = some (some σ))
    (hle : (X.tr y).countP (Execution.isBarId id) ≤
      ((X.tr g).take j).countP (Execution.isBarId id)) :
    (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧
      V5.Progress.threadTime (timed P L) X y ≤ time P L g σ := by
  obtain ⟨ht, hB, hI⟩ := w0_atBar hp hX hFw hwg he h103 hσ
  have hI' := Wg0.idAt_range (blocksOf P L (g / L.block)) (w0BarCnt X g j)
    (Nat.mod_lt (warp L g) (show 0 < 2 by omega))
  rw [← hI] at hI'
  have hcy := w0_idCnt hp hX hFw hwy hI'.1 hI'.2 (X.tr y).length
    hay
  rw [List.take_length, hc] at hcy
  have hcg := w0_idCnt hp hX hFw hwg hI'.1 hI'.2 j
    (noUbBefore_of_get hX he)
  have hpar : ∀ B, w0IdCnt (blocksOf P L (g / L.block)) (warp L y % 2) id B =
      w0IdCnt (blocksOf P L (g / L.block)) (warp L g % 2) id B := fun B => by
    rcases hid with h | h | h
    · exact w0IdCnt_par (.inl h) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    · exact w0IdCnt_par (.inr h) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    · rw [h]
  rw [hpar] at hcy
  have hBy : w0BarCnt X y (X.tr y).length ≤ w0BarCnt X g j := by
    by_contra hlt
    have h1 := w0IdCnt_mono (R := blocksOf P L (g / L.block)) (p := warp L g % 2) (id := id)
      (show w0BarCnt X g j + 1 ≤ w0BarCnt X y (X.tr y).length by omega)
    rw [w0IdCnt_succ] at h1
    split_ifs at h1 with hh
    · omega
    · exact hh hI.symm
  have hR : blocksOf P L (y / L.block) = blocksOf P L (g / L.block) := by rw [hc]
  obtain ⟨hx, htm⟩ := w0_lagB hp hX hFw hwy hy (B := w0BarCnt X g j) (by rw [hR]; exact hB)
    hBy (hay)
  rw [hR] at htm
  exact ⟨hx, ht ▸ htm⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The collective lag of warps 0–3 on the time table

Lanes of one warp of warps 0–3 receive the same results from their votes (`voteRes_same`, by
`Step.voteMode_same`: every full-mask vote of these warps is warpgroup 0's `.any` vote). Hence a
lane of the warp of a lane at its `k`-th collective, with at most `k` collectives, is no later
than that lane's state (`w0_tcLag`): its states are startup states (no later, by the count of
paired operations, `Startup.time_refT`) or warpgroup-0 states, which a later place would put
past `k` collectives (`Wg0.tcOrd_le_of`, with the arms of the two lanes equal below the votes
both made). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g h y : Nat}

/-- Lanes of one warp have one warp word. -/
theorem warpW_same (hp : Pre P L m) (hw : SameWarp L g h) :
    warp L g = warp L h ∧ warpW L g = warpW L h := by
  obtain ⟨-, hs⟩ := hw
  have hx : warp L g = warp L h := by simp only [warp, tidOf_x_eq hp, ← hp.block]; exact hs
  refine ⟨hx, ?_⟩
  simp only [warp] at hx
  simp only [warpW, warpOf, tidOf, hx]

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hnu : ¬ HasUb X)
include hp hX hFw hnu

/-- A full-mask vote of a lane of warps 0–3 is warpgroup 0's `.any` vote, at pc 578. -/
theorem w0_voteKind (hw : warp L y < 4) (hy : y < L.threads) {k : Nat} {e : Event}
    (he : X.get (y, k) = some e) (hv : voteWith (2 ^ 32 - 1) e = true) :
    e.pc = 578 ∧ ∃ a r, e.kind = .voteMode .any (2 ^ 32 - 1) a r := by
  have hub := noUb_kind hnu he
  obtain ⟨σ, hσ, -, -, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  rcases w0_bst hFw hnu hw hy hσ with ⟨d, n, rfl, hxd⟩ | ⟨d, n, rfl, -⟩
  · have hx : ∀ r, d.site ≠ .enter r := fun r h => by simp [Startup.exitOf, h] at hxd
    have := (Startup.ev_tc hx hev).2
    rw [hv] at this
    cases this
  · obtain ⟨-, hK⟩ : Wg0.Ev P L y (warpW L y) d e := hev
    have hs := Wg0.evK_vote hub hK
    rw [hv] at hs
    have hs' : d.site = .vote := by simpa using hs.symm
    have hpc : e.pc = d.site.pc := hpcσ
    refine ⟨by rw [hpc, hs']; rfl, ?_⟩
    simp only [Wg0.EvK, hs'] at hK
    rcases hK with ⟨a, r, h⟩ | ⟨f, h⟩
    · exact ⟨a, r, h⟩
    · exact absurd h (hub f)

/-- **Lanes of one warp of warps 0–3 receive the same vote results**, for votes both made. -/
theorem voteRes_same (hw : warp L g < 4) (hsw : SameWarp L g h) {n : Nat}
    (hng : n < vCnt X g (X.tr g).length) (hnh : n < vCnt X h (X.tr h).length) :
    voteRes X g n = voteRes X h n := by
  have hg : g < L.threads := hsw.1.1
  obtain ⟨j, e, -, he, hv, hc⟩ := exists_nthEv (X := X) (p := voteWith (2 ^ 32 - 1)) (g := g)
    (k := (X.tr g).length) (n := n) hng
  obtain ⟨j', e', -, he', hv', hc'⟩ := exists_nthEv (X := X) (p := voteWith (2 ^ 32 - 1)) (g := h)
    (k := (X.tr h).length) (n := n) hnh
  rw [voteRes_of he hv hc, voteRes_of he' hv' hc']
  obtain ⟨-, a, r, hk⟩ := w0_voteKind hp hX hFw hnu hw hg he hv
  obtain ⟨-, a', r', hk'⟩ := w0_voteKind hp hX hFw hnu (by rw [← (warpW_same hp hsw).1]; exact hw)
    hsw.1.2.1 he' hv'
  obtain ⟨pc, kd⟩ := e
  obtain ⟨pc', kd'⟩ := e'
  simp only at hk hk'
  subst hk hk'
  simp only [Wg0.vres]
  refine voteModeSame hX (by rw [hp.block]) hg ?_ hsw he he'
    ⟨⟨_, _, he, rfl, rfl⟩, hc⟩ ⟨⟨_, _, he', rfl, rfl⟩, hc'⟩
  intro y k f p hy hf hp' hm
  have hvy : voteWith (2 ^ 32 - 1) f = true := by simp [voteWith, hp', hm]
  obtain ⟨-, b, s, hfk⟩ := w0_voteKind hp hX hFw hnu (by rw [← (warpW_same hp hy).1]; exact hw)
    hy.1.2.1 hf hvy
  rw [hfk] at hp'
  simp only [voteClass, Option.some.injEq] at hp'
  rw [← hp']

omit hp hX in
/-- A warpgroup-0 state's place facts. -/
private theorem w0_core (hw : warp L y < 4) (hy : y < L.threads) {i : Nat} {d : Wg0.Control.D}
    {n : Cls → Nat}
    (hs : threadStateAt P L X y i = some (some (.inr ⟨.inl .wg0, d⟩, n))) :
    (∃ c, Wg0.RefCore L y d c) ∧ Wg0.LaunchOk P L y d ∧
      (d.site = .dealloc → scmpi .ne .b (warpW L y) 0 = false) := by
  rcases w0_bst hFw hnu hw hy hs with ⟨_, _, hx, -⟩ | ⟨d', n', hx, hC, hL, -⟩
  · cases hx
  simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hx
  obtain ⟨rfl, rfl⟩ := hx
  refine ⟨⟨_, hC⟩, hL, fun hd => ?_⟩
  obtain ⟨-, ⟨-, hTm⟩, -, -⟩ := (follow_iff.mp hFw y hy i).2 _ hs
  have hu : n .ub = 0 := (state_count hs .ub).trans
    (w0_noUbTakeW_pre (fun f h => by obtain ⟨pc, kd⟩ := f; cases kd <;> simp [cls] at h ⊢)
      (noUbBefore_of_noUb hnu))
  have ht := hTm hu
  simp only [Wg0.TmemAt, hd, ↓reduceIte] at ht
  exact ht.1

omit hp hX hFw hnu in
/-- The count of a whole trace by its last event. -/
private theorem cnt_last {f : Event} (hf : (X.tr y)[(X.tr y).length - 1]? = some f)
    (c : Event → Bool) : (X.tr y).countP c =
      ((X.tr y).take ((X.tr y).length - 1)).countP c + if c f then 1 else 0 := by
  have hpos : 0 < (X.tr y).length := by
    have := (List.getElem?_eq_some_iff.mp hf).1
    omega
  conv => lhs; rw [← List.take_length (l := X.tr y),
    show (X.tr y).length = (X.tr y).length - 1 + 1 by omega]
  rw [List.take_add_one, hf, Option.toList_some, List.countP_append]
  simp [List.countP_singleton]

/-- **A startup collective of a lane of warps 0–3**: the allocation (`k = 0`) or the
relinquishment (`k = 1`), in warp 0. -/
theorem w0_tcStart (hw : warp L g < 4) (hg : g < L.threads) {j k : Nat} {d0 : Startup.D}
    {n0 : Cls → Nat} {e : Event}
    (hσ : threadStateAt P L X g j = some (some (.inl d0, n0)))
    (hxd : Startup.exitOf d0 = none) (hev : Startup.Ev L g d0 e) (hce : isTcColl e = true)
    (hcnt : tcCnt X g j = k) :
    (d0.site = .alloc ∧ k = 0 ∨ d0.site = .relinq ∧ k = 1) ∧
      scmpi .ne .b (warpW L g) 0 = false := by
  have hx : ∀ r, d0.site ≠ .enter r := fun r h => by simp [Startup.exitOf, h] at hxd
  have hsite := Startup.ev_tmem hx hev
  rw [← (Startup.ev_tc hx hev).1, hce] at hsite
  obtain ⟨-, hW, hT⟩ := (follow_iff.mp hFw g hg j).2 _ hσ
  have hc0 := state_count hσ .tmem
  obtain ⟨g1, -⟩ := w0_tc hp hX hFw hw hg j (noUbBefore_of_noUb hnu) _ hσ
  rw [hcnt] at g1
  simp only at hc0
  try simp only [cls] at hc0
  rw [← g1] at hc0
  have hsite' := hsite.symm
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hsite'
  rcases hsite' with hs | hs <;> simp only [Startup.RefT, Startup.RefW, hs] at hT hW <;>
    rw [← hW.2.2.1]
  · exact ⟨.inl ⟨hs, by omega⟩, hT.2⟩
  · exact ⟨.inr ⟨hs, by omega⟩, hT.2⟩


/-- **The comparison of two lanes of a warp at a collective of warpgroup 0**: a state of the
other lane at a place no earlier has made more collectives, or as many when it is at the same
place at a collective site (`Wg0.tcOrd_le_of`, the arms equal below the votes both made). -/
theorem w0_tcKey (hw : warp L g < 4) (hsw : SameWarp L g h) {j k : Nat} {d : Wg0.Control.D}
    {n : Cls → Nat}
    (hσ : threadStateAt P L X g j = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    (htc : d.site.isTc = true) (hcnt : tcCnt X g j = k) {i : Nat} {s : Wg0.Control.D}
    {n' : Cls → Nat}
    (hs : threadStateAt P L X h i = some (some (.inr ⟨.inl .wg0, s⟩, n')))
    (hpl : Wg0.place d ≤ Wg0.place s) :
    (Wg0.place d < Wg0.place s ∧ k + 1 ≤ tcCnt X h i) ∨
      (Wg0.place s = Wg0.place d ∧ s.site.isTc = true ∧ k ≤ tcCnt X h i) := by
  have hg : g < L.threads := hsw.1.1
  have hh : h < L.threads := hsw.1.2.1
  obtain ⟨hwe, hWe⟩ := warpW_same hp hsw
  have hwh : warp L h < 4 := hwe ▸ hw
  obtain ⟨g1, g2, gV, gA⟩ := w0_tc hp hX hFw hw hg j (noUbBefore_of_noUb hnu) _ hσ
  rw [hcnt] at g1
  obtain ⟨⟨_, hC⟩, hL, -⟩ := w0_core hFw hnu hw hg hσ
  have hRd := Wg0.rounds_blocks hL (Wg0.lens_two (Wg0.tc_reg htc))

  obtain ⟨h1, h2, hV, hA⟩ := w0_tc hp hX hFw hwh hh i (noUbBefore_of_noUb hnu) _ hs
  obtain ⟨⟨_, hC'⟩, hL', hD⟩ := w0_core hFw hnu hwh hh hs
  have hR' : s.site.reg ≠ .setup → Wg0.rounds s.l0 s.l1 = Wg0.rounds d.l0 d.l1 := fun hr => by
    rw [Wg0.rounds_blocks hL' (Wg0.lens_two hr), hRd, hsw.1.2.2]
  have hvo := Wg0.vOrd_le_of hC hC' hR' htc hpl
  have agree : ∀ r < Wg0.vOrd d, voteRes X g r = voteRes X h r := fun r hr => by
    refine voteRes_same hp hX hFw hnu hw hsw ?_ ?_
    · have : vCnt X g j ≤ vCnt X g (X.tr g).length := by
        simp only [vCnt, List.take_length]; exact (List.take_sublist _ _).countP_le
      omega
    · have : vCnt X h i ≤ vCnt X h (X.tr h).length := by
        simp only [vCnt, List.take_length]; exact (List.take_sublist _ _).countP_le
      omega
  have hH : ∀ r ≤ Wg0.vOrd d, armH X g r = armH X h r := fun r hr => by
    unfold armH
    congr 1
    refine List.filter_congr fun r' hr' => ?_
    rw [agree r' (by simp only [List.mem_range] at hr'; omega)]
  have hVd : Wg0.VtOk d (voteRes X h) := fun hk ho => by
    rw [gV hk ho]
    apply agree
    simp only [Wg0.vOrd, hk, ho, ↓reduceIte]
    omega
  have hcmp := Wg0.tcOrd_le_of (w := warpW L g) hC hC' hR' htc hpl (fun r => armH_succ r) hVd
    hV gA (by rw [hWe]; exact hD)
  rw [← Wg0.tcOrd_congr hH] at hcmp
  have hb : tcBase L g = tcBase L h := by simp only [tcBase, hWe]
  rw [h1, ← hWe, ← hb]
  rcases hcmp with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
  · exact .inl ⟨h3, by omega⟩
  · exact .inr ⟨h3, h4, by omega⟩

/-- **The lag at a warp-collective event of warps 0–3**: a lane of the warp with at most the
lane's earlier collectives is no later than the lane's state. -/
theorem w0_tcLag (hw : warp L g < 4) (hsw : SameWarp L g h) {j k : Nat}
    {σ : (thread P L g).D} (hσ : threadStateAt P L X g j = some (some σ))
    (hk : X.TcK (g, j) k) (hle : (X.tr h).countP isTcColl ≤ k) :
    V5.Progress.threadTime (timed P L) X h ≤ time P L g σ := by
  have hg : g < L.threads := hsw.1.1
  have hh : h < L.threads := hsw.1.2.1
  obtain ⟨hwe, hWe⟩ := warpW_same hp hsw
  have hwh : warp L h < 4 := hwe ▸ hw
  obtain ⟨⟨e, he, hce⟩, hcnt⟩ := hk
  have hub := noUb_kind hnu he
  obtain ⟨σ0, hσ0, -, -, hev, -⟩ := ev_at hp hX hFw he hub
  rw [hσ] at hσ0
  cases hσ0
  have hG := w0_tc hp hX hFw hw hg j (noUbBefore_of_noUb hnu) σ hσ
  have hall : ∀ c : Event → Bool, (X.tr h).countP c = ((X.tr h).take (X.tr h).length).countP c :=
    fun c => by rw [List.take_length]
  rcases w0_bst hFw hnu hw hg hσ with ⟨d0, n0, rfl, hxd⟩ | ⟨d, n, rfl, -⟩
  · -- a startup collective: the allocation (`k = 0`) or the relinquishment (`k = 1`), warp 0
    have hev' : Startup.Ev L g d0 e := hev
    obtain ⟨hK, hW0⟩ := w0_tcStart hp hX hFw hnu hw hg hσ hxd hev' hce hcnt
    have h92 : d0.site = .alloc → Startup.time d0 = 92 := fun hs0 => by
      unfold Startup.time; rw [hs0]
    have h98 : d0.site = .relinq → Startup.time d0 = 98 := fun hs0 => by
      rw [Startup.time_of_ne (by rw [hs0]; simp), hs0]; rfl
    have hb2 : tcBase L h = 2 := by simp [tcBase, ← hWe, hW0]
    have hst : ∀ i s n', threadStateAt P L X h i = some (some (.inl s, n')) →
        Startup.exitOf s = none →
        Startup.RefT s (tcCnt X h i) ∧ ∀ r, s.site ≠ .enter r := fun i s n' hs hxs => by
      obtain ⟨-, hW', hT'⟩ := (follow_iff.mp hFw h hh i).2 _ hs
      obtain ⟨h1, -⟩ := w0_tc hp hX hFw hwh hh i (noUbBefore_of_noUb hnu) _ hs
      have hc := state_count hs .tmem
      try simp only [cls] at hc
      rw [hc, ← h1] at hT'
      exact ⟨hT', fun r h => by simp [Startup.exitOf, h] at hxs⟩
    have hbar : ∀ i s n', threadStateAt P L X h i = some (some (.inl s, n')) →
        s.site = .bar → scmpi .ne .b s.x2 0 = false := fun i s n' hs hb => by
      obtain ⟨-, hW', -⟩ := (follow_iff.mp hFw h hh i).2 _ hs
      simp only [Startup.RefW, hb] at hW'
      rw [hW'.2.2, ← hWe]
      exact hW0
    have hwg : ∀ i s n', threadStateAt P L X h i = some (some (.inr ⟨.inl .wg0, s⟩, n')) →
        2 ≤ tcCnt X h i := fun i s n' hs => by
      obtain ⟨h1, -⟩ := w0_tc hp hX hFw hwh hh i (noUbBefore_of_noUb hnu) _ hs
      omega
    refine time_last (Q := fun t => t ≤ time P L g (.inl d0, n0)) (Nat.zero_le _)
      (fun σ' hs => ?_) (fun σ' f hs hf hn => ?_)
    · rcases w0_bst hFw hnu hwh hh hs with ⟨s, n', rfl, hxs⟩ | ⟨s, n', rfl, -⟩
      · obtain ⟨hT', hx'⟩ := hst _ s n' hs hxs
        have ht := Startup.time_refT hT' hx' (hbar _ s n' hs)
        have hc : tcCnt X h (X.tr h).length ≤ k := by simp only [tcCnt, ← hall]; exact hle
        simp only [time]
        rcases hK with ⟨hs0, rfl⟩ | ⟨hs0, rfl⟩
        · have := ht.1 (by omega); rw [h92 hs0]; split_ifs at this <;> omega
        · have := ht.2 hc; rw [h98 hs0]; split_ifs at this <;> omega
      · have := hwg _ s n' hs
        simp only [tcCnt, ← hall] at this
        rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
    · have hget : X.get (h, (X.tr h).length - 1) = some f := hf
      have hubf := noUb_kind hnu hget
      have hl := cnt_last hf isTcColl
      rcases w0_bst hFw hnu hwh hh hs with ⟨s, n', rfl, hxs⟩ | ⟨s, n', rfl, -⟩
      · obtain ⟨hT', hx'⟩ := hst _ s n' hs hxs
        have ht := Startup.time_refT hT' hx' (hbar _ s n' hs)
        obtain ⟨σ1, hσ1, -, -, hev1, -⟩ := ev_at hp hX hFw hget hubf
        rw [hs] at hσ1
        cases hσ1
        have hev1' : Startup.Ev L h s f := hev1
        rw [(Startup.ev_tc hx' hev1').1, Startup.ev_tmem hx' hev1'] at hl
        simp only [tcCnt] at ht
        simp only [time]
        rcases hK with ⟨hs0, rfl⟩ | ⟨hs0, rfl⟩
        · have h0 := ht.1 (by split_ifs at hl <;> omega)
          rw [h92 hs0]
          by_cases ha : s.site = .alloc
          · simp [ha] at hl; omega
          · simp only [ha, ↓reduceIte] at h0; omega
        · have h1 := ht.2 (by split_ifs at hl <;> omega)
          rw [h98 hs0]
          by_cases hr : s.site = .relinq
          · simp only [Startup.RefT, hr] at hT'
            simp [hr] at hl
            simp only [tcCnt] at hT'
            omega
          · simp only [hr, ↓reduceIte] at h1; omega
      · have := hwg _ s n' hs
        simp only [tcCnt] at this
        rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> split_ifs at hl <;> omega
  · obtain ⟨-, hK⟩ : Wg0.Ev P L g (warpW L g) d e := hev
    have htc : d.site.isTc = true := by rw [← Wg0.evK_tc hub hK]; exact hce
    have key : ∀ i s n', threadStateAt P L X h i = some (some (.inr ⟨.inl .wg0, s⟩, n')) →
        Wg0.place d ≤ Wg0.place s →
        (Wg0.place d < Wg0.place s ∧ k + 1 ≤ tcCnt X h i) ∨
          (Wg0.place s = Wg0.place d ∧ s.site.isTc = true ∧ k ≤ tcCnt X h i) :=
      fun i s n' hs hpl => w0_tcKey hp hX hFw hnu hw hsw hσ htc hcnt hs hpl
    refine time_last (Q := fun t => t ≤ time P L g (.inr ⟨.inl .wg0, d⟩, n)) (Nat.zero_le _)
      (fun σ' hs => ?_) (fun σ' f hs hf hn => ?_)
    · rcases w0_bst hFw hnu hwh hh hs with ⟨s, n', rfl, hxs⟩ | ⟨s, n', rfl, -⟩
      · have := Startup.time_lt hxs
        rw [w0_time]
        simp only [time] at this ⊢
        simp only [wg0Org]
        omega
      · rw [w0_time, w0_time]
        by_contra hlt
        rcases key _ s n' hs (by omega) with ⟨-, h1⟩ | ⟨h1, -⟩
        · simp only [tcCnt, ← hall] at h1
          omega
        · omega
    · rcases w0_bst hFw hnu hwh hh hs with ⟨s, n', rfl, hxs⟩ | ⟨s, n', rfl, -⟩
      · have := Startup.time_lt hxs
        rw [w0_time]
        simp only [time] at this ⊢
        simp only [wg0Org]
        omega
      · rw [w0_time, w0_time]
        by_contra hlt
        have hget : X.get (h, (X.tr h).length - 1) = some f := hf
        have hubf := noUb_kind hnu hget
        obtain ⟨σ1, hσ1, -, -, hev1, -⟩ := ev_at hp hX hFw hget hubf
        rw [hs] at hσ1
        cases hσ1
        obtain ⟨-, hK1⟩ : Wg0.Ev P L h (warpW L h) s f := hev1
        have hl := cnt_last hf isTcColl
        rw [Wg0.evK_tc hubf hK1] at hl
        rcases key _ s n' hs (by omega) with ⟨-, h1⟩ | ⟨-, h2, h1⟩
        · simp only [tcCnt] at h1
          split_ifs at hl <;> omega
        · simp only [tcCnt] at h1
          simp only [h2, ↓reduceIte] at hl
          omega

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Warpgroup 1's lanes: the states of the head and the dispatch

Facts shared by the classes of warps 4 to 7: no state of a thread is at an exit of the head
(`head_noExit`: the exits are entered at once), the head's `setmaxnreg` leads to its shuffle, whose
dispatch (on the launch's warp word, `head_recv_follow`) leads to the sub-role of the lane's warp
(`hsh_next`), and a lane at the head's shuffle has made its register request (`hsh_req`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

theorem enter_inl {s s' : Wg1.Site}
    (h : enterTable (wg1HeadCode P L x) (wg1PartTable P L x)
      (selectRole (wg1Enter P L x) (subSel P L x)) s' = .inl s) :
    s = s' ∧ Wg1.exitOf s = none := by
  unfold enterTable V5.SiteMachine.enter at h
  cases hg : selectRole (wg1Enter P L x) (subSel P L x) s' with
  | none =>
    rw [hg] at h
    simp only [Sum.inl.injEq] at h
    subst h
    exact ⟨rfl, by simpa [wg1Enter] using selectRole_none.mp hg⟩
  | some i => rw [hg] at h; cases h

theorem stub_next (r : SubEntry)
    (d : (wg1PartTable P L x (.inr r)).D) (n e)
    (σ' : (thread P L x).D) :
    (thread P L x).next (.inr ⟨.inl .wg1, .inr ⟨.inr r, d⟩⟩, n) e ≠ some (some σ') := by
  rw [next_frag]
  simp [frag, siteTable, SiteFacts.next, warpgroupSite, wg1Parts, stubSite]

theorem stub_next0 (r : Entry) (d : (threadPartTable P L x (.inr r)).D)
   (n e) (σ' : (thread P L x).D) :
   (thread P L x).next (.inr ⟨.inr r, d⟩, n) e ≠ some (some σ') := by
  simp [thread]

theorem backEnter_inl {i : SubEntry} {d : (subFrag P L x i).D} {s : Wg1.Site}
    (h : backEnterTable (wg1HeadCode P L x) (wg1PartTable P L x)
      (selectRole (wg1Enter P L x) (subSel P L x))
      (fun | .inl i => subBack P L x i | .inr _ => fun _ => none) (.inl i) d = .inl s) :
    Wg1.exitOf s = none := by
  unfold backEnterTable V5.SiteMachine.backEnter at h
  cases hb : subBack P L x i d with
  | none => simp [hb] at h
  | some p =>
    simp only [hb] at h
    have := (enter_inl h).2
    exact this

/-- No state of a thread is at an exit of the head. -/
theorem head_noExit {k : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ)) {s : Wg1.Site} {n : Cls → Nat}
    (hs : σ = (.inr ⟨.inl .wg1, .inl s⟩, n)) : Wg1.exitOf s = none := by
  induction k generalizing σ s n with
  | zero =>
    rw [threadState_zero] at hσ
    obtain rfl := Option.some.inj (Option.some.inj hσ)
    rw [thread_init] at hs
    cases hs
  | succ k ih =>
    by_cases hk : k < (X.tr x).length
    · obtain ⟨e, he⟩ : ∃ e, (X.tr x)[k]? = some e := ⟨_, List.getElem?_eq_getElem hk⟩
      obtain ⟨σm, hm, hn⟩ := prev_state he hσ
      subst hs
      rcases σm with ⟨d | ⟨e0 | r, d⟩, n0⟩
      · rw [next_startup] at hn
        rcases hsu : Startup.succ L x d e with _ | _ | d'
        · rw [hsu] at hn; cases hn
        · rw [hsu] at hn; cases hn
        · rw [hsu] at hn
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
          obtain ⟨hn, -⟩ := hn
          unfold enterTable V5.SiteMachine.enter at hn
          cases hg : selectRole (startupEnter P L x) (sel P L x) d' with
          | none => rw [hg] at hn; cases hn
          | some i =>
            rw [hg] at hn
            rcases i with i | i
            · simp only [Sum.inr.injEq, Sigma.mk.injEq] at hn
              obtain ⟨h1, h2⟩ := hn
              cases h1
              have h3 : (threadParts P L x (Sum.inl Entry.wg1)).init =
                  Sum.inl Wg1.Site.smr :=
                (enterTable_none (selectRole_none.mpr rfl) :
                  enterTable (wg1HeadCode P L x)
                    (wg1PartTable P L x)
                    (selectRole (wg1Enter P L x) (subSel P L x)) Wg1.Site.smr =
                  Sum.inl Wg1.Site.smr)
              rw [h3] at h2
              obtain rfl := Sum.inl.inj (eq_of_heq h2)
              rfl
            · cases hn
      · cases e0 with
        | wg0 =>
          rw [next_frag] at hn
          cases hq : (frag P L x .wg0).next d e with
          | none => rw [hq] at hn; cases hn
          | some o =>
            cases o with
            | none => rw [hq] at hn; cases hn
            | some d' => rw [hq] at hn; simp at hn
        | dequant =>
          rw [next_frag] at hn
          cases hq : (frag P L x .dequant).next d e with
          | none => rw [hq] at hn; cases hn
          | some o =>
            cases o with
            | none => rw [hq] at hn; cases hn
            | some d' => rw [hq] at hn; simp at hn
        | wg1 =>
          rcases d with s0 | ⟨i | r, d0⟩
          · rw [next_head] at hn
            rcases hs0 : Wg1.succ s0 e with _ | _ | s'
            · rw [hs0] at hn; cases hn
            · rw [hs0] at hn; cases hn
            · rw [hs0] at hn
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
              obtain ⟨hn, -⟩ := hn
              simp only [Sum.inr.injEq, Sigma.mk.injEq, true_and, heq_eq_eq] at hn
              exact (enter_inl hn).2
          · rw [next_sub] at hn
            cases hq : (subFrag P L x i).next d0 e with
            | none => rw [hq] at hn; cases hn
            | some o =>
              cases o with
              | none => rw [hq] at hn; cases hn
              | some d' =>
                rw [hq] at hn
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
                obtain ⟨hn, -⟩ := hn
                simp only [Sum.inr.injEq, Sigma.mk.injEq, true_and, heq_eq_eq]
                  at hn
                exact backEnter_inl hn
          · exact absurd hn (stub_next _ _ _ _ _)
      · exact absurd hn (stub_next0 _ _ _ _ _)
    · have hk' : (X.tr x).length ≤ k := by omega
      have : threadStateAt P L X x (k + 1) = threadStateAt P L X x k := by
        unfold threadStateAt V5.Frame.stateAt
        rw [List.take_of_length_le hk', List.take_of_length_le (by omega)]
      rw [this] at hσ
      exact ih hσ hs

/-- **The head's shuffle returns the launch's warp word**, under `Follow`. -/
theorem head_recv_follow (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k pc : Nat} {a r : Value} {ok : Bool}
    (he : X.get (x, k) = some ⟨pc, .shfl .idx a 0 31 r ok⟩)
    (hc : VFrame.cnt X Execution.isShfl x k = 2) (hwg : wgOf L x = 1) :
    r = w32 (warpW L x) := by
  have hF := follow_site_iff.mp hFw
  exact head_recv hp hX he hc hwg fun h j hw _ => hF h hw.1 j

/-- **The dispatch of the head** on the launch's warp word: the sub-role of the lane's warp. -/
theorem hsh_succ (hp : Pre P L m) (hw : 4 ≤ warpOf L x ∧ warpOf L x < 8) {e : Event} {s' : Wg1.Site}
    {a r : Value} {ok : Bool} (hk : e.kind = .shfl .idx a 0 31 r ok) (hr : r = w32 (warpW L x))
    (hs : Wg1.succ .hsh e = some (some s')) :
    (warpOf L x = 4 → s' = .mma) ∧ (warpOf L x = 5 → s' = .tma) ∧
      (warpOf L x = 6 → s' = .idle) ∧ (warpOf L x = 7 → s' = .index) := by
  subst hr
  have hlt : warpOf L x < 2 ^ 32 := by have := warpOf_lt (g := x) hp; omega
  have e7 : scmpi .eq .b (warpW L x) 7 = decide (warpOf L x = 7) :=
    scmpi_eq_b_W hlt (by decide) (by decide)
  have e5 : scmpi .eq .b (warpW L x) 5 = decide (warpOf L x = 5) :=
    scmpi_eq_b_W hlt (by decide) (by decide)
  have e4 : scmpi .ne .b (warpW L x) 4 = decide (warpOf L x ≠ 4) :=
    scmpi_ne_b_W hlt (by decide) (by decide)
  simp only [Wg1.succ, hk, Wg1.dispatch, e7, e5, e4, decide_eq_true_eq] at hs
  split_ifs at hs with h7 h5 h4' <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> first | rfl | omega

theorem gate_mma (h : warpOf L x = 4) :
    selectRole (wg1Enter P L x) (subSel P L x) Wg1.Site.mma = some (.inl .mma) := by
  simp [selectRole, wg1Enter, Wg1.exitOf, subSel, subOk, h]

theorem gate_tma (h : warpOf L x = 5) :
    selectRole (wg1Enter P L x) (subSel P L x) Wg1.Site.tma = some (.inl .tma) := by
  simp [selectRole, wg1Enter, Wg1.exitOf, subSel, subOk, h]

theorem gate_index (h : warpOf L x = 7) :
    selectRole (wg1Enter P L x) (subSel P L x) Wg1.Site.index = some (.inl .index) := by
  simp [selectRole, wg1Enter, Wg1.exitOf, subSel, subOk, h]

theorem gate_idle (h : 4 ≤ warpOf L x ∧ warpOf L x < 7) :
    selectRole (wg1Enter P L x) (subSel P L x) Wg1.Site.idle = some (.inl .idle) := by
  simp [selectRole, wg1Enter, Wg1.exitOf, subSel, subOk, h.1, h.2]

/-- **The head's `setmaxnreg` leads to its shuffle.** -/
theorem smr_next {n : Cls → Nat} {e : Event} {σ' : (thread P L x).D}
    (hn : (thread P L x).next (.inr ⟨.inl .wg1, .inl .smr⟩, n) e = some (some σ')) :
    σ' = (.inr ⟨.inl .wg1, .inl .hsh⟩, V5.SiteMachine.bump cls n e) := by
  rw [next_head] at hn
  simp only [Wg1.succ, Option.map_some, Option.some.injEq] at hn
  rw [← hn]
  have hg : selectRole (wg1Enter P L x) (subSel P L x) Wg1.Site.hsh = none :=
    selectRole_none.mpr rfl
  simp only [V5.SiteMachine.enter, hg]

/-- **The head's shuffle leads to the first state of the lane's warp's sub-role.** -/
theorem hsh_next (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} (hub : NoUbBefore X x (k + 1)) (hx : x < L.threads)
    (hw : 4 ≤ warpOf L x ∧ warpOf L x < 8) {n : Cls → Nat} {e : Event}
    {σ' : (thread P L x).D} (he : X.get (x, k) = some e)
    (hσ : threadStateAt P L X x k = some (some (.inr ⟨.inl .wg1, .inl .hsh⟩, n)))
    (hn : (thread P L x).next (.inr ⟨.inl .wg1, .inl .hsh⟩, n) e = some (some σ')) :
    (warpOf L x = 4 → σ' = (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, (subFrag P L x .mma).init⟩⟩,
      V5.SiteMachine.bump cls n e)) ∧
    (warpOf L x = 5 → σ' = (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, (subFrag P L x .tma).init⟩⟩,
      V5.SiteMachine.bump cls n e)) ∧
    (warpOf L x = 6 → σ' = (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, (subFrag P L x .idle).init⟩⟩,
      V5.SiteMachine.bump cls n e)) ∧
    (warpOf L x = 7 → σ' = (.inr ⟨.inl .wg1, .inr ⟨.inl .index, (subFrag P L x .index).init⟩⟩,
      V5.SiteMachine.bump cls n e)) := by
  have hne : ∀ f, e.kind ≠ .ub f := hub.ne (Nat.lt_succ_self k) he
  obtain ⟨σ0, hσ0, -, -, hev⟩ := ev_state hp hX hFw he hne
  rw [hσ] at hσ0
  obtain rfl := Option.some.inj (Option.some.inj hσ0)
  have hJ := (follow_iff.mp hFw x hx k).2 _ hσ
  obtain ⟨-, hJ1, -, -⟩ := hJ
  change Wg1.HRef L x .hsh (n .shfl) at hJ1
  obtain ⟨hsh, hwg⟩ := hJ1
  have hev' : Wg1.Ev L x .hsh e := hev
  obtain ⟨r, ok, hk⟩ := hev'
  have hc : VFrame.cnt X Execution.isShfl x k = 2 := by
    rw [← hsh]
    exact (state_count hσ .shfl).symm
  have hr : r = w32 (warpW L x) := by
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    exact head_recv_follow hp hX hFw he hc hwg
  rw [next_head] at hn
  rcases hsu : Wg1.succ .hsh e with _ | _ | s'
  · rw [hsu] at hn; cases hn
  · rw [hsu] at hn; cases hn
  · rw [hsu] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    obtain ⟨h4, h5, h6, h7⟩ := hsh_succ hp hw hk hr hsu
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain rfl := h4 h
      rw [← hn, enterTable_some (gate_mma h)]
    · obtain rfl := h5 h
      rw [← hn, enterTable_some (gate_tma h)]
    · obtain rfl := h6 h
      rw [← hn, enterTable_some (gate_idle ⟨by omega, by omega⟩)]
    · obtain rfl := h7 h
      rw [← hn, enterTable_some (gate_index h)]

/-- **A lane of warpgroup 1 at the head's shuffle has made its register request.** -/
theorem hsh_req (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) {n : Cls → Nat}
    (hσ : threadStateAt P L X x (X.tr x).length =
      some (some (.inr ⟨.inl .wg1, .inl .hsh⟩, n))) :
    ∃ j pc inc n' i, X.get (x, j) = some ⟨pc, .setMaxReg inc n' i⟩ := by
  have hlr := low_or_req hp hX hFw hub hx (X.tr x).length le_rfl _ hσ
  have hm : measure P L x (.inr ⟨.inl .wg1, .inl .hsh⟩, n) = fragBase + 1 := rfl
  rw [hm, List.take_length] at hlr
  have hpos : 0 < (X.tr x).countP SetMaxNReg.isRequest := by
    rcases hlr with h | h
    · omega
    · exact h
  obtain ⟨a, ha, hra⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨pc, kd⟩ := a
  cases kd <;> simp [SetMaxNReg.isRequest] at hra
  rename_i inc n' i
  exact ⟨j, pc, inc, n', i, hj⟩

/-- **A state of a lane of warps 4 to 7** is a startup state before its hand-over, a state of the
head before its shuffle's dispatch (never at an exit), or a state of a sub-role its warp selects. -/
theorem wg1_cls (hFw : Follow P L X) (hx : x < L.threads)
    (hw : 4 ≤ warpOf L x ∧ warpOf L x < 8) {k : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ)) :
    (∃ d n, σ = (.inl d, n) ∧ Startup.RefW L x d (n .shfl) ∧ Startup.exitOf d = none) ∨
    (∃ s n, σ = (.inr ⟨.inl .wg1, .inl s⟩, n) ∧ (s = .smr ∨ s = .hsh)) ∨
      ∃ i d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl i, d⟩⟩, n) ∧ subOk L x i = true := by
  have hJ := (follow_iff.mp hFw x hx k).2 σ hσ
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨e | r, d⟩
  · obtain ⟨-, hW, -⟩ := hJ
    exact .inl ⟨d, n, rfl, hW, by simpa [startupEnter] using glue_gate hσ⟩
  · cases e with
    | wg0 | dequant =>
      obtain ⟨-, -, -, h⟩ := hJ
      simp only [Entry.wg, wgOf, tidOf] at h
      simp only [warpOf, tidOf] at hw
      omega
    | wg1 =>
      obtain ⟨-, hJ1, -, -⟩ := hJ
      rcases d with s | ⟨i | r, d⟩
      · refine .inr (.inl ⟨s, n, rfl, ?_⟩)
        have hne := head_noExit hσ rfl
        cases s
        · exact .inl rfl
        · exact .inr rfl
        all_goals simp [Wg1.exitOf] at hne
      · refine .inr (.inr ⟨i, d, n, rfl, ?_⟩)
        cases i
        · exact hJ1.2.1
        · exact hJ1.2.1
        · exact hJ1.2.1
        · exact hJ1.2
      · exact hJ1.elim
  · exact hJ.elim

theorem ncW_head (hw : 4 ≤ warpOf L x ∧ warpOf L x < 8) :
    ncW (warpOf L x) 1842 = 2 ∧ ncW (warpOf L x) 1843 = 2 := by
  obtain ⟨h1, h2⟩ := hw
  generalize warpOf L x = w at h1 h2 ⊢
  interval_cases w <;> decide

theorem SiteFacts.backEnter_none {P : SiteFacts kernel Assumptions.all L x} {ι : Type}
    {R : ι → SiteFacts kernel Assumptions.all L x} {exit : P.D → Option ι}
    {back : (i : ι) → (R i).D → Option P.D} {i : ι} {d : (R i).D} (h : back i d = none) :
    backEnterTable P R exit back i d = .inr ⟨i, d⟩ := by
  unfold backEnterTable V5.SiteMachine.backEnter
  simp only [h]

theorem SiteFacts.backEnter_some {P : SiteFacts kernel Assumptions.all L x} {ι : Type}
    {R : ι → SiteFacts kernel Assumptions.all L x} {exit : P.D → Option ι}
    {back : (i : ι) → (R i).D → Option P.D} {i : ι} {d : (R i).D} {p : P.D}
    (h : back i d = some p) : backEnterTable P R exit back i d = enterTable P R exit p := by
  unfold backEnterTable V5.SiteMachine.backEnter
  simp only [h]

theorem ncT_headS (hw : 4 ≤ warpOf L x ∧ warpOf L x < 8) {s : Wg1.Site} (hs : s = .smr ∨ s = .hsh)
    (n : Cls → Nat) : ncT P L x (.inr ⟨.inl .wg1, .inl s⟩, n) = 2 := by
  obtain ⟨h1, h2⟩ := ncW_head hw
  unfold ncT
  rcases hs with rfl | rfl
  · exact h1
  · exact h2

theorem pc_hsh (n : Cls → Nat) :
    (thread P L x).pc (.inr ⟨.inl .wg1, .inl .hsh⟩, n) = 1843 := rfl

theorem pc_smr (n : Cls → Nat) :
    (thread P L x).pc (.inr ⟨.inl .wg1, .inl .smr⟩, n) = 1842 := rfl

/-- The state of the idle code. -/
abbrev idleS (P : Params) (L : Launch) (x : Nat) (d : IdleSite) (n : Cls → Nat) :
    (thread P L x).D := (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, d⟩⟩, n)

/-- **A step of the idle code stays in it.** -/
theorem idleD_next {d : IdleSite} {n : Cls → Nat} {e : Event} {σ' : (thread P L x).D}
    (hn : (thread P L x).next (idleS P L x d n) e = some (some σ')) :
    ∃ d', σ' = idleS P L x d' (V5.SiteMachine.bump cls n e) := by
  rw [next_sub] at hn
  rcases hq : (subFrag P L x .idle).next d e with _ | _ | d'
  · rw [hq] at hn; cases hn
  · rw [hq] at hn; cases hn
  · rw [hq] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    subst hn
    refine ⟨d', ?_⟩
    rw [SiteFacts.backEnter_none (by show subBack P L x .idle d' = none; rfl)]

/-- **After a blocking event of the idle code** the machine runs on, in the idle code (its only
blocking event is the barrier). -/
theorem idleD_last {d : IdleSite} {n : Cls → Nat} {e : Event} (hev : Wg1.IEv d e)
    (hb : ¬ V5.Progress.Unblocking e.kind) :
    (thread P L x).next (idleS P L x d n) e ≠ none ∧ ∀ σ', (thread P L x).next (idleS P L x d n) e
      = some (some σ') → ∃ d', σ' = idleS P L x d' (V5.SiteMachine.bump cls n e) := by
  cases d with
  | ldA => exfalso; rcases hev with ⟨a, bs, hk⟩ | ⟨f, hk⟩ <;> rw [hk] at hb <;>
      simp [V5.Progress.Unblocking] at hb
  | ldB => exfalso; rcases hev with ⟨a, bs, hk⟩ | ⟨f, hk⟩ <;> rw [hk] at hb <;>
      simp [V5.Progress.Unblocking] at hb
  | ret => exfalso; rw [hev] at hb; simp [V5.Progress.Unblocking] at hb
  | bar =>
    have hs : (subFrag P L x .idle).next .bar e = some (some .ret) := rfl
    exact ⟨by rw [next_sub, hs]; simp, fun σ' hn => idleD_next hn⟩

/-- **After a blocking event of the idle code** the lane's pc is still in it. -/
theorem idleD_blocking (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) {k : Nat} {d : IdleSite} {n : Cls → Nat} {e : Event}
    (he : X.get (x, k) = some e)
    (hσ : threadStateAt P L X x k = some (some (idleS P L x d n)))
    (hb : ¬ V5.Progress.Unblocking e.kind) :
    (thread P L x).next (idleS P L x d n) e ≠ none ∧ ∀ σ', (thread P L x).next (idleS P L x d n) e
      = some (some σ') → 2596 ≤ (thread P L x).pc σ' := by
  have hne : ∀ f, e.kind ≠ .ub f := fun f hf => hub ⟨(x, k), e.pc, f, by
    rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf]⟩
  obtain ⟨σ0, hσ0, -, -, hev⟩ := ev_state hp hX hFw he hne
  rw [hσ] at hσ0
  obtain rfl := Option.some.inj (Option.some.inj hσ0)
  obtain ⟨h1, h2⟩ := idleD_last (P := P) (L := L) (x := x) (n := n) (show Wg1.IEv d e from hev) hb
  refine ⟨h1, fun σ' hn => ?_⟩
  obtain ⟨d', rfl⟩ := h2 σ' hn
  exact idle_pc_ge d'

/-- **After a blocking event of the head** (its `setmaxnreg`; the shuffle does not block) the
lane is at the head's shuffle, at which every lane of its warp that is at a collective of the
same count has made its register request (`hreq`, the class's classification). -/
theorem head_last (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hw : 4 ≤ warpOf L x ∧ warpOf L x < 8) {k : Nat}
    {s : Wg1.Site} {n : Cls → Nat} {e : Event} (A : Nat → Prop) (he : X.get (x, k) = some e)
    (hs : s = .smr ∨ s = .hsh)
    (hσ : threadStateAt P L X x k = some (some (.inr ⟨.inl .wg1, .inl s⟩, n)))
    (hb : ¬ V5.Progress.Unblocking e.kind)
    (hreq : ∀ y σy, A y → threadStateAt P L X y (X.tr y).length = some (some σy) →
      CollAt P L y σy → ncT P L y σy = 2 →
        ∃ j pc inc n i, X.get (y, j) = some ⟨pc, .setMaxReg inc n i⟩) :
    (thread P L x).next (.inr ⟨.inl .wg1, .inl s⟩, n) e ≠ none ∧
      ∀ σ', (thread P L x).next (.inr ⟨.inl .wg1, .inl s⟩, n) e = some (some σ') →
        ¬ CollAt P L x σ' ∨ ((∃ inc n i, e.kind = .setMaxReg inc n i) ∧
          ∀ y σy, A y → SameWarp L y x →
            threadStateAt P L X y (X.tr y).length = some (some σy) → CollAt P L y σy →
            ncT P L y σy = ncT P L x σ' → ∃ j pc inc n i,
              X.get (y, j) = some ⟨pc, .setMaxReg inc n i⟩) := by
  have hne : ∀ f, e.kind ≠ .ub f := fun f hf => hub ⟨(x, k), e.pc, f, by
    rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf]⟩
  obtain ⟨σ0, hσ0, -, -, hev⟩ := ev_state hp hX hFw he hne
  rw [hσ] at hσ0
  obtain rfl := Option.some.inj (Option.some.inj hσ0)
  rcases hs with rfl | rfl
  · have hev' : Wg1.Ev L x .smr e := hev
    obtain ⟨inst, hk⟩ := hev'
    refine ⟨by rw [next_head]; simp [Wg1.succ], fun σ' hn => .inr ⟨⟨_, _, _, hk⟩, ?_⟩⟩
    rw [smr_next hn]
    intro y σy hy _ hσy hcy hny
    rw [ncT_headS hw (.inr rfl)] at hny
    exact hreq y σy hy hσy hcy hny
  · have hev' : Wg1.Ev L x .hsh e := hev
    obtain ⟨r, ok, hk⟩ := hev'
    rw [hk] at hb
    simp [V5.Progress.Unblocking] at hb

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end
