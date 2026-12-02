-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbOut
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.Kinds
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.LocalRules
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.StepAll
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbMem
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.ProbabilityWindow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.StepLd2
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MiscA

section

-- domain: consistent
public section

/-! # The event fired from a state of warpgroup 0's data machine is no fault

`w0_nonub`: from a state of the data machine whose control words are well formed (`W0State`:
the ring slot words are slots, the pointers a site loads through are set) and whose payload
registers hold values of the width the stores need (`PayAll`), the event of the site's template
is no fault. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

/-- The control words of a state that its site reads as slots and pointers. -/
structure W0State (P : Params) (d : Control.D) : Prop where
  ringV : (d.site = .wv ∨ d.site = .arrV ∨ d.site = .vm) → ∃ v < 4, d.vs = W v
  ringS : (d.site = .wq ∨ d.site = .arrS ∨ d.site = .wsv) → ∃ b < 2, d.sl = W b
  ptr : PtrOk P d

/-- The payload registers of the instruction a store, a vote or a Tensor Memory store fires. -/
@[expose]
def PayAll (t : TState) (ins : Instr) : Prop := PayMem t ins ∧ PayTc t ins ∧ PayVote t ins

/-- The control state's concrete state of a data state's. -/
theorem w0_ctl_atD {d : D} {t : TState} (hat : (sites P L g w).AtD d t) :
    (Control.sites P L g w).AtD d.c t := by
  obtain ⟨hpc, hsub, hacc, hf, hF⟩ := hat
  exact ⟨hpc, hsub, hacc, hf, ((holds_append _ _ _).mp hF).1⟩

/-- **The event fired from a state of the data machine is no fault.** -/
theorem w0_nonub (hp : Pre P L m) (hg : g < L.threads ∧ g / L.block < L.grid)
    (ht : tidOf L g < 128) (hw : w = warpW L g) (d : D) (hs : W0State P d.c) {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hat : (sites P L g w).AtD d t)
    (hi : (sites P L g w).inv d) (hc : kernel.code[(sites P L g w).pc d]? = some ins)
    (hf : Fires ((sites P L g w).pc d) (eventTmpl Assumptions.all L g t ins.op) e o)
    (hpay : PayAll t ins) : ∀ f, e.kind ≠ .ub f := by
  have hC := w0_ctl_atD hat
  obtain ⟨hMem, hTc, hVote⟩ := hpay
  cases hsite : d.c.site with
  | smr => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | bwait => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | bar0 => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | bar2 => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | ebar0 => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | ebar1 => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | bar1 => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | ebar => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | tcfa => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | rsf => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | efa => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | tcfb => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | rsfb => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | fpx => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | sldw => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | commit => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | exit => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | obar c => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | ofpx c => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | rldw c => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | oldw c => exact noUbAt_pure hp d.c (by simp [hsite, Site.pure]) hC hi hc hf
  | sink => exact noUbAt_nc hp d.c hs.ptr (by simp [hsite]) hC hi hc hf
  | lenA => exact noUbAt_nc hp d.c hs.ptr (by simp [hsite]) hC hi hc hf
  | lenB => exact noUbAt_nc hp d.c hs.ptr (by simp [hsite]) hC hi hc hf
  | arrL => exact noUbAt_arrL hp d.c hsite hC hi hc hf
  | wv => exact noUbAt_ringV hp d.c (by simp [hsite]) (hs.ringV (by simp [hsite])) hC hi hc hf
  | arrV => exact noUbAt_ringV hp d.c (by simp [hsite]) (hs.ringV (by simp [hsite])) hC hi hc hf
  | wq => exact noUbAt_ringS hp d.c (by simp [hsite]) (hs.ringS (by simp [hsite])) hC hi hc hf
  | arrS => exact noUbAt_ringS hp d.c (by simp [hsite]) (hs.ringS (by simp [hsite])) hC hi hc hf
  | wsv => exact noUbAt_ringS hp d.c (by simp [hsite]) (hs.ringS (by simp [hsite])) hC hi hc hf
  | sld a k => exact noUbAt_tcld hp d.c (.inl ⟨a, k, hsite⟩) hC hi hc hf
  | rld c => exact noUbAt_tcld hp d.c (.inr (.inl ⟨c, hsite⟩)) hC hi hc hf
  | old c => exact noUbAt_tcld hp d.c (.inr (.inr ⟨c, hsite⟩)) hC hi hc hf
  | rstw c => exact noUbAt_rstw hp d.c ⟨c, hsite⟩ hC hi hc hf
  | vm => exact noUbAt_vm hp d.c hsite hw ht (hs.ringV (by simp [hsite])) hC hi hc hf
  | pld k => exact noUbAt_pld hp d.c ⟨k, hsite⟩ hw ht hC hi hc hf
  | mld => exact noUbAt_row hp d.c (.inl hsite) hw ht hC hi hc hf
  | eld => exact noUbAt_row hp d.c (.inr hsite) hw ht hC hi hc hf
  | pst k => exact noUbAt_pst hp d.c ⟨k, hsite⟩ hw ht hC hi hc hf hMem
  | mst => exact noUbAt_mst hp d.c (.inl hsite) hw ht hC hi hc hf hMem
  | est => exact noUbAt_mst hp d.c (.inr hsite) hw ht hC hi hc hf hMem
  | ost k => exact noUbAt_ost hp d.c ⟨k, hsite⟩ hw ht hC hi hc hf hMem
  | lse => exact noUbAt_lse hp d.c hsite hC hi hc hf hMem
  | ost2 c k => exact noUbAt_ost2 hp hg d.c ⟨c, k, hsite⟩ ht hC hi hc hf hMem
  | rst c => exact noUbAt_rst hp d.c ⟨c, hsite⟩ hC hi hc hf hTc
  | vote => exact noUbAt_vote hp d.c hsite hC hi hc hf hVote
  | oel c => exact noUbAt_oel d.c ⟨c, hsite⟩ hC hi hc hf
  | otma c => exact noUbAt_otma hp d.c ⟨c, hsite⟩ hw ht hC hi hc hf
  | dealloc => exact noUbAt_dealloc hp d.c hsite hC hi hc hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The control words of a state of warpgroup 0 at its ring and pointer sites

`w0State_of_ref`: the reference invariant of a state (`RefCore`: the ring words are those of the
block it is in) and the launch facts (`LaunchOk`) give the slot words and the length pointers
`w0_nonub` needs (`W0State`), with the sink pointer a hypothesis (only the step from the
`setmaxnreg` reaches the sink load, and only when the pointer is set: `afterSmr_sink`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem w0State_of_ref {d : Control.D} {n : Cnt → Nat} (hc : RefCore L g d n)
    (hL : LaunchOk P L g d) (hsink : d.site = .sink → eqz64 (pw8 (P.sinkBase.getD 0)) = false) :
    W0State P d := by
  refine ⟨fun hs => ?_, fun hs => ?_, hsink, fun h => hL.1 h, fun h => hL.2.1 h⟩
  · have hr : d.site.reg = .loop := by rcases hs with h | h | h <;> simp [h, Site.reg]
    unfold RefCore RefAt at hc
    rw [hr] at hc
    obtain ⟨r, ⟨-, -, -, -, -, hv, -⟩, -⟩ := hc
    exact ⟨r % 4, Nat.mod_lt _ (by norm_num), hv⟩
  · rcases hs with hs | hs | hs
    · have hr : d.site.reg = .loop := by simp [hs, Site.reg]
      unfold RefCore RefAt at hc
      rw [hr] at hc
      obtain ⟨r, ⟨-, -, -, -, -, -, -, hv, -⟩, -⟩ := hc
      exact ⟨r % 2, Nat.mod_lt _ (by norm_num), hv⟩
    · have hr : d.site.reg = .loop := by simp [hs, Site.reg]
      unfold RefCore RefAt at hc
      rw [hr] at hc
      obtain ⟨r, ⟨-, -, -, -, -, -, -, hv, -⟩, -⟩ := hc
      exact ⟨r % 2, Nat.mod_lt _ (by norm_num), hv⟩
    · have hr : d.site.reg = .epi := by simp [hs, Site.reg]
      unfold RefCore RefAt at hc
      rw [hr] at hc
      obtain ⟨⟨hv, -⟩, -⟩ := hc
      exact ⟨_, Nat.mod_lt _ (by norm_num), hv⟩

theorem afterSmr_sink {d : Control.D} (h : (Control.afterSmr P L g w d).site = .sink) :
    eqz64 (pw8 (P.sinkBase.getD 0)) = false := by
  unfold Control.afterSmr at h
  by_cases hc : (eqz64 (pw8 (P.sinkBase.getD 0)) || scmp .ge .s (Control.r10W L g) (pw 64)) = true
  · simp only [hc, ↓reduceIte] at h
    unfold Control.afterSink Control.finish Control.afterA at h
    split_ifs at h
  · simp only [Bool.or_eq_true, not_or] at hc
    simpa using hc.1

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # What a state of the chain has loaded

`LdOk d`: the words the data machine's block holds at a site of the chain are loaded (differ from
their defaults) as far as the site has gone: the two score halves from the `sldw`, the mask word
after the validity read, each peer pair after its second element, the exchange word after the
exchange load, the accumulator words after the chunk's load, the row-sum word after the
epilogue's read (`LdOk` of the sites, `ldOk_step`). The step needs the typing of the event's word
(`W0EvPayload`) and its kind. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof

noncomputable section

theorem rec_lo (c : Control.D) (ev : Event) (b : Blk) :
    (record c ev b).lo = b.lo ∨ ∃ x vals sh, ev.kind = .tc (.ld x vals sh) ∧
      (record c ev b).lo = vals ∧ (c.site = .sld false 1 ∨ c.site = .sld true 0) := by
  unfold record
  split <;> first
    | (rename_i a k x vals sh hs hk
       by_cases h : sldLo a k = true
       · right
         refine ⟨x, vals, sh, hk, by simp [h], ?_⟩
         rw [hs]
         revert h
         cases a <;> fin_cases k <;> simp [sldLo]
       · left; simp [h])
    | (left; rfl)
    | (left; split <;> rfl)

theorem rec_hi (c : Control.D) (ev : Event) (b : Blk) :
    (record c ev b).hi = b.hi ∨ ∃ x vals sh, ev.kind = .tc (.ld x vals sh) ∧
      (record c ev b).hi = vals ∧ (c.site = .sld false 0 ∨ c.site = .sld true 1) := by
  unfold record
  split <;> first
    | (rename_i a k x vals sh hs hk
       by_cases h : sldLo a k = true
       · left; simp [h]
       · right
         refine ⟨x, vals, sh, hk, by simp [h], ?_⟩
         rw [hs]
         revert h
         cases a <;> fin_cases k <;> simp [sldLo])
    | (left; rfl)
    | (left; split <;> rfl)

theorem rec_mw (c : Control.D) (ev : Event) (b : Blk) :
    (record c ev b).mw = b.mw ∨ ∃ x bs, ev.kind = .rd x bs ∧
      (record c ev b).mw = loadVal bs ∧ c.site = .vm := by
  unfold record
  split <;> first
    | (right; rename_i x bs hs hk; exact ⟨x, bs, hk, rfl, hs⟩)
    | (left; rfl)
    | (left; split <;> rfl)

theorem rec_pm (c : Control.D) (ev : Event) (b : Blk) :
    (record c ev b).pm = b.pm ∨ ∃ x bs, ev.kind = .rd x bs ∧
      (record c ev b).pm = loadVal bs ∧ c.site = .mld := by
  unfold record
  split <;> first
    | (right; rename_i x bs hs hk; exact ⟨x, bs, hk, rfl, hs⟩)
    | (left; rfl)
    | (left; split <;> rfl)

theorem rec_pe (c : Control.D) (ev : Event) (b : Blk) :
    (record c ev b).pe = b.pe ∨ ∃ x bs, ev.kind = .rd x bs ∧
      (record c ev b).pe = loadVal bs ∧ c.site = .eld := by
  unfold record
  split <;> first
    | (right; rename_i x bs hs hk; exact ⟨x, bs, hk, rfl, hs⟩)
    | (left; rfl)
    | (left; split <;> rfl)

theorem rec_o (c : Control.D) (ev : Event) (b : Blk) :
    (record c ev b).o = b.o ∨ ∃ x vals sh, ev.kind = .tc (.ld x vals sh) ∧
      (record c ev b).o = vals ∧ ((∃ k, c.site = .rld k) ∨ ∃ k, c.site = .old k) := by
  unfold record
  split <;> first
    | (right; rename_i k x vals sh hs hk; exact ⟨x, vals, sh, hk, rfl, Or.inl ⟨k, hs⟩⟩)
    | (right; rename_i k x vals sh hs hk; exact ⟨x, vals, sh, hk, rfl, Or.inr ⟨k, hs⟩⟩)
    | (left; rfl)
    | (left; split <;> rfl)

theorem rec_pw (c : Control.D) (ev : Event) (b : Blk) (j : Nat) :
    (record c ev b).pw j = b.pw j ∨ ∃ k x bs, ev.kind = .rd x bs ∧ c.site = .pld k ∧
      c.el ≠ 0 ∧ k.val = j ∧ (record c ev b).pw j = (c.a0, loadVal bs) := by
  unfold record
  split <;> first
    | (rename_i k x bs hs hk
       by_cases h0 : c.el = 0
       · left; simp [h0]
       · by_cases hj : j = k.val
         · right; exact ⟨k, x, bs, hk, hs, h0, hj.symm, by simp [h0, hj]⟩
         · left; simp [h0, hj])
    | (left; rfl)
    | (left; split <;> rfl)


/-- The pcs from which the accumulator words are loaded. -/
@[expose]
def accPcs : List Nat := [717, 814, 818, 915, 919, 1016, 1020, 1117, 1202, 1362, 1520, 1677,
  1331, 1332, 1333, 1334, 1335, 1336, 1337, 1338, 1491, 1492, 1493, 1494, 1495, 1496, 1497,
  1498, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1806, 1807, 1808, 1809, 1810, 1811,
  1812, 1813]

/-- The sites from which each block field is loaded. -/
@[expose]
def hasLo (s : Site) : Bool := (286 ≤ s.pc && s.pc ≤ 1122) || s == .sld true 1
@[expose]
def hasHi (s : Site) : Bool := (286 ≤ s.pc && s.pc ≤ 1122) || s == .sld false 1
@[expose]
def hasMw (s : Site) : Bool := 289 < s.pc && s.pc ≤ 1122
@[expose]
def hasPw (j : Nat) (s : Site) : Bool := 477 + 5 * j < s.pc && s.pc ≤ 1122
@[expose]
def hasPm (s : Site) : Bool := 572 < s.pc && s.pc ≤ 1122
@[expose]
def hasO (s : Site) : Bool := accPcs.contains s.pc
@[expose]
def hasPe (s : Site) : Bool := 1178 ≤ s.pc && s.pc ≤ 1831

/-- The sites whose event loads a field. -/
@[expose]
def estLo (s : Site) : Bool := s == .sld false 1 || s == .sld true 0
@[expose]
def estHi (s : Site) : Bool := s == .sld false 0 || s == .sld true 1
@[expose]
def estO : Site → Bool | .rld _ => true | .old _ => true | _ => false
@[expose]
def estPw (j : Nat) (s : Site) (el : Nat) : Bool :=
  (match s with | .pld k => k.val == j | _ => false) && el != 0

/-- **The loaded words of a state.** -/
@[expose]
def LdOk (d : D) : Prop :=
  (hasLo d.c.site = true → d.b.lo ≠ []) ∧ (hasHi d.c.site = true → d.b.hi ≠ []) ∧
  (hasMw d.c.site = true → d.b.mw ≠ .pred false) ∧
  (∀ j < 8, hasPw j d.c.site = true → d.b.pw j ≠ (.pred false, .pred false)) ∧
  (hasPm d.c.site = true → d.b.pm ≠ .pred false) ∧
  (hasO d.c.site = true → d.b.o ≠ []) ∧ (hasPe d.c.site = true → d.b.pe ≠ .pred false)

/-- The step of the loaded words along the chain's successors, as one check. -/
@[expose]
def ldChk (s s' : Site) (el : Nat) : Bool :=
  (!hasLo s' || hasLo s || estLo s) && (!hasHi s' || hasHi s || estHi s) &&
  (!hasMw s' || hasMw s || s == .vm) &&
  (List.range 8).all (fun j => !hasPw j s' || hasPw j s || estPw j s el) &&
  (!hasPm s' || hasPm s || s == .mld) && (!hasO s' || hasO s || estO s) &&
  (!hasPe s' || hasPe s || s == .eld)

set_option maxRecDepth 100000 in
theorem ld_tbl0 : ∀ s ∈ allSites, ∀ s' ∈ allSites,
    succOk {site := s, el := 0} {site := s'} = true → ldChk s s' 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ld_tbl1 : ∀ s ∈ allSites, ∀ s' ∈ allSites,
    succOk {site := s, el := 1} {site := s'} = true → ldChk s s' 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ld_tbl4 : ∀ s ∈ allSites, ∀ s' ∈ allSites,
    succOk {site := s, el := 4} {site := s'} = true → ldChk s s' 4 = true := by
  decide +kernel

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The loaded words along a lane's steps

`ldOk_step`: a data step keeps `LdOk`, given the event's kind at its site (`EvK`, no undefined
behaviour) and the typing of its word (`W0EvPayload`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

theorem W0EvPayload.scoreLo {sc : ℝ} {l : List Event} {e : Event} (h : W0EvPayload sc l e) :
    ∀ vals, w0TcVals e = some vals → (e.pc = 280 ∨ e.pc = 283) →
    vals.length = 32 ∧ ∀ c < 32,
      Kernels.FlashMlaSparseDecodeH64.Assumptions.scoreHalf (vals.getD c (.pred false)) := by
  obtain ⟨-, h2, -⟩ := h
  exact h2

namespace Wg0.Data

noncomputable section

theorem rec_lo_est {c : Control.D} {ev : Event} {b : Blk} {x : Nat} {vals sh}
    (hs : estLo c.site = true) (hk : ev.kind = .tc (.ld x vals sh)) :
    (record c ev b).lo = vals := by
  simp only [estLo, Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with hs | hs <;> simp [record, hs, hk, sldLo]

theorem rec_hi_est {c : Control.D} {ev : Event} {b : Blk} {x : Nat} {vals sh}
    (hs : estHi c.site = true) (hk : ev.kind = .tc (.ld x vals sh)) :
    (record c ev b).hi = vals := by
  simp only [estHi, Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with hs | hs <;> simp [record, hs, hk, sldLo]

theorem rec_o_est {c : Control.D} {ev : Event} {b : Blk} {x : Nat} {vals sh}
    (hs : estO c.site = true) (hk : ev.kind = .tc (.ld x vals sh)) :
    (record c ev b).o = vals := by
  revert hs
  cases h : c.site <;> simp [estO, record, h, hk]

theorem rec_mw_est {c : Control.D} {ev : Event} {b : Blk} {x : Acc} {bs}
    (hs : c.site = .vm) (hk : ev.kind = .rd x bs) : (record c ev b).mw = loadVal bs := by
  simp [record, hs, hk]

theorem rec_pm_est {c : Control.D} {ev : Event} {b : Blk} {x : Acc} {bs}
    (hs : c.site = .mld) (hk : ev.kind = .rd x bs) : (record c ev b).pm = loadVal bs := by
  simp [record, hs, hk]

theorem rec_pe_est {c : Control.D} {ev : Event} {b : Blk} {x : Acc} {bs}
    (hs : c.site = .eld) (hk : ev.kind = .rd x bs) : (record c ev b).pe = loadVal bs := by
  simp [record, hs, hk]

theorem rec_pw_est {c : Control.D} {ev : Event} {b : Blk} {x : Acc} {bs} {j : Nat}
    (hs : estPw j c.site c.el = true) (hk : ev.kind = .rd x bs) :
    (record c ev b).pw j = (c.a0, loadVal bs) := by
  revert hs
  cases h : c.site <;> simp [estPw, record, h, hk]
  rename_i k
  intro hj hel
  simp [hel, hj]

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem kind_tc {c : Control.D} {ev : Event} (hK : EvK P L g w c ev) (hub : ∀ f, ev.kind ≠ .ub f)
    (hs : (∃ a k, c.site = .sld a k) ∨ (∃ k, c.site = .rld k) ∨ ∃ k, c.site = .old k) :
    ∃ x vals, ev.kind = .tc (.ld x vals .s32x32b) := by
  unfold EvK at hK
  rcases hs with ⟨a, k, hs⟩ | ⟨k, hs⟩ | ⟨k, hs⟩ <;> rw [hs] at hK <;>
    simp only [TcLdEv] at hK <;> rcases hK with ⟨vals, hk⟩ | ⟨f, hf⟩
  all_goals first | exact ⟨_, vals, hk⟩ | exact absurd hf (hub f)

theorem kind_rd {c : Control.D} {ev : Event} (hK : EvK P L g w c ev) (hub : ∀ f, ev.kind ≠ .ub f)
    (hs : c.site = .vm ∨ (∃ k, c.site = .pld k) ∨ c.site = .mld ∨ c.site = .eld) :
    ∃ x bs, ev.kind = .rd x bs := by
  unfold EvK at hK
  rcases hs with hs | ⟨k, hs⟩ | hs | hs <;> rw [hs] at hK
  · rcases hK with ⟨a, bs, hk, -⟩ | ⟨f, hf⟩
    · exact ⟨a, bs, hk⟩
    · exact absurd hf (hub f)
  · obtain ⟨-, hK⟩ := hK
    rcases hK with ⟨a, bs, hk, -⟩ | ⟨f, hf⟩
    · exact ⟨a, bs, hk⟩
    · exact absurd hf (hub f)
  all_goals
    rcases hK with ⟨a, bs, hk, -⟩ | ⟨f, hf⟩
    · exact ⟨a, bs, hk⟩
    · exact absurd hf (hub f)

theorem peer_ne {v : Value} (h : W0Fin (splitValue 64 v).2) : v ≠ .pred false := by
  intro hv
  subst hv
  obtain ⟨x, hx⟩ := h
  simp only [splitValue, valFloat] at hx
  rw [bitsAsFloat_eq (by intro f h; cases h)] at hx
  simp [Value.bitPattern] at hx

theorem clean_ne {v : Value} (h : V5.Core.Clean v) : v ≠ .pred false := by
  intro h0
  rw [h0] at h
  exact absurd h.1 (by simp [Value.bytes])

theorem tc_ne {c : Control.D} {ev : Event} {sc : ℝ} {l : List Event} {x : Nat}
    {vals : List Value} {sh : TcShape} (hpay : W0EvPayload sc l ev) (hpc : ev.pc = c.site.pc)
    (hs : (∃ a k, c.site = .sld a k) ∨ (∃ k, c.site = .rld k) ∨ ∃ k, c.site = .old k)
    (hk : ev.kind = .tc (.ld x vals sh)) : vals ≠ [] := by
  have hv : w0TcVals ev = some vals := by simp [w0TcVals, hk]
  have hl : vals.length ≠ 0 → vals ≠ [] := fun h h0 => h (by simp [h0])
  rcases hs with ⟨a, k, hs⟩ | ⟨k, hs⟩ | ⟨k, hs⟩
  · rw [hs] at hpc
    have : ev.pc = 278 ∨ ev.pc = 280 ∨ ev.pc = 283 ∨ ev.pc = 285 := by
      cases a <;> fin_cases k <;> simp [Site.pc] at hpc <;> omega
    rcases this with h | h | h | h
    · exact hl (by have := (hpay.scoreHi vals hv (Or.inl h)).1; omega)
    · exact hl (by have := (hpay.scoreLo vals hv (Or.inl h)).1; omega)
    · exact hl (by have := (hpay.scoreLo vals hv (Or.inr h)).1; omega)
    · exact hl (by have := (hpay.scoreHi vals hv (Or.inr h)).1; omega)
  all_goals
    rw [hs] at hpc
    have hm : ev.pc ∈ w0OPcs := by
      fin_cases k <;> simp [Site.pc, w0OPcs] at hpc ⊢ <;> omega
    exact hl (by have := (hpay.acc vals hv hm).1; omega)

theorem rd_ne {c : Control.D} {ev : Event} {sc : ℝ} {l : List Event} {x : Acc}
    {bs : List (Option Byte)} (hpay : W0EvPayload sc l ev) (hpc : ev.pc = c.site.pc)
    (hk : ev.kind = .rd x bs)
    (hs : c.site = .vm ∨ (∃ k, c.site = .pld k) ∨ c.site = .mld ∨ c.site = .eld) :
    loadVal bs ≠ .pred false := by
  rcases hs with hs | ⟨k, hs⟩ | hs | hs
  · rw [hs] at hpc
    obtain ⟨n, -, hr⟩ := hpay.mask x bs hk (by simpa [Site.pc] using hpc)
    simp [loadVal, hr, Except.toOption]
  · rw [hs] at hpc
    obtain ⟨v, hr, -, h2⟩ := hpay.peer x bs hk ⟨k.val, k.isLt, by simpa [Site.pc] using hpc⟩
    simpa [loadVal, hr, Except.toOption] using peer_ne h2
  · rw [hs] at hpc
    obtain ⟨v, hr, hc, -⟩ := hpay.peerMax x bs hk (by simpa [Site.pc] using hpc)
    simpa [loadVal, hr, Except.toOption] using clean_ne hc
  · rw [hs] at hpc
    obtain ⟨v, p, hr, -, hrd, -⟩ := hpay.rowSum x bs hk (by simpa [Site.pc] using hpc)
    simpa [loadVal, hr, Except.toOption] using clean_ne hrd.1

private theorem succOk_norm' (c c' : Control.D) :
    succOk c c' = succOk {site := c.site, el := if c.el = 0 then 0 else if c.el + 1 < 4 then 1
      else 4} {site := c'.site} := by
  unfold succOk
  cases c.site <;> simp only [] <;> (split_ifs <;> simp_all)

private theorem ld_chk {c c' : Control.D} (h : succOk c c' = true) :
    ldChk c.site c'.site (if c.el = 0 then 0 else if c.el + 1 < 4 then 1 else 4) = true := by
  rw [succOk_norm'] at h
  split_ifs at h ⊢
  · exact ld_tbl0 _ (Wg0.mem_allSites _) _ (Wg0.mem_allSites _) h
  · exact ld_tbl1 _ (Wg0.mem_allSites _) _ (Wg0.mem_allSites _) h
  · exact ld_tbl4 _ (Wg0.mem_allSites _) _ (Wg0.mem_allSites _) h

set_option maxRecDepth 100000 in
private theorem has_inner : ∀ s ∈ allSites, (hasLo s || hasHi s || hasMw s || hasPm s || hasO s ||
    hasPe s || (List.range 8).any (fun j => hasPw j s)) = true → innerSite s = true := by
  decide +kernel

private theorem estPw_norm {j : Nat} {s : Site} {el : Nat}
    (h : estPw j s (if el = 0 then 0 else if el + 1 < 4 then 1 else 4) = true) :
    estPw j s el = true := by
  unfold estPw at h ⊢
  split_ifs at h <;> simp_all

private theorem ldChk_fields {s s' : Site} {el : Nat} (h : ldChk s s' el = true) :
    (hasLo s' = true → hasLo s = true ∨ estLo s = true) ∧
    (hasHi s' = true → hasHi s = true ∨ estHi s = true) ∧
    (hasMw s' = true → hasMw s = true ∨ s = .vm) ∧
    (∀ j ∈ List.range 8, hasPw j s' = true → hasPw j s = true ∨ estPw j s el = true) ∧
    (hasPm s' = true → hasPm s = true ∨ s = .mld) ∧
    (hasO s' = true → hasO s = true ∨ estO s = true) ∧
    (hasPe s' = true → hasPe s = true ∨ s = .eld) := by
  have conv : ∀ a b c : Bool, ((!a || b || c) = true) → a = true → b = true ∨ c = true := by
    decide
  simp only [ldChk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨conv _ _ _ h1, conv _ _ _ h2, fun hh => ?_, fun j hj hh => conv _ _ _ (h4 j hj) hh,
    fun hh => ?_, conv _ _ _ h6, fun hh => ?_⟩
  · rcases conv _ _ _ h3 hh with h | h
    · exact Or.inl h
    · exact Or.inr (beq_iff_eq.mp h)
  · rcases conv _ _ _ h5 hh with h | h
    · exact Or.inl h
    · exact Or.inr (beq_iff_eq.mp h)
  · rcases conv _ _ _ h7 hh with h | h
    · exact Or.inl h
    · exact Or.inr (beq_iff_eq.mp h)

private theorem hasPw_start : ∀ j ∈ List.range 8,
    hasPw j .bar0 = false ∧ hasPw j .ebar0 = false := by decide

section fields
variable {sc : ℝ} {l : List Event} {c : Control.D} {ev : Event} {b : Blk}
  (hpay : W0EvPayload sc l ev) (hpc : ev.pc = c.site.pc)

include hpay hpc

theorem fld_lo (kT : ((∃ a k, c.site = .sld a k) ∨ (∃ k, c.site = .rld k) ∨ ∃ k, c.site = .old k) →
      ∃ x vals, ev.kind = .tc (.ld x vals .s32x32b))
    (hold : hasLo c.site = true → b.lo ≠ []) (hn : hasLo c.site = true ∨ estLo c.site = true) :
    (record c ev b).lo ≠ [] := by
  by_cases he : estLo c.site = true
  · have hs : ∃ a k, c.site = .sld a k := by
      simp only [estLo, Bool.or_eq_true, beq_iff_eq] at he
      rcases he with h | h
      · exact ⟨false, 1, h⟩
      · exact ⟨true, 0, h⟩
    obtain ⟨x, vals, hk⟩ := kT (Or.inl hs)
    rw [rec_lo_est he hk]
    exact tc_ne hpay hpc (Or.inl hs) hk
  · rcases rec_lo c ev b with h | ⟨x, vals, sh, hk, h2, hs2⟩
    · rw [h]; exact hold (hn.resolve_right he)
    · rw [h2]
      refine tc_ne hpay hpc (Or.inl ?_) hk
      rcases hs2 with h | h
      · exact ⟨false, 1, h⟩
      · exact ⟨true, 0, h⟩

theorem fld_hi (kT : ((∃ a k, c.site = .sld a k) ∨ (∃ k, c.site = .rld k) ∨ ∃ k, c.site = .old k) →
      ∃ x vals, ev.kind = .tc (.ld x vals .s32x32b))
    (hold : hasHi c.site = true → b.hi ≠ []) (hn : hasHi c.site = true ∨ estHi c.site = true) :
    (record c ev b).hi ≠ [] := by
  by_cases he : estHi c.site = true
  · have hs : ∃ a k, c.site = .sld a k := by
      simp only [estHi, Bool.or_eq_true, beq_iff_eq] at he
      rcases he with h | h
      · exact ⟨false, 0, h⟩
      · exact ⟨true, 1, h⟩
    obtain ⟨x, vals, hk⟩ := kT (Or.inl hs)
    rw [rec_hi_est he hk]
    exact tc_ne hpay hpc (Or.inl hs) hk
  · rcases rec_hi c ev b with h | ⟨x, vals, sh, hk, h2, hs2⟩
    · rw [h]; exact hold (hn.resolve_right he)
    · rw [h2]
      refine tc_ne hpay hpc (Or.inl ?_) hk
      rcases hs2 with h | h
      · exact ⟨false, 0, h⟩
      · exact ⟨true, 1, h⟩

theorem fld_o (kT : ((∃ a k, c.site = .sld a k) ∨ (∃ k, c.site = .rld k) ∨ ∃ k, c.site = .old k) →
      ∃ x vals, ev.kind = .tc (.ld x vals .s32x32b))
    (hold : hasO c.site = true → b.o ≠ []) (hn : hasO c.site = true ∨ estO c.site = true) :
    (record c ev b).o ≠ [] := by
  by_cases he : estO c.site = true
  · have hs : (∃ k, c.site = .rld k) ∨ ∃ k, c.site = .old k := by
      revert he
      cases h : c.site <;> simp [estO]
    obtain ⟨x, vals, hk⟩ := kT (Or.inr hs)
    rw [rec_o_est he hk]
    exact tc_ne hpay hpc (Or.inr hs) hk
  · rcases rec_o c ev b with h | ⟨x, vals, sh, hk, h2, hs2⟩
    · rw [h]; exact hold (hn.resolve_right he)
    · rw [h2]
      exact tc_ne hpay hpc (Or.inr hs2) hk

theorem fld_mw (kR : (c.site = .vm ∨ (∃ k, c.site = .pld k) ∨ c.site = .mld ∨ c.site = .eld) →
      ∃ x bs, ev.kind = .rd x bs)
    (hold : hasMw c.site = true → b.mw ≠ .pred false)
    (hn : hasMw c.site = true ∨ c.site = .vm) : (record c ev b).mw ≠ .pred false := by
  by_cases he : c.site = .vm
  · obtain ⟨x, bs, hk⟩ := kR (Or.inl he)
    rw [rec_mw_est he hk]
    exact rd_ne hpay hpc hk (Or.inl he)
  · rcases rec_mw c ev b with h | ⟨x, bs, hk, h2, hs2⟩
    · rw [h]; exact hold (hn.resolve_right he)
    · exact absurd hs2 he

theorem fld_pm (kR : (c.site = .vm ∨ (∃ k, c.site = .pld k) ∨ c.site = .mld ∨ c.site = .eld) →
      ∃ x bs, ev.kind = .rd x bs)
    (hold : hasPm c.site = true → b.pm ≠ .pred false)
    (hn : hasPm c.site = true ∨ c.site = .mld) : (record c ev b).pm ≠ .pred false := by
  by_cases he : c.site = .mld
  · obtain ⟨x, bs, hk⟩ := kR (Or.inr (Or.inr (Or.inl he)))
    rw [rec_pm_est he hk]
    exact rd_ne hpay hpc hk (Or.inr (Or.inr (Or.inl he)))
  · rcases rec_pm c ev b with h | ⟨x, bs, hk, h2, hs2⟩
    · rw [h]; exact hold (hn.resolve_right he)
    · exact absurd hs2 he

theorem fld_pe (kR : (c.site = .vm ∨ (∃ k, c.site = .pld k) ∨ c.site = .mld ∨ c.site = .eld) →
      ∃ x bs, ev.kind = .rd x bs)
    (hold : hasPe c.site = true → b.pe ≠ .pred false)
    (hn : hasPe c.site = true ∨ c.site = .eld) : (record c ev b).pe ≠ .pred false := by
  by_cases he : c.site = .eld
  · obtain ⟨x, bs, hk⟩ := kR (Or.inr (Or.inr (Or.inr he)))
    rw [rec_pe_est he hk]
    exact rd_ne hpay hpc hk (Or.inr (Or.inr (Or.inr he)))
  · rcases rec_pe c ev b with h | ⟨x, bs, hk, h2, hs2⟩
    · rw [h]; exact hold (hn.resolve_right he)
    · exact absurd hs2 he

theorem fld_pw {j : Nat}
    (kR : (c.site = .vm ∨ (∃ k, c.site = .pld k) ∨ c.site = .mld ∨ c.site = .eld) →
      ∃ x bs, ev.kind = .rd x bs)
    (hold : hasPw j c.site = true → b.pw j ≠ (.pred false, .pred false))
    (hn : hasPw j c.site = true ∨ estPw j c.site c.el = true) :
    (record c ev b).pw j ≠ (.pred false, .pred false) := by
  by_cases he : estPw j c.site c.el = true
  · have hs : ∃ k, c.site = .pld k := by
      revert he
      cases h : c.site <;> simp [estPw]
    obtain ⟨x, bs, hk⟩ := kR (Or.inr (Or.inl hs))
    rw [rec_pw_est he hk]
    intro h0
    exact rd_ne hpay hpc hk (Or.inr (Or.inl hs)) (Prod.mk.inj h0).2
  · rcases rec_pw c ev b j with h | ⟨k, x, bs, hk, hs2, hel, hkj, h2⟩
    · rw [h]; exact hold (hn.resolve_right he)
    · rw [h2]
      intro h0
      exact rd_ne hpay hpc hk (Or.inr (Or.inl ⟨k, hs2⟩)) (Prod.mk.inj h0).2

end fields

/-- **A step keeps the loaded words**: the event is at the state's site, of its kind, and its word
is typed. -/
theorem ldOk_step {sc : ℝ} {l : List Event} {d : D} {c' : Control.D} {ev : Event}
    (h : LdOk d) (hsucc : Control.succ P L g w d.c ev = some (some c'))
    (hOk' : OkInv (dataNext L d c' ev)) (hpc : ev.pc = d.c.site.pc)
    (kT : ((∃ a k, d.c.site = .sld a k) ∨ (∃ k, d.c.site = .rld k) ∨ ∃ k, d.c.site = .old k) →
      ∃ x vals, ev.kind = .tc (.ld x vals .s32x32b))
    (kR : (d.c.site = .vm ∨ (∃ k, d.c.site = .pld k) ∨ d.c.site = .mld ∨ d.c.site = .eld) →
      ∃ x bs, ev.kind = .rd x bs) (hpay : W0EvPayload sc l ev) :
    LdOk (dataNext L d c' ev) := by
  obtain ⟨hlo, hhi, hmw, hpw, hpm, hO, hpe⟩ := h
  by_cases hs : d.c.site = .arrS
  · obtain hb | hb := Control.succ_arrS hsucc hs
    all_goals
      have e1 : (dataNext L d c' ev).c.site = c'.site := by rw [dataNext_c]
      simp only [LdOk, e1, hb]
      refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_, fun j hj hh => ?_, fun hh => ?_,
        fun hh => ?_, fun hh => ?_⟩
      all_goals first
        | (simp [hasLo, hasHi, hasMw, hasPm, hasO, hasPe, accPcs, Site.pc] at hh)
        | exact absurd hh (by simpa using (hasPw_start j (List.mem_range.mpr hj)).1)
        | exact absurd hh (by simpa using (hasPw_start j (List.mem_range.mpr hj)).2)
  have e1 : (dataNext L d c' ev).c.site = c'.site := by rw [dataNext_c]
  have e2 : (dataNext L d c' ev).b = record d.c ev d.b := by rw [dataNext_eq hs]
  have hsOk : (hasLo c'.site || hasHi c'.site || hasMw c'.site || hasPm c'.site || hasO c'.site ||
      hasPe c'.site || (List.range 8).any (fun j => hasPw j c'.site)) = true →
      succOk d.c c' = true := fun hA => by
    have hok := hOk' (by rw [e1]; exact has_inner _ (Wg0.mem_allSites _) hA)
    rw [dataNext_eq hs] at hok
    exact (Bool.and_eq_true_iff.mp hok).2
  simp only [LdOk, e1, e2]
  have hchk : ∀ (hA : (hasLo c'.site || hasHi c'.site || hasMw c'.site || hasPm c'.site ||
      hasO c'.site || hasPe c'.site || (List.range 8).any (fun j => hasPw j c'.site)) = true),
      ldChk d.c.site c'.site (if d.c.el = 0 then 0 else if d.c.el + 1 < 4 then 1 else 4) = true :=
    fun hA => ld_chk (hsOk hA)
  refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_, fun j hj hh => ?_, fun hh => ?_,
    fun hh => ?_, fun hh => ?_⟩
  · obtain ⟨c1, -⟩ := ldChk_fields (hchk (by simp [hh]))
    exact fld_lo hpay hpc kT hlo (c1 hh)
  · obtain ⟨-, c1, -⟩ := ldChk_fields (hchk (by simp [hh]))
    exact fld_hi hpay hpc kT hhi (c1 hh)
  · obtain ⟨-, -, c1, -⟩ := ldChk_fields (hchk (by simp [hh]))
    exact fld_mw hpay hpc kR hmw (c1 hh)
  · obtain ⟨-, -, -, c1, -⟩ := ldChk_fields (hchk (by
      simp only [Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨j, List.mem_range.mpr hj, hh⟩))
    exact fld_pw hpay hpc kR (hpw j hj) (Or.imp_right estPw_norm (c1 j (List.mem_range.mpr hj) hh))
  · obtain ⟨-, -, -, -, c1, -⟩ := ldChk_fields (hchk (by simp [hh]))
    exact fld_pm hpay hpc kR hpm (c1 hh)
  · obtain ⟨-, -, -, -, -, c1, -⟩ := ldChk_fields (hchk (by simp [hh]))
    exact fld_o hpay hpc kT hO (c1 hh)
  · obtain ⟨-, -, -, -, -, -, c1⟩ := ldChk_fields (hchk (by simp [hh]))
    exact fld_pe hpay hpc kR hpe (c1 hh)

end
end Wg0.Data
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The payload registers of the epilogue's stores

The row-sum store (pc 1155, register 1727) and the log-sum-exp store (pc 1178, register 1733)
write four-byte words, and so does each staging store (`ost2 c j`, registers
`eStart c + 3 (4 j + i)`): packed bf16 pairs. -/

/-! # The payload registers of the probability stores and of the Tensor Memory stores

At the probability store `k` (pc `704 + k`) the registers `1115 + 12 k + 3 i` hold packed bf16
pairs (four bytes); at the rescale's Tensor Memory store `c` the 64 registers
`1264 + 129 c + j` hold the products of the loaded words and the factor (four-byte numbers). -/

/-! # The payload registers of the peer stores, the row-maximum store and the vote

At the peer store `k` (pc `403 + 10 k`) the register `4031 + k` holds the 16-byte pack of the
block's low words; at the row-maximum store (pc 566) register 1109 holds a four-byte word; at the
vote (pc 578) register 109 holds a predicate. -/

/-! # What the payload registers of a site have to hold

`needsOf ins`: the registers a store or a Tensor Memory store reads, with the byte width of the
value each holds; `predNeeds ins`: the registers of the vote's predicate. `payAll_of_needs`: the
payload obligation `PayAll` of the instruction from facts of the registers that hold them. The
sites that read no payload are free (`free_sites`): the table is decided once for all sites. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

noncomputable section

/-- The registers an operand list names. -/
@[expose]
def regsOf : List Opnd → List Nat :=
  List.filterMap fun o => match o with
    | .reg r => some r
    | _ => none

theorem mem_regsOf {r : Nat} {l : List Opnd} : r ∈ regsOf l ↔ Opnd.reg r ∈ l := by
  unfold regsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, h⟩
    cases o <;> simp at h
    subst h
    exact ho
  · intro h
    exact ⟨_, h, rfl⟩

/-- The registers (with byte widths) a store or tensor store of the instruction reads. -/
@[expose]
def needsOf (ins : Instr) : List (Nat × Nat) :=
  match ins.op with
  | .mem a => (regsOf a.srcs).map fun r => (r, a.elem.width / 8)
  | .tcSt _ ss _ => (regsOf ss).map fun r => (r, 4)
  | _ => []

/-- The registers of a vote's predicate. -/
@[expose]
def predNeeds (ins : Instr) : List Nat :=
  match ins.op with
  | .warp wi => regsOf wi.srcs
  | _ => []

/-- **The payload obligation** from the registers' values. -/
theorem payAll_of_needs {t : TState} {ins : Instr}
    (h1 : ∀ r n, (r, n) ∈ needsOf ins → ∃ v, t.regs r = some v ∧ v.bytes = n)
    (h2 : ∀ r, r ∈ predNeeds ins → ∃ p, t.regs r = some (.pred p)) : PayAll t ins := by
  refine ⟨fun a ha r hr => ?_, fun ta ss sh hop r hr => ?_, fun wi hop r hr => ?_⟩
  · exact h1 r _ (by simp [needsOf, ha, mem_regsOf.mpr hr])
  · exact h1 r 4 (by simp [needsOf, hop, mem_regsOf.mpr hr])
  · exact h2 r (by simp [predNeeds, hop, mem_regsOf.mpr hr])

/-- A site that reads a payload. -/
@[expose]
def paySite : Site → Bool
  | .pst _ | .mst | .vote | .ost _ | .rst _ | .est | .lse | .ost2 _ _ => true
  | _ => false

/-- Whether the instruction at a pc reads no payload. -/
@[expose]
def freeB (p : Nat) : Bool :=
  match kernel.code[p]? with
  | some ins => (needsOf ins).isEmpty && (predNeeds ins).isEmpty
  | none => true

/-- **The sites that read no payload** are free. -/
theorem free_sites : ∀ s ∈ allSites, paySite s = false → freeB s.pc = true := by
  decide +kernel

theorem pay_of_free {t : TState} {ins : Instr} {s : Site} (hs : paySite s = false)
    (hc : kernel.code[s.pc]? = some ins) : PayAll t ins := by
  have h := free_sites s (mem_allSites s) hs
  simp only [freeB, hc, Bool.and_eq_true, List.isEmpty_iff] at h
  refine payAll_of_needs (fun r n hm => ?_) (fun r hm => ?_)
  · rw [h.1] at hm; simp at hm
  · rw [h.2] at hm; simp at hm

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen
  PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {L : Launch} {g : Nat} {sc : ℝ} {l : List Event} {d : D} {e : Event}

/-- The data facts of a state on a site of the chain are its site's. -/
theorem dF_site (c : WCtx L g sc l d e) {s : Site} (hs : d.c.site = s) (hi : innerSite s = true) :
    dF L d = wF (scX L) s d.b := by
  have hok : d.ok = true := c.hOk (by rw [hs]; exact hi)
  unfold dF
  simp [hok, hs]

/-- A register whose looked-up word is not the default is a fact's. -/
theorem mem_of_lookupD_ne {F : List (Nat × Value)} {r : Nat} (h : lookupD F r ≠ .bits 32 0) :
    r ∈ F.map Prod.fst := by
  by_contra hm
  apply h
  induction F with
  | nil => rfl
  | cons p F ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at hm
    have hk : (r == k) = false := by simpa using hm.1
    simp only [lookupD, List.lookup, hk] at *
    exact ih (by simpa [lookupD] using h) hm.2

/-- The value of the register of the peer store `k`. -/
theorem pst_facts_val (x : BitVec 64) (b : Blk) (k : Fin 8) (hlen : b.lo.length = 32)
    (h : ∀ c < 32, halfB (b.lo.getD c (.pred false)) = true) :
    lookupD (wF x (.pst k) b) (4031 + k.val) =
      .pair (.pair (b.lo.getD (4 * k.val) (.pred false)) (b.lo.getD (4 * k.val + 1) (.pred false)))
        (.pair (b.lo.getD (4 * k.val + 2) (.pred false))
          (b.lo.getD (4 * k.val + 3) (.pred false))) :=
  (pstPacked x b k hlen h).2

/-- **The peer store's payload**: a 16-byte word. -/
theorem pay_pst (c : WCtx L g sc l d e) (k : Fin 8) (hs : d.c.site = .pst k) {t : TState}
    (hF : Holds t.regs (dF L d)) : ∃ v, t.regs (4031 + k.val) = some v ∧ v.bytes = 16 := by
  have hp : e.pc = 403 + 10 * k.val := by rw [c.hpc, hs]; rfl
  obtain ⟨w', hw', -, hlo, -⟩ := c.canon (by omega) (by omega)
  rw [dF_site c hs (by simp [innerSite, onChain, isStart])] at hF
  have hh : ∀ i < 32, halfB (d.b.lo.getD i (.pred false)) = true := fun i hi => by
    rw [hlo]; exact halfB_lo hw' hi
  have hval := pst_facts_val (scX L) d.b k (by rw [hlo]; exact hw'.loLen) hh
  have hreg := Wg0.Data.holds_of_mem hF (mem_of_lookupD_ne (by rw [hval]; simp))
  rw [hval] at hreg
  refine ⟨_, hreg, ?_⟩
  have hb4 : ∀ i < 32, (d.b.lo.getD i (.pred false)).bytes = 4 := fun i hi => halfB_bytes (hh i hi)
  have := k.isLt
  simp only [Value.bytes, hb4 _ (by omega : 4 * k.val < 32),
    hb4 _ (by omega : 4 * k.val + 1 < 32), hb4 _ (by omega : 4 * k.val + 2 < 32),
    hb4 _ (by omega : 4 * k.val + 3 < 32)]

/-- **The row-maximum store's payload**: a four-byte word. -/
theorem pay_mst (c : WCtx L g sc l d e) (hs : d.c.site = .mst) {t : TState}
    (hF : Holds t.regs (dF L d)) : ∃ v, t.regs 1109 = some v ∧ v.bytes = 4 := by
  have hp : e.pc = 566 := by rw [c.hpc, hs]; rfl
  obtain ⟨w', hw', -, hlo, hhi, hmw, hpw, -⟩ := c.canon (by omega) (by omega)
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  rw [dF_site c hs (by simp [innerSite, onChain, isStart])] at hF
  let w : W0Words :=
    { lo := w'.lo, hi := d.b.hi, mw := d.b.mw, pw := d.b.pw, pm := w'.pm, vt := d.b.vt }
  have hw : W0Ok sc w := by
    refine ⟨hw'.scale, ?_, ?_, hw'.loLen, hw'.lo, ?_, ?_, hw'.pm⟩
    · simpa [w, hhi] using hw'.hiLen
    · simpa [w, hhi] using hw'.hi
    · simpa [w, hmw (by omega)] using hw'.mask
    · intro k hk
      simpa [w, hpw k hk (by omega)] using hw'.peer k hk
  have hmem : 1109 ∈ (wF (scX L) .mst d.b).map Prod.fst := by
    show 1109 ∈ (f_mst (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.lo d.b.hi d.b.mw (d.b.pw 0)
      (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7)).map Prod.fst
    unfold f_mst
    rw [List.map_append]
    exact List.mem_append_left _ (by simp only [rmax_facts2, List.map_cons, List.map_nil]; decide)
  have hreg := Wg0.Data.holds_of_mem hF hmem
  refine ⟨_, hreg, ?_⟩
  have h := w0_block_mst_has hw c.hx (b := d.b) rfl rfl (fun _ => rfl) hm hl hmx
  have e1 : lookupD (wF (scX L) .mst d.b) 1109 = blkMst (scX L) d.b 1109 := rfl
  rw [e1]
  rcases h with ⟨h1, -⟩ | h
  · exact h1.1
  · rw [h]; rfl

/-- **The vote's payload**: a predicate. -/
theorem pay_vote (c : WCtx L g sc l d e) (hs : d.c.site = .vote) {t : TState}
    (hF : Holds t.regs (dF L d)) : ∃ p, t.regs 109 = some (.pred p) := by
  have hp : e.pc = 578 := by rw [c.hpc, hs]; rfl
  obtain ⟨w, hw, hb⟩ := c.blkIs (by omega) (by omega)
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  rw [dF_site c hs (by simp [innerSite, onChain, isStart])] at hF
  have hmem : 109 ∈ (wF (scX L) .vote d.b).map Prod.fst := by
    show 109 ∈ (f_vote (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.lo d.b.hi d.b.mw (d.b.pw 0)
      (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7)
      d.b.pm).map Prod.fst
    unfold f_vote
    rw [List.map_append]
    exact List.mem_append_left _ (by simp only [mld_facts1, List.map_cons, List.map_nil]; decide)
  have hreg := Wg0.Data.holds_of_mem hF hmem
  have hv := w0_vote_pred hw c.hx hb.hi hb.mw hb.pw hb.pm hm hl hmx
  exact ⟨_, by rw [← hv]; exact hreg⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen
  PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {L : Launch} {g : Nat} {sc : ℝ} {l : List Event} {d : D} {e : Event}

theorem bf16Pair_bytes (x y : ℝ) : (Assumptions.bf16Pair x y).bytes = 4 := by
  simp [Assumptions.bf16Pair, Value.bytes, FloatFmt.bytes]

/-- The probability words' registers are facts of the store's site. -/
theorem ost_key_mem (x : BitVec 64) (b : Blk) {t : Nat} (ht : t < 16) :
    1115 + 3 * t ∈ (f_ost x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
      (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt).map Prod.fst := by
  unfold f_ost
  rw [List.map_append]
  refine List.mem_append_left _ ?_
  simp only [pw_facts4, List.map_cons, List.map_nil]
  interval_cases t <;> decide

/-- **The probability store's payload**: four-byte words. -/
theorem pay_ost (c : WCtx L g sc l d e) (k : Fin 4) (hs : d.c.site = .ost k) {t : TState}
    (hF : Holds t.regs (dF L d)) :
    ∀ i < 4, ∃ v, t.regs (1115 + 12 * k.val + 3 * i) = some v ∧ v.bytes = 4 := by
  intro i hi
  have hp : e.pc = 704 + k.val := by rw [c.hpc, hs]; rfl
  have hk := k.isLt
  obtain ⟨w, hw, hb⟩ := c.blkIs (by omega) (by omega)
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  rw [dF_site c hs (by simp [innerSite, onChain, isStart])] at hF
  have hmem := ost_key_mem (scX L) d.b (t := 4 * k.val + i) (by omega)
  have hreg := Wg0.Data.holds_of_mem hF (by simpa [wF, wcls, wFc] using hmem)
  have hr : 1115 + 12 * k.val + 3 * i = 1115 + 3 * (4 * k.val + i) := by ring
  refine ⟨_, by rw [hr]; exact hreg, ?_⟩
  obtain ⟨-, -, h3, -⟩ := w0_block hw c.hx hb hm hl hmx
  have h := h3 (4 * k.val + i) (by omega)
  have e1 : lookupD (wF (scX L) (.ost k) d.b) (1115 + 3 * (4 * k.val + i)) =
      blkOst (scX L) d.b (1115 + 3 * (4 * k.val + i)) := rfl
  rw [e1, h]
  exact bf16Pair_bytes _ _

/-- **The Tensor Memory store's payload**: four-byte numbers. -/
theorem pay_rst (c : WCtx L g sc l d e) (k : Fin 4) (hs : d.c.site = .rst k) {t : TState}
    (hF : Holds t.regs (dF L d)) :
    ∀ j < 64, ∃ v, t.regs (1264 + 129 * k.val + j) = some v ∧ v.bytes = 4 := by
  intro j hj
  have hp : e.pc = [814, 915, 1016, 1117].getD k.val 0 := by rw [c.hpc, hs]; rfl
  have hk := k.isLt
  have hb1 : 572 < e.pc ∧ e.pc < 1122 := by rw [hp]; fin_cases k <;> simp
  obtain ⟨w, hw, hb⟩ := c.blkIs hb1.1 hb1.2
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  obtain ⟨ho, hO⟩ := c.accOk (c.hld.acc (by rw [hp]; fin_cases k <;> simp))
  rw [dF_site c hs (by simp [innerSite, onChain, isStart])] at hF
  obtain ⟨y, s, hfacts, -, -⟩ := rst_facts c.hx hb (fun _ => hw) hm hl hmx k ho hO
  rw [hfacts] at hF
  have hmem : (1264 + 129 * k.val + j, Value.float .f32 (y j * s)) ∈
      mulFacts (1264 + 129 * k.val) y s 64 ++ wF (scX L) (.rld k) d.b := by
    refine List.mem_append_left _ ?_
    simp only [mulFacts, List.mem_map, List.mem_range]
    exact ⟨j, hj, rfl⟩
  exact ⟨_, holds_mem hF hmem, by simp [Value.bytes, FloatFmt.bytes]⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen
  PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {L : Launch} {g : Nat} {sc : ℝ} {l : List Event} {d : D} {e : Event}

/-- **The row-sum store's payload**: a four-byte word. -/
theorem pay_est (c : WCtx L g sc l d e) (hs : d.c.site = .est) {t : TState}
    (hF : Holds t.regs (dF L d)) : ∃ v, t.regs 1727 = some v ∧ v.bytes = 4 := by
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  rw [dF_site c hs (by simp [innerSite, onChain, isStart])] at hF
  change Holds t.regs (f_exit (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk))) at hF
  have hmem : 1727 ∈ (f_exit (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk))).map
      Prod.fst := by
    unfold f_exit
    rw [List.map_append]
    refine List.mem_append_left _ ?_
    simp only [Gen.e1_facts1, List.map_cons, List.map_nil]
    decide
  have hreg := Wg0.Data.holds_of_mem hF hmem
  have hw1 := (w0e_e1 (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) (r := _)
    (m := (w0Carry sc (w0Fin l).1).1) (l := (w0Carry sc (w0Fin l).1).2)
    (by simpa [lookupD, f_car, List.lookup] using hmx)
    (by simpa [lookupD, f_car, List.lookup] using hm)
    (by simpa [lookupD, f_car, List.lookup] using hl)).2
  refine ⟨_, hreg, ?_⟩
  unfold f_exit
  rw [lk_head_mem (by simp only [Gen.e1_facts1, List.map_cons, List.map_nil]; decide)]
  exact hw1.1.1

/-- **The log-sum-exp store's payload**: a four-byte word. -/
theorem pay_lse (c : WCtx L g sc l d e) (hs : d.c.site = .lse) {t : TState}
    (hF : Holds t.regs (dF L d)) : ∃ v, t.regs 1733 = some v ∧ v.bytes = 4 := by
  have hp : e.pc = 1178 := by rw [c.hpc, hs]; rfl
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  obtain ⟨p, hp0, hrd, -⟩ := c.rowSum (c.hld.rowSum (by simp [hp]))
  rw [dF_site c hs (by simp [innerSite, onChain, isStart])] at hF
  change Holds t.regs (f_lse (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) d.b.pe) at hF
  have hmem : 1733 ∈ (f_lse (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) d.b.pe).map
      Prod.fst := by
    unfold f_lse
    rw [List.map_append]
    refine List.mem_append_left _ ?_
    simp only [Gen.e4_facts1, List.map_cons, List.map_nil]
    decide
  have hreg := Wg0.Data.holds_of_mem hF hmem
  have hw0 := w0e_lse (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) d.b.pe (r := _)
    (m := (w0Carry sc (w0Fin l).1).1) (l := (w0Carry sc (w0Fin l).1).2) (p := p)
    (by simpa [lookupD, f_car, List.lookup] using hmx)
    (by simpa [lookupD, f_car, List.lookup] using hm)
    (by simpa [lookupD, f_car, List.lookup] using hl) hrd (w0Carry_l_nonneg _ _) hp0
  rw [hw0] at hreg
  refine ⟨_, hreg, ?_⟩
  unfold w0LseV
  split_ifs <;> simp [Value.bytes, FloatFmt.bytes]

/-- **The staging store's payload**: four-byte words. -/
theorem pay_ost2 (c : WCtx L g sc l d e) (a : Fin 4) (k : Fin 8) (hs : d.c.site = .ost2 a k)
    {t : TState} (hF : Holds t.regs (dF L d)) :
    ∀ i < 4, ∃ v, t.regs (eStart a + 3 * (4 * k.val + i)) = some v ∧ v.bytes = 4 := by
  intro i hi
  have hp : e.pc = ost2Base a + k.val := by rw [c.hpc, hs]; rfl
  have hk := k.isLt
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  obtain ⟨sk, hsk⟩ := c.sink
  obtain ⟨p, hp0, hrd, hrp⟩ := c.rowSum (c.hld.rowSum (by
    rw [hp]; fin_cases a <;> fin_cases k <;> simp [ost2Base]))
  obtain ⟨ho, O, hO⟩ := c.acc (c.hld.acc (by
    rw [hp]; fin_cases a <;> fin_cases k <;> simp [ost2Base]))
  rw [dF_site c hs (by simp [innerSite, onChain, isStart])] at hF
  change Holds t.regs (f_os a.val (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) d.b.pe
    d.b.o) at hF
  have hmem : eStart a + 3 * (4 * k.val + i) ∈ (f_os a.val (lookupD (f_car (scX L) d.b.m d.b.l
      d.b.mx d.b.sk)) d.b.pe d.b.o).map Prod.fst := by
    unfold f_os
    rw [List.map_append]
    exact List.mem_append_left _ (es_out_key a _ (by omega))
  have hreg := Wg0.Data.holds_of_mem hF hmem
  have hw := w0e_os_word a (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.pe d.b.o hm hl hmx hsk hrd
    (w0Carry_l_nonneg _ _) hp0 hrp ho hO (4 * k.val + i) (by omega)
  rw [hw] at hreg
  exact ⟨_, hreg, bf16Pair_bytes _ _⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end
