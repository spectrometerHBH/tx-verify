-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Ev
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Path
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Safe
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrRun

/-! ## Ref.SoftmaxStrictV5Land -/

section

public section

/-! # The strict landing of a softmax site (pure V5)

`land`: from a concrete state of a site of the native softmax control machine (`AtD` with the
hand-off registers `R0`) that holds the typed invariant `Inv` and the address table of its pc,
a continuing firing of the site's event with a well-formed event (`SWf`) whose local runs have
the lane facts (`TauLane`) either stops the control machine, or lands in the successor's state
predicate at a stop state `u'` that holds the invariant and whose event is not undefined
behaviour (`SafeAt`). The landing's undefined-behaviour alternative of the control post
(`postL`) is local, which the invariant refutes (`ub_event`); the address table of the landing
is the one the event's successor keeps (`SoftmaxVals.adr_land`), so the scratch and arrival
addresses do not wait for the value machine. Hence no local run after the event reaches
undefined behaviour (`not_dead`, `no_ub_from`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5 PTX.V5.Core
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Control (Entry)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-- The Tensor Memory sites whose safety reads the warp's broadcast word. -/
@[expose] def TcSite (s : Ref.Softmax.Site) : Prop :=
  s = .ldS ∨ s = .ldO ∨ s = .stO ∨ s = .tmemSt

theorem site_pc_ne {s : Ref.Softmax.Site} (h : s ≠ .epilogue) : Ref.Softmax.Site.pc s ≠ 2565 := by
  cases s with
  | pre j => have := j.isLt; simp only [Ref.Softmax.Site.pc]; omega
  | nxt j => have := j.isLt; simp only [Ref.Softmax.Site.pc]; omega
  | epilogue => exact absurd rfl h
  | _ => simp [Ref.Softmax.Site.pc]

/-- The control machine stops only at the hand-off to the epilogue. -/
theorem next_none {c : Ref.Softmax.D} {ev : Event}
    (h : Proof.Softmax.Control.next e L g c ev = some none) : c.site = .epilogue := by
  obtain ⟨s, i, v⟩ := c
  cases s <;> simp only [Proof.Softmax.Control.next, Proof.Softmax.Control.advance] at h
  all_goals repeat' split at h
  all_goals first | rfl | cases h

/-! ## The warp's broadcast word

The broadcast word of pc 1261 selects the warp's lane quarter (`Names`) at the sites after it in
a round; the lane offset `%r506` of the sites' control facts (`MidRegs`) carries it from a stop
state to the next: `MidQ` is the fact of the concrete states. -/

/-- The pcs of the sites after the broadcast in a round, but the `p_ready` arrival. -/
@[expose] def heldPc (pc : Nat) : Bool :=
  [1265, 1298, 1838, 2234, 2239, 2241, 2242, 2244, 2246, 2248, 2250, 2251, 2252, 2253, 2255, 2260,
    2261, 2326, 2328, 2329, 999, 1009, 1010, 1012].contains pc

/-- The warp's lane offset at a site after the broadcast. -/
@[expose] def MidQ (L : Launch) (g : Nat) (t : TState) : Prop :=
  heldPc t.pc = true → t.regs 506 = some (b32 (g % L.block / 32 % 4 * 2 ^ 21))

/-- The sites after the broadcast in a round, but the `p_ready` arrival. -/
@[expose] def heldS (s : Ref.Softmax.Site) : Bool := heldPc (Ref.Softmax.Site.pc s)

private theorem loop_heldS (e : Entry) (t i : Nat) :
    heldS (Proof.Softmax.Control.loopSite e t i) = false := by
  unfold Proof.Softmax.Control.loopSite
  split
  · rfl
  · split <;> rfl

set_option maxRecDepth 10000 in
/-- A step into a site after the broadcast receives it, or keeps it from such a site. -/
theorem held_next {c c' : Ref.Softmax.D} {ev : Event}
    (step : Proof.Softmax.Control.next e L g c ev = some (some c')) (hd : heldS c'.site = true) :
    (c.site = .shfl4 ∧ ∃ m a b cc ok, ev.kind = .shfl m a b cc c'.held.base ok) ∨
    (heldS c.site = true ∧ c'.held.base = c.held.base) := by
  obtain ⟨s, i, v⟩ := c
  cases s <;> simp only [Proof.Softmax.Control.next, Proof.Softmax.Control.advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first
    | (simp only [loop_heldS] at hd; cases hd; done)
    | (exact .inr ⟨rfl, rfl⟩)
    | (exact .inl ⟨rfl, _, _, _, _, _, by assumption⟩)
    | (exfalso; simp [heldS, heldPc, Ref.Softmax.Site.pc] at hd; done)
    | (exfalso; simp [heldS, heldPc, Ref.Softmax.Site.pc] at hd; omega)

theorem tc_heldS {s : Ref.Softmax.Site} (h : TcSite s) : heldS s = true := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- The lane offset of the control facts at a site after the broadcast. -/
theorem mid_of_ctl {c : Ref.Softmax.D} {t : TState} (hs : heldS c.site = true)
    (hc : Ref.Softmax.Ctl e L g c t) :
    t.regs 506 = some (b32 (Ref.Softmax.offOf c.held.base)) := by
  obtain ⟨s, i, v⟩ := c
  cases s <;> simp [heldS, heldPc, Ref.Softmax.Site.pc] at hs <;> try omega
  all_goals simp only [Ref.Softmax.Ctl, Ref.Softmax.Late, Ref.Softmax.MidRegs] at hc
  all_goals first | exact hc.2.2.2.1 | exact hc.2.2.2.1.1

theorem offOf_lt (v : Value) : Ref.Softmax.offOf v < 2 ^ 32 := by
  unfold Ref.Softmax.offOf
  omega

theorem b32_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : b32 a = b32 b) : a = b := by
  simp only [b32, Value.bits.injEq, true_and] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- **The broadcast word after a step**: the successor's word names the warp's quarter and its
stop states have the lane offset. -/
theorem mid_next {c c' : Ref.Softmax.D} {t u' : TState} {ins : Instr} {ev : Event} {u : TState}
    {R0' : Nat → Option Value}
    (hat : Ref.Softmax.AtD e L g R0 c t) (hM : MidQ L g t)
    (hf : Fires (Ref.Softmax.Site.pc c.site) (eventTmpl Assumptions.all L g t ins.op) ev
      (some u))
    (hw : ev.pc = 1261 → ∀ m a b cc recv ok, ev.kind = .shfl m a b cc recv ok →
      recv = b32 (g % L.block / 32))
    (hn : Proof.Softmax.Control.next e L g c ev = some (some c'))
    (hat' : Ref.Softmax.AtD e L g R0' c' u') :
    (TcSite c'.site → Names L g c'.held.base) ∧ MidQ L g u' := by
  have hq : g % L.block / 32 % 4 * 2 ^ 21 < 2 ^ 32 := by omega
  have key : heldS c'.site = true → Names L g c'.held.base := by
    intro hd
    rcases held_next hn hd with ⟨hs4, m, a, b, cc, ok, hk⟩ | ⟨hs, hb⟩
    · have hpc : ev.pc = 1261 := by
        rw [EventFrame.fires_source_pc hf, hs4]
        rfl
      rw [hw hpc m a b cc _ ok hk]
      exact names_b32 rfl
    · have h1 := mid_of_ctl hs hat.2.2.2.2.2.1
      have h2 := hM (by rw [hat.1]; exact hs)
      rw [h1] at h2
      show Ref.Softmax.offOf c'.held.base = _
      rw [hb]
      exact b32_inj (offOf_lt _) hq (Option.some.inj h2)
  refine ⟨fun h => key (tc_heldS h), fun hp => ?_⟩
  have hd : heldS c'.site = true := by
    show heldPc (Ref.Softmax.Site.pc c'.site) = true
    rw [← hat'.1]
    exact hp
  rw [mid_of_ctl hd hat'.2.2.2.2.2.1, key hd]

/-- **The strict landing of a site's event.** -/
theorem land {c : Ref.Softmax.D} {t u : TState} {ins : Instr} {ev : Event}
    (hR : RulesOk L g) (hl : SoftLaunch L) (hb : e.base = b32 0)
    (hE : Ref.Softmax.EntryRegs e L g R0)
    (hO : R0 623 = some (Ref.Softmax.u32 (L.sharedBase + 213312)))
    (hat : Ref.Softmax.AtD e L g R0 c t)
    (hci : Proof.Softmax.Control.Inv e (g % L.block) c) (hs : c.site ≠ .epilogue)
    (hB : SoftmaxVals.AdT e L g t) (hq : Inv L t)
    (hc : kernel.code[Ref.Softmax.Site.pc c.site]? = some ins)
    (hf : Fires (Ref.Softmax.Site.pc c.site) (eventTmpl Assumptions.all L g t ins.op) ev
      (some u))
    (hw : SWf ev) (hu : TauLane L g u)
    (hM : MidQ L g t) (hw1 : ev.pc = 1261 → ∀ m a b cc recv ok,
      ev.kind = .shfl m a b cc recv ok → recv = b32 (g % L.block / 32))
    (hEpi : ∀ c' u', Proof.Softmax.Control.next e L g c ev = some (some c') →
      c'.site = .epilogue → Ref.Softmax.AtD e L g R0 c' u' →
      Proof.Softmax.Control.Inv e (g % L.block) c' → Inv L u' → SafeAt L g u') :
    Inv L u ∧ ∃ c', Proof.Softmax.Control.next e L g c ev = some (some c') ∧
      Proof.Softmax.Control.Inv e (g % L.block) c' ∧
      ∃ u', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u u' ∧
        Ref.Softmax.AtD e L g R0 c' u' ∧ Inv L u' ∧ MidQ L g u' ∧
        Stops kernel Assumptions.all L g u' ∧ SafeAt L g u' := by
  have hS := Ref.Softmax.stepAt' hE
  have hpc : t.pc = Ref.Softmax.Site.pc c.site := hat.1
  obtain ⟨ins', hc', hloc, -⟩ := (hS c).site hci
  have hins : ins = ins' := Option.some.inj (hc.symm.trans hc')
  subst hins
  have hiu : Inv L u :=
    ev_inv hq (by rw [hpc]; exact hc) hloc (by rw [hpc]; exact site_pc_ne hs)
      (by rw [hpc]; exact hf) hw
  refine ⟨hiu, ?_⟩
  rcases Ref.Softmax.postL hE c ins hat hci hc hf with hn | ⟨c', hn, hci', u', hr, hland⟩
  · exact absurd (next_none hn) hs
  have hiu' : Inv L u' := inv_path hR hiu hu hr
  have hlu' : LaneR L g u' := (hu.trans hr).here
  have hat' : Ref.Softmax.AtD e L g R0 c' u' := by
    rcases hland with h | ⟨f, hub, hloc'⟩
    · exact h
    exfalso
    obtain ⟨ins2, hc2, hl2, hg2, -⟩ := ub_event hR hiu' hlu' hub
    rcases hloc' with hfl | ⟨ins3, hc3, h3⟩
    · exact hfl hiu'.2.1
    obtain rfl : ins3 = ins2 := Option.some.inj (hc3.symm.trans hc2)
    rcases h3 with h3 | ⟨f', h3⟩
    · rw [hl2] at h3
      cases h3
    · rw [hg2] at h3
      cases h3
  have hst : Stops kernel Assumptions.all L g u' :=
    SiteMachine.stops_of_atD (C := Ref.Softmax.machine e L g R0) hS hat' hci'
  obtain ⟨hN, hM'⟩ := mid_next hat hM hf hw1 hn hat'
  refine ⟨c', hn, hci', u', hr, hat', hiu', hM', hst, ?_⟩
  by_cases hs' : c'.site = .epilogue
  · exact hEpi c' u' hn hs' hat' hci' hiu'
  intro ins2 hc2 f
  have hpc' : u'.pc = Ref.Softmax.Site.pc c'.site := hat'.1
  have hA : SoftmaxVals.AdT e L g u' :=
    SoftmaxVals.adr_land hs hpc hat.2.1 hat.2.2.1 hat.2.2.2.1 hB hc hf hiu.2.1 hr
  exact safe_site hl hb hO hA hat' hiu' hs' (hN) (by rw [← hpc']; exact hc2) f

/-- **No local run after a landing event reaches undefined behaviour.** -/
theorem land_not_dead {c : Ref.Softmax.D} {t u : TState} {ins : Instr} {ev : Event}
    (hR : RulesOk L g) (hl : SoftLaunch L) (hb : e.base = b32 0)
    (hE : Ref.Softmax.EntryRegs e L g R0)
    (hO : R0 623 = some (Ref.Softmax.u32 (L.sharedBase + 213312)))
    (hat : Ref.Softmax.AtD e L g R0 c t)
    (hci : Proof.Softmax.Control.Inv e (g % L.block) c) (hs : c.site ≠ .epilogue)
    (hB : SoftmaxVals.AdT e L g t) (hq : Inv L t)
    (hc : kernel.code[Ref.Softmax.Site.pc c.site]? = some ins)
    (hf : Fires (Ref.Softmax.Site.pc c.site) (eventTmpl Assumptions.all L g t ins.op) ev
      (some u))
    (hw : SWf ev) (hu : TauLane L g u)
    (hM : MidQ L g t) (hw1 : ev.pc = 1261 → ∀ m a b cc recv ok,
      ev.kind = .shfl m a b cc recv ok → recv = b32 (g % L.block / 32))
    (hEpi : ∀ c' u', Proof.Softmax.Control.next e L g c ev = some (some c') →
      c'.site = .epilogue → Ref.Softmax.AtD e L g R0 c' u' →
      Proof.Softmax.Control.Inv e (g % L.block) c' → Inv L u' → SafeAt L g u') :
    Inv L u ∧ (∀ x f, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u x →
      out kernel Assumptions.all L g x ≠ .ev (.ub f)) := by
  obtain ⟨hiu, -, -, -, u', hr, -, -, -, hst, hsafe⟩ :=
    land hR hl hb hE hO hat hci hs hB hq hc hf hw hu hM hw1 hEpi
  exact ⟨hiu, fun x f hx hub => no_ub_from hR hiu hu hr hst hsafe hx hub⟩


/-- **The event of a concrete state of a site is safe**: from the typed invariant, the warp's
lane offset and the address table of its pc. -/
theorem site_safe {c : Ref.Softmax.D} {t : TState} (hl : SoftLaunch L) (hb : e.base = b32 0)
    (hO : R0 623 = some (Ref.Softmax.u32 (L.sharedBase + 213312)))
    (hat : Ref.Softmax.AtD e L g R0 c t) (hq : Inv L t) (hM : MidQ L g t)
    (hB : SoftmaxVals.AdT e L g t) (hs : c.site ≠ .epilogue) : SafeAt L g t := by
  intro ins hc f
  have hpc : t.pc = Ref.Softmax.Site.pc c.site := hat.1
  have hq' : g % L.block / 32 % 4 * 2 ^ 21 < 2 ^ 32 := by omega
  refine safe_site hl hb hO hB hat hq hs (fun h => ?_) (by rw [← hpc]; exact hc) f
  have hd := tc_heldS h
  have h1 := mid_of_ctl hd hat.2.2.2.2.2.1
  have h2 := hM (by rw [hpc]; exact hd)
  rw [h1] at h2
  exact b32_inj (offOf_lt _) hq' (Option.some.inj h2)

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end
