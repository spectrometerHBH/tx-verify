-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Cross
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Inv

/-! ## Ref.SoftmaxV5Sites -/

section

public section

/-! # Site steps of the softmax machine (`Ref/SoftmaxV5Sites.lean`)

The event frames of the softmax site instructions under the kernel's assumptions, the register
predicates of the body sites, and `step_cross`: a site whose successor site is fixed and whose
crossing only depends on the round. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

noncomputable section

variable {L : Launch} {g : Nat}

/-! ## Event frames under the kernel's assumptions -/

theorem no_tcLdWait (pc : Nat) : Assumptions.all.any (·.tcLdWait pc) = false := rfl
theorem no_tcStWait (pc : Nat) : Assumptions.all.any (·.tcStWaitLd pc) = false := rfl

theorem ev_setMaxReg {t : TState} {inc : Bool} {n : Nat} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.setMaxReg inc n)))
      (eventTmpl Assumptions.all L g t (.setMaxReg inc n)) :=
  frame_setMaxReg hp

theorem ev_bar {t : TState} {a : Opnd} {al : Bool} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.barSync a al)))
      (eventTmpl Assumptions.all L g t (.barSync a al)) := by
  change CallbackFrame _ (barTmpl L g t a none .sync)
  exact frame_bar hp

theorem ev_barN {t : TState} {a b : Opnd} {al : Bool} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.barSyncN a b al)))
      (eventTmpl Assumptions.all L g t (.barSyncN a b al)) := by
  change CallbackFrame _ (barTmpl L g t a (some b) .sync)
  exact frame_bar hp

theorem ev_wait {t : TState} {p base : Nat} {off : Int} {par : Opnd} {acq : Bool}
    {sc : MbarScope} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.mbarWait p base off par acq sc)))
      (eventTmpl Assumptions.all L g t (.mbarWait p base off par acq sc)) :=
  frame_wait hp (by simp [writesOf])

theorem ev_arrive {t : TState} {base : Nat} {off : Int} {tx count : Opnd} {rel : Bool}
    {sc : MbarScope} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.mbarArrive base off tx count false rel sc none)))
      (eventTmpl Assumptions.all L g t (.mbarArrive base off tx count false rel sc none)) :=
  frame_arrive hp

theorem ev_tcLd {t : TState} {ds : List Nat} {ta : Nat} {sh : TcShape} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.tcLd ds ta sh none)))
      (eventTmpl Assumptions.all L g t (.tcLd ds ta sh none)) := by
  rw [eventTmpl_tcLd_noWait (no_tcLdWait t.pc)]
  exact frame_tcLd hp (fun r hr => by simp [writesOf, hr])

theorem ev_tcWaitLd {t : TState} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf .tcWaitLd)) (eventTmpl Assumptions.all L g t .tcWaitLd) :=
  frame_tcWaitLd (L := L) (g := g) hp

theorem ev_tcWaitSt {t : TState} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf .tcWaitSt)) (eventTmpl Assumptions.all L g t .tcWaitSt) :=
  frame_tcWaitSt (L := L) (g := g) hp

theorem ev_tcSt {t : TState} {ta : Nat} {ss : List Opnd} {sh : TcShape} (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.tcSt ta ss sh)))
      (eventTmpl Assumptions.all L g t (.tcSt ta ss sh)) := by
  rw [eventTmpl_tcSt_noWait (no_tcStWait t.pc)]
  exact frame_tcSt hp

/-- A weak scalar load of one register. -/
theorem ev_load {t : TState} {a : MemAccess} {sp : Space} {base w d : Nat}
    (hr : a.rule = some .threadAccess) (hl : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .load) (hs : a.sem = .weak)
    (hd : a.regs = [d]) (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.mem a))) (eventTmpl Assumptions.all L g t (.mem a)) := by
  change CallbackFrame _ (memTmpl Assumptions.all L g t a)
  rw [memTmpl_direct_weakLoad hr hl hb hk hs, hd]
  exact frame_load hp (by simp [writesOf, Proof.writesRegs, hd])

/-- A weak scalar store of one operand. -/
theorem ev_store {t : TState} {a : MemAccess} {sp : Space} {base w : Nat} {o : Opnd}
    (hr : a.rule = some .threadAccess) (hl : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .store) (hs : a.sem = .weak)
    (ho : a.srcs = [o]) (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.mem a))) (eventTmpl Assumptions.all L g t (.mem a)) := by
  change CallbackFrame _ (memTmpl Assumptions.all L g t a)
  rw [memTmpl_direct_weakStore hr hl hb hk hs, ho]
  exact frame_store hp

/-- A full-mask shuffle of one register without a validity predicate. -/
theorem ev_shfl {t : TState} {w : WarpInstr} {m : ShflMode} {d : Nat} {a b c mask : Opnd}
    (hw : warpTmpl L g t w = shflTmpl L g t m d none a b c mask) (hd : d ∈ writesOf (.warp w))
    (hp : Plain t) :
    CallbackFrame (EvPost t (writesOf (.warp w))) (eventTmpl Assumptions.all L g t (.warp w)) := by
  change CallbackFrame _ (warpTmpl L g t w)
  rw [hw]
  exact frame_shfl hp hd (fun _ h => by cases h)

/-! ## Body predicates -/

/-- The registers a loop site carries. -/
@[expose] def BodyR (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (i : Nat)
    (R : Nat → Option Value) : Prop :=
  Frame R0 { regs := R } ∧ Early e (g % L.block) { regs := R } ∧ LoopRegs e i { regs := R }

/-- The registers of the row words and the loop. -/
abbrev keepBody : List Nat := [496, 497, 175, 1956, 1958, 1959, 2446, 1913, 1993, 502]

theorem stable_body {e : Entry} {R0 : Nat → Option Value} {i : Nat} {keep : List Nat}
    (hk : ∀ r ∈ keepBody, r ∈ keep) : Stable keep softmaxWrites (BodyR e L g R0 i) := by
  intro R R' hkr hW ⟨hF, hE, hL⟩
  have k : ∀ r ∈ keepBody, R' r = R r := fun r hr => hkr r (hk r hr)
  refine ⟨stable_frame R R' hkr hW hF, ?_, ?_⟩
  · simp only [Early] at hE ⊢
    soft_regs
    obtain ⟨h1, h2, h3, h4⟩ := hE
    exact ⟨(k 496 (by decide)).trans h1, (k 497 (by decide)).trans h2,
      (k 175 (by decide)).trans h3, (k 1956 (by decide)).trans h4⟩
  · simp only [LoopRegs] at hL ⊢
    soft_regs
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hL
    exact ⟨(k 1958 (by decide)).trans h1, (k 1959 (by decide)).trans h2,
      (k 2446 (by decide)).trans h3, (k 1913 (by decide)).trans h4,
      (k 1993 (by decide)).trans h5, (k 502 (by decide)).trans h6⟩

/-- The registers of the round and of the site-specific words, beyond `keepBody`. -/
abbrev keepSite : List Nat := keepBody ++ [504, 874, 875, 506, 1676, 943, 1611, 1532]

/-- The registers a body site carries: the loop registers, those of the round and the
site-specific words. -/
@[expose] def SiteR (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D)
    (R : Nat → Option Value) : Prop :=
  BodyR e L g R0 d.i R ∧ RoundRegs L d.i R ∧ Late e d R

theorem stable_round {keep : List Nat} {i : Nat} (hk : ∀ r ∈ [504, 874, 875], r ∈ keep) :
    Stable keep softmaxWrites (RoundRegs L i) :=
  fun _ _ k _ h => ⟨(k 504 (hk _ (by simp))).trans h.1, (k 874 (hk _ (by simp))).trans h.2.1,
    (k 875 (hk _ (by simp))).trans h.2.2⟩

private theorem mid_congr {e : Entry} {d : D} {R R' : Nat → Option Value}
    (k : ∀ r ∈ keepSite, R' r = R r) (h : MidRegs e d R) : MidRegs e d R' :=
  ⟨(k 506 (by decide)).trans h.1, fun hb => (k 1676 (by decide)).trans (h.2 hb)⟩

theorem stable_mid {e : Entry} {d : D} {keep : List Nat} (hk : ∀ r ∈ [506, 1676], r ∈ keep) :
    Stable keep softmaxWrites (MidRegs e d) :=
  fun _ _ k _ h => ⟨(k 506 (hk _ (by simp))).trans h.1,
    fun hb => (k 1676 (hk _ (by simp))).trans (h.2 hb)⟩

theorem stable_site {e : Entry} {R0 : Nat → Option Value} {d : D} {keep : List Nat}
    (hk : ∀ r ∈ keepSite, r ∈ keep) : Stable keep softmaxWrites (SiteR e L g R0 d) := by
  intro R R' hkr hW ⟨hB, hR, hL⟩
  have k : ∀ r ∈ keepSite, R' r = R r := fun r hr => hkr r (hk r hr)
  refine ⟨stable_body (fun r hr => hk r (List.mem_append_left _ hr)) R R' hkr hW hB, ?_, ?_⟩
  · exact ⟨(k 504 (by decide)).trans hR.1, (k 874 (by decide)).trans hR.2.1,
      (k 875 (by decide)).trans hR.2.2⟩
  · obtain ⟨s, i, v⟩ := d
    cases s <;> first
      | exact trivial
      | exact mid_congr k hL
      | exact ⟨mid_congr k hL.1, (k 1532 (by decide)).trans hL.2⟩
      | exact ⟨mid_congr k hL.1, fun hb => (k 1611 (by decide)).trans (hL.2 hb)⟩
      | exact fun hb => (k 943 (by decide)).trans (hL hb)

/-- A stable predicate survives the writes of an event that avoid its registers. -/
theorem transfer {keep W : List Nat} {P : (Nat → Option Value) → Prop}
    {R R' : Nat → Option Value} (hS : Stable keep softmaxWrites P)
    (hW : ∀ r ∈ W, r ∈ softmaxWrites ∧ r ∉ keep) (hP : P R) (h : ∀ r, r ∉ W → R' r = R r) :
    P R' :=
  hS R R' (fun r hr => h r (fun hm => (hW r hm).2 hr))
    (fun r hr => h r (fun hm => hr (hW r hm).1)) hP

/-- A body site's registers. -/
theorem site_of {e : Entry} {R0 : Nat → Option Value} {d : D} {t : TState}
    (ha : AtD e L g R0 d t) (hs : SiteBody d.site) : SiteR e L g R0 d t.regs := by
  obtain ⟨-, -, -, -, hF, hC, -⟩ := ha
  obtain ⟨s, i, v⟩ := d
  cases s <;> first | (cases hs; done) | exact ⟨⟨hF, hC.1, hC.2.1⟩, hC.2.2.1, hC.2.2.2⟩

/-- A body site's loop registers. -/
theorem body_of {e : Entry} {R0 : Nat → Option Value} {d : D} {t : TState}
    (ha : AtD e L g R0 d t) (hs : SiteBody d.site) : BodyR e L g R0 d.i t.regs :=
  (site_of ha hs).1

/-- A body site's register predicate from `SiteR`. -/
theorem atR_body {e : Entry} {R0 : Nat → Option Value} {s : Site} {i : Nat} {v : Carry}
    {R : Nat → Option Value} (hs : SiteBody s) (hg : ¬ Guarded s)
    (h : SiteR e L g R0 ⟨s, i, v⟩ R) : AtR e L g R0 ⟨s, i, v⟩ R := by
  obtain ⟨⟨hF, hE, hL⟩, hR, hT⟩ := h
  refine ⟨hF, ?_, fun hg' => absurd hg' hg⟩
  cases s <;> first | (cases hs; done) | exact ⟨hE, hL, hR, hT⟩

/-- The register predicate of a state only reads the broadcast word of its carry. -/
theorem atR_congr {e : Entry} {R0 : Nat → Option Value} {s : Site} {i : Nat} {v v' : Carry}
    {R : Nat → Option Value} (hb : v'.base = v.base) (h : AtR e L g R0 ⟨s, i, v⟩ R) :
    AtR e L g R0 ⟨s, i, v'⟩ R := by
  obtain ⟨b, w, p⟩ := v
  obtain ⟨b', w', p'⟩ := v'
  obtain rfl : b' = b := hb
  cases s <;> exact h

/-! ## Fixed-successor sites -/

section Cross
variable {e : Entry} {R0 : Nat → Option Value}

/-- **A site with a fixed successor site in the same round.** -/
theorem step_cross {s s' : Site} {i : Nat} {v : Carry} {ins : Instr}
    (hcode : kernel.code[Site.pc s]? = some ins) (hloc : ins.op.isLocal = false)
    (hg : guardOk ⟨s, i, v⟩ ins.guard)
    (hfr : ∀ t, Plain t → CallbackFrame (EvPost t (writesOf ins.op))
      (eventTmpl Assumptions.all L g t ins.op))
    (hn : ∀ {t ev u}, Fires (Site.pc s) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
      ∃ v', Proof.Softmax.Control.next e L g ⟨s, i, v⟩ ev = some (some ⟨s', i, v'⟩) ∧
        v'.base = v.base)
    (hinv : ∀ v', Inv e (g % L.block) ⟨s, i, v⟩ → Inv e (g % L.block) ⟨s', i, v'⟩)
    {P : (Nat → Option Value) → Prop}
    (hP : ∀ (t : TState) R, AtD e L g R0 ⟨s, i, v⟩ t →
      (∀ r, r ∉ writesOf ins.op → R r = t.regs r) → P R)
    (hseg : Inv e (g % L.block) ⟨s, i, v⟩ →
      SegL L g (Site.pc s + 1) (Site.pc s') P (AtR e L g R0 ⟨s', i, v⟩)) :
    StepAtL e L g R0 ⟨s, i, v⟩ := by
  refine stepAt_of hcode hloc hg ?_
  intro t ev u ha hi hf
  obtain ⟨v', hv, hb⟩ := hn hf
  refine .inr ⟨⟨s', i, v'⟩, hv, hinv v' hi, ?_⟩
  have hev : EvPost t (writesOf ins.op) u :=
    callbackFrame_fires (hfr t ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩) hf
  have hpc : t.pc = Site.pc s := ha.1
  rw [← hpc] at hseg
  exact reaches_of_post hev (fun R h => hP t R ha h)
    ((hseg hi).mono (fun _ h => h) (fun _ h => atR_congr hb h))

end Cross

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end
