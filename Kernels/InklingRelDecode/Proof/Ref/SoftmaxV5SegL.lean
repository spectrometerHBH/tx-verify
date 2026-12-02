-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.V5.Cert.ShardLookup
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Seg

/-! ## Ref.SoftmaxV5SegL -/

section

public section

/-! # Local crossings with local undefined behaviour (`Ref/SoftmaxV5SegL.lean`)

`Reaches` and `Seg` (`Ref/SoftmaxV5Seg.lean`) end a crossing either at its target or at a state
whose next event is undefined behaviour. Every such state the control layer builds is *local*:
the state has faulted, or its instruction is local, or its guard cannot be read (`LocUb`). In
particular the undefined behaviour is never a site event of the next site. `ReachesL` and `SegL`
carry this locality; `ReachesL.weak` and `SegL.weak` forget it. The combinators of this file are
the strict copies of those of `Ref/SoftmaxV5Seg.lean`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert

noncomputable section

variable {L : Launch} {g : Nat}

/-! ## Local undefined behaviour -/

/-- A state whose undefined behaviour is local: it has faulted, or its instruction is local, or
its guard cannot be read. -/
@[expose] def LocUb (u : TState) : Prop :=
  u.fault ≠ none ∨ ∃ ins, kernel.code[u.pc]? = some ins ∧
    (ins.op.isLocal = true ∨ ∃ f, guardHolds u ins.guard = .error f)

theorem locUb_fault {u : TState} {f : Fault} (h : u.fault = some f) : LocUb u :=
  .inl (by simp [h])

theorem locUb_local {u : TState} {ins : Instr} (hc : kernel.code[u.pc]? = some ins)
    (hl : ins.op.isLocal = true) : LocUb u :=
  .inr ⟨ins, hc, .inl hl⟩

theorem locUb_guard {u : TState} {ins : Instr} {f : Fault} (hc : kernel.code[u.pc]? = some ins)
    (hg : guardHolds u ins.guard = .error f) : LocUb u :=
  .inr ⟨ins, hc, .inr ⟨f, hg⟩⟩

/-! ## Strict crossings -/

/-- `Reaches` whose undefined behaviour is local. -/
@[expose] def ReachesL (L : Launch) (g : Nat) (t : TState) (b : Nat)
    (Q : (Nat → Option Value) → Prop) : Prop :=
  ∃ u, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u ∧
    ((u.pc = b ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = none ∧ Q u.regs) ∨
      ∃ f, out kernel Assumptions.all L g u = .ev (.ub f) ∧ LocUb u)

/-- `Seg` whose undefined behaviour is local. -/
@[expose] def SegL (L : Launch) (g : Nat) (a b : Nat) (P Q : (Nat → Option Value) → Prop) :
    Prop :=
  ∀ t : TState, t.pc = a → t.sub = 0 → t.acc = [] → t.fault = none → P t.regs →
    ReachesL L g t b Q

theorem ReachesL.weak {t : TState} {b : Nat} {Q : (Nat → Option Value) → Prop}
    (h : ReachesL L g t b Q) : Reaches L g t b Q := by
  obtain ⟨u, hu, hq | ⟨f, hf, -⟩⟩ := h
  · exact ⟨u, hu, .inl hq⟩
  · exact ⟨u, hu, .inr ⟨f, hf⟩⟩

theorem SegL.weak {a b : Nat} {P Q : (Nat → Option Value) → Prop} (h : SegL L g a b P Q) :
    Seg L g a b P Q :=
  fun t hpc hs ha hf hp => (h t hpc hs ha hf hp).weak

theorem SegL.refl {a : Nat} {P Q : (Nat → Option Value) → Prop} (h : ∀ r, P r → Q r) :
    SegL L g a a P Q :=
  fun t hpc hs ha hf hp => ⟨t, .refl, .inl ⟨hpc, hs, ha, hf, h _ hp⟩⟩

theorem ReachesL.comp {t : TState} {b c : Nat} {Q R : (Nat → Option Value) → Prop}
    (h : ReachesL L g t b Q) (h' : SegL L g b c Q R) : ReachesL L g t c R := by
  obtain ⟨u, hu, hq | hub⟩ := h
  · obtain ⟨hpc, hs, ha, hf, hq⟩ := hq
    obtain ⟨v, hv, hr⟩ := h' u hpc hs ha hf hq
    exact ⟨v, hu.trans hv, hr⟩
  · exact ⟨u, hu, .inr hub⟩

theorem SegL.comp {a b c : Nat} {P Q R : (Nat → Option Value) → Prop}
    (h : SegL L g a b P Q) (h' : SegL L g b c Q R) : SegL L g a c P R :=
  fun t hpc hs ha hf hp => (h t hpc hs ha hf hp).comp h'

theorem SegL.mono {a b : Nat} {P P' Q Q' : (Nat → Option Value) → Prop}
    (h : SegL L g a b P Q) (hp : ∀ r, P' r → P r) (hq : ∀ r, Q r → Q' r) :
    SegL L g a b P' Q' := by
  intro t hpc hs ha hf hp'
  obtain ⟨u, hu, ⟨h1, h2, h3, h4, h5⟩ | hub⟩ := h t hpc hs ha hf (hp _ hp')
  · exact ⟨u, hu, .inl ⟨h1, h2, h3, h4, hq _ h5⟩⟩
  · exact ⟨u, hu, .inr hub⟩

/-- A crossing that ends in a case split on its inputs. -/
theorem SegL.cases {a b : Nat} {P Q : (Nat → Option Value) → Prop} (c : Prop)
    (h1 : c → SegL L g a b P Q) (h2 : ¬ c → SegL L g a b P Q) : SegL L g a b P Q := by
  by_cases hc : c
  · exact h1 hc
  · exact h2 hc

/-- Local undefined behaviour at the current state. -/
theorem reachesL_ub {t : TState} {b : Nat} {Q : (Nat → Option Value) → Prop} {f : Fault}
    (h : out kernel Assumptions.all L g t = .ev (.ub f)) (hl : LocUb t) : ReachesL L g t b Q :=
  ⟨t, .refl, .inr ⟨f, h, hl⟩⟩

/-- A faulted state. -/
theorem reachesL_fault {t : TState} {b : Nat} {Q : (Nat → Option Value) → Prop} {f : Fault}
    (h : t.fault = some f) : ReachesL L g t b Q :=
  reachesL_ub (f := f) (by simp [out, h]) (locUb_fault h)

/-- One local step, then a crossing. -/
theorem reachesL_tau {t u : TState} {b : Nat} {Q : (Nat → Option Value) → Prop}
    (h : out kernel Assumptions.all L g t = .tau u) (hu : ReachesL L g u b Q) :
    ReachesL L g t b Q := by
  obtain ⟨v, hv, hr⟩ := hu
  exact ⟨v, .head h hv, hr⟩

/-! ## The havoc crossing -/

private theorem landsL {op : Op} {t u : TState} {b : Nat} (hs : forward op t.pc b = true)
    (h : Proof.LocalFrame op t u) : t.pc < u.pc ∧ u.pc ≤ b ∨ u.pc = t.pc + 1 := by
  rcases h.pc with h | h
  · unfold Proof.nextPc at h
    split at h
    · simp only [forward, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact .inl ⟨h ▸ hs.1, h ▸ hs.2⟩
    · exact .inr h
  · unfold Proof.BrxTarget at h
    split at h
    · simp [forward] at hs
    · exact h.elim

private theorem not_mem_of_allL {keep : List Nat} {l : List Nat}
    (h : l.all (fun r => !keep.contains r) = true) {r : Nat} (hr : r ∈ keep) : r ∉ l := by
  intro hm
  have := List.all_eq_true.mp h r hm
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hr] at this
  cases this

/-- **The havoc crossing**, strict. -/
theorem havocL_from {tab : Nat → Option Hook} {keep W : List Nat} {offs : List (Nat × Bool)}
    {a b : Nat} {P : (Nat → Option Value) → Prop}
    (hh : Hooks L g tab) (hlen : b ≤ kernel.code.length)
    (hc : check tab keep offs a b ((kernel.code.drop a).take (b - a)) = true)
    (hW : ∀ pc, a ≤ pc → pc < b → ∀ r ∈ Proof.writesRegs (instrAt pc).op, r ∈ W)
    (hWh : ∀ pc h, a ≤ pc → pc < b → tab pc = some h → ∀ r ∈ h.writes, r ∈ W)
    (hP : Stable keep W P) (hoff : ∀ R, P R → ∀ x ∈ offs, R x.1 = some (.pred x.2))
    {t : TState} (ha : a ≤ t.pc) (hb : t.pc ≤ b) (hs : t.sub = 0) (hacc : t.acc = [])
    (hf : t.fault = none) (hp : P t.regs) : ReachesL L g t b P := by
  by_cases he : t.pc = b
  · exact ⟨t, .refl, .inl ⟨he, hs, hacc, hf, hp⟩⟩
  have hlt : t.pc < b := by omega
  let ins := kernel.code[t.pc]'(by omega)
  have hcode : kernel.code[t.pc]? = some ins := List.getElem?_eq_getElem (by omega)
  have hinstr : instrAt t.pc = ins := by simp [instrAt, hcode]
  have hm : (ins, t.pc) ∈ (((kernel.code.drop a).take (b - a)).zipIdx a) := by
    apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
    refine ⟨ha, ?_⟩
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le ha]
    exact hcode
  have hck := List.all_eq_true.mp hc _ hm
  simp only [checkIns] at hck
  have hWt : ∀ r ∈ Proof.writesRegs ins.op, r ∈ W := hinstr ▸ hW t.pc ha hlt
  have cont : ∀ u : TState, out kernel Assumptions.all L g t = .tau u → t.pc < u.pc →
      u.pc ≤ b → u.sub = 0 → u.acc = [] → u.fault = none → P u.regs → ReachesL L g t b P := by
    intro u hout h1 h2 h3 h4 h5 h6
    exact reachesL_tau hout
      (havocL_from hh hlen hc hW hWh hP hoff (by omega) h2 h3 h4 h5 h6)
  split at hck
  · rename_i hloc
    obtain ⟨⟨hfw, hwk⟩, hhook⟩ := by simpa only [Bool.and_eq_true] using hck
    cases hg : guardHolds t ins.guard with
    | error f =>
      exact reachesL_ub (f := f) (by simp [out, hf, hcode, hg]) (locUb_guard hcode hg)
    | ok gb =>
      cases gb with
      | false =>
        refine cont (skip t) (by simp [out, hf, hcode, hg]) (by simp [skip]) (by simp [skip]; omega)
          rfl rfl (by simp [skip, hf]) (by simpa [skip] using hp)
      | true =>
        cases hex : execLocalA Assumptions.all L g t ins.op with
        | error f =>
          exact reachesL_ub (f := f) (by simp [out, hf, hcode, hg, hloc, hex])
            (locUb_local hcode hloc)
        | ok u =>
          have hout : out kernel Assumptions.all L g t = .tau u := by
            simp [out, hf, hcode, hg, hloc, hex]
          unfold execLocalA at hex
          split at hex
          · rename_i v hv
            obtain ⟨asmp, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
            obtain ⟨h, htab, hpc, hsub, hacc', hfu, hreg⟩ :=
              hh t asmp u hs hacc ham (hex ▸ hr)
            simp only [htab, Bool.and_eq_true, decide_eq_true_eq] at hhook
            refine cont u hout (hpc ▸ hhook.1.1) (hpc ▸ hhook.1.2) hsub hacc' (hfu.trans hf) ?_
            refine hP _ _ (fun r hr => hreg r (not_mem_of_allL hhook.2 hr)) (fun r hr => ?_) hp
            exact hreg r (fun hm => hr (hWh t.pc h ha hlt htab r hm))
          · have frame := localFrameOfRule hex
            have hregs : P u.regs := by
              refine hP _ _ (fun r hr => frame.regs r (not_mem_of_allL hwk hr))
                (fun r hr => ?_) hp
              exact frame.regs r (fun hm => hr (hWt r hm))
            rcases landsL hfw frame with ⟨h1, h2⟩ | h1
            · exact cont u hout h1 h2 (frame.sub.trans hs) (frame.acc.trans hacc)
                (frame.fault.trans hf) hregs
            · exact cont u hout (by omega) (by omega) (frame.sub.trans hs) (frame.acc.trans hacc)
                (frame.fault.trans hf) hregs
  · rename_i hloc
    split at hck
    · rename_i x hx
      have hr := hoff _ hp x (List.contains_iff_mem.mp hck)
      obtain ⟨p, neg⟩ := x
      have hg : guardHolds t ins.guard = .ok false := by
        simp [hx, guardHolds, readReg, hr, bind, Except.bind, pure, Except.pure]
      refine cont (skip t) (by simp [out, hf, hcode, hg]) (by simp [skip]) (by simp [skip]; omega)
        rfl rfl (by simp [skip, hf]) (by simpa [skip] using hp)
    · cases hck
termination_by b - t.pc
decreasing_by omega

/-- **The havoc crossing** of a checked stretch from its first pc, strict. -/
theorem havocL {tab : Nat → Option Hook} {keep W : List Nat} {offs : List (Nat × Bool)}
    {a b : Nat} {P : (Nat → Option Value) → Prop}
    (hh : Hooks L g tab) (hab : a ≤ b) (hlen : b ≤ kernel.code.length)
    (hc : check tab keep offs a b ((kernel.code.drop a).take (b - a)) = true)
    (hW : ∀ pc, a ≤ pc → pc < b → ∀ r ∈ Proof.writesRegs (instrAt pc).op, r ∈ W)
    (hWh : ∀ pc h, a ≤ pc → pc < b → tab pc = some h → ∀ r ∈ h.writes, r ∈ W)
    (hP : Stable keep W P) (hoff : ∀ R, P R → ∀ x ∈ offs, R x.1 = some (.pred x.2)) :
    SegL L g a b P P :=
  fun _ hpc hs ha hf hp =>
    havocL_from hh hlen hc hW hWh hP hoff (by omega) (by omega) hs ha hf hp

/-! ## Single steps and branches -/

/-- One unguarded local instruction whose outcome is known on the states of `P`, strict. -/
theorem seg_oneL {pc : Nat} {op : Op} {P Q : (Nat → Option Value) → Prop}
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (h : ∀ t : TState, t.pc = pc → t.sub = 0 → t.acc = [] → t.fault = none → P t.regs →
      (∃ f, execLocalA Assumptions.all L g t op = .error f) ∨
      ∃ u, execLocalA Assumptions.all L g t op = .ok u ∧ u.pc = pc + 1 ∧ u.sub = 0 ∧
        u.acc = [] ∧ u.fault = none ∧ Q u.regs) :
    SegL L g pc (pc + 1) P Q := by
  intro t hpc hs ha hf hp
  have hc' : kernel.code[t.pc]? = some ⟨none, op⟩ := hpc ▸ hc
  rcases h t hpc hs ha hf hp with ⟨f, he⟩ | ⟨u, he, h1, h2, h3, h4, h5⟩
  · exact reachesL_ub (f := f) (by simp [out, hf, hc', guardHolds, pure, Except.pure, hl, he])
      (locUb_local hc' hl)
  · exact reachesL_tau (u := u) (by simp [out, hf, hc', guardHolds, pure, Except.pure, hl, he])
      ⟨u, .refl, .inl ⟨h1, h2, h3, h4, h5⟩⟩

/-- An unconditional branch, strict. -/
theorem seg_jmpL {pc target : Nat} {uni : Bool} {P : (Nat → Option Value) → Prop}
    (hc : kernel.code[pc]? = some ⟨none, .bra target uni⟩)
    (hemu : Assumptions.emuSites.contains pc = false) : SegL L g pc target P P := by
  intro t hpc hs ha hf hp
  have hc' : kernel.code[t.pc]? = some ⟨none, .bra target uni⟩ := hpc ▸ hc
  have he : execLocalA Assumptions.all L g t (.bra target uni) = .ok { t with pc := target } :=
    (execLocalA_plain (hpc ▸ hemu) rfl).trans rfl
  exact reachesL_tau (u := { t with pc := target })
    (by simp [out, hf, hc', guardHolds, pure, Except.pure, Op.isLocal, he])
    ⟨_, .refl, .inl ⟨rfl, hs, ha, hf, hp⟩⟩

/-- A guarded branch whose predicate is known, strict. -/
theorem seg_braL {pc target p : Nat} {neg uni : Bool} {P : (Nat → Option Value) → Prop}
    (b : Bool) (hc : kernel.code[pc]? = some ⟨some (p, neg), .bra target uni⟩)
    (hemu : Assumptions.emuSites.contains pc = false)
    (hP : ∀ R, P R → R p = some (.pred b)) :
    SegL L g pc (if (b != neg) = true then target else pc + 1) P P := by
  intro t hpc hs ha hf hp
  have hc' : kernel.code[t.pc]? = some ⟨some (p, neg), .bra target uni⟩ := hpc ▸ hc
  have hg : guardHolds t (some (p, neg)) = .ok (b != neg) := by
    simp [guardHolds, readReg, hP _ hp, bind, Except.bind, pure, Except.pure]
  cases hb : (b != neg)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact reachesL_tau (u := skip t) (by simp [out, hf, hc', hg, hb])
      ⟨_, .refl, .inl ⟨by simp [skip, hpc], rfl, rfl, by simp [skip, hf], by simpa [skip]⟩⟩
  · have he : execLocalA Assumptions.all L g t (.bra target uni) = .ok { t with pc := target } :=
      (execLocalA_plain (hpc ▸ hemu) rfl).trans rfl
    simp only [↓reduceIte]
    exact reachesL_tau (u := { t with pc := target })
      (by simp [out, hf, hc', hg, hb, Op.isLocal, he])
      ⟨_, .refl, .inl ⟨rfl, hs, ha, hf, hp⟩⟩

/-- A straight path of plain instructions evaluated by `execPath`, strict. -/
theorem seg_pathL {a b : Nat} {p : List (Nat × Instr)} {P Q : (Nat → Option Value) → Prop}
    (htab : checkCodeTable kernel p)
    (hplain : p.all (fun e => !(Assumptions.emuSites.contains e.1) && plainOp e.2.op) = true)
    (h : ∀ t : TState, t.pc = a → t.sub = 0 → t.acc = [] → t.fault = none → P t.regs →
      ∃ u, execPath [] L g p t = some u ∧ u.pc = b ∧ u.sub = 0 ∧ u.acc = [] ∧
        u.fault = none ∧ Q u.regs) :
    SegL L g a b P Q := by
  intro t hpc hs ha hf hp
  obtain ⟨u, hx, h1, h2, h3, h4, h5⟩ := h t hpc hs ha hf hp
  have hx' : execPath Assumptions.all L g p t = some u := by
    rw [← hx]
    clear hx h hpc hs ha hf hp
    induction p generalizing t with
    | nil => rfl
    | cons e rest ih =>
      obtain ⟨pc, ins⟩ := e
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hplain
      obtain ⟨⟨h1, h2⟩, h3⟩ := hplain
      have htab' : checkCodeTable kernel rest := by
        simp only [checkCodeTable, List.map_cons, List.cons.injEq] at htab; exact htab.2
      simp only [execPath]
      split_ifs with hpc
      · have : execInstr Assumptions.all L g ins t = execInstr [] L g ins t := by
          simp only [execInstr, execLocalA_plain (L := L) (g := g) (hpc ▸ h1) h2,
            execLocalA_nil]
        rw [this]
        cases execInstr [] L g ins t with
        | none => rfl
        | some t1 => exact ih htab' h3 t1
      · rfl
  exact ⟨u, run_rtg (runPath_generic htab hx'), .inl ⟨h1, h2, h3, h4, h5⟩⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end
