-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5RulesF
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Typed
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Ev

/-! ## Ref.SoftmaxStrictV5Ev -/

section

public section

/-! # The typed invariant across the softmax's events (pure V5)

`SWf ev`: what the window assumes of the lane's events (the native form of the legacy `LWf`): the
words of the `tcgen05.ld`s are `D32`, the warp broadcasts of 1261 and 2603 return a word, the
shared load of 2252 and the butterfly shuffles return `D32` data, and the bias loads rebuild.

`ev_inv`: an event of the window whose guard holds (pc 2565 excepted), fired from a state of the
invariant under `SWf`, continues in a state of the invariant. A guarded event whose guard fails is
a local skip, kept by `tau_inv`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame
open Ref.Epilogue (D32)

noncomputable section

variable {L : Launch} {g : Nat}

/-- **The events the window assumes well-formed.** -/
structure SWf (e : Event) : Prop where
  /-- The words the `tcgen05.ld`s (pcs 1265, 2260, 2607) return are `D32`. -/
  tc : ∀ a vals sh, e.pc ∈ [1265, 2260, 2607] → e.kind = .tc (.ld a vals sh) →
    ∀ v ∈ vals, D32 v
  /-- The warp broadcasts of the pcs 1261 and 2603 return a 32-bit word. -/
  idx : e.pc = 1261 ∨ e.pc = 2603 → ∀ m av bv cv recv ok,
    e.kind = .shfl m av bv cv recv ok → ∃ x, recv = b32 x
  /-- The shared load of the row sums (pc 2252) returns a `D32` datum. -/
  ld : e.pc = 2252 → ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧ D32 v
  /-- The loads of the bias words (the preloads and the loop's) return a datum. -/
  bias : e.pc % 2 = 0 → (680 ≤ e.pc ∧ e.pc ≤ 806 ∨ 1124 ≤ e.pc ∧ e.pc ≤ 1250) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v
  /-- The butterfly shuffles of the maxima and the sums return `D32` data. -/
  bfly : e.pc ∈ [1838, 2234, 2242, 2244, 2246, 2248, 2253, 2255] →
    ∀ m av bv cv recv ok, e.kind = .shfl m av bv cv recv ok → D32 recv

/-! ## The window's event forms -/

/-- The destination of a full shuffle of one register without a validity predicate. -/
@[expose] def shflD (w : WarpInstr) : Option Nat :=
  match w.rule, w.kind, w.dsts, w.srcs, w.mask with
  | some .threadShfl, .shfl _, [some d], [_, _, _], some _ => some d
  | _, _, _, _, _ => none

/-- The destination of a weak load of one register through a register address. -/
@[expose] def loadD (a : MemAccess) : Option Nat :=
  match a.rule, a.locSpace?, a.addr.base, a.kind, a.sem, a.nc, a.dsts with
  | some .threadAccess, some _, .reg _ _, .load, .weak, false, [some d] => some d
  | _, _, _, _, _, _, _ => none

/-- A position of the bias loads. -/
@[expose] def biasPc (pc : Nat) : Bool :=
  pc % 2 == 0 && (680 ≤ pc && pc ≤ 806 || 1124 ≤ pc && pc ≤ 1250)

/-- **The event forms of the window**, with the positions `SWf` speaks of. -/
@[expose] def evOk (pc : Nat) : Op → Bool
  | .setMaxReg .. | .barSync .. | .barSyncN .. | .tcWaitLd | .tcWaitSt | .tcSt .. => true
  | .mbarWait .. => true
  | .mbarArrive _ _ _ _ cl _ _ st => !cl && st.isNone
  | .tcLd _ _ sh red => red.isNone && [1265, 2260].contains pc &&
      match sh with
      | .packed16 _ => false
      | _ => true
  | .warp w => (shflD w).isSome &&
      (pc == 1261 || [1838, 2234, 2242, 2244, 2246, 2248, 2253, 2255].contains pc)
  | .mem a => match a.kind with
    | .store => a.srcs.length == 1
    | .load => (loadD a).isSome && (pc == 2252 || (biasPc pc && a.space == some .global))
    | _ => false
  | _ => false

/-- The event forms of the code from position `pc` on. -/
@[expose] def evFrom : Nat → List Instr → Bool
  | _, [] => true
  | pc, ins :: rest =>
    (!inDom pc || ins.op.isLocal || pc == 2565 || evOk pc ins.op) &&
      (Nat.blt 2565 pc || evFrom (pc + 1) rest)

set_option maxRecDepth 100000 in
theorem ev_from : evFrom 574 (kernel.code.drop 574) = true := by decide +kernel

private theorem evFrom_at : ∀ {pc : Nat} {l : List Instr}, evFrom pc l = true →
    ∀ (k : Nat) (ins : Instr), l[k]? = some ins → inDom (pc + k) = true → pc + k ≤ 2565 →
      (ins.op.isLocal || pc + k == 2565 || evOk (pc + k) ins.op) = true
  | _, [], _, _, _, h, _, _ => by simp at h
  | pc, i :: l, h, k, ins, hk, hd, hle => by
    simp only [evFrom, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rw [Nat.add_zero] at hd ⊢
      rcases h1 with ((h1 | h1) | h1) | h1
      · rw [hd] at h1; cases h1
      · simp [h1]
      · simp [h1]
      · simp [h1]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      rcases h2 with h2 | h2
      · omega
      · have := evFrom_at h2 k ins hk (by rw [show pc + 1 + k = pc + (k + 1) by omega]; exact hd)
          (by omega)
        rwa [show pc + 1 + k = pc + (k + 1) by omega] at this

theorem evOk_of {pc : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hd : inDom pc = true) (hl : ins.op.isLocal = false) (h2565 : pc ≠ 2565) :
    evOk pc ins.op = true := by
  obtain ⟨h1, h2⟩ := dom_range hd
  have he : 574 + (pc - 574) = pc := by omega
  have hk : (kernel.code.drop 574)[pc - 574]? = some ins := by
    rw [List.getElem?_drop, he]; exact hc
  have := evFrom_at ev_from (pc - 574) ins hk (by rw [he]; exact hd) (by omega)
  rw [he] at this
  simpa [hl, h2565] using this

/-! ## The continuations -/

/-- **A good continuation of an event** of `op` at `pc` from `t`: at the next position, no
pending access, no fault, the registers outside the writes kept, the written ones of the event's
tags (`evTags`), and the words of a `tcgen05.ld` `D32`. -/
@[expose] def EvGood (pc : Nat) (op : Op) (t u : TState) : Prop :=
  u.pc = t.pc + 1 ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = none ∧
    (∀ r, r ∉ eventWrites op → u.regs r = t.regs r) ∧ EnvTyped (evTags pc op) u ∧
    ∀ ds ta sh red, op = .tcLd ds ta sh red → ∀ w ∈ eventWrites op, ∃ v, u.regs w = some v ∧
      D32 v

private theorem good_next {pc : Nat} {op : Op} {t : TState} (hs : t.sub = 0) (ha : t.acc = [])
    (hf : t.fault = none) (hev : evTags pc op = [])
    (htc : ∀ ds ta sh red, op ≠ .tcLd ds ta sh red) : EvGood pc op t (next t) :=
  ⟨rfl, hs, ha, hf, fun _ _ => rfl, (by rw [hev]; intro r tg h; cases h),
    fun ds ta sh red h => absurd h (htc ds ta sh red)⟩

theorem setRegs_get (t : TState) :
    ∀ (ds : List Nat) (vs : List Value), ds.length = vs.length →
      ∀ r ∈ ds, ∃ v ∈ vs, (setRegs t ds vs).regs r = some v
  | [], _, _, r, h => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | d :: ds, v :: vs, hl, r, hr => by
    simp only [setRegs]
    by_cases hm : r ∈ ds
    · obtain ⟨x, hx, he⟩ := setRegs_get (setReg t d v) ds vs (by simpa using hl) r hm
      exact ⟨x, List.mem_cons_of_mem _ hx, he⟩
    · have hrd : r = d := by simpa [hm] using hr
      subst hrd
      refine ⟨v, List.mem_cons_self, ?_⟩
      rw [setRegs_regs_of_not_mem hm]
      simp [setReg]

/-- The continuation of a shuffle. -/
theorem fires_shflD {t : TState} {w : WarpInstr} {d pc : Nat} {e : Event} {u : TState}
    (hw : shflD w = some d) (hf : Fires pc (warpTmpl L g t w) e (some u)) :
    w.dsts = [some d] ∧ (∃ m, w.kind = .shfl m) ∧
      ∃ m av bv cv recv ok, e = ⟨pc, .shfl m av bv cv recv ok⟩ ∧ u = next (setReg t d recv) := by
  unfold shflD at hw
  split at hw
  · rename_i m d' a b c mask h1 h2 h3 h4 h5
    cases hw
    unfold warpTmpl at hf
    rw [h1, h2, h3, h4, h5] at hf
    simp only [List.head?_nil, Option.join_none] at hf
    refine ⟨h3, ⟨m, h2⟩, ?_⟩
    unfold shflTmpl at hf
    split at hf
    · split_ifs at hf
      · simp only [Fires] at hf
        obtain ⟨recv, ok, rfl, hu⟩ := hf
        exact ⟨_, _, _, _, recv, ok, rfl, Option.some.inj hu⟩
      all_goals simp [Fires] at hf
    all_goals simp [Fires] at hf
  · cases hw

/-- The continuation of a weak load of one register. -/
theorem fires_loadD {t : TState} {a : MemAccess} {d pc : Nat} {e : Event} {u : TState}
    (hd : loadD a = some d) (hf : Fires pc (memTmpl Assumptions.all L g t a) e (some u)) :
    a.dsts = [some d] ∧ a.kind = .load ∧ ∃ x bs, e = ⟨pc, .rd x bs⟩ ∧ u = afterLoad t [d] bs := by
  unfold loadD at hd
  split at hd
  · rename_i sp base w h1 h2 h3 h4 h5 h6 h7
    cases hd
    refine ⟨h7, h4, ?_⟩
    have hr : a.regs = [d] := by simp [MemAccess.regs, h7]
    rw [memTmpl_load h1 h2 h3 h4 h5, h6, hr] at hf
    unfold loadTmpl at hf
    split at hf
    · simp only [Fires, reduceCtorEq, and_false] at hf
    · simp only [Bool.false_eq_true, ↓reduceIte, Fires] at hf
      obtain ⟨bs, -, rfl, hu⟩ := hf
      exact ⟨_, bs, rfl, Option.some.inj hu⟩
  · cases hd

private theorem pred_typed {t : TState} {p : Nat} {b : Bool} :
    EnvTyped [(p, .pred)] (next (setReg t p (.pred b))) := by
  intro r tg h
  simp only [List.lookup_cons, List.lookup_nil] at h
  split at h
  · rename_i hr
    obtain rfl := beq_iff_eq.mp hr
    cases h
    exact ⟨_, by simp [next, setReg], b, rfl⟩
  · cases h

private theorem lookup_map {ds : List Nat} {x tg : VTag} {r : Nat}
    (h : (ds.map (·, x)).lookup r = some tg) : r ∈ ds ∧ tg = x := by
  induction ds with
  | nil => cases h
  | cons d ds ih =>
    simp only [List.map_cons, List.lookup_cons] at h
    split at h
    · rename_i hr
      obtain rfl := beq_iff_eq.mp hr
      exact ⟨List.mem_cons_self, (Option.some.inj h).symm⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

private theorem load_typed {pc d : Nat} {a : MemAccess} {u : TState} {v : Value}
    (hds : a.dsts = [some d]) (hv : u.regs d = some v) (hD : FloatDatum .f32 v) :
    EnvTyped (evTags pc (.mem a)) u := by
  intro r tg hl
  simp only [evTags, hds] at hl
  split at hl
  · rename_i heq
    simp only [List.cons.injEq, Option.some.injEq, and_true] at heq
    subst heq
    simp only [List.lookup_cons, List.lookup_nil] at hl
    split at hl
    · rename_i hr
      obtain rfl := beq_iff_eq.mp hr
      cases hl
      exact ⟨v, hv, hD⟩
    · cases hl
  · cases hl

/-- **The continuation of a window event is good.** -/
theorem ev_good {t u : TState} {op : Op} {ev : Event} (hs : t.sub = 0) (ha : t.acc = [])
    (hf0 : t.fault = none) (hok : evOk t.pc op = true)
    (hf : Fires t.pc (eventTmpl Assumptions.all L g t op) ev (some u)) (hw : SWf ev) :
    EvGood t.pc op t u := by
  have hpc : ev.pc = t.pc := fires_source_pc hf
  cases op
  case setMaxReg inc n =>
    simp only [eventTmpl, SetMaxNReg.tmpl] at hf
    split at hf
    · obtain ⟨_, -, hu⟩ := hf
      cases hu
      exact good_next hs ha hf0 rfl (fun _ _ _ _ h => by cases h)
    · simp [Fires] at hf
  case barSync a al =>
    obtain rfl := fires_async_next (op := .barSync a al) trivial hf
    exact good_next hs ha hf0 rfl (fun _ _ _ _ h => by cases h)
  case barSyncN a b al =>
    obtain rfl := fires_async_next (op := .barSyncN a b al) trivial hf
    exact good_next hs ha hf0 rfl (fun _ _ _ _ h => by cases h)
  case tcWaitLd =>
    obtain rfl := fires_async_next (op := .tcWaitLd) trivial hf
    exact good_next hs ha hf0 rfl (fun _ _ _ _ h => by cases h)
  case tcWaitSt =>
    obtain rfl := fires_async_next (op := .tcWaitSt) trivial hf
    exact good_next hs ha hf0 rfl (fun _ _ _ _ h => by cases h)
  case tcSt ta ss sh =>
    obtain ⟨_, _, -, rfl⟩ := fires_tcSt hf rfl
    exact good_next hs ha hf0 rfl (fun _ _ _ _ h => by cases h)
  case mbarArrive base off tx count cl rel sc st =>
    simp only [evOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      Option.isNone_iff_eq_none] at hok
    obtain ⟨rfl, rfl⟩ := hok
    have hm : CallbackFrame (· = next t) (eventTmpl Assumptions.all L g t
        (.mbarArrive base off tx count false rel sc none)) := by
      refine Ref.Softmax.frame_widen ?_
      simp only [tmaTmpl]
      apply ofExec_frame
      split <;>
      · apply allOk_bind; intro m
        apply allOk_bind; intro x
        apply allOk_bind; intro n
        rfl
    obtain rfl := callbackFrame_fires hm hf
    exact good_next hs ha hf0 rfl (fun _ _ _ _ h => by cases h)
  case mbarWait p base off par acq sc =>
    have hm : CallbackFrame (fun u => ∃ b, u = next (setReg t p (.pred b)))
        (eventTmpl Assumptions.all L g t (.mbarWait p base off par acq sc)) := by
      refine Ref.Softmax.frame_widen ?_
      simp only [tmaTmpl]
      apply ofExec_frame
      apply allOk_bind; intro m
      apply allOk_bind; intro q
      exact fun ok => ⟨ok, rfl⟩
    obtain ⟨b, rfl⟩ := callbackFrame_fires hm hf
    refine ⟨rfl, hs, ha, hf0, fun r hr => ?_, pred_typed, fun _ _ _ _ h => by cases h⟩
    have : r ≠ p := fun h => hr (by simp [eventWrites, h])
    simp [next, setReg, Function.update_of_ne this]
  case tcLd ds ta sh red =>
    simp only [evOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
    obtain ⟨⟨rfl, hpcs⟩, hsh⟩ := hok
    have hsh' : ∀ s, sh ≠ .packed16 s := by rintro s rfl; simp at hsh
    obtain ⟨a, vals, hlen, rfl, rfl⟩ := fires_tcLd hsh' hf rfl
    have hD : ∀ v ∈ vals, D32 v :=
      hw.tc a vals sh (by simp only [List.contains_iff_mem] at hpcs; simp at hpcs ⊢; omega) rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := Ref.Softmax.setRegs_fields (next t) ds vals
    refine ⟨h1, h2.trans hs, h3.trans ha, h4.trans hf0,
      fun r hr => h5 r (fun h => hr (by simp [eventWrites, h])), ?_, ?_⟩
    · intro r tg hl
      obtain ⟨hr, rfl⟩ := lookup_map hl
      obtain ⟨v, hv, he⟩ := setRegs_get (next t) ds vals hlen.symm r hr
      exact ⟨v, he, d32_datum (hD v hv)⟩
    · intro ds' ta' sh' red' h w hw'
      cases h
      simp only [eventWrites, Option.map_none, Option.toList_none, List.append_nil] at hw'
      obtain ⟨v, hv, he⟩ := setRegs_get (next t) ds vals hlen.symm w hw'
      exact ⟨v, he, hD v hv⟩
  case warp w =>
    simp only [evOk, Bool.and_eq_true, Option.isSome_iff_exists, Bool.or_eq_true,
      beq_iff_eq] at hok
    obtain ⟨⟨d, hd⟩, hpcs⟩ := hok
    obtain ⟨hds, ⟨m, hk⟩, m', av, bv, cv, recv, ok, rfl, rfl⟩ :=
      fires_shflD (L := L) (g := g) hd hf
    have hew : eventWrites (.warp w) = [d] := by simp [eventWrites, Proof.writesRegs, hds]
    refine ⟨rfl, hs, ha, hf0, fun r hr => ?_, ?_, fun _ _ _ _ h => by cases h⟩
    · rw [hew] at hr
      simp [next, setReg, Function.update_of_ne (show r ≠ d by simpa using hr)]
    · intro r tg hl
      simp only [evTags, hk, hds, List.lookup_cons, List.lookup_nil] at hl
      split at hl
      · rename_i hr
        obtain rfl := beq_iff_eq.mp hr
        cases hl
        refine ⟨recv, by simp [next, setReg], ?_⟩
        by_cases h1261 : t.pc = 1261
        · obtain ⟨x, rfl⟩ := hw.idx (.inl h1261) _ _ _ _ _ _ rfl
          simp only [h1261, beq_self_eq_true, ↓reduceIte]
          exact ⟨_, rfl⟩
        · have hb : t.pc ∈ [1838, 2234, 2242, 2244, 2246, 2248, 2253, 2255] := by
            rcases hpcs with h | h
            · exact absurd h h1261
            · simpa using h
          simp only [show (t.pc == 1261) = false by simpa using h1261, Bool.false_eq_true,
            ↓reduceIte]
          exact d32_datum (hw.bfly hb _ _ _ _ _ _ rfl)
      · cases hl
  case mem a =>
    simp only [evOk] at hok
    split at hok
    · rename_i hk
      obtain ⟨_, _, -, rfl⟩ := fires_st hk hf
      obtain ⟨o, ho⟩ : ∃ o, a.srcs = [o] := by
        match h : a.srcs, hok with
        | [o], _ => exact ⟨o, rfl⟩
      have hu : afterStore t a.srcs = next t := by
        cases t; simp_all [afterStore, next]
      rw [hu]
      exact good_next hs ha hf0 (by simp [evTags, hk]) (fun _ _ _ _ h => by cases h)
    · rename_i hk
      simp only [Bool.and_eq_true, Option.isSome_iff_exists, Bool.or_eq_true,
        beq_iff_eq] at hok
      obtain ⟨⟨d, hd⟩, hpcs⟩ := hok
      obtain ⟨hds, -, x, bs, rfl, rfl⟩ := fires_loadD hd hf
      have hew : eventWrites (.mem a) = [d] := by
        simp [eventWrites, Proof.writesRegs, MemAccess.regs, hds]
      have kept : ∀ {v : Value} r, r ∉ eventWrites (.mem a) →
          ({ setReg t d v with pc := t.pc + 1, sub := 0, acc := [] } : TState).regs r =
            t.regs r := by
        intro v r hr
        rw [hew] at hr
        simp [setReg, Function.update_of_ne (show r ≠ d by simpa using hr)]
      rcases hpcs with h2252 | ⟨hb, hsp⟩
      · obtain ⟨v, hv, hD⟩ := hw.ld h2252 x bs rfl
        rw [afterLoad_ok hs ha hv]
        exact ⟨rfl, rfl, rfl, hf0, kept, load_typed hds (by simp [setReg]) (d32_datum hD),
          fun _ _ _ _ h => by cases h⟩
      · simp only [biasPc, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]
          at hb
        obtain ⟨v, hv⟩ := hw.bias hb.1 hb.2 x bs rfl
        rw [afterLoad_ok hs ha hv]
        refine ⟨rfl, rfl, rfl, hf0, kept, ?_, fun _ _ _ _ h => by cases h⟩
        have : evTags t.pc (.mem a) = [] := by simp [evTags, hsp]
        rw [this]; intro r tg h; cases h
    · simp at hok
  all_goals simp [evOk] at hok

private theorem tcLd_of {op : Op} (h : (match op with | .tcLd .. => true | _ => false) = true) :
    ∃ ds ta sh red, op = .tcLd ds ta sh red := by
  split at h
  · exact ⟨_, _, _, _, rfl⟩
  · cases h

/-- **An event keeps the typed invariant**: an event of the window (pc 2565 excepted) whose guard
holds, fired from a state of the invariant with a well-formed event, continues in a state of the
invariant. -/
theorem ev_inv {t u : TState} {ins : Instr} {ev : Event} (hi : Inv L t)
    (hc : kernel.code[t.pc]? = some ins) (hloc : ins.op.isLocal = false)
    (h2565 : t.pc ≠ 2565)
    (hf : Fires t.pc (eventTmpl Assumptions.all L g t ins.op) ev (some u)) (hw : SWf ev) :
    Inv L u := by
  obtain ⟨hd, hf0, hs, ha, htab, hev, hval, hsh⟩ := hi
  have hok := okIns_of hc hd
  have hshi := shIns_of hc hd
  have hfa := factIns_of hc hd
  simp only [okIns, hloc, Bool.false_eq_true, ↓reduceIte, okEvent, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true] at hok
  unfold shIns at hshi
  simp only [hloc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true] at hshi
  unfold factIns at hfa
  simp only [hloc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hfa
  rcases hok with h | ⟨⟨⟨⟨⟨hd1, -⟩, -⟩, hent⟩, hnev⟩, hst⟩
  · exact absurd h h2565
  rcases hshi with h | ⟨⟨-, hshw⟩, hshs⟩
  · exact absurd h h2565
  obtain ⟨hpc, hsu, hau, hfu, hfr, hty, htc⟩ :=
    ev_good hs ha hf0 (evOk_of hc hd hloc h2565) hf hw
  obtain ⟨h1, h2⟩ := tab_next (pc := t.pc) (pc' := t.pc + 1) (by omega)
    (fun q h1 h2 => by omega) htab hev (envEntails_sound hent hty) hfr hst
    (fun w hw he => by
      have := List.all_eq_true.mp hnev w hw
      simp [he] at this)
  have h3 := sh_next (pc := t.pc) (pc' := t.pc + 1) (by omega) (fun q h1 h2 => by omega) hsh
    (fun w hw k hk => by
      have := List.all_eq_true.mp hshw w hw
      rw [hk] at this
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        Bool.or_eq_true] at this
      obtain ⟨rfl, h | h⟩ := this
      · cases htg : tagAt w (t.pc + 1) with
        | none => rw [htg] at h; cases h
        | some tg =>
          obtain ⟨v, hv, hsat⟩ := h1 w tg htg
          exact ⟨v, hv, tagD32_sat (htg ▸ h) hsat⟩
      · obtain ⟨ds, ta, sh, red, hop⟩ := tcLd_of h
        exact htc ds ta sh red hop w hw) hfr hshs
  refine ⟨hpc ▸ hd1, hfu, hsu, hau, hpc ▸ h1, hpc ▸ h2, ⟨?_, fun h600 => ?_⟩, hpc ▸ h3⟩
  · rw [hfr 525 (by simpa using hfa.1.1)]
    exact hval.1
  · have := hfa.1.2
    omega

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end
