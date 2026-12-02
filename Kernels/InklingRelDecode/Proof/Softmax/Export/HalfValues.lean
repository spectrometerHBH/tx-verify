-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Ev
import Kernels.InklingRelDecode.Proof.Softmax.Data.BiasAt
public import Kernels.InklingRelDecode.Proof.Softmax.Data.LaneStops

/-! ## Softmax.Export.HalfAB -/

section

/-! # The registers of the bias packs hold halves

A state of a lane at a pack of the bias words (pcs 816 to 847 for the preloads', 1014 to 1045 for
the loop's) comes from the state after the barrier of pc 575, a preload or the arrival of pc 1013;
the types of the table's registers hold there (the preloads return bf16 numbers, `bias_half`) and
the local steps keep them (`ty_reach`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX.V5.Core (afterLoad_ok)
open PTX.V5.Cert (Holds)
open RegisterFacts (holds_mem holds_of_mem)
open PhaseFacts (evAtB inIvs)
open PTX PTX.Proof PTX.Assumption Control Data Lib
open Iface (Half16 Word32)

variable {Q : Params} {L : Launch} {g : Nat}

set_option maxRecDepth 100000

private theorem keysA_ld (j : Nat) (hj : j < 64) : ∀ r ∈ wKeys .a (681 + 2 * j),
    r = 199 ∨ ∃ i, i ≤ j ∧ r = 263 + i := by
  intro r hr
  have h1 : ¬ 2560 ≤ 681 + 2 * j := by omega
  have h2 : (681 + 2 * j - 678) / 2 = j + 1 := by omega
  have h3 : 681 + 2 * j < 848 := by omega
  have h4 : ¬ 1123 ≤ 681 + 2 * j := by omega
  have h5 : 681 + 2 * j - 816 = 0 := by omega
  simp [wKeys, h1, h3, h4, h5, preCnt, h2, pkCnt, preReg] at hr
  rcases hr with rfl | ⟨i, hi, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨i, by omega, rfl⟩

private theorem keysA_pk (pc : Nat) (h1 : 816 ≤ pc) (h2 : pc < 848) (r : Nat) (h3 : 263 ≤ r)
    (h4 : r < 327) : r ∈ wKeys .a pc := by
  have e1 : ¬ 2560 ≤ pc := by omega
  have e2 : min 64 ((pc - 678) / 2) = 64 := by omega
  simp [wKeys, e1, h2, preCnt, e2, preReg]
  right; left
  exact ⟨r - 263, by omega, by omega⟩

private theorem keysB_pk (pc : Nat) (h1 : 1014 ≤ pc) (h2 : pc < 1046) (i : Nat) (h3 : i < 64) :
    nxtReg i ∈ wKeys .b pc := by
  have e1 : ¬ 2560 ≤ pc := by omega
  have e2 : ¬ 1123 ≤ pc := by omega
  simp [wKeys, e1, e2, h2, nwK]
  left
  exact ⟨i, h3, rfl⟩

private theorem keys_edge : wKeys .a 575 = [199] ∧ wKeys .a 576 = [199] ∧
    (∀ pc, 1012 ≤ pc → pc ≤ 1014 → wKeys .b pc = nwK) := by
  refine ⟨by decide +kernel, by decide +kernel, fun pc h1 h2 => ?_⟩
  rcases (by omega : pc = 1012 ∨ pc = 1013 ∨ pc = 1014) with rfl | rfl | rfl <;> decide +kernel

private theorem region_edge : ∀ pc, 575 ≤ pc → pc ≤ 576 → (inIvs (wIvs .a) pc || evAtB kernel pc) =
    true := by
  intro pc h1 h2
  rcases (by omega : pc = 575 ∨ pc = 576) with rfl | rfl <;> decide +kernel

private theorem region_arr : ∀ pc, 1012 ≤ pc → pc ≤ 1014 →
    (inIvs (wIvs .b) pc || evAtB kernel pc) = true := by
  intro pc h1 h2
  rcases (by omega : pc = 1012 ∨ pc = 1013 ∨ pc = 1014) with rfl | rfl | rfl <;> decide +kernel

private theorem keep575 : (match kernel.code[575]? with
    | some ins => !(EventFrame.eventWrites ins.op).contains 199 | none => true) = true := by
  decide +kernel

private theorem keepLd : ∀ j : Fin 64, (match kernel.code[680 + 2 * j.val]? with
    | some ins => (199 :: (List.range j.val).map (263 + ·)).all fun r =>
        !(EventFrame.eventWrites ins.op).contains r
    | none => true) = true := by
  decide +kernel

private theorem keepArr : ∀ q ∈ [1012, 1013], (match kernel.code[q]? with
    | some ins => nwK.all fun r => !(EventFrame.eventWrites ins.op).contains r
    | none => true) = true := by
  decide +kernel

/-- Instruction `pc` is a guarded load of one register `r`. -/
private def ldB (pc r : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨some (_, false), .mem a⟩ =>
    Ref.SoftmaxStrict.loadD a == some r
  | _ => false

private theorem ldB_spec {pc r : Nat} (h : ldB pc r = true) : ∃ p a,
    kernel.code[pc]? = some ⟨some (p, false), .mem a⟩ ∧
      Ref.SoftmaxStrict.loadD a = some r := by
  unfold ldB at h
  split at h
  · rename_i p a hc
    exact ⟨p, a, hc, beq_iff_eq.mp h⟩
  · cases h

private theorem ld64 : ∀ j : Fin 64, ldB (680 + 2 * j.val) (263 + j.val) = true := by
  decide +kernel

private theorem site_575 (s : Site) (h : s.pc = 575) : s = .bar0 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem site_1013 (s : Site) (h : s.pc = 1012 ∨ s.pc = 1013) :
    s = .bar21 ∨ s = .arrive := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem site_pre (s : Site) (h1 : 680 ≤ s.pc) (h2 : s.pc ≤ 806) (h3 : s.pc % 2 = 0) :
    ∃ j : Fin 64, s = .pre j := by
  cases s with
  | pre j => exact ⟨j, rfl⟩
  | nxt j => simp only [Site.pc] at h2; omega
  | _ => exfalso; revert h1 h2 h3; decide +kernel

/-- **The state after a preload has the types of the table**, or is faulted at the preload. -/
private theorem start_ld {m : Mem0} {X : Execution} {t0 sp : TState} {e : Event} {k j : Nat}
    {ent : Entry} {y : Data.D} (hj : j < 64) (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hk : X.get (g, k) = some e) (hep : e.pc = 680 + 2 * j)
    (hat : (softValEx ent L g).AtD y sp) (hsite : y.c.site = .pre ⟨j, hj⟩) (typ : VTyp y.v)
    (hes : EStep kernel Assumptions.all L g sp e (some t0)) :
    (t0.fault = none ∧ TyGood .a t0) ∨ (t0.fault ≠ none ∧ t0.pc = 680 + 2 * j) := by
  have hspc : sp.pc = 680 + 2 * j := (EventFrame.estep_source_pc hes).symm.trans hep
  obtain ⟨ins, hci, -, hfi⟩ := EventFrame.estep_event_source hes
  obtain ⟨p, a, hc, hld⟩ := ldB_spec (ld64 ⟨j, hj⟩)
  rw [hspc] at hci
  obtain rfl : ins = ⟨some (p, false), .mem a⟩ := Option.some.inj (hci.symm.trans hc)
  obtain ⟨-, -, x, bs, rfl, ht0⟩ := Ref.SoftmaxStrict.fires_loadD hld hfi
  obtain ⟨hsub0, hacc0, hflt⟩ := softVal_plain hat
  have hsub : sp.sub = 0 := hsub0.trans rfl
  have hacc : sp.acc = [] := hacc0.trans rfl
  cases hv : rebuild 3 bs with
  | error f =>
    right
    have : t0 = { sp with fault := some f } := by rw [ht0]; simp [afterLoad, hv]
    subst this
    exact ⟨by simp, hspc⟩
  | ok v =>
    left
    obtain ⟨x', hx'⟩ := bias_half hp hX hf hk (.inl ⟨⟨j, hj⟩, hspc⟩)
    rw [hv] at hx'
    have hvv : v = .float .bf16 x' := Except.ok.inj hx'
    have e0 : t0 = { setReg sp (263 + j) v with pc := sp.pc + 1, sub := 0, acc := [] } := by
      rw [ht0]
      exact V5.Core.afterLoad_ok hsub hacc hv
    have hpc : t0.pc = 681 + 2 * j := by rw [e0]; simp [hspc]; omega
    have h199 : sp.regs 199 = some dflt :=
      (softVal_entryValues hat).zeroHalf
    have hwf : Holds sp.regs (wordF preReg y.v.ld j) := by
      have : Holds sp.regs (wF y) :=
        holds_of_mem fun q w hm => softVal_words hat (q, w) hm
      simpa [wF, hsite, wFS] using this
    refine ⟨by rw [e0]; simpa [setReg] using hflt, ?_, ?_⟩
    · have : inIvs (wIvs .a) (681 + 2 * j) = true := by simp [inIvs, wIvs]; omega
      rw [hpc]
      simp [this]
    · intro r hr
      rw [hpc] at hr
      rcases keysA_ld j hj r hr with rfl | ⟨i, hi, rfl⟩
      · refine ⟨dflt, ?_, tyk_half (by omega) (.inl ⟨0, rfl⟩)⟩
        rw [e0]
        simpa [setReg, show (199 : Nat) ≠ 263 + j by omega] using h199
      · rcases Nat.lt_or_ge i j with hij | hij
        · have hm : (preReg i, y.v.ld i) ∈ wordF preReg y.v.ld j :=
            List.mem_map.mpr ⟨i, List.mem_range.mpr hij, rfl⟩
          have := holds_mem hwf hm
          refine ⟨y.v.ld i, ?_, tyk_half (by omega) (bw_half (typ.ld i))⟩
          rw [e0]
          simp only [setReg]
          rw [Function.update_of_ne (by omega)]
          exact this
        · obtain rfl : i = j := by omega
          refine ⟨v, by rw [e0]; simp [setReg], tyk_half (by omega) ?_⟩
          rw [hvv]
          exact .inr ⟨x', rfl⟩

/-- **The state after the barrier of pc 575 has the types of the table.** -/
private theorem start_bar {t0 sp : TState} {e : Event} {ent : Entry} {y : Data.D}
    (hep : e.pc = 575) (hat : (softValEx ent L g).AtD y sp)
    (hes : EStep kernel Assumptions.all L g sp e (some t0)) : TyGood .a t0 := by
  have hspc : sp.pc = 575 := (EventFrame.estep_source_pc hes).symm.trans hep
  obtain ⟨ins, hci, -, -⟩ := EventFrame.estep_event_source hes
  have hnw : 199 ∉ EventFrame.eventWrites ins.op := by
    have := keep575
    rw [hspc] at hci
    rw [hci] at this
    simpa using this
  have h199 : sp.regs 199 = some dflt := (softVal_entryValues hat).zeroHalf
  have hp := post_pc hes
  rw [hspc] at hp
  have hk : wKeys .a t0.pc = [199] := by
    rcases (by omega : t0.pc = 575 ∨ t0.pc = 576) with h | h <;> rw [h]
    exacts [keys_edge.1, keys_edge.2.1]
  refine ⟨region_edge _ (by omega) (by omega), fun r hr => ?_⟩
  rw [hk] at hr
  obtain rfl := List.mem_singleton.mp hr
  refine ⟨dflt, ?_, tyk_half (by omega) (.inl ⟨0, rfl⟩)⟩
  rw [estep_keeps hes ins hci 199 hnw]
  exact h199

/-- **The state after the barrier of pc 1012 or the arrival of pc 1013 has the types of the
table.** -/
private theorem start_arr {t0 sp : TState} {e : Event} {ent : Entry} {y : Data.D}
    (hep : e.pc = 1012 ∨ e.pc = 1013) (hat : (softValEx ent L g).AtD y sp)
    (hsite : y.c.site = .bar21 ∨ y.c.site = .arrive)
    (typ : VTyp y.v) (hes : EStep kernel Assumptions.all L g sp e (some t0)) : TyGood .b t0 := by
  have hspc : sp.pc = e.pc := (EventFrame.estep_source_pc hes).symm
  obtain ⟨ins, hci, -, -⟩ := EventFrame.estep_event_source hes
  have hnw : ∀ r ∈ nwK, r ∉ EventFrame.eventWrites ins.op := by
    have := keepArr e.pc (by simpa using hep)
    rw [hspc] at hci
    rw [hci] at this
    intro r hr
    simpa using List.all_eq_true.mp this r hr
  have hwf : Holds sp.regs (wordF nxtReg y.v.ld 64) := by
    have : Holds sp.regs (wF y) :=
      holds_of_mem fun q w hm => softVal_words hat (q, w) hm
    rcases hsite with h | h <;> simpa [wF, h, wFS, wN, wP] using this
  have hp := post_pc hes
  have hk : wKeys .b t0.pc = nwK := keys_edge.2.2 _ (by omega) (by omega)
  refine ⟨region_arr _ (by omega) (by omega), fun r hr => ?_⟩
  rw [hk] at hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  have hi' := List.mem_range.mp hi
  have := holds_mem hwf (List.mem_map.mpr ⟨i, hi, rfl⟩)
  refine ⟨y.v.ld i, ?_, tyk_half ?_ (bw_half (typ.ld i))⟩
  · rw [estep_keeps hes ins hci _ (hnw _ hr)]
    exact this
  · simp only [nxtReg]
    split_ifs <;> omega

/-- **At a pack of the bias words the table's registers hold typed values.** -/
private theorem ab_typed {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (hl : Iface.LaneState L X g t)
    (hpc : (816 ≤ t.pc ∧ t.pc < 848) ∨ (1014 ≤ t.pc ∧ t.pc < 1046)) :
    ((816 ≤ t.pc ∧ t.pc < 848) → TyAt .a t) ∧ ((1014 ≤ t.pc ∧ t.pc < 1046) → TyAt .b t) := by
  have hin : inS ceWin t.pc = true := by simp only [inS, ceWin]; simp; omega
  obtain ⟨k, e, t0, hk, hr1, ⟨s, hes⟩, hev, hin0, hrt, -⟩ :=
    lane_set ce_fwd ce_enter ce_zero hl hin
  have hpost := post_pc hes
  have hspc := EventFrame.estep_source_pc hes
  have hcls := ce_events e.pc hev
  simp only [inS, ceWin, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    decide_eq_true_eq] at hin0
  have keep_in : ∀ {S : List (Nat × Nat)}, fwdOk S [] = true → inS S t0.pc = true →
      inS S t.pc = true := fun hw h => (win_keep hw hrt h).1
  by_cases hA : 816 ≤ t.pc ∧ t.pc < 848
  · have hcA : e.pc = 575 ∨ (680 ≤ e.pc ∧ e.pc ≤ 806 ∧ e.pc % 2 = 0) := by
      rcases hcls with h | h | h | h | h
      · exact .inl h
      · exact .inr h
      all_goals
        exfalso
        have h1 : inS hiWin t0.pc = true := by simp only [inS, hiWin]; simp; omega
        have := keep_in hi_fwd h1
        simp only [inS, hiWin] at this; simp at this; omega
    refine ⟨fun _ => ?_, fun h => absurd h.1 (by omega)⟩
    obtain ⟨ent, y, sp, hsite, hat, hes', typ, ni⟩ :=
      lane_stop5 hp hX hf hS h5 lane hk hr1 (by omega) (by omega)
    rcases hcA with h | ⟨h1, h2, h3⟩
    · exact (ty_reach (start_bar h hat hes') hrt).2
    · obtain ⟨j, hj⟩ := site_pre y.c.site (by omega) (by omega) (by omega)
      have hep : e.pc = 680 + 2 * j.val := by rw [← hsite, hj]; rfl
      rcases start_ld j.isLt hp hX hf hk hep hat hj typ hes' with ⟨-, h0⟩ | ⟨hfa, hq⟩
      · exact (ty_reach h0 hrt).2
      · exfalso
        rcases Relation.ReflTransGen.cases_head hrt with rfl | ⟨c, hc, -⟩
        · omega
        · obtain ⟨-, -, hfa', -⟩ := win_cases hc
          exact hfa hfa'
  · have hB : 1014 ≤ t.pc ∧ t.pc < 1046 := hpc.resolve_left hA
    refine ⟨fun h => absurd h hA, fun _ => ?_⟩
    have h13 : e.pc = 1012 ∨ e.pc = 1013 := by
      rcases hcls with h | h | h | h | h
      all_goals try (first | exact .inl h | exact .inr h)
      all_goals exfalso
      · have h1 : inS loWin t0.pc = true := by simp only [inS, loWin]; simp; omega
        have := keep_in lo_fwd h1
        simp only [inS, loWin] at this; simp at this; omega
      · have h1 : inS loWin t0.pc = true := by simp only [inS, loWin]; simp; omega
        have := keep_in lo_fwd h1
        simp only [inS, loWin] at this; simp at this; omega
      · have h1 : inS hi2Win t0.pc = true := by simp only [inS, hi2Win]; simp; omega
        have := keep_in hi2_fwd h1
        simp only [inS, hi2Win] at this; simp at this; omega
    obtain ⟨ent, y, sp, hsite, hat, hes', typ, ni⟩ :=
      lane_stop5 hp hX hf hS h5 lane hk hr1 (by omega) (by omega)
    have hst := site_1013 y.c.site (by rw [hsite]; exact h13)
    exact (ty_reach (start_arr h13 hat hst typ hes') hrt).2

/-- The source registers of the packs, by range: the preloads' words (`a`) or the loop's. -/
private def srcOk (a : Bool) (op : Op) : Bool :=
  match Iface.halfSrcs op with
  | some srcs => srcs.all (fun o => match o with
      | .reg r => if a then decide (263 ≤ r ∧ r < 327) else decide (r = 332 ∨ (334 ≤ r ∧ r < 397))
      | _ => true) && (match op with | .move m => m.kind == .pack | _ => false)
  | none => false

private theorem src_scan : scanCode (fun pc ins =>
    decide (pc < 816 ∨ (848 ≤ pc ∧ pc < 1014) ∨ 1046 ≤ pc) || srcOk (decide (pc < 848)) ins.op)
    kernel.code 0 = true := by
  decide +kernel

private theorem nxt_of {r : Nat} (h : r = 332 ∨ (334 ≤ r ∧ r < 397)) :
    ∃ i, i < 64 ∧ r = nxtReg i := by
  rcases h with rfl | h
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨r - 333, by omega, by simp only [nxtReg]; split_ifs <;> omega⟩

/-- **The registers a pack of the bias words reads hold halves** (pcs 816 to 847 and 1014 to
1045). -/
public theorem half_ab {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (hl : Iface.LaneState L X g t)
    (hpc : (816 ≤ t.pc ∧ t.pc < 848) ∨ (1014 ≤ t.pc ∧ t.pc < 1046)) {i : Instr}
    (hc : kernel.code[t.pc]? = some i) {srcs : List Opnd} (hs : Iface.halfSrcs i.op = some srcs)
    {r : Nat} (hr : .reg r ∈ srcs) : ∃ v, t.regs r = some v ∧ Iface.halfSrcOk i.op v := by
  have hsc := scanCode_get src_scan hc
  rw [Nat.zero_add] at hsc
  obtain ⟨hA, hB⟩ := ab_typed hp hX hf hS h5 lane hl hpc
  have hs' : srcOk (decide (t.pc < 848)) i.op = true := by
    simpa [show ¬(t.pc < 816 ∨ (848 ≤ t.pc ∧ t.pc < 1014) ∨ 1046 ≤ t.pc) by omega] using hsc
  simp only [srcOk, hs, Bool.and_eq_true, List.all_eq_true] at hs'
  obtain ⟨hall, hpk⟩ := hs'
  have hop : ∀ v, Iface.halfSrcOk i.op v = Half16 v := by
    intro v
    cases hop : i.op with
    | move mv =>
      cases mv with
      | mk kind ty dsts ms =>
        simp only [hop, beq_iff_eq] at hpk
        subst hpk
        rfl
    | _ => simp [hop] at hpk
  have hr' := hall _ hr
  by_cases ha : t.pc < 848
  · have hA' := hA ⟨by omega, ha⟩
    simp only [ha, decide_true, ↓reduceIte, decide_eq_true_eq] at hr'
    obtain ⟨v, hv, hk⟩ := hA' r (keysA_pk _ (by omega) ha r hr'.1 hr'.2)
    refine ⟨v, hv, ?_⟩
    rw [hop]
    simpa [TyK, show ¬(1916 ≤ r ∧ r < 1948) by omega] using hk
  · have hB' := hB ⟨by omega, by omega⟩
    simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hr'
    obtain ⟨n, hn, rfl⟩ := nxt_of hr'
    obtain ⟨v, hv, hk⟩ := hB' _ (keysB_pk _ (by omega) (by omega) n hn)
    refine ⟨v, hv, ?_⟩
    rw [hop]
    have : ¬(1916 ≤ nxtReg n ∧ nxtReg n < 1948) := by simp only [nxtReg]; split_ifs <;> omega
    simpa [TyK, this] using hk

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.HalfC -/

section

/-! # The unpacks of the bias packs read words of two halves

The first window (pcs 1299 to 1838) is entered after the wait of the score load only, and writes
none of the 32 pack registers. At that wait the machine's facts hold the packs of the round's bias
words, which are words of two halves (`packV_word32`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PhaseFacts (no_tau_evAt)
open PTX PTX.Proof PTX.Assumption Control Data Lib
open Iface (Half16 Word32)

variable {Q : Params} {L : Launch} {g : Nat}

set_option maxRecDepth 100000

/-- The first window. -/
private def cWin : List (Nat × Nat) := [(1299, 1838)]
/-- The registers of the packs. -/
private def cRegs : List Nat := (List.range 32).map (1916 + ·)

private theorem cw_fwd : fwdOk cWin cRegs = true := by decide +kernel
private theorem cw_enter : enterOk cWin 0 = true := by decide +kernel
private theorem cw_zero : inS cWin 0 = false := by decide +kernel
private theorem cw_events : ∀ q ∈ entryEvents cWin, q = 1298 ∨ q = 1838 := by decide +kernel
private theorem keepWait : (match kernel.code[1298]? with
    | some ins => cRegs.all fun r => !(EventFrame.eventWrites ins.op).contains r
    | none => true) = true := by
  decide +kernel

private theorem site_1298 (s : Site) (h : s.pc = 1298) : s = .waitLd := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **The packs hold words of two halves** at every state of the first window. -/
private theorem c_win {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (hl : Iface.LaneState L X g t) (h1 : 1299 ≤ t.pc)
    (h2 : t.pc ≤ 1429) : ∀ r, 1916 ≤ r → r < 1948 → ∃ v, t.regs r = some v ∧ Word32 v := by
  intro r hr1 hr2
  have hin : inS cWin t.pc = true := by simp only [inS, cWin]; simp; omega
  obtain ⟨k, e, t0, hk, hr1', ⟨s, hes⟩, hev, hin0, hrt, hkeep⟩ :=
    lane_set cw_fwd cw_enter cw_zero hl hin
  have hpost := post_pc hes
  have hspc := EventFrame.estep_source_pc hes
  have h98 : e.pc = 1298 := by
    rcases cw_events e.pc hev with h | h
    · exact h
    · exfalso
      simp only [inS, cWin] at hin0; simp at hin0
      have h38 : t0.pc = 1838 := by omega
      rcases Relation.ReflTransGen.cases_head hrt with h0 | ⟨c, hc, -⟩
      · subst h0; omega
      · exact no_tau_evAt (by rw [h38]; decide +kernel) hc
  obtain ⟨ent, y, sp, hsite, hat, hes', typ, ni⟩ :=
    lane_stop5 hp hX hf hS h5 lane hk hr1' (by omega) (by omega)
  have hy : y.c.site = .waitLd := site_1298 _ (hsite.trans h98)
  obtain ⟨ins, hci, -, -⟩ := EventFrame.estep_event_source hes'
  have hsp : sp.pc = 1298 := by have := EventFrame.estep_source_pc hes'; omega
  have hnw : ∀ r ∈ cRegs, r ∉ EventFrame.eventWrites ins.op := by
    have := keepWait
    rw [hsp] at hci
    rw [hci] at this
    intro r hr
    simpa using List.all_eq_true.mp this r hr
  have hm : r - 1916 < 32 := by omega
  have hrm : r ∈ cRegs := by
    simp only [cRegs, List.mem_map, List.mem_range]
    exact ⟨r - 1916, hm, by omega⟩
  have hmem : (r, packV (y.v.cur (2 * (r - 1916))) (y.v.cur (2 * (r - 1916) + 1))) ∈ wF y := by
    simp only [wF, hy, wFS, wP, ↓reduceIte, List.mem_append, packF, List.mem_map, List.mem_range]
    exact .inl ⟨r - 1916, hm, by simp only [Prod.mk.injEq, and_true]; omega⟩
  have hv := softVal_words hat _ hmem
  refine ⟨packV (y.v.cur (2 * (r - 1916))) (y.v.cur (2 * (r - 1916) + 1)), ?_,
    packV_word32 (typ.cur _) (typ.cur _)⟩
  rw [hkeep r hrm, estep_keeps hes' ins hci r (hnw r hrm)]
  exact hv

/-- A state of the first window after its first position comes from a state of the lane by one
local step. -/
private theorem c_pred {X : Execution} {t : TState} (hl : Iface.LaneState L X g t)
    (h1 : 1300 ≤ t.pc) (h2 : t.pc ≤ 1429) :
    ∃ b, Iface.LaneState L X g b ∧ Tau kernel Assumptions.all L g b t := by
  have hin : inS cWin t.pc = true := by simp only [inS, cWin]; simp; omega
  obtain ⟨k, e, t0, hk, hr1, ⟨s, hes⟩, hev, hin0, hrt, -⟩ := lane_set cw_fwd cw_enter cw_zero hl hin
  have hpost := post_pc hes
  have hspc := EventFrame.estep_source_pc hes
  have h98 : e.pc = 1298 := by
    rcases cw_events e.pc hev with h | h
    · exact h
    · exfalso
      simp only [inS, cWin] at hin0; simp at hin0
      have h38 : t0.pc = 1838 := by omega
      rcases Relation.ReflTransGen.cases_head hrt with h0 | ⟨c, hc, -⟩
      · subst h0; omega
      · exact no_tau_evAt (by rw [h38]; decide +kernel) hc
  rcases Relation.ReflTransGen.cases_tail hrt with h | ⟨b, hb, hbt⟩
  · subst h; omega
  · exact ⟨b, ⟨k + 1, t0, hr1, hb⟩, hbt⟩

/-- The unpack, cvt, cvt triple of a pair of halves. -/
private def tripleOk (m : Nat) : Bool :=
  match kernel.code[1303 + 4 * m]?, kernel.code[1304 + 4 * m]?, kernel.code[1305 + 4 * m]? with
  | some ⟨none, .move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg a]⟩⟩,
    some ⟨none, .cvt c1⟩, some ⟨none, .cvt c2⟩ =>
    lo == 397 + 2 * m && hi == 398 + 2 * m && a == 1947 - m && c1.srcs == [.reg hi] &&
      c2.srcs == [.reg lo] && !(writesRegs (.cvt c1)).contains lo &&
      !(writesRegs (.cvt c1)).contains hi && Iface.halfSrcs (.cvt c1) == some [.reg hi] &&
      Iface.halfSrcs (.cvt c2) == some [.reg lo]
  | _, _, _ => false

private theorem triple_all : (List.range 32).all tripleOk = true := by decide +kernel

private theorem pred_scan : scanCode (fun pc ins =>
    ((Lib.succs pc ins.op) ++ (if ins.guard.isSome then [pc + 1] else [])).all fun q =>
      !(decide (1304 ≤ q ∧ q ≤ 1429) && ((q - 1303) % 4 == 1 || (q - 1303) % 4 == 2)) ||
        (pc + 1 == q)) kernel.code 0 = true := by
  decide +kernel

private theorem pred_pc {b t : TState} (h : Tau kernel Assumptions.all L g b t)
    (hq : 1304 ≤ t.pc ∧ t.pc ≤ 1429) (hm : (t.pc - 1303) % 4 = 1 ∨ (t.pc - 1303) % 4 = 2) :
    b.pc + 1 = t.pc := by
  obtain ⟨ins, hc, -, hk⟩ := win_cases h
  have hsc := scanCode_get pred_scan hc
  rw [Nat.zero_add] at hsc
  rcases hk with ⟨-, hp, -⟩ | ⟨-, hp, -⟩
  · omega
  · have := List.all_eq_true.mp hsc t.pc (by simp [hp])
    simp at this
    omega

private theorem contains_false {l : List Nat} {a : Nat} (h : l.contains a = false) : a ∉ l :=
  fun hm => by
    have := List.contains_iff_mem.mpr hm
    rw [h] at this
    cases this

private theorem triple_spec {m : Nat} (hm : m < 32) : ∃ lo hi a c1 c2,
    kernel.code[1303 + 4 * m]? =
      some ⟨none, .move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg a]⟩⟩ ∧
    kernel.code[1304 + 4 * m]? = some ⟨none, .cvt c1⟩ ∧
    kernel.code[1305 + 4 * m]? = some ⟨none, .cvt c2⟩ ∧ lo = 397 + 2 * m ∧ hi = 398 + 2 * m ∧
    a = 1947 - m ∧ lo ∉ writesRegs (.cvt c1) ∧ hi ∉ writesRegs (.cvt c1) ∧
    Iface.halfSrcs (.cvt c1) = some [.reg hi] ∧ Iface.halfSrcs (.cvt c2) = some [.reg lo] := by
  have h := List.all_eq_true.mp triple_all m (List.mem_range.mpr hm)
  unfold tripleOk at h
  split at h
  · rename_i lo hi a c1 c2 e0 e1 e2
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    exact ⟨lo, hi, a, c1, c2, e0, e1, e2, h1, h2, h3,
      contains_false h6,
      contains_false h7, h8, h9⟩
  · cases h

private theorem split_half16 {v : Value} (h : Word32 v) :
    Half16 (splitValue 32 v).1 ∧ Half16 (splitValue 32 v).2 := by
  rcases h with ⟨x, rfl⟩ | ⟨lo, hi, rfl, h1, h2⟩
  · exact ⟨.inl ⟨_, rfl⟩, .inl ⟨_, rfl⟩⟩
  · exact ⟨h1, h2⟩

private theorem bytes_half {v : Value} (h : Half16 v) : v.bytes = 2 := by
  rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rfl

private theorem split_word {v : Value} (h : Word32 v) :
    v.bytes = 4 ∧ (splitValue 32 v).1.bytes = 2 ∧ (splitValue 32 v).2.bytes = 2 := by
  have hs := split_half16 h
  refine ⟨?_, bytes_half hs.1, bytes_half hs.2⟩
  rcases h with ⟨x, rfl⟩ | ⟨lo, hi, rfl, h1, h2⟩
  · rfl
  · simp [Value.bytes, bytes_half h1, bytes_half h2]

/-- **The local step of an unpack of a word of two halves** gives its two halves. -/
private theorem unpack_tau {b t : TState} {lo hi a : Nat} (hne : lo ≠ hi)
    (hc : kernel.code[b.pc]? = some ⟨none, unpackMove 32 lo hi a⟩)
    (hpc : b.pc < 1913) (hv : ∃ v, b.regs a = some v ∧ Word32 v)
    (h : Tau kernel Assumptions.all L g b t) :
    ∃ v, Word32 v ∧ t.regs lo = some (splitValue 32 v).1 ∧
      t.regs hi = some (splitValue 32 v).2 := by
  obtain ⟨v, hv, hw⟩ := hv
  obtain ⟨hb, h1, h2⟩ := split_word hw
  have hx : execLocalA Assumptions.all L g b (unpackMove 32 lo hi a) =
      .ok (next (setReg (setReg b lo (splitValue 32 v).1) hi (splitValue 32 v).2)) := by
    rw [Ref.Softmax.execLocalA_plain (emu_lt hpc) rfl, execLocal_unpack rfl hv]
    exact ite_eq_left ⟨hb, h1, h2⟩
  obtain rfl := tau_eq_of_execLocal hc rfl hx h
  refine ⟨v, hw, ?_, ?_⟩
  · simp [setReg, next, Function.update_of_ne hne]
  · simp [setReg, next]

private theorem emu_c : ((List.range' 1299 140).all fun pc =>
    !Assumptions.emuSites.contains pc) = true := by
  decide +kernel

private theorem mod3_scan : scanCode (fun pc ins =>
    decide (pc < 1303 ∨ 1429 < pc ∨ (pc - 1303) % 4 ≠ 3) || (Iface.halfSrcs ins.op).isNone)
    kernel.code 0 = true := by
  decide +kernel

/-- **The halves an unpack wrote are halves** (at the first cvt after it). -/
private theorem c_halves {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (hl : Iface.LaneState L X g t) {n : Nat} (hn : n < 32)
    (hpc : t.pc = 1304 + 4 * n) :
    (∃ v, t.regs (397 + 2 * n) = some v ∧ Half16 v) ∧
      (∃ v, t.regs (398 + 2 * n) = some v ∧ Half16 v) := by
  obtain ⟨b, hb, htb⟩ := c_pred hl (by omega) (by omega)
  have hbpc : b.pc + 1 = t.pc := pred_pc htb ⟨by omega, by omega⟩ (Or.inl (by omega))
  obtain ⟨lo, hi, a, c1, c2, e0, e1, e2, hlo, hhi, ha, -, -, -, -⟩ := triple_spec hn
  have hbc : b.pc = 1303 + 4 * n := by omega
  have hcb : kernel.code[b.pc]? = some ⟨none, unpackMove 32 lo hi a⟩ := by
    rw [hbc]; exact e0
  have hwin := c_win hp hX hf hS h5 lane hb (by omega) (by omega) a (by omega) (by omega)
  obtain ⟨v, hw, hlo', hhi'⟩ := unpack_tau (by omega) hcb (by omega) hwin htb
  obtain ⟨s1, s2⟩ := split_half16 hw
  subst hlo hhi
  exact ⟨⟨_, hlo', s1⟩, ⟨_, hhi', s2⟩⟩

/-- **The registers an unpack of a bias pack and the two widenings after it read hold a word of
two halves, resp. halves** (pcs 1303 to 1429). -/
public theorem half_c {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (hl : Iface.LaneState L X g t) (h1 : 1303 ≤ t.pc) (h2 : t.pc ≤ 1429)
    {i : Instr} (hc : kernel.code[t.pc]? = some i) {srcs : List Opnd}
    (hs : Iface.halfSrcs i.op = some srcs) {r : Nat} (hr : .reg r ∈ srcs) :
    ∃ v, t.regs r = some v ∧ Iface.halfSrcOk i.op v := by
  obtain ⟨n, d, hnd, hd⟩ : ∃ n d, t.pc = 1303 + 4 * n + d ∧ d < 4 :=
    ⟨(t.pc - 1303) / 4, (t.pc - 1303) % 4, by omega, by omega⟩
  have hn : n < 32 := by omega
  obtain ⟨lo, hi, a, c1, c2, e0, e1, e2, hlo, hhi, ha, hw1, hw2, hs1, hs2⟩ := triple_spec hn
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
  · rw [show t.pc = 1303 + 4 * n by omega, e0] at hc
    obtain rfl := Option.some.inj hc
    have hsrc : Iface.halfSrcs (.move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg a]⟩) =
        some [.reg a] := by simp [Iface.halfSrcs, DType.width]
    rw [hsrc] at hs
    obtain rfl := Option.some.inj hs
    have hra : r = a := by simpa using hr
    rw [hra]
    exact c_win hp hX hf hS h5 lane hl (by omega) (by omega) a (by omega) (by omega)
  · rw [show t.pc = 1304 + 4 * n by omega, e1] at hc
    obtain rfl := Option.some.inj hc
    rw [hs1] at hs
    obtain rfl := Option.some.inj hs
    have hra : r = hi := by simpa using hr
    rw [hra, hhi]
    exact (c_halves hp hX hf hS h5 lane hl hn (by omega)).2
  · rw [show t.pc = 1305 + 4 * n by omega, e2] at hc
    obtain rfl := Option.some.inj hc
    rw [hs2] at hs
    obtain rfl := Option.some.inj hs
    have hra : r = lo := by simpa using hr
    obtain ⟨b, hb, htb⟩ := c_pred hl (by omega) (by omega)
    have hbpc : b.pc + 1 = t.pc := pred_pc htb ⟨by omega, by omega⟩ (Or.inr (by omega))
    have hbh := c_halves hp hX hf hS h5 lane hb hn (by omega)
    obtain ⟨ins, hci, -, hk⟩ := win_cases htb
    have e1' : kernel.code[b.pc]? = some ⟨none, .cvt c1⟩ := by
      rw [show b.pc = 1304 + 4 * n by omega]; exact e1
    obtain rfl : ins = ⟨none, .cvt c1⟩ := Option.some.inj (hci.symm.trans e1')
    have hem : Assumptions.emuSites.contains b.pc = false := by
      have := List.all_eq_true.mp emu_c b.pc (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      simpa using this
    rcases hk with ⟨hg, -, -⟩ | ⟨-, -, hk'⟩
    · simp at hg
    · obtain ⟨v, hv, hh⟩ := hbh.1
      refine ⟨v, ?_, hh⟩
      rw [hra, hk' lo hw1 (fun h => by rw [hem] at h; cases h), hlo]
      exact hv
  · exfalso
    have hsc := scanCode_get mod3_scan hc
    rw [Nat.zero_add] at hsc
    simp [hs] at hsc
    omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.HalfLate -/

section

/-! # The registers of the bias path hold halves

The three groups of the bias path (the packs of the preloads' and the loop's words, the unpacks
and widenings of the first window) read halves, resp. words of two halves. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Lib

variable {Q : Params} {L : Launch} {g : Nat}

private theorem halfPc_scan : scanCode (fun pc ins =>
    !(((decide (574 ≤ pc) && decide (pc < 2331)) || (decide (2560 ≤ pc) && decide (pc < 2853))) &&
      !Assumptions.emuSites.contains pc && (Iface.halfSrcs ins.op).isSome) ||
      decide ((816 ≤ pc ∧ pc < 848) ∨ (1014 ≤ pc ∧ pc < 1046) ∨ (1303 ≤ pc ∧ pc ≤ 1429)))
    kernel.code 0 = true := by
  decide +kernel

private theorem halfPc_range (pc : Nat) (h : Iface.halfPc pc = true) :
    (816 ≤ pc ∧ pc < 848) ∨ (1014 ≤ pc ∧ pc < 1046) ∨ (1303 ≤ pc ∧ pc ≤ 1429) := by
  cases hc : kernel.code[pc]? with
  | none => simp [Iface.halfPc, hc] at h
  | some ins =>
    have := scanCode_get halfPc_scan hc
    simp only [Iface.halfPc, hc] at h
    rw [Nat.zero_add] at this
    simp only [h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this

/-- **The registers a pack, unpack or widening of the bias path reads hold halves**
(`Iface.LateValues.half`). -/
public theorem half_late {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (hl : Iface.LaneState L X g t) (hpc : Iface.halfPc t.pc = true) :
    ∀ i, kernel.code[t.pc]? = some i → ∀ srcs, Iface.halfSrcs i.op = some srcs →
      ∀ r, .reg r ∈ srcs → ∃ v, t.regs r = some v ∧ Iface.halfSrcOk i.op v := by
  intro i hc srcs hs r hr
  rcases halfPc_range _ hpc with h | h | h
  · exact half_ab hp hX hf hS h5 lane hl (.inl h) hc hs hr
  · exact half_ab hp hX hf hS h5 lane hl (.inr h) hc hs hr
  · exact half_c hp hX hf hS h5 lane hl h.1 h.2 hc hs hr

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
