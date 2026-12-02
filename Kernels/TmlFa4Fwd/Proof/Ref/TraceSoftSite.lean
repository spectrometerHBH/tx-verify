-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.TmlFa4Fwd.Proof.Ref.Trace
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tc
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

public section

/-! # Softmax events with addresses (WP4 scratch, fork A) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.Thread PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32 PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX.Kernels.TmlFa4Fwd.Proof.Cert

noncomputable section

/-- Column offset (within the stage's 128 score columns) of score-load chunk `c`. -/
@[expose] def sCol (_r : Rd) (c : Fin 4) : Nat := 32 * c.val

/-- Column offset (within the stage's 128 columns) of P store `q`. -/
@[expose] def pCol (_r : Rd) (q : Fin 4) : Nat := 64 + 16 * q.val

/-- **The softmax events with addresses**: the shapes, Tensor Memory columns, statistics words and
shared regions of the softmax control machine's sites. -/
@[expose] def EvX (_p : Params) (L : Launch) (g : Nat) (d : Softmax.Control.D) (e : Event) :
    Prop :=
  match d.site with
  | .setmax => ∃ inst, e.kind = .setMaxReg true 184 inst
  | .sld r c => ∃ a vals, e.kind = .tc (.ld a vals .s32x32b) ∧ vals.length = 32 ∧
      a % 2 ^ 16 = 128 * (Iface.warp L g / 4) + sCol r c
  | .sldw _ => e.kind = .tc .waitLd
  | .pst r q => (d.site.delayed = true ∧ d.k = 0 ∧ e.kind = .tc .waitLd) ∨
      ((d.site.delayed = false ∨ d.k ≠ 0) ∧ ∃ a vals, e.kind = .tc (.st a vals .s32x32b) ∧
        vals.length = 16 ∧ a % 2 ^ 16 = 128 * (Iface.warp L g / 4) + pCol r q)
  | .stat _ => ∃ a bs, e.kind = .wr a bs ∧
      a.loc = statLoc L (cta L g) (Iface.warp L g / 4) (row L g) 0 ∧ a.size = 4
  | .fin j => ∃ a bs, e.kind = .wr a bs ∧
      a.loc = statLoc L (cta L g) (Iface.warp L g / 4) (row L g) j.val ∧ a.size = 4
  | .bld _ _ => ∃ a bs, e.kind = .rd a bs ∧ a.loc.space = .shared ∧
      Sh.Contains L (cta L g) (.bias ⟨Iface.warp L g / 4 % 2, Nat.mod_lt _ (by decide)⟩) a.loc
  | .word _ | .q0 | .q1 | .uk => ∃ a bs, e.kind = .rd a bs ∧ a.loc.space = .global
  | _ => True

/-! ## Arithmetic -/

private theorem tr_toNat (y : BitVec 64) : (truncBits 32 y).toNat = y.toNat % 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]; omega

private theorem mm16 (a : Nat) : a % 2 ^ 32 % 2 ^ 16 = a % 2 ^ 16 :=
  Nat.mod_mod_of_dvd a (by decide)

private theorem stg_low (b : Bool) :
    (sel b (i32 128) (i32 0)).toNat % 2 ^ 16 = if b then 128 else 0 := by
  cases b <;> decide

private theorem tmS_low' (s : BitVec 64) (b : Bool) :
    (or32 (sel b (i32 128) (i32 0)) (andi s 6291456)).toNat % 2 ^ 16 =
      if b then 128 else 0 := by
  simp only [or32, andi, r32, i32, tr_toNat, BitVec.toNat_or, BitVec.toNat_and,
    Nat.or_mod_two_pow, Nat.and_mod_two_pow, mm16]
  have hz : (BitVec.ofInt 64 6291456).toNat % 2 ^ 16 = 0 := by decide
  rw [hz, Nat.and_zero, Nat.or_zero]
  have := stg_low b
  simp only [sel, i32] at this ⊢
  cases b <;> simpa [mm16] using this

private theorem ori_low (x : BitVec 64) (off : Nat) (hoff : off < 128)
    (hx : x.toNat % 2 ^ 16 = 0 ∨ x.toNat % 2 ^ 16 = 128) :
    (ori x (off : Int)).toNat % 2 ^ 16 = x.toNat % 2 ^ 16 + off := by
  simp only [ori, r32, i32, tr_toNat, BitVec.toNat_or, Nat.or_mod_two_pow, mm16]
  have ho : (BitVec.ofInt 64 (off : Int)).toNat % 2 ^ 16 = off := by
    simp only [BitVec.toNat_ofInt]; omega
  rw [ho]
  rcases hx with hx | hx <;> rw [hx]
  · simp
  · interval_cases off <;> decide

private theorem stg_eq {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) :
    (if stg L g = true then 128 else 0) = 128 * (Iface.warp L g / 4) := by
  have key : ∀ w, w < 8 → (if compare Cmp.gt IType.s 32 (r32 (BitVec.ofNat 64 w)) (i32 3) = true
      then 128 else 0) = 128 * (w / 4) := by decide
  exact key _ hw

/-- The low 16 bits of the stage's Tensor Memory base `tmS`, and of `tmS | off`. -/
private theorem tmS_low {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) :
    (tmS L g).toNat % 2 ^ 16 = 128 * (Iface.warp L g / 4) := by
  rw [← stg_eq hw]; exact tmS_low' _ _

private theorem tmSo_low {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) {off : Nat}
    (hoff : off < 128) :
    (ori (tmS L g) (off : Int)).toNat % 2 ^ 16 = 128 * (Iface.warp L g / 4) + off := by
  rw [ori_low _ off hoff, tmS_low hw]
  rw [tmS_low hw]; simp only [Iface.warp] at hw ⊢; omega

private theorem trunc_low (x : BitVec 64) :
    (truncBits 32 x).toNat % 2 ^ 16 = x.toNat % 2 ^ 16 := by
  rw [tr_toNat, mm16]

/-! ## Tensor Memory events with addresses -/

private theorem readBits_w32 {L : Launch} {g : Nat} {t : TState} {r : Nat} {x : BitVec 64}
    (hr : t.regs r = some (w32 x)) : readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, hr, w32, bind, Except.bind, pure, Except.pure]

private theorem except_mapM_length {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → r.length = l.length
  | [], r, h => by simp only [List.mapM_nil] at h; cases h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons] at h
    cases hfa : f a with
    | error x => rw [hfa] at h; cases h
    | ok b =>
      rw [hfa] at h
      cases hl : l.mapM f with
      | error x => rw [hl] at h; cases h
      | ok rs => rw [hl] at h; cases h; simp [except_mapM_length hl]

private theorem tcTmpl_ld_addr {L : Launch} {g ta : Nat} {ds : List Nat} {t : TState}
    {x : BitVec 64} (hr : t.regs ta = some (w32 x)) :
    (∃ k, tcTmpl L g t (.tcLd ds ta .s32x32b none) =
      .tcLd (truncBits 32 x).toNat ds.length .s32x32b k) ∨
    ∃ f, tcTmpl L g t (.tcLd ds ta .s32x32b none) = .ub f := by
  simp only [tcTmpl, ofExec, readBits_w32 hr, bind, Except.bind, pure, Except.pure]
  split_ifs <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩

private theorem tcTmpl_st_addr {L : Launch} {g ta : Nat} {ss : List Opnd} {t : TState}
    {x : BitVec 64} (hr : t.regs ta = some (w32 x)) :
    (∃ vals k, vals.length = ss.length ∧ tcTmpl L g t (.tcSt ta ss .s32x32b) =
      .tc (.st (truncBits 32 x).toNat vals .s32x32b) k) ∨
    ∃ f, tcTmpl L g t (.tcSt ta ss .s32x32b) = .ub f := by
  simp only [tcTmpl, ofExec, readBits_w32 hr, bind, Except.bind, pure, Except.pure]
  split_ifs <;> try (exact .inr ⟨_, rfl⟩)
  cases hm : ss.mapM (readValue L g t 32) with
  | error _ => exact .inr ⟨_, rfl⟩
  | ok vals =>
    dsimp only
    split_ifs
    · exact .inl ⟨vals, _, except_mapM_length hm, rfl⟩
    · exact .inr ⟨_, rfl⟩

private theorem fires_tcLd_addr {L : Launch} {g pc ta : Nat} {ds : List Nat} {t : TState}
    {e : Event} {o : Option TState} {x : BitVec 64} (hr : t.regs ta = some (w32 x))
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = false ∨ t.sub = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta .s32x32b none)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ vals, e.kind = .tc (.ld (truncBits 32 x).toNat vals .s32x32b) ∧ vals.length = ds.length := by
  have hbody := tcTmpl_ld_addr (L := L) (g := g) (ds := ds) hr
  simp only [eventTmpl, tcLdTmpl] at hf
  split at hf
  · rename_i hwt
    rcases hw with hfalse | hsub0
    · rw [hfalse] at hwt; cases hwt
    · simp only [hsub0, ↓reduceIte] at hf
      rcases hbody with ⟨k, h⟩ | ⟨f, h⟩
      · rw [h] at hf; simp only [Tmpl.thenWaitLd, Fires] at hf
        obtain ⟨vals, hl, he, -⟩ := hf; exact ⟨vals, by rw [he], hl⟩
      · rw [h] at hf; simp only [Tmpl.thenWaitLd, Fires] at hf
        exact absurd (by rw [hf.1]) (hub f)
  · rcases hbody with ⟨k, h⟩ | ⟨f, h⟩
    · rw [h] at hf; obtain ⟨vals, hl, he, -⟩ := hf; exact ⟨vals, by rw [he], hl⟩
    · rw [h] at hf; exact absurd (by rw [hf.1]) (hub f)

private theorem fires_tcSt_addr {L : Launch} {g pc ta : Nat} {ss : List Opnd} {t : TState}
    {e : Event} {o : Option TState} {x : BitVec 64} (hr : t.regs ta = some (w32 x))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss .s32x32b)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    (Assumptions.all.any (·.tcStWaitLd t.pc) = true ∧ t.sub = 0 ∧ e.kind = .tc .waitLd) ∨
    ((Assumptions.all.any (·.tcStWaitLd t.pc) = false ∨ t.sub ≠ 0) ∧ ∃ vals,
      e.kind = .tc (.st (truncBits 32 x).toNat vals .s32x32b) ∧ vals.length = ss.length) := by
  simp only [eventTmpl, tcStTmpl] at hf
  split at hf
  · rename_i hwt
    split at hf
    · rename_i hsub0
      split at hf
      · simp only [Fires] at hf; exact .inl ⟨hwt, hsub0, by rw [hf.1]⟩
      · simp only [Fires] at hf; exact absurd (by rw [hf.1]) (hub _)
    · rename_i hsubne
      refine .inr ⟨.inr hsubne, ?_⟩
      have hr' : ({ t with sub := 0 } : TState).regs ta = some (w32 x) := hr
      rcases tcTmpl_st_addr (L := L) (g := g) (ss := ss) hr' with ⟨vals, k, hl, h⟩ | ⟨f, h⟩
      · rw [h] at hf; exact ⟨vals, by rw [hf.1], hl⟩
      · rw [h] at hf; exact absurd (by rw [hf.1]) (hub f)
  · rename_i hwn
    refine .inr ⟨.inl (Bool.eq_false_iff.mpr hwn), ?_⟩
    rcases tcTmpl_st_addr (L := L) (g := g) (ss := ss) hr with ⟨vals, k, hl, h⟩ | ⟨f, h⟩
    · rw [h] at hf; exact ⟨vals, by rw [hf.1], hl⟩
    · rw [h] at hf; exact absurd (by rw [hf.1]) (hub f)

/-! ## Register anchors and instruction tables -/

private def dstOfInstr (ins : Instr) : Nat :=
  match ins.op with
  | .move m => match m.dsts with | some d :: _ => d | _ => 0
  | .int i => match i.dsts with | some d :: _ => d | _ => 0
  | .warp w => match w.dsts with | some d :: _ => d | _ => 0
  | .mem m => match m.dsts with | some d :: _ => d | _ => 0
  | .float f => match f.dsts with | some d :: _ => d | _ => 0
  | .cvt c => c.d
  | .addr (.cvta _ _ _ d _) => d
  | .addr (.mapa _ _ d _ _) => d
  | .addr (.isspacep _ d _) => d
  | .addr (.getctarank _ _ d _) => d
  | .mbarWait d .. => d
  | _ => 0

private theorem dstAt_shard {basePc : Nat} {shard : List Instr}
    (hslice : checkCodeSlice kernel basePc shard) {pc r : Nat}
    (hle : basePc ≤ pc)
    (h : (match shard[pc - basePc]? with
        | some ins => dstOfInstr ins == r
        | none => false) = true) :
    dstAt pc = r := by
  cases hs : shard[pc - basePc]? with
  | none => simp [hs] at h
  | some ins =>
    simp only [hs, beq_iff_eq] at h
    have hc : Decoded.kernel.code[pc]? = some ins :=
      shard_code hslice (by simp [shardInstr, hle, hs])
    cases ins with
    | mk gd op =>
      cases op <;> simp only [dstAt, dstOfInstr, hc] at h ⊢ <;> exact h

private theorem rA_eq :
    dstAt 3306 = 2788 ∧ dstAt 3445 = 2913 ∧ dstAt 3307 = 2789 ∧ dstAt 3480 = 2978 ∧
    dstAt 3859 = 3223 ∧ dstAt 3862 = 3226 ∧ dstAt 3861 = 3225 ∧ dstAt 3860 = 3224 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact dstAt_shard Shard4.shardCode_ok (by decide) (by kernel_rfl)

private theorem rB_eq :
    dstAt 5037 = 3970 ∧ dstAt 5039 = 3972 ∧ dstAt 5040 = 3973 ∧ dstAt 5038 = 3971 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact dstAt_shard Shard4.shardCode_ok (by decide) (by kernel_rfl)

private theorem rC_eq :
    dstAt 6304 = 4821 ∧ dstAt 6307 = 4824 ∧ dstAt 6306 = 4823 ∧ dstAt 6305 = 4822 ∧
    dstAt 6666 = 5180 ∧ dstAt 6668 = 5182 ∧ dstAt 6669 = 5183 ∧ dstAt 6667 = 5181 ∧
    dstAt 6671 = 5185 ∧ dstAt 6670 = 5184 ∧ dstAt 5681 = 4571 ∧ dstAt 6889 = 5518 ∧
    dstAt 7613 = 5814 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact dstAt_shard Shard5.shardCode_ok (by decide) (by kernel_rfl)

/-! ## Score loads -/

private theorem tm0 {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) :
    (truncBits 32 (tmS L g)).toNat % 2 ^ 16 = 128 * (Iface.warp L g / 4) + 32 * 0 := by
  rw [trunc_low, tmS_low hw]; omega

private theorem tmo {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) (off : Nat)
    (hoff : off < 128) :
    (truncBits 32 (ori (tmS L g) (off : Int))).toNat % 2 ^ 16 =
      128 * (Iface.warp L g / 4) + off := by
  rw [trunc_low, tmSo_low hw hoff]

private theorem sld_data {p : Params} {L : Launch} {g : Nat} (hw : Iface.warp L g < 8)
    {d : Softmax.Control.D} {t : TState} {r : Rd} {c : Fin 4}
    (hat : Softmax.Control.AtD p L g d t) (hs : d.site = .sld r c) :
    ∃ ds ta x, kernel.code[(Site.sld r c).pc]? = some ⟨none, .tcLd ds ta .s32x32b none⟩ ∧
      ds.length = 32 ∧ t.regs ta = some (w32 x) ∧
      (truncBits 32 x).toNat % 2 ^ 16 = 128 * (Iface.warp L g / 4) + sCol r c := by
  have hsr := hat.2.2.2.2.2
  have hpc : t.pc = (Site.sld r c).pc := by rw [hat.1, hs]
  simp only [Softmax.Control.SiteRegs, hs] at hsr
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := rA_eq
  obtain ⟨b1, b2, b3, b4⟩ := rB_eq
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, -⟩ := rC_eq
  cases r <;> fin_cases c <;> simp only [sCol]
  · obtain ⟨-, -, ⟨-, -, -, -, -, -, -, h, -⟩, -⟩ := hsr
    rw [a1] at h; exact ⟨_, _, _, Shard4.code_tc_15, rfl, h, tm0 hw⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, -, h, -⟩⟩ := hsr
    have h := h (by decide); rw [a2] at h
    exact ⟨_, _, _, Shard4.code_tc_16, rfl, h, tmo hw 32 (by decide)⟩
  · obtain ⟨-, -, ⟨-, -, -, -, -, -, -, -, h, -⟩, -⟩ := hsr
    rw [a3] at h; exact ⟨_, _, _, Shard4.code_tc_17, rfl, h, tmo hw 64 (by decide)⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩⟩ := hsr
    have h := h (by decide); rw [a4] at h
    exact ⟨_, _, _, Shard4.code_tc_18, rfl, h, tmo hw 96 (by decide)⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, h, -⟩⟩ := hsr
    rw [b1] at h; exact ⟨_, _, _, Shard4.code_tc_25, rfl, h, tm0 hw⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [b2] at h; exact ⟨_, _, _, Shard4.code_tc_26, rfl, h, tmo hw 32 (by decide)⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [b3] at h; exact ⟨_, _, _, Shard4.code_tc_27, rfl, h, tmo hw 64 (by decide)⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [b4] at h; exact ⟨_, _, _, Shard4.code_tc_28, rfl, h, tmo hw 96 (by decide)⟩
  · obtain ⟨-, -, -, ⟨-, -, -, h, -⟩⟩ := hsr
    rw [c5] at h; exact ⟨_, _, _, Shard5.code_tc_35, rfl, h, tm0 hw⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, h, -⟩⟩ := hsr
    rw [c6] at h; exact ⟨_, _, _, Shard5.code_tc_36, rfl, h, tmo hw 32 (by decide)⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [c7] at h; exact ⟨_, _, _, Shard5.code_tc_37, rfl, h, tmo hw 64 (by decide)⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, h, -⟩⟩ := hsr
    rw [c8] at h; exact ⟨_, _, _, Shard5.code_tc_38, rfl, h, tmo hw 96 (by decide)⟩

/-! ## Probability stores -/

private theorem pst_data {p : Params} {L : Launch} {g : Nat} (hw : Iface.warp L g < 8)
    {d : Softmax.Control.D} {t : TState} {r : Rd} {q : Fin 4}
    (hat : Softmax.Control.AtD p L g d t) (hs : d.site = .pst r q) :
    ∃ ss ta x, kernel.code[(Site.pst r q).pc]? = some ⟨none, .tcSt ta ss .s32x32b⟩ ∧
      ss.length = 16 ∧ t.regs ta = some (w32 x) ∧
      (truncBits 32 x).toNat % 2 ^ 16 = 128 * (Iface.warp L g / 4) + pCol r q := by
  have hsr := hat.2.2.2.2.2
  simp only [Softmax.Control.SiteRegs, hs] at hsr
  obtain ⟨-, -, -, -, a5, a6, a7, a8⟩ := rA_eq
  obtain ⟨c1, c2, c3, c4, -, -, c7, c8, c9, c10, -⟩ := rC_eq
  cases r <;> fin_cases q <;> simp only [pCol]
  · obtain ⟨-, -, -, -, ⟨-, -, h, -⟩⟩ := hsr
    rw [a5] at h; exact ⟨_, _, _, Shard4.code_tc_19, rfl, h, tmo hw 64 (by decide)⟩
  · obtain ⟨-, -, -, -, ⟨-, -, -, -, -, h, -⟩⟩ := hsr
    rw [a6] at h; exact ⟨_, _, _, Shard4.code_tc_20, rfl, h, tmo hw 80 (by decide)⟩
  · obtain ⟨-, -, -, -, ⟨-, -, -, -, h, -⟩⟩ := hsr
    rw [a7] at h; exact ⟨_, _, _, Shard4.code_tc_21, rfl, h, tmo hw 96 (by decide)⟩
  · obtain ⟨-, -, -, -, ⟨-, -, -, h, -⟩⟩ := hsr
    rw [a8] at h; exact ⟨_, _, _, Shard4.code_tc_23, rfl, h, tmo hw 112 (by decide)⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, hg, -⟩⟩ := hsr
    obtain ⟨h, -, -, -⟩ := hg (by decide)
    rw [c1] at h; exact ⟨_, _, _, Shard5.code_tc_29, rfl, h, tmo hw 64 (by decide)⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, hg, -⟩⟩ := hsr
    obtain ⟨-, -, -, h⟩ := hg (by decide)
    rw [c2] at h; exact ⟨_, _, _, Shard5.code_tc_30, rfl, h, tmo hw 80 (by decide)⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, hg, -⟩⟩ := hsr
    obtain ⟨-, -, h, -⟩ := hg (by decide)
    rw [c3] at h; exact ⟨_, _, _, Shard5.code_tc_31, rfl, h, tmo hw 96 (by decide)⟩
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, hg, -⟩⟩ := hsr
    obtain ⟨-, h, -, -⟩ := hg (by decide)
    rw [c4] at h; exact ⟨_, _, _, Shard5.code_tc_33, rfl, h, tmo hw 112 (by decide)⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [c7] at h; exact ⟨_, _, _, Shard5.code_tc_39, rfl, h, tmo hw 64 (by decide)⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [c9] at h; exact ⟨_, _, _, Shard5.code_tc_40, rfl, h, tmo hw 80 (by decide)⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, h, -⟩⟩ := hsr
    rw [c8] at h; exact ⟨_, _, _, Shard5.code_tc_41, rfl, h, tmo hw 96 (by decide)⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [c10] at h; exact ⟨_, _, _, Shard5.code_tc_43, rfl, h, tmo hw 112 (by decide)⟩

/-! ## Shared accesses -/

private theorem statA_toNat {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) :
    (statA L g).toNat = L.sharedBase + 4 * (128 * (Iface.warp L g / 4) + Iface.row L g) := by
  have hs := hp.shared
  have hb := hp.block
  have htid : (tidW L g).toNat = g % L.block := by
    simp only [tidW, Launch.oneDim_tidOf hp.cluster.2.2, Dim3.get, tr_toNat, BitVec.toNat_ofNat]
    have : g % L.block < 512 := by rw [hb]; exact Nat.mod_lt _ (by decide)
    omega
  have hrow : (andi (tidW L g) 127).toNat = Iface.row L g := by
    simp only [andi, r32, i32, tr_toNat, BitVec.toNat_and, htid, Iface.row]
    have : (BitVec.ofInt 64 127).toNat % 2 ^ 32 = 2 ^ 7 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    have : g % L.block < 512 := by rw [hb]; exact Nat.mod_lt _ (by decide)
    omega
  have hor : (or32 (sel (stg L g) (i32 128) (i32 0)) (andi (tidW L g) 127)).toNat =
      128 * (Iface.warp L g / 4) + Iface.row L g := by
    rw [← stg_eq hw]
    have hr : Iface.row L g < 128 := by simp only [Iface.row]; omega
    simp only [or32, r32, tr_toNat, BitVec.toNat_or]
    rw [Nat.mod_eq_of_lt (a := (andi (tidW L g) 127).toNat) (by rw [hrow]; omega), hrow]
    cases stg L g
    · simp only [sel, Bool.false_eq_true, ↓reduceIte]
      have : (i32 0).toNat % 2 ^ 32 = 0 := by decide
      rw [this]; simp
    · simp only [sel, ↓reduceIte]
      have : (i32 128).toNat % 2 ^ 32 = 2 ^ 7 * 1 := by decide
      rw [this, ← Nat.two_pow_add_eq_or_of_lt hr]
  simp only [statA, add32, shl, r32, tr_toNat, BitVec.toNat_add, sbW, BitVec.toNat_ofNat]
  have hi2 : (BitVec.ofInt 64 2).toNat % 2 ^ 32 = 2 := by decide
  have hor' : (or32 (sel (stg L g) (i32 128) (i32 0)) (andi (tidW L g) 127)).toNat < 256 := by
    rw [hor]; simp only [Iface.row]; omega
  rw [hi2]
  simp only [show ¬ (2 ≥ 32) by decide, ↓reduceIte, tr_toNat, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := (or32 _ _).toNat) (by omega), hor]
  have hw4 : Iface.warp L g / 4 ≤ 1 := by omega
  have hr : Iface.row L g < 128 := by simp only [Iface.row]; omega
  omega
private theorem fires_store_sh {L : Launch} {g pc base : Nat} {a : MemAccess} {t : TState}
    {e : Event} {o : Option TState} {x : BitVec 64} {off : Nat}
    (hr0 : a.rule = some .threadAccess) (hl : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg base 32) (hk : a.kind = .store) (hs : a.sem = .weak)
    (hoff : a.addr.off = (off : Int)) (hw : a.elem.width = 32) (hsrc : a.srcs.length = 1)
    (hreg : t.regs base = some (w32 x)) (hsub : t.sub = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ acc bs, e.kind = .wr acc bs ∧ acc.loc = ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat⟩ ∧ acc.size = 4 := by
  change Fires pc (memTmpl Assumptions.all L g t a) e o at hf
  rw [memTmpl_direct_weakStore hr0 hl hb hk hs] at hf
  unfold storeTmpl at hf
  have heff : effAddr L g t .shared base a.addr.off = .ok ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat⟩ := by
    simp only [effAddr, sharedEffAddr, readReg, hreg, w32, readBits_w32 hreg, hoff, bind,
      Except.bind, pure, Except.pure]
  rw [heff, hw, hsrc, hsub] at hf
  simp only [bind, Except.bind, elemAcc] at hf
  by_cases hal : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat % 4 = 0
  · have hc : ¬(32 / 8 = 0 ∨
        (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat % (32 / 8 * 1) ≠ 0) := by
      omega
    simp only [hc, ↓reduceIte] at hf
    simp only [pure, Except.pure] at hf
    split at hf
    · simp only [Fires] at hf; exact absurd (by rw [hf.1]) (hub _)
    · split at hf
      · simp only [Fires] at hf; exact absurd (by rw [hf.1]) (hub _)
      · simp only [Fires] at hf
        exact ⟨_, _, by rw [hf.1], by simp [Loc.at], rfl⟩
  · have hc : (32 / 8 = 0 ∨
        (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat % (32 / 8 * 1) ≠ 0) := by
      omega
    simp only [hc, ↓reduceIte] at hf
    simp only [throw, throwThe, MonadExceptOf.throw, Fires] at hf
    exact absurd (by rw [hf.1]) (hub _)
private theorem fires_load_global {L : Launch} {g pc base w : Nat} {a : MemAccess}
    {t : TState} {e : Event} {o : Option TState}
    (hr0 : a.rule = some .threadAccess) (hl : a.locSpace? = some .global)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .load) (hs : a.sem = .weak)
    (hnc : a.nc = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ acc bs, e.kind = .rd acc bs ∧ acc.loc.space = .global := by
  change Fires pc (memTmpl Assumptions.all L g t a) e o at hf
  rw [memTmpl_direct_weakLoad hr0 hl hb hk hs] at hf
  unfold loadTmpl at hf
  rw [hnc] at hf
  cases hea : effAddr L g t .global base a.addr.off with
  | error f =>
    simp only [hea, bind, Except.bind, Fires] at hf; exact absurd (by rw [hf.1]) (hub _)
  | ok loc =>
    have hsp : loc.space = .global := by
      simp only [effAddr, bind, Except.bind, pure, Except.pure] at hea
      split at hea
      · cases hea
      · cases hea; rfl
    cases hel : elemAcc loc (a.elem.width / 8) a.regs.length t.sub with
    | error f =>
      simp only [hea, hel, bind, Except.bind, Fires] at hf; exact absurd (by rw [hf.1]) (hub _)
    | ok acc =>
      have hsa : acc.loc.space = .global := by
        unfold elemAcc at hel
        split at hel
        · cases hel
        · simp only [pure, Except.pure, Except.ok.injEq] at hel
          rw [← hel]; simpa [Loc.at] using hsp
      simp only [hea, hel, bind, Except.bind, Bool.false_eq_true, ↓reduceIte, Fires] at hf
      obtain ⟨bs, -, he, -⟩ := hf
      exact ⟨acc, bs, by rw [he], hsa⟩
private theorem fires_load_sh {L : Launch} {g pc base : Nat} {a : MemAccess}
    {t : TState} {e : Event} {o : Option TState} {x : BitVec 64} {off : Nat}
    (hr0 : a.rule = some .threadAccess) (hl : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg base 32) (hk : a.kind = .load) (hs : a.sem = .weak)
    (hnc : a.nc = false) (hoff : a.addr.off = (off : Int)) (hw : a.elem.width = 32)
    (hreg : t.regs base = some (w32 x))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ acc bs, e.kind = .rd acc bs ∧ acc.loc = ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat + 4 * t.sub⟩ ∧
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat % (4 * a.regs.length) = 0 := by
  change Fires pc (memTmpl Assumptions.all L g t a) e o at hf
  rw [memTmpl_direct_weakLoad hr0 hl hb hk hs] at hf
  unfold loadTmpl at hf
  have heff : effAddr L g t .shared base a.addr.off = .ok ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat⟩ := by
    simp only [effAddr, sharedEffAddr, readReg, hreg, w32, readBits_w32 hreg, hoff, bind,
      Except.bind, pure, Except.pure]
  rw [heff, hnc, hw] at hf
  simp only [bind, Except.bind, elemAcc] at hf
  by_cases hal : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat %
      (4 * a.regs.length) = 0
  · have hc : ¬(32 / 8 = 0 ∨ (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat %
        (32 / 8 * a.regs.length) ≠ 0) := by
      simp only [show (32 : Nat) / 8 = 4 from rfl]; omega
    simp only [hc, ↓reduceIte, pure, Except.pure, Bool.false_eq_true, Fires] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    exact ⟨_, bs, by rw [he], by simp [Loc.at], hal⟩
  · have hc : (32 / 8 = 0 ∨ (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat %
        (32 / 8 * a.regs.length) ≠ 0) := by
      simp only [show (32 : Nat) / 8 = 4 from rfl]; omega
    simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    exact absurd (by rw [hf.1]) (hub _)

private theorem swz_div (x : BitVec 64) : (swz x).toNat / 128 = x.toNat % 2 ^ 32 / 128 := by
  simp only [swz, xor32, andi, r32, tr_toNat, BitVec.toNat_xor, BitVec.toNat_and]
  generalize hA : (shru x 3).toNat % 2 ^ 32 = A
  have h112 : (BitVec.ofInt 64 112).toNat % 2 ^ 32 = 112 := by decide
  rw [h112]
  have hle : (A &&& 112) % 2 ^ 32 < 128 := by
    have := Nat.and_le_right (n := A) (m := 112); omega
  have := Nat.shiftRight_xor_distrib (a := (A &&& 112) % 2 ^ 32) (b := x.toNat % 2 ^ 32) (i := 7)
  simp only [Nat.shiftRight_eq_div_pow] at this
  rw [this, Nat.div_eq_of_lt (by omega)]; simp

private theorem swz_lt (x : BitVec 64) : (swz x).toNat < 2 ^ 32 := by
  simp only [swz, xor32, andi, r32, tr_toNat, BitVec.toNat_xor, BitVec.toNat_and]
  exact Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
private theorem tid_toNat {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    (tidW L g).toNat = g % L.block := by
  have hb := hp.block
  simp only [tidW, Launch.oneDim_tidOf hp.cluster.2.2, Dim3.get, tr_toNat, BitVec.toNat_ofNat]
  have : g % L.block < 512 := by rw [hb]; exact Nat.mod_lt _ (by decide)
  omega

private theorem rowSb_toNat {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    (rowSb L g).toNat = L.sharedBase + 128 * Iface.row L g := by
  have hs := hp.shared
  have hb := hp.block
  have ht := tid_toNat (g := g) hp
  have h7 : (i32 7).toNat = 7 := by decide
  have hlt : g % L.block < 512 := by rw [hb]; exact Nat.mod_lt _ (by decide)
  have hsh : (shl (tidW L g) 7).toNat = (g % L.block) * 128 := by
    simp only [shl, h7, show ¬ (7 ≥ 32) by decide, ↓reduceIte, r32, tr_toNat,
      BitVec.toNat_shiftLeft, ht]
    generalize g % L.block = u at hlt ⊢
    rw [Nat.shiftLeft_eq]; omega
  have hand : (andi (shl (tidW L g) 7) 16256).toNat = 128 * Iface.row L g := by
    simp only [andi, r32, i32, tr_toNat, BitVec.toNat_and, hsh, Iface.row]
    have h1 : (BitVec.ofInt 64 16256).toNat % 2 ^ 32 = 16256 := by decide
    rw [h1]
    generalize g % L.block = u at hlt ⊢
    have h2 : u * 128 % 2 ^ 32 = u <<< 7 := by rw [Nat.shiftLeft_eq]; omega
    rw [h2, show (16256 : Nat) = 127 <<< 7 from rfl, ← Nat.shiftLeft_and_distrib,
      show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega
  simp only [rowSb, add32, r32, tr_toNat, BitVec.toNat_add, sbW, BitVec.toNat_ofNat, hand]
  have : Iface.row L g < 128 := by simp only [Iface.row]; omega
  omega

private theorem bOff_toNat {L : Launch} {g : Nat} (hw : Iface.warp L g < 8) :
    (bOff L g).toNat = 32768 * (Iface.warp L g / 4) := by
  have key : ∀ w, w < 8 → (sel (compare Cmp.gt IType.s 32 (r32 (BitVec.ofNat 64 w)) (i32 3))
      (i32 32768) (i32 0)).toNat = 32768 * (w / 4) := by decide
  exact key _ hw

/-- A swizzled Bias address lies in the 128-byte line of its unswizzled value. -/
private theorem bAddr_div {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) {n : Nat} (hn : n < 2 ^ 20) :
    (bAddr L g (n : Int)).toNat / 128 =
      (L.sharedBase + 128 * Iface.row L g + 32768 * (Iface.warp L g / 4) + n) / 128 ∧
      (bAddr L g (n : Int)).toNat < 2 ^ 32 := by
  have hs := hp.shared
  refine ⟨?_, swz_lt _⟩
  simp only [bAddr]
  rw [swz_div]
  simp only [addi, add32, r32, i32, tr_toNat, BitVec.toNat_add, rowSb_toNat hp, bOff_toNat hw,
    BitVec.toNat_ofInt]
  have : Iface.row L g < 128 := by simp only [Iface.row]; omega
  have hw4 : Iface.warp L g / 4 ≤ 1 := by omega
  omega

private theorem bAddr0_div {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) :
    (bAddr0 L g).toNat / 128 =
      (L.sharedBase + 128 * Iface.row L g + 32768 * (Iface.warp L g / 4) + 166912) / 128 ∧
      (bAddr0 L g).toNat < 2 ^ 32 := by
  have hs := hp.shared
  have hsw := swz_div (addi (rowSb L g) 166912)
  have hsl := swz_lt (addi (rowSb L g) 166912)
  have : Iface.row L g < 128 := by simp only [Iface.row]; omega
  have hval : (addi (rowSb L g) 166912).toNat = L.sharedBase + 128 * Iface.row L g + 166912 := by
    simp only [addi, r32, i32, tr_toNat, BitVec.toNat_add, rowSb_toNat hp, BitVec.toNat_ofInt]
    omega
  rw [hval] at hsw
  simp only [bAddr0]
  generalize swz (addi (rowSb L g) 166912) = z at hsw hsl ⊢
  have hw4 : Iface.warp L g / 4 ≤ 1 := by omega
  simp only [add32, r32, tr_toNat, BitVec.toNat_add, bOff_toNat hw]
  constructor <;> omega
private theorem bias_in {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) {A sub n : Nat} (hA : A % 16 = 0) (hsub : sub < 4)
    (hdiv : A / 128 =
      (L.sharedBase + 128 * Iface.row L g + 32768 * (Iface.warp L g / 4) + n) / 128)
    (hn1 : 166912 ≤ n) (hn2 : n < 183424) :
    Iface.Sh.Contains L (g / L.block) (.bias ⟨Iface.warp L g / 4 % 2, Nat.mod_lt _ (by decide)⟩)
      ⟨.shared, g / L.block, A + 4 * sub⟩ := by
  have hs := hp.shared
  have : Iface.row L g < 128 := by simp only [Iface.row]; omega
  have hw4 : Iface.warp L g / 4 ≤ 1 := by omega
  refine ⟨rfl, rfl, .inl ?_⟩
  simp only [Iface.Sh.base, Iface.Sh.size]
  have h2 : Iface.warp L g / 4 % 2 = Iface.warp L g / 4 := by omega
  rw [h2]
  omega

private theorem rD_eq : dstAt 3302 = 2784 ∧ dstAt 5188 = 4170 := by
  refine ⟨?_, ?_⟩ <;> exact dstAt_shard Shard4.shardCode_ok (by decide) (by kernel_rfl)

private theorem dstAt_shard_all {basePc : Nat} {shard : List Instr}
    (hslice : checkCodeSlice kernel basePc shard) {ps : List (Nat × Nat)}
    (h : ps.all (fun p => decide (basePc ≤ p.1) &&
      match shard[p.1 - basePc]? with | some ins => dstOfInstr ins == p.2 | none => false) = true) :
    ∀ pc r, (pc, r) ∈ ps → dstAt pc = r := by
  intro pc r hp
  have hr := List.all_eq_true.mp h (pc, r) hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  exact dstAt_shard hslice hr.1 hr.2

private theorem rBiasAddr1_eq (i : Fin 14) : dstAt (3312 + 4 * i.val) = 2794 + 4 * i.val := by
  have hall := dstAt_shard_all Shard4.shardCode_ok
    (ps := (List.finRange 14).map fun k => (3312 + 4 * k.val, 2794 + 4 * k.val))
    (by decide +kernel)
  exact hall _ _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

private theorem rBiasAddr2_eq (i : Fin 14) : dstAt (5049 + 4 * i.val) = 3982 + 4 * i.val := by
  have hall := dstAt_shard_all Shard4.shardCode_ok
    (ps := (List.finRange 14).map fun k => (5049 + 4 * k.val, 3982 + 4 * k.val))
    (by decide +kernel)
  exact hall _ _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

private theorem bAddr_off {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) {n : Nat} (hn : n < 2 ^ 20) :
    (truncBits 32 (truncBits 32 (bAddr L g (n : Int)) + BitVec.ofInt 64 ((0 : Nat) : Int))).toNat
      / 128 = (L.sharedBase + 128 * Iface.row L g + 32768 * (Iface.warp L g / 4) + n) / 128 := by
  obtain ⟨h1, h2⟩ := bAddr_div hp hw hn
  have : (BitVec.ofInt 64 ((0 : Nat) : Int)).toNat = 0 := by decide
  simp only [tr_toNat, BitVec.toNat_add, this]
  rw [← h1]; congr 1; omega

private theorem bAddr0_off {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) {off : Nat} (ho : off = 0 ∨ off = 16384) :
    (truncBits 32 (truncBits 32 (bAddr0 L g) + BitVec.ofInt 64 (off : Int))).toNat / 128 =
      (L.sharedBase + 128 * Iface.row L g + 32768 * (Iface.warp L g / 4) + (166912 + off)) /
        128 := by
  obtain ⟨h1, h2⟩ := bAddr0_div hp hw
  have hs := hp.shared
  generalize bAddr0 L g = z at h1 h2 ⊢
  have : (BitVec.ofInt 64 (off : Int)).toNat = off := by
    rcases ho with rfl | rfl <;> decide
  simp only [tr_toNat, BitVec.toNat_add, this]
  have hr : Iface.row L g < 128 := by simp only [Iface.row]; omega
  have hw4 : Iface.warp L g / 4 ≤ 1 := by omega
  rcases ho with rfl | rfl <;> omega

private theorem bld_one {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) {pc base : Nat} {a : MemAccess} {t : TState}
    {e : Event} {o : Option TState} {x : BitVec 64} {off n : Nat}
    (hr0 : a.rule = some .threadAccess) (hl : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg base 32) (hk : a.kind = .load) (hs : a.sem = .weak)
    (hnc : a.nc = false) (hoff : a.addr.off = (off : Int)) (hw32 : a.elem.width = 32)
    (hlen : a.regs.length = 4)
    (hreg : t.regs base = some (w32 x)) (hsub : t.sub < 4)
    (hdiv : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat / 128 =
      (L.sharedBase + 128 * Iface.row L g + 32768 * (Iface.warp L g / 4) + n) / 128)
    (hn1 : 166912 ≤ n) (hn2 : n < 183424)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ acc bs, e.kind = .rd acc bs ∧ acc.loc.space = .shared ∧
      Sh.Contains L (Iface.cta L g) (.bias ⟨Iface.warp L g / 4 % 2, Nat.mod_lt _ (by decide)⟩)
        acc.loc := by
  obtain ⟨acc, bs, he, hloc, hal⟩ := fires_load_sh hr0 hl hb hk hs hnc hoff hw32 hreg hf hub
  rw [hlen] at hal
  refine ⟨acc, bs, he, by rw [hloc], ?_⟩
  rw [hloc]
  exact bias_in hp hw (by omega) hsub hdiv hn1 hn2

private theorem ev_bld {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) {d : Softmax.Control.D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {b : Bool} {c : Fin 16}
    (hat : Softmax.Control.AtD p L g d t) (hs : d.site = .bld b c)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) : EvX p L g d e := by
  have hsub : t.sub < 4 := by rw [hat.2.2.1]; exact d.k.isLt
  have hsr := hat.2.2.2.2.2
  simp only [EvX, hs]
  simp only [Softmax.Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  obtain ⟨d1, d2⟩ := rD_eq
  cases b
  · obtain ⟨-, -, ⟨-, -, -, -, -, -, h0, -, -, -, hB⟩, -⟩ := hsr
    rw [d1] at h0
    replace hB : ∀ i : Fin 14, t.regs (2794 + 4 * i.val) =
        some (w32 (bAddr L g (bOffs.getD i.val 0))) := fun i => by
      rw [← rBiasAddr1_eq]; exact hB i
    fin_cases c
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_53)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 166912) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        h0 hsub (bAddr0_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_54)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 166928) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨13, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_55)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 166944) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨12, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_56)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 166960) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨11, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_57)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 166976) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨10, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_58)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 166992) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨9, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_59)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 167008) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨8, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_60)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 167024) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨7, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_61)
      exact bld_one hp hw (hf := hf) (off := 16384) (n := 183296) rfl rfl rfl rfl rfl rfl rfl rfl
        rfl h0 hsub (bAddr0_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_62)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 183312) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨6, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_63)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 183328) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨5, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_64)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 183344) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨4, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_65)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 183360) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨3, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_66)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 183376) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨2, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_67)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 183392) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨1, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_68)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 183408) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨0, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hB, -, h0,
      -⟩⟩ := hsr
    replace h0 := h0 (by simp only [Site.pc, ↓reduceIte]; omega)
    rw [d2] at h0
    replace hB : ∀ i : Fin 14, t.regs (3982 + 4 * i.val) =
        some (w32 (bAddr L g (bOffs.getD i.val 0))) := fun i => by
      rw [← rBiasAddr2_eq]; exact hB i
    fin_cases c
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_69)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 166912) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        h0 hsub (bAddr0_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_70)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 166928) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨13, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_71)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 166944) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨12, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_72)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 166960) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨11, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_73)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 166976) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨10, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_74)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 166992) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨9, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_75)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 167008) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨8, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_76)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 167024) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨7, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_77)
      exact bld_one hp hw (hf := hf) (off := 16384) (n := 183296) rfl rfl rfl rfl rfl rfl rfl rfl
        rfl h0 hsub (bAddr0_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_78)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 183312) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨6, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_79)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 183328) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨5, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_80)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 183344) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨4, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_81)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 183360) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨3, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_82)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 183376) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨2, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_83)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 183392) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨1, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_84)
      exact bld_one hp hw (hf := hf) (off := 0) (n := 183408) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨0, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub

/-! ## The other sites -/

private theorem tcStWaitLd_pst (r : Rd) (q : Fin 4) :
    Assumptions.all.any (·.tcStWaitLd (Site.pst r q).pc) = (Site.pst r q).delayed := by
  rw [Assumptions.all_tcStWaitLd]
  cases r <;> fin_cases q <;> decide

private theorem sub0 {p : Params} {L : Launch} {g : Nat} {d : Softmax.Control.D} {t : TState}
    (hat : Softmax.Control.AtD p L g d t) (hi : Softmax.Control.Inv d)
    (hb : ∀ b c, d.site ≠ .bld b c)
    (hm : ∀ k acc, ¬ Softmax.Control.midOk d.site k acc) : t.sub = 0 := by
  have h1 := hat.2.2.1
  simp only [Softmax.Control.Inv] at hi
  rcases hi with ⟨hk, -, -⟩ | hm'
  · rw [h1, hk]; rfl
  · exact absurd hm' (hm _ _)

private theorem ev_sld {p : Params} {L : Launch} {g : Nat} (hw : Iface.warp L g < 8)
    {d : Softmax.Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {r : Rd} {c : Fin 4} (hat : Softmax.Control.AtD p L g d t) (hi : Softmax.Control.Inv d)
    (hs : d.site = .sld r c) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) : EvX p L g d e := by
  obtain ⟨ds, ta, x, hcode, hlen, hr, hx⟩ := sld_data hw hat hs
  have hsub : t.sub = 0 := sub0 hat hi (by intro b c; rw [hs]; simp)
    (by intro k acc; rw [hs]; simp [Softmax.Control.midOk])
  rw [hs] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨vals, he, hl⟩ := fires_tcLd_addr hr (.inr hsub) hf hub
  simp only [EvX, hs]
  exact ⟨_, vals, he, hl.trans hlen, hx⟩

private theorem ev_pst {p : Params} {L : Launch} {g : Nat} (hw : Iface.warp L g < 8)
    {d : Softmax.Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {r : Rd} {q : Fin 4} (hat : Softmax.Control.AtD p L g d t)
    (hs : d.site = .pst r q) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) : EvX p L g d e := by
  obtain ⟨ss, ta, x, hcode, hlen, hr, hx⟩ := pst_data hw hat hs
  have hwt : Assumptions.all.any (·.tcStWaitLd t.pc) = (Site.pst r q).delayed := by
    rw [hat.1, hs]; exact tcStWaitLd_pst r q
  have hsub : t.sub = d.k.val := hat.2.2.1
  rw [hs] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [EvX, hs]
  rcases fires_tcSt_addr hr hf hub with ⟨h1, h2, h3⟩ | ⟨h1, vals, he, hl⟩
  · rw [hwt] at h1
    exact .inl ⟨h1, Fin.ext (by rw [← hsub, h2]; rfl), h3⟩
  · rw [hwt] at h1
    refine .inr ⟨?_, _, vals, he, hl.trans hlen, hx⟩
    rcases h1 with h1 | h1
    · exact .inl h1
    · exact .inr fun hk => h1 (by rw [hsub, hk]; rfl)

private theorem stat_loc {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) (j : Nat) (hj : j < 2) :
    (⟨.shared, g / L.block, (truncBits 32 (truncBits 32 (statA L g) +
      BitVec.ofInt 64 ((368 + 1024 * j : Nat) : Int))).toNat⟩ : Loc) =
      statLoc L (Iface.cta L g) (Iface.warp L g / 4) (Iface.row L g) j := by
  have hs := hp.shared
  have hr : Iface.row L g < 128 := by simp only [Iface.row]; omega
  have hw4 : Iface.warp L g / 4 ≤ 1 := by omega
  have h := statA_toNat hp hw
  generalize statA L g = z at h ⊢
  simp only [statLoc, Iface.cta, tr_toNat, BitVec.toNat_add, h, BitVec.toNat_ofInt]
  congr 1
  omega

private theorem ev_stat {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) {d : Softmax.Control.D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {pl : Bool} (hat : Softmax.Control.AtD p L g d t)
    (hi : Softmax.Control.Inv d) (hs : d.site = .stat pl)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) : EvX p L g d e := by
  have hsub : t.sub = 0 := sub0 hat hi (by intro b c; rw [hs]; simp)
    (by intro k acc; rw [hs]; simp [Softmax.Control.midOk])
  have hsr := hat.2.2.2.2.2
  simp only [Softmax.Control.SiteRegs, hs] at hsr
  simp only [EvX, hs]
  rw [hs] at hc hf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, c11, c12, -⟩ := rC_eq
  cases pl
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, h26, -⟩⟩ := hsr
    obtain ⟨-, hr⟩ := h26 (by decide)
    rw [c11] at hr
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_12)
    obtain ⟨acc, bs, he, hloc, hsz⟩ := fires_store_sh (hf := hf) (off := 368 + 1024 * 0)
      rfl rfl rfl rfl rfl rfl rfl rfl hr hsub hub
    exact ⟨acc, bs, he, by rw [hloc]; exact stat_loc hp hw 0 (by decide), hsz⟩
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩⟩ := hsr
    have hr := h16 (by decide)
    rw [c12] at hr
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_13)
    obtain ⟨acc, bs, he, hloc, hsz⟩ := fires_store_sh (hf := hf) (off := 368 + 1024 * 0)
      rfl rfl rfl rfl rfl rfl rfl rfl hr hsub hub
    exact ⟨acc, bs, he, by rw [hloc]; exact stat_loc hp hw 0 (by decide), hsz⟩

private theorem ev_fin {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) {d : Softmax.Control.D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {j : Fin 2} (hat : Softmax.Control.AtD p L g d t)
    (hi : Softmax.Control.Inv d) (hs : d.site = .fin j)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) : EvX p L g d e := by
  have hsub : t.sub = 0 := sub0 hat hi (by intro b c; rw [hs]; simp)
    (by intro k acc; rw [hs]; simp [Softmax.Control.midOk])
  have hsr := hat.2.2.2.2.2
  simp only [Softmax.Control.SiteRegs, hs] at hsr
  obtain ⟨-, -, -, -, hr, -⟩ := hsr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c13⟩ := rC_eq
  rw [c13] at hr
  simp only [EvX, hs]
  rw [hs] at hc hf
  fin_cases j
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_14)
    obtain ⟨acc, bs, he, hloc, hsz⟩ := fires_store_sh (hf := hf) (off := 368 + 1024 * 0)
      rfl rfl rfl rfl rfl rfl rfl rfl hr hsub hub
    exact ⟨acc, bs, he, by rw [hloc]; exact stat_loc hp hw 0 (by decide), hsz⟩
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_15)
    obtain ⟨acc, bs, he, hloc, hsz⟩ := fires_store_sh (hf := hf) (off := 368 + 1024 * 1)
      rfl rfl rfl rfl rfl rfl rfl rfl hr hsub hub
    exact ⟨acc, bs, he, by rw [hloc]; exact stat_loc hp hw 1 (by decide), hsz⟩

/-- **The refined event table**: an event at a softmax control state that is not undefined
behaviour has the shape, Tensor Memory columns, statistics words or shared region of `EvX`. -/
theorem evX {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) (hg : g < L.threads)
    (hw : Iface.warp L g < 8) {d : Softmax.Control.D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : Softmax.Control.AtD p L g d t) (hi : Softmax.Control.Inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) : EvX p L g d e := by
  cases hs : d.site with
  | setmax =>
    rw [hs] at hc hf
    obtain ⟨inst, he, -⟩ := site_set_max_reg hc Shard3.code_setMaxReg_3 (by decide) hf
    simp only [EvX, hs]; exact ⟨inst, by rw [he]⟩
  | sld r c => exact ev_sld hw hat hi hs hc hf hub
  | sldw c =>
    have hev := Softmax.Control.shape hp hg hat hi hc hf
    simp only [Softmax.Control.Inv, hs, Site.first, Softmax.Control.midOk, Bool.false_eq_true,
      and_false, false_or] at hi
    simp only [Softmax.Control.Ev, hs, hi.1] at hev
    simp only [EvX, hs]
    rcases hev with h | ⟨f, h⟩
    · exact h
    · exact absurd h (hub f)
  | pst r q => exact ev_pst hw hat hs hc hf hub
  | stat pl => exact ev_stat hp hw hat hi hs hc hf hub
  | fin j => exact ev_fin hp hw hat hi hs hc hf hub
  | bld b c => exact ev_bld hp hw hat hs hc hf hub
  | word k =>
    rw [hs] at hc hf; simp only [EvX, hs]
    cases k
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_48)
      exact fires_load_global (hf := hf) rfl rfl rfl rfl rfl rfl hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_49)
      exact fires_load_global (hf := hf) rfl rfl rfl rfl rfl rfl hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_load_85)
      exact fires_load_global (hf := hf) rfl rfl rfl rfl rfl rfl hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_load_86)
      exact fires_load_global (hf := hf) rfl rfl rfl rfl rfl rfl hub
  | q0 =>
    rw [hs] at hc hf; simp only [EvX, hs]
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_50)
    exact fires_load_global (hf := hf) rfl rfl rfl rfl rfl rfl hub
  | q1 =>
    rw [hs] at hc hf; simp only [EvX, hs]
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_51)
    exact fires_load_global (hf := hf) rfl rfl rfl rfl rfl rfl hub
  | uk =>
    rw [hs] at hc hf; simp only [EvX, hs]
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_52)
    exact fires_load_global (hf := hf) rfl rfl rfl rfl rfl rfl hub
  | _ => simp only [EvX, hs]

namespace BldA

/-- A Bias read of a softmax lane: in its stage's Bias buffer, word-aligned. -/
@[expose] def BldX (L : Launch) (g : Nat) (e : Event) : Prop :=
  ∃ a bs, e.kind = .rd a bs ∧ a.loc.space = .shared ∧
    Sh.Contains L (Iface.cta L g) (.bias ⟨Iface.warp L g / 4 % 2, Nat.mod_lt _ (by decide)⟩)
      a.loc ∧ a.loc.addr % 4 = 0

private theorem bld_oneA {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) {pc base : Nat} {a : MemAccess} {t : TState}
    {e : Event} {o : Option TState} {x : BitVec 64} {off n : Nat}
    (hr0 : a.rule = some .threadAccess) (hl : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg base 32) (hk : a.kind = .load) (hs : a.sem = .weak)
    (hnc : a.nc = false) (hoff : a.addr.off = (off : Int)) (hw32 : a.elem.width = 32)
    (hlen : a.regs.length = 4)
    (hreg : t.regs base = some (w32 x)) (hsub : t.sub < 4)
    (hdiv : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat / 128 =
      (L.sharedBase + 128 * Iface.row L g + 32768 * (Iface.warp L g / 4) + n) / 128)
    (hn1 : 166912 ≤ n) (hn2 : n < 183424)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    BldX L g e := by
  obtain ⟨acc, bs, he, hloc, hal⟩ := fires_load_sh hr0 hl hb hk hs hnc hoff hw32 hreg hf hub
  rw [hlen] at hal
  refine ⟨acc, bs, he, by rw [hloc], ?_, ?_⟩
  · rw [hloc]
    exact bias_in hp hw (by omega) hsub hdiv hn1 hn2
  · rw [hloc]; simp only; omega

theorem ev_bldA {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : Iface.warp L g < 8) {d : Softmax.Control.D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {b : Bool} {c : Fin 16}
    (hat : Softmax.Control.AtD p L g d t) (hs : d.site = .bld b c)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) : BldX L g e := by
  have hsub : t.sub < 4 := by rw [hat.2.2.1]; exact d.k.isLt
  have hsr := hat.2.2.2.2.2
  simp only [Softmax.Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  obtain ⟨d1, d2⟩ := rD_eq
  cases b
  · obtain ⟨-, -, ⟨-, -, -, -, -, -, h0, -, -, -, hB⟩, -⟩ := hsr
    rw [d1] at h0
    replace hB : ∀ i : Fin 14, t.regs (2794 + 4 * i.val) =
        some (w32 (bAddr L g (bOffs.getD i.val 0))) := fun i => by
      rw [← rBiasAddr1_eq]; exact hB i
    fin_cases c
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_53)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 166912) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        h0 hsub (bAddr0_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_54)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 166928) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨13, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_55)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 166944) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨12, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_56)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 166960) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨11, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_57)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 166976) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨10, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_58)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 166992) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨9, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_59)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 167008) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨8, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_60)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 167024) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨7, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_61)
      exact bld_oneA hp hw (hf := hf) (off := 16384) (n := 183296) rfl rfl rfl rfl rfl rfl rfl rfl
        rfl h0 hsub (bAddr0_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_62)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 183312) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨6, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_63)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 183328) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨5, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_64)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 183344) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨4, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_65)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 183360) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨3, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_66)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 183376) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨2, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_67)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 183392) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨1, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_68)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 183408) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨0, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hB, -, h0,
      -⟩⟩ := hsr
    replace h0 := h0 (by simp only [Site.pc, ↓reduceIte]; omega)
    rw [d2] at h0
    replace hB : ∀ i : Fin 14, t.regs (3982 + 4 * i.val) =
        some (w32 (bAddr L g (bOffs.getD i.val 0))) := fun i => by
      rw [← rBiasAddr2_eq]; exact hB i
    fin_cases c
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_69)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 166912) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        h0 hsub (bAddr0_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_70)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 166928) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨13, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_71)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 166944) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨12, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_72)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 166960) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨11, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_73)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 166976) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨10, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_74)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 166992) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨9, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_75)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 167008) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨8, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_76)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 167024) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨7, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_77)
      exact bld_oneA hp hw (hf := hf) (off := 16384) (n := 183296) rfl rfl rfl rfl rfl rfl rfl rfl
        rfl h0 hsub (bAddr0_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_78)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 183312) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨6, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_79)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 183328) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨5, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_80)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 183344) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨4, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_81)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 183360) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨3, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_82)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 183376) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨2, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_83)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 183392) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨1, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub
    · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_84)
      exact bld_oneA hp hw (hf := hf) (off := 0) (n := 183408) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hB ⟨0, by decide⟩) hsub (bAddr_off hp hw (by decide)) (by decide) (by decide) hub

end BldA

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
