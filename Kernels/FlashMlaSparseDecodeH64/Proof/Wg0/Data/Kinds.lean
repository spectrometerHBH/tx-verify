-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.V5.Step.OutRun

public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.ProbabilityWindow
public import Lemmas.V5.Core.Values
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.OutputChunk
import Mathlib.Tactic.FinCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.ControlPath
import Lemmas.V5.Core.Tmpl
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
import Mathlib.Tactic.IntervalCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.LocalRules

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- The single-precision immediate `0f3F800000` reads as one. -/
theorem valFloat_oneWord : valFloat .f32 (.bits 32 (BitVec.ofNat 64 1065353216)) = .ok 1 := by
  have h : f32Value 1065353216 = some 1 := by
    norm_num [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
      Layout.magnitude, Layout.bias, Layout.width, FVal.num]
  simpa only [b32, Rat.cast_one] using V5.Core.valFloat_b32 h (by decide)

/-- The single-precision immediate `0f00000000` reads as zero. -/
theorem valFloat_zeroWord : valFloat .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok 0 :=
  V5.Core.valFloat_z0

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

section

section

-- domain: valid-rows
public section

/-! # The peer maximum, the vote and the lazy maximum against the extended reals

`mld` (pcs 573-577) takes the maximum `r21` of the lane's scaled maximum and the peer's, and of the
true running maximum. The vote (pc 578) is the control's; if it voted, `vt` (pcs 582-585) moves
the maximum to `max r21 m` and the rescale factor to `2 ^ (m - m')`; otherwise the maximum stays
and the factor is `1.0` (`Gen.DataFacts.f_vh`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

set_option linter.unusedSimpArgs false

/-- The maximum after the vote moved it: the real `max r21 m`. -/
@[expose]
def w0Moved (r21 : EReal) (m : ℝ) : ℝ := (max r21 (m : EReal)).toReal

theorem w0Moved_eq {r21 : EReal} (h : ScoreLane r21) (m : ℝ) :
    max r21 (m : EReal) = (w0Moved r21 m : EReal) := by
  rcases h with ⟨r, rfl⟩ | rfl
  · rcases le_total r m with hr | hr
    · simp [w0Moved, max_eq_right (EReal.coe_le_coe hr)]
    · simp [w0Moved, max_eq_left (EReal.coe_le_coe hr)]
  · rw [max_eq_right bot_le]; simp [w0Moved]

/-- `sub.ftz.f32` of two words that read as reals is the real difference. -/
theorem w0v_sub {va vb : Value} {a b : ℝ} (ha : readEReal .f32 va = some (.ok (a : EReal)))
    (hb : readEReal .f32 vb = some (.ok (b : EReal))) :
    subE true va vb = .ok (.float .f32 (a - b)) := by
  rw [subE_reads ha hb (z := ((a - b : ℝ) : EReal)) (by
    rw [← EReal.coe_neg, V5.Step.addEReal_coe, sub_eq_add_neg])]
  rw [erealValue_f32]

/-- **The peer maximum** (`mld`): `r21` reads as the maximum of the lane's and the peer's; the true
running maximum stays a lane. -/
theorem w0v_mld (V : Nat → Value) {loc pm mx : EReal} (h1 : Rd (V 1109) loc) (h2 : Rd (V 1110) pm)
    (h3 : Rd (V 2885) mx) :
    Rd (lookupD (mld_facts1 V) 479) (max loc pm) ∧
      Rd (lookupD (mld_facts1 V) 2885) (max mx (max loc pm)) := by
  have h479 : Rd (mld_v573 V) (max loc pm) := w0r_max (by decide) h1 h2
  exact ⟨h479, w0r_max (r1 := 2885) (r2 := 479) (by decide) h3 h479⟩

/-- **The lazy maximum** (`vt` and `f_join`): with the vote the maximum is `max r21 m` and the
factor `2 ^ (m - m')`, without it `m` and `1`. -/
theorem w0v_join (Vh : Nat → Value) {r21 : EReal} {m : ℝ} (vt : Bool) (h479 : Rd (Vh 479) r21)
    (h2950 : Rd (Vh 2950) (m : EReal))
    (h2951 : Vh 2951 = .bits 32 (BitVec.ofNat 64 1065353216)) :
    Rd (if vt then vt_v585 Vh else Vh 2950) ((if vt then w0Moved r21 m else m : ℝ) : EReal) ∧
      readEReal .f32 (if vt then vt_v584 Vh else Vh 2951) =
        some (.ok (((2 : ℝ) ^ (m - (if vt then w0Moved r21 m else m) : ℝ) : ℝ) : EReal)) := by
  have hl : ScoreLane r21 := rd_lane h479
  have hmax : Rd (vt_v582 Vh) (max r21 (m : EReal)) := w0r_max (by decide) h479 h2950
  rw [w0Moved_eq hl] at hmax
  cases vt
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_self]
    refine ⟨h2950, ?_⟩
    rw [h2951, V5.Step.readEReal_of_valFloat valFloat_oneWord]
    simp
  · simp only [↓reduceIte]
    refine ⟨hmax, ?_⟩
    have e : vt_v583 Vh = .float .f32 (m - w0Moved r21 m) :=
      okVal_ok (w0v_sub (rd_read h2950) (rd_read hmax))
    have e2 : vt_v584 Vh = .float .f32 (Real.rpow 2 (m - w0Moved r21 m)) :=
      okVal_ok (by rw [e]; exact ex2E_real (readEReal_float _))
    rw [e2, readEReal_float]
    rfl

/-- `0f40C00000` reads as `6`. -/
theorem valFloat_six : valFloat .f32 (.bits 32 (BitVec.ofNat 64 1086324736)) = .ok 6 := by
  have h : f32Value 1086324736 = some (6 : ℚ) := by decide +kernel
  have := V5.Core.valFloat_b32 h (by norm_num)
  simpa [b32] using this

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The frames of the chain of data facts

Between two links of the chain (`Gen/DataFacts.lean`), a register of the keep-set `w0Keep*` is
live and no key of the run's facts, so it keeps its value. Generated by `Gen/w0num_frame_gen.py`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

variable {x : BitVec 64} {m l mx sk : Value} {lo hi : List Value} {mw : Value}
  {p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value} {pm : Value} {vt : Bool}


/-- The registers kept by `P`. -/
@[expose]
def w0KeepP : List Nat :=
  [1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1018, 1019, 1020, 1021, 1022, 1023,
   1024, 1025, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1036, 1037, 1038, 1039,
   1040, 1041, 1042, 1043, 467, 3243, 2950, 2955, 2885, 2880]

/-- The registers kept by `Pld0`. -/
@[expose]
def w0KeepPld0 : List Nat :=
  [1011, 1012, 1013, 1014, 1015, 1016, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025,
   1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041,
   1042, 1043, 467, 3243, 2950, 2955, 2885, 2880]

/-- The registers kept by `Pld1`. -/
@[expose]
def w0KeepPld1 : List Nat :=
  [1015, 1016, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1027, 1028, 1029, 1030,
   1031, 1032, 1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 467, 3243,
   2950, 2955, 2885, 2880]

/-- The registers kept by `Pld2`. -/
@[expose]
def w0KeepPld2 : List Nat :=
  [1020, 1021, 1022, 1023, 1024, 1025, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034,
   1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 467, 3243, 2950, 2955, 2885, 2880, 3242,
   3247]

/-- The registers kept by `Pld3`. -/
@[expose]
def w0KeepPld3 : List Nat :=
  [1024, 1025, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1036, 1037, 1038, 1039,
   1040, 1041, 1042, 1043, 467, 3243, 2950, 2955, 2885, 2880, 3242, 3247, 3252, 3256]

/-- The registers kept by `Pld4`. -/
@[expose]
def w0KeepPld4 : List Nat :=
  [1029, 1030, 1031, 1032, 1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043,
   467, 3243, 2950, 2955, 2885, 2880, 3242, 3247, 3252, 3256, 3260, 3264]

/-- The registers kept by `Pld5`. -/
@[expose]
def w0KeepPld5 : List Nat :=
  [1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 467, 3243, 2950, 2955,
   2885, 3242, 3247, 3252, 3256, 3260, 3264, 3268, 3272, 2880]

/-- The registers kept by `Pld6`. -/
@[expose]
def w0KeepPld6 : List Nat :=
  [1038, 1039, 1040, 1041, 1042, 1043, 467, 3243, 2950, 2955, 2885, 2880, 3242, 3247, 3252,
   3256, 3260, 3264, 3268, 3272, 3276, 3280]

/-- The registers kept by `Pld7`. -/
@[expose]
def w0KeepPld7 : List Nat :=
  [1042, 1043, 467, 3243, 2950, 2955, 2885, 2880, 3242, 3247, 3252, 3256, 3260, 3264, 3268,
   3272, 3276, 3280, 3284, 3288]

/-- The registers kept by `Pld8`. -/
@[expose]
def w0KeepPld8 : List Nat :=
  [467, 3243, 2950, 2955, 2885, 2880, 3242, 3247, 3252, 3256, 3260, 3264, 3268, 3272, 3276,
   3280, 3284, 3288, 3292, 3296]

/-- The registers kept by `Mst`. -/
@[expose]
def w0KeepMst : List Nat :=
  [3242, 3247, 3252, 3256, 3260, 3264, 3268, 3272, 3276, 3280, 3284, 3288, 3292, 3296,
   3300, 3304, 467, 3243, 2950, 2955, 2885, 2880]

/-- The registers kept by `Vote`. -/
@[expose]
def w0KeepVote : List Nat :=
  [3242, 3247, 3252, 3256, 3260, 3264, 3268, 3272, 3276, 3280, 3284, 3288, 3292, 3296,
   3300, 3304, 467, 3243, 2950, 2955, 2880]

/-- The registers kept by `Vh`. -/
@[expose]
def w0KeepVh : List Nat :=
  [3242, 3247, 3252, 3256, 3260, 3264, 3268, 3272, 3276, 3280, 3284, 3288, 3292, 3296,
   3300, 3304, 479, 2885, 467, 3243, 2950, 2955, 2880]

/-- The registers kept by `Join`. -/
@[expose]
def w0KeepJoin : List Nat :=
  [3242, 3247, 3252, 3256, 3260, 3264, 3268, 3272, 3276, 3280, 3284, 3288, 3292, 3296,
   3300, 3304, 467, 3243, 2955, 2885, 2880]

/-- The registers kept by `Ost`. -/
@[expose]
def w0KeepOst : List Nat :=
  [2950, 2951, 2885, 467, 3243, 2880]

private theorem peerPacked_keep (F : List (Nat × Value)) (k r : Nat)
    (hr : r ∈ peerPackLive (k + 1)) (hne : r ≠ 4031 + k) :
    lookupD (peerPacked F (k + 1)) r = lookupD (peerPacked F k) r := by
  rw [peerPacked]
  apply lk_frame (K := [r]) _ _ (by simp)
  · intro q hq
    simpa only [List.mem_singleton.mp hq] using hr
  · intro q hq
    simpa [peerPackOutputs, List.mem_singleton.mp hq] using hne

theorem w0c_fr_pst (n : Nat) (hn : n ≤ 8) (r : Nat) (hr : r ∈ w0KeepP) :
    lookupD (peerPacked (m_vm x m l mx sk lo hi mw) n) r =
      lookupD (m_vm x m l mx sk lo hi mw) r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hframe (k : Fin 8) : ∀ q ∈ w0KeepP,
        q ∈ peerPackLive (k.val + 1) ∧ q ≠ 4031 + k.val := by
      fin_cases k <;> decide
    obtain ⟨hlive, hne⟩ := hframe ⟨n, by omega⟩ r hr
    rw [peerPacked_keep _ _ _ hlive hne, ih (by omega)]

/-- The register of column `c` of the low half holds the load's word. -/
theorem w0c_vm_lo (hlen : lo.length = 32) (c : Nat) (hc : c < 32) :
    lookupD (s_vm x m l mx sk lo hi mw) (2886 + c) = lo.getD c (.pred false) := by
  have hr : 2886 + c ∈ loRegs := by
    simp only [loRegs, List.mem_range'_1]; omega
  unfold s_vm f_sldw
  rw [lk_snoc (by
    simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    omega)]
  rw [lk_head_mem (by
    simpa only [factsFrom, List.map_map, Function.comp_def, List.map_id'] using hr)]
  have hrr : loRegs = List.range' 2886 lo.length := by simp [loRegs, hlen]
  have hz : (loRegs.zip lo).lookup (2886 + c) = some (lo[c]'(by omega)) := by
    rw [hrr]; exact lookup_range_zip 2886 lo c (by omega)
  unfold lookupD
  rw [lookup_factsFrom_mem hr]
  simp only [hz, Option.getD_some]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show c < lo.length by omega)]

/-- The registers of the low half's words, kept by the masks. -/
theorem w0c_lo_mvm : ∀ r ∈ loRegs,
    lookupD (m_vm x m l mx sk lo hi mw) r = lookupD (s_vm x m l mx sk lo hi mw) r := by
  intro r hr
  unfold m_vm
  exact lk_frame (K := loRegs) (by decide)
    (by simp only [mask_facts4, List.map_cons, List.map_nil]; decide) hr

/-- The registers for a later pack still hold the words loaded from the low half. -/
theorem w0c_lo_at (hlen : lo.length = 32) (k c : Nat) (hk : 4 * k ≤ c) (hc : c < 32) :
    lookupD (peerPacked (m_vm x m l mx sk lo hi mw) k) (2886 + c) =
      lo.getD c (.pred false) := by
  induction k with
  | zero =>
    rw [peerPacked, w0c_lo_mvm _ (by simp only [loRegs, List.mem_range'_1]; omega)]
    exact w0c_vm_lo hlen c hc
  | succ k ih =>
    have hr : 2886 + c ∈ List.range' (2886 + 4 * (k + 1)) (32 - 4 * (k + 1)) := by
      simp only [List.mem_range'_1]
      omega
    have hkeep : 2886 + c ∈ peerPackLive (k + 1) := by simp [peerPackLive, hr]
    rw [peerPacked_keep _ _ _ hkeep (by omega), ih (by omega)]

theorem w0c_fr_pld0 : ∀ r ∈ w0KeepPld0,
    lookupD (f_pld0 x m l mx sk lo hi mw) r =
      lookupD (f_pst7 x m l mx sk lo hi mw) r := by
  intro r hr
  unfold f_pld0
  exact lk_frame (K := w0KeepPld0) (by decide)
    (by simp only [pk476_facts1, List.map_cons, List.map_nil]; decide) hr

theorem w0c_fr_pld1 : ∀ r ∈ w0KeepPld1,
    lookupD (f_pld1 x m l mx sk lo hi mw p0) r =
      lookupD (s_pld0 x m l mx sk lo hi mw p0) r := by
  intro r hr
  unfold f_pld1
  exact lk_frame (K := w0KeepPld1) (by decide)
    (by simp only [PeerSum.outputRegs]; decide) hr

theorem w0c_fr_pld2 : ∀ r ∈ w0KeepPld2,
    lookupD (f_pld2 x m l mx sk lo hi mw p0 p1) r =
      lookupD (s_pld1 x m l mx sk lo hi mw p0 p1) r := by
  intro r hr
  unfold f_pld2
  exact lk_frame (K := w0KeepPld2) (by decide)
    (by simp only [PeerSum.outputRegs]; decide) hr

theorem w0c_fr_pld3 : ∀ r ∈ w0KeepPld3,
    lookupD (f_pld3 x m l mx sk lo hi mw p0 p1 p2) r =
      lookupD (s_pld2 x m l mx sk lo hi mw p0 p1 p2) r := by
  intro r hr
  unfold f_pld3
  exact lk_frame (K := w0KeepPld3) (by decide)
    (by simp only [PeerSum.outputRegs]; decide) hr

theorem w0c_fr_pld4 : ∀ r ∈ w0KeepPld4,
    lookupD (f_pld4 x m l mx sk lo hi mw p0 p1 p2 p3) r =
      lookupD (s_pld3 x m l mx sk lo hi mw p0 p1 p2 p3) r := by
  intro r hr
  unfold f_pld4
  exact lk_frame (K := w0KeepPld4) (by decide)
    (by simp only [PeerSum.outputRegs]; decide) hr

theorem w0c_fr_pld5 : ∀ r ∈ w0KeepPld5,
    lookupD (f_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4) r =
      lookupD (s_pld4 x m l mx sk lo hi mw p0 p1 p2 p3 p4) r := by
  intro r hr
  unfold f_pld5
  exact lk_frame (K := w0KeepPld5) (by decide)
    (by simp only [PeerSum.outputRegs]; decide) hr

theorem w0c_fr_pld6 : ∀ r ∈ w0KeepPld6,
    lookupD (f_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5) r =
      lookupD (s_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5) r := by
  intro r hr
  unfold f_pld6
  exact lk_frame (K := w0KeepPld6) (by decide)
    (by simp only [PeerSum.outputRegs]; decide) hr

theorem w0c_fr_pld7 : ∀ r ∈ w0KeepPld7,
    lookupD (f_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6) r =
      lookupD (s_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6) r := by
  intro r hr
  unfold f_pld7
  exact lk_frame (K := w0KeepPld7) (by decide)
    (by simp only [PeerSum.outputRegs]; decide) hr

theorem w0c_fr_pld8 : ∀ r ∈ w0KeepPld8,
    lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r := by
  intro r hr
  unfold f_pld8
  exact lk_frame (K := w0KeepPld8) (by decide)
    (by simp only [PeerSum.outputRegs]; decide) hr

theorem w0c_fr_mst : ∀ r ∈ w0KeepMst,
    lookupD (f_mst x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r := by
  intro r hr
  unfold f_mst
  exact lk_frame (K := w0KeepMst) (by decide)
    (by simp only [rmax_facts2, List.map_cons, List.map_nil]; decide) hr

theorem w0c_fr_vote : ∀ r ∈ w0KeepVote,
    lookupD (f_vote x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) r =
      lookupD (s_mld x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) r := by
  intro r hr
  unfold f_vote
  exact lk_frame (K := w0KeepVote) (by decide)
    (by simp only [mld_facts1, List.map_cons, List.map_nil]; decide) hr

theorem w0c_fr_vh : ∀ r ∈ w0KeepVh,
    lookupD (f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) r =
      lookupD (f_vote x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) r := by
  intro r hr
  show lookupD ([_] ++ factsFrom _ _) r = _
  exact lk_frame (K := w0KeepVh) (by decide)
    (by simp only [List.map_cons, List.map_nil]; decide) hr

theorem w0c_fr_join : ∀ r ∈ w0KeepJoin,
    lookupD (f_join x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) r =
      lookupD (f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) r := by
  intro r hr
  unfold f_join
  exact lk_frame (K := w0KeepJoin) (by decide)
    (by simp only [List.map_cons, List.map_nil]; decide) hr

theorem w0c_sn_pld0 (r : Nat) (ha : r ≠ 3146) (hb : r ≠ 3148) :
    lookupD (s_pld0 x m l mx sk lo hi mw p0) r =
      lookupD (f_pld0 x m l mx sk lo hi mw) r := by
  unfold s_pld0
  exact lk_snoc (by simp [ha, hb])

theorem w0c_hd_pld0 : lookupD (s_pld0 x m l mx sk lo hi mw p0) 3146 = p0.1 ∧
    lookupD (s_pld0 x m l mx sk lo hi mw p0) 3148 = p0.2 := by
  unfold s_pld0
  refine ⟨lk_snoc_head ?_ (by simp [List.lookup]), lk_snoc_head ?_ (by simp [List.lookup])⟩
  all_goals
    unfold f_pld0
    simp only [pk476_facts1, factsFrom, List.map_append, List.map_cons, List.map_nil]
    decide

theorem w0c_sn_pld1 (r : Nat) (ha : r ≠ 3150) (hb : r ≠ 3152) :
    lookupD (s_pld1 x m l mx sk lo hi mw p0 p1) r =
      lookupD (f_pld1 x m l mx sk lo hi mw p0) r := by
  unfold s_pld1
  exact lk_snoc (by simp [ha, hb])

theorem w0c_hd_pld1 : lookupD (s_pld1 x m l mx sk lo hi mw p0 p1) 3150 = p1.1 ∧
    lookupD (s_pld1 x m l mx sk lo hi mw p0 p1) 3152 = p1.2 := by
  unfold s_pld1
  refine ⟨lk_snoc_head ?_ (by simp [List.lookup]), lk_snoc_head ?_ (by simp [List.lookup])⟩
  all_goals
    unfold f_pld1
    simp only [PeerSum.outputRegs, factsFrom, List.map_append, List.map_cons, List.map_nil]
    decide

theorem w0c_sn_pld2 (r : Nat) (ha : r ≠ 3154) (hb : r ≠ 3156) :
    lookupD (s_pld2 x m l mx sk lo hi mw p0 p1 p2) r =
      lookupD (f_pld2 x m l mx sk lo hi mw p0 p1) r := by
  unfold s_pld2
  exact lk_snoc (by simp [ha, hb])

theorem w0c_hd_pld2 : lookupD (s_pld2 x m l mx sk lo hi mw p0 p1 p2) 3154 = p2.1 ∧
    lookupD (s_pld2 x m l mx sk lo hi mw p0 p1 p2) 3156 = p2.2 := by
  unfold s_pld2
  refine ⟨lk_snoc_head ?_ (by simp [List.lookup]), lk_snoc_head ?_ (by simp [List.lookup])⟩
  all_goals
    unfold f_pld2
    simp only [PeerSum.outputRegs, factsFrom, List.map_append, List.map_cons, List.map_nil]
    decide

theorem w0c_sn_pld3 (r : Nat) (ha : r ≠ 3158) (hb : r ≠ 3160) :
    lookupD (s_pld3 x m l mx sk lo hi mw p0 p1 p2 p3) r =
      lookupD (f_pld3 x m l mx sk lo hi mw p0 p1 p2) r := by
  unfold s_pld3
  exact lk_snoc (by simp [ha, hb])

theorem w0c_hd_pld3 : lookupD (s_pld3 x m l mx sk lo hi mw p0 p1 p2 p3) 3158 = p3.1 ∧
    lookupD (s_pld3 x m l mx sk lo hi mw p0 p1 p2 p3) 3160 = p3.2 := by
  unfold s_pld3
  refine ⟨lk_snoc_head ?_ (by simp [List.lookup]), lk_snoc_head ?_ (by simp [List.lookup])⟩
  all_goals
    unfold f_pld3
    simp only [PeerSum.outputRegs, factsFrom, List.map_append, List.map_cons, List.map_nil]
    decide

theorem w0c_sn_pld4 (r : Nat) (ha : r ≠ 3162) (hb : r ≠ 3164) :
    lookupD (s_pld4 x m l mx sk lo hi mw p0 p1 p2 p3 p4) r =
      lookupD (f_pld4 x m l mx sk lo hi mw p0 p1 p2 p3) r := by
  unfold s_pld4
  exact lk_snoc (by simp [ha, hb])

theorem w0c_hd_pld4 : lookupD (s_pld4 x m l mx sk lo hi mw p0 p1 p2 p3 p4) 3162 = p4.1 ∧
    lookupD (s_pld4 x m l mx sk lo hi mw p0 p1 p2 p3 p4) 3164 = p4.2 := by
  unfold s_pld4
  refine ⟨lk_snoc_head ?_ (by simp [List.lookup]), lk_snoc_head ?_ (by simp [List.lookup])⟩
  all_goals
    unfold f_pld4
    simp only [PeerSum.outputRegs, factsFrom, List.map_append, List.map_cons, List.map_nil]
    decide

theorem w0c_sn_pld5 (r : Nat) (ha : r ≠ 3166) (hb : r ≠ 3168) :
    lookupD (s_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5) r =
      lookupD (f_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4) r := by
  unfold s_pld5
  exact lk_snoc (by simp [ha, hb])

theorem w0c_hd_pld5 : lookupD (s_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5) 3166 = p5.1 ∧
    lookupD (s_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5) 3168 = p5.2 := by
  unfold s_pld5
  refine ⟨lk_snoc_head ?_ (by simp [List.lookup]), lk_snoc_head ?_ (by simp [List.lookup])⟩
  all_goals
    unfold f_pld5
    simp only [PeerSum.outputRegs, factsFrom, List.map_append, List.map_cons, List.map_nil]
    decide

theorem w0c_sn_pld6 (r : Nat) (ha : r ≠ 3170) (hb : r ≠ 3172) :
    lookupD (s_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6) r =
      lookupD (f_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5) r := by
  unfold s_pld6
  exact lk_snoc (by simp [ha, hb])

theorem w0c_hd_pld6 : lookupD (s_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6) 3170 = p6.1 ∧
    lookupD (s_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6) 3172 = p6.2 := by
  unfold s_pld6
  refine ⟨lk_snoc_head ?_ (by simp [List.lookup]), lk_snoc_head ?_ (by simp [List.lookup])⟩
  all_goals
    unfold f_pld6
    simp only [PeerSum.outputRegs, factsFrom, List.map_append, List.map_cons, List.map_nil]
    decide

theorem w0c_sn_pld7 (r : Nat) (ha : r ≠ 3174) (hb : r ≠ 3176) :
    lookupD (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (f_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6) r := by
  unfold s_pld7
  exact lk_snoc (by simp [ha, hb])

theorem w0c_hd_pld7 : lookupD (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) 3174 = p7.1 ∧
    lookupD (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) 3176 = p7.2 := by
  unfold s_pld7
  refine ⟨lk_snoc_head ?_ (by simp [List.lookup]), lk_snoc_head ?_ (by simp [List.lookup])⟩
  all_goals
    unfold f_pld7
    simp only [PeerSum.outputRegs, factsFrom, List.map_append, List.map_cons, List.map_nil]
    decide

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The first link of the chain: the block's reads and the mask

At the first facts of the block (`s_vm`) the registers hold the block's reads: the mask word, the
high score words and the carried statistics and the scale. The mask chain (`m_vm`) turns them into
the masked words (`w0m_facts4`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

variable (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)

theorem w0c_vm_mw : lookupD (s_vm x m l mx sk lo hi mw) 1002 = mw := by
  unfold s_vm
  refine lk_snoc_head (by
    simp only [f_sldw, f_sld1F, f_car, factsFrom, hiRegs, loRegs, List.map_append, List.map_cons,
      List.map_nil, List.map_map, Function.comp_def]
    decide) (by simp)

/-- The statistics and the scale at the first facts. -/
theorem w0c_vm_car (r : Nat) (hr : r ∈ [467, 3243, 2950, 2955, 2885, 2880]) :
    lookupD (s_vm x m l mx sk lo hi mw) r = lookupD (f_car x m l mx sk) r := by
  unfold s_vm
  rw [lk_snoc (by
    simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
    revert hr; revert r; decide)]
  unfold f_sldw f_sld1F
  rw [lk_skip (by
    simp only [factsFrom, loRegs, List.map_map, Function.comp_def]
    revert hr; revert r; decide)]
  exact lk_head_mem (by simp only [f_car, List.map_cons, List.map_nil]; revert hr; revert r; decide)

theorem w0c_vm_hi (hlen : hi.length = 32) (c : Nat) (hc : c < 32) :
    lookupD (s_vm x m l mx sk lo hi mw) (2918 + c) = hi.getD c (.pred false) := by
  have hr : 2918 + c ∈ hiRegs := by
    simp only [hiRegs, List.mem_range'_1]; omega
  unfold s_vm
  rw [lk_snoc (by
    simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    omega)]
  unfold f_sldw f_sld1F
  rw [lk_skip (by
    simp only [factsFrom, loRegs, List.map_map, Function.comp_def, List.mem_map, List.mem_range'_1]
    rintro ⟨a, ⟨h1, h2⟩, h3⟩
    omega)]
  rw [lk_skip (by
    simp only [f_car, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    omega)]
  have hrr : hiRegs = List.range' 2918 hi.length := by simp [hiRegs, hlen]
  have hz : (hiRegs.zip hi).lookup (2918 + c) = some (hi[c]'(by omega)) := by
    rw [hrr]; exact lookup_range_zip 2918 hi c (by omega)
  unfold lookupD
  rw [lookup_factsFrom_mem hr]
  simp only [hz, Option.getD_some]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show c < hi.length by omega)]

/-- **The masked words** (`m_vm`): column `c`'s register holds the high word if the mask selects it,
else the pattern of `-inf`. -/
theorem w0c_mask {n : Nat} (hn : n < 2 ^ 32) (hmw : mw = .bits 32 (BitVec.ofNat 64 n))
    (hlen : hi.length = 32) (hb4 : ∀ c < 32, (hi.getD c (.pred false)).bytes = 4) (c : Nat)
    (hc : c < 32) :
    lookupD (m_vm x m l mx sk lo hi mw) (w0mReg c) =
      if n.testBit c = true then hi.getD c (.pred false) else w0NegInf := by
  have hk : w0mReg c ∈ (mask_facts4 (lookupD (s_vm x m l mx sk lo hi mw))).map Prod.fst := by
    simp only [mask_facts4, List.map_cons, List.map_nil]
    revert c; decide
  unfold m_vm
  rw [lk_head_mem hk]
  rw [w0m_facts4 (lookupD (s_vm x m l mx sk lo hi mw)) n hn (by rw [w0c_vm_mw, hmw])
    (fun i hi' => by rw [w0c_vm_hi x m l mx sk lo hi mw hlen i hi']; exact hb4 i hi') c hc]
  rw [w0c_vm_hi x m l mx sk lo hi mw hlen c hc]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The lemmas of the probabilities

`Gen.pw` (pcs 586-703): with the maximum `m'` (`%r2492`), the factor `alpha` (`%r2951`), the scale
`sc` and the sums `S c` (extended reals, `-inf` for a masked column), column `c` has the
probability `w0Prob sc m' (S c)` (the exponential of the fma, exact), the sixteen words stored by
the `ost` sites are the bf16 packs of the pairs, and the running sum is
`l * alpha + sum_c w0Prob sc m' (S c)`. Generated by `Gen/w0num_p_gen.py`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

noncomputable section

set_option linter.unusedSimpArgs false

/-- The running sum of the first `n` terms. -/
@[expose]
def w0Se (f : Nat → ℝ) : Nat → ℝ
  | 0 => 0
  | n + 1 => w0Se f n + f n

/-- The probabilities of the even and the odd columns. -/
@[expose]
def w0Pe (sc m : ℝ) (S : Nat → EReal) (i : Nat) : ℝ := w0Prob sc m (S (2 * i))
@[expose]
def w0Po (sc m : ℝ) (S : Nat → EReal) (i : Nat) : ℝ := w0Prob sc m (S (2 * i + 1))

theorem w0Se_sum32 (sc m : ℝ) (S : Nat → EReal) :
    w0Se (w0Pe sc m S) 16 + w0Se (w0Po sc m S) 16 =
      ∑ i ∈ Finset.range 32, w0Prob sc m (S i) := by
  simp only [w0Se, w0Pe, w0Po, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem pairRead_zero :
    pairRead (.bits 64 0) = some (.ok (((0 : ℝ) : EReal), ((0 : ℝ) : EReal))) := by
  have h := V5.Step.readEReal_of_valFloat valFloat_zeroWord
  exact pairRead_of_reads (by simpa [splitValue, truncBits] using h)
    (by simpa [splitValue, truncBits] using h)

theorem w0p_ex2 {s : EReal} (hs : ScoreLane s) {sc m : ℝ} (hsc : 0 < sc) :
    okVal (.bits 32 0) (ex2E true (erealValue .f32 (s * (sc : EReal) + ((-m : ℝ) : EReal)))) =
      .float .f32 (w0Prob sc m s) := by
  rcases hs with ⟨r, rfl⟩ | rfl
  · rw [← EReal.coe_mul, ← EReal.coe_add, erealValue_f32, ex2E_real (readEReal_float _)]
    simp only [w0Prob, okVal, EReal.coe_ne_bot, ite_false, EReal.toReal_coe]
    rw [mul_comm, sub_eq_add_neg]; rfl
  · have : (⊥ : EReal) * (sc : EReal) + ((-m : ℝ) : EReal) = ⊥ := by
      rw [EReal.bot_mul_of_pos (by exact_mod_cast hsc), EReal.bot_add]
    rw [this, erealValue_bot, ex2E_negInf]
    simp [w0Prob, okVal]

theorem w0p_fma {va vb vc : Value} {s0 s1 : EReal} {sc m : ℝ} (hsc : 0 < sc)
    (ha : pairRead va = some (.ok (s0, s1))) (l0 : ScoreLane s0) (l1 : ScoreLane s1)
    (hb : pairRead vb = some (.ok ((sc : EReal), (sc : EReal))))
    (hc : pairRead vc = some (.ok (((-m : ℝ) : EReal), ((-m : ℝ) : EReal)))) :
    okVal (.bits 64 0) (fma2E va vb vc) =
      .pair (erealValue .f32 (s0 * (sc : EReal) + ((-m : ℝ) : EReal)))
        (erealValue .f32 (s1 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
  obtain ⟨z0, k0⟩ := w0r_mulpos l0 hsc
  obtain ⟨z1, k1⟩ := w0r_mulpos l1 hsc
  rw [fma2E_reads ha hb hc (by rw [z0]; exact (lane_add_coe k0 (-m)).2)
    (by rw [z1]; exact (lane_add_coe k1 (-m)).2)]
  rfl

theorem w0p_add {r1 r2 : Nat} (hne : r1 ≠ r2) {va vb : Value} {a b p q : ℝ}
    (ha : pairRead va = some (.ok ((a : EReal), (b : EReal))))
    (hb : vb = .pair (.float .f32 p) (.float .f32 q)) :
    okVal (.bits 32 0) (fF add2NL [.reg r1, .reg r2] [va, vb]) =
      .pair (.float .f32 (a + p)) (.float .f32 (b + q)) := by
  have e : fF add2NL [.reg r1, .reg r2] [va, vb] = add2NE va vb := by
    have h21 : (r2 == r1) = false := beq_false_of_ne (Ne.symm hne)
    simp [fF, fOpnd, lk, regsOf, regOf, add2NL, List.lookup, h21]
  rw [e, add2NE_reads ha (hb ▸ pairRead_pair (rd_float p) (rd_float q))
    (V5.Step.addEReal_coe a p) (V5.Step.addEReal_coe b q)]
  simp only [erealValue_f32]
  rfl

theorem w0p_bf {x y : ℝ} :
    okVal (.bits 32 0) (bfE [.float .f32 x, .float .f32 y]) = Assumptions.bf16Pair y x := by
  simp [bfE, valFloat, okVal, pure, Except.pure, Except.toOption]

/-- The negated maximum, twice: the pair the fmas add. -/
theorem w0p_neg {Vm : Value} {m : ℝ} (h : Rd Vm (m : EReal)) :
    okVal (.bits 32 0) (fF (negL true) [.reg 2950] [Vm]) = .float .f32 (-m) := by
  have e : fF (negL true) [.reg 2950] [Vm] = negE true Vm := by
    simp [fF, fOpnd, lk, regsOf, regOf, negL, List.lookup]
  rw [e, negE_reads (rd_read h), ← EReal.coe_neg, erealValue_f32]
  rfl


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # Conditions of the row-maximum items

The `fn` items of the row maximum (`max.ftz`, the scale) are no fault when their sources read as
extended reals (`Rd`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

theorem c_max {r1 r2 : Nat} (hne : r1 ≠ r2) {va vb : Value} {x y : EReal} (ha : Rd va x)
    (hb : Rd vb y) : ∃ v, fF maxFL [.reg r1, .reg r2] [va, vb] = .ok v := by
  have e : fF maxFL [.reg r1, .reg r2] [va, vb] = maxFE va vb := by
    have h21 : (r2 == r1) = false := beq_false_of_ne (Ne.symm hne)
    simp [fF, fOpnd, lk, regsOf, regOf, maxFL, List.lookup, h21]
  rw [e, maxFE_reads (rd_read ha) (rd_read hb)]
  exact ⟨_, rfl⟩

theorem c_maxI {r : Nat} {va : Value} {x : EReal} (ha : Rd va x) :
    ∃ v, fF maxFL [.reg r, .f32imm 4286578688] [va] = .ok v := by
  have e : fF maxFL [.reg r, .f32imm 4286578688] [va] = maxFE va negInf32 := by
    simp [fF, fOpnd, lk, regsOf, regOf, maxFL]
  rw [e, maxFE_reads (rd_read ha) readEReal_negInf]
  exact ⟨_, rfl⟩

theorem c_scale {a b : Nat} (hne : a ≠ b) {vm vs : Value} {M : EReal} {sc : ℝ} (hsc : 0 < sc)
    (hm : Rd vm M) (hs : readEReal .f32 vs = some (.ok (sc : EReal))) :
    ∃ v, fF (mulL true) [.reg a, .reg b] [vm, vs] = .ok v := by
  have e : fF (mulL true) [.reg a, .reg b] [vm, vs] = mulE true vm vs := by
    have h21 : (b == a) = false := beq_false_of_ne (Ne.symm hne)
    simp [fF, fOpnd, lk, regsOf, regOf, mulL, List.lookup, h21]
  obtain ⟨hz, -⟩ := w0r_mulpos hm.2.2 hsc
  rw [e, mulE_reads (rd_read hm) hs hz]
  exact ⟨_, rfl⟩

/-- Each checked piece of the row maximum is defined for the lane readings. -/
theorem rmax_cond_of_reads (V : Nat → Value) (S : Nat → EReal) (sc : ℝ) (hsc : 0 < sc)
    (h467 : readEReal .f32 (V 467) = some (.ok (sc : EReal)))
    (hV : ∀ j < 16, V (w0SumReg j) = w0SumV (S (2 * j)) (S (2 * j + 1)))
    (hS : ∀ c < 32, ScoreLane (S c)) :
    rmax_cond V := by
  let lane (j : Fin 16) := rowPairRead V S hV hS j.val j.isLt
  let fold0 (n : Fin 8) := rowFoldRead V S hV hS 0 n.val (Or.inl rfl) n.isLt
  let fold16 (n : Fin 8) := rowFoldRead V S hV hS 8 n.val (Or.inr rfl) n.isLt
  have mm : Rd (rmax_v564 V) (max (w0Fold S 0 16) (w0Fold S 16 16)) :=
    w0r_max (by decide) (fold0 7).2 (fold16 7).2
  constructor
  · simp only [rmax_items0, RowMax.pairs, List.cons_append, List.nil_append, windowCond]
    exact ⟨upk_cond (hV 0 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_maxI (lane 0).1,
      c_max (by decide) (fold0 0).1 (lane 0).2,
      upk_cond (hV 1 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_max (by decide) (fold0 0).2 (lane 1).1,
      c_max (by decide) (fold0 1).1 (lane 1).2,
      upk_cond (hV 2 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_max (by decide) (fold0 1).2 (lane 2).1,
      c_max (by decide) (fold0 2).1 (lane 2).2,
      upk_cond (hV 3 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_max (by decide) (fold0 2).2 (lane 3).1,
      c_max (by decide) (fold0 3).1 (lane 3).2,
      upk_cond (hV 4 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_max (by decide) (fold0 3).2 (lane 4).1,
      c_max (by decide) (fold0 4).1 (lane 4).2,
      upk_cond (hV 5 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_max (by decide) (fold0 4).2 (lane 5).1,
      c_max (by decide) (fold0 5).1 (lane 5).2,
      upk_cond (hV 6 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_max (by decide) (fold0 5).2 (lane 6).1,
      c_max (by decide) (fold0 6).1 (lane 6).2,
      upk_cond (hV 7 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_max (by decide) (fold0 6).2 (lane 7).1,
      c_max (by decide) (fold0 7).1 (lane 7).2,
      upk_cond (hV 8 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_maxI (lane 8).1,
      c_max (by decide) (fold16 0).1 (lane 8).2,
      upk_cond (hV 9 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_max (by decide) (fold16 0).2 (lane 9).1,
      c_max (by decide) (fold16 1).1 (lane 9).2,
      upk_cond (hV 10 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_max (by decide) (fold16 1).2 (lane 10).1,
      trivial⟩
  · simp only [rmax_items1, RowMax.pairs, RowMax.tailItems, List.cons_append,
      List.nil_append, windowCond]
    exact ⟨c_max (by decide) (fold16 2).1 (lane 10).2,
      upk_cond (hV 11 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_max (by decide) (fold16 2).2 (lane 11).1,
      c_max (by decide) (fold16 3).1 (lane 11).2,
      upk_cond (hV 12 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_max (by decide) (fold16 3).2 (lane 12).1,
      c_max (by decide) (fold16 4).1 (lane 12).2,
      upk_cond (hV 13 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_max (by decide) (fold16 4).2 (lane 13).1,
      c_max (by decide) (fold16 5).1 (lane 13).2,
      upk_cond (hV 14 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_max (by decide) (fold16 5).2 (lane 14).1,
      c_max (by decide) (fold16 6).1 (lane 14).2,
      upk_cond (hV 15 (by decide)) (erealValue_bytes _) (erealValue_bytes _),
      c_max (by decide) (fold16 6).2 (lane 15).1,
      c_max (by decide) (fold16 7).1 (lane 15).2,
      c_max (by decide) (fold0 7).2 (fold16 7).2,
      c_scale (by decide) hsc mm h467,
      trivial⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # Warpgroup 0 as a data machine (the block loop's reads)

The control machine (`Control.code`) with the values the block loop reads, recorded as the
events deliver them (the words the payloads rebuild to, "reads as"):

* the block's score words: the two Tensor Memory loads `sld a k` give the 32 words of the low
  half (`%r2428`–`%r2459`, `lo`) and of the high half (`%r2460`–`%r2491`, `hi`); which load is
  which depends on the arm (`sldLo`);
* the valid-mask word (`vm`, `mw`), the sixteen peer elements (`pld k`, two per site, `pw`) and
  the peer's row maximum (`mld`, `pm`);
* the words of the current rescale chunk (`rld c`, `o`);
* at the softmax-ready arrival (`arrS`) the block's reads move to the history (`hist`, oldest
  first) and the block fields are cleared.

A step is the control step; the data never stops the machine, so it lies over the control
machine (`over`) by construction. **The data facts** (`dF`) of a state are the facts of its site
from the block's reads (`wF`, generated: `Gen/DataFacts.lean`, `Gen/w0site_gen.py`), while the
state is on the block's chain of sites (`ok`): from the first score load on, every step goes to the
site the code goes to next (`succOk`); another successor leaves the chain and has no data facts.
The chain starts at the `setmaxnreg` (`smr`): the set-up sites hold the scale word (`%r9`, the
`ld.param` at pc 146: `scX`), the loop's head (from `bar0`) also its duplicated pair (`%rd254`)
and the statistics the block starts from (`Blk.m`, `l`, `mx`; the arrival `arrL` records their
initial values, the moves at pcs 247–249). So far the chain covers the set-up, the loop head and
the sink word (`%r2422`, `Blk.sk`: `-inf` from the start-up as a control fact up to pc 156, the
scaled sink load after the `sink` event, carried by every link) and
the block's data sites from the score loads to the last peer load (the peer exchange: masked
scores, packed stores, peer sums); the later sites and the epilogue have no data facts yet. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof

noncomputable section

/-- A state: the control state, the current block's reads and the finished blocks' reads. -/
structure D where
  c : Control.D
  b : Blk := {}
  hist : List Blk := []
  ok : Bool := false

/-- The scale's bits, as the `ld.param` at pc 146 loads them into `%r9`. -/
@[expose]
def scX (L : Launch) : BitVec 64 := BitVec.ofNat 64 (leNat (scaleBits L) 0 4)

/-- The statistics' initial words (pcs 247–249): `m` is `-1e30` (`0fF149F2CA`), `l` is `0`, `mx`
is `-inf` (`0fFF800000`). -/
@[expose]
def mI : Value := w32 (BitVec.ofNat 64 4048155338)
@[expose]
def lI : Value := w32 (BitVec.ofNat 64 0)
@[expose]
def mxI : Value := w32 (BitVec.ofNat 64 4286578688)

/-- The value a load's bytes rebuild to (as the control machine reads it). -/
@[expose]
def loadVal (bs : List (Option Byte)) : Value := (rebuild 3 bs).toOption.getD (.pred false)

/-- Whether score load `k` of arm `a` writes the low half (`%r2428`–`%r2459`): the second load of
the first arm (pc 280) and the first of the second (pc 283). -/
@[expose]
def sldLo (a : Bool) (k : Fin 2) : Bool := a == (k.val == 0)

/-- The block's reads after the event `e` at control state `c`. -/
@[expose]
def record (c : Control.D) (e : Event) (b : Blk) : Blk :=
  match c.site, e.kind with
  | .sld a k, .tc (.ld _ vals _) =>
    if sldLo a k then { b with lo := vals } else { b with hi := vals }
  | .vm, .rd _ bs => { b with mw := loadVal bs }
  | .pld k, .rd _ bs =>
    if c.el = 0 then b
    else { b with pw := fun j => if j = k.val then (c.a0, loadVal bs) else b.pw j }
  | .mld, .rd _ bs => { b with pm := loadVal bs }
  | .vote, .voteMode _ _ _ r => { b with vt := r }
  | .rld _, .tc (.ld _ vals _) => { b with o := vals }
  | .arrL, _ => { b with m := mI, l := lI, mx := mxI }
  | .smr, _ => { b with sk := mxI }
  | .sink, .nc _ bs => { b with sk := SinkScale.word (loadVal bs) }
  | .eld, .rd _ bs => { b with pe := loadVal bs }
  | .old _, .tc (.ld _ vals _) => { b with o := vals }
  | _, _ => b

/-- The first site of the chain (the `setmaxnreg`). -/
@[expose]
def isStart : Site → Bool
  | .smr => true
  | _ => false

/-- Whether the step from `c` to `c'` stays on the block's chain of sites. -/
@[expose]
def succOk (c c' : Control.D) : Bool :=
  match c.site with
  | .smr => decide (c'.site ∈ [.sink, .lenA, .lenB, .bwait])
  | .sink => decide (c'.site ∈ [.lenA, .lenB, .bwait])
  | .lenA => decide (c'.site ∈ [.lenB, .bwait])
  | .lenB => decide (c'.site = .bwait)
  | .bwait => decide (c'.site = .arrL)
  | .arrL => decide (c'.site = .bar0 ∨ c'.site = .ebar0)
  | .bar0 => decide (c'.site = .wv)
  | .wv => decide (c'.site ∈ [.wv, .wq])
  | .wq => decide (c'.site ∈ [.wq, .tcfa])
  | .tcfa => decide (c'.site ∈ [.sld false 0, .sld true 0])
  | .sld a 0 => decide (c'.site = .sld a 1)
  | .sld _ _ => decide (c'.site = .sldw)
  | .sldw => decide (c'.site = .tcfb)
  | .tcfb => decide (c'.site = .vm)
  | .vm => decide (c'.site = .pst 0)
  | .pst k =>
    decide (c'.site = [.pst 1, .pst 2, .pst 3, .pst 4, .pst 5, .pst 6, .pst 7].getD k.val .bar1)
  | .bar1 => decide (c'.site = .pld 0)
  | .pld k =>
    if c.el = 0 then decide (c'.site = .pld k)
    else decide (c'.site = [.pld 1, .pld 2, .pld 3, .pld 4, .pld 5, .pld 6, .pld 7].getD k.val .mst)
  | .mst => decide (c'.site = .bar2)
  | .bar2 => decide (c'.site = .arrV)
  | .arrV => decide (c'.site = .mld)
  | .mld => decide (c'.site = .vote)
  | .vote => decide (c'.site = .ost 0)
  | .ost k =>
    if c.el + 1 < 4 then decide (c'.site = .ost k)
    else if k.val < 3 then decide (c'.site = [.ost 1, .ost 2, .ost 3].getD k.val .vote)
    else decide (c'.site ∈ [.rsf, .fpx])
  | .rsf => decide (c'.site = .rld 0)
  | .rld k => decide (c'.site = .rldw k)
  | .rldw k => decide (c'.site = .rst k)
  | .rst k => decide (c'.site = .rstw k)
  | .rstw k => decide (c'.site = [.rld 1, .rld 2, .rld 3].getD k.val .rsfb)
  | .rsfb => decide (c'.site = .fpx)
  | .fpx => decide (c'.site = .arrS)
  | .ebar0 => decide (c'.site = .est)
  | .est => decide (c'.site = .ebar1)
  | .ebar1 => decide (c'.site = .eld)
  | .eld => decide (c'.site ∈ [.lse, .wsv])
  | .lse => decide (c'.site = .wsv)
  | .wsv => decide (c'.site ∈ [.wsv, .efa])
  | .efa => decide (c'.site = .old 0)
  | .old k => decide (c'.site = .oldw k)
  | .oldw k => decide (c'.site = .ost2 k 0)
  | .ost2 k j =>
    if c.el + 1 < 4 then decide (c'.site = .ost2 k j)
    else decide (c'.site = [.ost2 k 1, .ost2 k 2, .ost2 k 3, .ost2 k 4, .ost2 k 5, .ost2 k 6,
      .ost2 k 7].getD j.val (.ofpx k))
  | .ofpx k => decide (c'.site = .obar k)
  | .obar k => decide (c'.site = .oel k ∨ c'.site ∈ [.old 1, .old 2, .old 3])
  | .oel k => decide (c'.site = .otma k ∨ c'.site ∈ [.old 1, .old 2, .old 3])
  | .otma _ => decide (c'.site ∈ [.old 1, .old 2, .old 3])
  | _ => false

/-- The data after the control step to `c'` on event `e`. -/
@[expose]
def dataNext (L : Launch) (d : D) (c' : Control.D) (e : Event) : D :=
  match d.c.site with
  | .arrS =>
    let V := lookupD (wF (scX L) .arrS d.b)
    { c := c', b := { m := V 2950, l := V 2955, mx := V 2885, sk := V 2880 },
      hist := d.hist ++ [d.b], ok := d.ok }
  | _ => { c := c', b := record d.c e d.b, hist := d.hist,
           ok := (isStart d.c.site || d.ok) && succOk d.c c' }

theorem dataNext_c (L : Launch) (d : D) (c' : Control.D) (e : Event) :
    (dataNext L d c' e).c = c' := by
  unfold dataNext
  split <;> rfl

/-- **The successor**: the control successor, with the data. -/
@[expose]
def succ (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (d : D) (e : Event) :
    Option (Option D) :=
  (Control.succ P L g w d.c e).map (Option.map fun c' => dataNext L d c' e)

/-- **The data facts** of a state: its site's facts while it is on the block's chain. -/
@[expose]
def dF (L : Launch) (d : D) : List (Nat × Value) := if d.ok then wF (scX L) d.c.site d.b else []

/-- The control and value register facts of a warpgroup-zero state. -/
@[expose, reducible]
def stateFacts (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (d : D) :
    List (Nat × Value) :=
  Control.facts P L g w d.c ++ dF L d

/-- Warpgroup zero's abstract site state includes its softmax words. -/
@[expose, reducible]
def sites (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) :
    V5.SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := { c := { site := .smr } }
  pc d := d.c.site.pc
  sub d := d.c.el
  acc d := d.c.acc
  AtD d t := t.pc = d.c.site.pc ∧ t.sub = d.c.el ∧ t.acc = d.c.acc ∧ t.fault = none ∧
    Holds t.regs (stateFacts P L g w d)
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk d := V5.Cert.SiteGuardTrue (Control.facts P L g w d.c ++ dF L d)
  guardOk_sound ha hg := V5.guardHolds_of_facts ha.2.2.2.2 hg
  inv d := d.c.el < Control.elems d.c.site
  next := succ P L g w

/-- A deferred data step preserves the successor's register facts or reaches a dead state. -/
abbrev ValueStep {P : Params} {w : BitVec 64} (L : Launch) (g : Nat) (d : D) :=
  V5.SiteMachine.Over.DataStep (sites P L g w) (fun d t => Holds t.regs (dF L d)) d

/-- The value machine adds the data registers to the control site's facts. -/
theorem siteOver (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) :
    V5.SiteMachine.Over (sites P L g w) (Control.sites P L g w) D.c
      (fun d t => Holds t.regs (dF L d)) where
  pc _ := rfl
  inv _ := Iff.rfl
  atD d t := by
    simp only [holds_append]
    tauto
  guard d gd h := by
    cases gd with
    | none => exact trivial
    | some g =>
      change (_, _) ∈ _ at h ⊢
      exact List.mem_append_left _ h
  next := by
    intro d e d' h
    change (Control.succ P L g w d.c e).map _ = _ at h
    cases hc : Control.succ P L g w d.c e with
    | none => rw [hc] at h; cases h
    | some o =>
      rw [hc] at h
      cases o with
      | none => cases h
      | some c' =>
        cases h
        change _ = some (some (dataNext L d c' e).c)
        rw [dataNext_c]
        exact hc
  stop := by
    intro d e h
    change (Control.succ P L g w d.c e).map _ = _ at h
    cases hc : Control.succ P L g w d.c e with
    | none => exact hc
    | some o => rw [hc] at h; cases h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The chain of data facts, link by link

The registers of the masked words, the scale and the statistics keep the values of the first
links along the chain (`w0c_toS<k>`: at the facts of peer load `k` they are those of the mask
chain), and the sums of peer stage `k` keep theirs to the last peer load (`w0c_up<k>`). Generated by
`Gen/w0num_chain_gen.py`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

variable {x : BitVec 64} {m l mx sk : Value} {lo hi : List Value} {mw : Value}
  {p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value} {pm : Value} {vt : Bool}

/-- The statistics and the scale. -/
@[expose]
def w0KeepSc : List Nat := [467, 3243, 2950, 2955, 2885, 2880]

theorem w0c_sc_mvm : ∀ r ∈ w0KeepSc,
    lookupD (m_vm x m l mx sk lo hi mw) r = lookupD (s_vm x m l mx sk lo hi mw) r := by
  intro r hr
  unfold m_vm
  exact lk_frame (K := w0KeepSc) (by decide)
    (by simp only [mask_facts4, List.map_cons, List.map_nil]; decide) hr


/-- The registers the peer sum `0` still reads: masked columns from `2`, the
statistics and the scale. -/
@[expose]
def w0KeepW0 : List Nat :=
  [1011, 1012, 1013, 1014, 1015, 1016, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025,
   1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041,
   1042, 1043, 467, 3243, 2950, 2955, 2885, 2880]

theorem w0c_toS0 : ∀ r ∈ w0KeepW0,
    lookupD (s_pld0 x m l mx sk lo hi mw p0) r = lookupD (m_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have hne : ∀ r ∈ w0KeepW0, r ≠ 3146 ∧ r ≠ 3148 := by decide
  have hs : ∀ r ∈ w0KeepW0, r ∈ w0KeepPld0 := by decide
  have hp : ∀ r ∈ w0KeepW0, r ∈ w0KeepP := by decide
  rw [w0c_sn_pld0 r (hne r hr).1 (hne r hr).2,
    w0c_fr_pld0 r (hs r hr),
    show lookupD (f_pst7 x m l mx sk lo hi mw) r = _ from
      w0c_fr_pst 8 (by decide) r (hp r hr)]
/-- The registers the peer sum `1` still reads: masked columns from `6`, the
statistics and the scale. -/
@[expose]
def w0KeepW1 : List Nat :=
  [1015, 1016, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1027, 1028, 1029, 1030,
   1031, 1032, 1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 467, 3243,
   2950, 2955, 2885, 2880]

theorem w0c_toS1 : ∀ r ∈ w0KeepW1,
    lookupD (s_pld1 x m l mx sk lo hi mw p0 p1) r = lookupD (m_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have hne : ∀ r ∈ w0KeepW1, r ≠ 3150 ∧ r ≠ 3152 := by decide
  have hs : ∀ r ∈ w0KeepW1, r ∈ w0KeepPld1 := by decide
  have hs' : ∀ r ∈ w0KeepW1, r ∈ w0KeepW0 := by decide
  rw [w0c_sn_pld1 r (hne r hr).1 (hne r hr).2,
    w0c_fr_pld1 r (hs r hr),
    w0c_toS0 r (hs' r hr)]
/-- The registers the peer sum `2` still reads: masked columns from `10`, the
statistics and the scale. -/
@[expose]
def w0KeepW2 : List Nat :=
  [1020, 1021, 1022, 1023, 1024, 1025, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034,
   1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 467, 3243, 2950, 2955, 2885, 2880]

theorem w0c_toS2 : ∀ r ∈ w0KeepW2,
    lookupD (s_pld2 x m l mx sk lo hi mw p0 p1 p2) r = lookupD (m_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have hne : ∀ r ∈ w0KeepW2, r ≠ 3154 ∧ r ≠ 3156 := by decide
  have hs : ∀ r ∈ w0KeepW2, r ∈ w0KeepPld2 := by decide
  have hs' : ∀ r ∈ w0KeepW2, r ∈ w0KeepW1 := by decide
  rw [w0c_sn_pld2 r (hne r hr).1 (hne r hr).2,
    w0c_fr_pld2 r (hs r hr),
    w0c_toS1 r (hs' r hr)]
/-- The registers the peer sum `3` still reads: masked columns from `14`, the
statistics and the scale. -/
@[expose]
def w0KeepW3 : List Nat :=
  [1024, 1025, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1036, 1037, 1038, 1039,
   1040, 1041, 1042, 1043, 467, 3243, 2950, 2955, 2885, 2880]

theorem w0c_toS3 : ∀ r ∈ w0KeepW3,
    lookupD (s_pld3 x m l mx sk lo hi mw p0 p1 p2 p3) r =
      lookupD (m_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have hne : ∀ r ∈ w0KeepW3, r ≠ 3158 ∧ r ≠ 3160 := by decide
  have hs : ∀ r ∈ w0KeepW3, r ∈ w0KeepPld3 := by decide
  have hs' : ∀ r ∈ w0KeepW3, r ∈ w0KeepW2 := by decide
  rw [w0c_sn_pld3 r (hne r hr).1 (hne r hr).2,
    w0c_fr_pld3 r (hs r hr),
    w0c_toS2 r (hs' r hr)]
/-- The registers the peer sum `4` still reads: masked columns from `18`, the
statistics and the scale. -/
@[expose]
def w0KeepW4 : List Nat :=
  [1029, 1030, 1031, 1032, 1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043,
   467, 3243, 2950, 2955, 2885, 2880]

theorem w0c_toS4 : ∀ r ∈ w0KeepW4,
    lookupD (s_pld4 x m l mx sk lo hi mw p0 p1 p2 p3 p4) r =
      lookupD (m_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have hne : ∀ r ∈ w0KeepW4, r ≠ 3162 ∧ r ≠ 3164 := by decide
  have hs : ∀ r ∈ w0KeepW4, r ∈ w0KeepPld4 := by decide
  have hs' : ∀ r ∈ w0KeepW4, r ∈ w0KeepW3 := by decide
  rw [w0c_sn_pld4 r (hne r hr).1 (hne r hr).2,
    w0c_fr_pld4 r (hs r hr),
    w0c_toS3 r (hs' r hr)]
/-- The registers the peer sum `5` still reads: masked columns from `22`, the
statistics and the scale. -/
@[expose]
def w0KeepW5 : List Nat :=
  [1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 467, 3243, 2950, 2955,
   2885, 2880]

theorem w0c_toS5 : ∀ r ∈ w0KeepW5,
    lookupD (s_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5) r =
      lookupD (m_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have hne : ∀ r ∈ w0KeepW5, r ≠ 3166 ∧ r ≠ 3168 := by decide
  have hs : ∀ r ∈ w0KeepW5, r ∈ w0KeepPld5 := by decide
  have hs' : ∀ r ∈ w0KeepW5, r ∈ w0KeepW4 := by decide
  rw [w0c_sn_pld5 r (hne r hr).1 (hne r hr).2,
    w0c_fr_pld5 r (hs r hr),
    w0c_toS4 r (hs' r hr)]
/-- The registers the peer sum `6` still reads: masked columns from `26`, the
statistics and the scale. -/
@[expose]
def w0KeepW6 : List Nat :=
  [1038, 1039, 1040, 1041, 1042, 1043, 467, 3243, 2950, 2955, 2885, 2880]

theorem w0c_toS6 : ∀ r ∈ w0KeepW6,
    lookupD (s_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6) r =
      lookupD (m_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have hne : ∀ r ∈ w0KeepW6, r ≠ 3170 ∧ r ≠ 3172 := by decide
  have hs : ∀ r ∈ w0KeepW6, r ∈ w0KeepPld6 := by decide
  have hs' : ∀ r ∈ w0KeepW6, r ∈ w0KeepW5 := by decide
  rw [w0c_sn_pld6 r (hne r hr).1 (hne r hr).2,
    w0c_fr_pld6 r (hs r hr),
    w0c_toS5 r (hs' r hr)]
/-- The registers the peer sum `7` still reads: masked columns from `30`, the
statistics and the scale. -/
@[expose]
def w0KeepW7 : List Nat :=
  [1042, 1043, 467, 3243, 2950, 2955, 2885, 2880]

theorem w0c_toS7 : ∀ r ∈ w0KeepW7,
    lookupD (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (m_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have hne : ∀ r ∈ w0KeepW7, r ≠ 3174 ∧ r ≠ 3176 := by decide
  have hs : ∀ r ∈ w0KeepW7, r ∈ w0KeepPld7 := by decide
  have hs' : ∀ r ∈ w0KeepW7, r ∈ w0KeepW6 := by decide
  rw [w0c_sn_pld7 r (hne r hr).1 (hne r hr).2,
    w0c_fr_pld7 r (hs r hr),
    w0c_toS6 r (hs' r hr)]
@[expose]
def w0KeepU7 : List Nat :=
  [3242, 3247, 3252, 3256, 3260, 3264, 3268, 3272, 3276, 3280, 3284, 3288, 3292, 3296,
   3300, 3304, 2880]

theorem w0c_up7 : ∀ r ∈ w0KeepU7,
    lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r :=
  fun _ _ => rfl

@[expose]
def w0KeepU6 : List Nat :=
  [3242, 3247, 3252, 3256, 3260, 3264, 3268, 3272, 3276, 3280, 3284, 3288, 3292, 3296, 2880]

theorem w0c_up6 : ∀ r ∈ w0KeepU6,
    lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (f_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6) r := by
  intro r hr
  have h1 : ∀ r ∈ w0KeepU6, r ∈ w0KeepU7 := by decide
  have h2 : ∀ r ∈ w0KeepU6, r ∈ w0KeepPld8 := by decide
  have h3 : ∀ r ∈ w0KeepU6, r ≠ 3174 ∧ r ≠ 3176 := by decide
  rw [w0c_up7 r (h1 r hr), w0c_fr_pld8 r (h2 r hr),
    w0c_sn_pld7 r (h3 r hr).1 (h3 r hr).2]

@[expose]
def w0KeepU5 : List Nat :=
  [3242, 3247, 3252, 3256, 3260, 3264, 3268, 3272, 3276, 3280, 3284, 3288, 2880]

theorem w0c_up5 : ∀ r ∈ w0KeepU5,
    lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (f_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5) r := by
  intro r hr
  have h1 : ∀ r ∈ w0KeepU5, r ∈ w0KeepU6 := by decide
  have h2 : ∀ r ∈ w0KeepU5, r ∈ w0KeepPld7 := by decide
  have h3 : ∀ r ∈ w0KeepU5, r ≠ 3170 ∧ r ≠ 3172 := by decide
  rw [w0c_up6 r (h1 r hr), w0c_fr_pld7 r (h2 r hr),
    w0c_sn_pld6 r (h3 r hr).1 (h3 r hr).2]

@[expose]
def w0KeepU4 : List Nat :=
  [3242, 3247, 3252, 3256, 3260, 3264, 3268, 3272, 3276, 3280, 2880]

theorem w0c_up4 : ∀ r ∈ w0KeepU4,
    lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (f_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4) r := by
  intro r hr
  have h1 : ∀ r ∈ w0KeepU4, r ∈ w0KeepU5 := by decide
  have h2 : ∀ r ∈ w0KeepU4, r ∈ w0KeepPld6 := by decide
  have h3 : ∀ r ∈ w0KeepU4, r ≠ 3166 ∧ r ≠ 3168 := by decide
  rw [w0c_up5 r (h1 r hr), w0c_fr_pld6 r (h2 r hr),
    w0c_sn_pld5 r (h3 r hr).1 (h3 r hr).2]

@[expose]
def w0KeepU3 : List Nat :=
  [3242, 3247, 3252, 3256, 3260, 3264, 3268, 3272, 2880]

theorem w0c_up3 : ∀ r ∈ w0KeepU3,
    lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (f_pld4 x m l mx sk lo hi mw p0 p1 p2 p3) r := by
  intro r hr
  have h1 : ∀ r ∈ w0KeepU3, r ∈ w0KeepU4 := by decide
  have h2 : ∀ r ∈ w0KeepU3, r ∈ w0KeepPld5 := by decide
  have h3 : ∀ r ∈ w0KeepU3, r ≠ 3162 ∧ r ≠ 3164 := by decide
  rw [w0c_up4 r (h1 r hr), w0c_fr_pld5 r (h2 r hr),
    w0c_sn_pld4 r (h3 r hr).1 (h3 r hr).2]

@[expose]
def w0KeepU2 : List Nat :=
  [3242, 3247, 3252, 3256, 3260, 3264, 2880]

theorem w0c_up2 : ∀ r ∈ w0KeepU2,
    lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (f_pld3 x m l mx sk lo hi mw p0 p1 p2) r := by
  intro r hr
  have h1 : ∀ r ∈ w0KeepU2, r ∈ w0KeepU3 := by decide
  have h2 : ∀ r ∈ w0KeepU2, r ∈ w0KeepPld4 := by decide
  have h3 : ∀ r ∈ w0KeepU2, r ≠ 3158 ∧ r ≠ 3160 := by decide
  rw [w0c_up3 r (h1 r hr), w0c_fr_pld4 r (h2 r hr),
    w0c_sn_pld3 r (h3 r hr).1 (h3 r hr).2]

@[expose]
def w0KeepU1 : List Nat :=
  [3242, 3247, 3252, 3256, 2880]

theorem w0c_up1 : ∀ r ∈ w0KeepU1,
    lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (f_pld2 x m l mx sk lo hi mw p0 p1) r := by
  intro r hr
  have h1 : ∀ r ∈ w0KeepU1, r ∈ w0KeepU2 := by decide
  have h2 : ∀ r ∈ w0KeepU1, r ∈ w0KeepPld3 := by decide
  have h3 : ∀ r ∈ w0KeepU1, r ≠ 3154 ∧ r ≠ 3156 := by decide
  rw [w0c_up2 r (h1 r hr), w0c_fr_pld3 r (h2 r hr),
    w0c_sn_pld2 r (h3 r hr).1 (h3 r hr).2]

@[expose]
def w0KeepU0 : List Nat :=
  [3242, 3247, 2880]

theorem w0c_up0 : ∀ r ∈ w0KeepU0,
    lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (f_pld1 x m l mx sk lo hi mw p0) r := by
  intro r hr
  have h1 : ∀ r ∈ w0KeepU0, r ∈ w0KeepU1 := by decide
  have h2 : ∀ r ∈ w0KeepU0, r ∈ w0KeepPld2 := by decide
  have h3 : ∀ r ∈ w0KeepU0, r ≠ 3150 ∧ r ≠ 3152 := by decide
  rw [w0c_up1 r (h1 r hr), w0c_fr_pld2 r (h2 r hr),
    w0c_sn_pld1 r (h3 r hr).1 (h3 r hr).2]

theorem w0c_hs0 : ∀ r ∈ [3242, 3247, 3149],
    lookupD (f_pld1 x m l mx sk lo hi mw p0) r =
      lookupD (PeerSum.outputs 0 (lookupD (s_pld0 x m l mx sk lo hi mw p0))) r := by
  intro r hr
  unfold f_pld1
  exact lk_head_mem (by
    revert hr; revert r
    simp only [PeerSum.outputRegs]
    decide)

theorem w0c_hs1 : ∀ r ∈ [3252, 3256, 3153],
    lookupD (f_pld2 x m l mx sk lo hi mw p0 p1) r =
      lookupD (PeerSum.outputs 1 (lookupD (s_pld1 x m l mx sk lo hi mw p0 p1))) r := by
  intro r hr
  unfold f_pld2
  exact lk_head_mem (by
    revert hr; revert r
    simp only [PeerSum.outputRegs]
    decide)

theorem w0c_hs2 : ∀ r ∈ [3260, 3264, 3157],
    lookupD (f_pld3 x m l mx sk lo hi mw p0 p1 p2) r =
      lookupD (PeerSum.outputs 2 (lookupD (s_pld2 x m l mx sk lo hi mw p0 p1 p2))) r := by
  intro r hr
  unfold f_pld3
  exact lk_head_mem (by
    revert hr; revert r
    simp only [PeerSum.outputRegs]
    decide)

theorem w0c_hs3 : ∀ r ∈ [3268, 3272, 3161],
    lookupD (f_pld4 x m l mx sk lo hi mw p0 p1 p2 p3) r =
      lookupD (PeerSum.outputs 3 (lookupD (s_pld3 x m l mx sk lo hi mw p0 p1 p2 p3))) r := by
  intro r hr
  unfold f_pld4
  exact lk_head_mem (by
    revert hr; revert r
    simp only [PeerSum.outputRegs]
    decide)

theorem w0c_hs4 : ∀ r ∈ [3276, 3280, 3165],
    lookupD (f_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4) r =
      lookupD (PeerSum.outputs 4 (lookupD (s_pld4 x m l mx sk lo hi mw p0 p1 p2 p3 p4))) r := by
  intro r hr
  unfold f_pld5
  exact lk_head_mem (by
    revert hr; revert r
    simp only [PeerSum.outputRegs]
    decide)

theorem w0c_hs5 : ∀ r ∈ [3284, 3288, 3169],
    lookupD (f_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5) r =
      lookupD (PeerSum.outputs 5 (lookupD (s_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5))) r := by
  intro r hr
  unfold f_pld6
  exact lk_head_mem (by
    revert hr; revert r
    simp only [PeerSum.outputRegs]
    decide)

theorem w0c_hs6 : ∀ r ∈ [3292, 3296, 3173],
    lookupD (f_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6) r =
      lookupD (PeerSum.outputs 6
        (lookupD (s_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6))) r := by
  intro r hr
  unfold f_pld7
  exact lk_head_mem (by
    revert hr; revert r
    simp only [PeerSum.outputRegs]
    decide)

theorem w0c_hs7 : ∀ r ∈ [3300, 3304],
    lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (PeerSum.outputs 7
        (lookupD (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7))) r := by
  intro r hr
  unfold f_pld8
  exact lk_head_mem (by
    revert hr; revert r
    simp only [PeerSum.outputRegs]
    decide)

theorem w0c_pk : ∀ r ∈ [1009, 1010],
    lookupD (f_pst7 x m l mx sk lo hi mw) r =
      lookupD (m_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have hp : ∀ r ∈ [1009, 1010], r ∈ w0KeepP := by decide
  exact w0c_fr_pst 8 (by decide) r (hp r hr)

theorem w0c_j0 : lookupD (s_pld0 x m l mx sk lo hi mw p0) 3145 =
    joinValue (lookupD (m_vm x m l mx sk lo hi mw) 1009)
      (lookupD (m_vm x m l mx sk lo hi mw) 1010) := by
  rw [w0c_sn_pld0 3145 (by decide) (by decide)]
  unfold f_pld0
  rw [lk_head_mem (by simp only [pk476_facts1, List.map_cons, List.map_nil]; decide)]
  rw [show ∀ U, lookupD (pk476_facts1 U) 3145 = joinValue (U 1009) (U 1010) from fun _ => rfl]
  rw [w0c_pk 1009 (by decide), w0c_pk 1010 (by decide)]

theorem w0c_j1 : lookupD (s_pld1 x m l mx sk lo hi mw p0 p1) 3149 =
    joinValue (lookupD (m_vm x m l mx sk lo hi mw) 1013)
      (lookupD (m_vm x m l mx sk lo hi mw) 1014) := by
  have h1 : ∀ r ∈ [1013, 1014], r ∈ w0KeepW0 := by decide
  rw [w0c_sn_pld1 3149 (by decide) (by decide), w0c_hs0 3149 (by decide)]
  change joinValue (lookupD (s_pld0 x m l mx sk lo hi mw p0) 1013)
    (lookupD (s_pld0 x m l mx sk lo hi mw p0) 1014) = _
  rw [w0c_toS0 1013 (h1 _ (by simp)),
    w0c_toS0 1014 (h1 _ (by simp))]

theorem w0c_j2 : lookupD (s_pld2 x m l mx sk lo hi mw p0 p1 p2) 3153 =
    joinValue (lookupD (m_vm x m l mx sk lo hi mw) 1018)
      (lookupD (m_vm x m l mx sk lo hi mw) 1019) := by
  have h1 : ∀ r ∈ [1018, 1019], r ∈ w0KeepW1 := by decide
  rw [w0c_sn_pld2 3153 (by decide) (by decide), w0c_hs1 3153 (by decide)]
  change joinValue (lookupD (s_pld1 x m l mx sk lo hi mw p0 p1) 1018)
    (lookupD (s_pld1 x m l mx sk lo hi mw p0 p1) 1019) = _
  rw [w0c_toS1 1018 (h1 _ (by simp)),
    w0c_toS1 1019 (h1 _ (by simp))]

theorem w0c_j3 : lookupD (s_pld3 x m l mx sk lo hi mw p0 p1 p2 p3) 3157 =
    joinValue (lookupD (m_vm x m l mx sk lo hi mw) 1022)
      (lookupD (m_vm x m l mx sk lo hi mw) 1023) := by
  have h1 : ∀ r ∈ [1022, 1023], r ∈ w0KeepW2 := by decide
  rw [w0c_sn_pld3 3157 (by decide) (by decide), w0c_hs2 3157 (by decide)]
  change joinValue (lookupD (s_pld2 x m l mx sk lo hi mw p0 p1 p2) 1022)
    (lookupD (s_pld2 x m l mx sk lo hi mw p0 p1 p2) 1023) = _
  rw [w0c_toS2 1022 (h1 _ (by simp)),
    w0c_toS2 1023 (h1 _ (by simp))]

theorem w0c_j4 : lookupD (s_pld4 x m l mx sk lo hi mw p0 p1 p2 p3 p4) 3161 =
    joinValue (lookupD (m_vm x m l mx sk lo hi mw) 1027)
      (lookupD (m_vm x m l mx sk lo hi mw) 1028) := by
  have h1 : ∀ r ∈ [1027, 1028], r ∈ w0KeepW3 := by decide
  rw [w0c_sn_pld4 3161 (by decide) (by decide), w0c_hs3 3161 (by decide)]
  change joinValue (lookupD (s_pld3 x m l mx sk lo hi mw p0 p1 p2 p3) 1027)
    (lookupD (s_pld3 x m l mx sk lo hi mw p0 p1 p2 p3) 1028) = _
  rw [w0c_toS3 1027 (h1 _ (by simp)),
    w0c_toS3 1028 (h1 _ (by simp))]

theorem w0c_j5 : lookupD (s_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5) 3165 =
    joinValue (lookupD (m_vm x m l mx sk lo hi mw) 1031)
      (lookupD (m_vm x m l mx sk lo hi mw) 1032) := by
  have h1 : ∀ r ∈ [1031, 1032], r ∈ w0KeepW4 := by decide
  rw [w0c_sn_pld5 3165 (by decide) (by decide), w0c_hs4 3165 (by decide)]
  change joinValue (lookupD (s_pld4 x m l mx sk lo hi mw p0 p1 p2 p3 p4) 1031)
    (lookupD (s_pld4 x m l mx sk lo hi mw p0 p1 p2 p3 p4) 1032) = _
  rw [w0c_toS4 1031 (h1 _ (by simp)),
    w0c_toS4 1032 (h1 _ (by simp))]

theorem w0c_j6 : lookupD (s_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6) 3169 =
    joinValue (lookupD (m_vm x m l mx sk lo hi mw) 1036)
      (lookupD (m_vm x m l mx sk lo hi mw) 1037) := by
  have h1 : ∀ r ∈ [1036, 1037], r ∈ w0KeepW5 := by decide
  rw [w0c_sn_pld6 3169 (by decide) (by decide), w0c_hs5 3169 (by decide)]
  change joinValue (lookupD (s_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5) 1036)
    (lookupD (s_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5) 1037) = _
  rw [w0c_toS5 1036 (h1 _ (by simp)),
    w0c_toS5 1037 (h1 _ (by simp))]

theorem w0c_j7 : lookupD (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) 3173 =
    joinValue (lookupD (m_vm x m l mx sk lo hi mw) 1040)
      (lookupD (m_vm x m l mx sk lo hi mw) 1041) := by
  have h1 : ∀ r ∈ [1040, 1041], r ∈ w0KeepW6 := by decide
  rw [w0c_sn_pld7 3173 (by decide) (by decide), w0c_hs6 3173 (by decide)]
  change joinValue (lookupD (s_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6) 1040)
    (lookupD (s_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6) 1041) = _
  rw [w0c_toS6 1040 (h1 _ (by simp)),
    w0c_toS6 1041 (h1 _ (by simp))]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The probabilities, their words and the row-sum update against the reals

`Gen.pw` (pcs 586-703): with the maximum `m'` (`%r2492`), the factor `alpha` (`%r2951`), the scale
`sc` and the sums `S c` (extended reals, `-inf` for a masked column), column `c` has the
probability `w0Prob sc m' (S c)` (the exponential of the fma, exact), the sixteen words stored by
the `ost` sites are the bf16 packs of the pairs, and the running sum is
`l * alpha + sum_c w0Prob sc m' (S c)`. Generated by `Gen/w0num_p_gen.py`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

noncomputable section

set_option linter.unusedSimpArgs false

theorem w0p_block (V : Nat → Value) (S : Nat → EReal) (sc m l al : ℝ) (hsc : 0 < sc)
    (hS : ∀ c < 32, ScoreLane (S c))
    (hV : ∀ j < 16, V (w0SumReg j) = w0SumV (S (2 * j)) (S (2 * j + 1)))
    (h3243 : pairRead (V 3243) = some (.ok ((sc : EReal), (sc : EReal))))
    (h2950 : Rd (V 2950) (m : EReal)) (h2951 : readEReal .f32 (V 2951) = some (.ok (al : EReal)))
    (h2955 : readEReal .f32 (V 2955) = some (.ok (l : EReal))) :
    (∀ t < 16, lookupD (pw_facts4 V) (1115 + 3 * t) =
        Assumptions.bf16Pair (w0Prob sc m (S (2 * t))) (w0Prob sc m (S (2 * t + 1)))) ∧
      Rd (lookupD (pw_facts4 V) 2955)
        ((l * al + ∑ i ∈ Finset.range 32, w0Prob sc m (S i) : ℝ) : EReal) := by
  have P := fun i => w0Prob sc m (S i)
  have hn : pw_v587 V = .pair (.float .f32 (-m)) (.float .f32 (-m)) := by
    have := w0p_neg h2950
    simp only [pw_v587, pw_v586]
    rw [this]; rfl
  have hc : pairRead (pw_v587 V) = some (.ok (((-m : ℝ) : EReal), ((-m : ℝ) : EReal))) := by
    rw [hn]; exact pairRead_pair (rd_float _) (rd_float _)
  have h0 : pw_v593 V = .bits 64 0 := rfl
  have f0 : pw_v588 V = .pair (erealValue .f32 (S 0 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 1 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3242 = w0SumV (S 0) (S 1) := hV 0 (by norm_num)
    have l0 := hS 0 (by norm_num)
    have l1 := hS 1 (by norm_num)
    have hp : pairRead (V 3242) = some (.ok (S 0, S 1)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a0 : pw_v590 V = .float .f32 (w0Prob sc m (S 0)) := by
    rw [pw_v590, pw_v589_0, f0, split_pair_fst]
    exact w0p_ex2 (hS 0 (by norm_num)) hsc
  have b0 : pw_v591 V = .float .f32 (w0Prob sc m (S 1)) := by
    rw [pw_v591, pw_v589_1, f0, split_pair_snd]
    exact w0p_ex2 (hS 1 (by norm_num)) hsc
  have jn0 : pw_v592 V =
      .pair (.float .f32 (w0Prob sc m (S 0))) (.float .f32 (w0Prob sc m (S 1))) := by
    rw [pw_v592, a0, b0]; rfl
  have d0 : pw_v594 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 1))
      (.float .f32 (w0Se (w0Po sc m S) 1)) := by
    have := w0p_add (r1 := 3244) (r2 := 3245) (by decide) (va := pw_v593 V) (vb := pw_v592 V)
      (a := 0) (b := 0) (by rw [h0]; exact pairRead_zero) jn0
    simp only [pw_v594]
    simpa [w0Se, w0Pe, w0Po] using this
  have f1 : pw_v596 V = .pair (erealValue .f32 (S 2 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 3 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3247 = w0SumV (S 2) (S 3) := hV 1 (by norm_num)
    have l0 := hS 2 (by norm_num)
    have l1 := hS 3 (by norm_num)
    have hp : pairRead (V 3247) = some (.ok (S 2, S 3)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a1 : pw_v598 V = .float .f32 (w0Prob sc m (S 2)) := by
    rw [pw_v598, pw_v597_0, f1, split_pair_fst]
    exact w0p_ex2 (hS 2 (by norm_num)) hsc
  have b1 : pw_v599 V = .float .f32 (w0Prob sc m (S 3)) := by
    rw [pw_v599, pw_v597_1, f1, split_pair_snd]
    exact w0p_ex2 (hS 3 (by norm_num)) hsc
  have jn1 : pw_v600 V =
      .pair (.float .f32 (w0Prob sc m (S 2))) (.float .f32 (w0Prob sc m (S 3))) := by
    rw [pw_v600, a1, b1]; rfl
  have d1 : pw_v601 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 2))
      (.float .f32 (w0Se (w0Po sc m S) 2)) := by
    exact w0p_add (by decide) (by rw [d0]; exact pairRead_pair (rd_float _) (rd_float _)) jn1
  have f2 : pw_v603 V = .pair (erealValue .f32 (S 4 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 5 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3252 = w0SumV (S 4) (S 5) := hV 2 (by norm_num)
    have l0 := hS 4 (by norm_num)
    have l1 := hS 5 (by norm_num)
    have hp : pairRead (V 3252) = some (.ok (S 4, S 5)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a2 : pw_v605 V = .float .f32 (w0Prob sc m (S 4)) := by
    rw [pw_v605, pw_v604_0, f2, split_pair_fst]
    exact w0p_ex2 (hS 4 (by norm_num)) hsc
  have b2 : pw_v606 V = .float .f32 (w0Prob sc m (S 5)) := by
    rw [pw_v606, pw_v604_1, f2, split_pair_snd]
    exact w0p_ex2 (hS 5 (by norm_num)) hsc
  have jn2 : pw_v607 V =
      .pair (.float .f32 (w0Prob sc m (S 4))) (.float .f32 (w0Prob sc m (S 5))) := by
    rw [pw_v607, a2, b2]; rfl
  have d2 : pw_v608 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 3))
      (.float .f32 (w0Se (w0Po sc m S) 3)) := by
    exact w0p_add (by decide) (by rw [d1]; exact pairRead_pair (rd_float _) (rd_float _)) jn2
  have f3 : pw_v610 V = .pair (erealValue .f32 (S 6 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 7 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3256 = w0SumV (S 6) (S 7) := hV 3 (by norm_num)
    have l0 := hS 6 (by norm_num)
    have l1 := hS 7 (by norm_num)
    have hp : pairRead (V 3256) = some (.ok (S 6, S 7)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a3 : pw_v612 V = .float .f32 (w0Prob sc m (S 6)) := by
    rw [pw_v612, pw_v611_0, f3, split_pair_fst]
    exact w0p_ex2 (hS 6 (by norm_num)) hsc
  have b3 : pw_v613 V = .float .f32 (w0Prob sc m (S 7)) := by
    rw [pw_v613, pw_v611_1, f3, split_pair_snd]
    exact w0p_ex2 (hS 7 (by norm_num)) hsc
  have jn3 : pw_v614 V =
      .pair (.float .f32 (w0Prob sc m (S 6))) (.float .f32 (w0Prob sc m (S 7))) := by
    rw [pw_v614, a3, b3]; rfl
  have d3 : pw_v615 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 4))
      (.float .f32 (w0Se (w0Po sc m S) 4)) := by
    exact w0p_add (by decide) (by rw [d2]; exact pairRead_pair (rd_float _) (rd_float _)) jn3
  have f4 : pw_v617 V = .pair (erealValue .f32 (S 8 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 9 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3260 = w0SumV (S 8) (S 9) := hV 4 (by norm_num)
    have l0 := hS 8 (by norm_num)
    have l1 := hS 9 (by norm_num)
    have hp : pairRead (V 3260) = some (.ok (S 8, S 9)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a4 : pw_v619 V = .float .f32 (w0Prob sc m (S 8)) := by
    rw [pw_v619, pw_v618_0, f4, split_pair_fst]
    exact w0p_ex2 (hS 8 (by norm_num)) hsc
  have b4 : pw_v620 V = .float .f32 (w0Prob sc m (S 9)) := by
    rw [pw_v620, pw_v618_1, f4, split_pair_snd]
    exact w0p_ex2 (hS 9 (by norm_num)) hsc
  have jn4 : pw_v621 V =
      .pair (.float .f32 (w0Prob sc m (S 8))) (.float .f32 (w0Prob sc m (S 9))) := by
    rw [pw_v621, a4, b4]; rfl
  have d4 : pw_v622 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 5))
      (.float .f32 (w0Se (w0Po sc m S) 5)) := by
    exact w0p_add (by decide) (by rw [d3]; exact pairRead_pair (rd_float _) (rd_float _)) jn4
  have f5 : pw_v624 V = .pair (erealValue .f32 (S 10 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 11 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3264 = w0SumV (S 10) (S 11) := hV 5 (by norm_num)
    have l0 := hS 10 (by norm_num)
    have l1 := hS 11 (by norm_num)
    have hp : pairRead (V 3264) = some (.ok (S 10, S 11)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a5 : pw_v626 V = .float .f32 (w0Prob sc m (S 10)) := by
    rw [pw_v626, pw_v625_0, f5, split_pair_fst]
    exact w0p_ex2 (hS 10 (by norm_num)) hsc
  have b5 : pw_v627 V = .float .f32 (w0Prob sc m (S 11)) := by
    rw [pw_v627, pw_v625_1, f5, split_pair_snd]
    exact w0p_ex2 (hS 11 (by norm_num)) hsc
  have jn5 : pw_v628 V =
      .pair (.float .f32 (w0Prob sc m (S 10))) (.float .f32 (w0Prob sc m (S 11))) := by
    rw [pw_v628, a5, b5]; rfl
  have d5 : pw_v629 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 6))
      (.float .f32 (w0Se (w0Po sc m S) 6)) := by
    exact w0p_add (by decide) (by rw [d4]; exact pairRead_pair (rd_float _) (rd_float _)) jn5
  have f6 : pw_v631 V = .pair (erealValue .f32 (S 12 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 13 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3268 = w0SumV (S 12) (S 13) := hV 6 (by norm_num)
    have l0 := hS 12 (by norm_num)
    have l1 := hS 13 (by norm_num)
    have hp : pairRead (V 3268) = some (.ok (S 12, S 13)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a6 : pw_v633 V = .float .f32 (w0Prob sc m (S 12)) := by
    rw [pw_v633, pw_v632_0, f6, split_pair_fst]
    exact w0p_ex2 (hS 12 (by norm_num)) hsc
  have b6 : pw_v634 V = .float .f32 (w0Prob sc m (S 13)) := by
    rw [pw_v634, pw_v632_1, f6, split_pair_snd]
    exact w0p_ex2 (hS 13 (by norm_num)) hsc
  have jn6 : pw_v635 V =
      .pair (.float .f32 (w0Prob sc m (S 12))) (.float .f32 (w0Prob sc m (S 13))) := by
    rw [pw_v635, a6, b6]; rfl
  have d6 : pw_v636 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 7))
      (.float .f32 (w0Se (w0Po sc m S) 7)) := by
    exact w0p_add (by decide) (by rw [d5]; exact pairRead_pair (rd_float _) (rd_float _)) jn6
  have f7 : pw_v638 V = .pair (erealValue .f32 (S 14 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 15 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3272 = w0SumV (S 14) (S 15) := hV 7 (by norm_num)
    have l0 := hS 14 (by norm_num)
    have l1 := hS 15 (by norm_num)
    have hp : pairRead (V 3272) = some (.ok (S 14, S 15)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a7 : pw_v640 V = .float .f32 (w0Prob sc m (S 14)) := by
    rw [pw_v640, pw_v639_0, f7, split_pair_fst]
    exact w0p_ex2 (hS 14 (by norm_num)) hsc
  have b7 : pw_v641 V = .float .f32 (w0Prob sc m (S 15)) := by
    rw [pw_v641, pw_v639_1, f7, split_pair_snd]
    exact w0p_ex2 (hS 15 (by norm_num)) hsc
  have jn7 : pw_v642 V =
      .pair (.float .f32 (w0Prob sc m (S 14))) (.float .f32 (w0Prob sc m (S 15))) := by
    rw [pw_v642, a7, b7]; rfl
  have d7 : pw_v643 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 8))
      (.float .f32 (w0Se (w0Po sc m S) 8)) := by
    exact w0p_add (by decide) (by rw [d6]; exact pairRead_pair (rd_float _) (rd_float _)) jn7
  have f8 : pw_v645 V = .pair (erealValue .f32 (S 16 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 17 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3276 = w0SumV (S 16) (S 17) := hV 8 (by norm_num)
    have l0 := hS 16 (by norm_num)
    have l1 := hS 17 (by norm_num)
    have hp : pairRead (V 3276) = some (.ok (S 16, S 17)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a8 : pw_v647 V = .float .f32 (w0Prob sc m (S 16)) := by
    rw [pw_v647, pw_v646_0, f8, split_pair_fst]
    exact w0p_ex2 (hS 16 (by norm_num)) hsc
  have b8 : pw_v648 V = .float .f32 (w0Prob sc m (S 17)) := by
    rw [pw_v648, pw_v646_1, f8, split_pair_snd]
    exact w0p_ex2 (hS 17 (by norm_num)) hsc
  have jn8 : pw_v649 V =
      .pair (.float .f32 (w0Prob sc m (S 16))) (.float .f32 (w0Prob sc m (S 17))) := by
    rw [pw_v649, a8, b8]; rfl
  have d8 : pw_v650 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 9))
      (.float .f32 (w0Se (w0Po sc m S) 9)) := by
    exact w0p_add (by decide) (by rw [d7]; exact pairRead_pair (rd_float _) (rd_float _)) jn8
  have f9 : pw_v652 V = .pair (erealValue .f32 (S 18 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 19 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3280 = w0SumV (S 18) (S 19) := hV 9 (by norm_num)
    have l0 := hS 18 (by norm_num)
    have l1 := hS 19 (by norm_num)
    have hp : pairRead (V 3280) = some (.ok (S 18, S 19)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a9 : pw_v654 V = .float .f32 (w0Prob sc m (S 18)) := by
    rw [pw_v654, pw_v653_0, f9, split_pair_fst]
    exact w0p_ex2 (hS 18 (by norm_num)) hsc
  have b9 : pw_v655 V = .float .f32 (w0Prob sc m (S 19)) := by
    rw [pw_v655, pw_v653_1, f9, split_pair_snd]
    exact w0p_ex2 (hS 19 (by norm_num)) hsc
  have jn9 : pw_v656 V =
      .pair (.float .f32 (w0Prob sc m (S 18))) (.float .f32 (w0Prob sc m (S 19))) := by
    rw [pw_v656, a9, b9]; rfl
  have d9 : pw_v657 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 10))
      (.float .f32 (w0Se (w0Po sc m S) 10)) := by
    exact w0p_add (by decide) (by rw [d8]; exact pairRead_pair (rd_float _) (rd_float _)) jn9
  have f10 : pw_v659 V = .pair (erealValue .f32 (S 20 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 21 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3284 = w0SumV (S 20) (S 21) := hV 10 (by norm_num)
    have l0 := hS 20 (by norm_num)
    have l1 := hS 21 (by norm_num)
    have hp : pairRead (V 3284) = some (.ok (S 20, S 21)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a10 : pw_v661 V = .float .f32 (w0Prob sc m (S 20)) := by
    rw [pw_v661, pw_v660_0, f10, split_pair_fst]
    exact w0p_ex2 (hS 20 (by norm_num)) hsc
  have b10 : pw_v662 V = .float .f32 (w0Prob sc m (S 21)) := by
    rw [pw_v662, pw_v660_1, f10, split_pair_snd]
    exact w0p_ex2 (hS 21 (by norm_num)) hsc
  have jn10 : pw_v663 V =
      .pair (.float .f32 (w0Prob sc m (S 20))) (.float .f32 (w0Prob sc m (S 21))) := by
    rw [pw_v663, a10, b10]; rfl
  have d10 : pw_v664 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 11))
      (.float .f32 (w0Se (w0Po sc m S) 11)) := by
    exact w0p_add (by decide) (by rw [d9]; exact pairRead_pair (rd_float _) (rd_float _)) jn10
  have f11 : pw_v666 V = .pair (erealValue .f32 (S 22 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 23 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3288 = w0SumV (S 22) (S 23) := hV 11 (by norm_num)
    have l0 := hS 22 (by norm_num)
    have l1 := hS 23 (by norm_num)
    have hp : pairRead (V 3288) = some (.ok (S 22, S 23)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a11 : pw_v668 V = .float .f32 (w0Prob sc m (S 22)) := by
    rw [pw_v668, pw_v667_0, f11, split_pair_fst]
    exact w0p_ex2 (hS 22 (by norm_num)) hsc
  have b11 : pw_v669 V = .float .f32 (w0Prob sc m (S 23)) := by
    rw [pw_v669, pw_v667_1, f11, split_pair_snd]
    exact w0p_ex2 (hS 23 (by norm_num)) hsc
  have jn11 : pw_v670 V =
      .pair (.float .f32 (w0Prob sc m (S 22))) (.float .f32 (w0Prob sc m (S 23))) := by
    rw [pw_v670, a11, b11]; rfl
  have d11 : pw_v671 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 12))
      (.float .f32 (w0Se (w0Po sc m S) 12)) := by
    exact w0p_add (by decide) (by rw [d10]; exact pairRead_pair (rd_float _) (rd_float _)) jn11
  have f12 : pw_v673 V = .pair (erealValue .f32 (S 24 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 25 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3292 = w0SumV (S 24) (S 25) := hV 12 (by norm_num)
    have l0 := hS 24 (by norm_num)
    have l1 := hS 25 (by norm_num)
    have hp : pairRead (V 3292) = some (.ok (S 24, S 25)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a12 : pw_v675 V = .float .f32 (w0Prob sc m (S 24)) := by
    rw [pw_v675, pw_v674_0, f12, split_pair_fst]
    exact w0p_ex2 (hS 24 (by norm_num)) hsc
  have b12 : pw_v676 V = .float .f32 (w0Prob sc m (S 25)) := by
    rw [pw_v676, pw_v674_1, f12, split_pair_snd]
    exact w0p_ex2 (hS 25 (by norm_num)) hsc
  have jn12 : pw_v677 V =
      .pair (.float .f32 (w0Prob sc m (S 24))) (.float .f32 (w0Prob sc m (S 25))) := by
    rw [pw_v677, a12, b12]; rfl
  have d12 : pw_v678 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 13))
      (.float .f32 (w0Se (w0Po sc m S) 13)) := by
    exact w0p_add (by decide) (by rw [d11]; exact pairRead_pair (rd_float _) (rd_float _)) jn12
  have f13 : pw_v680 V = .pair (erealValue .f32 (S 26 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 27 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3296 = w0SumV (S 26) (S 27) := hV 13 (by norm_num)
    have l0 := hS 26 (by norm_num)
    have l1 := hS 27 (by norm_num)
    have hp : pairRead (V 3296) = some (.ok (S 26, S 27)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a13 : pw_v682 V = .float .f32 (w0Prob sc m (S 26)) := by
    rw [pw_v682, pw_v681_0, f13, split_pair_fst]
    exact w0p_ex2 (hS 26 (by norm_num)) hsc
  have b13 : pw_v683 V = .float .f32 (w0Prob sc m (S 27)) := by
    rw [pw_v683, pw_v681_1, f13, split_pair_snd]
    exact w0p_ex2 (hS 27 (by norm_num)) hsc
  have jn13 : pw_v684 V =
      .pair (.float .f32 (w0Prob sc m (S 26))) (.float .f32 (w0Prob sc m (S 27))) := by
    rw [pw_v684, a13, b13]; rfl
  have d13 : pw_v685 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 14))
      (.float .f32 (w0Se (w0Po sc m S) 14)) := by
    exact w0p_add (by decide) (by rw [d12]; exact pairRead_pair (rd_float _) (rd_float _)) jn13
  have f14 : pw_v687 V = .pair (erealValue .f32 (S 28 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 29 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3300 = w0SumV (S 28) (S 29) := hV 14 (by norm_num)
    have l0 := hS 28 (by norm_num)
    have l1 := hS 29 (by norm_num)
    have hp : pairRead (V 3300) = some (.ok (S 28, S 29)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a14 : pw_v689 V = .float .f32 (w0Prob sc m (S 28)) := by
    rw [pw_v689, pw_v688_0, f14, split_pair_fst]
    exact w0p_ex2 (hS 28 (by norm_num)) hsc
  have b14 : pw_v690 V = .float .f32 (w0Prob sc m (S 29)) := by
    rw [pw_v690, pw_v688_1, f14, split_pair_snd]
    exact w0p_ex2 (hS 29 (by norm_num)) hsc
  have jn14 : pw_v691 V =
      .pair (.float .f32 (w0Prob sc m (S 28))) (.float .f32 (w0Prob sc m (S 29))) := by
    rw [pw_v691, a14, b14]; rfl
  have d14 : pw_v692 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 15))
      (.float .f32 (w0Se (w0Po sc m S) 15)) := by
    exact w0p_add (by decide) (by rw [d13]; exact pairRead_pair (rd_float _) (rd_float _)) jn14
  have f15 : pw_v694 V = .pair (erealValue .f32 (S 30 * (sc : EReal) + ((-m : ℝ) : EReal)))
      (erealValue .f32 (S 31 * (sc : EReal) + ((-m : ℝ) : EReal))) := by
    have e : V 3304 = w0SumV (S 30) (S 31) := hV 15 (by norm_num)
    have l0 := hS 30 (by norm_num)
    have l1 := hS 31 (by norm_num)
    have hp : pairRead (V 3304) = some (.ok (S 30, S 31)) := by
      rw [e]; exact pairRead_pair (rd_erealValue l0) (rd_erealValue l1)
    exact w0p_fma hsc hp l0 l1 h3243 hc
  have a15 : pw_v696 V = .float .f32 (w0Prob sc m (S 30)) := by
    rw [pw_v696, pw_v695_0, f15, split_pair_fst]
    exact w0p_ex2 (hS 30 (by norm_num)) hsc
  have b15 : pw_v697 V = .float .f32 (w0Prob sc m (S 31)) := by
    rw [pw_v697, pw_v695_1, f15, split_pair_snd]
    exact w0p_ex2 (hS 31 (by norm_num)) hsc
  have jn15 : pw_v698 V =
      .pair (.float .f32 (w0Prob sc m (S 30))) (.float .f32 (w0Prob sc m (S 31))) := by
    rw [pw_v698, a15, b15]; rfl
  have d15 : pw_v699 V = .pair (.float .f32 (w0Se (w0Pe sc m S) 16))
      (.float .f32 (w0Se (w0Po sc m S) 16)) := by
    exact w0p_add (by decide) (by rw [d14]; exact pairRead_pair (rd_float _) (rd_float _)) jn15
  have s16 := d15
  have v702 : pw_v702 V = .float .f32 (w0Se (w0Pe sc m S) 16 +
      w0Se (w0Po sc m S) 16) := by
    have h0 : pw_v700_0 V = .float .f32 (w0Se (w0Pe sc m S) 16) := by
      rw [pw_v700_0, s16, split_pair_fst]
    have h1 : pw_v700_1 V = .float .f32 (w0Se (w0Po sc m S) 16) := by
      rw [pw_v700_1, s16, split_pair_snd]
    simp only [pw_v702, h0, h1]
    rw [addE_reads (readEReal_float _) (readEReal_float _) (V5.Step.addEReal_coe _ _),
      erealValue_f32]
    rfl
  have v703 : Rd (pw_v703 V) ((l * al + (w0Se (w0Pe sc m S) 16 +
      w0Se (w0Po sc m S) 16) : ℝ) : EReal) := by
    have e : fF (floatE (fmaI .rn true)) [.reg 2955, .reg 2951, .reg 1198]
        [V 2955, V 2951, pw_v702 V] = floatE (fmaI .rn true) [V 2955, V 2951, pw_v702 V] := by
      simp [fF, fOpnd, lk, regsOf, regOf, List.lookup]
    simp only [pw_v703, e]
    rw [fmaE_reads h2955 h2951 (by rw [v702]; exact readEReal_float _)
      (by rw [V5.Step.mulEReal_coe]; exact V5.Step.addEReal_coe _ _), erealValue_f32]
    exact rd_float _
  refine ⟨?_, ?_⟩
  · intro t ht
    match t, ht with
    | 0, _ =>
      change pw_v595 V = _
      rw [pw_v595, a0, b0]
      exact w0p_bf
    | 1, _ =>
      change pw_v602 V = _
      rw [pw_v602, a1, b1]
      exact w0p_bf
    | 2, _ =>
      change pw_v609 V = _
      rw [pw_v609, a2, b2]
      exact w0p_bf
    | 3, _ =>
      change pw_v616 V = _
      rw [pw_v616, a3, b3]
      exact w0p_bf
    | 4, _ =>
      change pw_v623 V = _
      rw [pw_v623, a4, b4]
      exact w0p_bf
    | 5, _ =>
      change pw_v630 V = _
      rw [pw_v630, a5, b5]
      exact w0p_bf
    | 6, _ =>
      change pw_v637 V = _
      rw [pw_v637, a6, b6]
      exact w0p_bf
    | 7, _ =>
      change pw_v644 V = _
      rw [pw_v644, a7, b7]
      exact w0p_bf
    | 8, _ =>
      change pw_v651 V = _
      rw [pw_v651, a8, b8]
      exact w0p_bf
    | 9, _ =>
      change pw_v658 V = _
      rw [pw_v658, a9, b9]
      exact w0p_bf
    | 10, _ =>
      change pw_v665 V = _
      rw [pw_v665, a10, b10]
      exact w0p_bf
    | 11, _ =>
      change pw_v672 V = _
      rw [pw_v672, a11, b11]
      exact w0p_bf
    | 12, _ =>
      change pw_v679 V = _
      rw [pw_v679, a12, b12]
      exact w0p_bf
    | 13, _ =>
      change pw_v686 V = _
      rw [pw_v686, a13, b13]
      exact w0p_bf
    | 14, _ =>
      change pw_v693 V = _
      rw [pw_v693, a14, b14]
      exact w0p_bf
    | 15, _ =>
      change pw_v701 V = _
      rw [pw_v701, a15, b15]
      exact w0p_bf
    | _ + 16, h => exact absurd h (by omega)
  · rw [w0Se_sum32] at v703
    exact v703
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The kinds of data steps of warpgroup 0

Each data step of `Data.sites` is one of these generic lemmas, applied to the site's `LocalReach`
(`Gen/DataSites.lean`, generated) in `Gen/DataSteps.lean`:

* `ds_off`: a site off the block's chain (every successor has no data facts);
* `ds_ld1`: a one-register shared load (the valid-mask word);
* `ds_ld2`: a two-element shared load (the peer elements): before the second element the
  successor is the same site with the same facts;
* `ds_st`: a one-source store (the packed peer stores);
* `ds_vote`: the rescale vote (`vote.any`), whose result is recorded (`Blk.vt`);
* `ds_stE`: a store of several elements (the P stores);
* `ds_nx`: an event that continues at the next instruction (`tcgen05.wait::ld`,
  `tcgen05.fence::before_thread_sync`, `bar.sync`).

A step to the site the chain expects (`succOk`) gives the next site's facts from the site's facts
and the values the event delivered (`dF_next_on`); any other step leaves the chain (`dF_next_off`).
At the first site of the chain (`isStart`) the facts before the event are empty. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- A followed step is a control step and the data after it. -/
theorem next_ctl {d d' : D} {e : Event} (h : (sites P L g w).next d e = some (some d')) :
    ∃ c', Control.succ P L g w d.c e = some (some c') ∧ d' = dataNext L d c' e := by
  change (Control.succ P L g w d.c e).map _ = _ at h
  cases hc : Control.succ P L g w d.c e with
  | none => rw [hc] at h; cases h
  | some o =>
    rw [hc] at h
    cases o with
    | none => cases h
    | some c' => cases h; exact ⟨c', rfl, rfl⟩

theorem dataNext_eq {d : D} {c' : Control.D} {e : Event} (hna : d.c.site ≠ .arrS) :
    dataNext L d c' e =
      { c := c', b := record d.c e d.b, hist := d.hist,
        ok := (isStart d.c.site || d.ok) && succOk d.c c' } := by
  unfold dataNext
  split
  · exact absurd ‹_› hna
  · rfl

/-- A step off the chain: no data facts. -/
theorem dF_next_off {d : D} {c' : Control.D} {e : Event} (hna : d.c.site ≠ .arrS)
    (h : ((isStart d.c.site || d.ok) && succOk d.c c') = false) :
    dF L (dataNext L d c' e) = [] := by
  rw [dataNext_eq hna]; unfold dF; dsimp only; rw [h]; rfl

/-- A step on the chain: the next site's facts. -/
theorem dF_next_on {d : D} {c' : Control.D} {e : Event} {s' : Site} (hna : d.c.site ≠ .arrS)
    (h1 : (isStart d.c.site || d.ok) = true) (hsucc : succOk d.c c' = true → wcls c'.site = wcls s')
    (R : Nat → Option Value) (h : Holds R (wF (scX L) s' (record d.c e d.b))) :
    Holds R (dF L (dataNext L d c' e)) := by
  rw [dataNext_eq hna]; unfold dF; dsimp only
  cases hc : succOk d.c c' with
  | false => simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; trivial
  | true => rw [h1]; show Holds R (wFc (scX L) (wcls c'.site) _); rw [hsucc hc]; exact h

/-- A step before the last element of a vector access keeps the site's facts. -/
theorem dF_mid_keep {d : D} {c' : Control.D} {e : Event} {s : Site} (hna : d.c.site ≠ .arrS)
    (hs : d.c.site = s) (hst : isStart s = false)
    (hsame : succOk d.c c' = true → wcls c'.site = wcls s) (hb : record d.c e d.b = d.b)
    (R : Nat → Option Value) (hR : Holds R (dF L d)) : Holds R (dF L (dataNext L d c' e)) := by
  cases hok : d.ok with
  | false => rw [dF_next_off hna (by rw [hs, hst, hok]; rfl)]; trivial
  | true =>
    refine dF_next_on (s' := s) hna (by rw [hok, Bool.or_true]) hsame R ?_
    rw [hb]; unfold dF at hR; rw [hok, hs] at hR; exact hR

/-- Restate the loaded destination facts using the role's register lookup. -/
theorem holds_zip_lookupD {R : Nat → Option Value} {ds : List Nat} {vs : List Value}
    (h : Holds R (ds.zip vs)) (hl : vs.length = ds.length) :
    Holds R (factsFrom ds (lookupD (ds.zip vs))) := by
  refine holds_lookupD h ?_
  rw [List.map_fst_zip (by omega)]
  simp

/-- **A site off the chain**: every successor has no data facts. -/
theorem ds_off {d : D} (hna : d.c.site ≠ .arrS) (h : ∀ c', succOk d.c c' = false) :
    ValueStep (P := P) (w := w) L g d := by
  intro t e u d' ins _ _ _ _ hn
  obtain ⟨c', -, rfl⟩ := next_ctl hn
  refine .inl fun u _ _ => ?_
  change Holds u.regs (dF L (dataNext L d c' e))
  rw [dF_next_off hna (by rw [h c']; simp)]
  trivial

/-- The successor's facts at a stopping state, from a `LocalReach` of the next site's facts. -/
theorem fin_reach {d : D} {c' : Control.D} {e : Event} {s' : Site} {p : Nat}
    {F : List (Nat × Value)} {u : TState} (hna : d.c.site ≠ .arrS)
    (hsucc : succOk d.c c' = true → wcls c'.site = wcls s')
    (hu : (isStart d.c.site || d.ok) = true → At u p F)
    (hR : (isStart d.c.site || d.ok) = true → succOk d.c c' = true →
      LocalReach kernel Assumptions.all L g p F (wF (scX L) s' (record d.c e d.b))) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      V5.Core.Stops kernel Assumptions.all L g t' → Holds t'.regs (dF L (dataNext L d c' e))) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  cases h12 : (isStart d.c.site || d.ok) && succOk d.c c' with
  | false =>
    refine .inl fun _ _ _ => ?_
    rw [dF_next_off hna h12]; trivial
  | true =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
    exact (hR h1 h2 u (hu h1)).imp_left fun h t' hr hs => dF_next_on hna h1 hsucc _ (h t' hr hs)

/-- The site's facts at a concrete state of it on the chain. -/
theorem at_site {d : D} {s : Site} {t : TState} (hs : d.c.site = s)
    (hat : (sites P L g w).AtD d t) (hel : d.c.el = 0) (h1 : (isStart s || d.ok) = true)
    (hst : isStart s = true → wF (scX L) s d.b = []) : At t s.pc (wF (scX L) s d.b) := by
  obtain ⟨hp, hsb, ha, hf, hF⟩ := hat
  refine ⟨hp.trans (by show d.c.site.pc = _; rw [hs]), hsb.trans hel,
    ha.trans (by simp [Control.D.acc, hel]), hf, ?_⟩
  have hd := ((holds_append _ _ _).mp hF).2
  cases hok : d.ok with
  | true => unfold dF at hd; rw [hok, hs] at hd; exact hd
  | false => rw [hok, Bool.or_false] at h1; rw [hst h1]; trivial

theorem el0 {d : D} {s : Site} (hs : d.c.site = s) (hi : (sites P L g w).inv d)
    (he : Control.elems s = 1) : d.c.el = 0 := by
  have : d.c.el < Control.elems d.c.site := hi
  rw [hs, he] at this; omega

theorem pc_eq {d : D} {s : Site} (hs : d.c.site = s) : (sites P L g w).pc d = s.pc := by
  show d.c.site.pc = _; rw [hs]

theorem loadVal_ok {bs : List (Option Byte)} {v : Value} (h : rebuild 3 bs = .ok v) :
    loadVal bs = v := by
  simp [loadVal, h, Except.toOption]

/-- The state after the last element of a load into `ds`. -/
theorem at_load {t : TState} {p : Nat} {F : List (Nat × Value)} {ds : List Nat}
    {acc : List Value} {v : Value} (ht : At { t with sub := 0, acc := [] } p F)
    (hnd : ds.Nodup) (hoff : ∀ q ∈ F, q.1 ∉ ds) :
    At { setRegs t ds (acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] } (p + 1)
      (F ++ ds.zip (acc ++ [v])) := by
  obtain ⟨hp, -, -, hf, hF⟩ := ht
  obtain ⟨-, -, -, hskF⟩ := setRegsPreservesControl t ds (acc ++ [v])
  exact ⟨by simp only at hp ⊢; omega, rfl, rfl, hskF.trans hf, (holds_append _ _ _).mpr
    ⟨holds_setRegs_off hF hoff, holds_setRegs_zip t ds _ hnd⟩⟩

/-- The sites of the block's chain (the sources of its steps). -/
@[expose]
def onChain : Site → Bool
  | .smr | .sink | .lenA | .lenB | .bwait | .arrL | .bar0 | .wv | .wq | .tcfa => true
  | .sld _ _ | .sldw | .tcfb | .vm | .pst _ | .bar1 | .pld _ | .mst | .bar2 | .arrV | .mld => true
  | .vote | .ost _ | .rsf | .rld _ | .rldw _ | .rst _ | .rstw _ | .rsfb | .fpx | .arrS => true
  | .ebar0 | .est | .ebar1 | .eld | .lse | .wsv | .efa => true
  | .old _ | .oldw _ | .ost2 _ _ | .ofpx _ | .obar _ | .oel _ | .otma _ => true
  | _ => false

theorem succOk_off {c c' : Control.D} (h : onChain c.site = false) : succOk c c' = false := by
  unfold succOk; split <;> simp_all [onChain]

/-- A successor in a list of sites of one class has the class's facts. -/
theorem cls_mem {s s' : Site} {l : List Site} (h : decide (s ∈ l) = true)
    (hl : l.all (fun x => decide (wcls x = wcls s')) = true) : wcls s = wcls s' :=
  of_decide_eq_true (List.all_eq_true.mp hl s (of_decide_eq_true h))

/-- Facts on registers other than `r`, by their keys. -/
theorem hne_of {F : List (Nat × Value)} {r : Nat}
    (h : (F.map Prod.fst).all (fun k => k != r) = true) : ∀ q ∈ F, q.1 ≠ r := by
  intro q hq hd
  have := List.all_eq_true.mp h q.1 (List.mem_map_of_mem hq)
  simp_all

/-- Facts on registers outside `ds`, by their keys. -/
theorem hoff_of {F : List (Nat × Value)} {ds : List Nat}
    (h : (F.map Prod.fst).all (fun k => !ds.contains k) = true) : ∀ q ∈ F, q.1 ∉ ds := by
  intro q hq hd
  have := List.all_eq_true.mp h q.1 (List.mem_map_of_mem hq)
  simp_all

/-- **A one-register load.** -/
theorem ds_ld1 {d : D} {s s' : Site} {a : MemAccess} {r : Nat} (hs : d.c.site = s)
    (hna : s ≠ .arrS) (hc : kernel.code[s.pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .load)
    (hnc : a.nc = false) (hx : a.ext = .same) (hl : (Op.mem a).isLocal = false)
    (hr : a.regs = [r]) (he : Control.elems s = 1)
    (hsucc : ∀ c', succOk d.c c' = true → wcls c'.site = wcls s')
    (hst : isStart s = true → wF (scX L) s d.b = []) (hoff : ∀ q ∈ wF (scX L) s d.b, q.1 ∉ [r])
    (hR : ∀ x bs, LocalReach kernel Assumptions.all L g (s.pc + 1)
      (wF (scX L) s d.b ++ [r].zip [loadVal bs])
      (wF (scX L) s' (record d.c ⟨s.pc, .rd x bs⟩ d.b))) :
    ValueStep (P := P) (w := w) L g d := by
  refine dataVectorSite (C := sites P L g w) (dF := dF L)
    (Q := fun v d' => ∃ x bs c', loadVal bs = v ∧
      d' = dataNext L d c' ⟨s.pc, .rd x bs⟩)
    (fun h => ⟨h.2.1, h.2.2.2.2⟩) (by rw [pc_eq hs]; exact hc) hk hnc hx hl ?_ ?_ ?_
  · intro hm; rw [hr] at hm; simp at hm
  · intro _ x bs d' v hn hv
    obtain ⟨c', -, rfl⟩ := next_ctl hn
    exact ⟨x, bs, c', loadVal_ok hv, by rw [pc_eq hs]⟩
  · intro hi v d' t ⟨x, bs, c', hv, hd⟩ hat
    subst hd hv
    have h0 := el0 hs hi he
    have hacc : t.acc = [] := hat.2.2.1.trans (by simp [Control.D.acc, h0])
    rw [hacc]
    refine fin_reach (hs ▸ hna) (hsucc c') (fun h1 => ?_) (fun _ _ => hR x bs)
    rw [hr]
    obtain ⟨hp, -, -, hf, hF⟩ := at_site hs hat h0 (hs ▸ h1) hst
    exact at_load (acc := []) ⟨hp, rfl, rfl, hf, hF⟩ (List.nodup_singleton r) hoff

/-- At the second element of a pair load the first element is read. -/
theorem pld_last {d : D} {k : Fin 8} {t : TState} {x : Acc} {bs : List (Option Byte)}
    (hs : d.c.site = .pld k) (hne0 : d.c.el ≠ 0) (hi : (sites P L g w).inv d)
    (hat : (sites P L g w).AtD d t) :
    d.c.el = 1 ∧ t.acc = [d.c.a0] ∧ record d.c ⟨(Site.pld k).pc, .rd x bs⟩ d.b =
      { d.b with pw := fun j => if j = k.val then (d.c.a0, loadVal bs) else d.b.pw j } := by
  have hel : d.c.el = 1 := by
    have h2 : d.c.el < Control.elems d.c.site := hi
    rw [hs] at h2
    change d.c.el < 2 at h2
    omega
  refine ⟨hel, hat.2.2.1.trans (by simp [Control.D.acc, hel, hs]), ?_⟩
  unfold record; rw [hs]; simp [hel]

/-- The facts after the second element of a pair load into `r0 r1`. -/
theorem pld_last_at {d : D} {k : Fin 8} {t : TState} {r0 r1 : Nat} {v : Value}
    (hs : d.c.site = .pld k) (hat : (sites P L g w).AtD d t)
    (hok : d.ok = true) (hne : r0 ≠ r1) (hoff : ∀ q ∈ wF (scX L) (.pld k) d.b, q.1 ∉ [r0, r1]) :
    At { setRegs t [r0, r1] ([d.c.a0] ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] }
      ((Site.pld k).pc + 1) (wF (scX L) (.pld k) d.b ++ [r0, r1].zip ([d.c.a0] ++ [v])) := by
  obtain ⟨hp, -, -, hf, hF⟩ := hat
  have hd := ((holds_append _ _ _).mp hF).2
  unfold dF at hd; rw [hok, hs] at hd
  exact at_load (acc := [d.c.a0]) ⟨by rw [hp, hs], rfl, rfl, hf, hd⟩ (by simp [hne]) hoff

/-- A step before the second element of a pair load keeps the facts. -/
theorem pld_mid {d : D} {k : Fin 8} {e : Event} {c' : Control.D} (hs : d.c.site = .pld k)
    (hm : d.c.el + 1 < 2) (R : Nat → Option Value) (hR : Holds R (stateFacts P L g w d)) :
    Holds R (dF L (dataNext L d c' e)) := by
  have hna : d.c.site ≠ .arrS := by rw [hs]; nofun
  have hst : isStart d.c.site = false := by rw [hs]; rfl
  have hel : d.c.el = 0 := by omega
  have hb : record d.c e d.b = d.b := by
    unfold record; rw [hs]; split <;> simp_all
  exact dF_mid_keep hna hs (by rw [← hs]; exact hst) (fun h => congrArg wcls
    (by simpa [succOk, hs, hel] using h)) hb R ((holds_append _ _ _).mp hR).2

/-- **A two-element load** (`elems = 2`): the first element keeps the site and its facts. -/
theorem ds_ld2 {d : D} {k : Fin 8} {s' : Site} {a : MemAccess} {r0 r1 : Nat}
    (hs : d.c.site = .pld k) (hc : kernel.code[(Site.pld k).pc]? = some ⟨none, .mem a⟩)
    (hk : a.kind = .load) (hnc : a.nc = false) (hx : a.ext = .same)
    (hl : (Op.mem a).isLocal = false) (hr : a.regs = [r0, r1]) (hne : r0 ≠ r1)
    (hsucc : ∀ c', d.c.el ≠ 0 → succOk d.c c' = true → wcls c'.site = wcls s')
    (hoff : ∀ q ∈ wF (scX L) (.pld k) d.b, q.1 ∉ [r0, r1])
    (hR : ∀ bs, d.ok = true → LocalReach kernel Assumptions.all L g ((Site.pld k).pc + 1)
      (wF (scX L) (.pld k) d.b ++ [r0, r1].zip ([d.c.a0] ++ [loadVal bs]))
      (wF (scX L) s'
        { d.b with pw := fun j => if j = k.val then (d.c.a0, loadVal bs) else d.b.pw j })) :
    ValueStep (P := P) (w := w) L g d := by
  refine dataVectorSite (C := sites P L g w) (dF := dF L) (d := d) (a := a)
    (Q := fun v d' => d.c.el ≠ 0 ∧
      ∃ x bs c', loadVal bs = v ∧ d' = dataNext L d c' ⟨(Site.pld k).pc, .rd x bs⟩)
    (fun h => ⟨h.2.1, h.2.2.2.2⟩) (by rw [pc_eq hs]; exact hc) hk hnc hx hl ?_ ?_ ?_
  all_goals have hna : d.c.site ≠ .arrS := by rw [hs]; nofun
  all_goals have hst : isStart d.c.site = false := by rw [hs]; rfl
  · intro hm e d' hn R hR'
    obtain ⟨c', -, rfl⟩ := next_ctl hn
    exact pld_mid hs (by rw [hr] at hm; exact hm) R hR'
  · intro hm x bs d' v hn hv
    obtain ⟨c', -, rfl⟩ := next_ctl hn
    have : ¬ d.c.el + 1 < 2 := by rw [hr] at hm; exact hm
    exact ⟨by omega, x, bs, c', loadVal_ok hv, by rw [pc_eq hs]⟩
  · intro hi v d' t ⟨hne0, x, bs, c', hv, hd⟩ hat
    subst hd hv
    obtain ⟨hel, hacc, hrec⟩ := pld_last (x := x) (bs := bs) hs hne0 hi hat
    rw [hacc]
    refine fin_reach hna (hsucc c' (by omega)) (fun h1 => ?_) (fun h1 _ => hrec ▸ hR bs ?_)
    · have hok : d.ok = true := by rw [hst, Bool.false_or] at h1; exact h1
      rw [hr]; exact pld_last_at hs hat hok hne hoff
    · rw [hst, Bool.false_or] at h1; exact h1

/-- **A one-source store.** -/
theorem ds_st {d : D} {s s' : Site} {a : MemAccess} (hs : d.c.site = s) (hna : s ≠ .arrS)
    (hc : kernel.code[s.pc]? = some ⟨none, .mem a⟩) (hk : a.kind = .store)
    (h1s : a.srcs.length = 1) (he : Control.elems s = 1)
    (hsucc : ∀ c', succOk d.c c' = true → wcls c'.site = wcls s')
    (hst : isStart s = true → wF (scX L) s d.b = [])
    (hR : ∀ e, LocalReach kernel Assumptions.all L g (s.pc + 1) (wF (scX L) s d.b)
      (wF (scX L) s' (record d.c e d.b))) :
    ValueStep (P := P) (w := w) L g d := by
  refine storeDataSite (C := sites P L g w) (DataAt := fun d t => Holds t.regs (dF L d))
    (by rw [pc_eq hs]; exact hc) hk h1s ?_
  intro hi e d' t hn hat
  obtain ⟨c', -, rfl⟩ := next_ctl hn
  refine fin_reach (hs ▸ hna) (hsucc c') (fun h1 => ?_) (fun _ _ => hR e)
  obtain ⟨hp, hsb, ha, hf, hF⟩ := at_site hs hat (el0 hs hi he) (hs ▸ h1) hst
  exact ⟨by simp only; omega, rfl, ha, hf, hF⟩

/-- **A `vote.any`**: the successor's facts follow from the site's facts and the result. -/
theorem ds_vote {d : D} {s s' : Site} {ty dv pr neg mask} (hs : d.c.site = s) (hna : s ≠ .arrS)
    (hc : kernel.code[s.pc]? =
      some ⟨none, .warp ⟨.vote .any neg, ty, [some dv], [.reg pr], some mask⟩⟩)
    (he : Control.elems s = 1) (hsucc : ∀ c', succOk d.c c' = true → wcls c'.site = wcls s')
    (hst : isStart s = true → wF (scX L) s d.b = []) (hoff : ∀ q ∈ wF (scX L) s d.b, q.1 ≠ dv)
    (hR : ∀ m p r, LocalReach kernel Assumptions.all L g (s.pc + 1)
      ((dv, .pred r) :: wF (scX L) s d.b)
      (wF (scX L) s' (record d.c ⟨s.pc, .voteMode .any m p r⟩ d.b))) :
    ValueStep (P := P) (w := w) L g d := by
  intro t e u d' ins hat hi hc' hf hn
  have hc0 : kernel.code[(sites P L g w).pc d]? =
      some ⟨none, .warp ⟨.vote .any neg, ty, [some dv], [.reg pr], some mask⟩⟩ := by
    change kernel.code[d.c.site.pc]? = _
    rw [hs]
    exact hc
  obtain rfl := Option.some.inj (hc'.symm.trans hc0)
  obtain ⟨m, p, r, rfl, rfl⟩ := voteFiring hf
  rw [show (sites P L g w).pc d = s.pc from congrArg Site.pc hs] at hn
  obtain ⟨c', -, rfl⟩ := next_ctl hn
  refine fin_reach (hs ▸ hna) (hsucc c') (fun h1 => ?_) (fun _ _ => hR m p r)
  obtain ⟨hp, hsb, ha, hf, hF⟩ := at_site (P := P) (L := L) (g := g) (w := w) hs hat
    (el0 (P := P) (L := L) (g := g) (w := w) hs hi he) (hs ▸ h1) hst
  exact ⟨by simp only [PTX.next, setReg]; omega, hsb, ha, hf,
    by simp [PTX.next, setReg], holds_update hF hoff⟩

/-- **A store of several elements** (`n` sources, one per event): before the last element the
site and its facts stay; after it the successor's facts follow from a `LocalReach`. -/
theorem ds_stE {d : D} {s s' : Site} {a : MemAccess} {n : Nat} (hs : d.c.site = s)
    (hna : s ≠ .arrS) (hc : kernel.code[s.pc]? = some ⟨none, .mem a⟩)
    (hl : (Op.mem a).isLocal = false) (hk : a.kind = .store) (hn : a.srcs.length = n)
    (hacc : Control.D.acc d.c = [])
    (hsame : ∀ c', d.c.el + 1 < n → succOk d.c c' = true → wcls c'.site = wcls s)
    (hrec : ∀ e, record d.c e d.b = d.b) (hst : isStart s = false)
    (hsucc : ∀ c', ¬ d.c.el + 1 < n → succOk d.c c' = true → wcls c'.site = wcls s')
    (hR : ¬ d.c.el + 1 < n → ∀ e c', succOk d.c c' = true →
      LocalReach kernel Assumptions.all L g (s.pc + 1) (wF (scX L) s d.b)
        (wF (scX L) s' (record d.c e d.b))) :
    ValueStep (P := P) (w := w) L g d := by
  intro t e u d' ins hat _ hc' hf hnext
  have hc0 : kernel.code[(sites P L g w).pc d]? = some ⟨none, .mem a⟩ := by
    change kernel.code[d.c.site.pc]? = _
    rw [hs]
    exact hc
  obtain rfl := Option.some.inj (hc'.symm.trans hc0)
  obtain ⟨x, bs, rfl, rfl⟩ := V5.Core.fires_st hk hf
  let e : Event := ⟨(sites P L g w).pc d, .wr x bs⟩
  change (sites P L g w).next d e = _ at hnext
  obtain ⟨c', -, rfl⟩ := next_ctl hnext
  have hsub : t.sub = d.c.el := hat.2.1
  by_cases hm : d.c.el + 1 < n
  · have hum : t.sub + 1 < a.srcs.length := by rw [hsub, hn]; exact hm
    have hu : afterStore t a.srcs = { t with sub := t.sub + 1 } := by simp [afterStore, hum]
    rw [hu]
    have hcode : kernel.code[t.pc]? = some ⟨none, .mem a⟩ := by rw [hat.1]; exact hc0
    have hstop : V5.Core.Stops kernel Assumptions.all L g { t with sub := t.sub + 1 } :=
      ⟨_, V5.Core.out_event hat.2.2.2.1 hcode rfl hl⟩
    have hd := dF_mid_keep (hs ▸ hna) hs hst (hsame c' hm) (hrec e) t.regs
      ((holds_append _ _ _).mp hat.2.2.2.2).2
    exact .inl (V5.SiteMachine.Over.DataStep.of_run .refl hstop hd)
  · have hum : ¬ t.sub + 1 < a.srcs.length := by rw [hsub, hn]; exact hm
    have hu : afterStore t a.srcs = { t with pc := t.pc + 1, sub := 0 } := by
      simp [afterStore, hum]
    rw [hu]
    refine fin_reach (hs ▸ hna) (hsucc c' hm) (fun h1 => ?_) (fun _ h2 => hR hm e c' h2)
    obtain ⟨hp, hsb, ha, hf, hF⟩ := hat
    have hok : d.ok = true := by rw [hs, hst, Bool.false_or] at h1; exact h1
    have hd := ((holds_append _ _ _).mp hF).2
    unfold dF at hd; rw [hok, hs] at hd
    exact ⟨by show t.pc + 1 = _; rw [hp, hs], rfl, ha.trans hacc, hf, hd⟩

/-- **An event that continues at the next instruction.** -/
theorem ds_nx {d : D} {s s' : Site} {op : Op} (hs : d.c.site = s) (hna : s ≠ .arrS)
    (hc : kernel.code[s.pc]? = some ⟨none, op⟩)
    (hu : ∀ t e u, Fires s.pc (eventTmpl Assumptions.all L g t op) e (some u) →
      u = PTX.next t)
    (he : Control.elems s = 1) (hsucc : ∀ c', succOk d.c c' = true → wcls c'.site = wcls s')
    (hst : isStart s = true → wF (scX L) s d.b = [])
    (hR : ∀ e, LocalReach kernel Assumptions.all L g (s.pc + 1) (wF (scX L) s d.b)
      (wF (scX L) s' (record d.c e d.b))) :
    ValueStep (P := P) (w := w) L g d := by
  refine nextDataSite (C := sites P L g w) (DataAt := fun d t => Holds t.regs (dF L d))
    (by rw [pc_eq hs]; exact hc)
    (by rw [pc_eq hs]; exact hu) ?_
  intro hi e d' t hn hat
  obtain ⟨c', -, rfl⟩ := next_ctl hn
  refine fin_reach (hs ▸ hna) (hsucc c') (fun h1 => ?_) (fun _ _ => hR e)
  obtain ⟨hp, hsb, ha, hf, hF⟩ := at_site hs hat (el0 hs hi he) (hs ▸ h1) hst
  exact ⟨by simp only [PTX.next]; omega, hsb, ha, hf, hF⟩

/-- **A scalar `.nc` load whose word the facts after it state** (the sink word). -/
theorem ds_ncv {d : D} {s s' : Site} {a : MemAccess} {r base wd : Nat} {sp : Space}
    (hs : d.c.site = s) (hna : s ≠ .arrS) (hc : kernel.code[s.pc]? = some ⟨none, .mem a⟩)
    (hru : a.rule = some .threadAccess) (hloc : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base wd) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = true) (hr : a.regs = [r]) (he : Control.elems s = 1)
    (hsucc : ∀ c', succOk d.c c' = true → wcls c'.site = wcls s')
    (hst : isStart s = true → wF (scX L) s d.b = []) (hoff : ∀ q ∈ wF (scX L) s d.b, q.1 ≠ r)
    (hR : ∀ x bs, LocalReach kernel Assumptions.all L g (s.pc + 1)
      (wF (scX L) s d.b ++ [r].zip [loadVal bs])
      (wF (scX L) s' (record d.c ⟨s.pc, .nc x bs⟩ d.b))) :
    ValueStep (P := P) (w := w) L g d := by
  intro t e u d' ins hat hi hc' hf hn
  have hc0 : kernel.code[(sites P L g w).pc d]? = some ⟨none, .mem a⟩ := by
    change kernel.code[d.c.site.pc]? = _
    rw [hs]
    exact hc
  obtain rfl := Option.some.inj (hc'.symm.trans hc0)
  obtain ⟨x, bs, rfl, rfl⟩ := ncFiring hru hloc hb hk hsem hnc hf
  rw [hr]
  cases hv : rebuild 3 bs with
  | error f =>
    exact .inr (V5.Core.Machine.dead_of_fault (f := f) (by simp [afterLoad, hv]))
  | ok v =>
    have hel := el0 (P := P) (L := L) (g := g) (w := w) hs hi he
    have hsub : t.sub = 0 := hat.2.1.trans hel
    have hacc : t.acc = [] := hat.2.2.1.trans (by simp [Control.D.acc, hel])
    rw [V5.Core.afterLoad_ok hsub hacc hv]
    obtain ⟨c', -, rfl⟩ := next_ctl hn
    refine fin_reach (hs ▸ hna) (hsucc c') (fun h1 => ?_) (fun _ _ => hR x bs)
    obtain ⟨hp, -, -, hf, hF⟩ :=
      at_site (P := P) (L := L) (g := g) (w := w) hs hat hel (hs ▸ h1) hst
    rw [loadVal_ok hv]
    exact ⟨show t.pc + 1 = _ by rw [hp], rfl, rfl, hf,
      (holds_append _ _ _).mpr ⟨holds_update hF hoff, Function.update_self .., trivial⟩⟩

/-- **A scalar `.nc` load** into a register the facts do not name. -/
theorem ds_nc {d : D} {s s' : Site} {a : MemAccess} {r base wd : Nat} {sp : Space}
    (hs : d.c.site = s) (hna : s ≠ .arrS) (hc : kernel.code[s.pc]? = some ⟨none, .mem a⟩)
    (hru : a.rule = some .threadAccess) (hloc : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base wd) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = true) (hr : a.regs = [r]) (he : Control.elems s = 1)
    (hsucc : ∀ c', succOk d.c c' = true → wcls c'.site = wcls s')
    (hst : isStart s = true → wF (scX L) s d.b = []) (hoff : ∀ q ∈ wF (scX L) s d.b, q.1 ≠ r)
    (hR : ∀ e, LocalReach kernel Assumptions.all L g (s.pc + 1) (wF (scX L) s d.b)
      (wF (scX L) s' (record d.c e d.b))) :
    ValueStep (P := P) (w := w) L g d := by
  refine ds_ncv hs hna hc hru hloc hb hk hsem hnc hr he hsucc hst hoff ?_
  intro x bs t ht
  exact hR _ t (At.mono ht ((holds_append _ _ _).mp ht.2.2.2.2).1)

/-- **An `mbarrier` wait** into a predicate register the facts do not name. -/
theorem ds_wait {d : D} {s s' : Site} {p base : Nat} {off : Int} {par : Opnd} {acq : Bool}
    {sc : MbarScope} (hs : d.c.site = s) (hna : s ≠ .arrS)
    (hc : kernel.code[s.pc]? = some ⟨none, .mbarWait p base off par acq sc⟩)
    (he : Control.elems s = 1) (hsucc : ∀ c', succOk d.c c' = true → wcls c'.site = wcls s')
    (hst : isStart s = true → wF (scX L) s d.b = []) (hoff : ∀ q ∈ wF (scX L) s d.b, q.1 ≠ p)
    (hR : ∀ e, LocalReach kernel Assumptions.all L g (s.pc + 1) (wF (scX L) s d.b)
      (wF (scX L) s' (record d.c e d.b))) :
    ValueStep (P := P) (w := w) L g d := by
  intro t e u d' ins hat hi hc' hf hn
  have hc0 : kernel.code[(sites P L g w).pc d]? =
      some ⟨none, .mbarWait p base off par acq sc⟩ := by
    change kernel.code[d.c.site.pc]? = _
    rw [hs]
    exact hc
  obtain rfl := Option.some.inj (hc'.symm.trans hc0)
  obtain ⟨m, q, ok, sc', rfl, rfl⟩ := pollFiring hf
  obtain ⟨c', -, rfl⟩ := next_ctl hn
  refine fin_reach (hs ▸ hna) (hsucc c') (fun h1 => ?_) (fun _ _ => hR _)
  obtain ⟨hp, hsb, ha, hf, hF⟩ := at_site (P := P) (L := L) (g := g) (w := w) hs hat
    (el0 (P := P) (L := L) (g := g) (w := w) hs hi he) (hs ▸ h1) hst
  exact ⟨by simp only [PTX.next, setReg]; omega, hsb, ha, hf, holds_update hF hoff⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

end

section

section

-- domain: consistent
public section

/-! # The chain's sites keep the data flag, site by site

A step of the control machine from a site on the block's chain goes to the site `succOk` expects,
or leaves the loop (`innerSite` is false: the end of the warpgroup); from a site off the chain it
never enters the loop's inner sites (`okc_chain`, `okc_off`). One lemma per family of sites: a
combined case analysis over `Control.succ` hits the heartbeat limit. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

@[expose]
def innerSite (s : Site) : Bool := onChain s && !isStart s

/-- Direct sites. -/
theorem okc_d1 {c c' : Control.D} {e : Event}
    (hs : c.site = .bar0 ∨ c.site = .bwait ∨ c.site = .tcfa ∨ c.site = .sldw ∨ c.site = .tcfb
      ∨ c.site = .mst ∨ c.site = .bar2 ∨ c.site = .arrV ∨ c.site = .rsf ∨ c.site = .rsfb
      ∨ c.site = .fpx)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;>
    simp only [Control.succ, hs] at h <;> cases h <;> simp [succOk, innerSite, hs, isStart, onChain]

theorem okc_d2 {c c' : Control.D} {e : Event} {k : Fin 4}
    (hs : c.site = .rldw k ∨ c.site = .rst k ∨ c.site = .rstw k)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  rcases hs with hs | hs | hs <;>
    simp only [Control.succ, hs] at h <;> cases h <;> simp [succOk, innerSite, hs, isStart, onChain]

theorem okc_bar1 {c c' : Control.D} {e : Event} (hs : c.site = .bar1)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  simp only [Control.succ, hs] at h; cases h; simp [succOk, hs]

theorem okc_pst {c c' : Control.D} {e : Event} {k : Fin 8} (hs : c.site = .pst k)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  simp only [Control.succ, hs] at h; cases h; simp [succOk, hs]

theorem okc_arrL {c c' : Control.D} {e : Event} (hs : c.site = .arrL)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  simp only [Control.succ, hs] at h; cases h
  unfold Control.loopEntry; split <;> simp [succOk, innerSite, hs, isStart, onChain]

theorem okc_wv {c c' : Control.D} {e : Event} (hs : c.site = .wv ∨ c.site = .wq)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  rcases hs with hs | hs <;> simp only [Control.succ, hs, Control.poll] at h <;> split at h <;>
    (try split at h) <;> cases h <;> simp [succOk, hs]

theorem okc_rd {c c' : Control.D} {e : Event} (hs : c.site = .vm ∨ c.site = .mld)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  rcases hs with hs | hs <;> simp only [Control.succ, hs, Control.dataRd] at h <;> split at h <;>
    cases h <;> simp [succOk, hs]

theorem okc_sld {c c' : Control.D} {e : Event} {a : Bool} {k : Fin 2} (hs : c.site = .sld a k)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl <;> simp only [Control.succ, hs, Control.tcLoad] at h <;>
    split at h <;> cases h <;> simp only [succOk, hs] <;> simp

theorem okc_rld {c c' : Control.D} {e : Event} {j : Fin 4} (hs : c.site = .rld j)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  simp only [Control.succ, hs, Control.tcLoad] at h; split at h <;> cases h
  simp [succOk, hs]

theorem okc_pld {c c' : Control.D} {e : Event} {k : Fin 8} (hs : c.site = .pld k)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  simp only [Control.succ, hs] at h
  split at h
  · by_cases hel : c.el = 0
    · simp only [hel, ite_true] at h; cases h; simp [succOk, hs, hel]
    · simp only [hel, ite_false] at h; cases h; simp [succOk, hs, hel]
  · cases h

theorem okc_vote {c c' : Control.D} {e : Event} (hs : c.site = .vote)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  simp only [Control.succ, hs] at h; split at h
  · cases h; simp [succOk, hs]
  · cases h

theorem okc_ost {c c' : Control.D} {e : Event} {k : Fin 4} (hs : c.site = .ost k)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  simp only [Control.succ, hs, Control.elemNext] at h
  by_cases hel : c.el + 1 < 4
  · simp only [hel, ite_true] at h; cases h; simp [succOk, hs, hel]
  · simp only [hel, ite_false] at h; cases h
    simp only [succOk, hs, hel, ite_false]
    fin_cases k <;> simp [Control.afterOst, innerSite, onChain, isStart]

theorem ok_site_finish (d : Control.D) :
    (Control.finish w d).site = .exit ∨ (Control.finish w d).site = .dealloc := by
  unfold Control.finish; split <;> simp

theorem ok_site_afterA (d : Control.D) :
    (Control.afterA P d).site = .bwait ∨ (Control.afterA P d).site = .lenB := by
  unfold Control.afterA; split <;> simp

theorem ok_site_afterSink (d : Control.D) :
    ((Control.afterSink P L g w d).site = .exit ∨ (Control.afterSink P L g w d).site = .dealloc) ∨
    (Control.afterSink P L g w d).site = .bwait ∨ (Control.afterSink P L g w d).site = .lenB ∨
    (Control.afterSink P L g w d).site = .lenA := by
  unfold Control.afterSink
  split
  · exact .inl (ok_site_finish d)
  · split
    · rcases ok_site_afterA (P := P) { d with l0 := pw P.topk } with h | h <;> simp [h]
    · simp

theorem ok_site_afterSmr (d : Control.D) :
    ((Control.afterSmr P L g w d).site = .exit ∨ (Control.afterSmr P L g w d).site = .dealloc) ∨
    (Control.afterSmr P L g w d).site = .bwait ∨ (Control.afterSmr P L g w d).site = .lenB ∨
    (Control.afterSmr P L g w d).site = .lenA ∨ (Control.afterSmr P L g w d).site = .sink := by
  unfold Control.afterSmr
  split
  · rcases ok_site_afterSink (P := P) (L := L) (g := g) (w := w) d with h | h | h | h <;> simp [h]
  · simp

theorem ok_innerSite_exit (s : Site) (h : s = .exit ∨ s = .dealloc) : innerSite s = false := by
  rcases h with rfl | rfl <;> rfl

theorem ok_ncWord_some {e : Event} {f : BitVec 64 → Control.D} {c' : Control.D}
    (h : Control.ncWord e f = some (some c')) : ∃ x, c' = f x := by
  unfold Control.ncWord at h
  split at h
  · split at h
    · exact ⟨_, (Option.some.inj (Option.some.inj h)).symm⟩
    · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem okc_after {c c' : Control.D} {e : Event}
    (hs : c.site = .smr ∨ c.site = .sink ∨ c.site = .lenA ∨ c.site = .lenB)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  rcases hs with hs | hs | hs | hs
  · unfold Control.succ at h; rw [hs] at h
    have hc := (Option.some.inj (Option.some.inj h)).symm
    subst hc
    rcases ok_site_afterSmr (P := P) (L := L) (g := g) (w := w) c with (h | h) | h | h | h | h
    all_goals simp [succOk, hs, h, innerSite, onChain, isStart]
  · unfold Control.succ at h; rw [hs] at h
    simp only [Control.dataRd] at h
    split at h <;> try (exact (Option.some_ne_none _ h.symm).elim)
    all_goals
      have hc := (Option.some.inj (Option.some.inj h)).symm
      subst hc
      rcases ok_site_afterSink (P := P) (L := L) (g := g) (w := w) c with (h | h) | h | h | h
      all_goals simp [succOk, hs, h, innerSite, onChain, isStart]
  · unfold Control.succ at h; rw [hs] at h
    obtain ⟨x, hx⟩ := ok_ncWord_some h
    subst hx
    rcases ok_site_afterA (P := P) { c with site := .lenA, l0 := x } with h | h <;>
      simp [succOk, hs, h, innerSite, onChain, isStart]
  · unfold Control.succ at h; rw [hs] at h
    obtain ⟨x, hx⟩ := ok_ncWord_some h
    subst hx
    simp [succOk, hs, innerSite, onChain, isStart]

theorem succOk_afterEld (d : Control.D) (hs : d.site = .eld) :
    succOk d (Control.afterEld L g d) = true := by
  unfold Control.afterEld; split <;> simp [succOk, hs]

theorem okc_exit {c c' : Control.D} {e : Event} (hs : c.site = .exit)
    (h : Control.succ P L g w c e = some (some c')) : False := by
  simp only [Control.succ, hs] at h; cases h

theorem okc_off1 {c c' : Control.D} {e : Event}
    (hs : c.site = .commit ∨ c.site = .dealloc)
    (h : Control.succ P L g w c e = some (some c')) : innerSite c'.site = false := by
  rcases hs with hs | hs <;>
    simp only [Control.succ, hs] at h <;> cases h <;> simp [innerSite, onChain, isStart]

theorem okc_ebar {c c' : Control.D} {e : Event} (hs : c.site = .ebar)
    (h : Control.succ P L g w c e = some (some c')) : innerSite c'.site = false := by
  simp only [Control.succ, hs] at h; cases h; exact ok_innerSite_exit _ (ok_site_finish c)

/-- The next chunk's load, or the commit after the last chunk. -/
theorem okc_next {c c' : Control.D} (k : Fin 4)
    (hs : c.site = .obar k ∨ c.site = .oel k ∨ c.site = .otma k)
    (h : c'.site = [.old 1, .old 2, .old 3, .commit].getD k.val .commit) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  rcases hs with hs | hs | hs <;> fin_cases k <;>
    simp [succOk, hs, h, innerSite, onChain, isStart]

/-- The output chunk's load, its wait and its proxy fence. -/
theorem okc_o1 {c c' : Control.D} {e : Event} {k : Fin 4}
    (hs : c.site = .old k ∨ c.site = .oldw k ∨ c.site = .ofpx k)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  rcases hs with hs | hs | hs
  · simp only [Control.succ, hs, Control.tcLoad] at h; split at h <;> cases h
    simp [succOk, hs]
  · simp only [Control.succ, hs] at h; cases h; simp [succOk, hs]
  · simp only [Control.succ, hs] at h; cases h; simp [succOk, hs]

/-- The staging stores. -/
theorem okc_ost2 {c c' : Control.D} {e : Event} {k : Fin 4} {j : Fin 8} (hs : c.site = .ost2 k j)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  simp only [Control.succ, hs, Control.elemNext] at h
  by_cases hel : c.el + 1 < 4
  · simp only [hel, ite_true] at h; cases h; simp [succOk, hs, hel]
  · simp only [hel, ite_false] at h; cases h
    simp only [succOk, hs, hel, ite_false]
    fin_cases j <;> simp

/-- The named barrier, the election and the TMA store. -/
theorem okc_o2 {c c' : Control.D} {e : Event} {k : Fin 4}
    (hs : c.site = .obar k ∨ c.site = .oel k ∨ c.site = .otma k)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  rcases hs with hs | hs | hs
  · simp only [Control.succ, hs, Control.afterObar] at h
    split at h <;> cases h
    · exact okc_next k (.inl hs) rfl
    · simp [succOk, hs]
  · simp only [Control.succ, hs] at h
    split at h
    · split at h <;> cases h
      · simp [succOk, hs]
      · exact okc_next k (.inr (.inl hs)) rfl
    · cases h
  · simp only [Control.succ, hs] at h; cases h
    exact okc_next k (.inr (.inr hs)) rfl

/-- The LSE store, the poll and the fence. -/
theorem okc_tail {c c' : Control.D} {e : Event}
    (hs : c.site = .lse ∨ c.site = .wsv ∨ c.site = .efa)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  rcases hs with hs | hs | hs
  · simp only [Control.succ, hs] at h; cases h; simp [succOk, hs]
  · simp only [Control.succ, hs, Control.poll] at h; split at h
    · split at h <;> cases h <;> simp [succOk, hs]
    · cases h
  · simp only [Control.succ, hs] at h; cases h; simp [succOk, hs]

/-- The row-sum read goes to the LSE store or the poll. -/
theorem okc_eld {c c' : Control.D} {e : Event} (hs : c.site = .eld)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  simp only [Control.succ, hs, Control.dataRd] at h
  split at h <;> try (exact (Option.some_ne_none _ h.symm).elim)
  all_goals
    have hc := (Option.some.inj (Option.some.inj h)).symm
    subst hc
    exact .inl (succOk_afterEld c hs)

theorem okc_e {c c' : Control.D} {e : Event}
    (hs : c.site = .ebar0 ∨ c.site = .est ∨ c.site = .ebar1)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  rcases hs with hs | hs | hs <;> simp only [Control.succ, hs] at h <;> cases h <;>
    simp [succOk, innerSite, hs, onChain, isStart]

theorem okc_chain {c c' : Control.D} {e : Event} (hc : onChain c.site = true) (hn : c.site ≠ .arrS)
    (h : Control.succ P L g w c e = some (some c')) :
    succOk c c' = true ∨ innerSite c'.site = false := by
  cases hh : c.site <;> rw [hh] at hc hn <;> simp [onChain] at hc <;>
  first
  | (exact absurd rfl hn)
  | (refine okc_d1 ?_ h; simp [hh]; done)
  | exact okc_d2 (Or.inl hh) h
  | exact okc_d2 (Or.inr (Or.inl hh)) h
  | exact okc_d2 (Or.inr (Or.inr hh)) h
  | (exact okc_bar1 hh h)
  | exact okc_pst hh h
  | exact okc_arrL hh h
  | (refine okc_wv ?_ h; simp [hh]; done)
  | (refine okc_rd ?_ h; simp [hh]; done)
  | exact okc_sld hh h
  | exact okc_rld hh h
  | exact okc_pld hh h
  | exact okc_vote hh h
  | exact okc_ost hh h
  | exact okc_e (Or.inl hh) h
  | exact okc_e (Or.inr (Or.inl hh)) h
  | exact okc_e (Or.inr (Or.inr hh)) h
  | exact okc_eld hh h
  | exact okc_tail (Or.inl hh) h
  | exact okc_tail (Or.inr (Or.inl hh)) h
  | exact okc_tail (Or.inr (Or.inr hh)) h
  | exact okc_o1 (Or.inl hh) h
  | exact okc_o1 (Or.inr (Or.inl hh)) h
  | exact okc_o1 (Or.inr (Or.inr hh)) h
  | exact okc_ost2 hh h
  | exact okc_o2 (Or.inl hh) h
  | exact okc_o2 (Or.inr (Or.inl hh)) h
  | exact okc_o2 (Or.inr (Or.inr hh)) h
  | (refine okc_after ?_ h; simp [hh])

theorem okc_off {c c' : Control.D} {e : Event} (hc : onChain c.site = false)
    (h : Control.succ P L g w c e = some (some c')) : innerSite c'.site = false := by
  cases hh : c.site <;> rw [hh] at hc <;> simp [onChain] at hc <;>
  first
  | exact okc_off1 (Or.inl hh) h
  | exact okc_off1 (Or.inr hh) h
  | exact (okc_exit hh h).elim
  | exact okc_ebar hh h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The data machine along the trace: the invariant

`InvW l d`: a data state `d` after the events `l` of its lane holds what the trace's loads read:
the block's words (`lo`, `hi`, `mw`, `pw`, `pm`, `vt`) are `w0Words` of the block in progress
(`w0Scan l`), the peer reads at pc `477 + 5 k` are in pairs (an odd number exactly at the
control state's second element of `pld k`) and the first element of the pair in the control state
(`a0`) is that of the last read. This file holds the invariant, the steps off the watched sites
(`invW_unwatched`) and the control machine's entry into the peer loads (`w0PldEnter`); the watched
sites are in `TraceSite.lean`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem succOk_pldSite {c c' : Control.D} {k' : Fin 8} (h : succOk c c' = true)
    (hp : c'.site = .pld k') : c.site = .bar1 ∨ ∃ k, c.site = .pld k := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at hp ⊢
  subst hp
  cases s <;> simp [succOk] at h ⊢
  all_goals (rename_i k; fin_cases k <;> simp at h)

/-! ### The trace's side -/

@[expose]
def w0Pf (seg : List Event) (k : Nat) : List Event :=
  seg.filter fun e => e.pc = 477 + 5 * k && (w0RdVal e).isSome

theorem w0Last_snoc {α : Type} (f : Event → Option α) (pcs : List Nat) (seg : List Event)
    (e : Event) : w0Last f pcs (seg ++ [e]) =
      if e.pc ∈ pcs then (match f e with | some x => some x | none => w0Last f pcs seg)
      else w0Last f pcs seg := by
  unfold w0Last
  rw [List.filterMap_append]
  by_cases h : e.pc ∈ pcs
  · cases hf : f e <;> simp [h, hf]
  · simp [h]

theorem w0Pf_snoc (seg : List Event) (e : Event) (k : Nat) :
    w0Pf (seg ++ [e]) k =
      w0Pf seg k ++ (if e.pc = 477 + 5 * k ∧ (w0RdVal e).isSome then [e] else []) := by
  unfold w0Pf; rw [List.filter_append]
  by_cases h : e.pc = 477 + 5 * k ∧ (w0RdVal e).isSome = true <;> simp_all

theorem w0PldEnter {c c' : Control.D} {e : Event} {k' : Fin 8}
    (hc : Control.succ P L g w c e = some (some c')) (hp : c'.site = .pld k') :
    (c.site = .bar1 ∧ c'.el = 0) ∨ (c.site = .pld k' ∧ c.el = 0 ∧ c'.el = 1) ∨
      (∃ k, c.site = .pld k ∧ c.el ≠ 0 ∧ c'.el = 0) := by
  have hin : innerSite c'.site = true := by simp [innerSite, onChain, hp, isStart]
  have hs : succOk c c' = true := by
    by_cases hch : onChain c.site = true
    · by_cases harr : c.site = .arrS
      · simp only [Control.succ, harr] at hc
        split at hc <;> cases hc <;> simp_all
      · exact (okc_chain hch harr hc).resolve_right (by rw [hin]; simp)
    · have := okc_off (by simpa using hch) hc
      rw [hin] at this; cases this
  rcases succOk_pldSite hs hp with hb | ⟨k, hk⟩
  · left
    refine ⟨hb, ?_⟩
    simp only [Control.succ, hb] at hc; cases hc; rfl
  · simp only [Control.succ, hk] at hc
    split at hc
    · by_cases h0 : c.el = 0
      · simp only [h0, ite_true] at hc; cases hc
        right; left; simp_all
      · simp only [h0, ite_false] at hc; cases hc
        right; right; exact ⟨k, hk, h0, rfl⟩
    · cases hc

/-- The watched pcs: the pcs of the sites that record or are read as a block's words. -/
@[expose]
def w0Watched (p : Nat) : Bool :=
  p == 278 || p == 280 || p == 283 || p == 285 || p == 289 || p == 572 || p == 578 ||
    p == 1122 || (477 ≤ p && p ≤ 512 && (p - 477) % 5 == 0)

theorem w0Site_watched (s : Site) (h : w0Watched s.pc = true) :
    (∃ a k, s = .sld a k) ∨ s = .vm ∨ (∃ k, s = .pld k) ∨ s = .mld ∨ s = .vote ∨ s = .arrS := by
  cases s
  all_goals first
    | (exfalso; revert h; simp [Site.pc, w0Watched]; done)
    | (simp; done)
    | (rename_i k; fin_cases k <;> (exfalso; revert h; simp [Site.pc, w0Watched]; done))
    | (rename_i c k; fin_cases c <;> fin_cases k <;>
        (exfalso; revert h; simp [Site.pc, ost2Base, w0Watched]))

@[expose]
def w0PeerOf (p : List Event) : Value × Value :=
  match lastN 2 (p.take (2 * (p.length / 2))) with
  | [e0, e1] => (w0A0 e0, (w0RdVal e1).getD (.pred false))
  | _ => (.pred false, .pred false)

theorem w0PeerOf_even_snoc (p : List Event) (e : Event) (h : p.length % 2 = 0) :
    w0PeerOf (p ++ [e]) = w0PeerOf p := by
  unfold w0PeerOf
  have h1 : 2 * ((p ++ [e]).length / 2) = p.length := by simp; omega
  have h2 : 2 * (p.length / 2) = p.length := by omega
  rw [h1, h2, List.take_left', List.take_length]
  rfl

theorem w0PeerOf_odd_snoc (p : List Event) (e e0 : Event) (h : p.length % 2 = 1)
    (hl : p.getLast? = some e0) :
    w0PeerOf (p ++ [e]) = (w0A0 e0, (w0RdVal e).getD (.pred false)) := by
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  unfold w0PeerOf
  have h1 : 2 * ((q ++ [e0] ++ [e]).length / 2) = (q ++ [e0] ++ [e]).length := by
    simp at h ⊢; omega
  rw [h1, List.take_length]
  simp [lastN]

theorem w0Peer_eq_pf (seg : List Event) (k : Nat) : w0Peer seg k = w0PeerOf (w0Pf seg k) := rfl

theorem w0Words_unwatched (seg : List Event) (e : Event) (h : w0Watched e.pc = false) :
    w0Words (seg ++ [e]) = w0Words seg := by
  have hp : ∀ k, k < 8 → w0Pf (seg ++ [e]) k = w0Pf seg k := fun k hk => by
    rw [w0Pf_snoc]
    have : e.pc ≠ 477 + 5 * k := fun h' => by
      simp [w0Watched, h'] at h; omega
    simp [this]
  have h1 : ∀ p : Nat, p ∈ [278, 280, 283, 285, 289, 572, 578] → e.pc ≠ p := fun p hp h' => by
    rw [h'] at h; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [w0Watched] at h
  unfold w0Words
  simp only [w0Last_snoc]
  have := h1 280; have := h1 283; have := h1 278; have := h1 285; have := h1 289
  have := h1 572; have := h1 578
  simp_all
  funext k
  simp only [w0Peer_eq_pf]
  split_ifs with hk
  · rw [hp k hk]
  · rfl

structure InvW (l : List Event) (d : D) : Prop where
  lo : d.b.lo = (w0Words (w0Scan l).2).lo
  hi : d.b.hi = (w0Words (w0Scan l).2).hi
  mw : d.b.mw = (w0Words (w0Scan l).2).mw
  pw : ∀ j, d.b.pw j = (w0Words (w0Scan l).2).pw j
  pm : d.b.pm = (w0Words (w0Scan l).2).pm
  vt : d.b.vt = (w0Words (w0Scan l).2).vt
  par : ∀ k : Fin 8, (w0Pf (w0Scan l).2 k).length % 2 = 1 ↔ (d.c.site = .pld k ∧ d.c.el = 1)
  a0 : ∀ k : Fin 8, d.c.site = .pld k → d.c.el = 1 →
    ∃ e0, (w0Pf (w0Scan l).2 k).getLast? = some e0 ∧ d.c.a0 = w0A0 e0

theorem w0NoPld1 {c c' : Control.D} {e : Event} (hp : ∀ k, c.site ≠ .pld k)
    (hc : Control.succ P L g w c e = some (some c')) (k : Fin 8) :
    ¬ (c'.site = .pld k ∧ c'.el = 1) := fun ⟨h1, h2⟩ => by
  rcases w0PldEnter hc h1 with ⟨-, h3⟩ | ⟨h3, -⟩ | ⟨k2, h3, -⟩
  · omega
  · exact hp _ h3
  · exact hp _ h3

/-- A step off the peer loads: the six words' fields are given, the rest is kept. -/
theorem invW_gen {l : List Event} {d : D} {c' : Control.D} {e : Event} (hI : InvW l d)
    (hna : d.c.site ≠ .arrS) (hp : ∀ k, d.c.site ≠ .pld k)
    (h1122 : e.pc ≠ w0ArrSPc) (hnp : ∀ k : Nat, k < 8 → e.pc ≠ 477 + 5 * k)
    (hc : Control.succ P L g w d.c e = some (some c'))
    (hlo : (record d.c e d.b).lo = (w0Words ((w0Scan l).2 ++ [e])).lo)
    (hhi : (record d.c e d.b).hi = (w0Words ((w0Scan l).2 ++ [e])).hi)
    (hmw : (record d.c e d.b).mw = (w0Words ((w0Scan l).2 ++ [e])).mw)
    (hpw : (record d.c e d.b).pw = (w0Words ((w0Scan l).2 ++ [e])).pw)
    (hpm : (record d.c e d.b).pm = (w0Words ((w0Scan l).2 ++ [e])).pm)
    (hvt : (record d.c e d.b).vt = (w0Words ((w0Scan l).2 ++ [e])).vt) :
    InvW (l ++ [e]) (dataNext L d c' e) := by
  rw [dataNext_eq hna]
  have hsc : (w0Scan (l ++ [e])).2 = (w0Scan l).2 ++ [e] := by
    simp [w0Scan_snoc, h1122]
  have hnp' : ∀ k : Fin 8, w0Pf ((w0Scan l).2 ++ [e]) k = w0Pf (w0Scan l).2 k := fun k => by
    rw [w0Pf_snoc]; simp [hnp k k.isLt]
  refine ⟨?_, ?_, ?_, fun j => ?_, ?_, ?_, fun k => ?_, fun k h _ => ?_⟩
  · dsimp only; rw [hsc]; exact hlo
  · dsimp only; rw [hsc]; exact hhi
  · dsimp only; rw [hsc]; exact hmw
  · dsimp only; rw [hsc]; exact congrFun hpw j
  · dsimp only; rw [hsc]; exact hpm
  · dsimp only; rw [hsc]; exact hvt
  · dsimp only; rw [hsc, hnp' k]
    refine (hI.par k).trans ?_
    constructor
    · rintro ⟨h1, -⟩; exact absurd h1 (hp k)
    · intro h; exact absurd h (w0NoPld1 hp hc k)
  · exact absurd ⟨h, ‹_›⟩ (w0NoPld1 hp hc k)

theorem invW_unwatched {l : List Event} {d : D} {c' : Control.D} {e : Event}
    (hI : InvW l d) (hpc : e.pc = d.c.site.pc) (hw : w0Watched d.c.site.pc = false)
    (hc : Control.succ P L g w d.c e = some (some c')) :
    InvW (l ++ [e]) (dataNext L d c' e) := by
  have hna : d.c.site ≠ .arrS := fun h => by simp [h, Site.pc, w0Watched] at hw
  have h1122 : e.pc ≠ w0ArrSPc := fun h => by
    have h2 : w0Watched e.pc = true := by rw [h]; decide
    rw [hpc, hw] at h2; cases h2
  have hnp : ∀ k : Nat, k < 8 → e.pc ≠ 477 + 5 * k := fun k hk h => by
    rw [hpc] at h
    simp [w0Watched] at hw
    omega
  have hn1 : ∀ a k, d.c.site ≠ .sld a k := fun a k h => by
    rw [h] at hw; fin_cases k <;> cases a <;> simp [Site.pc, w0Watched] at hw
  have hn3 : ∀ k : Fin 8, d.c.site ≠ .pld k := fun k h => by
    rw [h] at hw; fin_cases k <;> simp [Site.pc, w0Watched] at hw
  have hn2 : d.c.site ≠ .vm := fun h => by rw [h] at hw; simp [Site.pc, w0Watched] at hw
  have hn4 : d.c.site ≠ .mld := fun h => by rw [h] at hw; simp [Site.pc, w0Watched] at hw
  have hn5 : d.c.site ≠ .vote := fun h => by rw [h] at hw; simp [Site.pc, w0Watched] at hw
  have hrec : (record d.c e d.b).lo = d.b.lo ∧ (record d.c e d.b).hi = d.b.hi ∧
      (record d.c e d.b).mw = d.b.mw ∧ (record d.c e d.b).pw = d.b.pw ∧
      (record d.c e d.b).pm = d.b.pm ∧ (record d.c e d.b).vt = d.b.vt := by
    unfold record
    split <;> first | (exfalso; simp_all; done) | simp
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrec
  have hww := w0Words_unwatched (w0Scan l).2 e (by rw [hpc]; exact hw)
  refine invW_gen hI hna hn3 h1122 hnp hc ?_ ?_ ?_ ?_ ?_ ?_
  · rw [r1, hww]; exact hI.lo
  · rw [r2, hww]; exact hI.hi
  · rw [r3, hww]; exact hI.mw
  · rw [r4, hww]; exact funext hI.pw
  · rw [r5, hww]; exact hI.pm
  · rw [r6, hww]; exact hI.vt

theorem w0Words_pw_miss (seg : List Event) (e : Event) (h : ∀ k : Nat, k < 8 → e.pc ≠ 477 + 5 * k) :
    (w0Words (seg ++ [e])).pw = (w0Words seg).pw := by
  funext k
  unfold w0Words
  simp only [w0Peer_eq_pf]
  split_ifs with hk
  · rw [w0Pf_snoc]; simp [h k hk]
  · rfl


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

end

section

section

-- domain: consistent
public section

/-! # The later links of the chain

The registers of the masked words, the scale and the statistics keep the values of the first
links along the chain (`w0c_toS<k>`: at the facts of peer load `k` they are those of the mask
chain), and the sums of peer stage `k` keep theirs to the last peer load (`w0c_up<k>`). Generated by
`Gen/w0num_chain_gen.py`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

variable {x : BitVec 64} {m l mx sk : Value} {lo hi : List Value} {mw : Value}
  {p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value} {pm : Value} {vt : Bool}

theorem w0c_sc_s7 : ∀ r ∈ w0KeepSc,
    lookupD (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (s_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have h : ∀ r ∈ w0KeepSc, r ∈ w0KeepW7 := by decide
  rw [w0c_toS7 r (h r hr), w0c_sc_mvm r hr]

theorem w0c_sc_p8 : ∀ r ∈ w0KeepSc,
    lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (s_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have h : ∀ r ∈ w0KeepSc, r ∈ w0KeepPld8 := by decide
  rw [w0c_fr_pld8 r (h r hr), w0c_sc_s7 r hr]

theorem w0c_sc_mst : ∀ r ∈ w0KeepSc,
    lookupD (f_mst x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (s_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have h : ∀ r ∈ w0KeepSc, r ∈ w0KeepMst := by decide
  rw [w0c_fr_mst r (h r hr), w0c_sc_p8 r hr]

theorem w0c_sn_mld (r : Nat) (h : r ≠ 1110) :
    lookupD (s_mld x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) r =
      lookupD (f_mst x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r := by
  unfold s_mld
  exact lk_snoc (by simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false]; omega)

theorem w0c_hd_mld : lookupD (s_mld x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) 1110 = pm := by
  unfold s_mld
  refine lk_snoc_head ?_ (by simp)
  unfold f_mst
  simp only [rmax_facts2, factsFrom, List.map_append, List.map_cons, List.map_nil]
  decide

theorem w0c_sc_mld : ∀ r ∈ w0KeepSc,
    lookupD (s_mld x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) r =
      lookupD (s_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have h : ∀ r ∈ w0KeepSc, r ≠ 1110 := by decide
  rw [w0c_sn_mld r (h r hr), w0c_sc_mst r hr]

theorem w0c_sc_vote : ∀ r ∈ [467, 3243, 2950, 2955, 2880],
    lookupD (f_vote x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) r =
      lookupD (s_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have h : ∀ r ∈ [467, 3243, 2950, 2955, 2880], r ∈ w0KeepVote := by decide
  have h2 : ∀ r ∈ [467, 3243, 2950, 2955, 2880], r ∈ w0KeepSc := by decide
  rw [w0c_fr_vote r (h r hr), w0c_sc_mld r (h2 r hr)]

theorem w0c_sc_vh : ∀ r ∈ [467, 3243, 2950, 2955, 2880],
    lookupD (f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) r =
      lookupD (s_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have h : ∀ r ∈ [467, 3243, 2950, 2955, 2880], r ∈ w0KeepVh := by decide
  rw [w0c_fr_vh r (h r hr), w0c_sc_vote r hr]

theorem w0c_sc_join : ∀ r ∈ [467, 3243, 2955],
    lookupD (f_join x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) r =
      lookupD (s_vm x m l mx sk lo hi mw) r := by
  intro r hr
  have h : ∀ r ∈ [467, 3243, 2955], r ∈ w0KeepJoin := by decide
  rw [w0c_fr_join r (h r hr), w0c_sc_vh r (by revert hr; revert r; decide)]

@[expose]
def w0KeepSums : List Nat :=
  [3242, 3247, 3252, 3256, 3260, 3264, 3268, 3272, 3276, 3280, 3284, 3288, 3292, 3296,
   3300, 3304, 2880]

theorem w0c_su_mst : ∀ r ∈ w0KeepSums,
    lookupD (f_mst x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r =
      lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r := by
  intro r hr
  have h : ∀ r ∈ w0KeepSums, r ∈ w0KeepMst := by decide
  rw [w0c_fr_mst r (h r hr)]

theorem w0c_su_join : ∀ r ∈ w0KeepSums,
    lookupD (f_join x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) r =
      lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) r := by
  intro r hr
  have h1 : ∀ r ∈ w0KeepSums, r ∈ w0KeepJoin := by decide
  have h2 : ∀ r ∈ w0KeepSums, r ∈ w0KeepVh := by decide
  have h3 : ∀ r ∈ w0KeepSums, r ∈ w0KeepVote := by decide
  have h4 : ∀ r ∈ w0KeepSums, r ≠ 1110 := by decide
  rw [w0c_fr_join r (h1 r hr), w0c_fr_vh r (h2 r hr), w0c_fr_vote r (h3 r hr),
    w0c_sn_mld r (h4 r hr), w0c_su_mst r hr]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # The data machine along the trace: the watched sites

The steps at the sites whose pcs are read as a block's words (`invW_sld`, `invW_vm`, `invW_pld`,
`invW_mld`, `invW_vote`) and the softmax-ready arrival (`invW_arrS`), and the invariant's step
(`invW_step`: every followed step keeps `InvW`) and start (`invW_init`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem invW_vm {l : List Event} {d : D} {c' : Control.D} {e : Event} (hI : InvW l d)
    (hs : d.c.site = .vm) (hpc : e.pc = d.c.site.pc)
    (hc : Control.succ P L g w d.c e = some (some c')) :
    InvW (l ++ [e]) (dataNext L d c' e) := by
  have hp : e.pc = 289 := by rw [hpc, hs]; rfl
  have hna : d.c.site ≠ .arrS := by rw [hs]; nofun
  have hn3 : ∀ k : Fin 8, d.c.site ≠ .pld k := fun k => by rw [hs]; nofun
  have hk : (∃ a bs, e.kind = .rd a bs) ∨ ∃ a bs, e.kind = .nc a bs := by
    simp only [Control.succ, hs, Control.dataRd] at hc
    split at hc
    · exact .inr ⟨_, _, ‹_›⟩
    · exact .inl ⟨_, _, ‹_›⟩
    · cases hc
  have hlo := hI.lo; have hhi := hI.hi; have hpm := hI.pm; have hvt := hI.vt
  have hmw := hI.mw
  have hpw : (w0Words ((w0Scan l).2 ++ [e])).pw = (w0Words (w0Scan l).2).pw :=
    w0Words_pw_miss _ _ (fun k hk => by rw [hp]; omega)
  simp only [w0Words] at hlo hhi hpm hvt hmw
  refine invW_gen hI hna hn3 (by rw [hp]; decide) (fun k hk => by rw [hp]; omega) hc
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rcases hk with ⟨a, bs, hk⟩ | ⟨a, bs, hk⟩
  all_goals first
    | (simp only [record, hs, hk]; rw [hpw]; exact funext hI.pw)
    | simp [record, hs, hk, w0Words, w0Last_snoc, hp, w0RdVal, loadVal, hlo, hhi, hpm,
        hvt, hmw]

theorem invW_mld {l : List Event} {d : D} {c' : Control.D} {e : Event} (hI : InvW l d)
    (hs : d.c.site = .mld) (hpc : e.pc = d.c.site.pc)
    (hc : Control.succ P L g w d.c e = some (some c')) :
    InvW (l ++ [e]) (dataNext L d c' e) := by
  have hp : e.pc = 572 := by rw [hpc, hs]; rfl
  have hna : d.c.site ≠ .arrS := by rw [hs]; nofun
  have hn3 : ∀ k : Fin 8, d.c.site ≠ .pld k := fun k => by rw [hs]; nofun
  have hk : (∃ a bs, e.kind = .rd a bs) ∨ ∃ a bs, e.kind = .nc a bs := by
    simp only [Control.succ, hs, Control.dataRd] at hc
    split at hc
    · exact .inr ⟨_, _, ‹_›⟩
    · exact .inl ⟨_, _, ‹_›⟩
    · cases hc
  have hlo := hI.lo; have hhi := hI.hi; have hpm := hI.pm; have hvt := hI.vt
  have hmw := hI.mw
  have hpw : (w0Words ((w0Scan l).2 ++ [e])).pw = (w0Words (w0Scan l).2).pw :=
    w0Words_pw_miss _ _ (fun k hk => by rw [hp]; omega)
  simp only [w0Words] at hlo hhi hpm hvt hmw
  refine invW_gen hI hna hn3 (by rw [hp]; decide) (fun k hk => by rw [hp]; omega) hc
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rcases hk with ⟨a, bs, hk⟩ | ⟨a, bs, hk⟩
  all_goals first
    | (simp only [record, hs, hk]; rw [hpw]; exact funext hI.pw)
    | simp [record, hs, hk, w0Words, w0Last_snoc, hp, w0RdVal, loadVal, hlo, hhi, hpm,
        hvt, hmw]

theorem invW_vote {l : List Event} {d : D} {c' : Control.D} {e : Event} (hI : InvW l d)
    (hs : d.c.site = .vote) (hpc : e.pc = d.c.site.pc)
    (hc : Control.succ P L g w d.c e = some (some c')) :
    InvW (l ++ [e]) (dataNext L d c' e) := by
  have hp : e.pc = 578 := by rw [hpc, hs]; rfl
  have hna : d.c.site ≠ .arrS := by rw [hs]; nofun
  have hn3 : ∀ k : Fin 8, d.c.site ≠ .pld k := fun k => by rw [hs]; nofun
  have hk : ∃ a b c r, e.kind = .voteMode a b c r := by
    simp only [Control.succ, hs] at hc
    split at hc
    · exact ⟨_, _, _, _, ‹_›⟩
    · cases hc
  have hlo := hI.lo; have hhi := hI.hi; have hpm := hI.pm; have hvt := hI.vt
  have hmw := hI.mw
  have hpw : (w0Words ((w0Scan l).2 ++ [e])).pw = (w0Words (w0Scan l).2).pw :=
    w0Words_pw_miss _ _ (fun k hk => by rw [hp]; omega)
  simp only [w0Words] at hlo hhi hpm hvt hmw
  refine invW_gen hI hna hn3 (by rw [hp]; decide) (fun k hk => by rw [hp]; omega) hc
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals obtain ⟨a, b, c, r, hk⟩ := hk
  all_goals first
    | (simp only [record, hs, hk]; rw [hpw]; exact funext hI.pw)
    | simp [record, hs, hk, w0Words, w0Last_snoc, hp, w0VoteOf, hlo, hhi, hpm,
        hmw]

theorem invW_sld {l : List Event} {d : D} {c' : Control.D} {e : Event} {a : Bool} {k : Fin 2}
    (hI : InvW l d) (hs : d.c.site = .sld a k) (hpc : e.pc = d.c.site.pc)
    (hc : Control.succ P L g w d.c e = some (some c')) :
    InvW (l ++ [e]) (dataNext L d c' e) := by
  have hna : d.c.site ≠ .arrS := by rw [hs]; nofun
  have hn3 : ∀ k : Fin 8, d.c.site ≠ .pld k := fun k => by rw [hs]; nofun
  have hk : ∃ x vals y, e.kind = .tc (.ld x vals y) := by
    have : ∀ s, Control.tcLoad e d.c s = some (some c') → ∃ x vals y, e.kind = .tc (.ld x vals y) :=
      fun s h => by
        unfold Control.tcLoad at h; split at h
        · exact ⟨_, _, _, ‹_›⟩
        · cases h
    fin_cases k <;> simp only [Control.succ, hs] at hc <;> exact this _ hc
  have hlo := hI.lo; have hhi := hI.hi; have hpm := hI.pm; have hvt := hI.vt
  have hmw := hI.mw
  simp only [w0Words] at hlo hhi hpm hvt hmw
  obtain ⟨x, vals, y, hk⟩ := hk
  fin_cases k <;> cases a <;>
  · have hp := hpc
    rw [hs] at hp
    simp [Site.pc] at hp
    have hpw : (w0Words ((w0Scan l).2 ++ [e])).pw = (w0Words (w0Scan l).2).pw :=
      w0Words_pw_miss _ _ (fun k hk => by rw [hp]; omega)
    refine invW_gen hI hna hn3 (by rw [hp]; decide) (fun k hk => by rw [hp]; omega) hc
      ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (simp only [record, hs, hk]; rw [hpw]; exact funext hI.pw)
      | simp [record, hs, hk, sldLo, w0Words, w0Last_snoc, hp, w0TcVals, hlo, hhi, hpm, hvt, hmw]

theorem invW_pld {l : List Event} {d : D} {c' : Control.D} {e : Event} {k : Fin 8}
    (hI : InvW l d) (hs : d.c.site = .pld k) (hel : d.c.el < 2) (hpc : e.pc = d.c.site.pc)
    (hc : Control.succ P L g w d.c e = some (some c')) :
    InvW (l ++ [e]) (dataNext L d c' e) := by
  have hna : d.c.site ≠ .arrS := by rw [hs]; nofun
  have hp : e.pc = 477 + 5 * k.val := by rw [hpc, hs]; rfl
  have hk : ∃ a bs, e.kind = .rd a bs := by
    simp only [Control.succ, hs] at hc
    split at hc
    · exact ⟨_, _, ‹_›⟩
    · cases hc
  obtain ⟨a, bs, hk⟩ := hk
  have hrd : (w0RdVal e).isSome = true := by simp [w0RdVal, hk]
  have h1122 : e.pc ≠ w0ArrSPc := by rw [hp]; unfold w0ArrSPc; omega
  have hsc : (w0Scan (l ++ [e])).2 = (w0Scan l).2 ++ [e] := by
    simp [w0Scan_snoc, h1122]
  have hpf : ∀ j : Fin 8, w0Pf ((w0Scan l).2 ++ [e]) j =
      w0Pf (w0Scan l).2 j ++ (if j = k then [e] else []) := fun j => by
    rw [w0Pf_snoc]
    by_cases hj : j = k
    · subst hj; simp [hp, hrd]
    · have : e.pc ≠ 477 + 5 * j.val := fun h => hj (Fin.ext (by omega))
      simp [this, hj]
  have hlo := hI.lo; have hhi := hI.hi; have hpm := hI.pm; have hvt := hI.vt
  have hmw := hI.mw
  have hnot : ∀ p, p ∈ [278, 280, 283, 285, 289, 572, 578] → e.pc ≠ p := fun p hp' h' => by
    rw [hp] at h'; simp at hp'; omega
  have hww : ∀ f, f ∈ ["lo", "hi"] → True := fun _ _ => trivial
  have hlo' : (w0Words ((w0Scan l).2 ++ [e])).lo = (w0Words (w0Scan l).2).lo := by
    unfold w0Words; simp only [w0Last_snoc]
    have := hnot 280; have := hnot 283
    simp_all
  have hhi' : (w0Words ((w0Scan l).2 ++ [e])).hi = (w0Words (w0Scan l).2).hi := by
    unfold w0Words; simp only [w0Last_snoc]
    have := hnot 278; have := hnot 285
    simp_all
  have hmw' : (w0Words ((w0Scan l).2 ++ [e])).mw = (w0Words (w0Scan l).2).mw := by
    unfold w0Words; simp only [w0Last_snoc]
    have := hnot 289
    simp_all
  have hpm' : (w0Words ((w0Scan l).2 ++ [e])).pm = (w0Words (w0Scan l).2).pm := by
    unfold w0Words; simp only [w0Last_snoc]
    have := hnot 572
    simp_all
  have hvt' : (w0Words ((w0Scan l).2 ++ [e])).vt = (w0Words (w0Scan l).2).vt := by
    unfold w0Words; simp only [w0Last_snoc]
    have := hnot 578
    simp_all
  have hpwj : ∀ j : Nat, (w0Words ((w0Scan l).2 ++ [e])).pw j =
      if j = k.val then w0PeerOf (w0Pf (w0Scan l).2 k ++ [e]) else (w0Words (w0Scan l).2).pw j := by
    intro j
    unfold w0Words
    simp only [w0Peer_eq_pf]
    by_cases hj : j < 8
    · have := hpf ⟨j, hj⟩
      simp only [hj, ite_true] at this ⊢
      by_cases hjk : j = k.val
      · subst hjk
        have hjk' : (⟨k.val, hj⟩ : Fin 8) = k := Fin.ext rfl
        rw [hjk'] at this
        rw [this]; simp
      · have hjk' : (⟨j, hj⟩ : Fin 8) ≠ k := fun h => hjk (by rw [← h])
        simp only [hjk, ite_false]
        rw [this]; simp [hjk']
    · have : j ≠ k.val := by omega
      simp [hj, this]
  have hpar := hI.par k
  rw [dataNext_eq hna]
  have hcs : Control.succ P L g w d.c e = some (some (if d.c.el = 0 then
      { d.c with el := 1, a0 := (rebuild 3 bs).toOption.getD (.bits 64 0) }
      else { d.c with el := 0, a0 := .pred false, site :=
        [.pld 1, .pld 2, .pld 3, .pld 4, .pld 5, .pld 6, .pld 7].getD k.val .mst })) := by
    simp only [Control.succ, hs, hk]
    by_cases h0 : d.c.el = 0 <;> simp [h0]
  rw [hcs] at hc
  have hc' := Option.some.inj (Option.some.inj hc)
  subst hc'
  by_cases h0 : d.c.el = 0
  · simp only [h0, ite_true] at hc ⊢
    have hev : (w0Pf (w0Scan l).2 k).length % 2 = 0 := by
      have := hpar.not.mpr (fun h => by omega)
      omega
    refine ⟨?_, ?_, ?_, fun j => ?_, ?_, ?_, fun k' => ?_, fun k' h h1 => ?_⟩
    · simp only [record, hs, hk, h0, ite_true]; rw [hsc, hlo']; exact hlo
    · simp only [record, hs, hk, h0, ite_true]; rw [hsc, hhi']; exact hhi
    · simp only [record, hs, hk, h0, ite_true]; rw [hsc, hmw']; exact hmw
    · simp only [record, hs, hk, h0, ite_true]; rw [hsc, hpwj j]
      by_cases hj : j = k.val
      · simp only [hj, ite_true]
        rw [w0PeerOf_even_snoc _ _ hev]
        have := hI.pw k.val
        simp only [w0Words, w0Peer_eq_pf, k.isLt, ite_true] at this
        exact this
      · simp only [hj, ite_false]; exact hI.pw j
    · simp only [record, hs, hk, h0, ite_true]; rw [hsc, hpm']; exact hpm
    · simp only [record, hs, hk, h0, ite_true]; rw [hsc, hvt']; exact hvt
    · dsimp only; rw [hsc, hpf k']
      by_cases hj : k' = k
      · subst hj; simp [hs]; omega
      · simp only [hj, ite_false, List.append_nil]
        have hf : d.c.site ≠ .pld k' := fun h1 =>
          hj (by rw [hs] at h1; exact (Site.pld.inj h1).symm)
        exact (hI.par k').trans ⟨fun h => absurd h.1 hf, fun h => absurd h.1 hf⟩
    · dsimp only at h h1
      have hkk : k' = k := by rw [hs] at h; exact (Site.pld.inj h).symm
      subst hkk
      refine ⟨e, ?_, ?_⟩
      · rw [hsc, hpf]; simp
      · simp [w0A0, hk]
  · simp only [h0, ite_false] at hc ⊢
    have hel1 : d.c.el = 1 := by omega
    have hodd : (w0Pf (w0Scan l).2 k).length % 2 = 1 := hpar.mpr ⟨hs, hel1⟩
    obtain ⟨e0, hl0, ha0⟩ := hI.a0 k hs hel1
    have hrdv : (w0RdVal e).getD (.pred false) = loadVal bs := by simp [w0RdVal, hk, loadVal]
    have hlb : ∀ b : Blk, (record d.c e b).lo = b.lo ∧ (record d.c e b).hi = b.hi ∧
        (record d.c e b).mw = b.mw ∧ (record d.c e b).pm = b.pm ∧ (record d.c e b).vt = b.vt ∧
        (record d.c e b).pw = fun j => if j = k.val then (d.c.a0, loadVal bs) else b.pw j := by
      intro b; simp [record, hs, hk, h0]
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hlb d.b
    refine ⟨?_, ?_, ?_, fun j => ?_, ?_, ?_, fun k' => ?_, fun k' h h1 => ?_⟩
    · rw [q1, hsc, hlo']; exact hlo
    · rw [q2, hsc, hhi']; exact hhi
    · rw [q3, hsc, hmw']; exact hmw
    · rw [q6, hsc, hpwj j]
      by_cases hj : j = k.val
      · simp only [hj, ite_true]
        rw [w0PeerOf_odd_snoc _ _ _ hodd hl0, hrdv, ha0]
      · simp only [hj, ite_false]; exact hI.pw j
    · rw [q4, hsc, hpm']; exact hpm
    · rw [q5, hsc, hvt']; exact hvt
    · dsimp only; rw [hsc, hpf k']
      by_cases hj : k' = k
      · subst hj; simp; omega
      · simp only [hj, ite_false, List.append_nil]
        have hf : d.c.site ≠ .pld k' := fun h1 =>
          hj (by rw [hs] at h1; exact (Site.pld.inj h1).symm)
        exact (hI.par k').trans ⟨fun h => absurd h.1 hf, fun h => absurd h.2 (by decide)⟩
    · exact absurd h1 (by simp)


theorem w0Words_nil : w0Words [] =
    ⟨[], [], Value.pred false, fun _ => (Value.pred false, Value.pred false), Value.pred false,
      false⟩ := by
  unfold w0Words
  simp [w0Last, w0Peer_eq_pf, w0PeerOf, w0Pf, lastN]

theorem invW_arrS {l : List Event} {d : D} {c' : Control.D} {e : Event} (_hI : InvW l d)
    (hs : d.c.site = .arrS) (hpc : e.pc = d.c.site.pc)
    (hc : Control.succ P L g w d.c e = some (some c')) :
    InvW (l ++ [e]) (dataNext L d c' e) := by
  have hp : e.pc = w0ArrSPc := by rw [hpc, hs]; rfl
  have hsc : (w0Scan (l ++ [e])).2 = [] := by simp [w0Scan_snoc, hp]
  have hsite : c'.site = .bar0 ∨ c'.site = .ebar0 := by
    simp only [Control.succ, hs] at hc
    split at hc
    · cases hc; exact .inl rfl
    · cases hc; exact .inr rfl
  have hn : ∀ k : Fin 8, c'.site ≠ .pld k := fun k h => by
    rcases hsite with h' | h' <;> rw [h'] at h <;> cases h
  simp only [dataNext, hs]
  refine ⟨?_, ?_, ?_, fun j => ?_, ?_, ?_, fun k => ?_, fun k h _ => absurd h (hn k)⟩
  · rw [hsc, w0Words_nil]
  · rw [hsc, w0Words_nil]
  · rw [hsc, w0Words_nil]
  · rw [hsc, w0Words_nil]
  · rw [hsc, w0Words_nil]
  · rw [hsc, w0Words_nil]
  · rw [hsc]; simp [w0Pf, hn k]

/-- **A followed step keeps the invariant.** -/
theorem invW_step {l : List Event} {d : D} {c' : Control.D} {e : Event} (hI : InvW l d)
    (hel : d.c.el < Control.elems d.c.site) (hpc : e.pc = d.c.site.pc)
    (hc : Control.succ P L g w d.c e = some (some c')) :
    InvW (l ++ [e]) (dataNext L d c' e) := by
  by_cases hw : w0Watched d.c.site.pc = true
  · rcases w0Site_watched _ hw with ⟨a, k, hs⟩ | hs | ⟨k, hs⟩ | hs | hs | hs
    · exact invW_sld hI hs hpc hc
    · exact invW_vm hI hs hpc hc
    · refine invW_pld hI hs ?_ hpc hc
      rw [hs] at hel; simpa [Control.elems] using hel
    · exact invW_mld hI hs hpc hc
    · exact invW_vote hI hs hpc hc
    · exact invW_arrS hI hs hpc hc
  · exact invW_unwatched hI hpc (by simpa using hw) hc

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The words of a valid block as extended reals

`W0Ok` (the words a block read are valid rows) turned into the hypotheses of the numeric stages:
the masked word of column `c` reads as `w0A w c` (the high word's number, or `-inf`), the
peer pairs read as `w0PeerF`, the peer maximum as `w0FE`, and `w0A + peer = w0Score`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof

noncomputable section

set_option linter.unusedSimpArgs false

theorem w0F_of_valFloat {v : Value} {r : ℝ} (h : valFloat .f32 v = .ok r) : w0F v = r := by
  simp [w0F, h, Except.toOption]

/-- The masked high word of column `c` as an extended real. -/
@[expose]
def w0A (w : W0Words) (c : Nat) : EReal :=
  if w0Bit w.mw c then ((w0F (w.hi.getD c (.pred false)) : ℝ) : EReal) else ⊥

theorem w0A_lane (w : W0Words) (c : Nat) : ScoreLane (w0A w c) := by
  unfold w0A
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr rfl

theorem w0A_add (w : W0Words) (c : Nat) :
    w0A w c + ((w0PeerF w c : ℝ) : EReal) = w0Score w c := by
  unfold w0A w0Score
  split
  · rw [← EReal.coe_add]
  · rw [EReal.bot_add]

theorem w0Score_lane (w : W0Words) (c : Nat) : ScoreLane (w0Score w c) := by
  rw [← w0A_add]; exact w0s_lane (w0A_lane w c)

theorem w0Bit_eq {w : W0Words} {n : Nat} (hn : n < 2 ^ 32)
    (h : w.mw = .bits 32 (BitVec.ofNat 64 n)) (c : Nat) : w0Bit w.mw c = n.testBit c := by
  rw [h]
  simp only [w0Bit, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

theorem w0_rd_mask {sc : ℝ} {w : W0Words} (hw : W0Ok sc w) {n : Nat} (hn : n < 2 ^ 32)
    (h : w.mw = .bits 32 (BitVec.ofNat 64 n)) {c : Nat} (hc : c < 32) :
    Rd (if n.testBit c = true then w.hi.getD c (.pred false) else w0NegInf) (w0A w c) := by
  unfold w0A
  rw [w0Bit_eq hn h c]
  split
  · obtain ⟨hcl, r, hr⟩ := hw.hi c hc
    rw [w0F_of_valFloat hr]
    exact rd_of_valFloat hcl hr
  · exact rd_negInf

theorem w0_rd_pm {sc : ℝ} {w : W0Words} (hw : W0Ok sc w) : Rd w.pm (w0FE w.pm) := by
  obtain ⟨hc, hf⟩ := hw.pm
  unfold w0FE
  split
  · rename_i h; rw [h]; exact rd_negInf
  · rcases hf with ⟨r, hr⟩ | h
    · rw [w0F_of_valFloat hr]; exact rd_of_valFloat hc hr
    · exact absurd h (by assumption)

theorem w0_pair_is {v : Value} (h1 : W0Fin (splitValue 64 v).1) (h2 : W0Fin (splitValue 64 v).2) :
    W0PairIs v (w0F (splitValue 64 v).1) (w0F (splitValue 64 v).2) := by
  obtain ⟨r, hr⟩ := h1
  obtain ⟨s, hs⟩ := h2
  rw [w0F_of_valFloat hr, w0F_of_valFloat hs]
  exact pairRead_of_reads (V5.Step.readEReal_of_valFloat hr) (V5.Step.readEReal_of_valFloat hs)

theorem w0PeerF_a {w : W0Words} (k : Nat) :
    w0PeerF w (4 * k) = w0F (splitValue 64 (w.pw k).1).1 := by
  simp only [w0PeerF]
  rw [show 4 * k / 4 = k by omega, show 4 * k / 2 % 2 = 0 by omega, show 4 * k % 2 = 0 by omega]
  simp

theorem w0PeerF_b {w : W0Words} (k : Nat) :
    w0PeerF w (4 * k + 1) = w0F (splitValue 64 (w.pw k).1).2 := by
  simp only [w0PeerF]
  rw [show (4 * k + 1) / 4 = k by omega, show (4 * k + 1) / 2 % 2 = 0 by omega,
    show (4 * k + 1) % 2 = 1 by omega]
  simp

theorem w0PeerF_c {w : W0Words} (k : Nat) :
    w0PeerF w (4 * k + 2) = w0F (splitValue 64 (w.pw k).2).1 := by
  simp only [w0PeerF]
  rw [show (4 * k + 2) / 4 = k by omega, show (4 * k + 2) / 2 % 2 = 1 by omega,
    show (4 * k + 2) % 2 = 0 by omega]
  simp

theorem w0PeerF_d {w : W0Words} (k : Nat) :
    w0PeerF w (4 * k + 3) = w0F (splitValue 64 (w.pw k).2).2 := by
  simp only [w0PeerF]
  rw [show (4 * k + 3) / 4 = k by omega, show (4 * k + 3) / 2 % 2 = 1 by omega,
    show (4 * k + 3) % 2 = 1 by omega]
  simp

open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen in
theorem w0c_car_467 (x : BitVec 64) (m l mx sk : Value) :
    lookupD (f_car x m l mx sk) 467 = .bits 32 x := by
  simp [f_car, lookupD, List.lookup]

open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen in
theorem w0c_car_3243 (x : BitVec 64) (m l mx sk : Value) :
    lookupD (f_car x m l mx sk) 3243 = scPair x := by
  simp [f_car, lookupD, List.lookup]

open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen in
theorem w0c_car_2950 (x : BitVec 64) (m l mx sk : Value) :
    lookupD (f_car x m l mx sk) 2950 = m := by
  simp [f_car, lookupD, List.lookup]

open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen in
theorem w0c_car_2955 (x : BitVec 64) (m l mx sk : Value) :
    lookupD (f_car x m l mx sk) 2955 = l := by
  simp [f_car, lookupD, List.lookup]

open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen in
theorem w0c_car_2885 (x : BitVec 64) (m l mx sk : Value) :
    lookupD (f_car x m l mx sk) 2885 = mx := by
  simp [f_car, lookupD, List.lookup]

section
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

/-- The masked words read as the scores of the block. -/
theorem w0b_hM {sc : ℝ} {w : W0Words} (hw : W0Ok sc w) (x : BitVec 64) (m l mx sk : Value)
    (lo : List Value) :
    ∀ c < 32, Rd (lookupD (m_vm x m l mx sk lo w.hi w.mw) (w0mReg c)) (w0A w c) := by
  obtain ⟨n, hn, hmwn⟩ := hw.mask
  have hb4 : ∀ c < 32, (w.hi.getD c (.pred false)).bytes = 4 := fun c hc => (hw.hi c hc).1.1
  intro c hc
  rw [w0c_mask x m l mx sk lo w.hi w.mw hn hmwn hw.hiLen hb4 c hc]
  exact w0_rd_mask hw hn hmwn hc

/-- Facts supplied to a peer sum after reading the two peer pairs. -/
@[expose]
def blockPeerInput (k : Fin 8) (w : W0Words) (x : BitVec 64) (m l mx sk : Value)
    (lo : List Value) : List (Nat × Value) :=
  match k with
  | 0 => s_pld0 x m l mx sk lo w.hi w.mw (w.pw 0)
  | 1 => s_pld1 x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1)
  | 2 => s_pld2 x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2)
  | 3 => s_pld3 x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
  | 4 => s_pld4 x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw 4)
  | 5 => s_pld5 x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3) (w.pw 4) (w.pw 5)
  | 6 => s_pld6 x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6)
  | 7 => s_pld7 x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7)

/-- Register readings at the start of a peer sum window. -/
structure PeerSumRead (k : Fin 8) (V : Nat → Value) (w : W0Words) : Prop where
  joined : pairRead (V (PeerSum.head k)) =
    some (.ok (w0A w (4 * k.val), w0A w (4 * k.val + 1)))
  peer0 : W0PairIs (V (PeerSum.head k + 1)) (w0PeerF w (4 * k.val)) (w0PeerF w (4 * k.val + 1))
  peer1 : W0PairIs (V (PeerSum.head k + 3))
    (w0PeerF w (4 * k.val + 2)) (w0PeerF w (4 * k.val + 3))
  masked : ∀ j, j < 4 → 4 * k.val + 2 + j < 32 →
    Rd (V (PeerSum.source k j)) (w0A w (4 * k.val + 2 + j))

theorem blockPeerReads (k : Fin 8) {sc : ℝ} {w : W0Words} (hw : W0Ok sc w) (x : BitVec 64)
    (m l mx sk : Value) (lo : List Value) :
    PeerSumRead k (lookupD (blockPeerInput k w x m l mx sk lo)) w := by
  let V := lookupD (blockPeerInput k w x m l mx sk lo)
  let M := lookupD (m_vm x m l mx sk lo w.hi w.mw)
  have hjoin : V (PeerSum.head k) =
      joinValue (M (PeerSum.word (4 * k.val))) (M (PeerSum.word (4 * k.val + 1))) := by
    fin_cases k
    exacts [w0c_j0, w0c_j1, w0c_j2, w0c_j3, w0c_j4, w0c_j5, w0c_j6, w0c_j7]
  have hpeer : V (PeerSum.head k + 1) = (w.pw k.val).1 ∧
      V (PeerSum.head k + 3) = (w.pw k.val).2 := by
    fin_cases k
    exacts [w0c_hd_pld0, w0c_hd_pld1, w0c_hd_pld2, w0c_hd_pld3, w0c_hd_pld4,
      w0c_hd_pld5, w0c_hd_pld6, w0c_hd_pld7]
  have hwords : ∀ c < 32, Rd (M (PeerSum.word c)) (w0A w c) :=
    w0b_hM hw x m l mx sk lo
  obtain ⟨pa, pb, pc, pd⟩ := hw.peer k.val k.isLt
  refine PeerSumRead.mk (V := V) ?_ ?_ ?_ ?_
  · rw [hjoin]
    exact pairRead_join (hwords _ (by omega)) (hwords _ (by omega))
  · rw [hpeer.1, w0PeerF_a, w0PeerF_b]
    exact w0_pair_is pa pb
  · rw [hpeer.2, w0PeerF_c, w0PeerF_d]
    exact w0_pair_is pc pd
  · intro j hj hc
    have hcarry : V (PeerSum.source k j) = M (PeerSum.source k j) := by
      fin_cases k
      · interval_cases j <;> exact w0c_toS0 _ (by decide)
      · interval_cases j <;> exact w0c_toS1 _ (by decide)
      · interval_cases j <;> exact w0c_toS2 _ (by decide)
      · interval_cases j <;> exact w0c_toS3 _ (by decide)
      · interval_cases j <;> exact w0c_toS4 _ (by decide)
      · interval_cases j <;> exact w0c_toS5 _ (by decide)
      · interval_cases j <;> exact w0c_toS6 _ (by decide)
      · change 4 * 7 + 2 + j < 32 at hc
        have hj' : j < 2 := by omega
        interval_cases j <;> exact w0c_toS7 _ (by decide)
    rw [hcarry]
    exact hwords _ hc

/-- The valid block supplies all operands of the selected peer-sum window. -/
theorem blockSumCondition (k : Fin 8) {sc : ℝ} {w : W0Words} (hw : W0Ok sc w) (x : BitVec 64)
    (m l mx sk : Value) (lo : List Value) :
    PeerSum.condition k (lookupD (blockPeerInput k w x m l mx sk lo)) := by
  have h := blockPeerReads k hw x m l mx sk lo
  refine sumCondition k _ (w0A w) (w0PeerF w) h.joined (w0A_lane w _) (w0A_lane w _)
    (h.masked 0 (by decide) (by omega)) (h.masked 1 (by decide) (by omega)) h.peer0 h.peer1 ?_
  intro hk
  exact ⟨(h.masked 2 (by decide) (by omega)).1.1, (h.masked 3 (by decide) (by omega)).1.1⟩

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

end
