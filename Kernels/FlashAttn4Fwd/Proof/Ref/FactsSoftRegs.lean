-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsCorrMma
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStoreTrace
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5
import Kernels.FlashAttn4Fwd.Proof.Ref.PrologueV5
import Kernels.FlashAttn4Fwd.Proof.Ref.StoreV5
import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderV5
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5
public import Mathlib.Tactic.IntervalCases

public section

-- ===== from FactsSoftRegs =====
/-! # The softmax registers of the polls and arrivals

At each poll site the address register holds the barrier's shared address and the parity
register the parity of the poll's index (the statistics index `statsIdx` or the score tile
index `tileIdx`); at each arrival site the pointer register holds the leader's barrier through
its `mapa` pointer and the count register `1`; at each load or store site the address register
holds the stage's columns of the access; at the statistics stores the address register holds
the thread's word and the source register the rescale factor or the row sum. Read off the
state's register table (`regTbl`, through `atD_reg`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {L : Launch} {g : Nat} {d : D}

theorem regs_statsW0 {t : TState} (hs : d.site = .statsW 0) (h : AtD L g d t) :
    t.regs 1006 = some (Prologue.sb L (240 + 8 * stOf L g)) ∧
      t.regs 3934 = some (b32 (statsIdx L d % 2)) := by
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs
  subst hs
  exact ⟨regv h 1006 (Prologue.sb L (240 + 8 * stOf L g)),
    regv h 3934 (b32 (statsIdx L ⟨.statsW 0, ii, tt, w, mm, l⟩ % 2))⟩

theorem regs_statsW1 {t : TState} (hs : d.site = .statsW 1) (h : AtD L g d t) :
    t.regs 1974 = some (Prologue.sb L (240 + 8 * stOf L g)) ∧
      t.regs 1975 = some (b32 ((statsIdx L d + 1) % 2)) := by
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs
  subst hs
  exact ⟨regv h 1974 (Prologue.sb L (240 + 8 * stOf L g)),
    regv h 1975 (b32 ((statsIdx L ⟨.statsW 1, ii, tt, w, mm, l⟩ + 1) % 2))⟩

theorem regs_statsW2 {t : TState} (hs : d.site = .statsW 2) (h : AtD L g d t) :
    t.regs 2687 = some (Prologue.sb L (240 + 8 * stOf L g)) ∧
      t.regs 3934 = some (b32 (statsIdx L d % 2)) := by
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs
  subst hs
  exact ⟨regv h 2687 (Prologue.sb L (240 + 8 * stOf L g)),
    regv h 3934 (b32 (statsIdx L ⟨.statsW 2, ii, tt, w, mm, l⟩ % 2))⟩

theorem regs_statsW3 {t : TState} (hs : d.site = .statsW 3) (h : AtD L g d t) :
    t.regs 2700 = some (Prologue.sb L (240 + 8 * stOf L g)) ∧
      t.regs 3934 = some (b32 (statsIdx L d % 2)) := by
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs
  subst hs
  exact ⟨regv h 2700 (Prologue.sb L (240 + 8 * stOf L g)),
    regv h 3934 (b32 (statsIdx L ⟨.statsW 3, ii, tt, w, mm, l⟩ % 2))⟩

theorem regs_sW0 {t : TState} (hs : d.site = .sW false) (h : AtD L g d t) :
    t.regs 1007 = some (Prologue.sb L (128 + 8 * stOf L g)) ∧
      t.regs 3935 = some (b32 (tileIdx L d % 2)) := by
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs
  subst hs
  exact ⟨regv h 1007 (Prologue.sb L (128 + 8 * stOf L g)),
    regv h 3935 (b32 (tileIdx L ⟨.sW false, ii, tt, w, mm, l⟩ % 2))⟩

theorem regs_sW1 {t : TState} (hs : d.site = .sW true) (h : AtD L g d t) :
    t.regs 1980 = some (Prologue.sb L (128 + 8 * stOf L g)) ∧
      t.regs 3935 = some (b32 (tileIdx L d % 2)) := by
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs
  subst hs
  exact ⟨regv h 1980 (Prologue.sb L (128 + 8 * stOf L g)),
    regv h 3935 (b32 (tileIdx L ⟨.sW true, ii, tt, w, mm, l⟩ % 2))⟩

theorem regs_pArr0 {t : TState} (hs : d.site = .pArr false) (h : AtD L g d t) :
    t.regs 405 = some (leadPtr L g (144 + 8 * stOf L g)) ∧
      t.regs 1955 = some (b32 1) := by
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs
  subst hs
  exact ⟨regv h 405 (leadPtr L g (144 + 8 * stOf L g)), regv h 1955 (b32 1)⟩

theorem regs_pArr1 {t : TState} (hs : d.site = .pArr true) (h : AtD L g d t) :
    t.regs 405 = some (leadPtr L g (144 + 8 * stOf L g)) ∧
      t.regs 2668 = some (b32 1) := by
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs
  subst hs
  exact ⟨regv h 405 (leadPtr L g (144 + 8 * stOf L g)), regv h 2668 (b32 1)⟩

theorem regs_p2Arr0 {t : TState} (hs : d.site = .p2Arr false) (h : AtD L g d t) :
    t.regs 406 = some (leadPtr L g (160 + 8 * stOf L g)) ∧
      t.regs 1973 = some (b32 1) := by
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs
  subst hs
  exact ⟨regv h 406 (leadPtr L g (160 + 8 * stOf L g)), regv h 1973 (b32 1)⟩

theorem regs_p2Arr1 {t : TState} (hs : d.site = .p2Arr true) (h : AtD L g d t) :
    t.regs 406 = some (leadPtr L g (160 + 8 * stOf L g)) ∧
      t.regs 2686 = some (b32 1) := by
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs
  subst hs
  exact ⟨regv h 406 (leadPtr L g (160 + 8 * stOf L g)), regv h 2686 (b32 1)⟩

/-- The address register of load site `ld lp c`. -/
theorem regs_ld_addr {t : TState} {lp : Bool} {c : Fin 4} (hs : d.site = .ld lp c)
    (h : AtD L g d t) : t.regs (rLdAddr lp c) = some (b32 (tmem L g (32 * c.val))) := by
  apply atD_reg h
  have hm := ldAddrTbl_mem L g lp c
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs
  subst hs
  cases lp
  · simp only [regTbl, siteTbl, List.mem_append]
    exact .inr (.inl hm)
  · simp only [regTbl, siteTbl, List.mem_append]
    exact .inr (.inl (.inr hm))

/-- The address register of store site `pst lp c`. -/
theorem regs_pst_addr {t : TState} {lp : Bool} {c : Fin 4} (hs : d.site = .pst lp c)
    (h : AtD L g d t) : t.regs (rStAddr lp c) = some (b32 (tmem L g (64 + 16 * c.val))) := by
  apply atD_reg h
  have hm := stAddrTbl_mem L g lp c (le_refl c.val)
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs
  subst hs
  simp only [regTbl, siteTbl, List.mem_append]
  exact .inr (.inr hm)

theorem regs_ldF0 {t : TState} (hs : d.site = .ld false 0) (h : AtD L g d t)
    : t.regs 1094 = some (b32 (tmem L g 0)) := by
  simpa [regs_addr] using regs_ld_addr hs h

theorem regs_ldF1 {t : TState} (hs : d.site = .ld false 1) (h : AtD L g d t)
    : t.regs 1096 = some (b32 (tmem L g 32)) := by
  simpa [regs_addr] using regs_ld_addr hs h

theorem regs_ldF2 {t : TState} (hs : d.site = .ld false 2) (h : AtD L g d t)
    : t.regs 1097 = some (b32 (tmem L g 64)) := by
  simpa [regs_addr] using regs_ld_addr hs h

theorem regs_ldF3 {t : TState} (hs : d.site = .ld false 3) (h : AtD L g d t)
    : t.regs 1095 = some (b32 (tmem L g 96)) := by
  simpa [regs_addr] using regs_ld_addr hs h

theorem regs_ldT0 {t : TState} (hs : d.site = .ld true 0) (h : AtD L g d t)
    : t.regs 2057 = some (b32 (tmem L g 0)) := by
  simpa [regs_addr] using regs_ld_addr hs h

theorem regs_ldT1 {t : TState} (hs : d.site = .ld true 1) (h : AtD L g d t)
    : t.regs 2059 = some (b32 (tmem L g 32)) := by
  simpa [regs_addr] using regs_ld_addr hs h

theorem regs_ldT2 {t : TState} (hs : d.site = .ld true 2) (h : AtD L g d t)
    : t.regs 2060 = some (b32 (tmem L g 64)) := by
  simpa [regs_addr] using regs_ld_addr hs h

theorem regs_ldT3 {t : TState} (hs : d.site = .ld true 3) (h : AtD L g d t)
    : t.regs 2058 = some (b32 (tmem L g 96)) := by
  simpa [regs_addr] using regs_ld_addr hs h

theorem regs_alphaSt {t : TState} (hs : d.site = .alphaSt) (h : AtD L g d t) :
    t.regs 2395 = some (Prologue.sb L (4 * tidOf L g)) ∧ t.regs 513 = some (alphaV L d) := by
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs
  subst hs
  exact ⟨regv h 2395 (Prologue.sb L (4 * tidOf L g)),
    regv h 513 (alphaV L ⟨.alphaSt, ii, tt, w, mm, l⟩)⟩

theorem regs_lSt {t : TState} (hs : d.site = .lSt) (h : AtD L g d t) :
    t.regs 2699 = some (Prologue.sb L (4 * tidOf L g)) ∧ t.regs 3933 = some d.l := by
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs
  subst hs
  exact ⟨regv h 2699 (Prologue.sb L (4 * tidOf L g)), regv h 3933 l⟩

theorem regs_gen {t : TState} {j : Fin 3} (hs : d.site = .gen j) (h : AtD L g d t) :
    t.regs 1017 = some (b32 (kOf L g + 3 + 4 * stOf L g)) := by
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs
  subst hs
  rcases fin3_cases j with rfl | rfl | rfl
  · exact regv h 1017 (b32 (kOf L g + 3 + 4 * stOf L g))
  · exact regv h 1017 (b32 (kOf L g + 3 + 4 * stOf L g))
  · exact regv h 1017 (b32 (kOf L g + 3 + 4 * stOf L g))

theorem regs_pstF0 {t : TState} (hs : d.site = .pst false 0) (h : AtD L g d t)
    : t.regs 1097 = some (b32 (tmem L g 64)) := by
  simpa [regs_addr] using regs_pst_addr hs h

theorem regs_pstF1 {t : TState} (hs : d.site = .pst false 1) (h : AtD L g d t)
    : t.regs 1099 = some (b32 (tmem L g 80)) := by
  simpa [regs_addr] using regs_pst_addr hs h

theorem regs_pstF2 {t : TState} (hs : d.site = .pst false 2) (h : AtD L g d t)
    : t.regs 1095 = some (b32 (tmem L g 96)) := by
  simpa [regs_addr] using regs_pst_addr hs h

theorem regs_pstF3 {t : TState} (hs : d.site = .pst false 3) (h : AtD L g d t)
    : t.regs 1098 = some (b32 (tmem L g 112)) := by
  simpa [regs_addr] using regs_pst_addr hs h

theorem regs_pstT0 {t : TState} (hs : d.site = .pst true 0) (h : AtD L g d t)
    : t.regs 2060 = some (b32 (tmem L g 64)) := by
  simpa [regs_addr] using regs_pst_addr hs h

theorem regs_pstT1 {t : TState} (hs : d.site = .pst true 1) (h : AtD L g d t)
    : t.regs 2062 = some (b32 (tmem L g 80)) := by
  simpa [regs_addr] using regs_pst_addr hs h

theorem regs_pstT2 {t : TState} (hs : d.site = .pst true 2) (h : AtD L g d t)
    : t.regs 2058 = some (b32 (tmem L g 96)) := by
  simpa [regs_addr] using regs_pst_addr hs h

theorem regs_pstT3 {t : TState} (hs : d.site = .pst true 3) (h : AtD L g d t)
    : t.regs 2061 = some (b32 (tmem L g 112)) := by
  simpa [regs_addr] using regs_pst_addr hs h

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from FactsSoftPKeys =====
/-! # The keys of the probability stores

Source `p` of the store of probability columns `64 + 16 c …` holds the pack of the
conversions of the probabilities of keys `32 c + 2 p` (low half) and `32 c + 2 p + 1` (high
half) (`StRegs`). When the scale word, the reference maximum and the words are
single-precision numbers, these are the half-precision values of `p0` in the first tile and of
`p1` in a loop tile (`p0V_read`, `p1V_read`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

/-- The conversion of two numbers is the pair of their halves. -/
theorem cvtV_float (a b : ℝ) :
    cvtV (.float .f32 a) (.float .f32 b) = .pair (.float .f16 b) (.float .f16 a) := by
  rw [cvtV, cvtPairE_of_valFloat valFloat_float valFloat_float]
  rfl

/-- Two pairs join to their pair. -/
theorem join_pairs (a b c e : Value) :
    joinValue (.pair a b) (.pair c e) = .pair (.pair a b) (.pair c e) := rfl

variable {L : Launch} {g : Nat} {d : D} {t : TState} {ta : Nat}

/-- The sources of a probability store are its table registers. -/
theorem pst_srcs {lp : Bool} {c : Fin 4} {ss : List Opnd} {sh : TcShape}
    (hc : kernel.code[(Site.pst lp c).pc]? = some ⟨none, .tcSt ta ss sh⟩) :
    ss = (List.range 16).map fun k => .reg (rSt lp c k) := by
  have h := hc.symm.trans (code_pst lp c)
  simp only [Option.some.injEq, Instr.mk.injEq, Op.tcSt.injEq, true_and] at h
  exact h.2.1

/-- The source registers of a probability store hold its packed halves (`stV`). -/
theorem pst_stV {lp : Bool} {c : Fin 4} {ss : List Opnd} {sh : TcShape}
    (hs : d.site = .pst lp c) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst lp c).pc]? = some ⟨none, .tcSt ta ss sh⟩) :
    ∀ p < 16, ss[p]? = some (.reg (rSt lp c p)) ∧
      t.regs (rSt lp c p) = some (stV L lp d c.val p) := by
  intro p hp
  have hf := atD_fam h
  simp only [FamRegs, hs] at hf
  refine ⟨by rw [pst_srcs hc]; simp [hp], hf.2.1 ⟨p, hp⟩⟩

/-- The packed halves of a store source: the probabilities of keys `32 c + 2 p` and
`32 c + 2 p + 1`. -/
theorem stV_keys (f : Nat → ℝ) {lp : Bool} (hp0 : ∀ j < 128, probV L lp d j = .float .f32 (f j))
    {c p : Nat} (hc : c < 4) (hp : p < 16) :
    stV L lp d c p = .pair (.float .f16 (f (32 * c + 2 * p))) (.float .f16 (f (32 * c + 2 * p + 1)))
    := by
  unfold stV cvtPackV
  rcases Nat.mod_two_eq_zero_or_one p with he | ho
  · simp only [he, ↓reduceIte]
    have e0 : 4 * (8 * c + p / 2) = 32 * c + 2 * p := by omega
    rw [e0, hp0 _ (by omega), hp0 _ (by omega), hp0 _ (by omega), hp0 _ (by omega), cvtV_float,
      cvtV_float, join_pairs, split_pair]
  · simp only [ho, Nat.one_ne_zero, ↓reduceIte]
    have e0 : 4 * (8 * c + p / 2) + 2 = 32 * c + 2 * p := by omega
    have e1 : 4 * (8 * c + p / 2) + 3 = 32 * c + 2 * p + 1 := by omega
    rw [e0, e1, hp0 _ (by omega), hp0 _ (by omega), hp0 _ (by omega), hp0 _ (by omega), cvtV_float,
      cvtV_float, join_pairs, split_pair]

/-- The keys of store site `pst false c`. -/
theorem pst_keys_f {ss : List Opnd} (hsc : ScaleOk L) {x : ℝ} (hm : d.m = .float .f32 x)
    (hwf : WordsF32 d.w) {c : Fin 4} (hs : d.site = .pst false c) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst false c).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r, ss[p]? = some (.reg r) ∧ t.regs r = some (.pair
      (.float .f16 (p0 L d (32 * c.val + 2 * p)))
      (.float .f16 (p0 L d (32 * c.val + 2 * p + 1)))) := by
  intro p hp
  obtain ⟨h1, h2⟩ := pst_stV hs h hc p hp
  refine ⟨_, h1, h2.trans ?_⟩
  rw [stV_keys (L := L) (lp := false) (p0 L d) (fun j hj => p0V_read hsc hm hwf hj) c.isLt hp]

/-- The keys of store site `pst true c`. -/
theorem pst_keys_t {ss : List Opnd} (hsc : ScaleOk L) {x : ℝ} (hm : d.m = .float .f32 x)
    (hwf : WordsF32 d.w) {c : Fin 4} (hs : d.site = .pst true c) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst true c).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r, ss[p]? = some (.reg r) ∧ t.regs r = some (.pair
      (.float .f16 (p1 L d (32 * c.val + 2 * p)))
      (.float .f16 (p1 L d (32 * c.val + 2 * p + 1)))) := by
  intro p hp
  obtain ⟨h1, h2⟩ := pst_stV hs h hc p hp
  refine ⟨_, h1, h2.trans ?_⟩
  rw [stV_keys (L := L) (lp := true) (p1 L d) (fun j hj => p1V_read hsc hm hwf hj) c.isLt hp]

/-- The source registers of a store site hold four-byte values. -/
theorem pst_bytes {ss : List Opnd} {lp : Bool} {c : Fin 4} (hs : d.site = .pst lp c)
    (h : AtD L g d t) (hc : kernel.code[(Site.pst lp c).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r v, ss[p]? = some (.reg r) ∧ t.regs r = some v ∧ v.bytes = 4 := by
  intro p hp
  obtain ⟨h1, h2⟩ := pst_stV hs h hc p hp
  exact ⟨_, _, h1, h2, stV_bytes L lp d c.val p⟩

/-- The keys of store site `pst false 0`. -/
theorem pst_keys_0 {ss : List Opnd} (hsc : ScaleOk L) {x : ℝ} (hm : d.m = .float .f32 x)
    (hwf : WordsF32 d.w) (hs : d.site = .pst false 0) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst false 0).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r, ss[p]? = some (.reg r) ∧ t.regs r = some (.pair
      (.float .f16 (p0 L d (32 * 0 + 2 * p))) (.float .f16 (p0 L d (32 * 0 + 2 * p + 1)))) :=
  pst_keys_f (c := 0) hsc hm hwf hs h hc

/-- The source registers of store site `pst false 0` hold four-byte values. -/
theorem pst_bytes_0 {ss : List Opnd} (hs : d.site = .pst false 0) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst false 0).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r v, ss[p]? = some (.reg r) ∧ t.regs r = some v ∧ v.bytes = 4 :=
  pst_bytes (lp := false) (c := 0) hs h hc

/-- The keys of store site `pst false 1`. -/
theorem pst_keys_1 {ss : List Opnd} (hsc : ScaleOk L) {x : ℝ} (hm : d.m = .float .f32 x)
    (hwf : WordsF32 d.w) (hs : d.site = .pst false 1) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst false 1).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r, ss[p]? = some (.reg r) ∧ t.regs r = some (.pair
      (.float .f16 (p0 L d (32 * 1 + 2 * p))) (.float .f16 (p0 L d (32 * 1 + 2 * p + 1)))) :=
  pst_keys_f (c := 1) hsc hm hwf hs h hc

/-- The source registers of store site `pst false 1` hold four-byte values. -/
theorem pst_bytes_1 {ss : List Opnd} (hs : d.site = .pst false 1) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst false 1).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r v, ss[p]? = some (.reg r) ∧ t.regs r = some v ∧ v.bytes = 4 :=
  pst_bytes (lp := false) (c := 1) hs h hc

/-- The keys of store site `pst false 2`. -/
theorem pst_keys_2 {ss : List Opnd} (hsc : ScaleOk L) {x : ℝ} (hm : d.m = .float .f32 x)
    (hwf : WordsF32 d.w) (hs : d.site = .pst false 2) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst false 2).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r, ss[p]? = some (.reg r) ∧ t.regs r = some (.pair
      (.float .f16 (p0 L d (32 * 2 + 2 * p))) (.float .f16 (p0 L d (32 * 2 + 2 * p + 1)))) :=
  pst_keys_f (c := 2) hsc hm hwf hs h hc

/-- The source registers of store site `pst false 2` hold four-byte values. -/
theorem pst_bytes_2 {ss : List Opnd} (hs : d.site = .pst false 2) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst false 2).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r v, ss[p]? = some (.reg r) ∧ t.regs r = some v ∧ v.bytes = 4 :=
  pst_bytes (lp := false) (c := 2) hs h hc

/-- The keys of store site `pst false 3`. -/
theorem pst_keys_3 {ss : List Opnd} (hsc : ScaleOk L) {x : ℝ} (hm : d.m = .float .f32 x)
    (hwf : WordsF32 d.w) (hs : d.site = .pst false 3) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst false 3).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r, ss[p]? = some (.reg r) ∧ t.regs r = some (.pair
      (.float .f16 (p0 L d (32 * 3 + 2 * p))) (.float .f16 (p0 L d (32 * 3 + 2 * p + 1)))) :=
  pst_keys_f (c := 3) hsc hm hwf hs h hc

/-- The source registers of store site `pst false 3` hold four-byte values. -/
theorem pst_bytes_3 {ss : List Opnd} (hs : d.site = .pst false 3) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst false 3).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r v, ss[p]? = some (.reg r) ∧ t.regs r = some v ∧ v.bytes = 4 :=
  pst_bytes (lp := false) (c := 3) hs h hc

/-- The keys of store site `pst true 0`. -/
theorem pst_keys_4 {ss : List Opnd} (hsc : ScaleOk L) {x : ℝ} (hm : d.m = .float .f32 x)
    (hwf : WordsF32 d.w) (hs : d.site = .pst true 0) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst true 0).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r, ss[p]? = some (.reg r) ∧ t.regs r = some (.pair
      (.float .f16 (p1 L d (32 * 0 + 2 * p))) (.float .f16 (p1 L d (32 * 0 + 2 * p + 1)))) :=
  pst_keys_t (c := 0) hsc hm hwf hs h hc

/-- The source registers of store site `pst true 0` hold four-byte values. -/
theorem pst_bytes_4 {ss : List Opnd} (hs : d.site = .pst true 0) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst true 0).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r v, ss[p]? = some (.reg r) ∧ t.regs r = some v ∧ v.bytes = 4 :=
  pst_bytes (lp := true) (c := 0) hs h hc

/-- The keys of store site `pst true 1`. -/
theorem pst_keys_5 {ss : List Opnd} (hsc : ScaleOk L) {x : ℝ} (hm : d.m = .float .f32 x)
    (hwf : WordsF32 d.w) (hs : d.site = .pst true 1) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst true 1).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r, ss[p]? = some (.reg r) ∧ t.regs r = some (.pair
      (.float .f16 (p1 L d (32 * 1 + 2 * p))) (.float .f16 (p1 L d (32 * 1 + 2 * p + 1)))) :=
  pst_keys_t (c := 1) hsc hm hwf hs h hc

/-- The source registers of store site `pst true 1` hold four-byte values. -/
theorem pst_bytes_5 {ss : List Opnd} (hs : d.site = .pst true 1) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst true 1).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r v, ss[p]? = some (.reg r) ∧ t.regs r = some v ∧ v.bytes = 4 :=
  pst_bytes (lp := true) (c := 1) hs h hc

/-- The keys of store site `pst true 2`. -/
theorem pst_keys_6 {ss : List Opnd} (hsc : ScaleOk L) {x : ℝ} (hm : d.m = .float .f32 x)
    (hwf : WordsF32 d.w) (hs : d.site = .pst true 2) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst true 2).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r, ss[p]? = some (.reg r) ∧ t.regs r = some (.pair
      (.float .f16 (p1 L d (32 * 2 + 2 * p))) (.float .f16 (p1 L d (32 * 2 + 2 * p + 1)))) :=
  pst_keys_t (c := 2) hsc hm hwf hs h hc

/-- The source registers of store site `pst true 2` hold four-byte values. -/
theorem pst_bytes_6 {ss : List Opnd} (hs : d.site = .pst true 2) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst true 2).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r v, ss[p]? = some (.reg r) ∧ t.regs r = some v ∧ v.bytes = 4 :=
  pst_bytes (lp := true) (c := 2) hs h hc

/-- The keys of store site `pst true 3`. -/
theorem pst_keys_7 {ss : List Opnd} (hsc : ScaleOk L) {x : ℝ} (hm : d.m = .float .f32 x)
    (hwf : WordsF32 d.w) (hs : d.site = .pst true 3) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst true 3).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r, ss[p]? = some (.reg r) ∧ t.regs r = some (.pair
      (.float .f16 (p1 L d (32 * 3 + 2 * p))) (.float .f16 (p1 L d (32 * 3 + 2 * p + 1)))) :=
  pst_keys_t (c := 3) hsc hm hwf hs h hc

/-- The source registers of store site `pst true 3` hold four-byte values. -/
theorem pst_bytes_7 {ss : List Opnd} (hs : d.site = .pst true 3) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst true 3).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r v, ss[p]? = some (.reg r) ∧ t.regs r = some v ∧ v.bytes = 4 :=
  pst_bytes (lp := true) (c := 3) hs h hc

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from FactsSoftF16 =====
namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {L : Launch} {g : Nat} {d : D} {t : TState} {ta : Nat} {ss : List Opnd} (hsc : ScaleOk L)
    {x : ℝ} (hm : d.m = .float .f32 x) (hwf : WordsF32 d.w)
include hsc hm hwf


/-- The source registers of store site `pst false 0` hold packed half-precision pairs. -/
theorem pst_pairs_0 (hs : d.site = .pst false 0) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst false 0).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r x y, ss[p]? = some (.reg r) ∧
      t.regs r = some (.pair (.float .f16 x) (.float .f16 y)) := fun p hp => by
  obtain ⟨r, h1, h2⟩ := pst_keys_0 hsc hm hwf hs h hc p hp
  exact ⟨r, _, _, h1, h2⟩


/-- The source registers of store site `pst false 1` hold packed half-precision pairs. -/
theorem pst_pairs_1 (hs : d.site = .pst false 1) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst false 1).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r x y, ss[p]? = some (.reg r) ∧
      t.regs r = some (.pair (.float .f16 x) (.float .f16 y)) := fun p hp => by
  obtain ⟨r, h1, h2⟩ := pst_keys_1 hsc hm hwf hs h hc p hp
  exact ⟨r, _, _, h1, h2⟩


/-- The source registers of store site `pst false 2` hold packed half-precision pairs. -/
theorem pst_pairs_2 (hs : d.site = .pst false 2) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst false 2).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r x y, ss[p]? = some (.reg r) ∧
      t.regs r = some (.pair (.float .f16 x) (.float .f16 y)) := fun p hp => by
  obtain ⟨r, h1, h2⟩ := pst_keys_2 hsc hm hwf hs h hc p hp
  exact ⟨r, _, _, h1, h2⟩


/-- The source registers of store site `pst false 3` hold packed half-precision pairs. -/
theorem pst_pairs_3 (hs : d.site = .pst false 3) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst false 3).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r x y, ss[p]? = some (.reg r) ∧
      t.regs r = some (.pair (.float .f16 x) (.float .f16 y)) := fun p hp => by
  obtain ⟨r, h1, h2⟩ := pst_keys_3 hsc hm hwf hs h hc p hp
  exact ⟨r, _, _, h1, h2⟩


/-- The source registers of store site `pst true 0` hold packed half-precision pairs. -/
theorem pst_pairs_4 (hs : d.site = .pst true 0) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst true 0).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r x y, ss[p]? = some (.reg r) ∧
      t.regs r = some (.pair (.float .f16 x) (.float .f16 y)) := fun p hp => by
  obtain ⟨r, h1, h2⟩ := pst_keys_4 hsc hm hwf hs h hc p hp
  exact ⟨r, _, _, h1, h2⟩


/-- The source registers of store site `pst true 1` hold packed half-precision pairs. -/
theorem pst_pairs_5 (hs : d.site = .pst true 1) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst true 1).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r x y, ss[p]? = some (.reg r) ∧
      t.regs r = some (.pair (.float .f16 x) (.float .f16 y)) := fun p hp => by
  obtain ⟨r, h1, h2⟩ := pst_keys_5 hsc hm hwf hs h hc p hp
  exact ⟨r, _, _, h1, h2⟩


/-- The source registers of store site `pst true 2` hold packed half-precision pairs. -/
theorem pst_pairs_6 (hs : d.site = .pst true 2) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst true 2).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r x y, ss[p]? = some (.reg r) ∧
      t.regs r = some (.pair (.float .f16 x) (.float .f16 y)) := fun p hp => by
  obtain ⟨r, h1, h2⟩ := pst_keys_6 hsc hm hwf hs h hc p hp
  exact ⟨r, _, _, h1, h2⟩


/-- The source registers of store site `pst true 3` hold packed half-precision pairs. -/
theorem pst_pairs_7 (hs : d.site = .pst true 3) (h : AtD L g d t)
    (hc : kernel.code[(Site.pst true 3).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r x y, ss[p]? = some (.reg r) ∧
      t.regs r = some (.pair (.float .f16 x) (.float .f16 y)) := fun p hp => by
  obtain ⟨r, h1, h2⟩ := pst_keys_7 hsc hm hwf hs h hc p hp
  exact ⟨r, _, _, h1, h2⟩


end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from FactsSoftBase =====
/-! # The softmax warps' events

An event of a thread of warps 0 to 7 is fired from a prologue state (of a prologue kind) or from
a softmax state, with the role's run invariant (`Softmax.Counts`), its state invariant, its
concrete state and its site's event (`soft_origin`). From the site events: the thread's
named-barrier events are the start and end barriers (`bar 2, 416`) and the arrivals on its
statistics barrier `w + 3` (count 64), so its ordinal on the statistics barrier is its count of
arrivals there (`soft_barOrd`); its polls are of its stage's credit barrier at a `statsW` site
and of its stage's S-full barrier at a `sW` site, with the parity of the site's register
(`soft_wait`); its arrivals are on the leader's P-ready barriers (`soft_arrive`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5

/-- The only site whose event is an exit is the exit site. -/
theorem ev_exit {L : Launch} {g : Nat} {d : D} {e : Event} (hev : Ev L g d e)
    (hx : e.kind = .exit) : d.site = .exit := by
  obtain ⟨site, i, t, w, m, l⟩ := d
  cases site <;> simp [Ev, hx] at hev ⊢

end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A softmax warp's statistics barrier: `k + 3 + 4 st` is the warp plus three. -/
theorem soft_statsId (L : Launch) (g : Nat) :
    Softmax.kOf L g + 3 + 4 * Softmax.stOf L g = warpOf L g + 3 := by
  simp only [Softmax.kOf, Softmax.stOf]
  omega

/-- The role's trips are the key blocks. -/
theorem soft_trips_eq (hpre : Pre P L mem0) : Softmax.trips L = kvBlocks P := by
  rw [Softmax.trips, kvBlocks, ← skOf_eq hpre]
  rfl

/-- The role's trips are at least one. -/
theorem soft_trips_pos (hpre : Pre P L mem0) : 1 ≤ Softmax.trips L := by
  have := skOf_eq hpre; have := hpre.skPos
  unfold Softmax.trips Work.n Work.sk
  omega

/-- Item `i` exists exactly when its work index is below the item count. -/
theorem soft_lt_items (hpre : Pre P L mem0) {g i : Nat} :
    i < Softmax.items L g ↔ workOf L g i < totOf L := by
  rw [Work.totOf_eq' hpre]
  exact Work.lt_T_iff hpre

/-- The leader CTA's location at offset `off` of the softmax. -/
theorem soft_leadLoc (L : Launch) (g off : Nat) :
    Softmax.leadLoc L g off = ⟨.shared, leadCta (ctaOf L g), L.sharedBase + off⟩ := by
  simp only [Softmax.leadLoc, leadCta, Softmax.sb, Loc.mk.injEq, true_and, and_true]
  omega

/-- **The origin of a softmax thread's event**: a prologue event, or the site event of a
softmax state with the role's run invariant. -/
theorem soft_origin (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hw : warpOf L g < 8) (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    (∃ p, V5.Frame.stateAt (code L) X g k = some (some (.inl p)) ∧ Prologue.ProKind e.kind) ∨
    ∃ (d : Softmax.D) (t : TState) (ins : Instr) (o : Option TState),
      V5.Frame.stateAt (code L) X g k = some (some (.inr (.softmax d))) ∧
      Softmax.Counts L g d ((X.tr g).take k) ∧ Softmax.Inv L g d ∧ Softmax.AtD L g d t ∧
      kernel.code[d.site.pc]? = some ins ∧ Fires d.site.pc (eventTmpl asms L g t ins.op) e o ∧
      Softmax.Ev L g d e := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, o, hσ, hJ, hat, hi, hc, hf⟩ :=
    event_origin_of (fun _ hg => sound hpre hg) hX ht (fun g hg => roleJ_run hpre hg) he hub
  rcases d with p | r
  · refine .inl ⟨p, hσ, ?_⟩
    exact (pro_event hpre hX he hσ (fun f h => hub e.pc f (by rw [← h]))).proKind
  · have hrw := role_warp_run hpre hg
      (V5.Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg) k r hσ
    cases r with
    | softmax d =>
      exact .inr ⟨d, t, ins, o, hσ, hJ, hi, hat, hc, hf, Softmax.site_event hpre hg hat hi hc hf⟩
    | _ => simp only [Role.kind, RoleKind.Warp] at hrw; omega

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- The softmax state of a softmax thread's event of a kind the prologue does not fire. -/
theorem soft_state {g k : Nat} {e : Event} (he : X.get (g, k) = some e) (hw : warpOf L g < 8)
    (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) (hpk : ¬ Prologue.ProKind e.kind) :
    ∃ (d : Softmax.D) (t : TState) (ins : Instr) (o : Option TState),
      V5.Frame.stateAt (code L) X g k = some (some (.inr (.softmax d))) ∧
      Softmax.Counts L g d ((X.tr g).take k) ∧ Softmax.Inv L g d ∧ Softmax.AtD L g d t ∧
      kernel.code[d.site.pc]? = some ins ∧ Fires d.site.pc (eventTmpl asms L g t ins.op) e o ∧
      Softmax.Ev L g d e := by
  rcases soft_origin hpre hX ht he hw hub with ⟨p, -, hk⟩ | h
  · exact absurd hk hpk
  · exact h

/-- **A softmax thread's named-barrier event**: the start or end barrier (`bar 2, 416`), or an
arrival on its statistics barrier `w + 3`. -/
theorem soft_bar {g i pc id : Nat} {cnt : Option Nat} {m : BarMode} (hw : warpOf L g < 8)
    (he : X.get (g, i) = some ⟨pc, .bar id cnt m⟩) :
    (id = 2 ∧ cnt = some 416) ∨ (cnt = some 64 ∧ m = .arrive ∧ id = warpOf L g + 3) := by
  obtain ⟨d, -, -, -, -, -, -, -, -, -, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  have hk := soft_statsId L g
  obtain ⟨site, i, tt, w, mm, l⟩ := d
  cases site <;> simp only [Softmax.Ev, Kind.bar.injEq, reduceCtorEq, exists_false] at hev
  all_goals first
    | exact .inl ⟨hev.1, hev.2.1⟩
    | exact .inr ⟨hev.2.1, hev.2.2, hev.1.trans hk⟩

/-- **The statistics-barrier ordinal of a softmax thread** is its count of arrivals there. -/
theorem soft_barOrd {g : Nat} (hw : warpOf L g < 8) (i : Nat) {id : Nat} (hid : id ≠ 2) :
    barOrd X g i id = barEvents id 64 .arrive ((X.tr g).take i) := by
  unfold barOrd barEvents
  apply List.countP_congr
  intro x hx
  obtain ⟨j, -, hj⟩ := get_of_mem_take hx
  obtain ⟨pc, k⟩ := x
  constructor
  · intro h
    cases k <;> simp only [Execution.isBarId, beq_iff_eq, reduceCtorEq] at h
    rename_i id' cnt m
    subst h
    rcases soft_bar hpre hX ht hw hj with ⟨rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact absurd rfl hid
    · simp [barIs]
  · intro h
    cases k <;> simp only [barIs] at h
    all_goals (try split at h) <;> simp_all [Execution.isBarId]

/-- The statistics-barrier ordinal of a softmax thread is the `gen` count of its state. -/
theorem soft_barOrd_gen {g i : Nat} {d : Softmax.D} (hw : warpOf L g < 8)
    (hc : Softmax.Counts L g d ((X.tr g).take i)) :
    barOrd X g i (warpOf L g + 3) = (Softmax.trips L + 1) * d.i + Softmax.genPos d := by
  rw [soft_barOrd hpre hX ht hw i (by omega), ← soft_statsId, hc.gen]

end

/-- A 32-bit register read of a `b32` word (local copy of the Flow layer's `readBits_b32'`). -/
theorem readBits_b32' {L : Launch} {g : Nat} {t : TState} {r : Nat} {x : Nat}
    (hr : t.regs r = some (b32 x)) :
    readBits L g t 32 (.reg r) = .ok (truncBits 32 (BitVec.ofNat 64 x)) := by
  simp [readBits, readReg, hr, b32, bind, Except.bind, pure, Except.pure]

/-- A poll of the thread's CTA's barrier at `off`, with the parity its register holds. -/
theorem ev_waitPar {g : Nat} {t u : TState} {e : Event} {ins : Instr} {pc p r q off x : Nat}
    (hpre : Pre P L mem0)
    (hc : kernel.code[pc]? = some ⟨none, .mbarWait p r 0 (.reg q) true .cta⟩)
    (hr : t.regs r = some (Prologue.sb L off)) (hq : t.regs q = some (b32 (x % 2)))
    (hoff : off < 1024) (h8 : off % 8 = 0) (hins : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e (some u)) :
    ∃ ok acq sc, e.kind = .wait (Softmax.ownLoc L g off) (x % 2) ok acq sc := by
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  simp only [Prologue.sb] at hr
  obtain ⟨ok, acq, sc, he, -⟩ := fires_wait_at (L := L) (g := g) (A := asms)
    (mbarLoc_b32 (L := L) (g := g) hr (by omega) (by omega)) (readBits_b32' hq) hf
  refine ⟨ok, acq, sc, ?_⟩
  rw [he]
  have hx : x % 2 < 2 := Nat.mod_lt _ (by decide)
  simp only [truncBits, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x % 2 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show x % 2 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show x % 2 < 2 ^ 64 by omega), Nat.mod_mod]
  rfl

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **A softmax thread's exit** is at the exit site. -/
theorem soft_exit_state {g k pc : Nat} (hw : warpOf L g < 8)
    (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    ∃ d : Softmax.D, V5.Frame.stateAt (code L) X g k = some (some (.inr (.softmax d))) ∧
      Softmax.Counts L g d ((X.tr g).take k) ∧ Softmax.Inv L g d ∧ d.site = .exit := by
  obtain ⟨d, t, ins, o, hσ, hc, hi, -, -, -, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  refine ⟨d, hσ, hc, hi, ?_⟩
  exact Softmax.ev_exit hev rfl

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof
-- ===== from FactsSoftEvents =====
/-! # The softmax warps' polls and arrivals

A softmax thread polls its stage's credit barrier at a `statsW` site, with the parity of its
successful polls of the barrier plus one (the register `%r3599` or `%r1975` holds the parity of
the statistics poll index), and its stage's S-full barrier at a `sW` site, with the parity of
its successful polls of it (`%r3600`, the score tile index) (`soft_wait`). It arrives, once
without transaction bytes, on the leader's P-ready barriers of its stage (`soft_arrive`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- An arrival on the leader CTA's barrier at `off`, through its `mapa` pointer: one arrival
without transaction bytes. -/
theorem ev_arriveLead1 {g : Nat} {t u : TState} {e : Event} {ins : Instr} {pc r c off : Nat}
    (hpre : Pre P L mem0) (hg : g < L.threads)
    (hc : kernel.code[pc]? = some ⟨none, .mbarArrive r 0 (.imm 0) (.reg c) true true .cta none⟩)
    (hr : t.regs r = some (Softmax.leadPtr L g off)) (hcnt : t.regs c = some (b32 1))
    (hoff : off < 1024) (h8 : off % 8 = 0) (hins : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e (some u)) :
    ∃ rel sc, e.kind = .arrive (Softmax.leadLoc L g off) 0 1 rel sc := by
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have hcta : g / L.block < L.grid := cta_lt hg
  have hgr := hpre.grid
  have hcl := hpre.cluster
  have hm := mbarClusterLoc_ptr (L := L) (g := g) (t := t) (base := r)
    (cta := 2 * (g / L.block / 2)) (a := L.sharedBase + off) hr hg (by omega)
    (by simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hcl]; omega) (by omega)
    (by omega)
  obtain ⟨rel, sc, he, -⟩ := fires_arrive_at (L := L) (g := g) (A := asms) (cluster := true)
    (by simpa using hm) (rfl : readBits L g t 32 (.imm 0) = _) (readBits_b32' hcnt) hf
  exact ⟨rel, sc, by rw [he]; rfl⟩

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **A softmax thread's poll**: of its stage's credit barrier at a `statsW` site, with the
parity of its successful polls of the barrier plus one, or of its stage's S-full barrier at a
`sW` site, with the parity of its successful polls of it. -/
theorem soft_wait {g i pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (hw : warpOf L g < 8) (he : X.get (g, i) = some ⟨pc, .wait m p ok acq sc⟩) :
    ∃ d : Softmax.D, V5.Frame.stateAt (code L) X g i = some (some (.inr (.softmax d))) ∧
      Softmax.Counts L g d ((X.tr g).take i) ∧ Softmax.Inv L g d ∧ d.site.pc = pc ∧
      ((∃ w, d.site = .statsW w ∧ m = Softmax.ownLoc L g (240 + 8 * Softmax.stOf L g) ∧
          p % 2 = (okPolls m ((X.tr g).take i) + 1) % 2) ∨
        (∃ lp, d.site = .sW lp ∧ m = Softmax.ownLoc L g (128 + 8 * Softmax.stOf L g) ∧
          p % 2 = okPolls m ((X.tr g).take i) % 2)) := by
  obtain ⟨d, t, ins, o, hσ, hc, hi, hat, hcode, hf, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  have hpc : d.site.pc = pc := (fires_pc hf).symm
  have hst : Softmax.stOf L g < 2 := by have := hi.warp; simp only [Softmax.stOf]; omega
  cases o with
  | none => exact absurd (fires_none_ends hf) (by simp [V5.EventEnds])
  | some u =>
  refine ⟨d, hσ, hc, hi, hpc, ?_⟩
  have h4 := hat
  have hs := hc.stats
  have hS := hc.score
  have ht0 := hi.tile0
  have htl := hi.tail
  cases hsd : d.site with
  | statsW w =>
    refine .inl ⟨w, rfl, ?_⟩
    rw [hsd] at hcode hf ht0 htl
    rcases Softmax.fin4_cases w with rfl | rfl | rfl | rfl
    · obtain ⟨h1, h2⟩ := Softmax.regs_statsW0 hsd h4
      obtain ⟨ok', acq', sc', hk⟩ := ev_waitPar hpre Cert.Shard2.code_mbarWait_30 h1 h2 (by omega)
        (by omega) hcode hf
      injection hk with hm hp
      subst hm hp
      refine ⟨rfl, ?_⟩
      rw [hs]
      have := ht0 rfl
      simp [Softmax.statsIdx, Softmax.statsPos, Softmax.Site.inItem, hsd] at this ⊢
      omega
    · obtain ⟨h1, h2⟩ := Softmax.regs_statsW1 hsd h4
      obtain ⟨ok', acq', sc', hk⟩ := ev_waitPar hpre Cert.Shard5.code_mbarWait_32 h1 h2 (by omega)
        (by omega) hcode hf
      injection hk with hm hp
      subst hm hp
      refine ⟨rfl, ?_⟩
      rw [hs]
      have := ht0 rfl
      simp [Softmax.statsIdx, Softmax.statsPos, Softmax.Site.inItem, Softmax.Site.tile0, hsd]
        at this ⊢
      omega
    · obtain ⟨h1, h2⟩ := Softmax.regs_statsW2 hsd h4
      obtain ⟨ok', acq', sc', hk⟩ := ev_waitPar hpre Cert.Shard7.code_mbarWait_34 h1 h2 (by omega)
        (by omega) hcode hf
      injection hk with hm hp
      subst hm hp
      refine ⟨rfl, ?_⟩
      rw [hs]
      simp [Softmax.statsIdx, Softmax.statsPos, Softmax.Site.inItem, Softmax.Site.tile0, hsd]
      omega
    · obtain ⟨h1, h2⟩ := Softmax.regs_statsW3 hsd h4
      obtain ⟨ok', acq', sc', hk⟩ := ev_waitPar hpre Cert.Shard7.code_mbarWait_35 h1 h2 (by omega)
        (by omega) hcode hf
      injection hk with hm hp
      subst hm hp
      refine ⟨rfl, ?_⟩
      rw [hs]
      have := (htl (.inl rfl)).2
      simp [Softmax.statsIdx, Softmax.tailPos, Softmax.Site.inItem, hsd] at this ⊢
      omega
  | sW lp =>
    refine .inr ⟨lp, rfl, ?_⟩
    rw [hsd] at hcode hf ht0
    cases lp
    · obtain ⟨h1, h2⟩ := Softmax.regs_sW0 hsd h4
      obtain ⟨ok', acq', sc', hk⟩ := ev_waitPar hpre Cert.Shard2.code_mbarWait_31 h1 h2 (by omega)
        (by omega) hcode hf
      injection hk with hm hp
      subst hm hp
      refine ⟨rfl, ?_⟩
      rw [hS]
      have := ht0 rfl
      simp [Softmax.tileIdx, Softmax.sPos, hsd, Softmax.Site.tile0Ld, Softmax.Site.tile0,
        Softmax.Site.inTrip] at this ⊢
    · obtain ⟨h1, h2⟩ := Softmax.regs_sW1 hsd h4
      obtain ⟨ok', acq', sc', hk⟩ := ev_waitPar hpre Cert.Shard5.code_mbarWait_33 h1 h2 (by omega)
        (by omega) hcode hf
      injection hk with hm hp
      subst hm hp
      refine ⟨rfl, ?_⟩
      rw [hS]
      simp [Softmax.tileIdx, Softmax.sPos, hsd, Softmax.Site.tile0]
      omega
  | _ => all_goals exfalso; simp [Softmax.Ev, hsd] at hev

/-- **A softmax thread's arrival**: one arrival without transaction bytes, at a `pArr` site on
the leader's P-ready barrier of its stage or at a `p2Arr` site on the leader's second P-ready
barrier of its stage. -/
theorem soft_arrive {g i pc tx cnt : Nat} {m : Loc} {rel : Bool} {sc : MbarScope}
    (hw : warpOf L g < 8) (he : X.get (g, i) = some ⟨pc, .arrive m tx cnt rel sc⟩) :
    ∃ d : Softmax.D, V5.Frame.stateAt (code L) X g i = some (some (.inr (.softmax d))) ∧
      Softmax.Counts L g d ((X.tr g).take i) ∧ Softmax.Inv L g d ∧ d.site.pc = pc ∧
      tx = 0 ∧ cnt = 1 ∧
      ((∃ lp, d.site = .pArr lp ∧ m = Softmax.leadLoc L g (144 + 8 * Softmax.stOf L g)) ∨
        (∃ lp, d.site = .p2Arr lp ∧ m = Softmax.leadLoc L g (160 + 8 * Softmax.stOf L g))) := by
  obtain ⟨d, t, ins, o, hσ, hc, hi, hat, hcode, hf, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  have hg := V5.Frame.lt_of_get hX he
  have hpc : d.site.pc = pc := (fires_pc hf).symm
  have hst : Softmax.stOf L g < 2 := by have := hi.warp; simp only [Softmax.stOf]; omega
  cases o with
  | none => exact absurd (fires_none_ends hf) (by simp [V5.EventEnds])
  | some u =>
  refine ⟨d, hσ, hc, hi, hpc, ?_⟩
  have h4 := hat
  have hin {l : Loc} (h : ∃ rel' sc', Kind.arrive m tx cnt rel sc = Kind.arrive l 0 1 rel' sc') :
      m = l ∧ tx = 0 ∧ cnt = 1 := by
    obtain ⟨_, _, h⟩ := h
    injection h with h1 h2 h3
    exact ⟨h1, h2, h3⟩
  cases hsd : d.site with
  | pArr lp =>
    rw [hsd] at hcode hf
    cases lp
    · obtain ⟨r1, r2⟩ := Softmax.regs_pArr0 hsd h4
      obtain ⟨h1, h2, h3⟩ := hin (ev_arriveLead1 hpre hg Cert.Shard4.code_mbarArrive_10 r1 r2
        (by omega) (by omega) hcode hf)
      exact ⟨h2, h3, .inl ⟨false, rfl, h1⟩⟩
    · obtain ⟨r1, r2⟩ := Softmax.regs_pArr1 hsd h4
      obtain ⟨h1, h2, h3⟩ := hin (ev_arriveLead1 hpre hg Cert.Shard6.code_mbarArrive_12 r1 r2
        (by omega) (by omega) hcode hf)
      exact ⟨h2, h3, .inl ⟨true, rfl, h1⟩⟩
  | p2Arr lp =>
    rw [hsd] at hcode hf
    cases lp
    · obtain ⟨r1, r2⟩ := Softmax.regs_p2Arr0 hsd h4
      obtain ⟨h1, h2, h3⟩ := hin (ev_arriveLead1 hpre hg Cert.Shard5.code_mbarArrive_11 r1 r2
        (by omega) (by omega) hcode hf)
      exact ⟨h2, h3, .inr ⟨false, rfl, h1⟩⟩
    · obtain ⟨r1, r2⟩ := Softmax.regs_p2Arr1 hsd h4
      obtain ⟨h1, h2, h3⟩ := hin (ev_arriveLead1 hpre hg Cert.Shard6.code_mbarArrive_13 r1 r2
        (by omega) (by omega) hcode hf)
      exact ⟨h2, h3, .inr ⟨true, rfl, h1⟩⟩
  | _ => all_goals exfalso; simp [Softmax.Ev, hsd] at hev

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsStoreOut =====
/-! # The output stages' polls and arrivals, over every role

`OutputFacts.staged_poll` and `OutputFacts.free_arrive`: the store warp's polls and arrivals
(`Facts.Store.staged_poll`, `Facts.Store.free_arrive`), and no other role polls a staged barrier
or arrives on a free barrier. An event of a role state is its site's event (`role_event`): the
loader polls ring empty barriers and arrives on ring full barriers (`Loader.wait_fact`,
`Loader.arrive_fact`); the MMA warp polls its sites' barriers and arrives on the peer's handshake
barrier (`wait_ev`, `arrive_ev`); the softmax warps poll the statistics credit and S-full
barriers and arrive on the leader's P-ready barriers (`Softmax.Ev`); the correction warps poll
O-full, free and the last free barrier and arrive on credit, staged and the leader's O-free
barriers (`corr_wait`, `corr_arrive`); the idle warp has no poll or arrival site. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The idle warp has no poll and no arrival site. -/
theorem Idle.site_not_poll (s : Idle.Site) :
    s.pc ∉ Ref.Sites.mbarWait.toList ∧ s.pc ∉ Ref.Sites.mbarArrive.toList := by
  cases s <;> site_decide

/-- **An event of a kind the prologue does not fire, that does not end its thread**, is fired
by a role state with the role's run invariant, and continues. -/
theorem role_event (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hend : ¬ V5.EventEnds e) (hpk : ¬ Prologue.ProKind e.kind) :
    ∃ r t ins u, V5.Frame.stateAt (code L) X g k = some (some (.inr r)) ∧
      roleJ L g (.inr r) ((X.tr g).take k) ∧ (code L g).AtD (.inr r) t ∧
      (code L g).inv (.inr r) ∧ kernel.code[(code L g).pc (.inr r)]? = some ins ∧
      Fires ((code L g).pc (.inr r)) (eventTmpl asms L g t ins.op) e (some u) := by
  obtain ⟨d, t, ins, u, hσ, hJ, hat, hi, hc, hf⟩ :=
    Cross.event_cont hpre hX ht (fun g hg => roleJ_run hpre hg) he hend
  rcases d with p | r
  · exact absurd (pro_event hpre hX he hσ fun f h => hend (.inl ⟨f, h⟩)).proKind hpk
  · exact ⟨r, t, ins, u, hσ, hJ, hat, hi, hc, hf⟩

/-- A Tensor Memory load or store of a shape other than `.32x32b`, or a reducing load. -/
@[expose] def tcOtherShapeOp : Op → Bool
  | .tcLd _ _ sh red => decide (sh ≠ .s32x32b) || red.isSome
  | .tcSt _ _ sh => decide (sh ≠ .s32x32b)
  | _ => false

/-- Every Tensor Memory load and store of the kernel has the shape `.32x32b`. -/
theorem kernel_tc_shape : OpPcsFast kernel.code tcOtherShapeOp [] = true := by
  decide +kernel

/-- The three templates of a `tcgen05.ld` (local copy of the Flow layer's lemma). -/
private theorem eventTmpl_tcLd_cases {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {ds : List Nat} {ta : Nat} {sh : TcShape} :
    eventTmpl A L g t (.tcLd ds ta sh) = tcTmpl L g t (.tcLd ds ta sh) ∨
      eventTmpl A L g t (.tcLd ds ta sh) = (tcTmpl L g t (.tcLd ds ta sh)).thenWaitLd t.pc ∨
      eventTmpl A L g t (.tcLd ds ta sh) = .tc .waitLd { next t with sub := 0 } := by
  simp only [eventTmpl, tcLdTmpl]
  split
  · split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · exact .inl rfl

/-- An event of a load continued at sub-step 1 is an event of the load (local copy). -/
private theorem fires_thenWaitLd {pc q : Nat} {m : Tmpl} {e : Event} {o : Option TState}
    (h : Fires pc (m.thenWaitLd q) e o) : ∃ o', Fires pc m e o' := by
  cases m with
  | tcLd a n k =>
    obtain ⟨vals, hl, he, -⟩ := h
    exact ⟨_, vals, hl, he, rfl⟩
  | _ => exact ⟨o, h⟩

/-- A load template's event has the instruction's shape. -/
theorem fires_tcTmpl_shape {L : Launch} {g : Nat} {t : TState}
    {ds : List Nat} {ta : Nat} {sh : TcShape} {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (tcTmpl L g t (.tcLd ds ta sh)) e o) {a : Nat} {vals : List Value}
    {sh' : TcShape} (he : e.kind = .tc (.ld a vals sh')) : sh' = sh := by
  cases sh <;> simp only [tcTmpl] at hf <;>
    cases ha : readBits L g t 32 (.reg ta) <;>
    simp [ofExec, ha, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hf <;>
    split_ifs at hf <;> simp only [Fires] at hf
  all_goals first
    | (obtain ⟨rfl, -⟩ := hf; simp at he)
    | (obtain ⟨vals', -, rfl, -⟩ := hf
       simp only [Kind.tc.injEq, TcKind.ld.injEq] at he
       exact he.2.2.symm)

/-- A Tensor Memory load's event has the instruction's shape. -/
theorem fires_tcLd_shape {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {ds : List Nat} {ta : Nat} {sh : TcShape} {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.tcLd ds ta sh)) e o) {a : Nat} {vals : List Value}
    {sh' : TcShape} (he : e.kind = .tc (.ld a vals sh')) : sh' = sh := by
  rcases eventTmpl_tcLd_cases (A := A) (L := L) (g := g) (t := t) (ds := ds) (ta := ta)
    (sh := sh) with
    h | h | h <;> rw [h] at hf
  · exact fires_tcTmpl_shape hf he
  · obtain ⟨o', hf⟩ := fires_thenWaitLd hf
    exact fires_tcTmpl_shape hf he
  · obtain ⟨rfl, -⟩ := hf
    cases he

/-- A Tensor Memory store's event has the instruction's shape. -/
theorem fires_tcSt_shape {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {pc : Nat}
    {e : Event} {o : Option TState} {ta a : Nat} {ss : List Opnd} {sh sh' : TcShape}
    {vals : List Value} (hf : Fires pc (eventTmpl A L g t (.tcSt ta ss sh)) e o)
    (hk : e.kind = .tc (.st a vals sh') ∨ e.kind = .tc (.ld a vals sh')) : sh' = sh := by
  have ⟨u, _, hf⟩ : ∃ u, u.regs = t.regs ∧ Fires pc (tcTmpl L g u (.tcSt ta ss sh)) e o := by
    rcases hk with h | h
    · exact fires_tcSt_core hf h (by intro h'; cases h')
    · exact fires_tcSt_core hf h (by intro h'; cases h')
  cases sh <;> simp only [tcTmpl] at hf <;>
    cases ha : readBits L g u 32 (.reg ta) <;> cases hm : ss.mapM (readValue L g u 32) <;>
    simp only [ofExec, ha, hm, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hf <;>
    split_ifs at hf <;> simp only [Fires] at hf <;> rw [hf.1] at hk <;>
    simp only [reduceCtorEq, Kind.tc.injEq, TcKind.st.injEq, or_false] at hk
  all_goals exact hk.2.2.symm

/-- A `tcgen05` data instruction of shape `.32x32b` fires loads and stores of that shape. -/
theorem fires_tc_shape {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {p pc : Nat} {tk : TcKind} {o : Option TState} {a : Nat} {vals : List Value} {sh : TcShape}
    (hf : Fires p (eventTmpl A L g t op) ⟨pc, .tc tk⟩ o)
    (htk : tk = .ld a vals sh ∨ tk = .st a vals sh) (hop : tcOtherShapeOp op = false) :
    sh = .s32x32b := by
  have hd : tcDataOp op = true := fires_tcData_op hf (by rcases htk with rfl | rfl <;> rfl)
  cases op <;> simp only [tcDataOp, Bool.false_eq_true] at hd
  case tcLd ds ta sh0 red =>
    simp only [tcOtherShapeOp, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hop
    obtain ⟨rfl, rfl⟩ := hop
    rcases htk with rfl | rfl
    · exact fires_tcLd_shape hf rfl
    · have := fires_tcSt_op hf rfl
      simp [tcStOp] at this
  case tcSt ta ss sh0 =>
    simp only [tcOtherShapeOp, decide_eq_false_iff_not, not_not] at hop
    subst hop
    rcases htk with rfl | rfl
    · exact fires_tcSt_shape hf (.inr rfl)
    · exact fires_tcSt_shape hf (.inl rfl)
  all_goals
    rcases htk with rfl | rfl
    all_goals
      simp only [eventTmpl, tcTmpl] at hf
      simp [ofExec, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hf
      split_ifs at hf <;> simp [Fires] at hf

/-- **A Tensor Memory load or store event has the shape `.32x32b`**: it is fired by a site's
instruction, and every `tcgen05.ld` and `tcgen05.st` of the kernel has that shape
(`kernel_tc_shape`). -/
theorem tc_shape_of_get (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc : Nat} {tk : TcKind} {a : Nat} {vals : List Value}
    {sh : TcShape} (he : X.get (g, k) = some ⟨pc, .tc tk⟩)
    (htk : tk = .ld a vals sh ∨ tk = .st a vals sh) : sh = .s32x32b := by
  obtain ⟨r, t, ins, u, -, -, -, -, hc, hf⟩ :=
    role_event hpre hX ht he (fun h => by rcases h with ⟨f, h⟩ | h <;> cases h)
      (by simp [Prologue.ProKind])
  cases hop : tcOtherShapeOp ins.op
  · exact fires_tc_shape hf htk hop
  · have := OpPcsFast.mem kernel_tc_shape hc hop
    simp at this

theorem stagedBar_fbar (L : Launch) (c : Nat) {st : Nat} (hst : st < 2) :
    stagedBar L c st = FBar.loc L c (.oStaged ⟨st, hst⟩) :=
  stagedBar_eq L c ⟨st, hst⟩

theorem freeBar_fbar (L : Launch) (c : Nat) {st : Nat} (hst : st < 2) :
    freeBar L c st = FBar.loc L c (.oFree ⟨st, hst⟩) :=
  freeBar_eq L c ⟨st, hst⟩

/-- **Every poll of a staged barrier is a store lane's of the barrier's CTA**, with the parity
of its earlier successful polls of the barrier; a poll acquires. -/
theorem OutputFacts_staged_poll (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
      st < 2 → X.get (g, i) = some ⟨pc, .wait (stagedBar L c st) p ok acq sc⟩ →
        warpOf L g = 13 ∧ c = ctaOf L g ∧
        p % 2 = okPolls (stagedBar L c st) ((X.tr g).take i) % 2 ∧ (ok = true → acq = true) := by
  intro g i pc p c st ok acq sc hg hst he
  obtain ⟨r, t, ins, u, hσ, hJ, hat, hi, hc, hf⟩ :=
    role_event hpre hX ht he (fun h => by rcases h with ⟨f, h⟩ | h <;> cases h) (fun h => h)
  have hw := Cross.role_of_state hpre hX hg hσ
  have hk : (⟨pc, .wait (stagedBar L c st) p ok acq sc⟩ : Event).kind =
      .wait (stagedBar L c st) p ok acq sc := rfl
  cases r with
  | store d => exact Facts.Store.staged_poll hpre hX ht hg hw hst he
  | loader d =>
    exfalso
    obtain ⟨b, hb, hm, -⟩ := Loader.wait_fact hpre hg hJ hi
      hat hc hf hk
    rw [stagedBar_fbar L c hst] at hm
    obtain ⟨rfl, -⟩ := FBar.loc_inj hm
    simp [FBar.isEmpty] at hb
  | mma d =>
    exfalso
    obtain ⟨B, hpb, hm, -⟩ := wait_ev (Mma.site_event hpre hg hat hi hc hf) hk
    rw [stagedBar_fbar L c hst] at hm
    obtain ⟨hB, -⟩ := FBar.loc_inj hm
    subst hB
    obtain ⟨site, i, tt, base⟩ := d
    cases site <;> simp [Mma.pollBar] at hpb
  | softmax d =>
    exfalso
    have hev := Softmax.site_event hpre hg hat hi hc hf
    have hw8 := hi.warp
    obtain ⟨site, i', tt, sc', m', l'⟩ := d
    cases site <;> simp [Softmax.Ev, stagedBar, Softmax.stOf, Softmax.sb] at hev <;> omega
  | corr d =>
    exfalso
    obtain ⟨hw8, hw12⟩ := hw
    obtain ⟨d', -, -, -, -, h⟩ := corr_wait hpre hX ht hw8 hw12 he
    rcases h with ⟨st', -, hm, -⟩ | ⟨st', -, hm, -⟩ | ⟨-, hm, -⟩ <;>
      simp only [stagedBar, Correction.ownLoc, Correction.sb, Loc.mk.injEq] at hm <;> omega
  | idle s =>
    exfalso
    obtain ⟨p', b, off, par, sc0, hop, -⟩ := fires_wait_flags hf hk
    exact (Idle.site_not_poll s.site).1 (OpPcsFast.mem kernel_poll_pcs hc (by rw [hop]; rfl))

/-- **Every arrival on a free barrier is a store lane's of the barrier's CTA**: one release
arrival without transaction bytes, after more successful polls of the stage's staged barrier
than its earlier free arrivals of the stage. -/
theorem OutputFacts_free_arrive (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
      st < 2 → X.get (g, i) = some ⟨pc, .arrive (freeBar L c st) tx cnt rel sc⟩ →
        warpOf L g = 13 ∧ c = ctaOf L g ∧ tx = 0 ∧ cnt = 1 ∧ rel = true ∧
        arrivals (freeBar L c st) ((X.tr g).take i) + 1 ≤
          okPolls (stagedBar L c st) ((X.tr g).take i) := by
  intro g i pc tx cnt c st rel sc hg hst he
  obtain ⟨r, t, ins, u, hσ, hJ, hat, hi, hc, hf⟩ :=
    role_event hpre hX ht he (fun h => by rcases h with ⟨f, h⟩ | h <;> cases h) (fun h => h)
  have hw := Cross.role_of_state hpre hX hg hσ
  have hk : (⟨pc, .arrive (freeBar L c st) tx cnt rel sc⟩ : Event).kind =
      .arrive (freeBar L c st) tx cnt rel sc := rfl
  cases r with
  | store d => exact Facts.Store.free_arrive hpre hX ht hg hw hst he
  | loader d =>
    exfalso
    obtain ⟨b, hb, hm, -⟩ := Loader.arrive_fact hpre hg hJ hi
      hat hc hf hk
    rw [freeBar_fbar L c hst] at hm
    obtain ⟨rfl, -⟩ := FBar.loc_inj hm
    simp [FBar.isFull] at hb
  | mma d =>
    exfalso
    obtain ⟨-, hm, -⟩ := arrive_ev (Mma.site_event hpre hg hat hi hc hf) hk
    rw [freeBar_fbar L c hst] at hm
    exact absurd (FBar.loc_inj hm).1 (by simp)
  | softmax d =>
    exfalso
    have hev := Softmax.site_event hpre hg hat hi hc hf
    obtain ⟨site, i', tt, sc', m', l'⟩ := d
    have hw8 := hi.warp
    cases site <;> simp [Softmax.Ev, freeBar, Softmax.stOf, Softmax.sb] at hev <;> omega
  | corr d =>
    exfalso
    obtain ⟨hw8, hw12⟩ := hw
    obtain ⟨-, -, d', -, -, -, -, h⟩ := corr_arrive hpre hX ht hw8 hw12 he
    rcases h with ⟨a, -, hm⟩ | ⟨st', -, hm⟩ | ⟨st', -, hm⟩ <;>
      simp only [freeBar, Correction.ownLoc, Correction.leadLoc, Correction.sb,
        Loc.mk.injEq] at hm <;> omega
  | idle s =>
    exfalso
    obtain ⟨b, off, tx', c', cl, sc0, st', hop, -⟩ := fires_arrive_flags hf hk
    exact (Idle.site_not_poll s.site).2 (OpPcsFast.mem kernel_arrive_pcs hc (by rw [hop]; rfl))

end
end PTX.Kernels.FlashAttn4Fwd.Proof
-- ===== from FactsSoftSync =====
/-! # The softmax warps' statistics barriers, credits, S-full polls and P-ready arrivals

From the site events and `Softmax.Counts`: a softmax thread's events on its statistics barrier
are its named-barrier arrivals at the `gen` sites, each after one more successful credit poll
than earlier arrivals (`Softmax.credit`); its polls carry the parity of their counts
(`soft_wait`); its P-ready arrival of a tile follows the tile's S-full poll; at its exit it has
made the counted events of every item of its cluster. No other role polls a credit or S-full
barrier (`soft_obj_poll`: the loader polls ring empty barriers, the MMA warp its sites'
barriers, the store warp the staged barriers, the correction warps the O-full and free
barriers, the idle warp nothing). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A credit or S-full barrier: an object only softmax threads poll. -/
@[expose] def SoftPollObj (L : Launch) (m : Loc) : Prop :=
  ∃ c st, st < 2 ∧ (m = statsBar L c st ∨ m = sFullBar L c st)

theorem softPollObj_fbar {L : Launch} {m : Loc} (h : SoftPollObj L m) :
    ∃ c b, m = FBar.loc L c b ∧ ((∃ st, b = .stats st) ∨ ∃ st, b = .sFull st) := by
  obtain ⟨c, st, hst, rfl | rfl⟩ := h
  · exact ⟨c, .stats ⟨st, hst⟩, statsBar_eq L c ⟨st, hst⟩, .inl ⟨_, rfl⟩⟩
  · exact ⟨c, .sFull ⟨st, hst⟩, sFullBar_eq L c ⟨st, hst⟩, .inr ⟨_, rfl⟩⟩

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **Only softmax threads poll a credit or S-full barrier.** -/
theorem soft_obj_poll {g i pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (hg : g < L.threads) (he : X.get (g, i) = some ⟨pc, .wait m p ok acq sc⟩)
    (hm : SoftPollObj L m) : warpOf L g < 8 := by
  obtain ⟨r, t, ins, u, hσ, hJ, hat, hi, hc, hf⟩ :=
    role_event hpre hX ht he (fun h => by rcases h with ⟨f, h⟩ | h <;> cases h) (fun h => h)
  have hw := Cross.role_of_state hpre hX hg hσ
  have hk : (⟨pc, .wait m p ok acq sc⟩ : Event).kind = .wait m p ok acq sc := rfl
  obtain ⟨c, b, hmb, hb⟩ := softPollObj_fbar hm
  cases r with
  | softmax d => exact hi.warp
  | store d =>
    exfalso
    obtain ⟨st0, -, hm', -⟩ := Store.ev_wait (Store.shapeT hpre hg hat hi hc hf)
    rw [hm', Store.stagedAt_eq, stagedBar_fbar L _ st0.isLt] at hmb
    obtain ⟨rfl, -⟩ := FBar.loc_inj hmb
    rcases hb with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | loader d =>
    exfalso
    obtain ⟨b', hb', hm', -⟩ := Loader.wait_fact hpre hg hJ hi
      hat hc hf hk
    rw [hmb] at hm'
    obtain ⟨rfl, -⟩ := FBar.loc_inj hm'
    rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [FBar.isEmpty] at hb'
  | mma d =>
    exfalso
    obtain ⟨B, hpb, hm', -⟩ := wait_ev (Mma.site_event hpre hg hat hi hc hf) hk
    rw [hmb] at hm'
    obtain ⟨hB, -⟩ := FBar.loc_inj hm'
    obtain ⟨site, i, tt, base⟩ := d
    rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> subst hB <;> cases site <;> simp [Mma.pollBar] at hpb
  | corr d =>
    exfalso
    obtain ⟨hw8, hw12⟩ := hw
    obtain ⟨d', -, -, -, -, h⟩ := corr_wait hpre hX ht hw8 hw12 he
    obtain ⟨c', st', hst', hm'⟩ := hm
    rcases hm' with rfl | rfl <;>
      rcases h with ⟨st, -, hm, -⟩ | ⟨st, -, hm, -⟩ | ⟨-, hm, -⟩ <;>
      simp only [statsBar, sFullBar, Correction.ownLoc, Correction.sb, Loc.mk.injEq] at hm <;>
      omega
  | idle s =>
    exfalso
    obtain ⟨p', b', off, par, sc0, hop, -⟩ := fires_wait_flags hf hk
    exact (Idle.site_not_poll s.site).1 (OpPcsFast.mem kernel_poll_pcs hc (by rw [hop]; rfl))

/-- **`StatsFacts.bar_form`, softmax part.** -/
theorem Facts.Soft.bar_form {g i pc id : Nat} {cnt : Option Nat} {m : BarMode}
    (hw : warpOf L g < 8) (he : X.get (g, i) = some ⟨pc, .bar id cnt m⟩) :
    (id = 2 ∧ cnt = some 416) ∨
      (cnt = some 64 ∧ ((warpOf L g < 8 ∧ id = warpOf L g + 3 ∧ m = .arrive) ∨
        (8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ (id = warpOf L g - 5 ∨ id = warpOf L g - 1) ∧
          m = .sync))) := by
  rcases soft_bar hpre hX ht hw he with h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨h1, .inl ⟨hw, h3, h2⟩⟩

/-- **`StatsFacts.soft_credit`**: a softmax thread's event on its statistics barrier follows one
more successful credit poll of its stage than its earlier events on the barrier. -/
theorem StatsFacts_soft_credit {g i pc id : Nat} {cnt : Option Nat} {m : BarMode}
    (_hg : g < L.threads) (hw : warpOf L g < 8) (he : X.get (g, i) = some ⟨pc, .bar id cnt m⟩)
    (hid : id ≠ 2) :
    okPolls (statsBar L (ctaOf L g) (warpOf L g / 4)) ((X.tr g).take i) =
      barOrd X g i id + 1 := by
  rcases soft_bar hpre hX ht hw he with ⟨h, -⟩ | ⟨-, -, rfl⟩
  · exact absurd h hid
  obtain ⟨d, t, ins, o, -, hc, hi, -, -, -, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  rw [soft_barOrd hpre hX ht hw i (by omega)]
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  cases site <;> simp only [Softmax.Ev, Kind.bar.injEq, reduceCtorEq, exists_false] at hev
  · omega
  case gen j =>
    have h := Softmax.credit hi hc j rfl
    rw [soft_statsId] at h
    show okPolls (Softmax.ownLoc L g (240 + 8 * Softmax.stOf L g)) _ = _
    rw [← h]
  · omega

end

/-- The S-full polls of the generation `(n + 1) i + r` of an item. -/
theorem genTiles_item (n i r : Nat) (hr : r ≤ n) :
    genTiles n ((n + 1) * i + r) = n * i + min (r + 1) n := by
  unfold genTiles
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.mul_add_mod,
    Nat.mod_eq_of_lt (by omega)]
  simp

/-- The softmax thread's credit barrier. -/
theorem soft_statsBar (L : Launch) (g : Nat) :
    statsBar L (ctaOf L g) (warpOf L g / 4) = Softmax.ownLoc L g (240 + 8 * Softmax.stOf L g) :=
  rfl

/-- The softmax thread's S-full barrier. -/
theorem soft_sFullBar (L : Launch) (g : Nat) :
    sFullBar L (ctaOf L g) (warpOf L g / 4) = Softmax.ownLoc L g (128 + 8 * Softmax.stOf L g) :=
  rfl

/-- The softmax thread's P-ready barrier of the leader. -/
theorem soft_pReadyBar (L : Launch) (g : Nat) :
    pReadyBar L (leadCta (ctaOf L g)) (warpOf L g / 4) =
      Softmax.leadLoc L g (144 + 8 * Softmax.stOf L g) := by
  rw [soft_leadLoc]; rfl

/-- The softmax thread's second P-ready barrier of the leader. -/
theorem soft_pReady2Bar (L : Launch) (g : Nat) :
    pReady2Bar L (leadCta (ctaOf L g)) (warpOf L g / 4) =
      Softmax.leadLoc L g (160 + 8 * Softmax.stOf L g) := by
  rw [soft_leadLoc]; rfl

/-- The softmax's S-full polls are sites of the cluster-scope assumption. -/
theorem soft_sW_cluster (lp : Bool) : (Softmax.Site.sW lp).pc ∈ Assumptions.clusterMbarSites := by
  cases lp <;> decide

/-- The softmax's remote arrivals are sites of the cluster-scope assumption. -/
theorem soft_arr_cluster (lp : Bool) : (Softmax.Site.pArr lp).pc ∈ Assumptions.clusterMbarSites ∧
    (Softmax.Site.p2Arr lp).pc ∈ Assumptions.clusterMbarSites := by
  cases lp <;> decide

/-- The successor of a softmax state along its event. -/
theorem soft_succ {g k : Nat} {d : Softmax.D} {e : Event}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.softmax d))))
    (he : X.get (g, k) = some e) :
    V5.Frame.stateAt (code L) X g (k + 1) =
      (Softmax.next L g d e).map (Option.map (.inr ∘ .softmax)) := by
  have he' : (X.tr g)[k]? = some e := he
  rw [V5.Frame.stateAt_succ he', hσ]
  rfl

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **`StatsFacts.credit_poll`**: a poll of a credit barrier is a softmax thread's of the
barrier's CTA and stage, with the parity of its earlier successful polls plus one; it
acquires. -/
theorem StatsFacts_credit_poll {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}
    (hg : g < L.threads) (hst : st < 2)
    (he : X.get (g, i) = some ⟨pc, .wait (statsBar L c st) p ok acq sc⟩) :
    warpOf L g < 8 ∧ warpOf L g / 4 = st ∧ c = ctaOf L g ∧
      p % 2 = (okPolls (statsBar L c st) ((X.tr g).take i) + 1) % 2 ∧
      (ok = true → acq = true) := by
  have hw := soft_obj_poll hpre hX ht hg he ⟨c, st, hst, .inl rfl⟩
  obtain ⟨d, -, -, -, -, h⟩ := soft_wait hpre hX ht hw he
  have hat := Static.wait_attr hX he
  have : Softmax.stOf L g = warpOf L g / 4 := rfl
  rcases h with ⟨w, -, hm, hp⟩ | ⟨lp, -, hm, -⟩
  · have hm' := hm
    simp only [statsBar, Softmax.ownLoc, Softmax.sb, Loc.mk.injEq] at hm'
    obtain ⟨-, hc, hoff⟩ := hm'
    refine ⟨hw, ?_, hc, hp, fun _ => hat.1⟩
    have : Softmax.stOf L g = warpOf L g / 4 := rfl
    omega
  · simp only [statsBar, Softmax.ownLoc, Softmax.sb, Loc.mk.injEq] at hm
    omega

/-- **`SFullFacts.s_poll`**: a poll of an S-full barrier is a softmax thread's of the barrier's
CTA and stage, with the parity of its earlier successful polls; a successful one acquires at
cluster scope. -/
theorem SFullFacts_s_poll {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}
    (hg : g < L.threads) (hst : st < 2)
    (he : X.get (g, i) = some ⟨pc, .wait (sFullBar L c st) p ok acq sc⟩) :
    ctaOf L g = c ∧ warpOf L g < 8 ∧ warpOf L g / 4 = st ∧
      p % 2 = okPolls (sFullBar L c st) ((X.tr g).take i) % 2 ∧
      (ok = true → acq = true ∧ sc = .cluster) := by
  have hw := soft_obj_poll hpre hX ht hg he ⟨c, st, hst, .inr rfl⟩
  obtain ⟨d, -, -, -, hpc, h⟩ := soft_wait hpre hX ht hw he
  have hat := Static.wait_attr hX he
  have : Softmax.stOf L g = warpOf L g / 4 := rfl
  rcases h with ⟨w, -, hm, -⟩ | ⟨lp, hs, hm, hp⟩
  · simp only [sFullBar, Softmax.ownLoc, Softmax.sb, Loc.mk.injEq] at hm
    omega
  · have hm' := hm
    simp only [sFullBar, Softmax.ownLoc, Softmax.sb, Loc.mk.injEq] at hm'
    obtain ⟨-, hc, hoff⟩ := hm'
    refine ⟨hc.symm, hw, ?_, hp, fun _ => ⟨hat.1, hat.2 ?_⟩⟩
    · have : Softmax.stOf L g = warpOf L g / 4 := rfl
      omega
    · rw [← hpc, hs]
      exact soft_sW_cluster lp

/-- **`PReadyFacts.p_arrive`, softmax part.** -/
theorem Facts.Soft.p_arrive {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}
    (hw : warpOf L g < 8) (hst : st < 2)
    (he : X.get (g, i) = some ⟨pc, .arrive (pReadyBar L c st) tx cnt rel sc⟩) :
    leadCta (ctaOf L g) = c ∧
      ((warpOf L g < 8 ∧ warpOf L g / 4 = st) ∨ (8 ≤ warpOf L g ∧ warpOf L g < 12)) ∧
      tx = 0 ∧ cnt = 1 ∧ rel = true ∧ sc = .cluster := by
  obtain ⟨d, -, -, -, hpc, htx, hcnt, h⟩ := soft_arrive hpre hX ht hw he
  have hat := Static.arrive_attr hX he
  have : Softmax.stOf L g = warpOf L g / 4 := rfl
  rcases h with ⟨lp, hs, hm⟩ | ⟨lp, -, hm⟩
  · simp only [pReadyBar, Softmax.leadLoc, Softmax.sb, Loc.mk.injEq] at hm
    refine ⟨by simp only [leadCta]; omega, .inl ⟨hw, ?_⟩, htx, hcnt, hat.1, hat.2 ?_⟩
    · have : Softmax.stOf L g = warpOf L g / 4 := rfl
      omega
    · rw [← hpc, hs]
      exact (soft_arr_cluster lp).1
  · simp only [pReadyBar, Softmax.leadLoc, Softmax.sb, Loc.mk.injEq] at hm
    omega

/-- **`RouteFacts.soft_p`**: a softmax arrival on its stage's P-ready barrier follows its S-full
poll of the tile. -/
theorem RouteFacts_soft_p {g i pc tx cnt : Nat} {rel : Bool} {sc : MbarScope}
    (_hg : g < L.threads) (hw : warpOf L g < 8)
    (he : X.get (g, i) = some ⟨pc,
      .arrive (pReadyBar L (leadCta (ctaOf L g)) (warpOf L g / 4)) tx cnt rel sc⟩) :
    pArr L X g (warpOf L g / 4) i + 1 ≤ sPolls L X g (warpOf L g / 4) i := by
  obtain ⟨d, -, hc, hi, -, -, -, h⟩ := soft_arrive hpre hX ht hw he
  unfold pArr sPolls
  rw [soft_pReadyBar, soft_sFullBar, hc.pReady, hc.score]
  have ht0 := hi.tile0
  rcases h with ⟨lp, hs, -⟩ | ⟨lp, -, hm⟩
  · obtain ⟨site, ii, tt, w, mm, l⟩ := d
    simp only at hs ht0 ⊢
    subst hs
    cases lp <;>
      simp [Softmax.pPos, Softmax.sPos, Softmax.tileNo, Softmax.Site.tile0,
        Softmax.Site.inTrip, Softmax.Site.tile0Ld, Softmax.Site.afterP] at ht0 ⊢
    omega
  · rw [← soft_pReady2Bar] at hm
    simp only [pReadyBar, pReady2Bar, Loc.mk.injEq] at hm
    omega

/-- **`ExitFacts.soft_exit`**: at its exit a softmax thread has polled its stage's S-full
barrier for every score tile of an item of its cluster. -/
theorem ExitFacts_soft_exit {g k pc u : Nat} (_hg : g < L.threads) (hw : warpOf L g < 8)
    (he : X.get (g, k) = some ⟨pc, .exit⟩) (hu : workOf L g (u / kvBlocks P) < totOf L) :
    u < okPolls (sFullBar L (ctaOf L g) (warpOf L g / 4)) ((X.tr g).take k) := by
  obtain ⟨d, -, hc, hi, hs⟩ := soft_exit_state hpre hX ht hw he
  rw [soft_sFullBar, hc.score]
  have hti := (hi.tail (.inr (.inr hs))).1
  have hu' := (soft_lt_items hpre).mpr hu
  have hn := soft_trips_pos hpre
  rw [soft_trips_eq hpre] at hn ⊢
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs hti ⊢
  subst hs hti
  simp only [Softmax.sPos, Softmax.Site.tile0Ld, Softmax.Site.tile0, Softmax.Site.inTrip,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [Nat.div_lt_iff_lt_mul (by omega)] at hu'
  rw [Nat.mul_comm]
  exact hu'

/-- **`OlderFacts.soft_stats_exit`**: at its exit a softmax thread has made `kvBlocks + 1`
arrivals on its statistics barrier per item of its cluster. -/
theorem OlderFacts_soft_stats_exit {g k pc u : Nat} (_hg : g < L.threads) (hw : warpOf L g < 8)
    (he : X.get (g, k) = some ⟨pc, .exit⟩) (hu : workOf L g u < totOf L) :
    (kvBlocks P + 1) * (u + 1) ≤ barOrd X g k (warpOf L g + 3) := by
  obtain ⟨d, -, hc, hi, hs⟩ := soft_exit_state hpre hX ht hw he
  rw [soft_barOrd_gen hpre hX ht hw hc, ← soft_trips_eq hpre]
  have hti := (hi.tail (.inr (.inr hs))).1
  have hu' := (soft_lt_items hpre).mpr hu
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs hti ⊢
  subst hs hti
  simp only [Softmax.genPos, Softmax.Site.tile0, Softmax.Site.inTrip, Bool.false_eq_true,
    Bool.or_self, reduceCtorEq, decide_false, ↓reduceIte, Nat.add_zero]
  exact Nat.mul_le_mul_left _ hu'

/-- The S-full polls before an arrival on the statistics barrier are those before the event
preceding it. -/
theorem soft_gen_prev {g a : Nat} {e : Event} {d : Softmax.D} {j : Fin 3} (hw : warpOf L g < 8)
    (he : X.get (g, a) = some e)
    (hσ : V5.Frame.stateAt (code L) X g (a + 1) = some (some (.inr (.softmax d))))
    (hs : d.site = .gen j) :
    okPolls (sFullBar L (ctaOf L g) (warpOf L g / 4)) ((X.tr g).take (a + 1)) =
      okPolls (sFullBar L (ctaOf L g) (warpOf L g / 4)) ((X.tr g).take a) := by
  have he' : (X.tr g)[a]? = some e := he
  rw [List.take_add_one, he', Option.toList_some, okPolls_snoc]
  suffices h : okPoll (sFullBar L (ctaOf L g) (warpOf L g / 4)) e = false by simp [h]
  obtain ⟨epc, ek⟩ := e
  cases ek with
  | wait m p ok acq sc =>
    cases ok
    · simp [okPoll, sourceWaitSuccess]
    · obtain ⟨d', hσ', -, -, -, h⟩ := soft_wait hpre hX ht hw he
      rcases h with ⟨w, -, hm, -⟩ | ⟨lp, hs', hm, -⟩
      · subst hm
        simp only [okPoll, sourceWaitSuccess, decide_eq_false_iff_not]
        rw [soft_sFullBar]
        simp only [Softmax.ownLoc, Loc.mk.injEq]
        omega
      · rw [soft_succ hσ' he] at hσ
        simp only [Softmax.next, hs', ↓reduceIte, Option.map,
          Option.some.injEq, Function.comp, Sum.inr.injEq, Role.softmax.injEq] at hσ
        subst hσ
        simp at hs
  | _ => simp [okPoll, sourceWaitSuccess]

/-- **`RouteFacts.soft_gen`**: a softmax arrival of ordinal `G` on its statistics barrier
follows `genTiles n G` S-full polls, with an event between. -/
theorem RouteFacts_soft_gen {g a pc id : Nat} {cnt : Option Nat} {m : BarMode}
    (_hg : g < L.threads) (hw : warpOf L g < 8) (he : X.get (g, a) = some ⟨pc, .bar id cnt m⟩)
    (hid : id ≠ 2) :
    ∃ e < a, genTiles (kvTiles L) (barOrd X g a id) ≤ sPolls L X g (warpOf L g / 4) e := by
  rcases soft_bar hpre hX ht hw he with ⟨h, -⟩ | ⟨-, -, rfl⟩
  · exact absurd h hid
  obtain ⟨d, t, ins, o, hσ, hc, hi, -, -, -, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  have hla := hi.last
  have htr := hi.trip
  have ht0 := hi.tile0
  have hS := hc.score
  have hG := soft_barOrd_gen hpre hX ht hw hc
  have hst := hc.stats
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  cases site <;> simp only [Softmax.Ev, Kind.bar.injEq, reduceCtorEq, exists_false] at hev
  · omega
  case gen j =>
    -- the arrival is not the thread's first event
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := by
      rcases a with _ | a'
      · simp only [List.take_zero, okPolls, List.countP_nil] at hst
        rcases Softmax.fin3_cases j with rfl | rfl | rfl <;>
          simp [Softmax.statsPos, Softmax.Site.inItem, Softmax.Site.tile0] at hst <;> omega
      · exact ⟨a', rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, X.get (g, a') = some x :=
      ⟨_, List.getElem?_eq_getElem (by
        show a' < (X.tr g).length
        have h := (List.getElem?_eq_some_iff.mp he).1
        simp only at h
        omega)⟩
    refine ⟨a', by omega, ?_⟩
    unfold sPolls
    rw [← soft_gen_prev hpre hX ht hw hx hσ rfl, soft_sFullBar, hS, hG]
    simp only at hla htr ht0
    rw [show kvTiles L = Softmax.trips L from rfl]
    have hn := soft_trips_pos hpre
    rcases Softmax.fin3_cases j with rfl | rfl | rfl
    · have h0 := ht0 rfl
      have h1 : Softmax.genPos ⟨.gen 0, ii, tt, w, mm, l⟩ = 0 := by
        simp [Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.afterGen]
      have h2 : Softmax.sPos ⟨.gen 0, ii, tt, w, mm, l⟩ = 1 := by
        simp [Softmax.sPos, Softmax.Site.tile0Ld, Softmax.Site.tile0]
      rw [h1, h2, genTiles_item _ _ _ (by omega)]
      omega
    · have h0 := htr rfl
      have h1 : Softmax.genPos ⟨.gen 1, ii, tt, w, mm, l⟩ = tt + 1 := by
        simp [Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.inTrip,
          Softmax.Site.afterGen]
      have h2 : Softmax.sPos ⟨.gen 1, ii, tt, w, mm, l⟩ = 2 + tt := by
        simp [Softmax.sPos, Softmax.Site.tile0Ld, Softmax.Site.tile0, Softmax.Site.inTrip]
      rw [h1, h2, genTiles_item _ _ _ (by omega)]
      omega
    · have h0 := hla (.inr rfl)
      have h1 : Softmax.genPos ⟨.gen 2, ii, tt, w, mm, l⟩ = tt + 1 := by
        simp [Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.inTrip,
          Softmax.Site.afterGen]
      have h2 : Softmax.sPos ⟨.gen 2, ii, tt, w, mm, l⟩ = 1 + tt := by
        simp [Softmax.sPos]
      rw [h1, h2, genTiles_item _ _ _ (by omega)]
      omega
  · omega

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsSoftTc =====
/-! # The softmax warps' Tensor Memory loads and stores

A softmax thread's `tcgen05.ld` is a load site `ld lp c`: 32 words of its stage's score columns
`32 c …` (`soft_tld`); its implicit `tcgen05.wait::ld` is the next event (the state after the
load is the site `ldW lp c`, whose event is the wait). Its `tcgen05.st` is a store site
`pst lp c`: 16 words of the stage's probability columns `64 + 16 c …` (`soft_tst`). The counts
of the state (`Softmax.Counts`) place every load and store in its tile: a load or a store of
tile `T` of item `i` has `n i + T + 1` successful S-full polls before it, the loads of the tile
come before its stores, and each store site is passed once per tile. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The column of a softmax Tensor Memory address at column `col` of the stage, word `p`. -/
theorem soft_column (L : Launch) (g h col p : Nat) (hw : warpOf L g < 8) (hc : col < 256) :
    (tcDataCell32 L h (Softmax.tmem L g col) p).column = 128 * Softmax.stOf L g + col + p := by
  simp only [tcDataCell32, Softmax.tmem]
  have : Softmax.stOf L g < 2 := by simp only [Softmax.stOf]; omega
  omega

/-- A tile of an item: `n i + T + 1` S-full polls before its loads and stores determine the item
and the tile. -/
theorem tile_inj {n i T i' T' : Nat} (hT : T < n) (hT' : T' < n)
    (h : n * i + T = n * i' + T') : i = i' ∧ T = T' := by
  rcases Nat.lt_or_ge i i' with hl | hl
  · have : n * i + n ≤ n * i' := by nlinarith
    omega
  rcases Nat.lt_or_ge i' i with hl' | hl'
  · have : n * i' + n ≤ n * i := by nlinarith
    omega
  have : i = i' := by omega
  subst this
  omega

/-- The count of a predicate on a later prefix includes an earlier selected event. -/
theorem countP_take_lt {g j k : Nat} {e : Event} {p : Event → Bool} (he : X.get (g, j) = some e)
    (hp : p e = true) (hjk : j < k) :
    ((X.tr g).take j).countP p + 1 ≤ ((X.tr g).take k).countP p := by
  have he' : (X.tr g)[j]? = some e := he
  have h1 : ((X.tr g).take (j + 1)).countP p = ((X.tr g).take j).countP p + 1 := by
    rw [List.take_add_one, he', Option.toList_some, List.countP_append]
    simp [hp]
  have h2 : ((X.tr g).take (j + 1)).countP p ≤ ((X.tr g).take k).countP p :=
    (List.take_sublist_take_left (by omega)).countP_le
  omega

/-- The `tcgen05.st` of a store site has 16 sources. -/
theorem pst_len (lp : Bool) (c : Fin 4) :
    ∃ ta ss, kernel.code[(Softmax.Site.pst lp c).pc]? = some ⟨none, .tcSt ta ss⟩ ∧
      ss.length = 16 := by
  cases lp <;> rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl
  · exact ⟨_, _, Cert.Shard4.code_tc_19, rfl⟩
  · exact ⟨_, _, Cert.Shard4.code_tc_20, rfl⟩
  · exact ⟨_, _, Cert.Shard4.code_tc_21, rfl⟩
  · exact ⟨_, _, Cert.Shard4.code_tc_23, rfl⟩
  · exact ⟨_, _, Cert.Shard6.code_tc_29, rfl⟩
  · exact ⟨_, _, Cert.Shard6.code_tc_30, rfl⟩
  · exact ⟨_, _, Cert.Shard6.code_tc_31, rfl⟩
  · exact ⟨_, _, Cert.Shard6.code_tc_33, rfl⟩

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **A softmax thread's `tcgen05.ld`** loads 32 words of its stage's score columns `32 c …`, at
a load site. -/
theorem soft_tld {g i pc a : Nat} {vals : List Value} (hw : warpOf L g < 8)
    (he : X.get (g, i) = some ⟨pc, .tc (.ld a vals .s32x32b)⟩) :
    ∃ (d : Softmax.D) (lp : Bool) (c : Fin 4),
      V5.Frame.stateAt (code L) X g i = some (some (.inr (.softmax d))) ∧
      Softmax.Counts L g d ((X.tr g).take i) ∧ Softmax.Inv L g d ∧ d.site = .ld lp c ∧
      a = Softmax.tmem L g (32 * c.val) ∧ vals.length = 32 := by
  obtain ⟨d, t, ins, o, hσ, hc, hi, hat, hcode, hf, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  cases o with
  | none => exact absurd (fires_none_ends hf) (by simp [V5.EventEnds])
  | some u =>
  have h4 := hat
  cases hsd : d.site with
  | ld lp c =>
    refine ⟨d, lp, c, hσ, hc, hi, hsd, ?_, ?_⟩
    · simp only [Softmax.Ev, hsd] at hev
      obtain ⟨vals', hk⟩ := hev
      injection hk with hk
      injection hk with h1 h2
    · have key : ∀ {ds : List Nat} {ta col : Nat},
          kernel.code[d.site.pc]? = some ⟨none, .tcLd ds ta⟩ →
          t.regs ta = some (b32 (Softmax.tmem L g col)) → col < 512 →
          vals.length = ds.length := by
        intro ds ta col hcd hr hcol
        obtain rfl := Option.some.inj (hcode.symm.trans hcd)
        have hwt : asms.any (·.tcLdWait t.pc) = true := by
          rw [hat.1, hsd]; exact Softmax.wait_ld lp c
        have hsub : t.sub = 0 := by rw [hat.2.1, hsd]; rfl
        obtain ⟨vals', hl, he', -⟩ := fires_tcLd_load (fun _ h => by cases h) hwt hsub hr
          (Softmax.tmem_lt' hi.warp hcol) hf
        injection he' with h1 h2
        injection h2 with h3
        injection h3 with h4 h5
        rw [h5, hl]
      cases lp <;> rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl
      · exact key (by rw [hsd]; exact Cert.Shard2.code_tc_15) (Softmax.regs_ldF0 hsd h4) (by decide)
      · exact key (by rw [hsd]; exact Cert.Shard2.code_tc_16) (Softmax.regs_ldF1 hsd h4) (by decide)
      · exact key (by rw [hsd]; exact Cert.Shard2.code_tc_17) (Softmax.regs_ldF2 hsd h4) (by decide)
      · exact key (by rw [hsd]; exact Cert.Shard2.code_tc_18) (Softmax.regs_ldF3 hsd h4) (by decide)
      · exact key (by rw [hsd]; exact Cert.Shard5.code_tc_25) (Softmax.regs_ldT0 hsd h4) (by decide)
      · exact key (by rw [hsd]; exact Cert.Shard5.code_tc_26) (Softmax.regs_ldT1 hsd h4) (by decide)
      · exact key (by rw [hsd]; exact Cert.Shard5.code_tc_27) (Softmax.regs_ldT2 hsd h4) (by decide)
      · exact key (by rw [hsd]; exact Cert.Shard5.code_tc_28) (Softmax.regs_ldT3 hsd h4) (by decide)
  | _ => all_goals exfalso; simp [Softmax.Ev, hsd] at hev

/-- **A softmax thread's `tcgen05.st`** stores 16 words of its stage's probability columns
`64 + 16 c …`, at a store site. -/
theorem soft_tst {g i pc a : Nat} {vals : List Value} (hw : warpOf L g < 8)
    (he : X.get (g, i) = some ⟨pc, .tc (.st a vals .s32x32b)⟩) :
    ∃ (d : Softmax.D) (lp : Bool) (c : Fin 4),
      V5.Frame.stateAt (code L) X g i = some (some (.inr (.softmax d))) ∧
      Softmax.Counts L g d ((X.tr g).take i) ∧ Softmax.Inv L g d ∧ d.site = .pst lp c ∧
      a = Softmax.tmem L g (64 + 16 * c.val) ∧ vals.length = 16 := by
  obtain ⟨d, t, ins, o, hσ, hc, hi, hat, hcode, hf, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  cases hsd : d.site with
  | pst lp c =>
    refine ⟨d, lp, c, hσ, hc, hi, hsd, ?_, ?_⟩
    · simp only [Softmax.Ev, hsd] at hev
      obtain ⟨vals', hk⟩ := hev
      injection hk with hk
      injection hk with h1 h2
    · obtain ⟨ta, ss, hcd, hl⟩ := pst_len lp c
      rw [hsd] at hcode hf
      obtain rfl := Option.some.inj (hcode.symm.trans hcd)
      rw [fires_tcSt_len (fun _ h => by cases h) hf rfl, hl]
  | _ => all_goals exfalso; simp [Softmax.Ev, hsd] at hev

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof
-- ===== from FactsSoftPack =====
/-! # The softmax probability stores write packed half-precision pairs

A `tcgen05.st` stores its source registers' values (`fires_tcSt_vals`), and at a store site every
source register holds a packed pair of half-precision values (`Softmax.pst_pairs_*`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The source registers of every store site hold packed half-precision pairs, when the scale
word reads as a number and the reference and the words are single-precision payloads. -/
theorem pst_pairs {g : Nat} {d : Softmax.D} {t : TState} {ta : Nat} {ss : List Opnd} {lp : Bool}
    {c : Fin 4} (hsc : Softmax.ScaleOk L) {x : ℝ} (hm : d.m = .float .f32 x)
    (hwf : Softmax.WordsF32 d.w) (hs : d.site = .pst lp c) (h : Softmax.AtD L g d t)
    (hc : kernel.code[(Softmax.Site.pst lp c).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r x y, ss[p]? = some (.reg r) ∧
      t.regs r = some (.pair (.float .f16 x) (.float .f16 y)) := by
  cases lp <;> rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl
  · exact Softmax.pst_pairs_0 hsc hm hwf hs h hc
  · exact Softmax.pst_pairs_1 hsc hm hwf hs h hc
  · exact Softmax.pst_pairs_2 hsc hm hwf hs h hc
  · exact Softmax.pst_pairs_3 hsc hm hwf hs h hc
  · exact Softmax.pst_pairs_4 hsc hm hwf hs h hc
  · exact Softmax.pst_pairs_5 hsc hm hwf hs h hc
  · exact Softmax.pst_pairs_6 hsc hm hwf hs h hc
  · exact Softmax.pst_pairs_7 hsc hm hwf hs h hc

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **Every load of a softmax thread before event `i` returned 32 single-precision numbers**, when
each returned single-precision floats. -/
theorem soft_loadsF32_of {h i : Nat} (hw : warpOf L h < 8)
    (hld : ∀ k < i, ∀ pc a' (vals' : List Value),
      X.get (h, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals') :
    Softmax.LoadsF32 ((X.tr h).take i) := by
  intro x hx pc a vals hxe
  subst hxe
  obtain ⟨j, hj, hget⟩ := get_of_mem_take hx
  exact ⟨(soft_tld hpre hX ht hw hget).choose_spec.choose_spec.choose_spec.2.2.2.2.2,
    hld j hj pc a vals hget⟩

/-- **At a softmax store site, after single-precision loads, the reference and the words are
single-precision payloads.** -/
theorem pst_f32 {h i : Nat} {d : Softmax.D} {lp : Bool} {c : Fin 4} (hw : warpOf L h < 8)
    (hc : Softmax.Counts L h d ((X.tr h).take i)) (hs : d.site = .pst lp c)
    (hld : ∀ k < i, ∀ pc a' (vals' : List Value),
      X.get (h, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals') :
    (∃ x, d.m = .float .f32 x) ∧ Softmax.WordsF32 d.w := by
  have hF := soft_loadsF32_of hpre hX ht hw hld
  obtain ⟨hH, hR⟩ := hc.refs hF (Softmax.scale_ok hpre)
  refine ⟨?_, Softmax.words_f32 hc.words hF (by simp [Softmax.chunks, hs])⟩
  cases lp
  · exact ⟨_, hH (by rw [hs]; rfl)⟩
  · exact ⟨_, (hR (.inl (by rw [hs]; rfl))).1⟩

/-- **`TcMmaThreadFacts.soft_f16`**: a softmax store writes packed pairs of half-precision
values, once the thread's earlier loads returned single-precision floats. -/
theorem TcMmaThreadFacts_soft_f16 {h i a : Nat} {vals : List Value} (_hh : h < L.threads)
    (hw : warpOf L h < 8) (he : X.TSt (h, i) a vals .s32x32b)
    (hld : ∀ k < i, ∀ pc a' (vals' : List Value),
      X.get (h, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals') :
    ∀ v ∈ vals, ∃ x y : ℝ, v = .pair (.float .f16 x) (.float .f16 y) := by
  obtain ⟨pc, he⟩ := he
  obtain ⟨-, -, -, -, -, -, -, -, hl⟩ := soft_tst hpre hX ht hw he
  obtain ⟨d, t, ins, o, -, hc, -, hat, hcode, hf, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  intro v hv
  obtain ⟨p, hp, hvp⟩ := List.getElem_of_mem hv
  cases hsd : d.site with
  | pst lp c =>
    obtain ⟨⟨xm, hm⟩, hwf⟩ := pst_f32 hpre hX ht hw hc hsd hld
    obtain ⟨ta, ss, hcd, -⟩ := pst_len lp c
    rw [hsd] at hcode hf
    obtain rfl := Option.some.inj (hcode.symm.trans hcd)
    obtain ⟨r, x, y, hs, hr⟩ :=
      pst_pairs (Softmax.scale_ok hpre) hm hwf hsd hat hcd p (by omega)
    have := fires_tcSt_vals (fun _ h => by cases h) hf rfl hs hr
    rw [List.getElem?_eq_getElem hp, hvp] at this
    exact ⟨x, y, Option.some.inj this⟩
  | _ => all_goals exfalso; simp [Softmax.Ev, hsd] at hev

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof
-- ===== from FactsSoftUb =====
/-! # No softmax site has an undefined-behaviour template

No site's event of the softmax machine is undefined behaviour (`Softmax.Ev`), and every event a
state fires at its site has the site's shape (`Softmax.site_event`, for any continuation), so no
site's instruction has an undefined-behaviour template (`Softmax.tmpl_ok`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}

/-- No site's event is undefined behaviour. -/
theorem ev_not_ub {pc : Nat} {f : Fault} (h : Ev L g d ⟨pc, .ub f⟩) : False := by
  obtain ⟨site, i, tt, w, m, l⟩ := d
  cases site <;> simp [Ev] at h

/-- **No softmax site has an undefined-behaviour template.** -/
theorem tmpl_ok (hpre : Pre P L mem0) (hg : g < L.threads) (hi : Inv L g d) (h : AtD L g d t)
    {ins : Instr} (hc : kernel.code[d.site.pc]? = some ins) (f : Fault) :
    eventTmpl asms L g t ins.op ≠ .ub f := fun htm =>
  ev_not_ub (site_event hpre hg (d := d) (o := none) h hi hc (by rw [htm]; exact ⟨rfl, rfl⟩))

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

/-- **The softmax part of `Cross.SitesTmplOk`**: at a softmax state of the composed machine, the
site's instruction has no undefined-behaviour template. -/
theorem Cross.SitesTmplOk_soft {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    {g : Nat} (hg : g < L.threads) (d : Softmax.D) (t : TState) (ins : Instr)
    (hat : (code L g).AtD (.inr (.softmax d)) t) (hi : (code L g).inv (.inr (.softmax d)))
    (hc : kernel.code[(code L g).pc (.inr (.softmax d))]? = some ins) (f : Fault) :
    eventTmpl asms L g t ins.op ≠ .ub f :=
  Softmax.tmpl_ok hpre hg hi hat hc f

end PTX.Kernels.FlashAttn4Fwd.Proof
-- ===== from FactsStoreSites =====
/-! # The store warp's tensor stores: their origin

Every tensor store is the store warp's (`Facts.store_tma_origin`): the kernel's tensor store
instructions are its four TMA sites (`kernel_store_pcs`), no other role has a site there, and the
event fires at a store state at a TMA site of an item below the count. Its specification is the
store of that half of that stage of that item (`Store.Ev`, `Store.tma_event`).

No store site has an undefined-behaviour template (`Cross.SitesTmplOk_store`): no shape of the
store warp's table is undefined behaviour (`Code.Shape.not_ub`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### Only the store warp issues tensor stores -/

/-- The positions of the TMA stores. -/
abbrev tmaPcs : List Nat :=
  [Ref.Sites.tensorCopy_10, Ref.Sites.tensorCopy_11, Ref.Sites.tensorCopy_12,
    Ref.Sites.tensorCopy_13]

theorem kernel_store_pcs : OpPcsFast kernel.code tensorStoreOp tmaPcs = true := by
  decide +kernel

theorem Prologue.site_not_tma (s : Prologue.Site) : s.pc ∉ tmaPcs := by
  cases s <;> site_decide

theorem Loader.site_not_tma (s : Loader.Site) : s.pc ∉ tmaPcs := by
  cases s <;> site_decide

theorem Mma.site_not_tma (s : Mma.Site) : s.pc ∉ tmaPcs := by
  cases s <;> site_decide

theorem Softmax.site_not_tma (s : Softmax.Site) : s.pc ∉ tmaPcs := by
  cases s <;> site_decide

theorem Correction.site_not_tma (s : Correction.Site) : s.pc ∉ tmaPcs := by
  cases s <;> site_decide

theorem Idle.site_not_tma (s : Idle.Site) : s.pc ∉ tmaPcs := by
  cases s <;> site_decide

/-- The store warp's sites at the TMA positions are its TMA sites. -/
theorem Store.site_tma (s : Store.Site) (h : s.pc ∈ tmaPcs) : ∃ st hh, s = .tma st hh := by
  cases s with
  | tma st hh => exact ⟨st, hh, rfl⟩
  | _ => exact absurd h (by site_decide)

/-- **The origin of a tensor store**: a thread of warp 13, at a store state at a TMA site of an
item below the count, with the role's counts; the store of its half of its stage of its item. -/
theorem Facts.store_tma_origin (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc a : Nat} {s : TensorStore.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorStore a s⟩) :
    warpOf L g = 13 ∧ ∃ (st hh : Fin 2) (i : Nat),
      V5.Frame.stateAt (code L) X g k = some (some (.inr (.store ⟨.tma st hh, i⟩))) ∧
      Store.Counts L g ⟨.tma st hh, i⟩ ((X.tr g).take k) ∧ i < Work.T L g ∧
      pc = (Store.Site.tma st hh).pc ∧ a = P.oMap ∧ s = oSpec P L g i st hh := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, o, hσ, hJ, hat, hi, hc, hf⟩ :=
    event_origin_of (fun _ hg => sound hpre hg) hX ht (fun g hg => roleJ_run hpre hg) he nofun
  have hpc := OpPcsFast.mem kernel_store_pcs hc (fires_tensorStore_op hf rfl)
  rcases d with p | r
  · exact absurd hpc (Prologue.site_not_tma p.site)
  have hw := Cross.role_of_state hpre hX hg hσ
  cases r with
  | idle s => exact absurd hpc (Idle.site_not_tma s.site)
  | loader l => exact absurd hpc (Loader.site_not_tma l.site)
  | mma m => exact absurd hpc (Mma.site_not_tma m.site)
  | softmax s => exact absurd hpc (Softmax.site_not_tma s.site)
  | corr c => exact absurd hpc (Correction.site_not_tma c.site)
  | store d =>
    obtain ⟨site, i⟩ := d
    obtain ⟨st, hh, rfl⟩ := Store.site_tma site hpc
    have hiT : i < Work.T L g := (hi.resolve_left nofun) nofun
    have hk := Store.tma_event hpre hiT hat hc hf
    simp only [Kind.tensorStore.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact ⟨hw, st, hh, i, hσ, hJ, hiT, fires_pc hf, rfl, rfl⟩

/-- **The store warp's part of `Cross.SitesTmplOk`**: at a store state of the composed machine,
the site's instruction has no undefined-behaviour template. -/
theorem Cross.SitesTmplOk_store (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads)
    (d : Store.D) (t : TState) (ins : Instr) (hat : (code L g).AtD (.inr (.store d)) t)
    (hi : (code L g).inv (.inr (.store d)))
    (hc : kernel.code[(code L g).pc (.inr (.store d))]? = some ins) (f : Fault) :
    eventTmpl asms L g t ins.op ≠ .ub f := by
  intro htm
  have hf : Fires ((code L g).pc (.inr (.store d))) (eventTmpl asms L g t ins.op)
      ⟨(code L g).pc (.inr (.store d)), .ub f⟩ none := by
    rw [htm]; exact ⟨rfl, rfl⟩
  obtain ⟨site, i⟩ := d
  cases site with
  | tma st hh =>
    have hiT : i < Work.T L g := (hi.resolve_left nofun) nofun
    have := Store.tma_event hpre hiT hat hc hf
    cases this
  | _ =>
    have := Store.site_event hpre hg (d := ⟨_, i⟩) hat hi hc hf
    simp [Store.Ev] at this

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsResid3Tmpl =====
/-! # `Cross.SitesTmplOk`: no site of a thread's machine has an undefined-behaviour template

The role parts are `Cross.SitesTmplOk_loader`, `_mma`, `_store`, `_soft`, `_corr`. Here:

* the prologue (`Cross.SitesTmplOk_pro`): the shuffles read a 32-bit register of the table with
  the full member mask (`shfl_ok`), the elections have the full immediate mask (`electImm_ok`),
  an initialization fires the initialization of its table barrier (`init_event`,
  `init320_event`), and the fences and cluster-barrier operations are plain (`plainOk_tmpl`);
* the idle warp (`Cross.SitesTmplOk_idle`): a register request of a valid count and the return;
* the assembly over the thread's machine (`Cross.sitesTmplOk`), by the state's role. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- A full-mask shuffle of a 32-bit register, in a launch of whole warps, is not undefined
behaviour. -/
theorem shfl_ok {A : List Assumption} {g : Nat} {t : TState} {mode : ShflMode} {d r x : Nat}
    {ps : List (Option Nat)} {ty : Option DType} {b c : Int} (hb : L.block % 32 = 0)
    (hr : t.regs r = some (b32 x)) (f : Fault)
    (hrule : WarpInstr.rule ⟨.shfl mode, ty, some d :: ps, [.reg r, .imm b, .imm c],
      some (.imm (-1))⟩ = some .threadShfl := by rfl) :
    eventTmpl A L g t (.warp ⟨.shfl mode, ty, some d :: ps, [.reg r, .imm b, .imm c],
      some (.imm (-1))⟩) ≠ .ub f := by
  simp only [eventTmpl, warpTmpl, hrule, shflTmpl, readValue, readReg, hr, readBits, b32, pure,
    Except.pure]
  rw [show (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 2 ^ 32 - 1 by decide]
  simp [hb, Value.bytes]

private theorem readBits_full1 {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 4294967295) := rfl

/-- A full-mask election with an immediate mask is not undefined behaviour. -/
theorem electImm_ok {A : List Assumption} {g : Nat} {t : TState} {dst : Option Nat} {p : Nat}
    {ty : Option DType} (f : Fault) :
    eventTmpl A L g t (.warp ⟨.elect, ty, [dst, some p], [], some (.imm (-1))⟩) ≠ .ub f := by
  have hm : electMember 4294967295 (laneOf L g) :=
    electMember_full (Nat.mod_lt (g % L.block) (show 0 < 32 by decide))
  simp only [eventTmpl, warpTmpl_elect, electTmpl, readBits_full1]
  rw [show (BitVec.ofNat 64 4294967295).toNat = 4294967295 by decide]
  simp [hm]

namespace Prologue

/-- Each election site of warp 0 is a full-mask election with an immediate mask. -/
theorem code_elect' (e : Fin 14) : ∃ dst p, kernel.code[(Site.elect e).pc]? =
    some ⟨none, .warp ⟨.elect, none, [some dst, some p], [], some (.imm (-1))⟩⟩ := by
  fin_cases e
  all_goals first
    | exact ⟨_, _, Cert.Shard0.code_elect_1⟩
    | exact ⟨_, _, Cert.Shard0.code_elect_2⟩
    | exact ⟨_, _, Cert.Shard0.code_elect_3⟩
    | exact ⟨_, _, Cert.Shard0.code_elect_4⟩
    | exact ⟨_, _, Cert.Shard0.code_elect_5⟩
    | exact ⟨_, _, Cert.Shard0.code_elect_6⟩
    | exact ⟨_, _, Cert.Shard0.code_elect_7⟩
    | exact ⟨_, _, Cert.Shard0.code_elect_8⟩
    | exact ⟨_, _, Cert.Shard0.code_elect_9⟩
    | exact ⟨_, _, Cert.Shard0.code_elect_10⟩
    | exact ⟨_, _, Cert.Shard0.code_elect_11⟩
    | exact ⟨_, _, Cert.Shard0.code_elect_12⟩
    | exact ⟨_, _, Cert.Shard0.code_elect_13⟩
    | exact ⟨_, _, Cert.Shard0.code_elect_14⟩

/-- **No prologue site has an undefined-behaviour template.** -/
theorem tmpl_ok (hpre : Pre P L mem0) {g : Nat} {p : D} {t : TState} {ins : Instr}
    (h : AtD L g p t) (hc : kernel.code[p.site.pc]? = some ins) (f : Fault) :
    eventTmpl asms L g t ins.op ≠ .ub f := by
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  have hR := h.2.2.2.2
  obtain ⟨s⟩ := p
  cases s with
  | shfl0 =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_shfl_0)
    exact shfl_ok hb hR.2 f
  | shfl1 =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_shfl_1)
    exact shfl_ok hb hR.2.2 f
  | shfl2 =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_shfl_2)
    exact shfl_ok hb hR.2.2 f
  | shfl3 =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_shfl_3)
    exact shfl_ok hb hR.2.2.2 f
  | elect12 =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_0)
    exact electImm_ok f
  | elect e =>
    obtain ⟨dst, q, hc'⟩ := code_elect' e
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    exact electImm_ok f
  | init j =>
    refine not_ub_of_fires (pc := (Site.init j).pc) (fun f hf => ?_) f
    have := init_event hpre j h hc hf
    cases this
  | init320 =>
    refine not_ub_of_fires (pc := Site.init320.pc) (fun f hf => ?_) f
    have := init320_event hpre h hc hf
    cases this
  | fence0 =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_fence_0)
    exact plainOk_tmpl hb rfl f
  | fence1 =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_fence_1)
    exact plainOk_tmpl hb rfl f
  | clArrive =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_0)
    exact plainOk_tmpl hb rfl f
  | clWait =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_1)
    exact plainOk_tmpl hb rfl f

end Prologue

/-- **The prologue's part of `Cross.SitesTmplOk`.** -/
theorem Cross.SitesTmplOk_pro (hpre : Pre P L mem0) {g : Nat} (p : Prologue.D) (t : TState)
    (ins : Instr) (hat : (code L g).AtD (.inl p) t)
    (hc : kernel.code[(code L g).pc (.inl p)]? = some ins) (f : Fault) :
    eventTmpl asms L g t ins.op ≠ .ub f :=
  Prologue.tmpl_ok hpre hat hc f

/-- **The idle warp's part of `Cross.SitesTmplOk`**: a register request of a valid count and the
return. -/
theorem Cross.SitesTmplOk_idle {g : Nat} (s : Idle.D) (t : TState) (ins : Instr)
    (hat : (code L g).AtD (.inr (.idle s)) t) (hi : (code L g).inv (.inr (.idle s)))
    (hc : kernel.code[(code L g).pc (.inr (.idle s))]? = some ins) (f : Fault) :
    eventTmpl asms L g t ins.op ≠ .ub f :=
  Idle.tmplOk L g s t ins hat hi hc f

/-- **`Cross.SitesTmplOk`**: by the state's role. -/
theorem Cross.sitesTmplOk (hpre : Pre P L mem0) : Cross.SitesTmplOk L := by
  intro g hg d t ins hat hi hc f
  rcases d with p | r
  · exact Cross.SitesTmplOk_pro hpre p t ins hat hc f
  cases r with
  | idle s => exact Cross.SitesTmplOk_idle s t ins hat hi hc f
  | loader d => exact Cross.SitesTmplOk_loader hpre hg d t ins hat hi hc f
  | mma d => exact Cross.SitesTmplOk_mma hpre hg d t ins hat hi hc f
  | store d => exact Cross.SitesTmplOk_store hpre hg d t ins hat hi hc f
  | softmax d => exact Cross.SitesTmplOk_soft hpre hg d t ins hat hi hc f
  | corr d => exact Cross.SitesTmplOk_corr hpre hg d t ins hat hi hc f

end
end PTX.Kernels.FlashAttn4Fwd.Proof
-- ===== from FactsResid3Stops =====
/-! # Where the prologue's, the loader's, the store warp's and the idle warp's machines stop

* `Cross.NextStops_pro`, `_loader`, `_store`, `_idle`: these parts of
  `Cross.NextStopsAtExitOrBadRead`. An event at a followed state fires from its site's
  instruction (`V5.Frame.fired_site`). When the thread does not continue, the event ends it
  (`fires_none_ends`); it is not undefined behaviour, since no site has an undefined-behaviour
  template (`Cross.sitesTmplOk`), so it is the exit. When the thread continues, the role's step
  (`Prologue.step`, `Loader.step`, `Store.step`, `Idle.step_setMaxReg`) gives a successor, so
  the successor function does not reject the event.
* `Cross.NoRegReentry_loader`, `_idle`: no loader or idle step reaches the role's register
  request. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### The successor functions accept the site's events -/

/-- The prologue's successor function accepts every event of the site's kind. -/
theorem Prologue.next_ne_none {L : Launch} {g : Nat} {p : Prologue.D} {e : Event}
    (h : Prologue.EvOk L g p.site e.kind) : Prologue.next L g p e ≠ none := by
  obtain ⟨s⟩ := p
  obtain ⟨pc, k⟩ := e
  cases s <;> simp only [Prologue.EvOk] at h <;> simp only [Prologue.next]
  all_goals first
    | (obtain ⟨md, a, b, c, r, ok, rfl⟩ := h; cases r <;> simp)
    | (obtain ⟨i, l, rfl⟩ := h; simp)

/-- The loader's successor function accepts every event of a site's shape but the exit's. -/
theorem Loader.next_ne_none {L : Launch} {g : Nat} {d : Loader.D} {e : Event}
    (hev : Loader.Ev L g d e) (hx : d.site ≠ .exit) : Loader.next L g d e ≠ none := by
  obtain ⟨site, i, t, s, ph, qp⟩ := d
  obtain ⟨pc, k⟩ := e
  simp only at hx
  cases site <;> simp only [Loader.Ev, Loader.PollIs, Loader.ArriveIs] at hev
  all_goals (try split at hev)
  all_goals simp only [Loader.next]
  all_goals first
    | exact absurd rfl hx
    | (split <;> (try split_ifs) <;> simp_all)

/-- The store warp's successor function accepts every event of a site's shape but the exit's. -/
theorem Store.next_ne_none {P : Params} {L : Launch} {g : Nat} {d : Store.D} {e : Event}
    (hev : Store.Ev P L g d e) (hx : d.site ≠ .exit) (hu : ∀ f, e.kind ≠ .ub f) :
    Store.next L g d e ≠ none := by
  obtain ⟨site, i⟩ := d
  obtain ⟨pc, k⟩ := e
  simp only at hx hu
  cases site <;> simp only [Store.Ev] at hev <;> simp only [Store.next]
  all_goals first
    | exact absurd rfl hx
    | (obtain ⟨_, rfl⟩ := hev; simp)
    | (rcases hev with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp_all)

/-- The exit instruction does not continue. -/
theorem exit_no_cont {L : Launch} {g pc : Nat} {t u : TState} {e : Event} {ins : Instr}
    (hpc : pc = Ref.Sites.exit_0) (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e (some u)) : False := by
  subst hpc
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard9.code_exit_0)
  simp [eventTmpl, Fires, Cert.Shard9.instr_exit_0] at hf

/-- The successor of a role state in the thread's machine is `none` only when the role's is. -/
theorem Cross.next_none {α : Type} {f : α → Role} {o : Option (Option α)}
    (h : o.map (Option.map (Sum.inr ∘ f : α → ThreadD)) = none) : o = none := by
  cases o
  · rfl
  · cases h

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

/-- An event at a followed state is the exit, or a continuing event of the state's site. -/
theorem Cross.exit_or_cont {g i : Nat} {d : ThreadD} {e : Event}
    (hσ : St L X g i = some (some d)) (he : X.get (g, i) = some e) :
    (∃ pc, e = ⟨pc, .exit⟩) ∨ ∃ t ins u, (code L g).AtD d t ∧ (code L g).inv d ∧
      kernel.code[(code L g).pc d]? = some ins ∧
      Fires ((code L g).pc d) (eventTmpl asms L g t ins.op) e (some u) := by
  have hg := V5.Frame.lt_of_get hX he
  have hσ' : V5.Frame.stateAt (code L) X g i = some (some d) := hσ
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ :=
    V5.Frame.fired_site (C := code L) (fun _ hg => sound hpre hg) hX he hσ' (.inl rfl)
  cases o with
  | none =>
    rcases fires_none_ends hf with ⟨f, hk⟩ | hk
    · obtain ⟨pc, k⟩ := e
      simp only at hk
      subst hk
      exact absurd (fires_ub hf rfl) (Cross.sitesTmplOk hpre g hg d t ins hat hinv hc f)
    · exact .inl ⟨e.pc, by rw [← hk]⟩
  | some u => exact .inr ⟨t, ins, u, hat, hinv, hc, hf⟩

/-- **The prologue's part of `Cross.NextStopsAtExitOrBadRead`**: it stops only at the exit. -/
theorem Cross.NextStops_pro {g i : Nat} {p : Prologue.D} {e : Event}
    (hσ : St L X g i = some (some (.inl p))) (he : X.get (g, i) = some e)
    (hn : (code L g).next (.inl p) e = none) : ∃ pc, e = ⟨pc, .exit⟩ := by
  refine (Cross.exit_or_cont hpre hX hσ he).resolve_right fun ⟨t, ins, u, hat, hi, hc, hf⟩ => ?_
  have hn' : Prologue.next L g p e = none := by
    simp only [code, Option.map_eq_none_iff] at hn
    exact hn
  rcases Prologue.site_event hpre hat hc hf with hk | ⟨⟨f, hk⟩, -⟩
  · exact Prologue.next_ne_none hk hn'
  · obtain ⟨pc, k⟩ := e
    simp only at hk
    subst hk
    exact Prologue.tmpl_ok hpre hat hc f (fires_ub hf rfl)

/-- **The loader's part of `Cross.NextStopsAtExitOrBadRead`**: it stops only at the exit. -/
theorem Cross.NextStops_loader {g i : Nat} {d : Loader.D} {e : Event}
    (hσ : St L X g i = some (some (.inr (.loader d)))) (he : X.get (g, i) = some e)
    (hn : (code L g).next (.inr (.loader d)) e = none) : ∃ pc, e = ⟨pc, .exit⟩ := by
  have hg := V5.Frame.lt_of_get hX he
  refine (Cross.exit_or_cont hpre hX hσ he).resolve_right fun ⟨t, ins, u, hat, hi, hc, hf⟩ => ?_
  have hn' : Loader.next L g d e = none := Cross.next_none hn
  have hev := Loader.site_event hpre hg (d := d) hat hi hc hf
  by_cases hx : d.site = .exit
  · obtain ⟨site, i', t', s, ph, qp⟩ := d
    simp only at hx
    subst hx
    exact exit_no_cont rfl hc hf
  · exact Loader.next_ne_none hev hx hn'

/-- **The store warp's part of `Cross.NextStopsAtExitOrBadRead`**: it stops only at the exit. -/
theorem Cross.NextStops_store {g i : Nat} {d : Store.D} {e : Event}
    (hσ : St L X g i = some (some (.inr (.store d)))) (he : X.get (g, i) = some e)
    (hn : (code L g).next (.inr (.store d)) e = none) : ∃ pc, e = ⟨pc, .exit⟩ := by
  have hg := V5.Frame.lt_of_get hX he
  refine (Cross.exit_or_cont hpre hX hσ he).resolve_right fun ⟨t, ins, u, hat, hi, hc, hf⟩ => ?_
  have hn' : Store.next L g d e = none := Cross.next_none hn
  have hs := Store.step hpre hg hi hat hc hf
  rcases hs with h | ⟨_, _, h, -⟩ <;> rw [hn'] at h <;> cases h

/-- **The idle warp's part of `Cross.NextStopsAtExitOrBadRead`**: it stops only at the exit. -/
theorem Cross.NextStops_idle {g i : Nat} {s : Idle.D} {e : Event}
    (hσ : St L X g i = some (some (.inr (.idle s)))) (he : X.get (g, i) = some e)
    (hn : (code L g).next (.inr (.idle s)) e = none) : ∃ pc, e = ⟨pc, .exit⟩ := by
  refine (Cross.exit_or_cont hpre hX hσ he).resolve_right fun ⟨t, ins, u, _, _, hc, hf⟩ => ?_
  simp only [code, Option.map_eq_none_iff] at hn
  obtain ⟨site⟩ := s
  cases site with
  | setMaxReg => simp [Idle.next] at hn
  | exit => exact exit_no_cont rfl hc hf

end

/-! ### No step returns to the register request -/

namespace Loader

theorem itemEndOf_ne (L : Launch) (g : Nat) (d : D) :
    (afterUse.itemEndOf L g d).site ≠ .setMaxReg := by
  unfold afterUse.itemEndOf
  split_ifs <;> simp

theorem afterUse_ne (L : Launch) (g : Nat) (d : D) (u : UseK) :
    (afterUse L g d u).site ≠ .setMaxReg := by
  cases u <;> simp only [afterUse] <;> (try split_ifs) <;>
    first | exact itemEndOf_ne _ _ _ | simp

theorem afterCopy_ne (L : Launch) (g : Nat) (d : D) (u : UseK) (j : Fin 2) :
    (afterCopy L g d u j).site ≠ .setMaxReg := by
  unfold afterCopy
  split_ifs
  · simp
  · exact afterUse_ne _ _ _ _

/-- The loader's successor is never its register request. -/
theorem next_not_setMaxReg {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) : d'.site ≠ .setMaxReg := by
  obtain ⟨site, i, t, s, ph, qp⟩ := d
  cases site <;> simp only [next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals first
    | exact afterCopy_ne _ _ _ _ _
    | simp

end Loader

/-- **`Cross.NoRegReentry`, loader part.** -/
theorem Cross.NoRegReentry_loader {g : Nat} {d : Loader.D} {r' : Role} {e : Event}
    (h : (code L g).next (.inr (.loader d)) e = some (some (.inr r'))) :
    nextKind (.inr r') ≠ .reg := by
  obtain ⟨r'', hr, hk⟩ := code_next_inr h
  cases hr
  cases r' with
  | loader d' =>
    have hn := next_role (fun _ _ h => Role.loader.inj h) h
    have hs := Loader.next_not_setMaxReg hn
    simp only [nextKind]
    cases hd : d'.site <;> simp_all [loaderKind]
  | _ => simp [Role.kind] at hk

/-- **`Cross.NoRegReentry`, idle part**: the idle warp's only step goes to its exit. -/
theorem Cross.NoRegReentry_idle {g : Nat} {s : Idle.D} {r' : Role} {e : Event}
    (h : (code L g).next (.inr (.idle s)) e = some (some (.inr r'))) :
    nextKind (.inr r') ≠ .reg := by
  obtain ⟨site⟩ := s
  cases site <;> simp only [code, Idle.next, Option.map_some, Option.map_none, Function.comp,
    Option.some.injEq, reduceCtorEq, Sum.inr.injEq] at h
  subst h
  simp [nextKind, idleKind]

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsSchedBarEv =====
/-! # The named-barrier events before a state

A thread's events on named barrier `id` before a state are a function of the state (`barCnt`):

* a softmax thread of warp `w`: its `bar.sync 2` and `bar.arrive 2` on barrier 2
  (`Counts.bar2`), its arrivals on its statistics barrier `w + 3` (`Counts.gen`); its barrier
  events are on these two (`soft_bar`);
* a correction thread of warp `w`: barrier 2 likewise, its syncs on the statistics barriers
  `w - 5` and `w - 1` of its two stages (`Counts.sync`; `corr_bar`);
* the MMA warp: its events on barrier 2 (`Counts.bar2`), its only barrier (`mma_event_class`);
* the prologue and the other roles make none. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.PCC Cross PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The events on named barrier `id` before a state of thread `g`. -/
@[expose] def barCnt (L : Launch) (g id : Nat) : ThreadD → Nat
  | .inr (.softmax s) =>
    (if id = 2 then Softmax.bar2Sync s + Softmax.bar2Arrive s else 0) +
      (if id = warpOf L g + 3 then (Softmax.trips L + 1) * s.i + Softmax.genPos s else 0)
  | .inr (.corr c) =>
    (if id = 2 then Correction.bar2Sync c + Correction.bar2Arrive c else 0) +
      (if id = warpOf L g - 5 then (Correction.trips L + 1) * c.i + Correction.syncPos L 0 c
        else 0) +
      (if id = warpOf L g - 1 then (Correction.trips L + 1) * c.i + Correction.syncPos L 1 c
        else 0)
  | .inr (.mma m) => if id = 2 then Mma.bar2A m.site else 0
  | _ => 0

theorem isBarId_of_kind {e : Event} {id : Nat} (h : Execution.isBarId id e = true) :
    ∃ c m, e.kind = .bar id c m := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [Execution.isBarId]

theorem prologue_not_bar {es : List Event} (h : ∀ x ∈ es, Prologue.ProKind x.kind) (id : Nat) :
    es.countP (Execution.isBarId id) = 0 := by
  refine List.countP_eq_zero.mpr fun x hx => ?_
  have := h x hx
  obtain ⟨pc, k⟩ := x
  cases k <;> simp_all [Prologue.ProKind, Execution.isBarId]

theorem mem_take_get' {g k : Nat} {x : Event} (hx : x ∈ (X.tr g).take k) :
    ∃ j, j < k ∧ X.get (g, j) = some x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hjl : j < (X.tr g).length := by rw [List.length_take] at hj; omega
  refine ⟨j, by rw [List.length_take] at hj; omega, ?_⟩
  rw [List.getElem_take]
  exact List.getElem?_eq_getElem hjl

/-- Barrier 2's events among events whose barrier-2 events have 416 threads. -/
theorem bar2_count {es : List Event}
    (h : ∀ x ∈ es, ∀ c m, x.kind = .bar 2 c m → c = some 416) :
    es.countP (Execution.isBarId 2) = barEvents 2 416 .sync es + barEvents 2 416 .arrive es := by
  unfold barEvents
  refine countP_split (fun x hx => ?_) (fun x _ => ?_)
  · obtain ⟨pc, k⟩ := x
    cases k with
    | bar id c m =>
      by_cases hid : id = 2
      · subst hid
        have := h _ hx c m rfl
        subst this
        cases m <;> simp [Execution.isBarId, barIs]
      · cases c <;> cases m <;> simp [Execution.isBarId, barIs, hid]
    | _ => simp [Execution.isBarId, barIs]
  · obtain ⟨pc, k⟩ := x
    cases k with
    | bar id c m => cases c <;> cases m <;> simp [barIs]
    | _ => simp [barIs]

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **A softmax thread's events on each named barrier.** -/
theorem soft_barCnt {g k id : Nat} {s : Softmax.D} (hw : warpOf L g < 8)
    (hJ : Softmax.Counts L g s ((X.tr g).take k)) :
    ((X.tr g).take k).countP (Execution.isBarId id) = barCnt L g id (.inr (.softmax s)) := by
  have hform : ∀ x ∈ (X.tr g).take k, ∀ id' c m, x.kind = .bar id' c m →
      (id' = 2 ∧ c = some 416) ∨ (c = some 64 ∧ m = .arrive ∧ id' = warpOf L g + 3) := by
    intro x hx id' c m hk
    obtain ⟨j, -, hj⟩ := mem_take_get' hx
    obtain ⟨pc, k'⟩ := x
    simp only at hk
    subst hk
    exact soft_bar hpre hX ht hw hj
  have hid3 : warpOf L g + 3 = Softmax.kOf L g + 3 + 4 * Softmax.stOf L g := by
    simp only [Softmax.kOf, Softmax.stOf]; omega
  simp only [barCnt]
  by_cases h2 : id = 2
  · subst h2
    rw [bar2_count (fun x hx c m hk => ?_), hJ.bar2.1, hJ.bar2.2]
    · have : ¬ (2 = warpOf L g + 3) := by omega
      simp only [↓reduceIte, this, Nat.add_zero]
    · rcases hform x hx 2 c m hk with h | h
      · exact h.2
      · omega
  · by_cases h3 : id = warpOf L g + 3
    · subst h3
      have := soft_barOrd hpre hX ht hw k (id := warpOf L g + 3) (by omega)
      unfold barOrd at this
      rw [this, hid3, hJ.gen, ← hid3]
      simp [h2]
    · simp only [h2, h3, ↓reduceIte, Nat.add_zero]
      refine List.countP_eq_zero.mpr fun x hx hb => ?_
      obtain ⟨c, m, hk⟩ := isBarId_of_kind hb
      rcases hform x hx id c m hk with h | h
      · exact h2 h.1
      · exact h3 h.2.2

/-- **A correction thread's events on each named barrier.** -/
theorem corr_barCnt {g k id : Nat} {c : Correction.D} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (hJ : Correction.Counts L g c ((X.tr g).take k)) :
    ((X.tr g).take k).countP (Execution.isBarId id) = barCnt L g id (.inr (.corr c)) := by
  have hform : ∀ x ∈ (X.tr g).take k, ∀ id' cn m, x.kind = .bar id' cn m →
      (id' = 2 ∧ cn = some 416) ∨
        (cn = some 64 ∧ m = .sync ∧ ∃ st < 2, id' = warpOf L g - 5 + 4 * st) := by
    intro x hx id' cn m hk
    obtain ⟨j, -, hj⟩ := mem_take_get' hx
    obtain ⟨pc, k'⟩ := x
    simp only at hk
    subst hk
    exact corr_bar hpre hX ht hw hw' hj
  have hk0 := corr_kOf (L := L) hw hw'
  simp only [barCnt]
  by_cases h2 : id = 2
  · subst h2
    rw [bar2_count (fun x hx cn m hk => ?_), hJ.bar2.1, hJ.bar2.2]
    · simp only [↓reduceIte]
      have : (2 = warpOf L g - 5) = False := by simp; omega
      have : (2 = warpOf L g - 1) = False := by simp; omega
      simp [*]
    · rcases hform x hx 2 cn m hk with h | ⟨-, -, st, hst, h⟩
      · exact h.2
      · omega
  · have hsync : ∀ st < 2, id = warpOf L g - 5 + 4 * st →
        ((X.tr g).take k).countP (Execution.isBarId id) =
          (Correction.trips L + 1) * c.i + Correction.syncPos L st c := by
      intro st hst hid
      have := corr_barOrd hpre hX ht hw hw' k (id := id) h2
      unfold barOrd at this
      rw [this, ← hJ.sync st hst, hid, hk0]
      congr 1
      omega
    by_cases h5 : id = warpOf L g - 5
    · rw [hsync 0 (by decide) (by omega)]
      subst h5
      have a : ¬ (warpOf L g - 5 = 2) := by omega
      have b : ¬ (warpOf L g - 5 = warpOf L g - 1) := by omega
      simp [a, b]
    · by_cases h1 : id = warpOf L g - 1
      · rw [hsync 1 (by decide) (by omega)]
        subst h1
        have a : ¬ (warpOf L g - 1 = 2) := by omega
        have b : ¬ (warpOf L g - 1 = warpOf L g - 5) := by omega
        simp [a, b]
      · simp only [h2, h5, h1, ↓reduceIte, Nat.add_zero]
        refine List.countP_eq_zero.mpr fun x hx hb => ?_
        obtain ⟨cn, m, hk⟩ := isBarId_of_kind hb
        rcases hform x hx id cn m hk with h | ⟨-, -, st, hst, h⟩
        · exact h2 h.1
        · rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl
          · exact h5 (by omega)
          · exact h1 (by omega)

/-- **The MMA warp's events on each named barrier.** -/
theorem mma_barCnt {g k id : Nat} {m : Mma.D} (hw : warpOf L g = 12)
    (hJ : Mma.Counts L g m ((X.tr g).take k)) :
    ((X.tr g).take k).countP (Execution.isBarId id) = barCnt L g id (.inr (.mma m)) := by
  simp only [barCnt]
  by_cases h2 : id = 2
  · subst h2; simp only [↓reduceIte]; exact hJ.bar2
  · simp only [h2, ↓reduceIte]
    refine List.countP_eq_zero.mpr fun x hx hb => ?_
    obtain ⟨j, -, hj⟩ := mem_take_get' hx
    have hc := (mma_event_class hpre hX ht hw hj).1
    obtain ⟨cn, md, hk⟩ := isBarId_of_kind hb
    have hb' : Execution.isBar x = true := by
      obtain ⟨pc, k'⟩ := x; simp only at hk; subst hk; rfl
    rw [hc] at hb'
    obtain ⟨cn', md', hk'⟩ := isBarId_of_kind hb'
    rw [hk] at hk'
    cases hk'
    exact h2 rfl

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched
-- ===== from FactsSchedBarId =====
/-! # The named barrier of a state's event

The barrier of a state's site (`barIdOf`): barrier 2 at the start and end barriers of the
softmax, correction and MMA warps, the warp's statistics barrier at a softmax `gen` (`w + 3`) and
at a correction stage's `sync` (`w - 5 + 4 st`). The event fired from a followed state is on
barrier `id` exactly when the site's barrier is `id` (`fired_barId`): the site events of the
softmax and correction roles name their barrier (`Softmax.Ev`, `Correction.Ev`), the MMA warp's
barrier events are on barrier 2 (`mma_event_class`), and no other site is a barrier. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.PCC Cross PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The named barrier of a state's site. -/
@[expose] def barIdOf (L : Launch) (g : Nat) : ThreadD → Option Nat
  | .inr (.softmax s) => match s.site with
    | .bar0 | .barEnd => some 2
    | .gen _ => some (warpOf L g + 3)
    | _ => none
  | .inr (.corr c) => match c.site with
    | .bar0 | .barEnd => some 2
    | .sync st _ => some (warpOf L g - 5 + 4 * st.val)
    | _ => none
  | .inr (.mma m) => match m.site with
    | .bar0 | .bar1 => some 2
    | _ => none
  | _ => none

/-- A state whose site has a barrier is at a barrier site. -/
theorem barIdOf_kind {g : Nat} {d : ThreadD} {id : Nat} (h : barIdOf L g d = some id) :
    nextKind d = .bar := by
  rcases d with p | (s | l | m | s | s | c)
  all_goals simp only [barIdOf, reduceCtorEq] at h
  · revert h; split <;> simp [nextKind, mmaKind, *]
  · revert h; split <;> simp [nextKind, softmaxKind, *]
  · revert h; split <;> simp [nextKind, corrKind, *]

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

/-- An event at a followed state is not undefined behaviour. -/
theorem not_ub {g k : Nat} {d : ThreadD} {e : Event} (hg : g < L.threads)
    (hσ : St L X g k = some (some d)) (he : X.get (g, k) = some e) :
    ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  rintro pc f rfl
  rcases TcFacts_ub_stop hpre hX ht hok hg he with h | h <;> rw [hσ] at h <;> cases h

/-- **The event fired from a followed state is on the site's barrier.** -/
theorem fired_barId {g k id : Nat} {d : ThreadD} {e : Event} (hg : g < L.threads)
    (hσ : St L X g k = some (some d)) (he : X.get (g, k) = some e) :
    Execution.isBarId id e = (barIdOf L g d == some id) := by
  have hb := (fired_kind hpre hX hok hg hσ he).2.2.2
  have hbar : Execution.isBarId id e = true → isBar e = true := by
    intro h
    obtain ⟨c, m, hk⟩ := isBarId_of_kind h
    obtain ⟨pc, k'⟩ := e; simp only at hk; subst hk; rfl
  by_cases hk : nextKind d = .bar
  · have hk' : V5.Frame.stateAt (code L) X g k = some (some d) := hσ
    have hw := (state_facts hpre hX ht hok hg
      (List.getElem?_eq_some_iff.mp he).1.le hσ).2.2
    rcases role_cases hw with ⟨p, rfl⟩ | ⟨-, s, rfl⟩ | ⟨-, l, rfl⟩ | ⟨hw', m, rfl⟩ |
        ⟨-, s, rfl⟩ | ⟨hw', s, rfl⟩ | ⟨hw', hw'', c, rfl⟩
    · obtain ⟨s⟩ := p; cases s <;> simp [nextKind, prologueKind] at hk
    · obtain ⟨s⟩ := s; cases s <;> simp [nextKind, idleKind] at hk
    · cases hs : l.site <;> simp [nextKind, loaderKind, hs] at hk
    · -- the MMA warp's barrier events are on barrier 2
      have hc := (mma_event_class hpre hX ht hw' he).1
      have hb' : isBar e = true := by rw [hb]; simp [hk]
      have h2 : Execution.isBarId 2 e = true := by
        rw [← hc]; obtain ⟨pc, k'⟩ := e
        cases k' <;> simp_all [isBar, Execution.isBar]
      obtain ⟨c, md, hk2⟩ := isBarId_of_kind h2
      have hid : barIdOf L g (.inr (.mma m)) = some 2 := by
        cases hs : m.site <;> simp_all [nextKind, mmaKind, barIdOf]
      rw [hid]
      obtain ⟨pc, k'⟩ := e
      simp only at hk2
      subst hk2
      by_cases h : id = 2
      · subst h; simp [Execution.isBarId]
      · simp [Execution.isBarId]
    · cases hs : s.site <;> simp [nextKind, storeKind, hs] at hk
    · rcases soft_origin hpre hX ht he hw' (not_ub hpre hX ht hok hg hσ he) with
        ⟨p, hp, -⟩ | ⟨s', t, ins, o, hs', -, -, -, -, -, hev⟩
      · rw [hk'] at hp; cases hp
      rw [hk'] at hs'
      cases hs'
      have hid3 := soft_statsId L g
      obtain ⟨pc, k'⟩ := e
      cases hs : s.site <;> simp only [nextKind, softmaxKind, hs, reduceCtorEq] at hk <;>
        simp only [Softmax.Ev, hs] at hev <;> subst hev <;>
        simp only [barIdOf, hs, Execution.isBarId, hid3] <;>
        by_cases h : id = 2 <;> simp [h]
    · rcases corr_origin hpre hX ht he hw' hw'' (not_ub hpre hX ht hok hg hσ he) with
        ⟨p, hp, -⟩ | ⟨c', t, ins, o, hs', -, -, -, -, -, hev⟩
      · rw [hk'] at hp; cases hp
      rw [hk'] at hs'
      cases hs'
      have hk0 := corr_kOf (L := L) hw' hw''
      have hne : e.kind ≠ .exit := by
        intro hx
        have : isBar e = false := by obtain ⟨pc, k'⟩ := e; simp only at hx; subst hx; rfl
        rw [hb] at this; simp [hk] at this
      have hev := (hev hne).2
      obtain ⟨pc, k'⟩ := e
      cases hs : c.site <;> simp only [nextKind, corrKind, hs, reduceCtorEq] at hk <;>
        simp only [hs] at hev <;> subst hev <;>
        simp only [barIdOf, hs, Execution.isBarId, hk0] <;>
        by_cases h : id = 2 <;> simp [h, eq_comm] <;> omega
  · have hn : barIdOf L g d = none := by
      cases h : barIdOf L g d with
      | none => rfl
      | some x => exact absurd (barIdOf_kind h) hk
    rw [hn]
    cases h : Execution.isBarId id e
    · rfl
    · have := hbar h
      rw [hb] at this
      simp [hk] at this

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched
-- ===== from FactsSchedBarTime =====
/-! # The named-barrier schedules of each role against the site tables

* A statistics barrier's `c`-th event of a softmax warp (its arrivals at `gen`, band `S st`,
  `+22`) and of a correction warp (its syncs, band `C st`, `+0`, the item's last `+2`) are in
  global slot `c`: an item has `n + 1` of them, one per slot (`statS`, offset `a`, plus `b` in the
  item's last slot); past the cluster's items the schedule is in the tail (`+2500`). A state is at
  its event's time or before: in an earlier slot (`lt_statS`), or earlier in the slot
  (`lt_same`).
* Barrier 2's events: the start barrier at `bar0T` for all participants; then the softmax and
  correction warps' end arrival at `tailTime … 2000` (`b2S`), the MMA warp's second `bar.sync` at
  `mmaTail … 10` (`b2M`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.PCC Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### The statistics barriers' schedule -/

/-- The time of the `c`-th event on a statistics barrier: global slot `c` at offset `a` (`a + b`
in an item's last slot), past the `T` items in the tail. -/
@[expose] def statS (n T a b c : Nat) : Nat :=
  base + span * c + (if c < (n + 1) * T then a + (if c % (n + 1) = n then b else 0) else 2500)

theorem statS_ge (n T a b c : Nat) : base + span * c ≤ statS n T a b c := by
  unfold statS; omega

theorem statS_mono {n T a b : Nat} (hab : a + b < span) (c : Nat) :
    statS n T a b c < statS n T a b (c + 1) := by
  have h := statS_ge n T a b (c + 1)
  have : statS n T a b c < base + span * c + span := by
    unfold statS; split_ifs <;> simp only [span] at * <;> omega
  rw [Nat.mul_succ] at h
  omega

/-- A time in an earlier slot is before the event. -/
theorem lt_statS {n T a b i s p o : Nat} (hsp : s < p) (ho : o < span) :
    slotTime n i s o < statS n T a b ((n + 1) * i + p) := by
  have h := statS_ge n T a b ((n + 1) * i + p)
  have : span * (i * (n + 1) + s) + span ≤ span * ((n + 1) * i + p) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by rw [Nat.mul_comm]; omega)
  unfold slotTime gslot
  omega

theorem statS_at {n T a b i s : Nat} (hi : i < T) (hs : s ≤ n) :
    statS n T a b ((n + 1) * i + s) = slotTime n i s (a + if s = n then b else 0) := by
  have hlt : (n + 1) * i + s < (n + 1) * T := by
    have : (n + 1) * (i + 1) ≤ (n + 1) * T := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at this
    omega
  have hm : ((n + 1) * i + s) % (n + 1) = s := by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  simp only [statS, hlt, ↓reduceIte, hm, slotTime, gslot]
  rw [Nat.mul_comm (n + 1) i]

/-- A time earlier in the slot of the event is before it. -/
theorem lt_same {n T a b i s p o : Nat} (hi : i < T) (hs : s ≤ n) (hsp : p = s)
    (ho : o < a + if s = n then b else 0) :
    slotTime n i s o < statS n T a b ((n + 1) * i + p) := by
  rw [hsp, statS_at hi hs]
  exact Progress.Time.lt_of_off ho

/-- A state at the event's site is at its time. -/
theorem eq_same {n T a b i s p o : Nat} (hi : i < T) (hs : s ≤ n) (hsp : p = s)
    (ho : o = a + if s = n then b else 0) :
    slotTime n i s o = statS n T a b ((n + 1) * i + p) := by
  rw [hsp, statS_at hi hs, ho]

theorem lt_statS' {n T a b i s c o : Nat} (hsp : (n + 1) * i + s < c) (ho : o < span) :
    slotTime n i s o < statS n T a b c := by
  have h := lt_statS (n := n) (T := T) (a := a) (b := b) (i := i) (s := s)
    (p := c - (n + 1) * i) (o := o)
    (by omega) ho
  rwa [show (n + 1) * i + (c - (n + 1) * i) = c by omega] at h

theorem lt_same' {n T a b i s c o : Nat} (hi : i < T) (hs : s ≤ n) (hc : c = (n + 1) * i + s)
    (ho : o < a + if s = n then b else 0) : slotTime n i s o < statS n T a b c := by
  rw [hc]; exact lt_same hi hs rfl ho

theorem eq_same' {n T a b i s c o : Nat} (hi : i < T) (hs : s ≤ n) (hc : c = (n + 1) * i + s)
    (ho : o = a + if s = n then b else 0) : slotTime n i s o = statS n T a b c := by
  rw [hc]; exact eq_same hi hs rfl ho

/-- The tail is before the schedule past the items. -/
theorem tail_lt_statS {n T a b o : Nat} (ho : o < 2500) :
    tailTime n T o < statS n T a b ((n + 1) * T) := by
  have : ¬ (n + 1) * T < (n + 1) * T := lt_irrefl _
  simp only [statS, this, ↓reduceIte, tailTime, slotTime, gslot, Nat.add_zero]
  rw [Nat.mul_comm T (n + 1)]
  omega

theorem fixed_lt_statS {x n T a b c : Nat} (h : x < base) : x < statS n T a b c :=
  lt_of_lt_of_le (by omega) (statS_ge n T a b c)

/-! ### Barrier 2's schedules -/

/-- Barrier 2's schedule of a softmax or correction warp. -/
@[expose] def b2S (n T : Nat) : Nat → Nat
  | 0 => bar0T
  | 1 => tailTime n T 2000
  | k + 2 => tailTime n T (2100 + k)

/-- Barrier 2's schedule of the MMA warp. -/
@[expose] def b2M (n T : Nat) : Nat → Nat
  | 0 => bar0T
  | 1 => mmaTail n T 10
  | k + 2 => mmaTail n T (100 + k)

theorem b2S_mono (n T k : Nat) : b2S n T k < b2S n T (k + 1) := by
  match k with
  | 0 => simp only [b2S, tailTime]; exact Progress.Time.fixed_lt (by decide)
  | 1 => exact Progress.Time.tail_lt (by decide)
  | k + 2 => exact Progress.Time.tail_lt (by omega)

theorem b2M_mono (n T k : Nat) : b2M n T k < b2M n T (k + 1) := by
  match k with
  | 0 => simp only [b2M, mmaTail, tailTime]; exact Progress.Time.fixed_lt (by decide)
  | 1 => exact Progress.Time.tail_lt (by decide)
  | k + 2 => exact Progress.Time.tail_lt (by omega)

/-- The arrivals at the end barrier are before the MMA warp's second `bar.sync`. -/
theorem b2S_le_b2M (n T : Nat) {k : Nat} (hk : k ≤ 1) : b2S n T k ≤ b2M n T k := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact le_rfl
  · exact (Progress.Time.tail_lt (by decide)).le

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched
-- ===== from FactsSchedBarSoft =====
/-! # The softmax warps' named-barrier schedules against their site table

Barrier 2: the start barrier at `bar0T`, every item site and the tail's credit poll before the
end arrival at `tailTime … 2000` (`time_item`), the exit after it (`b2_time`). The statistics
barrier: the `gen` of a tile is at offset `+22` of the tile's slot; before it in the slot the
polls and the loads, after it (in a later slot of the schedule) the stores, the arrivals and the
election (`gen_time`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.PCC Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Soft

/-- **Every item site of a softmax warp is before the tail.** -/
theorem time_item {g st : Nat} {d : Softmax.D} (hn : 0 < Work.n L) (hi : Softmax.Inv L g d)
    (hst : st < 2) (hin : d.site.inItem = true) :
    softmax (Work.n L) (Work.T L g) st d < tailTime (Work.n L) (Work.T L g) 0 := by
  obtain ⟨site, i, t, w, m, l⟩ := d
  have hiT : i < Work.T L g := hi.item hin
  have htrip := hi.trip
  have hlast := hi.last
  simp only at htrip hlast hin
  have hN : Softmax.trips L = Work.n L := rfl
  rw [hN] at htrip hlast
  have hb : ∀ o, o < 600 → bandS st + o < span := fun o ho => by simp only [bandS, span]; omega
  have hsl : ∀ lp : Bool, (lp = true → t + 1 < Work.n L) →
      softSlot ⟨site, i, t, w, m, l⟩ lp ≤ Work.n L := fun lp h => by
    unfold softSlot; cases lp
    · simp
    · simpa using (h rfl).le
  cases site with
  | setMaxReg | bar0 | barEnd | exit => simp [Softmax.Site.inItem] at hin
  | statsW w =>
    rcases Softmax.fin4_cases w with rfl | rfl | rfl | rfl
    · exact Progress.Time.lt_tail (by omega) hiT (hb _ (by decide))
    · exact Progress.Time.lt_tail (by omega) hiT (hb _ (by decide))
    · exact Progress.Time.lt_tail
        (by have h1 := htrip rfl; dsimp only; change t + 1 < Work.n L at h1; omega) hiT
        (hb _ (by decide))
    · simp [Softmax.Site.inItem] at hin
  | sW lp | pArr lp | warpBar lp | el lp | p2Arr lp =>
    exact Progress.Time.lt_tail (hsl lp fun h => htrip (by subst h; rfl)) hiT (hb _ (by decide))
  | ld lp c | ldW lp c =>
    exact Progress.Time.lt_tail (hsl lp fun h => htrip (by subst h; rfl)) hiT (hb _ (by omega))
  | pst lp c =>
    exact Progress.Time.lt_tail (hsl lp fun h => htrip (by subst h; rfl)) hiT
      (hb _ (by split_ifs <;> omega))
  | pwait lp h =>
    exact Progress.Time.lt_tail (hsl lp fun h => htrip (by subst h; rfl)) hiT (hb _ (by omega))
  | alphaSt =>
    exact Progress.Time.lt_tail
      (by have h1 := htrip rfl; dsimp only; change t + 1 < Work.n L at h1; omega) hiT
      (hb _ (by decide))
  | lSt => exact Progress.Time.lt_tail le_rfl hiT (hb _ (by decide))
  | gen j =>
    rcases Softmax.fin3_cases j with rfl | rfl | rfl
    · exact Progress.Time.lt_tail (by omega) hiT (hb _ (by decide))
    · exact Progress.Time.lt_tail
        (by have h1 := htrip rfl; dsimp only; change t + 1 < Work.n L at h1; omega) hiT
        (hb _ (by decide))
    · exact Progress.Time.lt_tail le_rfl hiT (hb _ (by decide))

/-- The start and end barriers. -/
@[expose] def isB2 : Softmax.Site → Bool
  | .bar0 | .barEnd => true
  | _ => false

/-- **The softmax sites against barrier 2's schedule.** -/
theorem b2_time {g st : Nat} {d : Softmax.D} (hn : 0 < Work.n L) (hi : Softmax.Inv L g d)
    (hst : st < 2) :
    (isB2 d.site = true → softmax (Work.n L) (Work.T L g) st d =
      b2S (Work.n L) (Work.T L g) (Softmax.bar2Sync d + Softmax.bar2Arrive d)) ∧
    (isB2 d.site = false → softmax (Work.n L) (Work.T L g) st d <
      b2S (Work.n L) (Work.T L g) (Softmax.bar2Sync d + Softmax.bar2Arrive d)) := by
  by_cases hin : d.site.inItem = true
  · have h1 : isB2 d.site = false := by
      cases hs : d.site <;> simp_all [isB2, Softmax.Site.inItem]
    have h2 : Softmax.bar2Sync d + Softmax.bar2Arrive d = 1 := by
      cases hs : d.site <;> simp_all [Softmax.bar2Sync, Softmax.bar2Arrive, Softmax.Site.inItem]
    rw [h1, h2]
    exact ⟨fun h => absurd h (by simp),
      fun _ => (time_item hn hi hst hin).trans (Progress.Time.tail_lt (by decide))⟩
  · obtain ⟨site, i, t, w, m, l⟩ := d
    have htail := hi.tail
    simp only at htail
    cases site with
    | setMaxReg => simp only [softmax, isB2, Softmax.bar2Sync, Softmax.bar2Arrive, b2S]; decide
    | bar0 => simp only [softmax, isB2, Softmax.bar2Sync, Softmax.bar2Arrive, b2S]; decide
    | barEnd =>
      simp only [softmax, isB2, Softmax.bar2Sync, Softmax.bar2Arrive, b2S]
      exact ⟨fun _ => trivial, fun h => absurd h (by simp)⟩
    | exit =>
      simp only [softmax, isB2, Softmax.bar2Sync, Softmax.bar2Arrive, b2S]
      exact ⟨fun h => absurd h (by simp), fun _ => Progress.Time.tail_lt (by decide)⟩
    | statsW w =>
      rcases Softmax.fin4_cases w with rfl | rfl | rfl | rfl
      all_goals simp [Softmax.Site.inItem] at hin
      simp only [softmax, isB2, Softmax.bar2Sync, Softmax.bar2Arrive, b2S]
      exact ⟨fun h => absurd h (by simp),
        fun _ => Progress.Time.tail_lt (by simp only [bandS]; omega)⟩
    | _ => simp [Softmax.Site.inItem] at hin

/-- The statistics barrier's sites. -/
@[expose] def isGen : Softmax.Site → Bool
  | .gen _ => true
  | _ => false

/-- **The softmax sites against the statistics barrier's schedule.** -/
theorem gen_time {g st : Nat} {d : Softmax.D} (hn : 0 < Work.n L) (hi : Softmax.Inv L g d)
    (hst : st < 2) :
    let a := bandS st + 22
    let c := (Work.n L + 1) * d.i + Softmax.genPos d
    (isGen d.site = true → softmax (Work.n L) (Work.T L g) st d =
      statS (Work.n L) (Work.T L g) a 0 c) ∧
    (isGen d.site = false → softmax (Work.n L) (Work.T L g) st d <
      statS (Work.n L) (Work.T L g) a 0 c) := by
  intro a c
  obtain ⟨site, i, t, w, m, l⟩ := d
  have hitem := hi.item
  have htail := hi.tail
  have hstart := hi.start
  have htrip := hi.trip
  have hlast := hi.last
  have htile0 := hi.tile0
  simp only at hitem htail hstart htrip hlast htile0
  have hN : Softmax.trips L = Work.n L := rfl
  have hI : Softmax.items L g = Work.T L g := rfl
  rw [hN] at htrip hlast
  rw [hI] at hitem htail
  have hb : ∀ o, o < 600 → bandS st + o < span := fun o ho => by simp only [bandS, span]; omega
  simp only [a, c]
  cases site with
  | setMaxReg | bar0 =>
    obtain ⟨rfl, rfl⟩ := hstart (by simp)
    refine ⟨fun h => absurd h (by simp [isGen]), fun _ => ?_⟩
    exact fixed_lt_statS (by simp [softmax, regT, bar0T, base])
  | barEnd | exit =>
    obtain ⟨rfl, rfl⟩ := htail (by simp)
    refine ⟨fun h => absurd h (by simp [isGen]), fun _ => ?_⟩
    simp only [softmax, Softmax.genPos, Softmax.Site.tile0, Softmax.Site.inTrip]
    simp only [Bool.false_or, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero]
    exact tail_lt_statS (by decide)
  | statsW w =>
    rcases Softmax.fin4_cases w with rfl | rfl | rfl | rfl
    · refine ⟨fun h => absurd h (by simp [isGen]), fun _ => ?_⟩
      simp only [softmax, Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0,
        Softmax.Site.afterGen]
      exact lt_same (hitem rfl) (by omega) (by simp) (by simp only [bandS]; split_ifs <;> omega)
    · refine ⟨fun h => absurd h (by simp [isGen]), fun _ => ?_⟩
      simp only [softmax, Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0,
        Softmax.Site.afterGen]
      exact lt_same (hitem rfl) (by omega) (by simp) (by simp only [bandS]; split_ifs <;> omega)
    · have ht := htrip rfl
      refine ⟨fun h => absurd h (by simp [isGen]), fun _ => ?_⟩
      simp only [softmax, Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0,
        Softmax.Site.afterGen, Softmax.Site.inTrip]
      exact lt_same (hitem rfl) (by omega) (by simp)
        (by simp only [bandS]; split_ifs <;> omega)
    · obtain ⟨rfl, rfl⟩ := htail (by simp)
      refine ⟨fun h => absurd h (by simp [isGen]), fun _ => ?_⟩
      simp only [softmax, Softmax.genPos, Softmax.Site.tile0, Softmax.Site.inTrip]
      simp only [Bool.false_or, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero]
      exact tail_lt_statS (by simp only [bandS]; omega)
  | sW lp | ld lp _ | ldW lp _ =>
    refine ⟨fun h => absurd h (by simp [isGen]), fun _ => ?_⟩
    cases lp
    · have ht0 := htile0 rfl
      simp only [softmax, softSlot, Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0,
        Softmax.Site.afterGen, Bool.false_eq_true, ↓reduceIte]
      exact lt_same (hitem rfl) (by omega) (by simp) (by simp only [bandS]; split_ifs <;> omega)
    · have ht := htrip rfl
      simp only [softmax, softSlot, Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0,
        Softmax.Site.afterGen, Softmax.Site.inTrip, Bool.false_eq_true, ↓reduceIte]
      exact lt_same (hitem rfl) (by omega) (by simp) (by simp only [bandS]; split_ifs <;> omega)
  | alphaSt =>
    have ht := htrip rfl
    refine ⟨fun h => absurd h (by simp [isGen]), fun _ => ?_⟩
    simp only [softmax, Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0,
      Softmax.Site.afterGen, Softmax.Site.inTrip]
    exact lt_same (hitem rfl) (by omega) (by simp) (by simp only [bandS]; split_ifs <;> omega)
  | lSt =>
    have ht := hlast (by simp)
    refine ⟨fun h => absurd h (by simp [isGen]), fun _ => ?_⟩
    simp only [softmax, Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0,
      Softmax.Site.afterGen, Softmax.Site.inTrip]
    exact lt_same (hitem rfl) le_rfl (by simp; omega) (by simp only [bandS]; omega)
  | gen j =>
    refine ⟨fun _ => ?_, fun h => absurd h (by simp [isGen])⟩
    rcases Softmax.fin3_cases j with rfl | rfl | rfl
    · have ht0 := htile0 rfl
      simp only [softmax, Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0,
        Softmax.Site.afterGen]
      exact eq_same (hitem rfl) (by omega) (by simp) (by split_ifs <;> omega)
    · have ht := htrip rfl
      simp only [softmax, Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0,
        Softmax.Site.afterGen, Softmax.Site.inTrip]
      exact eq_same (hitem rfl) (by omega) (by simp) (by split_ifs <;> omega)
    · have ht := hlast (by simp)
      simp only [softmax, Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0,
        Softmax.Site.afterGen, Softmax.Site.inTrip]
      exact eq_same (hitem rfl) le_rfl (by simp; omega) (by simp)
  | pst lp _ | pwait lp _ | pArr lp | warpBar lp | el lp | p2Arr lp =>
    refine ⟨fun h => absurd h (by simp [isGen]), fun _ => ?_⟩
    cases lp
    · simp only [softmax, softSlot, Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0,
        Softmax.Site.afterGen, Bool.false_eq_true, ↓reduceIte]
      exact lt_statS (by simp) (hb _ (by first | omega | (split_ifs <;> omega)))
    · simp only [softmax, softSlot, Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0,
        Softmax.Site.afterGen, Softmax.Site.inTrip, Bool.false_eq_true, ↓reduceIte]
      exact lt_statS (by simp) (hb _ (by first | omega | (split_ifs <;> omega)))

end Soft
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

omit ht in
/-- An event at a softmax state is not undefined behaviour. -/
theorem soft_noUb {g k : Nat} {d : Softmax.D} {e : Event}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.softmax d))))
    (he : X.get (g, k) = some e) : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := V5.Frame.fired_site hC hX he hσ (.inl rfl)
  intro pc f hef
  subst hef
  exact Softmax.tmpl_ok hpre hg hi hat hc f (fires_ub hf rfl)

/-- **An event at a softmax state is its site's event**, with the state's counts. -/
theorem soft_ev_at {g k : Nat} {d : Softmax.D} {e : Event}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.softmax d))))
    (he : X.get (g, k) = some e) :
    Softmax.Ev L g d e ∧ Softmax.Counts L g d ((X.tr g).take k) ∧ Softmax.Inv L g d := by
  have hg := V5.Frame.lt_of_get hX he
  have hw : warpOf L g < 8 := by
    have := Cross.role_of_state hpre hX hg hσ
    simpa [Role.kind, RoleKind.Warp] using this
  rcases soft_origin hpre hX ht he hw (soft_noUb hpre hX hσ he) with ⟨p, hp, -⟩ |
    ⟨d', t, ins, o, hσ', hc, hi, -, -, -, hev⟩
  · rw [hσ] at hp; cases hp
  · rw [hσ] at hσ'
    injection hσ' with h1
    injection h1 with h2
    injection h2 with h3
    injection h3 with h4
    subst h4
    exact ⟨hev, hc, hi⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof
