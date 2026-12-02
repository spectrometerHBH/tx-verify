-- SPDX-License-Identifier: Apache-2.0
module


import Kernels.TmlFa4Fwd.Proof.Math.Online
import Kernels.TmlFa4Fwd.Proof.Iface.Values
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.Core.Values
import Tactics.KernelRfl

import Lemmas.V5.SiteStep.Mem
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoftMath

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.Assumption

noncomputable section

theorem readEReal_ff (x : ℝ) : readEReal .f32 (.float .f32 x) = some (.ok (x : EReal)) := rfl

theorem subE_ff (x y : ℝ) :
    subE (.float .f32 x) (.float .f32 y) = .ok (.float .f32 (x - y)) := by
  unfold subE
  simp only [idealSub, readEReal_ff, bindRead, addEReal, ← EReal.coe_neg, EReal.coe_ne_top,
    EReal.coe_ne_bot, false_and, or_self, ↓reduceIte, Option.map_some, ← EReal.coe_add,
    erealValue_coe, sub_eq_add_neg, pure, Except.pure]

theorem mulE_sf {w : Value} {σ : ℝ} (hσ : readEReal .f32 w = some (.ok (σ : EReal))) (x : ℝ) :
    mulE w (.float .f32 x) = .ok (.float .f32 (σ * x)) := by
  unfold mulE
  simp only [idealMul, hσ, readEReal_ff, bindRead, mulEReal, EReal.coe_ne_top,
    EReal.coe_ne_bot, or_self, and_false, ↓reduceIte, Option.map_some, ← EReal.coe_mul,
    erealValue_coe, pure, Except.pure]

theorem readEReal_ninf :
    readEReal .f32 (.bits 32 (BitVec.ofNat 64 4286578688)) = some (.ok ⊥) :=
  PTX.V5.Core.readEReal_negInf

theorem setpE_ne_ninf (x : ℝ) :
    setpE (.unord .ne) (.float .f32 x) (.bits 32 (BitVec.ofNat 64 4286578688)) = .ok true := by
  unfold setpE
  simp [idealSetp, fcmpBase, readEReal_ff, readEReal_ninf, bindRead, erealCompare, pure,
    Except.pure]

theorem readEReal_m8 :
    readEReal .f32 (.bits 32 (BitVec.ofNat 64 3238002688)) = some (.ok ((-8 : ℝ) : EReal)) := by
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 3238002688)) = .ok (.fin (-8)) :=
    classify_bits (fmt := .f32) (by decide) (by decide +kernel)
  simp only [readEReal, hc, readEReal.ofDatum, pure, Except.pure]
  norm_num

theorem setpE_ge_m8 (x : ℝ) :
    setpE (.ord .ge) (.float .f32 x) (.bits 32 (BitVec.ofNat 64 3238002688)) =
      .ok (decide (-8 ≤ x)) := by
  unfold setpE
  simp only [idealSetp, fcmpBase, readEReal_ff, readEReal_m8, bindRead, erealCompare, pure,
    Except.pure, ge_iff_le, EReal.coe_le_coe_iff]

theorem readEReal_b0 :
    readEReal .f32 (.bits 32 (BitVec.ofNat 64 0)) = some (.ok (((0 : ℝ)) : EReal)) := by
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok (.zero false) :=
    classify_bits (fmt := .f32) (by decide) (by decide +kernel)
  simp only [readEReal, hc, readEReal.ofDatum, pure, Except.pure, EReal.coe_zero]

theorem addE_ff (x y : ℝ) :
    addE (.float .f32 x) (.float .f32 y) = .ok (.float .f32 (x + y)) := by
  unfold addE
  simp only [idealAdd, readEReal_ff, bindRead, addEReal, EReal.coe_ne_top, EReal.coe_ne_bot,
    false_and, or_self, ↓reduceIte, Option.map_some, ← EReal.coe_add, erealValue_coe, pure,
    Except.pure]

theorem mulE_ff (x y : ℝ) : mulE (.float .f32 x) (.float .f32 y) = .ok (.float .f32 (x * y)) :=
  mulE_sf (readEReal_ff x) y

theorem readEReal_one :
    readEReal .f32 (.bits 32 (BitVec.ofNat 64 1065353216)) = some (.ok ((1 : ℝ) : EReal)) := by
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 1065353216)) = .ok (.fin 1) :=
    classify_bits (fmt := .f32) (by decide) (by decide +kernel)
  simp only [readEReal, hc, readEReal.ofDatum, pure, Except.pure]
  norm_num

theorem mulE_fone (x : ℝ) :
    mulE (.float .f32 x) (.bits 32 (BitVec.ofNat 64 1065353216)) = .ok (.float .f32 (x * 1)) := by
  unfold mulE
  simp only [idealMul, readEReal_ff, readEReal_one, bindRead, mulEReal, EReal.coe_ne_top,
    EReal.coe_ne_bot, or_self, and_false, ↓reduceIte, Option.map_some, ← EReal.coe_mul,
    erealValue_coe, pure, Except.pure]

theorem pairRead_ff (a b : ℝ) :
    pairRead (.pair (.float .f32 a) (.float .f32 b)) = some (.ok ((a : EReal), (b : EReal))) := rfl

theorem pairRead_fb0 (a : ℝ) :
    pairRead (.pair (.float .f32 a) (.bits 32 (BitVec.ofNat 64 0))) =
      some (.ok ((a : EReal), ((0 : ℝ) : EReal))) := by
  simp only [pairRead, splitValue, readEReal_ff, readEReal_b0, pure, Except.pure]


theorem add2E_ff_ff (a b c d : ℝ) :
    add2E (.pair (.float .f32 a) (.float .f32 b)) (.pair (.float .f32 c) (.float .f32 d)) =
      .ok (.pair (.float .f32 (a + c)) (.float .f32 (b + d))) :=
  add2E_pp (pairRead_ff a b) (pairRead_ff c d)

theorem add2E_fb_ff (a c d : ℝ) :
    add2E (.pair (.float .f32 a) (.bits 32 (BitVec.ofNat 64 0)))
      (.pair (.float .f32 c) (.float .f32 d)) =
      .ok (.pair (.float .f32 (a + c)) (.float .f32 (0 + d))) :=
  add2E_pp (pairRead_fb0 a) (pairRead_ff c d)


abbrev ninfB : Value := .bits 32 (BitVec.ofNat 64 4286578688)

theorem readEReal_ninfB : readEReal .f32 ninfB = some (.ok ⊥) := PTX.V5.Core.readEReal_negInf

theorem erealValue_botP : erealValue .f32 ⊥ = ninfB := by
  simp [erealValue]; rfl

theorem subE_nf (y : ℝ) : subE ninfB (.float .f32 y) = .ok ninfB := by
  unfold subE
  simp only [idealSub, readEReal_ninfB, bindRead, addEReal]
  simp [readEReal, pure, Except.pure, erealValue_botP]

theorem mulE_s_ninf {w : Value} {σ : ℝ} (hσ : readEReal .f32 w = some (.ok (σ : EReal)))
    (h0 : 0 < σ) : mulE w ninfB = .ok ninfB := by
  unfold mulE
  have h1 : ((σ : EReal) * ⊥) = ⊥ := EReal.coe_mul_bot_of_pos h0
  simp [idealMul, hσ, readEReal_ninfB, bindRead, mulEReal, h1, erealValue_botP, h0.ne',
    pure, Except.pure]

theorem setpE_ge_ninf :
    setpE (.ord .ge) ninfB (.bits 32 (BitVec.ofNat 64 3238002688)) = .ok false := by
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 3238002688)) = .ok (.fin (-8)) :=
    classify_bits (fmt := .f32) (by decide) (by decide +kernel)
  have h8 : readEReal .f32 (.bits 32 (BitVec.ofNat 64 3238002688)) =
      some (.ok ((-8 : ℝ) : EReal)) := by
    simp only [readEReal, hc, readEReal.ofDatum, pure, Except.pure]; norm_num
  unfold setpE
  simp [idealSetp, fcmpBase, readEReal_ninfB, h8, bindRead, erealCompare, pure, Except.pure]

theorem maxE_n3 (x y : ℝ) :
    maxE [ninfB, .float .f32 x, .float .f32 y] = .ok (.float .f32 (max (max x x) y)) := by
  unfold maxE
  simp only [idealMax, readEReal_ninfB, bindRead]
  simp only [readEReal_ff, bot_le, max_eq_right, max_self, coe_max, erealValue_coe .f32,
    pure, Except.pure]

theorem ex2E_ninf (fz : Bool) :
    ex2E fz (.bits 32 (BitVec.ofNat 64 4286578688)) = .ok (.float .f32 0) := by
  have hr : readEReal .f32 (.bits 32 (BitVec.ofNat 64 4286578688)) = some (.ok ⊥) :=
    PTX.V5.Core.readEReal_negInf
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 4286578688)) = .ok (.inf true) :=
    classify_bits (fmt := .f32) (by decide) (by decide)
  unfold ex2E
  simp only [ex2Val, finiteVal, hr, bindRead]
  cases fz <;> simp [coreFloat, hc, FloatInstr.lane, FloatInstr.rule, FloatInstr.approx,
    FloatInstr.approxTable?, ex2Table, FloatInstr.flushIn, pure, Except.pure, bind,
    Except.bind, List.mapM, List.mapM.loop, floatLane] <;> rfl

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

theorem maxE_ff2 (x y : ℝ) :
    maxE [.float .f32 x, .float .f32 y] = .ok (.float .f32 (max x y)) :=
  maxE_fin2 rfl rfl

theorem maxE_ff3 (x y z : ℝ) :
    maxE [.float .f32 x, .float .f32 y, .float .f32 z] =
      .ok (.float .f32 (max (max x y) z)) :=
  maxE_fin3 rfl rfl rfl

/-- The plain round's maximum of the previous maximum `m` and the 128 scores (the code's tree). -/
@[expose] def maxPA (v : V) (m : ℝ) : ℝ :=
    (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max
      (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max m
      (v.sv 0 0)) (v.sv 0 1)) (v.sv 0 8)) (v.sv 0 9)) (v.sv 0 16)) (v.sv 0 17)) (v.sv 0 24))
      (v.sv 0 25)) (v.sv 1 0)) (v.sv 1 1)) (v.sv 1 8)) (v.sv 1 9)) (v.sv 1 16)) (v.sv 1 17))
      (v.sv 1 24)) (v.sv 1 25)) (v.sv 2 0)) (v.sv 2 1)) (v.sv 2 8)) (v.sv 2 9)) (v.sv 2 16))
      (v.sv 2 17)) (v.sv 2 24)) (v.sv 2 25)) (v.sv 3 0)) (v.sv 3 1)) (v.sv 3 8)) (v.sv 3 9))
      (v.sv 3 16)) (v.sv 3 17)) (v.sv 3 24)) (v.sv 3 25)) (max (max (max (max (max (max (max (max
      (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max
      (max (max (max (max (max (v.sv 0 2) (v.sv 0 3)) (v.sv 0 10)) (v.sv 0 11)) (v.sv 0 18))
      (v.sv 0 19)) (v.sv 0 26)) (v.sv 0 27)) (v.sv 1 2)) (v.sv 1 3)) (v.sv 1 10)) (v.sv 1 11))
      (v.sv 1 18)) (v.sv 1 19)) (v.sv 1 26)) (v.sv 1 27)) (v.sv 2 2)) (v.sv 2 3)) (v.sv 2 10))
      (v.sv 2 11)) (v.sv 2 18)) (v.sv 2 19)) (v.sv 2 26)) (v.sv 2 27)) (v.sv 3 2)) (v.sv 3 3))
      (v.sv 3 10)) (v.sv 3 11)) (v.sv 3 18)) (v.sv 3 19)) (v.sv 3 26)) (v.sv 3 27))) (max (max
      (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max
      (max (max (max (max (max (max (max (max (max (max (max (v.sv 0 4) (v.sv 0 5)) (v.sv 0 12))
      (v.sv 0 13)) (v.sv 0 20)) (v.sv 0 21)) (v.sv 0 28)) (v.sv 0 29)) (v.sv 1 4)) (v.sv 1 5))
      (v.sv 1 12)) (v.sv 1 13)) (v.sv 1 20)) (v.sv 1 21)) (v.sv 1 28)) (v.sv 1 29)) (v.sv 2 4))
      (v.sv 2 5)) (v.sv 2 12)) (v.sv 2 13)) (v.sv 2 20)) (v.sv 2 21)) (v.sv 2 28)) (v.sv 2 29))
      (v.sv 3 4)) (v.sv 3 5)) (v.sv 3 12)) (v.sv 3 13)) (v.sv 3 20)) (v.sv 3 21)) (v.sv 3 28))
      (v.sv 3 29))) (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max
      (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (max (v.sv 0 6)
      (v.sv 0 7)) (v.sv 0 14)) (v.sv 0 15)) (v.sv 0 22)) (v.sv 0 23)) (v.sv 0 30)) (v.sv 0 31))
      (v.sv 1 6)) (v.sv 1 7)) (v.sv 1 14)) (v.sv 1 15)) (v.sv 1 22)) (v.sv 1 23)) (v.sv 1 30))
      (v.sv 1 31)) (v.sv 2 6)) (v.sv 2 7)) (v.sv 2 14)) (v.sv 2 15)) (v.sv 2 22)) (v.sv 2 23))
      (v.sv 2 30)) (v.sv 2 31)) (v.sv 3 6)) (v.sv 3 7)) (v.sv 3 14)) (v.sv 3 15)) (v.sv 3 22))
      (v.sv 3 23)) (v.sv 3 30)) (v.sv 3 31)))

theorem pa5509_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 5509 =
    (okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal
      (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32
      0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE
      [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal
      (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32
      0) (maxE [(okVal (.bits 32 0) (maxE [v.m, (.float .f32 (v.sv 0 0)), (.float .f32 (v.sv 0
      1))])), (.float .f32 (v.sv 0 8)), (.float .f32 (v.sv 0 9))])), (.float .f32 (v.sv 0 16)),
      (.float .f32 (v.sv 0 17))])), (.float .f32 (v.sv 0 24)), (.float .f32 (v.sv 0 25))])),
      (.float .f32 (v.sv 1 0)), (.float .f32 (v.sv 1 1))])), (.float .f32 (v.sv 1 8)), (.float
      .f32 (v.sv 1 9))])), (.float .f32 (v.sv 1 16)), (.float .f32 (v.sv 1 17))])), (.float .f32
      (v.sv 1 24)), (.float .f32 (v.sv 1 25))])), (.float .f32 (v.sv 2 0)), (.float .f32 (v.sv 2
      1))])), (.float .f32 (v.sv 2 8)), (.float .f32 (v.sv 2 9))])), (.float .f32 (v.sv 2 16)),
      (.float .f32 (v.sv 2 17))])), (.float .f32 (v.sv 2 24)), (.float .f32 (v.sv 2 25))])),
      (.float .f32 (v.sv 3 0)), (.float .f32 (v.sv 3 1))])), (.float .f32 (v.sv 3 8)), (.float
      .f32 (v.sv 3 9))])), (.float .f32 (v.sv 3 16)), (.float .f32 (v.sv 3 17))])), (.float .f32
      (v.sv 3 24)), (.float .f32 (v.sv 3 25))])), (okVal (.bits 32 0) (maxE [(okVal (.bits 32 0)
      (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE
      [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal
      (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32
      0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE
      [(okVal (.bits 32 0) (maxE [(.float .f32 (v.sv 0 2)), (.float .f32 (v.sv 0 3))])), (.float
      .f32 (v.sv 0 10)), (.float .f32 (v.sv 0 11))])), (.float .f32 (v.sv 0 18)), (.float .f32
      (v.sv 0 19))])), (.float .f32 (v.sv 0 26)), (.float .f32 (v.sv 0 27))])), (.float .f32
      (v.sv 1 2)), (.float .f32 (v.sv 1 3))])), (.float .f32 (v.sv 1 10)), (.float .f32 (v.sv 1
      11))])), (.float .f32 (v.sv 1 18)), (.float .f32 (v.sv 1 19))])), (.float .f32 (v.sv 1
      26)), (.float .f32 (v.sv 1 27))])), (.float .f32 (v.sv 2 2)), (.float .f32 (v.sv 2 3))])),
      (.float .f32 (v.sv 2 10)), (.float .f32 (v.sv 2 11))])), (.float .f32 (v.sv 2 18)), (.float
      .f32 (v.sv 2 19))])), (.float .f32 (v.sv 2 26)), (.float .f32 (v.sv 2 27))])), (.float .f32
      (v.sv 3 2)), (.float .f32 (v.sv 3 3))])), (.float .f32 (v.sv 3 10)), (.float .f32 (v.sv 3
      11))])), (.float .f32 (v.sv 3 18)), (.float .f32 (v.sv 3 19))])), (.float .f32 (v.sv 3
      26)), (.float .f32 (v.sv 3 27))]))])), (okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE
      [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal
      (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32
      0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE
      [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal
      (.bits 32 0) (maxE [(.float .f32 (v.sv 0 4)), (.float .f32 (v.sv 0 5))])), (.float .f32
      (v.sv 0 12)), (.float .f32 (v.sv 0 13))])), (.float .f32 (v.sv 0 20)), (.float .f32 (v.sv 0
      21))])), (.float .f32 (v.sv 0 28)), (.float .f32 (v.sv 0 29))])), (.float .f32 (v.sv 1 4)),
      (.float .f32 (v.sv 1 5))])), (.float .f32 (v.sv 1 12)), (.float .f32 (v.sv 1 13))])),
      (.float .f32 (v.sv 1 20)), (.float .f32 (v.sv 1 21))])), (.float .f32 (v.sv 1 28)), (.float
      .f32 (v.sv 1 29))])), (.float .f32 (v.sv 2 4)), (.float .f32 (v.sv 2 5))])), (.float .f32
      (v.sv 2 12)), (.float .f32 (v.sv 2 13))])), (.float .f32 (v.sv 2 20)), (.float .f32 (v.sv 2
      21))])), (.float .f32 (v.sv 2 28)), (.float .f32 (v.sv 2 29))])), (.float .f32 (v.sv 3 4)),
      (.float .f32 (v.sv 3 5))])), (.float .f32 (v.sv 3 12)), (.float .f32 (v.sv 3 13))])),
      (.float .f32 (v.sv 3 20)), (.float .f32 (v.sv 3 21))])), (.float .f32 (v.sv 3 28)), (.float
      .f32 (v.sv 3 29))])), (okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits
      32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0)
      (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE
      [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal
      (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32 0) (maxE [(okVal (.bits 32
      0) (maxE [(.float .f32 (v.sv 0 6)), (.float .f32 (v.sv 0 7))])), (.float .f32 (v.sv 0 14)),
      (.float .f32 (v.sv 0 15))])), (.float .f32 (v.sv 0 22)), (.float .f32 (v.sv 0 23))])),
      (.float .f32 (v.sv 0 30)), (.float .f32 (v.sv 0 31))])), (.float .f32 (v.sv 1 6)), (.float
      .f32 (v.sv 1 7))])), (.float .f32 (v.sv 1 14)), (.float .f32 (v.sv 1 15))])), (.float .f32
      (v.sv 1 22)), (.float .f32 (v.sv 1 23))])), (.float .f32 (v.sv 1 30)), (.float .f32 (v.sv 1
      31))])), (.float .f32 (v.sv 2 6)), (.float .f32 (v.sv 2 7))])), (.float .f32 (v.sv 2 14)),
      (.float .f32 (v.sv 2 15))])), (.float .f32 (v.sv 2 22)), (.float .f32 (v.sv 2 23))])),
      (.float .f32 (v.sv 2 30)), (.float .f32 (v.sv 2 31))])), (.float .f32 (v.sv 3 6)), (.float
      .f32 (v.sv 3 7))])), (.float .f32 (v.sv 3 14)), (.float .f32 (v.sv 3 15))])), (.float .f32
      (v.sv 3 22)), (.float .f32 (v.sv 3 23))])), (.float .f32 (v.sv 3 30)), (.float .f32 (v.sv 3
      31))]))])) := by
  kernel_rfl

theorem pa5509 (p : Params) (L : Launch) (g : Nat) (v : V) {m : ℝ}
    (hm : v.m = .float .f32 m) : vPA p L g v 5509 = .float .f32 (maxPA v m) := by
  rw [pa5509_raw, hm]
  simp only [maxE_ff2, maxE_ff3, okVal_ok]
  rfl

theorem le_maxPA (v : V) (m : ℝ) : m ≤ maxPA v m := by
  simp only [maxPA, le_max_iff, le_refl, true_or]

theorem sv_le_maxPA (v : V) (m : ℝ) (c : Fin 4) {k : Nat} (hk : k < 32) :
    v.sv c k ≤ maxPA v m := by
  fin_cases c <;> interval_cases k <;>
    simp only [maxPA, le_max_iff, le_refl, true_or, or_true, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue]

/-- The plain round's scale-scaled difference `5512` and keep predicate `646`. -/
@[expose] def dPA (p : Params) (L : Launch) (g : Nat) (v : V) : Value :=
  okVal (.bits 32 0) (mulE (inP p L g v 7133) (okVal (.bits 32 0) (subE v.m
    (if okPred (setpE (.unord .ne) (vPA p L g v 5509) (.bits 32 (BitVec.ofNat 64 4286578688)))
      then vPA p L g v 5509 else .bits 32 (BitVec.ofNat 64 0)))))

@[expose] def keepPA (p : Params) (L : Launch) (g : Nat) (v : V) : Bool :=
  okPred (setpE (.ord .ge) (dPA p L g v) (.bits 32 (BitVec.ofNat 64 3238002688)))

theorem pa7256_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7256 = if keepPA p L g v then v.m else vPA p L g v 5509 := by
  kernel_rfl

theorem pa1492_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 1492 = if keepPA p L g v then .bits 32 (BitVec.ofNat 64 1065353216)
      else okVal (.bits 32 0) (ex2E true (dPA p L g v)) := by
  kernel_rfl

theorem pa5514_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 5514 = if keepPA p L g v then v.m else
      (if okPred (setpE (.unord .ne) (vPA p L g v 5509) (.bits 32 (BitVec.ofNat 64 4286578688)))
        then vPA p L g v 5509 else .bits 32 (BitVec.ofNat 64 0)) := by
  kernel_rfl

theorem dPA_eq (p : Params) (L : Launch) (g : Nat) (v : V) {m σ : ℝ}
    (hm : v.m = .float .f32 m)
    (hσ : Assumption.readEReal .f32 (inP p L g v 7133) = some (.ok (σ : EReal))) :
    dPA p L g v = .float .f32 (σ * (m - maxPA v m)) := by
  unfold dPA
  rw [pa5509 p L g v hm, setpE_ne_ninf]
  simp only [okPred, ↓reduceIte, hm, subE_ff, okVal_ok, mulE_sf hσ]

/-- **The plain round's maximum, keep test and factor** (pcs 6731-6889): with the previous
maximum `m` and the scale `σ`, the round's maximum `M` (`maxPA`) is kept unless
`σ (m - M) < -8`; the factor is one (as the bits of `1.0`) when kept, else `2 ^ (σ (m - M))`. -/
theorem pa_closed (p : Params) (L : Launch) (g : Nat) (v : V) {m σ : ℝ}
    (hm : v.m = .float .f32 m)
    (hσ : Assumption.readEReal .f32 (inP p L g v 7133) = some (.ok (σ : EReal))) :
    keepPA p L g v = decide (-8 ≤ σ * (m - maxPA v m)) ∧
    vPA p L g v 7256 = .float .f32 (if -8 ≤ σ * (m - maxPA v m) then m else maxPA v m) ∧
    vPA p L g v 5514 = .float .f32 (if -8 ≤ σ * (m - maxPA v m) then m else maxPA v m) ∧
    vPA p L g v 1492 = if -8 ≤ σ * (m - maxPA v m) then .bits 32 (BitVec.ofNat 64 1065353216)
      else .float .f32 (Real.rpow 2 (σ * (m - maxPA v m))) := by
  have hk : keepPA p L g v = decide (-8 ≤ σ * (m - maxPA v m)) := by
    unfold keepPA
    rw [dPA_eq p L g v hm hσ, setpE_ge_m8]
    rfl
  refine ⟨hk, ?_, ?_, ?_⟩
  · rw [pa7256_raw, hk, pa5509 p L g v hm, hm]
    split_ifs <;> simp_all
  · rw [pa5514_raw, hk, pa5509 p L g v hm, setpE_ne_ninf, hm]
    split_ifs <;> simp_all [okPred]
  · rw [pa1492_raw, hk, dPA_eq p L g v hm hσ, ex2E_fin rfl]
    split_ifs <;> simp_all

/-- The plain round's row-sum inputs: the 128 exponentials `x`, the row sum `l`, the factor
value `fv`. -/
@[expose] def wPE (x : ℕ → ℝ) (l : ℝ) (fv : Value) (W : ℕ → Value) : ℕ → Value := fun r =>
  if 1493 ≤ r ∧ r < 1605 then .float .f32 (x (r - 1493))
  else if 5128 ≤ r ∧ r ≤ 5173 ∧ (r - 5128) % 3 = 0 then .float .f32 (x (112 + (r - 5128) / 3))
  else if r = 7257 then .float .f32 l
  else if r = 1492 then fv
  else W r

theorem pe_raw (x : ℕ → ℝ) (l : ℝ) (fv : Value) (W : ℕ → Value) :
    chainV (wPE x l fv W) pcsPE 7257 =
    (okVal (.bits 32 0) (addE (splitValue 64 (okVal (.bits 64 0) (add2E (okVal (.bits 64 0)
      (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (joinValue
      (okVal (.bits 32 0) (mulE (.float .f32 l) fv)) (.bits 32 (BitVec.ofNat 64 0))) (joinValue
      (.float .f32 (x 0)) (.float .f32 (x 1))))) (joinValue (.float .f32 (x 8)) (.float .f32 (x
      9))))) (joinValue (.float .f32 (x 16)) (.float .f32 (x 17))))) (joinValue (.float .f32 (x
      24)) (.float .f32 (x 25))))) (joinValue (.float .f32 (x 32)) (.float .f32 (x 33)))))
      (joinValue (.float .f32 (x 40)) (.float .f32 (x 41))))) (joinValue (.float .f32 (x 44))
      (.float .f32 (x 45))))) (joinValue (.float .f32 (x 52)) (.float .f32 (x 53))))) (joinValue
      (.float .f32 (x 56)) (.float .f32 (x 57))))) (joinValue (.float .f32 (x 64)) (.float .f32
      (x 65))))) (joinValue (.float .f32 (x 68)) (.float .f32 (x 69))))) (joinValue (.float .f32
      (x 76)) (.float .f32 (x 77))))) (joinValue (.float .f32 (x 80)) (.float .f32 (x 81)))))
      (joinValue (.float .f32 (x 88)) (.float .f32 (x 89))))) (joinValue (.float .f32 (x 96))
      (.float .f32 (x 97))))) (joinValue (.float .f32 (x 104)) (.float .f32 (x 105))))) (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (joinValue (.float .f32 (x 2)) (.float .f32 (x 3)))
      (joinValue (.float .f32 (x 10)) (.float .f32 (x 11))))) (joinValue (.float .f32 (x 18))
      (.float .f32 (x 19))))) (joinValue (.float .f32 (x 26)) (.float .f32 (x 27))))) (joinValue
      (.float .f32 (x 34)) (.float .f32 (x 35))))) (joinValue (.float .f32 (x 42)) (.float .f32
      (x 43))))) (joinValue (.float .f32 (x 46)) (.float .f32 (x 47))))) (joinValue (.float .f32
      (x 54)) (.float .f32 (x 55))))) (joinValue (.float .f32 (x 58)) (.float .f32 (x 59)))))
      (joinValue (.float .f32 (x 66)) (.float .f32 (x 67))))) (joinValue (.float .f32 (x 70))
      (.float .f32 (x 71))))) (joinValue (.float .f32 (x 78)) (.float .f32 (x 79))))) (joinValue
      (.float .f32 (x 82)) (.float .f32 (x 83))))) (joinValue (.float .f32 (x 90)) (.float .f32
      (x 91))))) (joinValue (.float .f32 (x 98)) (.float .f32 (x 99))))) (joinValue (.float .f32
      (x 106)) (.float .f32 (x 107))))))) (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (joinValue (.float .f32 (x 4)) (.float .f32 (x 5))) (joinValue (.float
      .f32 (x 12)) (.float .f32 (x 13))))) (joinValue (.float .f32 (x 20)) (.float .f32 (x
      21))))) (joinValue (.float .f32 (x 28)) (.float .f32 (x 29))))) (joinValue (.float .f32 (x
      36)) (.float .f32 (x 37))))) (joinValue (.float .f32 (x 112)) (.float .f32 (x 113)))))
      (joinValue (.float .f32 (x 48)) (.float .f32 (x 49))))) (joinValue (.float .f32 (x 116))
      (.float .f32 (x 117))))) (joinValue (.float .f32 (x 60)) (.float .f32 (x 61))))) (joinValue
      (.float .f32 (x 120)) (.float .f32 (x 121))))) (joinValue (.float .f32 (x 72)) (.float .f32
      (x 73))))) (joinValue (.float .f32 (x 124)) (.float .f32 (x 125))))) (joinValue (.float
      .f32 (x 84)) (.float .f32 (x 85))))) (joinValue (.float .f32 (x 92)) (.float .f32 (x
      93))))) (joinValue (.float .f32 (x 100)) (.float .f32 (x 101))))) (joinValue (.float .f32
      (x 108)) (.float .f32 (x 109))))) (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (joinValue
      (.float .f32 (x 6)) (.float .f32 (x 7))) (joinValue (.float .f32 (x 14)) (.float .f32 (x
      15))))) (joinValue (.float .f32 (x 22)) (.float .f32 (x 23))))) (joinValue (.float .f32 (x
      30)) (.float .f32 (x 31))))) (joinValue (.float .f32 (x 38)) (.float .f32 (x 39)))))
      (joinValue (.float .f32 (x 114)) (.float .f32 (x 115))))) (joinValue (.float .f32 (x 50))
      (.float .f32 (x 51))))) (joinValue (.float .f32 (x 118)) (.float .f32 (x 119)))))
      (joinValue (.float .f32 (x 62)) (.float .f32 (x 63))))) (joinValue (.float .f32 (x 122))
      (.float .f32 (x 123))))) (joinValue (.float .f32 (x 74)) (.float .f32 (x 75))))) (joinValue
      (.float .f32 (x 126)) (.float .f32 (x 127))))) (joinValue (.float .f32 (x 86)) (.float .f32
      (x 87))))) (joinValue (.float .f32 (x 94)) (.float .f32 (x 95))))) (joinValue (.float .f32
      (x 102)) (.float .f32 (x 103))))) (joinValue (.float .f32 (x 110)) (.float .f32 (x
      111)))))))))).1 (splitValue 64 (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (joinValue (okVal (.bits 32
      0) (mulE (.float .f32 l) fv)) (.bits 32 (BitVec.ofNat 64 0))) (joinValue (.float .f32 (x
      0)) (.float .f32 (x 1))))) (joinValue (.float .f32 (x 8)) (.float .f32 (x 9))))) (joinValue
      (.float .f32 (x 16)) (.float .f32 (x 17))))) (joinValue (.float .f32 (x 24)) (.float .f32
      (x 25))))) (joinValue (.float .f32 (x 32)) (.float .f32 (x 33))))) (joinValue (.float .f32
      (x 40)) (.float .f32 (x 41))))) (joinValue (.float .f32 (x 44)) (.float .f32 (x 45)))))
      (joinValue (.float .f32 (x 52)) (.float .f32 (x 53))))) (joinValue (.float .f32 (x 56))
      (.float .f32 (x 57))))) (joinValue (.float .f32 (x 64)) (.float .f32 (x 65))))) (joinValue
      (.float .f32 (x 68)) (.float .f32 (x 69))))) (joinValue (.float .f32 (x 76)) (.float .f32
      (x 77))))) (joinValue (.float .f32 (x 80)) (.float .f32 (x 81))))) (joinValue (.float .f32
      (x 88)) (.float .f32 (x 89))))) (joinValue (.float .f32 (x 96)) (.float .f32 (x 97)))))
      (joinValue (.float .f32 (x 104)) (.float .f32 (x 105))))) (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (joinValue (.float .f32 (x 2)) (.float .f32 (x 3))) (joinValue (.float .f32 (x
      10)) (.float .f32 (x 11))))) (joinValue (.float .f32 (x 18)) (.float .f32 (x 19)))))
      (joinValue (.float .f32 (x 26)) (.float .f32 (x 27))))) (joinValue (.float .f32 (x 34))
      (.float .f32 (x 35))))) (joinValue (.float .f32 (x 42)) (.float .f32 (x 43))))) (joinValue
      (.float .f32 (x 46)) (.float .f32 (x 47))))) (joinValue (.float .f32 (x 54)) (.float .f32
      (x 55))))) (joinValue (.float .f32 (x 58)) (.float .f32 (x 59))))) (joinValue (.float .f32
      (x 66)) (.float .f32 (x 67))))) (joinValue (.float .f32 (x 70)) (.float .f32 (x 71)))))
      (joinValue (.float .f32 (x 78)) (.float .f32 (x 79))))) (joinValue (.float .f32 (x 82))
      (.float .f32 (x 83))))) (joinValue (.float .f32 (x 90)) (.float .f32 (x 91))))) (joinValue
      (.float .f32 (x 98)) (.float .f32 (x 99))))) (joinValue (.float .f32 (x 106)) (.float .f32
      (x 107))))))) (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0)
      (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (joinValue (.float .f32 (x 4)) (.float .f32 (x 5))) (joinValue (.float .f32 (x 12)) (.float
      .f32 (x 13))))) (joinValue (.float .f32 (x 20)) (.float .f32 (x 21))))) (joinValue (.float
      .f32 (x 28)) (.float .f32 (x 29))))) (joinValue (.float .f32 (x 36)) (.float .f32 (x
      37))))) (joinValue (.float .f32 (x 112)) (.float .f32 (x 113))))) (joinValue (.float .f32
      (x 48)) (.float .f32 (x 49))))) (joinValue (.float .f32 (x 116)) (.float .f32 (x 117)))))
      (joinValue (.float .f32 (x 60)) (.float .f32 (x 61))))) (joinValue (.float .f32 (x 120))
      (.float .f32 (x 121))))) (joinValue (.float .f32 (x 72)) (.float .f32 (x 73))))) (joinValue
      (.float .f32 (x 124)) (.float .f32 (x 125))))) (joinValue (.float .f32 (x 84)) (.float .f32
      (x 85))))) (joinValue (.float .f32 (x 92)) (.float .f32 (x 93))))) (joinValue (.float .f32
      (x 100)) (.float .f32 (x 101))))) (joinValue (.float .f32 (x 108)) (.float .f32 (x 109)))))
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (joinValue (.float .f32 (x 6)) (.float .f32
      (x 7))) (joinValue (.float .f32 (x 14)) (.float .f32 (x 15))))) (joinValue (.float .f32 (x
      22)) (.float .f32 (x 23))))) (joinValue (.float .f32 (x 30)) (.float .f32 (x 31)))))
      (joinValue (.float .f32 (x 38)) (.float .f32 (x 39))))) (joinValue (.float .f32 (x 114))
      (.float .f32 (x 115))))) (joinValue (.float .f32 (x 50)) (.float .f32 (x 51))))) (joinValue
      (.float .f32 (x 118)) (.float .f32 (x 119))))) (joinValue (.float .f32 (x 62)) (.float .f32
      (x 63))))) (joinValue (.float .f32 (x 122)) (.float .f32 (x 123))))) (joinValue (.float
      .f32 (x 74)) (.float .f32 (x 75))))) (joinValue (.float .f32 (x 126)) (.float .f32 (x
      127))))) (joinValue (.float .f32 (x 86)) (.float .f32 (x 87))))) (joinValue (.float .f32 (x
      94)) (.float .f32 (x 95))))) (joinValue (.float .f32 (x 102)) (.float .f32 (x 103)))))
      (joinValue (.float .f32 (x 110)) (.float .f32 (x 111)))))))))).2)) := by
  kernel_rfl

/-- The plain round's row-sum tree. -/
@[expose] def sumPE (x : ℕ → ℝ) (lf : ℝ) : ℝ :=
    (((((((((((((((((((lf + (x 0)) + (x 8)) + (x 16)) + (x 24)) + (x 32)) + (x 40)) + (x 44)) +
      (x 52)) + (x 56)) + (x 64)) + (x 68)) + (x 76)) + (x 80)) + (x 88)) + (x 96)) + (x 104)) +
      ((((((((((((((((x 2) + (x 10)) + (x 18)) + (x 26)) + (x 34)) + (x 42)) + (x 46)) + (x 54))
      + (x 58)) + (x 66)) + (x 70)) + (x 78)) + (x 82)) + (x 90)) + (x 98)) + (x 106))) +
      (((((((((((((((((x 4) + (x 12)) + (x 20)) + (x 28)) + (x 36)) + (x 112)) + (x 48)) + (x
      116)) + (x 60)) + (x 120)) + (x 72)) + (x 124)) + (x 84)) + (x 92)) + (x 100)) + (x 108)) +
      ((((((((((((((((x 6) + (x 14)) + (x 22)) + (x 30)) + (x 38)) + (x 114)) + (x 50)) + (x
      118)) + (x 62)) + (x 122)) + (x 74)) + (x 126)) + (x 86)) + (x 94)) + (x 102)) + (x 110))))
      + ((((((((((((((((((0 + (x 1)) + (x 9)) + (x 17)) + (x 25)) + (x 33)) + (x 41)) + (x 45)) +
      (x 53)) + (x 57)) + (x 65)) + (x 69)) + (x 77)) + (x 81)) + (x 89)) + (x 97)) + (x 105)) +
      ((((((((((((((((x 3) + (x 11)) + (x 19)) + (x 27)) + (x 35)) + (x 43)) + (x 47)) + (x 55))
      + (x 59)) + (x 67)) + (x 71)) + (x 79)) + (x 83)) + (x 91)) + (x 99)) + (x 107))) +
      (((((((((((((((((x 5) + (x 13)) + (x 21)) + (x 29)) + (x 37)) + (x 113)) + (x 49)) + (x
      117)) + (x 61)) + (x 121)) + (x 73)) + (x 125)) + (x 85)) + (x 93)) + (x 101)) + (x 109)) +
      ((((((((((((((((x 7) + (x 15)) + (x 23)) + (x 31)) + (x 39)) + (x 115)) + (x 51)) + (x
      119)) + (x 63)) + (x 123)) + (x 75)) + (x 127)) + (x 87)) + (x 95)) + (x 103)) + (x
      111)))))

theorem pe_closed (x : ℕ → ℝ) (l fa : ℝ) (W : ℕ → Value) :
    chainV (wPE x l (.float .f32 fa) W) pcsPE 7257 = .float .f32 (sumPE x (l * fa)) := by
  rw [pe_raw]
  simp only [mulE_ff, okVal_ok, joinValue_fl, add2E_fb_ff, add2E_ff_ff, split_join_pair, addE_ff]
  rfl

theorem pe_closed_one (x : ℕ → ℝ) (l : ℝ) (W : ℕ → Value) :
    chainV (wPE x l (.bits 32 (BitVec.ofNat 64 1065353216)) W) pcsPE 7257 =
      .float .f32 (sumPE x (l * 1)) := by
  rw [pe_raw]
  simp only [mulE_fone, okVal_ok, joinValue_fl, add2E_fb_ff, add2E_ff_ff, split_join_pair,
    addE_ff]
  rfl

/-- The row-sum tree is the sum. -/
theorem sumPE_eq (x : ℕ → ℝ) (lf : ℝ) : sumPE x lf = lf + ∑ i ∈ Finset.range 128, x i := by
  simp only [sumPE, Finset.sum_range_succ, Finset.sum_range_zero]
  ring


/-! ### An all-masked previous maximum (`v.m = -∞`) -/

theorem pa5509_ninf (p : Params) (L : Launch) (g : Nat) (v : V) (hm : v.m = ninfB) :
    vPA p L g v 5509 = .float .f32 (maxPA v (v.sv 0 0)) := by
  rw [pa5509_raw, hm]
  simp only [maxE_n3, maxE_ff2, maxE_ff3, okVal_ok]
  rfl

theorem dPA_ninf (p : Params) (L : Launch) (g : Nat) (v : V) (hm : v.m = ninfB) {σ : ℝ}
    (hσ : Assumption.readEReal .f32 (inP p L g v 7133) = some (.ok (σ : EReal))) (h0 : 0 < σ) :
    dPA p L g v = ninfB := by
  unfold dPA
  rw [pa5509_ninf p L g v hm, setpE_ne_ninf]
  simp only [okPred, ↓reduceIte, hm, subE_nf, okVal_ok, mulE_s_ninf hσ h0]

/-- **The plain round after an all-masked maximum** (`v.m = -∞`): the lazy test fails, the
round's maximum is the scores' (`maxPA v (v.sv 0 0)`), and the factor is `2 ^ (-∞) = 0`. -/
theorem pa_ninf (p : Params) (L : Launch) (g : Nat) (v : V) (hm : v.m = ninfB) {σ : ℝ}
    (hσ : Assumption.readEReal .f32 (inP p L g v 7133) = some (.ok (σ : EReal))) (h0 : 0 < σ) :
    keepPA p L g v = false ∧
    vPA p L g v 7256 = .float .f32 (maxPA v (v.sv 0 0)) ∧
    vPA p L g v 5514 = .float .f32 (maxPA v (v.sv 0 0)) ∧
    vPA p L g v 1492 = .float .f32 0 := by
  have hk : keepPA p L g v = false := by
    unfold keepPA
    rw [dPA_ninf p L g v hm hσ h0, setpE_ge_ninf]
    rfl
  refine ⟨hk, ?_, ?_, ?_⟩
  · rw [pa7256_raw, hk, pa5509_ninf p L g v hm]
    rfl
  · rw [pa5514_raw, hk, pa5509_ninf p L g v hm, setpE_ne_ninf]
    rfl
  · rw [pa1492_raw, hk, dPA_ninf p L g v hm hσ h0]
    simp only [Bool.false_eq_true, ↓reduceIte, ex2E_ninf, okVal_ok]

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Assumption PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

/-- The classification of a launch word `n < 2 ^ 32` that decodes to the finite positive `s`. -/
theorem classify_word {n : Nat} {s : ℚ} (h32 : n < 2 ^ 32) (hs : f32Value n = some s)
    (hs0 : 0 < s) : classify .f32 (.bits 32 (paramW n)) = .ok (FVal.fin s) := by
  have hx : (truncBits 32 (BitVec.ofNat 64 n)).toNat = n := by
    simp only [truncBits, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt h32,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  have hs' := hs
  rw [← hx] at hs'
  simp only [f32Value, FloatFmt.decode, Option.bind_eq_some_iff] at hs'
  obtain ⟨w, hw, hn⟩ := hs'
  have hb : (Value.bits 32 (truncBits 32 (BitVec.ofNat 64 n))).bytes = FloatFmt.f32.bytes := rfl
  cases w with
  | zero _ =>
    simp only [FVal.num, Option.some.injEq] at hn; subst hn; exact absurd hs0 (lt_irrefl 0)
  | fin q =>
    simp only [FVal.num, Option.some.injEq] at hn
    subst hn
    simp [classify, Value.bitPattern, hb, hw, pure, Except.pure]
  | inf _ => simp [FVal.num] at hn
  | nan _ => simp [FVal.num] at hn

/-- **The exponent scale word reads as `abiFloat p.scaleLog2Bits`**, a positive real. -/
theorem scale_read {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    readEReal .f32 (.bits 32 (paramW p.scaleLog2Bits)) =
      some (.ok ((abiFloat p.scaleLog2Bits : ℝ) : EReal)) ∧ 0 < abiFloat p.scaleLog2Bits := by
  obtain ⟨s, hs, hs0, h32⟩ := Math.scale_word hp
  have hc := classify_word h32 hs hs0
  refine ⟨?_, by simp [abiFloat, hs, hs0]⟩
  simp only [readEReal, hc, readEReal.ofDatum, pure, Except.pure, abiFloat, hs, Option.getD_some]


theorem trunc32_and (y : BitVec 64) : truncBits 32 y = y &&& BitVec.ofNat 64 (2 ^ 32 - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_and]
  rw [show (2 ^ 32 - 1) % 2 ^ 64 = 2 ^ 32 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  omega
theorem ofNat_div32 (y : BitVec 64) : BitVec.ofNat 64 (y.toNat / 2 ^ 32) = y >>> 32 := by
  apply BitVec.eq_of_toNat_eq
  have := y.isLt
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega
theorem lo_hi (x : BitVec 64) (h : x.toNat < 2 ^ 32) :
    truncBits 32 (x ||| x <<< 32) = x ∧
    truncBits 32 (BitVec.ofNat 64 ((x ||| x <<< 32).toNat / 2 ^ 32)) = x := by
  have hor : (x ||| x <<< 32).toNat = x.toNat * 2 ^ 32 + x.toNat := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by
      rw [Nat.shiftLeft_eq]; have : x.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 :=
        Nat.mul_lt_mul_of_pos_right h (by norm_num)
      omega), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]
  have hm : (x.toNat * 2 ^ 32 + x.toNat) % 2 ^ 32 = x.toNat := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  have hd : (x.toNat * 2 ^ 32 + x.toNat) / 2 ^ 32 = x.toNat := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt h, Nat.zero_add]
  have h64 : x.toNat < 2 ^ 64 := x.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [truncBits, BitVec.toNat_ofNat, hor, hm, hd, Nat.mod_eq_of_lt h64,
      Nat.mod_eq_of_lt h]

theorem valFloat_f (x : ℝ) : valFloat .f32 (.float .f32 x) = .ok x := rfl


theorem swLane_f (x : ℝ) : swLane (.float .f32 x) = Real.rpow 2 x := rfl

theorem joinValue_ff (a b : ℝ) :
    joinValue (.float .f32 a) (.float .f32 b) = .pair (.float .f32 a) (.float .f32 b) := rfl

theorem scale_pair {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    pairRead (joinValue (w32 (paramW p.scaleLog2Bits)) (w32 (paramW p.scaleLog2Bits))) =
      some (.ok ((abiFloat p.scaleLog2Bits : EReal), (abiFloat p.scaleLog2Bits : EReal))) := by
  obtain ⟨s, hs, hs0, h32⟩ := Math.scale_word hp
  have hw : paramW p.scaleLog2Bits = BitVec.ofNat 64 p.scaleLog2Bits := by
    apply BitVec.eq_of_toNat_eq
    simp only [paramW, truncBits, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : p.scaleLog2Bits < 2 ^ 64), Nat.mod_eq_of_lt h32,
      Nat.mod_eq_of_lt (by omega : p.scaleLog2Bits < 2 ^ 64)]
  have hj : splitValue 64 (joinValue (w32 (paramW p.scaleLog2Bits))
      (w32 (paramW p.scaleLog2Bits))) =
      (w32 (paramW p.scaleLog2Bits), w32 (paramW p.scaleLog2Bits)) := by
    have hjv : ∀ x : BitVec 64, joinValue (.bits 32 x) (.bits 32 x) =
        .bits 64 (x ||| x <<< 32) := fun x => by simp [joinValue]
    rw [hw, w32, hjv]
    have hl : (BitVec.ofNat 64 p.scaleLog2Bits).toNat < 2 ^ 32 := by
      simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨e1, e2⟩ := lo_hi _ hl
    simp only [splitValue, Nat.reduceDiv, e1, e2]
  have hr := (scale_read hp).1
  simp only [pairRead, hj, hr, pure, Except.pure]

theorem fma2E_sc {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (a b c d : ℝ) :
    fma2E (.pair (.float .f32 a) (.float .f32 b))
      (joinValue (w32 (paramW p.scaleLog2Bits)) (w32 (paramW p.scaleLog2Bits)))
      (.pair (.float .f32 c) (.float .f32 d)) =
    .ok (.pair (.float .f32 (a * abiFloat p.scaleLog2Bits + c))
      (.float .f32 (b * abiFloat p.scaleLog2Bits + d))) := by
  unfold fma2E
  simp only [idealFma2, pairRead_ff, scale_pair hp, bindRead, mulEReal, addEReal,
    EReal.coe_ne_top, EReal.coe_ne_bot, or_self, and_false, ↓reduceIte,
    Option.bind_some, ← EReal.coe_mul, ← EReal.coe_add, erealValue_coe, pure, Except.pure]

theorem joinValue_pp (a b c d : Value) :
    joinValue (.pair a b) (.pair c d) = .pair (.pair a b) (.pair c d) := rfl

/-- The plain exponent stretch's inputs (`vP0`'s). -/
@[expose] def pbIn (p : Params) (L : Launch) (g : Nat) (v : V) : ℕ → Value := fun r =>
  if r = 1230 then negS p
  else if r = 8692 then
    joinValue (w32 (paramW p.scaleLog2Bits)) (w32 (paramW p.scaleLog2Bits))
  else vPA p L g v r

theorem vP0_eq (p : Params) (L : Launch) (g : Nat) (v : V) :
    vP0 p L g v = chainV (pbIn p L g v) pcsPB := rfl

theorem pa_pair_8690 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 8690 = .pair (.float .f32 (v.sv 0 0)) (.float .f32 (v.sv 0 1)) := by
  kernel_rfl

theorem pa_pair_8689 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 8689 = .pair (.float .f32 (v.sv 0 2)) (.float .f32 (v.sv 0 3)) := by
  kernel_rfl

theorem pa_pair_8688 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 8688 = .pair (.float .f32 (v.sv 0 4)) (.float .f32 (v.sv 0 5)) := by
  kernel_rfl

theorem pa_pair_8687 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 8687 = .pair (.float .f32 (v.sv 0 6)) (.float .f32 (v.sv 0 7)) := by
  kernel_rfl

theorem pa_pair_7431 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7431 = .pair (.float .f32 (v.sv 0 8)) (.float .f32 (v.sv 0 9)) := by
  kernel_rfl

theorem pa_pair_7432 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7432 = .pair (.float .f32 (v.sv 0 10)) (.float .f32 (v.sv 0 11)) := by
  kernel_rfl

theorem pa_pair_7433 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7433 = .pair (.float .f32 (v.sv 0 12)) (.float .f32 (v.sv 0 13)) := by
  kernel_rfl

theorem pa_pair_7434 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7434 = .pair (.float .f32 (v.sv 0 14)) (.float .f32 (v.sv 0 15)) := by
  kernel_rfl

theorem pa_pair_7435 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7435 = .pair (.float .f32 (v.sv 0 16)) (.float .f32 (v.sv 0 17)) := by
  kernel_rfl

theorem pa_pair_7436 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7436 = .pair (.float .f32 (v.sv 0 18)) (.float .f32 (v.sv 0 19)) := by
  kernel_rfl

theorem pa_pair_7437 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7437 = .pair (.float .f32 (v.sv 0 20)) (.float .f32 (v.sv 0 21)) := by
  kernel_rfl

theorem pa_pair_7438 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7438 = .pair (.float .f32 (v.sv 0 22)) (.float .f32 (v.sv 0 23)) := by
  kernel_rfl

theorem pa_pair_7439 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7439 = .pair (.float .f32 (v.sv 0 24)) (.float .f32 (v.sv 0 25)) := by
  kernel_rfl

theorem pa_pair_7440 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7440 = .pair (.float .f32 (v.sv 0 26)) (.float .f32 (v.sv 0 27)) := by
  kernel_rfl

theorem pa_pair_7441 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7441 = .pair (.float .f32 (v.sv 0 28)) (.float .f32 (v.sv 0 29)) := by
  kernel_rfl

theorem pa_pair_7442 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7442 = .pair (.float .f32 (v.sv 0 30)) (.float .f32 (v.sv 0 31)) := by
  kernel_rfl

theorem pa_pair_7443 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7443 = .pair (.float .f32 (v.sv 1 0)) (.float .f32 (v.sv 1 1)) := by
  kernel_rfl

theorem pa_pair_7444 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7444 = .pair (.float .f32 (v.sv 1 2)) (.float .f32 (v.sv 1 3)) := by
  kernel_rfl

theorem pa_pair_7445 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7445 = .pair (.float .f32 (v.sv 1 4)) (.float .f32 (v.sv 1 5)) := by
  kernel_rfl

theorem pa_pair_7446 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7446 = .pair (.float .f32 (v.sv 1 6)) (.float .f32 (v.sv 1 7)) := by
  kernel_rfl

theorem pa_pair_7447 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7447 = .pair (.float .f32 (v.sv 1 8)) (.float .f32 (v.sv 1 9)) := by
  kernel_rfl

theorem pa_pair_7448 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7448 = .pair (.float .f32 (v.sv 1 10)) (.float .f32 (v.sv 1 11)) := by
  kernel_rfl

theorem pa_pair_7449 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7449 = .pair (.float .f32 (v.sv 1 12)) (.float .f32 (v.sv 1 13)) := by
  kernel_rfl

theorem pa_pair_7450 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7450 = .pair (.float .f32 (v.sv 1 14)) (.float .f32 (v.sv 1 15)) := by
  kernel_rfl

theorem pa_pair_7451 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7451 = .pair (.float .f32 (v.sv 1 16)) (.float .f32 (v.sv 1 17)) := by
  kernel_rfl

theorem pa_pair_7452 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7452 = .pair (.float .f32 (v.sv 1 18)) (.float .f32 (v.sv 1 19)) := by
  kernel_rfl

theorem pa_pair_7453 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7453 = .pair (.float .f32 (v.sv 1 20)) (.float .f32 (v.sv 1 21)) := by
  kernel_rfl

theorem pa_pair_7454 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7454 = .pair (.float .f32 (v.sv 1 22)) (.float .f32 (v.sv 1 23)) := by
  kernel_rfl

theorem pa_pair_7455 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7455 = .pair (.float .f32 (v.sv 1 24)) (.float .f32 (v.sv 1 25)) := by
  kernel_rfl

theorem pa_pair_7456 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7456 = .pair (.float .f32 (v.sv 1 26)) (.float .f32 (v.sv 1 27)) := by
  kernel_rfl

theorem pa_pair_7457 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7457 = .pair (.float .f32 (v.sv 1 28)) (.float .f32 (v.sv 1 29)) := by
  kernel_rfl

theorem pa_pair_7458 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7458 = .pair (.float .f32 (v.sv 1 30)) (.float .f32 (v.sv 1 31)) := by
  kernel_rfl

theorem pa_pair_7459 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7459 = .pair (.float .f32 (v.sv 2 0)) (.float .f32 (v.sv 2 1)) := by
  kernel_rfl

theorem pa_pair_7460 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7460 = .pair (.float .f32 (v.sv 2 2)) (.float .f32 (v.sv 2 3)) := by
  kernel_rfl

theorem pa_pair_7461 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7461 = .pair (.float .f32 (v.sv 2 4)) (.float .f32 (v.sv 2 5)) := by
  kernel_rfl

theorem pa_pair_7462 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7462 = .pair (.float .f32 (v.sv 2 6)) (.float .f32 (v.sv 2 7)) := by
  kernel_rfl

theorem pa_pair_7463 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7463 = .pair (.float .f32 (v.sv 2 8)) (.float .f32 (v.sv 2 9)) := by
  kernel_rfl

theorem pa_pair_7464 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7464 = .pair (.float .f32 (v.sv 2 10)) (.float .f32 (v.sv 2 11)) := by
  kernel_rfl

theorem pa_pair_7465 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7465 = .pair (.float .f32 (v.sv 2 12)) (.float .f32 (v.sv 2 13)) := by
  kernel_rfl

theorem pa_pair_7466 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7466 = .pair (.float .f32 (v.sv 2 14)) (.float .f32 (v.sv 2 15)) := by
  kernel_rfl

theorem pa_pair_7467 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7467 = .pair (.float .f32 (v.sv 2 16)) (.float .f32 (v.sv 2 17)) := by
  kernel_rfl

theorem pa_pair_7468 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7468 = .pair (.float .f32 (v.sv 2 18)) (.float .f32 (v.sv 2 19)) := by
  kernel_rfl

theorem pa_pair_7469 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7469 = .pair (.float .f32 (v.sv 2 20)) (.float .f32 (v.sv 2 21)) := by
  kernel_rfl

theorem pa_pair_7470 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7470 = .pair (.float .f32 (v.sv 2 22)) (.float .f32 (v.sv 2 23)) := by
  kernel_rfl

theorem pa_pair_7471 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7471 = .pair (.float .f32 (v.sv 2 24)) (.float .f32 (v.sv 2 25)) := by
  kernel_rfl

theorem pa_pair_7472 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7472 = .pair (.float .f32 (v.sv 2 26)) (.float .f32 (v.sv 2 27)) := by
  kernel_rfl

theorem pa_pair_7473 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7473 = .pair (.float .f32 (v.sv 2 28)) (.float .f32 (v.sv 2 29)) := by
  kernel_rfl

theorem pa_pair_7474 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7474 = .pair (.float .f32 (v.sv 2 30)) (.float .f32 (v.sv 2 31)) := by
  kernel_rfl

theorem pa_pair_7475 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7475 = .pair (.float .f32 (v.sv 3 0)) (.float .f32 (v.sv 3 1)) := by
  kernel_rfl

theorem pa_pair_7476 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7476 = .pair (.float .f32 (v.sv 3 2)) (.float .f32 (v.sv 3 3)) := by
  kernel_rfl

theorem pa_pair_7477 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7477 = .pair (.float .f32 (v.sv 3 4)) (.float .f32 (v.sv 3 5)) := by
  kernel_rfl

theorem pa_pair_7478 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7478 = .pair (.float .f32 (v.sv 3 6)) (.float .f32 (v.sv 3 7)) := by
  kernel_rfl

theorem pa_pair_7479 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7479 = .pair (.float .f32 (v.sv 3 8)) (.float .f32 (v.sv 3 9)) := by
  kernel_rfl

theorem pa_pair_7480 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7480 = .pair (.float .f32 (v.sv 3 10)) (.float .f32 (v.sv 3 11)) := by
  kernel_rfl

theorem pa_pair_7481 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7481 = .pair (.float .f32 (v.sv 3 12)) (.float .f32 (v.sv 3 13)) := by
  kernel_rfl

theorem pa_pair_7482 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7482 = .pair (.float .f32 (v.sv 3 14)) (.float .f32 (v.sv 3 15)) := by
  kernel_rfl

theorem pa_pair_7483 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7483 = .pair (.float .f32 (v.sv 3 16)) (.float .f32 (v.sv 3 17)) := by
  kernel_rfl

theorem pa_pair_7484 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7484 = .pair (.float .f32 (v.sv 3 18)) (.float .f32 (v.sv 3 19)) := by
  kernel_rfl

theorem pa_pair_7485 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7485 = .pair (.float .f32 (v.sv 3 20)) (.float .f32 (v.sv 3 21)) := by
  kernel_rfl

theorem pa_pair_7486 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7486 = .pair (.float .f32 (v.sv 3 22)) (.float .f32 (v.sv 3 23)) := by
  kernel_rfl

theorem pa_pair_7487 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7487 = .pair (.float .f32 (v.sv 3 24)) (.float .f32 (v.sv 3 25)) := by
  kernel_rfl

theorem pa_pair_7488 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7488 = .pair (.float .f32 (v.sv 3 26)) (.float .f32 (v.sv 3 27)) := by
  kernel_rfl

theorem pa_pair_7489 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7489 = .pair (.float .f32 (v.sv 3 28)) (.float .f32 (v.sv 3 29)) := by
  kernel_rfl

theorem pa_pair_7490 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v 7490 = .pair (.float .f32 (v.sv 3 30)) (.float .f32 (v.sv 3 31)) := by
  kernel_rfl
end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.Assumption

noncomputable section


theorem erealValue_top' : erealValue .f32 ⊤ = .bits 32 (BitVec.ofNat 64 0x7F800000) := by
  unfold erealValue; simp only [↓reduceIte]; rfl

theorem readEReal_ereal (x : EReal) : readEReal .f32 (erealValue .f32 x) = some (.ok x) := by
  induction x using EReal.rec with
  | bot => rw [erealValue_bot']; exact PTX.V5.Core.readEReal_negInf
  | coe r =>
    simp [erealValue, EReal.coe_ne_top, EReal.coe_ne_bot, readEReal, pure, Except.pure]
  | top =>
    rw [erealValue_top']
    have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 0x7F800000)) = .ok (.inf false) :=
      classify_bits (fmt := .f32) (by decide) (by decide)
    simp only [readEReal, hc]; rfl


theorem ev_ne_top (b : Bool) (r : ℝ) : ev b r ≠ ⊤ := by
  cases b <;> simp [ev, EReal.coe_ne_top]


theorem pairRead_join_ev (b b' : Bool) (r r' : ℝ) :
    pairRead (joinValue (erealValue .f32 (ev b r)) (erealValue .f32 (ev b' r'))) =
      some (.ok (ev b r, ev b' r')) := by
  rw [erealValue_ev, erealValue_ev]
  cases b <;> cases b'
  · have h1 : splitValue 64 (joinValue (.bits 32 (BitVec.ofNat 64 0xFF800000))
        (.bits 32 (BitVec.ofNat 64 0xFF800000))) =
        (.bits 32 (BitVec.ofNat 64 0xFF800000), .bits 32 (BitVec.ofNat 64 0xFF800000)) := by
      decide
    simp only [Bool.false_eq_true, ↓reduceIte, pairRead, h1, ev]
    rw [show (Value.bits 32 (BitVec.ofNat 64 0xFF800000)) = PTX.V5.Core.negInf32 from rfl,
      PTX.V5.Core.readEReal_negInf]
    rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, pairRead, joinValue,
      splitValue, ev]
    rw [show (Value.bits 32 (BitVec.ofNat 64 0xFF800000)) = PTX.V5.Core.negInf32 from rfl,
      PTX.V5.Core.readEReal_negInf]
    simp [readEReal, pure, Except.pure]
  · simp only [Bool.false_eq_true, ↓reduceIte, pairRead, joinValue, splitValue, ev]
    rw [show (Value.bits 32 (BitVec.ofNat 64 0xFF800000)) = PTX.V5.Core.negInf32 from rfl,
      PTX.V5.Core.readEReal_negInf]
    simp [readEReal, pure, Except.pure]
  · simp [pairRead, joinValue, splitValue, ev, readEReal, pure, Except.pure]


theorem maxE_ee2 (x y : EReal) :
    maxE [erealValue .f32 x, erealValue .f32 y] = .ok (erealValue .f32 (max x y)) := by
  unfold maxE
  simp only [idealMax, readEReal_ereal, bindRead, pure, Except.pure]

theorem maxE_ee3 (x y z : EReal) :
    maxE [erealValue .f32 x, erealValue .f32 y, erealValue .f32 z] =
      .ok (erealValue .f32 (max (max x y) z)) := by
  unfold maxE
  simp only [idealMax, readEReal_ereal, bindRead, pure, Except.pure]


theorem ex2E_ninfB : ex2E true (erealValue .f32 ⊥) = .ok (.float .f32 0) := by
  rw [erealValue_bot']
  have h1 : ex2Val (.bits 32 (BitVec.ofNat 64 0xFF800000)) = none := by
    have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 0xFF800000)) = .ok (.inf true) :=
      classify_bits (fmt := .f32) (by decide) (by decide)
    simp [ex2Val, finiteVal, readEReal, hc, readEReal.ofDatum, bindRead, pure, Except.pure]
  unfold ex2E
  rw [h1]
  simp only [coreFloat]
  kernel_rfl

theorem ex2E_coe (r : ℝ) :
    ex2E true (erealValue .f32 (r : EReal)) = .ok (.float .f32 (Real.rpow 2 r)) := by
  unfold ex2E
  simp [ex2Val, finiteVal, erealValue, EReal.coe_ne_top, EReal.coe_ne_bot, readEReal,
    bindRead, pure, Except.pure]

theorem setpE_ne_ninf' (x : EReal) :
    setpE (.unord .ne) (erealValue .f32 x) (.bits 32 (BitVec.ofNat 64 4286578688)) =
      .ok (decide (x ≠ ⊥)) := by
  unfold setpE
  rw [show (Value.bits 32 (BitVec.ofNat 64 4286578688)) = PTX.V5.Core.negInf32 from rfl]
  simp [idealSetp, fcmpBase, readEReal_ereal, PTX.V5.Core.readEReal_negInf, bindRead,
    erealCompare, pure, Except.pure]

theorem readEReal_m8B :
    readEReal .f32 (.bits 32 (BitVec.ofNat 64 3238002688)) = some (.ok ((-8 : ℝ) : EReal)) := by
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 3238002688)) = .ok (.fin (-8)) :=
    classify_bits (fmt := .f32) (by decide) (by decide +kernel)
  simp only [readEReal, hc, readEReal.ofDatum, pure, Except.pure]
  norm_num

theorem setpE_ge_m8' (x : EReal) :
    setpE (.ord .ge) (erealValue .f32 x) (.bits 32 (BitVec.ofNat 64 3238002688)) =
      .ok (decide (((-8 : ℝ) : EReal) ≤ x)) := by
  unfold setpE
  simp only [idealSetp, fcmpBase, readEReal_ereal, readEReal_m8B, bindRead, erealCompare,
    pure, Except.pure, ge_iff_le]

theorem readEReal_b0B :
    readEReal .f32 (.bits 32 (BitVec.ofNat 64 0)) = some (.ok (((0 : ℝ)) : EReal)) := by
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok (.zero false) :=
    classify_bits (fmt := .f32) (by decide) (by decide +kernel)
  simp only [readEReal, hc, readEReal.ofDatum, pure, Except.pure, EReal.coe_zero]

theorem subE_er {va vb : Value} {x : EReal} {y : ℝ} (ha : readEReal .f32 va = some (.ok x))
    (hb : readEReal .f32 vb = some (.ok (y : EReal))) :
    subE va vb = .ok (erealValue .f32 (x + -(y : EReal))) := by
  unfold subE
  simp [idealSub, ha, hb, bindRead, addEReal, EReal.coe_ne_top, EReal.coe_ne_bot, ← EReal.coe_neg,
    pure, Except.pure]

theorem mulE_er {va vb : Value} {s : ℝ} {x : EReal} (hs0 : s ≠ 0)
    (ha : readEReal .f32 va = some (.ok (s : EReal))) (hb : readEReal .f32 vb = some (.ok x)) :
    mulE va vb = .ok (erealValue .f32 ((s : EReal) * x)) := by
  unfold mulE
  simp [idealMul, ha, hb, bindRead, mulEReal, hs0, EReal.coe_ne_top, EReal.coe_ne_bot,
    pure, Except.pure]

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps


namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Assumption PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
noncomputable section
/-- Bias half `h` of load `c` in the extended reals (`-∞` for the masked pattern). -/
@[expose] def bev (v : V) (c h : Nat) : EReal :=
  ev (v.bk ⟨c % 16, Nat.mod_lt _ (by decide)⟩ h) (v.br ⟨c % 16, Nat.mod_lt _ (by decide)⟩ h)
/-- Element `lane` of score pair `j`. -/
@[expose] def svv (v : V) (j lane : Nat) : ℝ :=
  v.sv ⟨j / 16 % 4, Nat.mod_lt _ (by decide)⟩ (2 * (j % 16) + lane)
/-- The Bias round's product of Bias half `(c, h)` and score `(j, lane)`. -/
@[expose] def bel (v : V) (c h : Nat) (ib : EReal) (j lane : Nat) : EReal :=
  bev v c h * ib + svv v j lane
theorem widenE_halfV (v : V) (c h : Nat) :
    widenE (halfV v c h) = .ok (erealValue .f32 (bev v c h)) := widenE_hv _ _
theorem pairRead_pairV (v : V) (j : Nat) :
    pairRead (pairV v j) = some (.ok ((svv v j 0 : EReal), (svv v j 1 : EReal))) := rfl
theorem fma2_bias {v : V} {vb : Value} {ibr : ℝ}
    (hib : pairRead vb = some (.ok ((ibr : EReal), (ibr : EReal)))) (h0 : ibr ≠ 0)
    (c h c' h' j : Nat) :
    fma2E (joinValue (erealValue .f32 (bev v c h)) (erealValue .f32 (bev v c' h'))) vb
      (pairV v j) = .ok (.pair (erealValue .f32 (bel v c h ibr j 0))
        (erealValue .f32 (bel v c' h' ibr j 1))) :=
  fma2E_ev (pairRead_join_ev _ _ _ _) hib (pairRead_pairV v j) rfl h0 rfl rfl
theorem bel_ne_top (v : V) (c h : Nat) {ib : ℝ} (hib : 0 < ib) (j lane : Nat) :
    bel v c h ib j lane ≠ ⊤ := by
  unfold bel bev ev
  split
  · rw [← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_ne_top _
  · rw [EReal.bot_mul_of_pos (EReal.coe_pos.mpr hib), EReal.bot_add]; exact bot_ne_top
/-- The guarded maximum as a real: `0` for an all-masked maximum. -/
@[expose] def gBA (M : EReal) : ℝ := if M = ⊥ then 0 else M.toReal
/-- `2 ^ z` of an exponent that is finite or `-∞` (`0` for `-∞`). -/
@[expose] def pw (z : EReal) : ℝ := if z = ⊥ then 0 else Real.rpow 2 z.toReal
theorem ex2E_pw {z : EReal} (hz : z ≠ ⊤) :
    ex2E true (erealValue .f32 z) = .ok (.float .f32 (pw z)) := by
  induction z using EReal.rec with
  | bot => rw [ex2E_ninfB]; simp [pw]
  | coe r => rw [ex2E_coe]; simp [pw, EReal.coe_ne_bot]
  | top => exact absurd rfl hz
theorem bel_ne_top' (v : V) (c h : Nat) {ib σ : ℝ} (hib : 0 < ib) (hσ : 0 < σ) (j l : Nat)
    (a : ℝ) : bel v c h ib j l * (σ : EReal) + (a : EReal) ≠ ⊤ := by
  unfold bel bev ev
  split
  · rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  · rw [EReal.bot_mul_of_pos (EReal.coe_pos.mpr hib), EReal.bot_add,
      EReal.bot_mul_of_pos (EReal.coe_pos.mpr hσ), EReal.bot_add]
    exact bot_ne_top
theorem ex2_bel (v : V) (c h : Nat) {ib σ : ℝ} (hib : 0 < ib) (hσ : 0 < σ) (j l : Nat)
    (a : ℝ) : ex2E true (erealValue .f32 (bel v c h ib j l * (σ : EReal) + (a : EReal))) =
      .ok (.float .f32 (pw (bel v c h ib j l * (σ : EReal) + (a : EReal)))) :=
  ex2E_pw (bel_ne_top' v c h hib hσ j l a)
theorem pairRead_ee (x y : EReal) :
    pairRead (.pair (erealValue .f32 x) (erealValue .f32 y)) = some (.ok (x, y)) := by
  simp only [pairRead, splitValue, readEReal_ereal]; rfl
theorem fma2_P {x0 x1 : EReal} {sc : Value} {σ : ℝ}
    (hσ2 : pairRead (joinValue sc sc) = some (.ok ((σ : EReal), (σ : EReal)))) (hσ0 : σ ≠ 0)
    (a : ℝ) :
    fma2E (.pair (erealValue .f32 x0) (erealValue .f32 x1)) (joinValue sc sc)
      (.pair (.float .f32 a) (.float .f32 a)) =
      .ok (.pair (erealValue .f32 (x0 * σ + a)) (erealValue .f32 (x1 * σ + a))) :=
  fma2E_ev (pairRead_ee x0 x1) hσ2 rfl rfl hσ0 rfl rfl
theorem join_ff (a b : ℝ) :
    joinValue (.float .f32 a) (.float .f32 b) = .pair (.float .f32 a) (.float .f32 b) := rfl
theorem join_pp (a b c d : Value) :
    joinValue (.pair a b) (.pair c d) = .pair (.pair a b) (.pair c d) := rfl
theorem cvtPE_ff (a b : ℝ) :
    cvtPE (.float .f32 a) (.float .f32 b) = .ok (.pair (.float .bf16 b) (.float .bf16 a)) :=
  cvtPE_fin rfl rfl
theorem inBB_of {p : Params} {L : Launch} {g : Nat} {v : V} {r : Nat} (h1 : r ≠ 1230)
    (h2 : r ≠ 634) : inBB p L g v r = vBA p L g v r := by
  simp [inBB, h1, h2]
theorem erealValue_cases {z : EReal} (hz : z ≠ ⊤) :
    erealValue .f32 z = .bits 32 (BitVec.ofNat 64 0xFF800000) ∨
      ∃ x : ℝ, erealValue .f32 z = .float .f32 x := by
  induction z using EReal.rec with
  | bot => exact .inl erealValue_bot'
  | coe r => exact .inr ⟨r, by simp [erealValue, EReal.coe_ne_top, EReal.coe_ne_bot]⟩
  | top => exact absurd rfl hz
theorem split_join_fe (x : ℝ) {z : EReal} (hz : z ≠ ⊤) :
    splitValue 64 (joinValue (.float .f32 x) (erealValue .f32 z)) =
      (.float .f32 x, erealValue .f32 z) := by
  rcases erealValue_cases hz with h | ⟨y, h⟩ <;> rw [h] <;> rfl
theorem split_join_ee {z z' : EReal} (hz : z ≠ ⊤) (hz' : z' ≠ ⊤) :
    splitValue 64 (joinValue (erealValue .f32 z) (erealValue .f32 z')) =
      (erealValue .f32 z, erealValue .f32 z') := by
  rcases erealValue_cases hz with h | ⟨y, h⟩ <;>
    rcases erealValue_cases hz' with h' | ⟨y', h'⟩ <;>
    rw [h, h'] <;> rfl
theorem swLane_pw {z : EReal} (hz : z ≠ ⊤) : swLane (erealValue .f32 z) = pw z := by
  induction z using EReal.rec with
  | bot =>
    rw [erealValue_bot']
    simp [swLane, Assumptions.swExp2Lane_negInf, pw]
  | coe r =>
    simp [swLane, Assumptions.swExp2Lane, erealValue, EReal.coe_ne_top, EReal.coe_ne_bot, pw,
      cuteExp2, pure, Except.pure]
  | top => exact absurd rfl hz
theorem swLane_bel (v : V) (c h : Nat) {ib σ : ℝ} (hib : 0 < ib) (hσ : 0 < σ) (j l : Nat)
    (a : ℝ) : swLane (erealValue .f32 (bel v c h ib j l * (σ : EReal) + (a : EReal))) =
      pw (bel v c h ib j l * (σ : EReal) + (a : EReal)) :=
  swLane_pw (bel_ne_top' v c h hib hσ j l a)
theorem pairRead_ffB (a b : ℝ) :
    pairRead (.pair (.float .f32 a) (.float .f32 b)) = some (.ok ((a : EReal), (b : EReal))) := rfl
theorem pairRead_fb0B (a : ℝ) :
    pairRead (.pair (.float .f32 a) (.bits 32 (BitVec.ofNat 64 0))) =
      some (.ok ((a : EReal), ((0 : ℝ) : EReal))) := by
  simp only [pairRead, splitValue, readEReal_b0B]
  rfl
theorem add2E_ppB {va vb : Value} {a b c d : ℝ}
    (ha : pairRead va = some (.ok ((a : EReal), (b : EReal))))
    (hb : pairRead vb = some (.ok ((c : EReal), (d : EReal)))) :
    add2E va vb = .ok (.pair (.float .f32 (a + c)) (.float .f32 (b + d))) := by
  unfold add2E
  simp only [idealAdd2, ha, hb, bindRead, addEReal, EReal.coe_ne_top, EReal.coe_ne_bot,
    false_and, or_self, ↓reduceIte, ← EReal.coe_add, erealValue_coe, pure, Except.pure]
theorem add2E_ff_ffB (a b c d : ℝ) :
    add2E (.pair (.float .f32 a) (.float .f32 b)) (.pair (.float .f32 c) (.float .f32 d)) =
      .ok (.pair (.float .f32 (a + c)) (.float .f32 (b + d))) :=
  add2E_ppB (pairRead_ffB a b) (pairRead_ffB c d)
theorem add2E_fb_ffB (a c d : ℝ) :
    add2E (.pair (.float .f32 a) (.bits 32 (BitVec.ofNat 64 0)))
      (.pair (.float .f32 c) (.float .f32 d)) =
      .ok (.pair (.float .f32 (a + c)) (.float .f32 (0 + d))) :=
  add2E_ppB (pairRead_fb0B a) (pairRead_ffB c d)
theorem addE_ffB (x y : ℝ) :
    addE (.float .f32 x) (.float .f32 y) = .ok (.float .f32 (x + y)) := by
  unfold addE
  simp only [idealAdd, readEReal, ↓reduceIte, bindRead, addEReal, EReal.coe_ne_top,
    EReal.coe_ne_bot, false_and, or_self, Option.map_some, ← EReal.coe_add, erealValue_coe,
    pure, Except.pure]
theorem join_fb (a : ℝ) (b : Value) : joinValue (.float .f32 a) b = .pair (.float .f32 a) b := by
  cases b <;> rfl
/-- The exponent of product pair `i`, lane `l` (`σ (bias · ib + score) + a`). -/
@[expose] def zB (v : V) (ibr σ a : ℝ) (i l : Nat) : EReal :=
  bel v (i / 4) (2 * (i % 4) + l) ibr i l * (σ : EReal) + (a : EReal)
/-- The sum of the round's 128 exponentials. -/
@[expose] def sumB (v : V) (ibr σ a : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 64, (pw (zB v ibr σ a i 0) + pw (zB v ibr σ a i 1))
theorem bprod_8317_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8317 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 0 0))) (okVal
      (.bits 32 0) (widenE (halfV v 0 1)))) (inB p L g v 7896) (pairV v 0))) := by
  kernel_rfl
theorem bprod_8317 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8317 = .pair (erealValue .f32 (bel v 0 0 ibr 0 0))
      (erealValue .f32 (bel v 0 1 ibr 0 1)) := by
  rw [inBB_of (r := 8317) (by decide) (by decide), bprod_8317_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8319_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8319 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 0 2))) (okVal
      (.bits 32 0) (widenE (halfV v 0 3)))) (inB p L g v 7896) (pairV v 1))) := by
  kernel_rfl
theorem bprod_8319 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8319 = .pair (erealValue .f32 (bel v 0 2 ibr 1 0))
      (erealValue .f32 (bel v 0 3 ibr 1 1)) := by
  rw [inBB_of (r := 8319) (by decide) (by decide), bprod_8319_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8321_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8321 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 0 4))) (okVal
      (.bits 32 0) (widenE (halfV v 0 5)))) (inB p L g v 7896) (pairV v 2))) := by
  kernel_rfl
theorem bprod_8321 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8321 = .pair (erealValue .f32 (bel v 0 4 ibr 2 0))
      (erealValue .f32 (bel v 0 5 ibr 2 1)) := by
  rw [inBB_of (r := 8321) (by decide) (by decide), bprod_8321_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8323_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8323 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 0 6))) (okVal
      (.bits 32 0) (widenE (halfV v 0 7)))) (inB p L g v 7896) (pairV v 3))) := by
  kernel_rfl
theorem bprod_8323 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8323 = .pair (erealValue .f32 (bel v 0 6 ibr 3 0))
      (erealValue .f32 (bel v 0 7 ibr 3 1)) := by
  rw [inBB_of (r := 8323) (by decide) (by decide), bprod_8323_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8325_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8325 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 1 0))) (okVal
      (.bits 32 0) (widenE (halfV v 1 1)))) (inB p L g v 7896) (pairV v 4))) := by
  kernel_rfl
theorem bprod_8325 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8325 = .pair (erealValue .f32 (bel v 1 0 ibr 4 0))
      (erealValue .f32 (bel v 1 1 ibr 4 1)) := by
  rw [inBB_of (r := 8325) (by decide) (by decide), bprod_8325_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8327_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8327 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 1 2))) (okVal
      (.bits 32 0) (widenE (halfV v 1 3)))) (inB p L g v 7896) (pairV v 5))) := by
  kernel_rfl
theorem bprod_8327 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8327 = .pair (erealValue .f32 (bel v 1 2 ibr 5 0))
      (erealValue .f32 (bel v 1 3 ibr 5 1)) := by
  rw [inBB_of (r := 8327) (by decide) (by decide), bprod_8327_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8329_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8329 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 1 4))) (okVal
      (.bits 32 0) (widenE (halfV v 1 5)))) (inB p L g v 7896) (pairV v 6))) := by
  kernel_rfl
theorem bprod_8329 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8329 = .pair (erealValue .f32 (bel v 1 4 ibr 6 0))
      (erealValue .f32 (bel v 1 5 ibr 6 1)) := by
  rw [inBB_of (r := 8329) (by decide) (by decide), bprod_8329_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8331_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8331 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 1 6))) (okVal
      (.bits 32 0) (widenE (halfV v 1 7)))) (inB p L g v 7896) (pairV v 7))) := by
  kernel_rfl
theorem bprod_8331 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8331 = .pair (erealValue .f32 (bel v 1 6 ibr 7 0))
      (erealValue .f32 (bel v 1 7 ibr 7 1)) := by
  rw [inBB_of (r := 8331) (by decide) (by decide), bprod_8331_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8333_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8333 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 2 0))) (okVal
      (.bits 32 0) (widenE (halfV v 2 1)))) (inB p L g v 7896) (pairV v 8))) := by
  kernel_rfl
theorem bprod_8333 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8333 = .pair (erealValue .f32 (bel v 2 0 ibr 8 0))
      (erealValue .f32 (bel v 2 1 ibr 8 1)) := by
  rw [inBB_of (r := 8333) (by decide) (by decide), bprod_8333_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8335_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8335 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 2 2))) (okVal
      (.bits 32 0) (widenE (halfV v 2 3)))) (inB p L g v 7896) (pairV v 9))) := by
  kernel_rfl
theorem bprod_8335 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8335 = .pair (erealValue .f32 (bel v 2 2 ibr 9 0))
      (erealValue .f32 (bel v 2 3 ibr 9 1)) := by
  rw [inBB_of (r := 8335) (by decide) (by decide), bprod_8335_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8337_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8337 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 2 4))) (okVal
      (.bits 32 0) (widenE (halfV v 2 5)))) (inB p L g v 7896) (pairV v 10))) := by
  kernel_rfl
theorem bprod_8337 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8337 = .pair (erealValue .f32 (bel v 2 4 ibr 10 0))
      (erealValue .f32 (bel v 2 5 ibr 10 1)) := by
  rw [inBB_of (r := 8337) (by decide) (by decide), bprod_8337_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8339_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8339 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 2 6))) (okVal
      (.bits 32 0) (widenE (halfV v 2 7)))) (inB p L g v 7896) (pairV v 11))) := by
  kernel_rfl
theorem bprod_8339 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8339 = .pair (erealValue .f32 (bel v 2 6 ibr 11 0))
      (erealValue .f32 (bel v 2 7 ibr 11 1)) := by
  rw [inBB_of (r := 8339) (by decide) (by decide), bprod_8339_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8341_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8341 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 3 0))) (okVal
      (.bits 32 0) (widenE (halfV v 3 1)))) (inB p L g v 7896) (pairV v 12))) := by
  kernel_rfl
theorem bprod_8341 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8341 = .pair (erealValue .f32 (bel v 3 0 ibr 12 0))
      (erealValue .f32 (bel v 3 1 ibr 12 1)) := by
  rw [inBB_of (r := 8341) (by decide) (by decide), bprod_8341_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8343_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8343 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 3 2))) (okVal
      (.bits 32 0) (widenE (halfV v 3 3)))) (inB p L g v 7896) (pairV v 13))) := by
  kernel_rfl
theorem bprod_8343 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8343 = .pair (erealValue .f32 (bel v 3 2 ibr 13 0))
      (erealValue .f32 (bel v 3 3 ibr 13 1)) := by
  rw [inBB_of (r := 8343) (by decide) (by decide), bprod_8343_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8345_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8345 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 3 4))) (okVal
      (.bits 32 0) (widenE (halfV v 3 5)))) (inB p L g v 7896) (pairV v 14))) := by
  kernel_rfl
theorem bprod_8345 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8345 = .pair (erealValue .f32 (bel v 3 4 ibr 14 0))
      (erealValue .f32 (bel v 3 5 ibr 14 1)) := by
  rw [inBB_of (r := 8345) (by decide) (by decide), bprod_8345_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8347_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8347 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 3 6))) (okVal
      (.bits 32 0) (widenE (halfV v 3 7)))) (inB p L g v 7896) (pairV v 15))) := by
  kernel_rfl
theorem bprod_8347 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8347 = .pair (erealValue .f32 (bel v 3 6 ibr 15 0))
      (erealValue .f32 (bel v 3 7 ibr 15 1)) := by
  rw [inBB_of (r := 8347) (by decide) (by decide), bprod_8347_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8349_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8349 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 4 0))) (okVal
      (.bits 32 0) (widenE (halfV v 4 1)))) (inB p L g v 7896) (pairV v 16))) := by
  kernel_rfl
theorem bprod_8349 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8349 = .pair (erealValue .f32 (bel v 4 0 ibr 16 0))
      (erealValue .f32 (bel v 4 1 ibr 16 1)) := by
  rw [inBB_of (r := 8349) (by decide) (by decide), bprod_8349_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8351_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8351 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 4 2))) (okVal
      (.bits 32 0) (widenE (halfV v 4 3)))) (inB p L g v 7896) (pairV v 17))) := by
  kernel_rfl
theorem bprod_8351 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8351 = .pair (erealValue .f32 (bel v 4 2 ibr 17 0))
      (erealValue .f32 (bel v 4 3 ibr 17 1)) := by
  rw [inBB_of (r := 8351) (by decide) (by decide), bprod_8351_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8353_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8353 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 4 4))) (okVal
      (.bits 32 0) (widenE (halfV v 4 5)))) (inB p L g v 7896) (pairV v 18))) := by
  kernel_rfl
theorem bprod_8353 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8353 = .pair (erealValue .f32 (bel v 4 4 ibr 18 0))
      (erealValue .f32 (bel v 4 5 ibr 18 1)) := by
  rw [inBB_of (r := 8353) (by decide) (by decide), bprod_8353_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8355_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8355 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 4 6))) (okVal
      (.bits 32 0) (widenE (halfV v 4 7)))) (inB p L g v 7896) (pairV v 19))) := by
  kernel_rfl
theorem bprod_8355 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8355 = .pair (erealValue .f32 (bel v 4 6 ibr 19 0))
      (erealValue .f32 (bel v 4 7 ibr 19 1)) := by
  rw [inBB_of (r := 8355) (by decide) (by decide), bprod_8355_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8357_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8357 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 5 0))) (okVal
      (.bits 32 0) (widenE (halfV v 5 1)))) (inB p L g v 7896) (pairV v 20))) := by
  kernel_rfl
theorem bprod_8357 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8357 = .pair (erealValue .f32 (bel v 5 0 ibr 20 0))
      (erealValue .f32 (bel v 5 1 ibr 20 1)) := by
  rw [inBB_of (r := 8357) (by decide) (by decide), bprod_8357_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8359_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8359 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 5 2))) (okVal
      (.bits 32 0) (widenE (halfV v 5 3)))) (inB p L g v 7896) (pairV v 21))) := by
  kernel_rfl
theorem bprod_8359 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8359 = .pair (erealValue .f32 (bel v 5 2 ibr 21 0))
      (erealValue .f32 (bel v 5 3 ibr 21 1)) := by
  rw [inBB_of (r := 8359) (by decide) (by decide), bprod_8359_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8361_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8361 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 5 4))) (okVal
      (.bits 32 0) (widenE (halfV v 5 5)))) (inB p L g v 7896) (pairV v 22))) := by
  kernel_rfl
theorem bprod_8361 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8361 = .pair (erealValue .f32 (bel v 5 4 ibr 22 0))
      (erealValue .f32 (bel v 5 5 ibr 22 1)) := by
  rw [inBB_of (r := 8361) (by decide) (by decide), bprod_8361_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8363_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8363 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 5 6))) (okVal
      (.bits 32 0) (widenE (halfV v 5 7)))) (inB p L g v 7896) (pairV v 23))) := by
  kernel_rfl
theorem bprod_8363 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8363 = .pair (erealValue .f32 (bel v 5 6 ibr 23 0))
      (erealValue .f32 (bel v 5 7 ibr 23 1)) := by
  rw [inBB_of (r := 8363) (by decide) (by decide), bprod_8363_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8365_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8365 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 6 0))) (okVal
      (.bits 32 0) (widenE (halfV v 6 1)))) (inB p L g v 7896) (pairV v 24))) := by
  kernel_rfl
theorem bprod_8365 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8365 = .pair (erealValue .f32 (bel v 6 0 ibr 24 0))
      (erealValue .f32 (bel v 6 1 ibr 24 1)) := by
  rw [inBB_of (r := 8365) (by decide) (by decide), bprod_8365_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8367_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8367 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 6 2))) (okVal
      (.bits 32 0) (widenE (halfV v 6 3)))) (inB p L g v 7896) (pairV v 25))) := by
  kernel_rfl
theorem bprod_8367 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8367 = .pair (erealValue .f32 (bel v 6 2 ibr 25 0))
      (erealValue .f32 (bel v 6 3 ibr 25 1)) := by
  rw [inBB_of (r := 8367) (by decide) (by decide), bprod_8367_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8369_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8369 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 6 4))) (okVal
      (.bits 32 0) (widenE (halfV v 6 5)))) (inB p L g v 7896) (pairV v 26))) := by
  kernel_rfl
theorem bprod_8369 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8369 = .pair (erealValue .f32 (bel v 6 4 ibr 26 0))
      (erealValue .f32 (bel v 6 5 ibr 26 1)) := by
  rw [inBB_of (r := 8369) (by decide) (by decide), bprod_8369_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8371_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8371 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 6 6))) (okVal
      (.bits 32 0) (widenE (halfV v 6 7)))) (inB p L g v 7896) (pairV v 27))) := by
  kernel_rfl
theorem bprod_8371 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8371 = .pair (erealValue .f32 (bel v 6 6 ibr 27 0))
      (erealValue .f32 (bel v 6 7 ibr 27 1)) := by
  rw [inBB_of (r := 8371) (by decide) (by decide), bprod_8371_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8373_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8373 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 7 0))) (okVal
      (.bits 32 0) (widenE (halfV v 7 1)))) (inB p L g v 7896) (pairV v 28))) := by
  kernel_rfl
theorem bprod_8373 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8373 = .pair (erealValue .f32 (bel v 7 0 ibr 28 0))
      (erealValue .f32 (bel v 7 1 ibr 28 1)) := by
  rw [inBB_of (r := 8373) (by decide) (by decide), bprod_8373_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8375_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8375 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 7 2))) (okVal
      (.bits 32 0) (widenE (halfV v 7 3)))) (inB p L g v 7896) (pairV v 29))) := by
  kernel_rfl
theorem bprod_8375 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8375 = .pair (erealValue .f32 (bel v 7 2 ibr 29 0))
      (erealValue .f32 (bel v 7 3 ibr 29 1)) := by
  rw [inBB_of (r := 8375) (by decide) (by decide), bprod_8375_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8377_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8377 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 7 4))) (okVal
      (.bits 32 0) (widenE (halfV v 7 5)))) (inB p L g v 7896) (pairV v 30))) := by
  kernel_rfl
theorem bprod_8377 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8377 = .pair (erealValue .f32 (bel v 7 4 ibr 30 0))
      (erealValue .f32 (bel v 7 5 ibr 30 1)) := by
  rw [inBB_of (r := 8377) (by decide) (by decide), bprod_8377_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8379_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8379 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 7 6))) (okVal
      (.bits 32 0) (widenE (halfV v 7 7)))) (inB p L g v 7896) (pairV v 31))) := by
  kernel_rfl
theorem bprod_8379 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8379 = .pair (erealValue .f32 (bel v 7 6 ibr 31 0))
      (erealValue .f32 (bel v 7 7 ibr 31 1)) := by
  rw [inBB_of (r := 8379) (by decide) (by decide), bprod_8379_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8381_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8381 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 8 0))) (okVal
      (.bits 32 0) (widenE (halfV v 8 1)))) (inB p L g v 7896) (pairV v 32))) := by
  kernel_rfl
theorem bprod_8381 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8381 = .pair (erealValue .f32 (bel v 8 0 ibr 32 0))
      (erealValue .f32 (bel v 8 1 ibr 32 1)) := by
  rw [inBB_of (r := 8381) (by decide) (by decide), bprod_8381_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8383_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8383 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 8 2))) (okVal
      (.bits 32 0) (widenE (halfV v 8 3)))) (inB p L g v 7896) (pairV v 33))) := by
  kernel_rfl
theorem bprod_8383 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8383 = .pair (erealValue .f32 (bel v 8 2 ibr 33 0))
      (erealValue .f32 (bel v 8 3 ibr 33 1)) := by
  rw [inBB_of (r := 8383) (by decide) (by decide), bprod_8383_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8385_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8385 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 8 4))) (okVal
      (.bits 32 0) (widenE (halfV v 8 5)))) (inB p L g v 7896) (pairV v 34))) := by
  kernel_rfl
theorem bprod_8385 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8385 = .pair (erealValue .f32 (bel v 8 4 ibr 34 0))
      (erealValue .f32 (bel v 8 5 ibr 34 1)) := by
  rw [inBB_of (r := 8385) (by decide) (by decide), bprod_8385_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8387_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8387 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 8 6))) (okVal
      (.bits 32 0) (widenE (halfV v 8 7)))) (inB p L g v 7896) (pairV v 35))) := by
  kernel_rfl
theorem bprod_8387 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8387 = .pair (erealValue .f32 (bel v 8 6 ibr 35 0))
      (erealValue .f32 (bel v 8 7 ibr 35 1)) := by
  rw [inBB_of (r := 8387) (by decide) (by decide), bprod_8387_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8389_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8389 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 9 0))) (okVal
      (.bits 32 0) (widenE (halfV v 9 1)))) (inB p L g v 7896) (pairV v 36))) := by
  kernel_rfl
theorem bprod_8389 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8389 = .pair (erealValue .f32 (bel v 9 0 ibr 36 0))
      (erealValue .f32 (bel v 9 1 ibr 36 1)) := by
  rw [inBB_of (r := 8389) (by decide) (by decide), bprod_8389_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8391_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8391 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 9 2))) (okVal
      (.bits 32 0) (widenE (halfV v 9 3)))) (inB p L g v 7896) (pairV v 37))) := by
  kernel_rfl
theorem bprod_8391 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8391 = .pair (erealValue .f32 (bel v 9 2 ibr 37 0))
      (erealValue .f32 (bel v 9 3 ibr 37 1)) := by
  rw [inBB_of (r := 8391) (by decide) (by decide), bprod_8391_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8393_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8393 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 9 4))) (okVal
      (.bits 32 0) (widenE (halfV v 9 5)))) (inB p L g v 7896) (pairV v 38))) := by
  kernel_rfl
theorem bprod_8393 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8393 = .pair (erealValue .f32 (bel v 9 4 ibr 38 0))
      (erealValue .f32 (bel v 9 5 ibr 38 1)) := by
  rw [inBB_of (r := 8393) (by decide) (by decide), bprod_8393_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8395_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8395 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 9 6))) (okVal
      (.bits 32 0) (widenE (halfV v 9 7)))) (inB p L g v 7896) (pairV v 39))) := by
  kernel_rfl
theorem bprod_8395 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8395 = .pair (erealValue .f32 (bel v 9 6 ibr 39 0))
      (erealValue .f32 (bel v 9 7 ibr 39 1)) := by
  rw [inBB_of (r := 8395) (by decide) (by decide), bprod_8395_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8397_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8397 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 10 0))) (okVal
      (.bits 32 0) (widenE (halfV v 10 1)))) (inB p L g v 7896) (pairV v 40))) := by
  kernel_rfl
theorem bprod_8397 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8397 = .pair (erealValue .f32 (bel v 10 0 ibr 40 0))
      (erealValue .f32 (bel v 10 1 ibr 40 1)) := by
  rw [inBB_of (r := 8397) (by decide) (by decide), bprod_8397_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8399_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8399 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 10 2))) (okVal
      (.bits 32 0) (widenE (halfV v 10 3)))) (inB p L g v 7896) (pairV v 41))) := by
  kernel_rfl
theorem bprod_8399 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8399 = .pair (erealValue .f32 (bel v 10 2 ibr 41 0))
      (erealValue .f32 (bel v 10 3 ibr 41 1)) := by
  rw [inBB_of (r := 8399) (by decide) (by decide), bprod_8399_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8401_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8401 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 10 4))) (okVal
      (.bits 32 0) (widenE (halfV v 10 5)))) (inB p L g v 7896) (pairV v 42))) := by
  kernel_rfl
theorem bprod_8401 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8401 = .pair (erealValue .f32 (bel v 10 4 ibr 42 0))
      (erealValue .f32 (bel v 10 5 ibr 42 1)) := by
  rw [inBB_of (r := 8401) (by decide) (by decide), bprod_8401_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8403_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8403 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 10 6))) (okVal
      (.bits 32 0) (widenE (halfV v 10 7)))) (inB p L g v 7896) (pairV v 43))) := by
  kernel_rfl
theorem bprod_8403 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8403 = .pair (erealValue .f32 (bel v 10 6 ibr 43 0))
      (erealValue .f32 (bel v 10 7 ibr 43 1)) := by
  rw [inBB_of (r := 8403) (by decide) (by decide), bprod_8403_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8405_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8405 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 11 0))) (okVal
      (.bits 32 0) (widenE (halfV v 11 1)))) (inB p L g v 7896) (pairV v 44))) := by
  kernel_rfl
theorem bprod_8405 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8405 = .pair (erealValue .f32 (bel v 11 0 ibr 44 0))
      (erealValue .f32 (bel v 11 1 ibr 44 1)) := by
  rw [inBB_of (r := 8405) (by decide) (by decide), bprod_8405_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8407_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8407 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 11 2))) (okVal
      (.bits 32 0) (widenE (halfV v 11 3)))) (inB p L g v 7896) (pairV v 45))) := by
  kernel_rfl
theorem bprod_8407 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8407 = .pair (erealValue .f32 (bel v 11 2 ibr 45 0))
      (erealValue .f32 (bel v 11 3 ibr 45 1)) := by
  rw [inBB_of (r := 8407) (by decide) (by decide), bprod_8407_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8409_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8409 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 11 4))) (okVal
      (.bits 32 0) (widenE (halfV v 11 5)))) (inB p L g v 7896) (pairV v 46))) := by
  kernel_rfl
theorem bprod_8409 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8409 = .pair (erealValue .f32 (bel v 11 4 ibr 46 0))
      (erealValue .f32 (bel v 11 5 ibr 46 1)) := by
  rw [inBB_of (r := 8409) (by decide) (by decide), bprod_8409_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8411_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8411 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 11 6))) (okVal
      (.bits 32 0) (widenE (halfV v 11 7)))) (inB p L g v 7896) (pairV v 47))) := by
  kernel_rfl
theorem bprod_8411 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8411 = .pair (erealValue .f32 (bel v 11 6 ibr 47 0))
      (erealValue .f32 (bel v 11 7 ibr 47 1)) := by
  rw [inBB_of (r := 8411) (by decide) (by decide), bprod_8411_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8413_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8413 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 12 0))) (okVal
      (.bits 32 0) (widenE (halfV v 12 1)))) (inB p L g v 7896) (pairV v 48))) := by
  kernel_rfl
theorem bprod_8413 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8413 = .pair (erealValue .f32 (bel v 12 0 ibr 48 0))
      (erealValue .f32 (bel v 12 1 ibr 48 1)) := by
  rw [inBB_of (r := 8413) (by decide) (by decide), bprod_8413_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8415_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8415 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 12 2))) (okVal
      (.bits 32 0) (widenE (halfV v 12 3)))) (inB p L g v 7896) (pairV v 49))) := by
  kernel_rfl
theorem bprod_8415 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8415 = .pair (erealValue .f32 (bel v 12 2 ibr 49 0))
      (erealValue .f32 (bel v 12 3 ibr 49 1)) := by
  rw [inBB_of (r := 8415) (by decide) (by decide), bprod_8415_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8417_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8417 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 12 4))) (okVal
      (.bits 32 0) (widenE (halfV v 12 5)))) (inB p L g v 7896) (pairV v 50))) := by
  kernel_rfl
theorem bprod_8417 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8417 = .pair (erealValue .f32 (bel v 12 4 ibr 50 0))
      (erealValue .f32 (bel v 12 5 ibr 50 1)) := by
  rw [inBB_of (r := 8417) (by decide) (by decide), bprod_8417_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8419_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8419 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 12 6))) (okVal
      (.bits 32 0) (widenE (halfV v 12 7)))) (inB p L g v 7896) (pairV v 51))) := by
  kernel_rfl
theorem bprod_8419 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8419 = .pair (erealValue .f32 (bel v 12 6 ibr 51 0))
      (erealValue .f32 (bel v 12 7 ibr 51 1)) := by
  rw [inBB_of (r := 8419) (by decide) (by decide), bprod_8419_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8421_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8421 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 13 0))) (okVal
      (.bits 32 0) (widenE (halfV v 13 1)))) (inB p L g v 7896) (pairV v 52))) := by
  kernel_rfl
theorem bprod_8421 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8421 = .pair (erealValue .f32 (bel v 13 0 ibr 52 0))
      (erealValue .f32 (bel v 13 1 ibr 52 1)) := by
  rw [inBB_of (r := 8421) (by decide) (by decide), bprod_8421_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8423_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8423 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 13 2))) (okVal
      (.bits 32 0) (widenE (halfV v 13 3)))) (inB p L g v 7896) (pairV v 53))) := by
  kernel_rfl
theorem bprod_8423 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8423 = .pair (erealValue .f32 (bel v 13 2 ibr 53 0))
      (erealValue .f32 (bel v 13 3 ibr 53 1)) := by
  rw [inBB_of (r := 8423) (by decide) (by decide), bprod_8423_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8425_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8425 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 13 4))) (okVal
      (.bits 32 0) (widenE (halfV v 13 5)))) (inB p L g v 7896) (pairV v 54))) := by
  kernel_rfl
theorem bprod_8425 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8425 = .pair (erealValue .f32 (bel v 13 4 ibr 54 0))
      (erealValue .f32 (bel v 13 5 ibr 54 1)) := by
  rw [inBB_of (r := 8425) (by decide) (by decide), bprod_8425_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8427_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8427 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 13 6))) (okVal
      (.bits 32 0) (widenE (halfV v 13 7)))) (inB p L g v 7896) (pairV v 55))) := by
  kernel_rfl
theorem bprod_8427 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8427 = .pair (erealValue .f32 (bel v 13 6 ibr 55 0))
      (erealValue .f32 (bel v 13 7 ibr 55 1)) := by
  rw [inBB_of (r := 8427) (by decide) (by decide), bprod_8427_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8429_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8429 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 14 0))) (okVal
      (.bits 32 0) (widenE (halfV v 14 1)))) (inB p L g v 7896) (pairV v 56))) := by
  kernel_rfl
theorem bprod_8429 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8429 = .pair (erealValue .f32 (bel v 14 0 ibr 56 0))
      (erealValue .f32 (bel v 14 1 ibr 56 1)) := by
  rw [inBB_of (r := 8429) (by decide) (by decide), bprod_8429_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8431_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8431 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 14 2))) (okVal
      (.bits 32 0) (widenE (halfV v 14 3)))) (inB p L g v 7896) (pairV v 57))) := by
  kernel_rfl
theorem bprod_8431 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8431 = .pair (erealValue .f32 (bel v 14 2 ibr 57 0))
      (erealValue .f32 (bel v 14 3 ibr 57 1)) := by
  rw [inBB_of (r := 8431) (by decide) (by decide), bprod_8431_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8433_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8433 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 14 4))) (okVal
      (.bits 32 0) (widenE (halfV v 14 5)))) (inB p L g v 7896) (pairV v 58))) := by
  kernel_rfl
theorem bprod_8433 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8433 = .pair (erealValue .f32 (bel v 14 4 ibr 58 0))
      (erealValue .f32 (bel v 14 5 ibr 58 1)) := by
  rw [inBB_of (r := 8433) (by decide) (by decide), bprod_8433_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8435_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8435 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 14 6))) (okVal
      (.bits 32 0) (widenE (halfV v 14 7)))) (inB p L g v 7896) (pairV v 59))) := by
  kernel_rfl
theorem bprod_8435 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8435 = .pair (erealValue .f32 (bel v 14 6 ibr 59 0))
      (erealValue .f32 (bel v 14 7 ibr 59 1)) := by
  rw [inBB_of (r := 8435) (by decide) (by decide), bprod_8435_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8437_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8437 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 15 0))) (okVal
      (.bits 32 0) (widenE (halfV v 15 1)))) (inB p L g v 7896) (pairV v 60))) := by
  kernel_rfl
theorem bprod_8437 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8437 = .pair (erealValue .f32 (bel v 15 0 ibr 60 0))
      (erealValue .f32 (bel v 15 1 ibr 60 1)) := by
  rw [inBB_of (r := 8437) (by decide) (by decide), bprod_8437_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8439_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8439 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 15 2))) (okVal
      (.bits 32 0) (widenE (halfV v 15 3)))) (inB p L g v 7896) (pairV v 61))) := by
  kernel_rfl
theorem bprod_8439 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8439 = .pair (erealValue .f32 (bel v 15 2 ibr 61 0))
      (erealValue .f32 (bel v 15 3 ibr 61 1)) := by
  rw [inBB_of (r := 8439) (by decide) (by decide), bprod_8439_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8441_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8441 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 15 4))) (okVal
      (.bits 32 0) (widenE (halfV v 15 5)))) (inB p L g v 7896) (pairV v 62))) := by
  kernel_rfl
theorem bprod_8441 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8441 = .pair (erealValue .f32 (bel v 15 4 ibr 62 0))
      (erealValue .f32 (bel v 15 5 ibr 62 1)) := by
  rw [inBB_of (r := 8441) (by decide) (by decide), bprod_8441_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem bprod_8443_raw (p : Params) (L : Launch) (g : Nat) (v : V) :
    vBA p L g v 8443 =
    (okVal (.bits 64 0) (fma2E (joinValue (okVal (.bits 32 0) (widenE (halfV v 15 6))) (okVal
      (.bits 32 0) (widenE (halfV v 15 7)))) (inB p L g v 7896) (pairV v 63))) := by
  kernel_rfl
theorem bprod_8443 (p : Params) (L : Launch) (g : Nat) (v : V) {ibr : ℝ}
    (hib : pairRead (inB p L g v 7896) = some (.ok ((ibr : EReal), (ibr : EReal))))
    (h0 : ibr ≠ 0) :
    inBB p L g v 8443 = .pair (erealValue .f32 (bel v 15 6 ibr 63 0))
      (erealValue .f32 (bel v 15 7 ibr 63 1)) := by
  rw [inBB_of (r := 8443) (by decide) (by decide), bprod_8443_raw]
  simp only [widenE_halfV, okVal_ok, fma2_bias hib h0]
theorem chainV_append' (V : Nat → Value) : ∀ (a b : List Piece),
    chainV V (a ++ b) = chainV (chainV V a) b
  | [], _ => rfl
  | p :: a, b => chainV_append' (p.apply V) a b
/-- The P word of product pair `i` (Bias half `(i / 4, 2 (i % 4) + l)`, score pair `i`). -/
@[expose] def pwB (v : V) (ibr σ a : ℝ) (i : Nat) : Value :=
  .pair (.float .bf16 (pw (bel v (i / 4) (2 * (i % 4)) ibr i 0 * (σ : EReal) + (a : EReal))))
    (.float .bf16 (pw (bel v (i / 4) (2 * (i % 4) + 1) ibr i 1 * (σ : EReal) + (a : EReal))))
theorem vB0_hw (p : Params) (L : Launch) (g : Nat) (v : V) (hb : bPath p L g v = false) :
    vB0 p L g v = chainV (chainV (chainV (inBB p L g v) (pcsBB ++ [.br 634 false 5977 false]))
      (pcsBpA ++ [.jump 6299])) (pcsBC (tidX L g)) := by
  unfold vB0
  rw [hb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show pcsBB ++ [.br 634 false 5977 false] ++ pcsBpA ++ [.jump 6299] ++ pcsBC (tidX L g) =
    ((pcsBB ++ [.br 634 false 5977 false]) ++ (pcsBpA ++ [.jump 6299])) ++ pcsBC (tidX L g) by
    simp only [List.append_assoc]]
  rw [chainV_append', chainV_append']
theorem vB0_sw (p : Params) (L : Launch) (g : Nat) (v : V) (hb : bPath p L g v = true) :
    vB0 p L g v = chainV (chainV (chainV (inBB p L g v) (pcsBB ++ [.br 634 false 5977 true]))
      pcsBpB) (pcsBC (tidX L g)) := by
  unfold vB0
  rw [hb]
  simp only [↓reduceIte]
  rw [show pcsBB ++ [.br 634 false 5977 true] ++ pcsBpB ++ pcsBC (tidX L g) =
    ((pcsBB ++ [.br 634 false 5977 true]) ++ pcsBpB) ++ pcsBC (tidX L g) by
    simp only [List.append_assoc]]
  rw [chainV_append', chainV_append']
set_option maxRecDepth 100000 in
theorem bE_raw (W : Nat → Value) :
    chainV W pcsBE 7257 =
    (okVal (.bits 32 0) (addE (splitValue 64 (okVal (.bits 64 0) (add2E (okVal (.bits 64 0)
      (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (joinValue
      (okVal (.bits 32 0) (mulE (W 7257) (W 1362))) (.bits 32 (BitVec.ofNat 64 0))) (W 9573))) (W
      9577))) (W 9581))) (W 9585))) (W 9589))) (W 9593))) (W 9597))) (W 9601))) (W 9541))) (W
      9545))) (W 9549))) (W 9553))) (joinValue (W 4827) (W 4828)))) (joinValue (W 4843) (W
      4844)))) (joinValue (W 4859) (W 4860)))) (joinValue (W 4875) (W 4876)))) (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (W 9574) (W 9578))) (W 9582))) (W 9586))) (W 9590))) (W 9594)))
      (W 9598))) (W 9602))) (W 9542))) (W 9546))) (W 9550))) (W 9554))) (joinValue (W 4831) (W
      4832)))) (joinValue (W 4847) (W 4848)))) (joinValue (W 4863) (W 4864)))) (joinValue (W
      4879) (W 4880)))))) (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (W 9575) (W 9579))) (W 9583))) (W 9587))) (W 9591))) (W 9595))) (W 9599))) (W 9603))) (W
      9543))) (W 9547))) (W 9551))) (W 9555))) (joinValue (W 4835) (W 4836)))) (joinValue (W
      4851) (W 4852)))) (joinValue (W 4867) (W 4868)))) (joinValue (W 4883) (W 4884)))) (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (W 9576) (W 9580))) (W 9584))) (W 9588))) (W 9592)))
      (W 9596))) (W 9600))) (W 9604))) (W 9544))) (W 9548))) (W 9552))) (joinValue (W 4905) (W
      7252)))) (joinValue (W 4839) (W 4840)))) (joinValue (W 4855) (W 4856)))) (joinValue (W
      4871) (W 4872)))) (joinValue (W 4887) (W 4888))))))))).1 (splitValue 64 (okVal (.bits 64 0)
      (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (joinValue (okVal (.bits 32 0) (mulE (W 7257) (W 1362))) (.bits 32
      (BitVec.ofNat 64 0))) (W 9573))) (W 9577))) (W 9581))) (W 9585))) (W 9589))) (W 9593))) (W
      9597))) (W 9601))) (W 9541))) (W 9545))) (W 9549))) (W 9553))) (joinValue (W 4827) (W
      4828)))) (joinValue (W 4843) (W 4844)))) (joinValue (W 4859) (W 4860)))) (joinValue (W
      4875) (W 4876)))) (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0)
      (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (W 9574) (W 9578))) (W
      9582))) (W 9586))) (W 9590))) (W 9594))) (W 9598))) (W 9602))) (W 9542))) (W 9546))) (W
      9550))) (W 9554))) (joinValue (W 4831) (W 4832)))) (joinValue (W 4847) (W 4848))))
      (joinValue (W 4863) (W 4864)))) (joinValue (W 4879) (W 4880)))))) (okVal (.bits 64 0)
      (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (W 9575) (W 9579))) (W 9583))) (W
      9587))) (W 9591))) (W 9595))) (W 9599))) (W 9603))) (W 9543))) (W 9547))) (W 9551))) (W
      9555))) (joinValue (W 4835) (W 4836)))) (joinValue (W 4851) (W 4852)))) (joinValue (W 4867)
      (W 4868)))) (joinValue (W 4883) (W 4884)))) (okVal (.bits 64 0) (add2E (okVal (.bits 64 0)
      (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal
      (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64
      0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E (okVal (.bits 64 0) (add2E
      (W 9576) (W 9580))) (W 9584))) (W 9588))) (W 9592))) (W 9596))) (W 9600))) (W 9604))) (W
      9544))) (W 9548))) (W 9552))) (joinValue (W 4905) (W 7252)))) (joinValue (W 4839) (W
      4840)))) (joinValue (W 4855) (W 4856)))) (joinValue (W 4871) (W 4872)))) (joinValue (W
      4887) (W 4888))))))))).2)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9576 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9576 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1369))) (okVal (.bits 32 0) (ex2E true (W
      1370)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9575 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9575 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1367))) (okVal (.bits 32 0) (ex2E true (W
      1368)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1368 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1368 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8321) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1369 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1369 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8323) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1370 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1370 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8323) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1367 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1367 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8321) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_5051 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5051 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9575)).2 (splitValue
      64 (W 9575)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9576)).2 (splitValue 64 (W
      9576)).1)))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_5052 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5052 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9577)).2 (splitValue
      64 (W 9577)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9578)).2 (splitValue 64 (W
      9578)).1)))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9577 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9577 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1371))) (okVal (.bits 32 0) (ex2E true (W
      1372)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9578 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9578 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1373))) (okVal (.bits 32 0) (ex2E true (W
      1374)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1371 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1371 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8325) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1372 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1372 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8325) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1373 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1373 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8327) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1374 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1374 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8327) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_5053 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5053 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9577)).2 (splitValue
      64 (W 9577)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9578)).2 (splitValue 64 (W
      9578)).1)))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_5054 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5054 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9579)).2 (splitValue
      64 (W 9579)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9580)).2 (splitValue 64 (W
      9580)).1)))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9579 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9579 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1375))) (okVal (.bits 32 0) (ex2E true (W
      1376)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9580 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9580 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1377))) (okVal (.bits 32 0) (ex2E true (W
      1378)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1376 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1376 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8329) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1377 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1377 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8331) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1378 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1378 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8331) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1375 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1375 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8329) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_5055 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5055 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9579)).2 (splitValue
      64 (W 9579)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9580)).2 (splitValue 64 (W
      9580)).1)))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_5056 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5056 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9581)).2 (splitValue
      64 (W 9581)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9582)).2 (splitValue 64 (W
      9582)).1)))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9581 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9581 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1379))) (okVal (.bits 32 0) (ex2E true (W
      1380)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9582 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9582 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1381))) (okVal (.bits 32 0) (ex2E true (W
      1382)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1379 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1379 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8333) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1380 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1380 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8333) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1381 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1381 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8335) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1382 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1382 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8335) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_5057 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5057 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9581)).2 (splitValue
      64 (W 9581)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9582)).2 (splitValue 64 (W
      9582)).1)))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_5058 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5058 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9583)).2 (splitValue
      64 (W 9583)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9584)).2 (splitValue 64 (W
      9584)).1)))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9584 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9584 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1385))) (okVal (.bits 32 0) (ex2E true (W
      1386)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9583 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9583 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1383))) (okVal (.bits 32 0) (ex2E true (W
      1384)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1384 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1384 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8337) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1385 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1385 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8339) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1386 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1386 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8339) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1383 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1383 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8337) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_5059 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5059 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9583)).2 (splitValue
      64 (W 9583)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9584)).2 (splitValue 64 (W
      9584)).1)))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_5060 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5060 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9585)).2 (splitValue
      64 (W 9585)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9586)).2 (splitValue 64 (W
      9586)).1)))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9585 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9585 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1387))) (okVal (.bits 32 0) (ex2E true (W
      1388)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9586 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9586 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1389))) (okVal (.bits 32 0) (ex2E true (W
      1390)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1387 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1387 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8341) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1388 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1388 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8341) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1389 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1389 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8343) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1390 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1390 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8343) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_5061 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5061 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9585)).2 (splitValue
      64 (W 9585)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9586)).2 (splitValue 64 (W
      9586)).1)))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_5062 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5062 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9587)).2 (splitValue
      64 (W 9587)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9588)).2 (splitValue 64 (W
      9588)).1)))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9587 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9587 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1391))) (okVal (.bits 32 0) (ex2E true (W
      1392)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9588 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9588 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1393))) (okVal (.bits 32 0) (ex2E true (W
      1394)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1392 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1392 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8345) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1393 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1393 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8347) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1394 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1394 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8347) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1391 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1391 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8345) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_5063 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 5063 =
    (splitValue 64 (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9587)).2 (splitValue
      64 (W 9587)).1)) (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9588)).2 (splitValue 64 (W
      9588)).1)))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5064 (W : Nat → Value) :
    chainV W pcsBU1 5064 =
    (splitValue 64 (W 8594)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8594 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8594 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9589)).2 (splitValue 64 (W 9589)).1))
      (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9590)).2 (splitValue 64 (W 9590)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9589 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9589 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1395))) (okVal (.bits 32 0) (ex2E true (W
      1396)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9590 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9590 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1397))) (okVal (.bits 32 0) (ex2E true (W
      1398)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1395 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1395 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8349) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1396 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1396 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8349) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1397 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1397 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8351) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1398 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1398 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8351) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5065 (W : Nat → Value) :
    chainV W pcsBU1 5065 =
    (splitValue 64 (W 8594)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5066 (W : Nat → Value) :
    chainV W pcsBU1 5066 =
    (splitValue 64 (W 8593)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8593 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8593 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9591)).2 (splitValue 64 (W 9591)).1))
      (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9592)).2 (splitValue 64 (W 9592)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9592 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9592 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1401))) (okVal (.bits 32 0) (ex2E true (W
      1402)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9591 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9591 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1399))) (okVal (.bits 32 0) (ex2E true (W
      1400)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1400 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1400 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8353) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1401 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1401 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8355) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1402 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1402 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8355) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1399 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1399 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8353) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5067 (W : Nat → Value) :
    chainV W pcsBU1 5067 =
    (splitValue 64 (W 8593)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5068 (W : Nat → Value) :
    chainV W pcsBU1 5068 =
    (splitValue 64 (W 8592)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8592 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8592 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9593)).2 (splitValue 64 (W 9593)).1))
      (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9594)).2 (splitValue 64 (W 9594)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9593 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9593 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1403))) (okVal (.bits 32 0) (ex2E true (W
      1404)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9594 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9594 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1405))) (okVal (.bits 32 0) (ex2E true (W
      1406)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1403 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1403 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8357) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1404 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1404 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8357) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1405 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1405 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8359) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1406 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1406 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8359) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5069 (W : Nat → Value) :
    chainV W pcsBU1 5069 =
    (splitValue 64 (W 8592)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5070 (W : Nat → Value) :
    chainV W pcsBU1 5070 =
    (splitValue 64 (W 8591)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8591 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8591 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9595)).2 (splitValue 64 (W 9595)).1))
      (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9596)).2 (splitValue 64 (W 9596)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9595 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9595 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1407))) (okVal (.bits 32 0) (ex2E true (W
      1408)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9596 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9596 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1409))) (okVal (.bits 32 0) (ex2E true (W
      1410)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1408 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1408 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8361) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1409 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1409 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8363) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1410 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1410 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8363) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1407 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1407 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8361) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5071 (W : Nat → Value) :
    chainV W pcsBU1 5071 =
    (splitValue 64 (W 8591)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5072 (W : Nat → Value) :
    chainV W pcsBU1 5072 =
    (splitValue 64 (W 8590)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8590 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8590 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9597)).2 (splitValue 64 (W 9597)).1))
      (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9598)).2 (splitValue 64 (W 9598)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9597 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9597 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1411))) (okVal (.bits 32 0) (ex2E true (W
      1412)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9598 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9598 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1413))) (okVal (.bits 32 0) (ex2E true (W
      1414)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1411 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1411 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8365) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1412 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1412 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8365) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1413 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1413 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8367) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1414 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1414 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8367) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5073 (W : Nat → Value) :
    chainV W pcsBU1 5073 =
    (splitValue 64 (W 8590)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5074 (W : Nat → Value) :
    chainV W pcsBU1 5074 =
    (splitValue 64 (W 8589)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8589 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8589 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9599)).2 (splitValue 64 (W 9599)).1))
      (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9600)).2 (splitValue 64 (W 9600)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9600 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9600 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1417))) (okVal (.bits 32 0) (ex2E true (W
      1418)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9599 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9599 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1415))) (okVal (.bits 32 0) (ex2E true (W
      1416)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1416 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1416 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8369) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1417 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1417 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8371) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1418 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1418 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8371) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1415 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1415 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8369) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5075 (W : Nat → Value) :
    chainV W pcsBU1 5075 =
    (splitValue 64 (W 8589)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5076 (W : Nat → Value) :
    chainV W pcsBU1 5076 =
    (splitValue 64 (W 8588)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8588 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8588 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9601)).2 (splitValue 64 (W 9601)).1))
      (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9602)).2 (splitValue 64 (W 9602)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9601 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9601 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1419))) (okVal (.bits 32 0) (ex2E true (W
      1420)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9602 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9602 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1421))) (okVal (.bits 32 0) (ex2E true (W
      1422)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1419 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1419 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8373) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1420 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1420 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8373) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1421 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1421 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8375) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1422 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1422 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8375) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5077 (W : Nat → Value) :
    chainV W pcsBU1 5077 =
    (splitValue 64 (W 8588)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5078 (W : Nat → Value) :
    chainV W pcsBU1 5078 =
    (splitValue 64 (W 8587)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8587 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8587 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9603)).2 (splitValue 64 (W 9603)).1))
      (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9604)).2 (splitValue 64 (W 9604)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9603 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9603 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1423))) (okVal (.bits 32 0) (ex2E true (W
      1424)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9604 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9604 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1425))) (okVal (.bits 32 0) (ex2E true (W
      1426)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1424 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1424 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8377) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1425 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1425 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8379) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1426 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1426 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8379) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1423 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1423 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8377) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_5079 (W : Nat → Value) :
    chainV W pcsBU1 5079 =
    (splitValue 64 (W 8587)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5080 (W : Nat → Value) :
    chainV W pcsBU2 5080 =
    (splitValue 64 (W 8586)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8586 (W : Nat → Value) :
    chainV W pcsBU1 8586 =
    (W 8586) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8586 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8586 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9541)).2 (splitValue 64 (W 9541)).1))
      (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9542)).2 (splitValue 64 (W 9542)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9541 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9541 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1427))) (okVal (.bits 32 0) (ex2E true (W
      1428)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9542 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9542 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1429))) (okVal (.bits 32 0) (ex2E true (W
      1430)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1427 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1427 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8381) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1428 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1428 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8381) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1429 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1429 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8383) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1430 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1430 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8383) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5081 (W : Nat → Value) :
    chainV W pcsBU2 5081 =
    (splitValue 64 (W 8586)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5082 (W : Nat → Value) :
    chainV W pcsBU2 5082 =
    (splitValue 64 (W 8585)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8585 (W : Nat → Value) :
    chainV W pcsBU1 8585 =
    (W 8585) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8585 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8585 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9543)).2 (splitValue 64 (W 9543)).1))
      (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9544)).2 (splitValue 64 (W 9544)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9544 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9544 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1433))) (okVal (.bits 32 0) (ex2E true (W
      1434)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9543 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9543 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1431))) (okVal (.bits 32 0) (ex2E true (W
      1432)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1432 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1432 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8385) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1433 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1433 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8387) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1434 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1434 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8387) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1431 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1431 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8385) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5083 (W : Nat → Value) :
    chainV W pcsBU2 5083 =
    (splitValue 64 (W 8585)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5084 (W : Nat → Value) :
    chainV W pcsBU2 5084 =
    (splitValue 64 (W 8584)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8584 (W : Nat → Value) :
    chainV W pcsBU1 8584 =
    (W 8584) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8584 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8584 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9545)).2 (splitValue 64 (W 9545)).1))
      (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9546)).2 (splitValue 64 (W 9546)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9545 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9545 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1435))) (okVal (.bits 32 0) (ex2E true (W
      1436)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9546 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9546 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1437))) (okVal (.bits 32 0) (ex2E true (W
      1438)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1435 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1435 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8389) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1436 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1436 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8389) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1437 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1437 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8391) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1438 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1438 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8391) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5085 (W : Nat → Value) :
    chainV W pcsBU2 5085 =
    (splitValue 64 (W 8584)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5086 (W : Nat → Value) :
    chainV W pcsBU2 5086 =
    (splitValue 64 (W 8583)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8583 (W : Nat → Value) :
    chainV W pcsBU1 8583 =
    (W 8583) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8583 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8583 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9547)).2 (splitValue 64 (W 9547)).1))
      (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9548)).2 (splitValue 64 (W 9548)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9547 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9547 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1439))) (okVal (.bits 32 0) (ex2E true (W
      1440)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9548 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9548 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1441))) (okVal (.bits 32 0) (ex2E true (W
      1442)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1440 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1440 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8393) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1441 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1441 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8395) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1442 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1442 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8395) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1439 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1439 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8393) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5087 (W : Nat → Value) :
    chainV W pcsBU2 5087 =
    (splitValue 64 (W 8583)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5088 (W : Nat → Value) :
    chainV W pcsBU2 5088 =
    (splitValue 64 (W 8582)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8582 (W : Nat → Value) :
    chainV W pcsBU1 8582 =
    (W 8582) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8582 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8582 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9549)).2 (splitValue 64 (W 9549)).1))
      (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9550)).2 (splitValue 64 (W 9550)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9549 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9549 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1443))) (okVal (.bits 32 0) (ex2E true (W
      1444)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9550 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9550 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1445))) (okVal (.bits 32 0) (ex2E true (W
      1446)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1443 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1443 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8397) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1444 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1444 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8397) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1445 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1445 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8399) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1446 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1446 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8399) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5089 (W : Nat → Value) :
    chainV W pcsBU2 5089 =
    (splitValue 64 (W 8582)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5090 (W : Nat → Value) :
    chainV W pcsBU2 5090 =
    (splitValue 64 (W 8581)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8581 (W : Nat → Value) :
    chainV W pcsBU1 8581 =
    (W 8581) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8581 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8581 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9551)).2 (splitValue 64 (W 9551)).1))
      (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9552)).2 (splitValue 64 (W 9552)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9552 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9552 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1449))) (okVal (.bits 32 0) (ex2E true (W
      1450)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9551 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9551 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1447))) (okVal (.bits 32 0) (ex2E true (W
      1448)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1448 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1448 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8401) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1449 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1449 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8403) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1450 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1450 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8403) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1447 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1447 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8401) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5091 (W : Nat → Value) :
    chainV W pcsBU2 5091 =
    (splitValue 64 (W 8581)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5092 (W : Nat → Value) :
    chainV W pcsBU2 5092 =
    (splitValue 64 (W 8580)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8580 (W : Nat → Value) :
    chainV W pcsBU1 8580 =
    (W 8580) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8580 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8580 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9553)).2 (splitValue 64 (W 9553)).1))
      (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9554)).2 (splitValue 64 (W 9554)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9553 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9553 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1451))) (okVal (.bits 32 0) (ex2E true (W
      1452)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9554 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9554 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1453))) (okVal (.bits 32 0) (ex2E true (W
      1454)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1451 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1451 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8405) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1452 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1452 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8405) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1453 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1453 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8407) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1454 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1454 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8407) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5093 (W : Nat → Value) :
    chainV W pcsBU2 5093 =
    (splitValue 64 (W 8580)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5094 (W : Nat → Value) :
    chainV W pcsBU2 5094 =
    (splitValue 64 (W 8579)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8579 (W : Nat → Value) :
    chainV W pcsBU1 8579 =
    (W 8579) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8579 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8579 =
    (joinValue (okVal (.bits 32 0) (cvtPE (splitValue 64 (W 9555)).2 (splitValue 64 (W 9555)).1))
      (okVal (.bits 32 0) (cvtPE (W 7252) (splitValue 64 (W 9556)).1))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9555 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9555 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1455))) (okVal (.bits 32 0) (ex2E true (W
      1456)))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_7252 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 7252 =
    (okVal (.bits 32 0) (ex2E true (W 1458))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9556 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9556 =
    (joinValue (okVal (.bits 32 0) (ex2E true (W 1457))) (W 1458)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1456 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1456 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8409) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1457 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1457 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8411) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1458 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1458 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8411) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1455 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1455 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8409) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_5095 (W : Nat → Value) :
    chainV W pcsBU2 5095 =
    (splitValue 64 (W 8579)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5099 (W : Nat → Value) :
    chainV W pcsBU3 5099 =
    (splitValue 64 (W 8578)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_8578 (W : Nat → Value) :
    chainV W pcsBU2 8578 =
    (W 8578) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8578 (W : Nat → Value) :
    chainV W pcsBU1 8578 =
    (W 8578) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8578 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8578 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W
      9557)).2)) (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9557)).1)))) (okVal (.bits 32
      0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9558)).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (W 9558)).1))))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9557 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9557 =
    (joinValue (W 1459) (W 1460)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9558 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9558 =
    (joinValue (W 1461) (W 1462)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1459 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1459 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8413) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1460 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1460 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8413) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1461 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1461 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8415) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1462 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1462 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8415) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5100 (W : Nat → Value) :
    chainV W pcsBU3 5100 =
    (splitValue 64 (W 8578)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5101 (W : Nat → Value) :
    chainV W pcsBU3 5101 =
    (splitValue 64 (W 8577)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_8577 (W : Nat → Value) :
    chainV W pcsBU2 8577 =
    (W 8577) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8577 (W : Nat → Value) :
    chainV W pcsBU1 8577 =
    (W 8577) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8577 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8577 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W
      9559)).2)) (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9559)).1)))) (okVal (.bits 32
      0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9560)).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (W 9560)).1))))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9560 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9560 =
    (joinValue (W 1465) (W 1466)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9559 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9559 =
    (joinValue (W 1463) (W 1464)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1464 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1464 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8417) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1465 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1465 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8419) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1466 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1466 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8419) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1463 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1463 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8417) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5102 (W : Nat → Value) :
    chainV W pcsBU3 5102 =
    (splitValue 64 (W 8577)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5103 (W : Nat → Value) :
    chainV W pcsBU3 5103 =
    (splitValue 64 (W 8576)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_8576 (W : Nat → Value) :
    chainV W pcsBU2 8576 =
    (W 8576) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8576 (W : Nat → Value) :
    chainV W pcsBU1 8576 =
    (W 8576) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8576 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8576 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W
      9561)).2)) (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9561)).1)))) (okVal (.bits 32
      0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9562)).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (W 9562)).1))))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9561 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9561 =
    (joinValue (W 1467) (W 1468)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9562 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9562 =
    (joinValue (W 1469) (W 1470)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1467 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1467 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8421) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1468 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1468 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8421) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1469 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1469 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8423) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1470 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1470 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8423) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5104 (W : Nat → Value) :
    chainV W pcsBU3 5104 =
    (splitValue 64 (W 8576)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5105 (W : Nat → Value) :
    chainV W pcsBU3 5105 =
    (splitValue 64 (W 8575)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_8575 (W : Nat → Value) :
    chainV W pcsBU2 8575 =
    (W 8575) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8575 (W : Nat → Value) :
    chainV W pcsBU1 8575 =
    (W 8575) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8575 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8575 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W
      9563)).2)) (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9563)).1)))) (okVal (.bits 32
      0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9564)).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (W 9564)).1))))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9563 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9563 =
    (joinValue (W 1471) (W 1472)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9564 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9564 =
    (joinValue (W 1473) (W 1474)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1472 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1472 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8425) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1473 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1473 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8427) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1474 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1474 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8427) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1471 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1471 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8425) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5106 (W : Nat → Value) :
    chainV W pcsBU3 5106 =
    (splitValue 64 (W 8575)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5107 (W : Nat → Value) :
    chainV W pcsBU3 5107 =
    (splitValue 64 (W 8574)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_8574 (W : Nat → Value) :
    chainV W pcsBU2 8574 =
    (W 8574) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8574 (W : Nat → Value) :
    chainV W pcsBU1 8574 =
    (W 8574) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8574 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8574 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W
      9565)).2)) (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9565)).1)))) (okVal (.bits 32
      0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9566)).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (W 9566)).1))))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9565 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9565 =
    (joinValue (W 1475) (W 1476)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9566 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9566 =
    (joinValue (W 1477) (W 1478)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1475 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1475 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8429) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1476 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1476 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8429) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1477 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1477 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8431) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1478 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1478 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8431) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5108 (W : Nat → Value) :
    chainV W pcsBU3 5108 =
    (splitValue 64 (W 8574)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5109 (W : Nat → Value) :
    chainV W pcsBU3 5109 =
    (splitValue 64 (W 8573)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_8573 (W : Nat → Value) :
    chainV W pcsBU2 8573 =
    (W 8573) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8573 (W : Nat → Value) :
    chainV W pcsBU1 8573 =
    (W 8573) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8573 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8573 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W
      9567)).2)) (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9567)).1)))) (okVal (.bits 32
      0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9568)).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (W 9568)).1))))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9568 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9568 =
    (joinValue (W 1481) (W 1482)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9567 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9567 =
    (joinValue (W 1479) (W 1480)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1480 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1480 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8433) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1481 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1481 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8435) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1482 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1482 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8435) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1479 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1479 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8433) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5110 (W : Nat → Value) :
    chainV W pcsBU3 5110 =
    (splitValue 64 (W 8573)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5111 (W : Nat → Value) :
    chainV W pcsBU3 5111 =
    (splitValue 64 (W 8572)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_8572 (W : Nat → Value) :
    chainV W pcsBU2 8572 =
    (W 8572) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8572 (W : Nat → Value) :
    chainV W pcsBU1 8572 =
    (W 8572) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8572 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8572 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W
      9569)).2)) (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9569)).1)))) (okVal (.bits 32
      0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9570)).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (W 9570)).1))))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9569 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9569 =
    (joinValue (W 1483) (W 1484)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9570 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9570 =
    (joinValue (W 1485) (W 1486)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1483 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1483 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8437) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1484 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1484 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8437) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1485 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1485 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8439) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1486 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1486 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8439) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5112 (W : Nat → Value) :
    chainV W pcsBU3 5112 =
    (splitValue 64 (W 8572)).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5113 (W : Nat → Value) :
    chainV W pcsBU3 5113 =
    (splitValue 64 (W 8571)).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU2_8571 (W : Nat → Value) :
    chainV W pcsBU2 8571 =
    (W 8571) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU1_8571 (W : Nat → Value) :
    chainV W pcsBU1 8571 =
    (W 8571) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hC_8571 (W : Nat → Value) (t : Nat) :
    chainV W (pcsBC t) 8571 =
    (joinValue (okVal (.bits 32 0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W
      9571)).2)) (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9571)).1)))) (okVal (.bits 32
      0) (cvtPE (okVal (.bits 32 0) (ex2E true (splitValue 64 (W 9572)).2)) (okVal (.bits 32 0)
      (ex2E true (splitValue 64 (W 9572)).1))))) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9571 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9571 =
    (joinValue (W 1487) (W 1488)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hA_9572 (W : Nat → Value) :
    chainV W (pcsBpA ++ [.jump 6299]) 9572 =
    (joinValue (W 1489) (W 1490)) := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1488 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1488 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8441) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1489 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1489 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8443) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1490 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1490 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8443) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).2 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hB_1487 (W : Nat → Value) :
    chainV W (pcsBB ++ [.br 634 false 5977 false]) 1487 =
    (splitValue 64 (okVal (.bits 64 0) (fma2E (W 8441) (joinValue (W 7132) (W 7132)) (joinValue
      (okVal (.bits 32 0) (mulE (W 4565) (W 1230))) (okVal (.bits 32 0) (mulE (W 4565) (W
      1230))))))).1 := by
  kernel_rfl
set_option maxRecDepth 100000 in
theorem hU3_5114 (W : Nat → Value) :
    chainV W pcsBU3 5114 =
    (splitValue 64 (W 8571)).2 := by
  kernel_rfl
end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
