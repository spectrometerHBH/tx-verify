-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Softmax.Data.W1Inp

/-! ## Softmax.Data.ExpVal1 -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

noncomputable section

private theorem ev_fma_native {d x y z : Value} {u : EReal} {v w : ℝ}
    (hx : Ev x u) (hy : Ev y v) (hz : Ev z w) (hv : 0 < v) :
    Ev (Ref.Vals.okVal d (Ref.Vals.floatE (Ref.Vals.fmaI .rn false) [x, y, z]))
      (u * v + w) := by
  exact ev_fma hx hy hz hv

/-- The score register each shifted score (register `1288 + 2 u`) is made of. -/
@[expose] def srcTab (u : Nat) : Nat :=
  [1415, 1416, 1417, 1418, 1420, 1421, 1422, 1423, 1425, 1426, 1428, 1429, 1431, 1432,
   1433, 1434, 1436, 1437, 1438, 1439, 1441, 1442, 1443, 1444, 1446, 1447, 1449, 1450,
   1452, 1453, 1454, 1455, 1457, 1458, 1460, 1461, 1463, 1464, 1465, 1466, 1468, 1469,
   1471, 1472, 1474, 1475, 1476, 1477, 1479, 1480, 1481, 1482, 1484, 1485, 1486, 1487,
   1489, 1490, 1492, 1493, 1495, 1496, 1497, 1498].getD u 0

/-- **The shifted scores**: the register `r` of the facts holds `x * scale + c` of the masked score
`x` in register `srcTab ((r - 1288) / 2)`. -/
theorem e1_ev {V : Nat → Value} {xs : Nat → EReal} {sc c : ℝ}
    (hs : ∀ r ∈ scoreRegs, Ev (V r) (xs r)) (h498 : Ev (V 498) sc) (hsc : 0 < sc)
    (hc : Ev (Gen.ex1_v1848 V) c) :
    ∀ p ∈ Gen.ex1_facts3 V, Ev p.2 (xs (srcTab ((p.1 - 1288) / 2)) * sc + c) := by
  intro p hp
  simp only [Gen.ex1_facts3, List.mem_cons, List.not_mem_nil] at hp
  repeat' rcases hp with rfl | hp
  all_goals
    simp only [srcTab, Nat.reduceSub, Nat.reduceDiv, List.getD_cons_zero, List.getD_cons_succ]
    exact ev_fma_native (hs _ (by decide)) h498 hc hsc

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpVal2 -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

noncomputable section

theorem add2F {d : Value} {x0 x1 y0 y1 : ℝ} :
    Ref.Vals.okVal d (Gen.exponentPairAdd (joinValue (.float .f32 x0) (.float .f32 x1))
      (joinValue (.float .f32 y0) (.float .f32 y1))) =
      joinValue (.float .f32 (x0 + y0)) (.float .f32 (x1 + y1)) := by
  have hj : ∀ a b : ℝ, joinValue (.float .f32 a) (.float .f32 b) =
      .pair (.float .f32 a) (.float .f32 b) := fun _ _ => rfl
  simp only [Gen.exponentPairAdd, hj, V5.Step.idealOr, Ref.Vals.okVal]
  rfl

theorem selp_float (q : Bool) (u : ℝ) (d : Value) :
    Ref.Vals.okVal d (Gen.selectFloat (.float .f32 u) (.float .f32 u) (.pred q)) =
      .float .f32 u := by
  cases q <;> rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpVal3 -/

section

public section

/-! # Rewriting lemmas of the exponent window

The input registers of the sixteen software instances, the exponential of a shifted score, the sum
of two `f32` words and the halves of a pair of them. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (addI ex2E floatE okVal)
open PTX.V5.Step (erealValue_coe)
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- The input registers of the sixteen software instances. -/
@[expose] def swTab (i : Nat) : Nat :=
  [1312, 1314, 1316, 1318, 1344, 1346, 1348, 1350, 1376, 1378, 1380, 1382, 1408, 1410, 1412,
    1414].getD i 0

theorem xRegs_eq : xRegs = (List.range 64).map (1288 + 2 * ·) := by decide +kernel

theorem addF {fz : Bool} {d : Value} {a b : ℝ} :
    Ref.Vals.okVal d (Ref.Vals.floatE (Ref.Vals.addI fz) [.float .f32 a, .float .f32 b]) =
      .float .f32 (a + b) := by
  rw [(ev_add (fz := fz) (d := d) (ev_real a) (ev_real b)).1, erealValue_coe]
  rfl

theorem split_pair (a b : ℝ) : splitValue 64 (joinValue (.float .f32 a) (.float .f32 b)) =
    (.float .f32 a, .float .f32 b) := rfl

theorem ex2_val {W : Nat → Value} {X : Nat → EReal} (hx : ∀ r ∈ xRegs, Ev (W r) (X r)) {r : Nat}
    (hr : r ∈ xRegs) (fz : Bool) (d : Value) :
    Ref.Vals.okVal d (Ref.Vals.ex2E fz (W r)) = .float .f32 (pw2 (X r)) := by
  rw [(ev_ex2 (fz := fz) (d := d) (hx r hr)).1, erealValue_coe]
  rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpVal4 -/

section

public section

/-! # The exponent window's words, the row sum and the probability words

Register `1994 + k` holds the exponentials of the shifted scores `X (1288 + 32 (k / 6) + 4 (k % 6))`
and the next register of the shifted scores as a pair, register `508 + i` the exponential of the
input of software instance `i`. The pack turns word `c` of the store into the `bf16` pair of the
exponentials of `X (1288 + 4 c)` and `X (1290 + 4 c)`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
noncomputable section

/-- The pair register `k`: two adjacent exponentials. -/
@[expose] def pairTab (X : Nat → EReal) (k : Nat) : Value :=
  joinValue (.float .f32 (pw2 (X (1288 + 32 * (k / 6) + 4 * (k % 6)))))
    (.float .f32 (pw2 (X (1290 + 32 * (k / 6) + 4 * (k % 6)))))

/-- The single register `i`: the exponential of the input of software instance `i`. -/
@[expose] def singTab (X : Nat → EReal) (i : Nat) : Value := .float .f32 (pw2 (X (swTab i)))

/-- **The exponent window's words** (registers 1994 to 2017, 508 to 523) and **the row sum**
(register 1529), from the shifted scores `X` and the outputs of the software instances. -/
theorem e2_regs {W : Nat → Value} {X : Nat → EReal} (hx : ∀ r ∈ xRegs, Ev (W r) (X r))
    (hy : ∀ r, 1271 ≤ r → r < 1287 → W r = .float .f32 (pw2 (X (swTab (r - 1271)))))
    {q q' : Bool} (hq : W 179 = .pred q) (hq' : W 180 = .pred q') :
    ∀ p ∈ Gen.ex2_facts5 W, (1994 ≤ p.1 → p.1 < 2018 → p.2 = pairTab X (p.1 - 1994)) ∧
      (508 ≤ p.1 → p.1 < 524 → p.2 = singTab X (p.1 - 508)) ∧
      (1529 = p.1 → p.2 = .float .f32 ((xRegs.map fun r => pw2 (X r)).sum)) := by
  intro p hp
  simp only [Gen.ex2_facts5, List.mem_cons, List.not_mem_nil] at hp
  repeat' rcases hp with rfl | hp
  all_goals
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩ <;> try (exfalso; omega)
    all_goals
      simp (disch := first | decide | decide +kernel) only [
        Gen.ex2_v2089, Gen.ex2_v2090, Gen.ex2_v2091, Gen.ex2_v2092, Gen.ex2_v2093,
        Gen.ex2_v2094, Gen.ex2_v2095, Gen.ex2_v2096, Gen.ex2_v2097, Gen.ex2_v2098,
        Gen.ex2_v2099, Gen.ex2_v2100, Gen.ex2_v2101, Gen.ex2_v2102, Gen.ex2_v2103,
        Gen.ex2_v2104, Gen.ex2_v2105, Gen.ex2_v2106, Gen.ex2_v2107, Gen.ex2_v2108,
        Gen.ex2_v2109, Gen.ex2_v2110, Gen.ex2_v2111, Gen.ex2_v2112, Gen.ex2_v2113,
        Gen.ex2_v2114, Gen.ex2_v2115, Gen.ex2_v2116, Gen.ex2_v2117, Gen.ex2_v2118,
        Gen.ex2_v2119, Gen.ex2_v2120, Gen.ex2_v2121, Gen.ex2_v2122, Gen.ex2_v2123,
        Gen.ex2_v2124, Gen.ex2_v2125, Gen.ex2_v2126, Gen.ex2_v2127, Gen.ex2_v2128,
        Gen.ex2_v2129, Gen.ex2_v2130, Gen.ex2_v2131, Gen.ex2_v2132, Gen.ex2_v2133,
        Gen.ex2_v2134, Gen.ex2_v2135, Gen.ex2_v2136, Gen.ex2_v2137, Gen.ex2_v2138,
        Gen.ex2_v2139, Gen.ex2_v2140, Gen.ex2_v2141, Gen.ex2_v2142, Gen.ex2_v2143,
        Gen.ex2_v2144, Gen.ex2_v2145, Gen.ex2_v2146, Gen.ex2_v2147, Gen.ex2_v2148,
        Gen.ex2_v2149, Gen.ex2_v2150, Gen.ex2_v2151, Gen.ex2_v2152, Gen.ex2_v2153,
        Gen.ex2_v2154, Gen.ex2_v2155, Gen.ex2_v2156, Gen.ex2_v2157, Gen.ex2_v2158,
        Gen.ex2_v2159, Gen.ex2_v2160, Gen.ex2_v2161, Gen.ex2_v2162, Gen.ex2_v2163,
        Gen.ex2_v2164, Gen.ex2_v2165, Gen.ex2_v2166, Gen.ex2_v2167, Gen.ex2_v2168,
        Gen.ex2_v2169, Gen.ex2_v2170, Gen.ex2_v2171, Gen.ex2_v2172, Gen.ex2_v2173,
        Gen.ex2_v2174, Gen.ex2_v2175, Gen.ex2_v2176, Gen.ex2_v2177, Gen.ex2_v2178,
        Gen.ex2_v2179, Gen.ex2_v2180, Gen.ex2_v2181, Gen.ex2_v2182, Gen.ex2_v2183,
        Gen.ex2_v2184, Gen.ex2_v2185, Gen.ex2_v2186, Gen.ex2_v2187, Gen.ex2_v2188,
        Gen.ex2_v2189, Gen.ex2_v2190, Gen.ex2_v2191, Gen.ex2_v2192, Gen.ex2_v2193,
        Gen.ex2_v2194, Gen.ex2_v2195, Gen.ex2_v2196, Gen.ex2_v2197, Gen.ex2_v2198,
        Gen.ex2_v2199, Gen.ex2_v2200, Gen.ex2_v2201, Gen.ex2_v2202, Gen.ex2_v2203,
        Gen.ex2_v2204, Gen.ex2_v2205, Gen.ex2_v2206, Gen.ex2_v2207, Gen.ex2_v2208,
        Gen.ex2_v2209, Gen.ex2_v2210, Gen.ex2_v2211, Gen.ex2_v2212, Gen.ex2_v2213,
        Gen.ex2_v2214, Gen.ex2_v2215, Gen.ex2_v2216, Gen.ex2_v2217, Gen.ex2_v2218,
        Gen.ex2_v2219, Gen.ex2_v2220, Gen.ex2_v2221, Gen.ex2_v2222, Gen.ex2_v2223,
        Gen.ex2_v2224, Gen.ex2_v2225, Gen.ex2_v2226, Gen.ex2_v2227, Gen.ex2_v2228,
        Gen.ex2_v2229, Gen.ex2_v2230, Gen.ex2_v2231, Gen.ex2_v2232_0, Gen.ex2_v2232_1,
        Gen.ex2_v2233, ex2_val hx, hy, hq, hq', add2F, selp_float, addF,
        split_pair, pairTab, singTab, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv,
        Nat.reduceMod, Nat.reduceSub, swTab, List.getD_cons_zero, List.getD_cons_succ]
    all_goals
      rw [xRegs_eq]
      simp only [List.range_succ, List.map_cons, List.sum_cons, List.sum_nil, List.map_nil,
        List.range_zero, List.map_append, List.sum_append, List.nil_append]
      congr 1
      ring_nf

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpVal5 -/

section

public section

/-! # The words of the probability store

Word `c` of the store (register `1677 + c`) is the `bf16` pair of the exponentials of the shifted
scores `X (1288 + 4 c)` and `X (1290 + 4 c)`, from the exponent window's words. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
noncomputable section

/-- The word `c` of the probability store. -/
@[expose] def pWord (X : Nat → EReal) (c : Nat) : Value :=
  .pair (.float .bf16 (pw2 (X (1288 + 4 * c)))) (.float .bf16 (pw2 (X (1290 + 4 * c))))

private theorem pack_eq {d : Value} {x y : ℝ} :
    Ref.Vals.okVal d (PTX.V5.Step.bf2E (.float .f32 x) (.float .f32 y)) =
      .pair (.float .bf16 y) (.float .bf16 x) := by
  have h : PTX.V5.Step.bf2E (.float .f32 x) (.float .f32 y) =
      .ok (.pair (.float .bf16 y) (.float .bf16 x)) := PTX.V5.Step.bf2E_float x y
  rw [h]
  rfl

/-- **The pack's words**: the first run's registers and the second's. -/
theorem pk_words {W : Nat → Value} {X : Nat → EReal}
    (h1 : ∀ r, 1994 ≤ r → r < 2018 → W r = pairTab X (r - 1994))
    (h2 : ∀ r, 508 ≤ r → r < 524 → W r = singTab X (r - 508)) :
    (∀ p ∈ Gen.pk1_facts2 W, p.2 = pWord X (p.1 - 1677)) ∧
      ∀ p ∈ Gen.pk2_facts1 W, p.2 = pWord X (p.1 - 1677) := by
  constructor <;> intro p hp
  all_goals
    simp only [Gen.pk1_facts2, Gen.pk2_facts1, List.mem_cons, List.not_mem_nil] at hp
    repeat' rcases hp with rfl | hp
    all_goals
      simp (disch := first | decide | decide +kernel) only [
      Gen.pk1_v951_0, Gen.pk1_v951_1, Gen.pk1_v952, Gen.pk1_v953_0, Gen.pk1_v953_1,
      Gen.pk1_v954, Gen.pk1_v955_0, Gen.pk1_v955_1, Gen.pk1_v956, Gen.pk1_v957_0,
      Gen.pk1_v957_1, Gen.pk1_v958, Gen.pk1_v959_0, Gen.pk1_v959_1, Gen.pk1_v960,
      Gen.pk1_v961_0, Gen.pk1_v961_1, Gen.pk1_v962, Gen.pk1_v963_0, Gen.pk1_v963_1,
      Gen.pk1_v964, Gen.pk1_v965_0, Gen.pk1_v965_1, Gen.pk1_v966, Gen.pk1_v967_0,
      Gen.pk1_v967_1, Gen.pk1_v968, Gen.pk1_v969_0, Gen.pk1_v969_1, Gen.pk1_v970,
      Gen.pk1_v971_0, Gen.pk1_v971_1, Gen.pk1_v972, Gen.pk1_v973_0, Gen.pk1_v973_1,
      Gen.pk1_v974, Gen.pk1_v975_0, Gen.pk1_v975_1, Gen.pk1_v976, Gen.pk1_v977_0,
      Gen.pk1_v977_1, Gen.pk1_v978, Gen.pk1_v979_0, Gen.pk1_v979_1, Gen.pk1_v980,
      Gen.pk1_v981_0, Gen.pk1_v981_1, Gen.pk1_v982, Gen.pk1_v983_0, Gen.pk1_v983_1,
      Gen.pk1_v984, Gen.pk1_v985_0, Gen.pk1_v985_1, Gen.pk1_v986, Gen.pk1_v987_0,
      Gen.pk1_v987_1, Gen.pk1_v988, Gen.pk1_v989_0, Gen.pk1_v989_1, Gen.pk1_v990,
      Gen.pk1_v991_0, Gen.pk1_v991_1, Gen.pk1_v992, Gen.pk1_v993_0, Gen.pk1_v993_1,
      Gen.pk1_v994, Gen.pk1_v995_0, Gen.pk1_v995_1, Gen.pk1_v996, Gen.pk1_v997_0,
      Gen.pk1_v997_1, Gen.pk1_v998, Gen.pk2_v1000, Gen.pk2_v1001, Gen.pk2_v1002, Gen.pk2_v1003,
      Gen.pk2_v1004, Gen.pk2_v1005, Gen.pk2_v1006, Gen.pk2_v1007, pairTab, singTab, pWord,
      split_pair, pack_eq, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod,
      Nat.reduceSub,
      h1, h2, swTab, List.getD_cons_zero, List.getD_cons_succ]

/-- **The words of the store, from the shifted scores**: word `c` of the pack that follows the
exponent window run on the registers `W`. -/
theorem p_words {W : Nat → Value} {X : Nat → EReal} (hx : ∀ r ∈ xRegs, Ev (W r) (X r))
    (hy : ∀ r, 1271 ≤ r → r < 1287 → W r = .float .f32 (pw2 (X (swTab (r - 1271)))))
    {q q' : Bool}
    (hq : W 179 = .pred q) (hq' : W 180 = .pred q') :
    ∀ c < 32, vP2 (vP1 (runE2.V' W)) (1677 + c) = pWord X (1677 + c - 1677) := by
  have e2 : ∀ x ∈ runE2.outs, (1994 ≤ x → x < 2018 → runE2.V' W x = pairTab X (x - 1994)) ∧
      (508 ≤ x → x < 524 → runE2.V' W x = singTab X (x - 508)) := fun x hx' =>
    V'_out runE2 runE2_ok (P := fun r v => (1994 ≤ r → r < 2018 → v = pairTab X (r - 1994)) ∧
      (508 ≤ r → r < 524 → v = singTab X (r - 508))) (W := W)
      (fun p hp => let h := e2_regs hx hy hq hq' p hp; ⟨h.1, h.2.1⟩) hx'
  have m1 : ∀ x, 1994 ≤ x → x < 2018 → x ∈ runE2.outs := by decide +kernel
  have m2 : ∀ x, 508 ≤ x → x < 524 → x ∈ runE2.outs := by decide +kernel
  have h1 : ∀ r, 1994 ≤ r → r < 2018 → runE2.V' W r = pairTab X (r - 1994) := fun r a b =>
    (e2 r (m1 r a b)).1 a b
  have n2 : ∀ x, 508 ≤ x → x < 524 → x ∉ runK1.outs := by decide +kernel
  have n1 : ∀ x, 1994 ≤ x → x < 2018 → x ∉ runK1.outs := by decide +kernel
  have h2 : ∀ r, 508 ≤ r → r < 524 → vP1 (runE2.V' W) r = singTab X (r - 508) := fun r a b => by
    rw [vP1, V'_notin runK1 runK1_ok _ (n2 r a b)]
    exact (e2 r (m2 r a b)).2 a b
  have p1 := pk_words (W := runE2.V' W) h1 (fun r a b => by
    rw [← h2 r a b, vP1, V'_notin runK1 runK1_ok _ (n2 r a b)])
  have p2 := (pk_words (W := vP1 (runE2.V' W)) (fun r a b => by
    rw [vP1, V'_notin runK1 runK1_ok _ (n1 r a b)]; exact h1 r a b) h2).2
  intro c hc
  have hr : 1677 + c ∈ kTm := by
    have : ∀ c < 32, 1677 + c ∈ kTm := by decide +kernel
    exact this c hc
  rcases List.mem_append.mp hr with k1 | k2
  · have hn : 1677 + c ∉ runK2.outs := by
      have : ∀ x ∈ runK1.outs, x ∉ runK2.outs := by decide +kernel
      exact this _ k1
    rw [vP2, V'_notin runK2 runK2_ok _ hn]
    exact V'_out runK1 runK1_ok (P := fun r v => v = pWord X (r - 1677)) p1.1 k1
  · exact V'_out runK2 runK2_ok (P := fun r v => v = pWord X (r - 1677)) p2 k2

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpVal6 -/

section

public section

/-! # The exponent window on exact inputs

From the exact values of the masked scores `xs`, the scale `sc` and the shift `c` (`Ev` of the
registers the window reads), the registers after the window are exact: word `c'` of the
probability store is `pWord X c'` and the row sum (register 1529) is the sum of `pw2 (X r)`, where
`X r = xs (srcTab ((r - 1288) / 2)) * sc + c` is the shifted score of register `r`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

set_option maxRecDepth 100000
noncomputable section

/-- **What the exponent window reads, exactly**. -/
structure ExpInX (V : Nat → Value) (xs : Nat → EReal) (sc c : ℝ) : Prop where
  hs : ∀ r ∈ scoreRegs, Ev (V r) (xs r)
  h498 : Ev (V 498) sc
  pos : 0 < sc
  hc : Ev (Gen.ex1_v1848 V) c
  q179 : ∃ q, V 179 = .pred q
  q180 : ∃ q, V 180 = .pred q

/-- The shifted score of register `r`. -/
@[expose]
def shifted (xs : Nat → EReal) (sc c : ℝ) (r : Nat) : EReal := xs (srcTab ((r - 1288) / 2)) * sc + c

theorem swY_ev {v : Value} {x : EReal} (h : Ev v x) : swY v = .float .f32 (pw2 x) := by
  simp only [swY, h.read, pw2, Real.rpow_eq_pow]

theorem swTab_eq : ∀ i < 16, swX (swPc i) = swTab i := by decide +kernel

theorem vE1_ev {V : Nat → Value} {xs : Nat → EReal} {sc c : ℝ} (h : ExpInX V xs sc c) :
    ∀ r ∈ xRegs, Ev (vE1 V r) (shifted xs sc c r) :=
  fun _ hr => V'_out runE1 runE1_ok (P := fun r v => Ev v (shifted xs sc c r))
    (e1_ev h.hs h.h498 h.pos h.hc) hr

theorem vE2_ev {V : Nat → Value} {xs : Nat → EReal} {sc c : ℝ} (h : ExpInX V xs sc c) :
    (∀ r ∈ xRegs, Ev (vE2 V r) (shifted xs sc c r)) ∧
    (∀ r, 1271 ≤ r → r < 1287 → vE2 V r = .float .f32 (pw2 (shifted xs sc c (swTab (r - 1271))))) ∧
    (∃ q, vE2 V 179 = .pred q) ∧ ∃ q, vE2 V 180 = .pred q := by
  obtain ⟨-, -, -, -, k4, k5⟩ := kE_ok
  refine ⟨fun r hr => ?_, fun r h1 h2 => ?_, ?_, ?_⟩
  · have hn := List.all_eq_true.mp k4 r hr
    rw [vE2, swVs_other fun j hj => by simpa using List.all_eq_true.mp hn j (by simpa using hj)]
    exact vE1_ev h r hr
  · obtain ⟨i, hi, rfl⟩ : ∃ i, i < 16 ∧ r = 1271 + i := ⟨r - 1271, by omega, by omega⟩
    have e : swR (swPc i) = 1271 + i := by
      simpa using List.all_eq_true.mp k5 i (by simpa using hi)
    have hx : swTab i ∈ xRegs := by
      have : ∀ i < 16, swTab i ∈ xRegs := by decide +kernel
      exact this i hi
    have hxe := vE1_ev h (swTab i) hx
    have o := swVs_out (V := vE1 V) hi (le_refl 16)
    rw [e, swTab_eq i hi, swY_ev hxe] at o
    rw [vE2, o, Nat.add_sub_cancel_left]
  · have n : (179 : Nat) ∉ runE1.outs := by decide +kernel
    have s : ∀ j < 16, (179 : Nat) ≠ swR (swPc j) := by decide +kernel
    rw [vE2, swVs_other s, vE1, V'_notin runE1 runE1_ok V n]
    exact h.q179
  · have n : (180 : Nat) ∉ runE1.outs := by decide +kernel
    have s : ∀ j < 16, (180 : Nat) ≠ swR (swPc j) := by decide +kernel
    rw [vE2, swVs_other s, vE1, V'_notin runE1 runE1_ok V n]
    exact h.q180

/-- **The window's words, exactly**: word `c'` of the probability store and the row sum. -/
theorem exp_exact {V : Nat → Value} {xs : Nat → EReal} {sc c : ℝ} (h : ExpInX V xs sc c) :
    (∀ c' < 32, vP2 (vP1 (vE3 V)) (1677 + c') = pWord (shifted xs sc c) c') ∧
      vE3 V 1529 = .float .f32 ((xRegs.map fun r => pw2 (shifted xs sc c r)).sum) := by
  obtain ⟨hx, hy, ⟨q, hq⟩, ⟨q', hq'⟩⟩ := vE2_ev h
  refine ⟨fun c' hc => ?_, ?_⟩
  · have := p_words hx hy hq hq' c' hc
    rwa [Nat.add_sub_cancel_left] at this
  · have m : (1529 : Nat) ∈ runE2.outs := by decide +kernel
    exact V'_out runE2 runE2_ok (P := fun r v => 1529 = r → v = .float .f32
      ((xRegs.map fun r => pw2 (shifted xs sc c r)).sum))
      (fun p hp => (e2_regs hx hy hq hq' p hp).2.2) m rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.AlphaExact -/

section

public section

/-! # The rescale factor on exact inputs

With the running maximum `m` and the round's maximum `mx` (exact words) and the positive scale
`sc`, the rescale window's registers are `SoftFold`'s: the maximum used (register 1523) is
`mSafe`, the test `p168` is `Keep a` and the factor (507) is `1` or `pow2 a`, with
`a = alphaLog2 sc m mx`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (mulE okVal setpE subE)
open PTX.V5.Step (mulEReal_coe readEReal_of_valFloat)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode.Proof
open Lib.SoftFold Classical

set_option maxRecDepth 100000
noncomputable section

theorem rd_zero : Rd (.bits 32 0) ((0 : ℝ) : EReal) := by
  have hz := classify_bits (fmt := .f32) (n := 0) (x := .zero false) (by decide) (by decide)
  change readEReal.ofDatum (classify .f32 (.bits 32 (BitVec.ofNat 64 0))) = some (.ok 0)
  change classify .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok (.zero false) at hz
  rw [hz]; rfl

theorem sel_mx_rd {mx : Value} {xE : EReal} (h : Ev mx xE) :
    Rd (if Ref.Vals.predOf
        (.pred (Ref.Vals.okPred (setpE (.ord .eq) false mx (.bits 32 4286578688)))) = true
      then Value.bits 32 0 else mx) ((mSafe xE : ℝ) : EReal) := by
  have hy : readEReal .f32 (.bits 32 4286578688) = some (.ok ⊥) := V5.Core.readEReal_negInf
  rw [Lib.setpE_reads (cmp := .eq) (Or.inl rfl) h.read hy]
  induction xE using EReal.rec with
  | bot => simpa [mSafe, Ref.Vals.okPred, erealCompare, Ref.Vals.predOf] using rd_zero
  | coe r => simpa [mSafe_coe, Ref.Vals.okPred, erealCompare, Ref.Vals.predOf, Rd] using h.read
  | top => exact absurd rfl h.2

theorem mulEReal_real_left {x : EReal} (hx : x ≠ ⊤) {y : ℝ} (hy : 0 < y) :
    mulEReal (y : EReal) x = some (x * y) := by
  induction x using EReal.rec with
  | bot => rw [Proof.mulEReal_coe_bot_pos hy, EReal.bot_mul_coe_of_pos hy]
  | coe r => rw [mulEReal_coe, ← EReal.coe_mul, mul_comm y r]
  | top => exact absurd rfl hx

theorem rd_one : Rd (.bits 32 1065353216) ((1 : ℝ) : EReal) :=
  readEReal_of_valFloat floatWordOne

/-- **The rescale factor, exactly**: with `a = (m - m_safe) * sc`, the test `p168` is `Keep a`, the
maximum used (register 1523) is `m_safe`, and the factor (507) is `1` or `2 ^ a`. -/
theorem alpha_exact {c m mx : Value} {sc : ℝ} {mE xE : EReal} (hc : Ev c sc) (hpos : 0 < sc)
    (hm : Ev m mE) (hmx : Ev mx xE) :
    Rd (Lib.alphaVal c m mx 1523) ((mSafe xE : ℝ) : EReal) ∧
    (Ref.Vals.predOf (Lib.alphaVal c m mx 168) = true ↔ Keep (alphaLog2 sc mE xE)) ∧
    Rd (Lib.alphaVal c m mx 507)
      ((if Keep (alphaLog2 sc mE xE) then 1 else pow2 (alphaLog2 sc mE xE) : ℝ) : EReal) := by
  have hmu := sel_mx_rd hmx
  simp [Lib.alphaVal, Function.update, Lib.alphaIn, Ref.Vals.opndVal]
  generalize (if Ref.Vals.predOf (Value.pred (Ref.Vals.okPred (setpE (FCmp.ord Cmp.eq) false mx
    (Value.bits 32 4286578688#64)))) = true then Value.bits 32 0#64 else mx) = mu at hmu ⊢
  have hS : Ev (okVal (Value.bits 32 0#64) (subE false m mu))
      (mE + (((-(mSafe xE) : ℝ)) : EReal)) :=
    ⟨by rw [Lib.okVal_ok (Lib.subE_reads hm.read hmu (by
        rw [← EReal.coe_neg]; exact addEReal_real hm.2 _))],
      ne_top_add hm.2 _⟩
  have hM : Ev (okVal (Value.bits 32 0#64) (mulE false c (okVal (Value.bits 32 0#64)
      (subE false m mu)))) (alphaLog2 sc mE xE) := by
    have e : alphaLog2 sc mE xE = (mE + (((-(mSafe xE) : ℝ)) : EReal)) * (sc : EReal) := by
      simp only [alphaLog2, sub_eq_add_neg, EReal.coe_neg]
    rw [e]
    refine ⟨?_, ne_top_mul hS.2 hpos⟩
    have hz : mulEReal (sc : EReal) (mE + (((-(mSafe xE) : ℝ)) : EReal)) =
        some ((mE + (((-(mSafe xE) : ℝ)) : EReal)) * (sc : EReal)) :=
      mulEReal_real_left hS.2 hpos
    rw [Lib.okVal_ok (Lib.mulE_reads hc.read hS.read hz)]
  have hP : Ref.Vals.predOf (Value.pred (Ref.Vals.okPred
      (setpE (FCmp.ord Cmp.ge) false (okVal (Value.bits 32 0#64)
      (mulE false c (okVal (Value.bits 32 0#64) (subE false m mu))))
      (Value.bits 32 3238002688#64))))
      = true ↔ Keep (alphaLog2 sc mE xE) := by
    rw [Lib.setpE_reads (cmp := .ge) (Or.inl rfl) hM.read read_m8]
    simp [Ref.Vals.okPred, Ref.Vals.predOf, erealCompare, Keep]
  refine ⟨hmu, hP, ?_⟩
  by_cases hk : Keep (alphaLog2 sc mE xE)
  · simp only [hP.mpr hk, hk, ↓reduceIte]
    exact rd_one
  · simp only [mt hP.mp hk, hk, ↓reduceIte]
    exact (ev_ex2 (fz := true) (d := Value.bits 32 0#64) hM).read

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ScaleEv -/

section

public section

/-! # The scale word of the launch is exactly `scale * log2 e` -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (okVal)
open PTX.V5.Step (erealValue_coe)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode

noncomputable section

/-- **The scale word is the float `scale * log2 e`.** -/
theorem scaleW_eq {Q : Params} {L : Launch} {m : Mem0} (hp : Pre Q L m) :
    scaleW L = .float .f32 (Q.scale * log2eF32) := by
  have h := scaleVal_float (L := L) hp
  simp [scaleW, Lib.scaleWord, Lib.mulE_fin h valFloat_log2e, okVal]

/-- **The scale word reads as `scale * log2 e`.** -/
theorem scaleW_ev {Q : Params} {L : Launch} {m : Mem0} (hp : Pre Q L m) :
    Ev (scaleW L) ((Q.scale * log2eF32 : ℝ) : EReal) := by
  refine ⟨?_, EReal.coe_ne_top _⟩
  rw [scaleW_eq hp, erealValue_coe]
  rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ShiftExact -/

section

public section

/-! # The shift of the exponent window on exact inputs

The first run of the exponent window selects the maximum it subtracts (the running maximum if the
rescale test holds, else the round's `m_safe`) and multiplies it by the negated scale. On exact
inputs the product is `mUse * (-sc)` with `mUse` the maximum of `SoftFold.step`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (mulE okVal)
open PTX.V5.Step (erealValue_coe mulEReal_coe)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode.Proof
open Lib.SoftFold Classical

noncomputable section

/-- A select of two four-byte words is the one the predicate picks. -/
private theorem selp_val (q : Bool) {x y : Value} (hx : x.bytes = 4) (hy : y.bytes = 4)
    (d : Value) : Ref.Vals.okVal d (Gen.selectFloat x y (.pred q)) = if q then x else y := by
  cases q <;> simp [Gen.selectFloat, hx, hy, pure, Except.pure, Ref.Vals.okVal]

theorem ev_bytes {v : Value} {x : EReal} (h : Ev v x) : v.bytes = 4 := by
  rw [h.1]
  induction x using EReal.rec with
  | bot => rw [V5.Step.erealValue_bot]; rfl
  | coe r => rw [erealValue_coe]; rfl
  | top => exact absurd rfl h.2

theorem ev_mul_rr {fz : Bool} {d a b : Value} {x y : ℝ} (ha : Rd a x) (hb : Rd b y) :
    Ev (okVal d (mulE fz a b)) ((x * y : ℝ) : EReal) := by
  refine ⟨?_, EReal.coe_ne_top _⟩
  rw [Lib.okVal_ok (Lib.mulE_reads ha hb (mulEReal_coe x y)), erealValue_coe]

theorem keep_ne_bot {sc : ℝ} (hpos : 0 < sc) {mE : EReal} (xE : EReal)
    (h : Keep (alphaLog2 sc mE xE)) : mE ≠ ⊥ := by
  rintro rfl
  simp only [alphaLog2, EReal.bot_sub, EReal.bot_mul_coe_of_pos hpos] at h
  exact not_keep_bot h

/-- **The shift constant**: the selected maximum times the negated scale. -/
theorem shift_ev {V : Nat → Value} {sc : ℝ} {mE xE : EReal} {b : Bool} (hpos : 0 < sc)
    (hm : Ev (V 1914) mE) (hmu : Rd (V 1523) (mSafe xE : ℝ)) (h1523 : (V 1523).bytes = 4)
    (hp : V 168 = .pred b) (hb : b = true ↔ Keep (alphaLog2 sc mE xE))
    (h499 : Ev (V 499) ((-sc : ℝ) : EReal)) :
    Ev (Gen.ex1_v1848 V) (((if Keep (alphaLog2 sc mE xE) then mE.toReal else mSafe xE) *
      (-sc) : ℝ) : EReal) := by
  have e : Gen.ex1_v1847 V = if b then V 1914 else V 1523 := by
    unfold Gen.ex1_v1847
    rw [hp]
    exact selp_val b (ev_bytes hm) h1523 _
  unfold Gen.ex1_v1848
  rw [e, exponentMul_eq]
  by_cases hk : Keep (alphaLog2 sc mE xE)
  · have hbt : b = true := hb.mpr hk
    obtain ⟨r, hr⟩ : ∃ r : ℝ, mE = r := by
      induction mE using EReal.rec with
      | bot => exact absurd rfl (keep_ne_bot hpos xE hk)
      | coe r => exact ⟨r, rfl⟩
      | top => exact absurd rfl hm.2
    subst hr
    simp only [hbt, hk, ite_true, EReal.toReal_coe]
    exact ev_mul_rr hm.read h499.read
  · have hbf : b = false := by simpa using mt hb.mp hk
    simp only [hbf, hk, Bool.false_eq_true, ite_false]
    exact ev_mul_rr hmu h499.read

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpInXw -/

section

public section

/-! # The exponent window's exact inputs

From the exact maximum of the state (`Ev`), the exact maximum the round used and the exact scale,
the registers the exponent window reads are exact (`ExpInX`): the scores, the scale, the shift
`(if Keep a then m else m_safe) * (-scale)` and the two predicates. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Step (erealValue_coe)
open PTX PTX.Proof PTX.Assumption Lib.SoftFold Classical

set_option maxRecDepth 100000
noncomputable section

theorem ev_ni {v : Value} {x : EReal} (h : Ev v x) : (Kd.s .ni).Has v := by
  obtain ⟨rfl, hx⟩ := h
  induction x using EReal.rec with
  | bot => exact Or.inr (V5.Step.erealValue_bot)
  | coe r =>
    rw [erealValue_coe]
    exact Or.inl ⟨V5.Core.clean_float r, r, V5.Core.readEReal_float r⟩
  | top => exact absurd rfl hx

theorem alpha_168 (c m mx : Value) : ∃ b, Lib.alphaVal c m mx 168 = .pred b := by
  simp [Lib.alphaVal, Function.update, Lib.alphaIn, Ref.Vals.opndVal]

/-- **The exponent window's inputs are exact.** -/
theorem expInX_of {V : Nat → Value} {xs : Nat → EReal} {c m mx : Value} {sc : ℝ}
    {mE xE : EReal} (hc : Ev c sc) (hpos : 0 < sc) (hm : Ev m mE) (hmx : Ev mx xE)
    (hV : ∀ r, (r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523) → V r = Lib.alphaVal c m mx r)
    (h499 : Ev (V 499) ((-sc : ℝ) : EReal)) (hs : ∀ r ∈ scoreRegs, Ev (V r) (xs r))
    (q179 : ∃ q, V 179 = .pred q) (q180 : ∃ q, V 180 = .pred q) :
    ExpInX V xs sc ((if Keep (alphaLog2 sc mE xE) then mE.toReal else mSafe xE) * (-sc)) := by
  obtain ⟨hmu, hp, -⟩ := alpha_exact hc hpos hm hmx
  have e1914 : V 1914 = m := by rw [hV 1914 (by simp), alphaVal_m]
  have e1523 : V 1523 = Lib.alphaVal c m mx 1523 := hV 1523 (by simp)
  obtain ⟨b, hb⟩ := alpha_168 c m mx
  have byt : (V 1523).bytes = 4 := by
    rw [e1523]
    obtain ⟨hcl, -⟩ := alpha_mu (c := c) (m := m) (ev_ni hmx)
    obtain ⟨h4, -⟩ := hcl
    exact h4
  refine ⟨hs, by rw [hV 498 (by simp), alphaVal_c]; exact hc, hpos, ?_, q179, q180⟩
  refine shift_ev hpos (by rw [e1914]; exact hm) (by rw [e1523]; exact hmu) byt
    (b := b) (by rw [hV 168 (by simp), hb]) ?_ h499
  simpa only [hb, Ref.Vals.predOf] using hp

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.MExact -/

section

public section

/-! # The running maximum of the rounds is the fold's

With the words of the rounds exact (`Ev`), the words of the carried maximum (`mAfter`) are the
maxima of `SoftFold.run`: round `j` brings the maxima of the two halves of block `j`, whose
maximum is the block's. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (maxE okVal)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode.Proof
open Lib.SoftFold Classical

set_option maxRecDepth 100000
noncomputable section

theorem ne_top_max {x y : EReal} (hx : x ≠ ⊤) (hy : y ≠ ⊤) : max x y ≠ ⊤ := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem ev_max3 {d a b c : Value} {x y z : EReal} (ha : Ev a x) (hb : Ev b y) (hc : Ev c z) :
    Ev (okVal d (maxE [a, b, c])) (max (max x y) z) := by
  have e : maxE [a, b, c] = pure (erealValue .f32 (max (max x y) z)) := by
    unfold maxE
    simp only [Ref.Vals.idealMax, ha.read, hb.read, hc.read, bindRead]
  rw [e]
  exact ⟨rfl, ne_top_max (ne_top_max ha.2 hb.2) hc.2⟩

theorem mxWord_ev {m a b : Value} {mE aE bE : EReal} (hm : Ev m mE) (ha : Ev a aE)
    (hb : Ev b bE) : Ev (Lib.mxWord m a b) (max (max mE aE) bE) := by
  simp only [Lib.mxWord]
  exact ev_max3 hm ha hb

/-- **The carried maximum after a round**: the maximum or the new one, by the lazy test. -/
theorem mNext_ev {c m mx : Value} {sc : ℝ} {mE xE : EReal} (hc : Ev c sc) (hpos : 0 < sc)
    (hm : Ev m mE) (hmx : Ev mx xE) :
    Ev (Lib.mNext c m mx) (if Keep (alphaLog2 sc mE xE) then mE else xE) := by
  obtain ⟨-, hp, -⟩ := alpha_exact hc hpos hm hmx
  have e : Lib.mNext c m mx =
      if Ref.Vals.predOf (Lib.alphaVal c m mx 168) = true then m else mx := by
    simp only [Lib.mNext, Ref.Vals.opndVal, alphaVal_m, alphaVal_mx]
  rw [e]
  by_cases hk : Keep (alphaLog2 sc mE xE)
  · simp only [hp.mpr hk, hk, ite_true]; exact hm
  · simp only [mt hp.mp hk, hk, ite_false]; exact hmx

/-- One round of the carried maximum is a step of the fold when the words are the halves'. -/
theorem round_ev {c m a b : Value} {sc : ℝ} {st : St} {aE bE : EReal} {blk : List (ℝ × ℝ)}
    (hc : Ev c sc) (hpos : 0 < sc) (hm : Ev m st.m) (ha : Ev a aE) (hb : Ev b bE)
    (hmax : max aE bE = blockMax blk) :
    Ev (Lib.mNext c m (Lib.mxWord m a b)) (step sc blk st).m := by
  have h := mxWord_ev hm ha hb
  rw [max_assoc, hmax] at h
  have := mNext_ev hc hpos hm h
  simpa only [step] using this

/-- **The carried maximum after the rounds is the fold's.** -/
theorem mAfter_ev {c : Value} {sc : ℝ} (hc : Ev c sc) (hpos : 0 < sc) :
    ∀ (ps : List (Value × Value)) (bs : List (List (ℝ × ℝ))),
      List.Forall₂ (fun p blk => ∃ aE bE, Ev p.1 aE ∧ Ev p.2 bE ∧ max aE bE = blockMax blk) ps bs →
      Ev (mAfter c ps) (Lib.SoftFold.run sc bs).m := by
  have key : ∀ (ps : List (Value × Value)) (bs : List (List (ℝ × ℝ))) (m : Value) (st : St),
      Ev m st.m →
      List.Forall₂ (fun p blk => ∃ aE bE, Ev p.1 aE ∧ Ev p.2 bE ∧ max aE bE = blockMax blk) ps bs →
      Ev (ps.foldl (fun m p => Lib.mNext c m (Lib.mxWord m p.1 p.2)) m)
        (bs.foldl (fun st blk => step sc blk st) st).m := by
    intro ps bs m st hm h
    induction h generalizing m st with
    | nil => exact hm
    | cons hp _ ih =>
      obtain ⟨aE, bE, ha, hb, hmax⟩ := hp
      exact ih _ _ (round_ev hc hpos hm ha hb hmax)
  intro ps bs h
  exact key ps bs _ ⟨⊥, 0, 0⟩ ev_bot h

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.LExact -/

section

public section

/-! # The running sum of the rounds is the fold's

The sum a lane carries (register 1915) takes, at pc 950, the fused product of its old value, the
rescale factor and the round's sum (register 1531, the lane's own sum and its partner's, added at
pc 2235). On exact words, the carried maximum and sum after the rounds are `SoftFold.run`'s. A
round's words are `Lib.Rw`: the halves' maxima and the two sums. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (floatE fmaI okVal)
open PTX.V5.Step (addEReal_coe erealValue_coe mulEReal_coe)
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode.Proof
open Lib.SoftFold Classical

set_option maxRecDepth 100000
noncomputable section

theorem lmAfter_fst (c : Value) (rs : List Lib.Rw) :
    (Lib.lmAfter c rs).1 = mAfter c (rs.map fun w => (w.a, w.b)) := by
  have key : ∀ (rs : List Lib.Rw) (p : Value × Value),
      (rs.foldl (Lib.lmNext c) p).1 = (rs.map fun w => (w.a, w.b)).foldl
        (fun m q => Lib.mNext c m (Lib.mxWord m q.1 q.2)) p.1 := by
    intro rs
    induction rs with
    | nil => intro p; rfl
    | cons w rs ih => intro p; exact ih _
  exact key rs _

theorem ev_fma_rr {fz : Bool} {d a b c : Value} {x y z : ℝ} (ha : Rd a x) (hb : Rd b y)
    (hc : Rd c z) : Ev (okVal d (floatE (fmaI .rn fz) [a, b, c])) ((x * y + z : ℝ) : EReal) := by
  have h : (mulEReal (x : EReal) (y : EReal)).bind (addEReal · (z : EReal)) =
      some (((x * y + z : ℝ)) : EReal) := by
    rw [mulEReal_coe, Option.bind_some, addEReal_coe]
  refine ⟨?_, EReal.coe_ne_top _⟩
  rw [Lib.okVal_ok (Lib.fmaE_reads ha hb hc h), erealValue_coe]

/-- The sum of the lane's and its partner's sums, fused with the old sum and the factor. -/
theorem lNext_ev {l f s r : Value} {x y u w : ℝ} (hl : Rd l x) (hf : Rd f y) (hs : Ev s (u : EReal))
    (hr : Ev r (w : EReal)) : Ev (Lib.lNext l f s r) ((x * y + (u + w) : ℝ) : EReal) := by
  have hsum := ev_add (fz := false) (d := b32 0) hs hr
  rw [Lib.lNext, Lib.lStep_flow, Lib.psWord_flow]
  exact ev_fma_rr hl hf hsum.read

theorem lmNext_ev {c : Value} {sc : ℝ} (hc : Ev c sc) (hpos : 0 < sc) {p : Value × Value}
    {st : St} {w : Lib.Rw} {blk : List (ℝ × ℝ)} (hm : Ev p.1 st.m) (hl : Rd p.2 (st.l : EReal))
    (h : Lib.RoundOk sc st w blk) :
    Ev (Lib.lmNext c p w).1 (step sc blk st).m ∧
      Rd (Lib.lmNext c p w).2 ((step sc blk st).l : EReal) := by
  obtain ⟨aE, bE, u, v, ha, hb, hmax, hs, hr, hsum⟩ := h
  refine ⟨round_ev hc hpos hm ha hb hmax, ?_⟩
  have hmx := mxWord_ev hm ha hb
  rw [max_assoc, hmax] at hmx
  obtain ⟨-, hk, hal⟩ := alpha_exact hc hpos hm hmx
  have := (lNext_ev hl hal hs hr).read
  rw [Lib.step_l, ← hsum]
  exact this

/-- **The carried maximum and sum after the rounds are the fold's.** -/
theorem lmAfter_ev {c : Value} {sc : ℝ} (hc : Ev c sc) (hpos : 0 < sc) :
    ∀ (rs : List Lib.Rw) (bs : List (List (ℝ × ℝ))) (p : Value × Value) (st : St),
      Ev p.1 st.m → Rd p.2 (st.l : EReal) →
      (∀ j st', j < rs.length → st' = (bs.take j).foldl (fun s b => step sc b s) st →
        ∀ w blk, rs[j]? = some w → bs[j]? = some blk → Lib.RoundOk sc st' w blk) →
      rs.length = bs.length →
      Ev (rs.foldl (Lib.lmNext c) p).1 (bs.foldl (fun s b => step sc b s) st).m ∧
      Rd (rs.foldl (Lib.lmNext c) p).2 ((bs.foldl (fun s b => step sc b s) st).l : EReal) := by
  intro rs
  induction rs with
  | nil =>
    intro bs p st hm hl _ hlen
    obtain rfl : bs = [] := List.length_eq_zero_iff.mp hlen.symm
    exact ⟨hm, hl⟩
  | cons w rs ih =>
    intro bs p st hm hl h hlen
    obtain ⟨blk, bs, rfl⟩ : ∃ blk bs', bs = blk :: bs' := by
      cases bs with
      | nil => simp at hlen
      | cons b bs => exact ⟨b, bs, rfl⟩
    have h0 := h 0 st (by simp) rfl w blk rfl rfl
    obtain ⟨hm1, hl1⟩ := lmNext_ev hc hpos hm hl h0
    refine ih bs _ _ hm1 hl1 (fun j st' hj he w' blk' hw hb => ?_) (by simpa using hlen)
    exact h (j + 1) st' (by simpa using hj) (by simpa using he) w' blk' hw hb

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end
