-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Common.Staged.ValueMachine
public import Kernels.InklingRelDecode.Proof.Softmax.Data.W1Bias
public import Kernels.InklingRelDecode.Proof.Softmax.EpilogueChain
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard3

/-! ## Softmax.Data.W1Preds -/

section

public section

/-! # The predicates and the bit words the first window's exact path needs

The two predicates of the lane's half (registers 1 and 2) are predicates for every thread of the
CTA (they read the thread index only), and the entry's register 484 is a 32-bit word. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (lookupD)
open PTX.V5.Core (b32)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

@[expose] def isPredB : Value → Bool
  | .pred _ => true
  | _ => false

theorem pred_ctl : ∀ t < 256, isPredB (Gen.en_v591 (fun r => if r = 462 then b32 t else b32 0)) =
    true ∧ isPredB (Gen.en_v592 (fun r => if r = 462 then b32 t else b32 0)) = true := by
  decide +kernel

theorem isPredB_pred {v : Value} (h : isPredB v = true) : ∃ q, v = .pred q := by
  cases v <;> simp [isPredB] at h
  exact ⟨_, rfl⟩

theorem derV_12 (ht : g % L.block < 256) :
    (∃ q, derV e L g 1 = .pred q) ∧ ∃ q, derV e L g 2 = .pred q := by
  have h1 : derV e L g 1 = Gen.en_v591 (lookupD (G0 e L g)) := by
    simp [derV, G6, G5, G4, G3, G2, G1, lookupD, Gen.io_facts3, Gen.ie_facts1, Gen.ng_facts1,
      Gen.e8_facts1, Gen.dv_facts1, Gen.en_facts1, List.lookup]
  have h2 : derV e L g 2 = Gen.en_v592 (lookupD (G0 e L g)) := by
    simp [derV, G6, G5, G4, G3, G2, G1, lookupD, Gen.io_facts3, Gen.ie_facts1, Gen.ng_facts1,
      Gen.e8_facts1, Gen.dv_facts1, Gen.en_facts1, List.lookup]
  have h462 : lookupD (G0 e L g) 462 = b32 (g % L.block) := by simp [G0, lookupD]
  have c1 : Gen.en_v591 (lookupD (G0 e L g)) =
      Gen.en_v591 (fun r => if r = 462 then b32 (g % L.block) else b32 0) := by
    simp only [Gen.en_v591, Gen.en_v590, Gen.en_v589, h462, ↓reduceIte]
  have c2 : Gen.en_v592 (lookupD (G0 e L g)) =
      Gen.en_v592 (fun r => if r = 462 then b32 (g % L.block) else b32 0) := by
    simp only [Gen.en_v592, Gen.en_v588, Gen.en_v587, h462, ↓reduceIte]
  obtain ⟨p1, p2⟩ := pred_ctl _ ht
  rw [h1, h2, c1, c2]
  exact ⟨isPredB_pred p1, isPredB_pred p2⟩

theorem w1V_12 {d : D} (hs : d.c.site = .waitLd) :
    w1V e L g d 1 = derV e L g 1 ∧ w1V e L g d 2 = derV e L g 2 := by
  have go : ∀ r, r ∈ kW1 → r ∈ keysC → r ∉ waitControlRegs →
      r ≠ 498 → r ≠ 1914 → r ≠ 482 → r ≠ 484 → r ≠ 483 → r ≠ 199 →
      w1V e L g d r = derV e L g r := by
    intro r hr h' h hr1 hr2 hr3 hr4 hr5 hr6
    rw [w1V_eq hs hr]
    unfold lookupD baseF
    simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
    simp [dF, dFS, startF, pF, wF, wFS, hs, inRound, derF, lookup_factsFrom, h, h']
    simp only [List.lookup, beq_false_of_ne hr1, beq_false_of_ne hr2, beq_false_of_ne hr3,
      beq_false_of_ne hr4, beq_false_of_ne hr5, beq_false_of_ne hr6, Option.getD_none]
  exact ⟨go 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide),
    go 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)⟩

theorem w1V_484 {d : D} (hs : d.c.site = .waitLd) :
    ∃ w x, w1V e L g d 484 = .bits w x := by
  rw [w1V_eq hs (by decide +kernel)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : 484 ∉ waitControlRegs := by decide +kernel
  simp [dF, dFS, startF, hs, inRound, h, List.lookup]

/-! ## Branch conditions

Register 96 tests the key block against the first relative-bias block. Register 97 tests
whether the block ends before the words past the first token. -/

theorem w1V_483 {d : D} (hs : d.c.site = .waitLd) : w1V e L g d 483 = b32 e.nbias := by
  rw [w1V_eq hs (by decide +kernel)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : 483 ∈ waitControlRegs := by decide +kernel
  simp [h]
  simp [valueOf, scalarValue]

theorem w1V_1913 {d : D} (hs : d.c.site = .waitLd) :
    w1V e L g d 1913 = u32 (e.split + d.c.i * e.splits) := by
  rw [w1V_eq hs (by decide +kernel)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : 1913 ∈ waitControlRegs := by decide +kernel
  simp [h]
  simp [valueOf, scalarValue]

theorem w1V_482 {d : D} (hs : d.c.site = .waitLd) : w1V e L g d 482 = e.prior := by
  rw [w1V_eq hs (by decide +kernel)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : 482 ∉ waitControlRegs := by decide +kernel
  simp [dF, dFS, startF, hs, inRound, h, List.lookup]

theorem vP_96 (V : Nat → Value) : vP V 96 = Gen.w1p_v1299 V := by
  refine V'_out runP runP_ok (P := fun r v => r = 96 → v = Gen.w1p_v1299 V)
    (fun p hp => ?_) (show 96 ∈ runP.outs by decide +kernel) rfl
  change p ∈ Gen.w1p_facts1 V at hp
  simp only [Gen.w1p_facts1, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals first | (intro h; dsimp only at h; omega) | (intro _; rfl)

theorem vA_97 (V : Nat → Value) : vA V 97 = Gen.w1a_v1464 (vP V) := by
  refine V'_out runA runA_ok (P := fun r v => r = 97 → v = Gen.w1a_v1464 (vP V))
    (fun p hp => ?_) (show 97 ∈ runA.outs by decide +kernel) rfl
  change p ∈ Gen.w1a_facts6 (vP V) at hp
  simp only [Gen.w1a_facts6, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals first | (intro h; dsimp only at h; omega) | (intro _; rfl)

theorem pick96_iff {d : D} (hs : d.c.site = .waitLd)
    (hn : (e.split + d.c.i * e.splits : ℤ) < 2 ^ 31) (hb : (e.nbias : ℤ) < 2 ^ 31) :
    pick96 (w1V e L g d) = decide (((e.split + d.c.i * e.splits : Nat) : ℤ) < e.nbias) := by
  have n1 : e.split + d.c.i * e.splits < 2 ^ 32 := by omega
  unfold pick96
  rw [vP_96]
  have hN := w1V_1913 (e := e) (L := L) (g := g) hs
  have hB := w1V_483 (e := e) (L := L) (g := g) hs
  unfold u32 at hN hB
  rw [Nat.mod_eq_of_lt n1, b32_iw n1] at hN
  rw [b32_iw (by omega : e.nbias < 2 ^ 32)] at hB
  rw [Gen.w1p_bias_word _ _ _ hN hB]
  simp only [predBool, compare, trunc_idem]
  rw [toSigned_w (by omega) (by omega), toSigned_w (by omega) (by omega)]

/-- **Register 97**: the block lies entirely before the words past the first token. -/
theorem pick97_iff {d : D} (hs : d.c.site = .waitLd) {P0 : ℤ} (hp : e.prior = w32 P0)
    (hb : (e.split + d.c.i * e.splits) * 128 + 127 < 2 ^ 31) (h0 : 0 ≤ P0) (h1 : P0 < 2 ^ 31) :
    pick97 (w1V e L g d) =
      decide ((((e.split + d.c.i * e.splits) * 128 : Nat) : ℤ) + 127 ≤ P0) := by
  have n1 : (e.split + d.c.i * e.splits) * 128 < 2 ^ 32 := by omega
  unfold pick97
  rw [vA_97]
  unfold Gen.w1a_v1464 Gen.w1a_v1463
  have p1912 : vP (w1V e L g d) 1912 = w1V e L g d 1912 :=
    V'_notin runP runP_ok _ (by decide +kernel)
  have p482 : vP (w1V e L g d) 482 = w1V e L g d 482 :=
    V'_notin runP runP_ok _ (by decide +kernel)
  rw [p1912, p482, w1V_1912 hs, w1V_482 hs, hp]
  unfold u32
  rw [Nat.mod_eq_of_lt n1, b32_iw n1]
  have addTail (x : ℤ) :
      Gen.valOrZero (Gen.addColumns (w32 x) (Gen.immWord 127)) = w32 (x + 127) :=
    add_imm_w 127 x
  have compareTail (x y : ℤ) :
      Gen.valOrZero (Gen.compareWords .le .s (w32 x) (w32 y)) =
        .pred (compare .le .s 32 (truncBits 32 (BitVec.ofInt 64 x))
          (truncBits 32 (BitVec.ofInt 64 y))) := by
    simp [Gen.valOrZero, Gen.compareWords, Gen.word32, w32, trunc_idem, Ref.Vals.okVal,
      bind, Except.bind, pure, Except.pure]
  rw [addTail, compareTail]
  simp only [predBool, compare]
  rw [toSigned_w (by omega) (by omega), toSigned_w (by omega) (by omega)]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Snap -/

section

/-! # The first window's result from its native snapshot

At the shuffle of pc 1838 the native value machine records the wait of the score load (pc 1298)
the window ran from (`W1At`). The registers the window reads (`kW1`) hold, at the wait, the
canonical values `w1V` (`w1_inputs`); the window (`w1_fin`) and the uniqueness of the stop then
give the sent word, register 1520, as `vFin (w1V ..) 1520` (`w1_snap`). Register 1912 (the
round's key column) is read from the native facts (`softValAt0_1912`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (At Holds)
open RegisterFacts (factsFrom holds_mem holds_of_pointwise lookupD mem_factsFrom)
open PTX.V5.Core (b32)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

private theorem w1V_ctl {d : D} (hs : d.c.site = .waitLd) {r : Nat} (hr : r ∈ kW1)
    (hc : r ∈ waitControlRegs) : w1V e L g d r = valueOf e L g d.c r := by
  rw [w1V_eq hs hr]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  simp [hc]

theorem w1V_484' {d : D} (hs : d.c.site = .waitLd) :
    w1V e L g d 484 = .bits 32 (pastDiv (Lib.word e.prior)) := by
  rw [w1V_eq hs (by decide +kernel)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : 484 ∉ waitControlRegs := by decide +kernel
  simp [dF, dFS, startF, hs, inRound, h, List.lookup]

private theorem keysC_12 : 1 ∈ keysC ∧ 2 ∈ keysC ∧ 1960 ∈ keysC := by decide +kernel

private theorem keysC_cst : ∀ r, 1961 ≤ r → r < 1993 → r ∈ keysC := by decide +kernel

/-- **The registers the first window reads** hold their canonical values at a native state of the
wait of the score load, given the round's key column (register 1912). -/
theorem w1_inputs {d : D} {s : TState} (hs : d.c.site = .waitLd)
    (hat : SoftValAt0 e L g d s)
    (h1912 : s.regs 1912 = some (u32 ((e.split + d.c.i * e.splits) * 128))) :
    Holds s.regs (factsFrom kW1 (w1V e L g d)) := by
  have hEV := softValAt0_entryValues hat
  obtain ⟨R0, hin, -, ⟨hA, -⟩, hP, -, hW, hDer, -⟩ := hat
  have hDS : Holds s.regs (factsFrom keysC (derV e L g)) := by
    refine loopSnap_holds ?_
    simpa [Ref.SoftmaxVals.DerAt, hs] using hDer
  have hC := hA.2.2.2.2.2.1
  simp only [Ref.Softmax.Ctl, hs] at hC
  obtain ⟨⟨-, -, -, hCol⟩, ⟨-, -, -, hN, -, -⟩, -, -⟩ := hC
  have hFr := hA.2.2.2.2.1
  refine holds_of_pointwise fun r hr => ?_
  have hr' := hr
  simp only [kW1, List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil,
    or_false] at hr'
  rcases hr' with ((((h | h | h | h | h | h | h) | ⟨h1, h2⟩) | h | h) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · subst h
    rw [(w1V_12 hs).1]
    exact holds_mem hDS (mem_factsFrom keysC_12.1)
  · subst h
    rw [(w1V_12 hs).2]
    exact holds_mem hDS (mem_factsFrom keysC_12.2.1)
  · subst h
    rw [w1V_482 hs]
    exact hEV.prior
  · subst h
    rw [w1V_ctl hs hr (by decide +kernel)]
    have h0 := hFr 483 (Ref.Softmax.input_fresh (by simp))
    have h1 : R0 483 = some (b32 e.nbias) := by
      rw [show (483 : Nat) = Ref.Softmax.rNbias by kernel_rfl]
      exact hin.1.nbias
    rw [h0, h1]
    simp [valueOf, scalarValue]
  · subst h
    rw [w1V_484' hs]
    exact hEV.quotient
  · subst h
    rw [w1V_1912 hs]
    exact h1912
  · subst h
    rw [w1V_ctl hs hr (by decide +kernel)]
    have h1 : s.regs 1913 = some (Ref.Softmax.u32 (Ref.Softmax.block e d.c.i)) := by
      rw [show (1913 : Nat) = Ref.Softmax.rN by kernel_rfl]
      exact hN
    rw [h1]
    simp [valueOf, scalarValue, Ref.Softmax.block, Ref.Softmax.u32, u32]
  · rw [w1V, lookupD_mem (base_once (canon d) (by simp; omega)) (pack_mem (canon d) h1 h2)]
    refine hW (r, _) ?_
    have hw : wF d = packF d.v.cur ++ wordF nxtReg d.v.ld 64 := by
      simp only [wF, wFS, hs]
      rfl
    rw [hw]
    refine List.mem_append_left _ ?_
    have : r = 1916 + (r - 1916) := by omega
    simp only [packF, List.mem_map, List.mem_range]
    exact ⟨r - 1916, by omega, by rw [← this]; rfl⟩
  · subst h
    rw [w1V_1956 hs]
    rw [show (1956 : Nat) = Ref.Softmax.rCol by kernel_rfl]
    exact hCol
  · subst h
    rw [w1V, lookupD_mem (base_once (canon d) (by simp)) (step_mem (canon d))]
    exact holds_mem hDS (mem_factsFrom keysC_12.2.2)
  · rw [w1V_cst hs h1 h2]
    exact holds_mem hDS (mem_factsFrom (keysC_cst r h1 h2))
  · rw [w1V, lookupD_mem (base_once (canon d) (by simp; omega)) (score_mem (canon d) h1 h2)]
    have := hP hs (r - 2447) (by omega)
    rwa [show 2447 + (r - 2447) = r by omega] at this

private theorem kXin_fin : ∀ r ∈ kXin, r ∈ kFin := by decide +kernel

/-- **The first window's result** from its native snapshot: the registers `kXin` of the stop are
the window's result on the canonical values. -/
public theorem w1_snapK {d : D} {t : TState} (h5 : d.c.site = .shfl5) (hW : W1At e L g d t)
    (hst : V5.Core.Stops kernel Assumptions.all L g t)
    (hnub : ∀ f, out kernel Assumptions.all L g t ≠ .ev (.ub f)) :
    ∀ r ∈ kXin, t.regs r = some (vFin (w1V e L g d) r) := by
  obtain ⟨d0, s, ev, u, ins, hs0, hat, hc, hf, hn, hr⟩ := hW h5
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1298))
  have hu : u = PTX.next s := Softmax.Export.fires_tcWaitLd_next hf
  subst hu
  have hV : w1V e L g d = w1V e L g d0 := by
    obtain ⟨c', hnc, rfl⟩ := succ_inv hn
    simp only [Control.next, hs0, Option.some.injEq] at hnc
    subst hnc
    simp [w1V, canon, m0, record, hs0]
  have hin := w1_inputs hs0 hat (softValAt0_1912 hs0 hat)
  obtain ⟨-, -, -, ⟨⟨hpc, hsub, hacc, hft, -⟩, -⟩, -⟩ := hat
  have hAt : At (PTX.next s) 1299 (factsFrom kW1 (w1V e L g d0)) := by
    refine ⟨?_, by simp [PTX.next, hsub], by simp [PTX.next, hacc], by simp [PTX.next, hft], ?_⟩
    · simp only [PTX.next, hpc, hs0]
      rfl
    · exact hin
  rw [hV]
  rcases w1_fin (L := L) (g := g) (w1V e L g d0) _ hAt with ⟨u', hr', hu'⟩ | hd
  · have hst' : V5.Core.Stops kernel Assumptions.all L g u' :=
      ⟨_, V5.Core.out_event hu'.2.2.2.1 (hu'.1.symm ▸ (code_at% 1838)) rfl rfl⟩
    obtain rfl := V5.Core.stop_unique hr hr' hst hst'
    exact fun r hr => holds_mem hu'.2.2.2.2 (mem_factsFrom (kXin_fin r hr))
  · obtain ⟨f, hf'⟩ := V5.Core.Machine.Dead.all hd hr hst
    exact (hnub f hf').elim

/-- **The word a lane sends at pc 1838** from the native snapshot of the first window. -/
public theorem w1_snap {d : D} {t : TState} (h5 : d.c.site = .shfl5) (hW : W1At e L g d t)
    (hst : V5.Core.Stops kernel Assumptions.all L g t)
    (hnub : ∀ f, out kernel Assumptions.all L g t ≠ .ev (.ub f)) :
    t.regs 1520 = some (vFin (w1V e L g d) 1520) :=
  w1_snapK h5 hW hst hnub 1520 (by unfold kXin; exact List.Mem.head _)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
