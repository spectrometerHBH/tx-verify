-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.InklingRelDecode.Proof.Cert.Shard0
public import Kernels.InklingRelDecode.Proof.Ref.PrologueKit

/-! ## Ref.PrologueV5PreloadCode -/

section

public section

/-! # The code of the prologue's preload blocks and the preload state across sites -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section

variable {Q : Params} {L : Launch} {g : Nat}

/-! ## Event instructions -/

theorem pl_pb_code : ∀ (b : Fin 3) (j : Fin 5),
    kernel.code[Site.pc (.pb b j)]? = some ⟨none, .barSyncN (.imm 0) (.imm 128) true⟩
  | 0, 0 => Cert.Shard0.code_bar_3 | 0, 1 => Cert.Shard0.code_bar_4
  | 0, 2 => Cert.Shard0.code_bar_5 | 0, 3 => Cert.Shard0.code_bar_6
  | 0, 4 => Cert.Shard0.code_bar_7 | 1, 0 => Cert.Shard0.code_bar_8
  | 1, 1 => Cert.Shard0.code_bar_9 | 1, 2 => Cert.Shard0.code_bar_10
  | 1, 3 => Cert.Shard0.code_bar_11 | 1, 4 => Cert.Shard0.code_bar_12
  | 2, 0 => Cert.Shard0.code_bar_13 | 2, 1 => Cert.Shard0.code_bar_14
  | 2, 2 => Cert.Shard0.code_bar_15 | 2, 3 => Cert.Shard0.code_bar_16
  | 2, 4 => Cert.Shard0.code_bar_17

/-- The arrive of block `b` (`@%p177 mbarrier.arrive.expect_tx [mbar], 65536`). -/
@[expose] def plArrIns (b : Fin 3) : Instr :=
  ⟨some (177, false), .mbarArrive (613 + 2 * b.val) 0 (.imm 65536) (.imm 1) false true .cta none⟩

theorem pl_arr_code : ∀ b : Fin 3, kernel.code[Site.pc (.arr b)]? = some (plArrIns b)
  | 0 => Cert.Shard0.code_mbarArrive_0 | 1 => Cert.Shard0.code_mbarArrive_1
  | 2 => Cert.Shard0.code_mbarArrive_2

@[expose] def plLbIns : Fin 3 → Fin 2 → Instr
  | 0, 0 => Decoded.code6[5]'(by decide)
  | 0, 1 => Decoded.code6[28]'(by decide)
  | 1, 0 => Decoded.code7[17]'(by decide)
  | 1, 1 => Decoded.code8[6]'(by decide)
  | 2, 0 => Decoded.code8[27]'(by decide)
  | 2, 1 => Decoded.code9[16]'(by decide)

theorem pl_lb_code : ∀ (b : Fin 3) (h : Fin 2), kernel.code[Site.pc (.lb b h)]? = some (plLbIns b h)
  | 0, 0 => Cert.Shard0.code_load_4 | 0, 1 => Cert.Shard0.code_load_5
  | 1, 0 => Cert.Shard0.code_load_6 | 1, 1 => Cert.Shard0.code_load_7
  | 2, 0 => Cert.Shard0.code_load_8 | 2, 1 => Cert.Shard0.code_load_9

@[expose] def plShflIns : Fin 3 → Instr
  | 0 => Decoded.code6[10]'(by decide) | 1 => Decoded.code7[20]'(by decide)
  | 2 => Decoded.code8[30]'(by decide)

theorem pl_psh_code : ∀ b : Fin 3, kernel.code[Site.pc (.psh b)]? = some (plShflIns b)
  | 0 => Cert.Shard0.code_shfl_1 | 1 => Cert.Shard0.code_shfl_2 | 2 => Cert.Shard0.code_shfl_3

@[expose] def plElIns : Fin 3 → Fin 4 → Instr
  | 0, 0 => Decoded.code6[11]'(by decide)
  | 0, 1 => Decoded.code6[21]'(by decide)
  | 0, 2 => Decoded.code6[31]'(by decide)
  | 0, 3 => Decoded.code7[4]'(by decide)
  | 1, 0 => Decoded.code7[21]'(by decide)
  | 1, 1 => Decoded.code7[31]'(by decide)
  | 1, 2 => Decoded.code8[9]'(by decide)
  | 1, 3 => Decoded.code8[14]'(by decide)
  | 2, 0 => Decoded.code8[31]'(by decide)
  | 2, 1 => Decoded.code9[9]'(by decide)
  | 2, 2 => Decoded.code9[19]'(by decide)
  | 2, 3 => Decoded.code9[24]'(by decide)

theorem pl_pel_code : ∀ (b : Fin 3) (j : Fin 4),
    kernel.code[Site.pc (.pel b j)]? = some (plElIns b j)
  | 0, 0 => Cert.Shard0.code_elect_12 | 0, 1 => Cert.Shard0.code_elect_13
  | 0, 2 => Cert.Shard0.code_elect_14 | 0, 3 => Cert.Shard0.code_elect_15
  | 1, 0 => Cert.Shard0.code_elect_16 | 1, 1 => Cert.Shard0.code_elect_17
  | 1, 2 => Cert.Shard0.code_elect_18 | 1, 3 => Cert.Shard0.code_elect_19
  | 2, 0 => Cert.Shard0.code_elect_20 | 2, 1 => Cert.Shard0.code_elect_21
  | 2, 2 => Cert.Shard0.code_elect_22 | 2, 3 => Cert.Shard0.code_elect_23

@[expose] def plCpIns : Fin 3 → Fin 4 → Instr
  | 0, 0 => Decoded.code6[19]'(by decide)
  | 0, 1 => Decoded.code6[25]'(by decide)
  | 0, 2 => Decoded.code7[2]'(by decide)
  | 0, 3 => Decoded.code7[7]'(by decide)
  | 1, 0 => Decoded.code7[29]'(by decide)
  | 1, 1 => Decoded.code8[3]'(by decide)
  | 1, 2 => Decoded.code8[12]'(by decide)
  | 1, 3 => Decoded.code8[17]'(by decide)
  | 2, 0 => Decoded.code9[7]'(by decide)
  | 2, 1 => Decoded.code9[13]'(by decide)
  | 2, 2 => Decoded.code9[22]'(by decide)
  | 2, 3 => Decoded.code9[27]'(by decide)

theorem pl_ptc_code : ∀ (b : Fin 3) (j : Fin 4),
    kernel.code[Site.pc (.ptc b j)]? = some (plCpIns b j)
  | 0, 0 => Cert.Shard0.code_bulkCopy_0 | 0, 1 => Cert.Shard0.code_bulkCopy_1
  | 0, 2 => Cert.Shard0.code_bulkCopy_2 | 0, 3 => Cert.Shard0.code_bulkCopy_3
  | 1, 0 => Cert.Shard0.code_bulkCopy_4 | 1, 1 => Cert.Shard0.code_bulkCopy_5
  | 1, 2 => Cert.Shard0.code_bulkCopy_6 | 1, 3 => Cert.Shard0.code_bulkCopy_7
  | 2, 0 => Cert.Shard0.code_bulkCopy_8 | 2, 1 => Cert.Shard0.code_bulkCopy_9
  | 2, 2 => Cert.Shard0.code_bulkCopy_10 | 2, 3 => Cert.Shard0.code_bulkCopy_11

/-! ## The preload state across sites -/

/-- The address keys. -/
@[expose] def AKey.all : List AKey :=
  [.bt, .off 0, .off 1, .off 2, .blk 0 0, .blk 0 1, .blk 1 0, .blk 1 1, .blk 2 0, .blk 2 1, .cb 0,
    .cb 1, .cb 2, .bc 0, .bc 1, .bc 2]

theorem AKey.mem_all (k : AKey) : k ∈ AKey.all := by
  cases k with
  | bt => simp [AKey.all]
  | off b => fin_cases b <;> simp [AKey.all]
  | blk b h => fin_cases b <;> fin_cases h <;> simp [AKey.all]
  | cb b => fin_cases b <;> simp [AKey.all]
  | bc b => fin_cases b <;> simp [AKey.all]

theorem AKey.code_inj {k k' : AKey} (h : k.code = k'.code) : k = k' := by
  cases k <;> cases k' <;> simp only [AKey.code, AKey.off.injEq, AKey.blk.injEq,
    AKey.cb.injEq, AKey.bc.injEq, reduceCtorEq] at h ⊢ <;> omega

/-- Whether the key `k` is among `new`. -/
@[expose] def AKey.isIn (k : AKey) (new : List AKey) : Bool := new.any fun k' => k'.code == k.code

theorem AKey.mem_of_isIn {k : AKey} {new : List AKey} (h : k.isIn new = true) : k ∈ new := by
  obtain ⟨k', hk', he⟩ := List.any_eq_true.mp h
  rw [← AKey.code_inj (beq_iff_eq.mp he)]
  exact hk'

/-- The register of an address key, as a number. -/
@[expose] def AKey.regN : AKey → Nat
  | .bt => 1955
  | .off b => [1912, 712, 734].getD b.val 0
  | .blk b h => 2071 + 2 * b.val + h.val
  | .cb b => [682, 718, 740].getD b.val 0
  | .bc b => [693, 714, 736].getD b.val 0

theorem AKey.reg_eq (k : AKey) : k.reg = k.regN := by
  cases k with
  | bt => exact rBtRow
  | off b => exact rOff b
  | blk b h => exact rBlk b h
  | cb b => exact rCb b
  | bc b => exact rBc b

/-- The registers of the address keys a site of pc `p` names, but for the new keys `new`. -/
@[expose] def keepRegs (p : Nat) (new : List AKey) : List Nat :=
  (AKey.all.filter fun k => k.live p && !k.isIn new).map AKey.regN

/-- A step from pc `p` to pc `p'` that writes the keys `new` and keeps the others. -/
@[expose] def stepOk (p p' : Nat) (new : List AKey) : Bool :=
  AKey.all.all fun k => !k.live p' || k.isIn new || k.live p

theorem stepOk_refl (p : Nat) : stepOk p p [] = true := by
  simp [stepOk, AKey.isIn]

/-- The address keys are not named before pc 188. -/
theorem preAddr_early {d : D} {t : TState} (h : Site.pc d.site ≤ 187) : PreAddr Q L g d t := by
  intro k hk
  exfalso
  cases k with
  | bt => simp [AKey.live] at hk; omega
  | off b => fin_cases b <;> simp [AKey.live, offPc] at hk <;> omega
  | blk b h => fin_cases b <;> fin_cases h <;> simp [AKey.live, blkPc] at hk <;> omega
  | cb b => fin_cases b <;> simp [AKey.live, cbLive, cbPc] at hk <;> omega
  | bc b => fin_cases b <;> simp [AKey.live, pshPc] at hk <;> omega

/-- Whether the key's value depends on the broadcast word. -/
@[expose] def AKey.dep : AKey → Bool
  | .cb _ | .bc _ => true
  | _ => false

/-- No key whose value depends on the broadcast word is named at pc `p` but for the new keys. -/
@[expose] def bcFree (p : Nat) (new : List AKey) : Bool :=
  AKey.all.all fun k => !k.dep || !k.live p || k.isIn new

/-- **The address registers across a step**: the keys the step writes have their values, the
others the later site names the earlier one names, with their registers unchanged. -/
theorem preAddr_step {d d' : D} {t t' : TState} (h : PreAddr Q L g d t) (new : List AKey)
    (hm : stepOk (Site.pc d.site) (Site.pc d'.site) new = true)
    (hb : d'.broadcast = d.broadcast ∨ bcFree (Site.pc d'.site) new = true)
    (hk : ∀ r ∈ keepRegs (Site.pc d'.site) new, t'.regs r = t.regs r)
    (hn : ∀ k ∈ new, t'.regs k.regN = some (k.val Q L g d')) : PreAddr Q L g d' t' := by
  intro k hl
  by_cases hc : k.isIn new = true
  · rw [AKey.reg_eq]; exact hn k (AKey.mem_of_isIn hc)
  · have hc' : k.isIn new = false := by simpa using hc
    have hlive : k.live (Site.pc d.site) = true := by
      have := List.all_eq_true.mp hm k (AKey.mem_all k)
      simpa [hl, hc'] using this
    have hr : k.regN ∈ keepRegs (Site.pc d'.site) new :=
      List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨AKey.mem_all k, by simp [hl, hc']⟩, rfl⟩
    have hk' := hk _ hr
    rw [← AKey.reg_eq] at hk'
    rw [hk', h k hlive]
    have hdep : k.dep = true → d'.broadcast = d.broadcast := fun hd => by
      rcases hb with hb | hb
      · exact hb
      · have := List.all_eq_true.mp hb k (AKey.mem_all k)
        simp [hd, hl, hc'] at this
    cases k with
    | cb b => simp only [AKey.val, copyBaseN, hdep rfl]
    | bc b => simp only [AKey.val, hdep rfl]
    | _ => rfl

/-- The registers of `Pre5`. -/
@[expose] def preRegs : List Nat :=
  [478, 479, 480, 610, 481, 482, 483, 484, 485, 636, 486, 487, 488, 490, 40, 81, 82, 83, 84,
    666, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 492, 493, 1912, 177, 489,
    1951, 1952, 1953, 1954, 59, 1955, 712, 734, 2071, 2072, 2073, 2074, 2075, 2076, 682, 718, 740,
    693, 714, 736]

theorem keepRegs_sub (p : Nat) (r : Nat) (hr : r ∈ keepRegs p []) : r ∈ preRegs := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr
  cases k with
  | bt => decide +kernel
  | off b => fin_cases b <;> decide +kernel
  | blk b h => fin_cases b <;> fin_cases h <;> decide +kernel
  | cb b => fin_cases b <;> decide +kernel
  | bc b => fin_cases b <;> decide +kernel

/-- The preload state carries over when its registers are unchanged. -/
theorem pre5_keep {s s' : Site} {a b c : Value} {e e' : Bool} {f f' : Value} {t t' : TState}
    (h : Pre5 Q L g ⟨s, a, b, c, e, f⟩ t) (hl : lowSet s' = true → lowSet s = true)
    (hm : stepOk (Site.pc s) (Site.pc s') [] = true) (hb : f' = f ∨ bcFree (Site.pc s') [] = true)
    (hk : ∀ r ∈ preRegs, t'.regs r = t.regs r) : Pre5 Q L g ⟨s', a, b, c, e', f'⟩ t' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have k : ∀ l : List Nat, (∀ r ∈ l, r ∈ preRegs) → ∀ r ∈ l, t'.regs r = t.regs r :=
    fun l hl r hr => hk r (hl r hr)
  exact ⟨coords_keep h1 (k _ (by decide)), request_keep h2 (k _ (by decide)),
    mbars_keep h3 (k _ (by decide)), preload_keep h4 (k _ (by decide)),
    fun hs => low64_keep (h5 (hl hs)) (k _ (by decide)),
    preAddr_step (d' := ⟨s', a, b, c, e', f'⟩) h6 [] hm hb
      (fun r hr => hk r (keepRegs_sub _ r hr)) (by simp)⟩

/-- The preload state with new address registers, when its other registers are unchanged. -/
theorem pre5_upd {s s' : Site} {a b c : Value} {e e' : Bool} {f f' : Value} {t t' : TState}
    (h : Pre5 Q L g ⟨s, a, b, c, e, f⟩ t) (hl : lowSet s' = true → lowSet s = true)
    (new : List AKey) (hm : stepOk (Site.pc s) (Site.pc s') new = true)
    (hb : f' = f ∨ bcFree (Site.pc s') new = true)
    (hk : ∀ r ∈ preRegs.take 42 ++ keepRegs (Site.pc s') new, t'.regs r = t.regs r)
    (hn : ∀ k ∈ new, t'.regs k.regN = some (k.val Q L g ⟨s', a, b, c, e', f'⟩)) :
    Pre5 Q L g ⟨s', a, b, c, e', f'⟩ t' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have k : ∀ l : List Nat, (∀ r ∈ l, r ∈ preRegs.take 42) → ∀ r ∈ l,
      t'.regs r = t.regs r :=
    fun l hl r hr => hk r (List.mem_append_left _ (hl r hr))
  exact ⟨coords_keep h1 (k _ (by decide)), request_keep h2 (k _ (by decide)),
    mbars_keep h3 (k _ (by decide)), preload_keep h4 (k _ (by decide)),
    fun hs => low64_keep (h5 (hl hs)) (k _ (by decide)),
    preAddr_step (d' := ⟨s', a, b, c, e', f'⟩) h6 new hm hb
      (fun r hr => hk r (List.mem_append_right _ hr)) hn⟩

/-- The preload state gains `tid % 128 < 64` and new address registers when its other registers
are unchanged. -/
theorem pre5_low {s s' : Site} {a b c : Value} {e e' : Bool} {f f' : Value} {t t' : TState}
    (h : Pre5 Q L g ⟨s, a, b, c, e, f⟩ t) (hlow : Low64 L g t')
    (new : List AKey) (hm : stepOk (Site.pc s) (Site.pc s') new = true)
    (hb : f' = f ∨ bcFree (Site.pc s') new = true)
    (hk : ∀ r ∈ preRegs.take 41 ++ keepRegs (Site.pc s') new, t'.regs r = t.regs r)
    (hn : ∀ k ∈ new, t'.regs k.regN = some (k.val Q L g ⟨s', a, b, c, e', f'⟩)) :
    Pre5 Q L g ⟨s', a, b, c, e', f'⟩ t' := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := h
  have k : ∀ l : List Nat, (∀ r ∈ l, r ∈ preRegs.take 41) → ∀ r ∈ l,
      t'.regs r = t.regs r := fun l hl r hr => hk r (List.mem_append_left _ (hl r hr))
  exact ⟨coords_keep h1 (k _ (by decide)), request_keep h2 (k _ (by decide)),
    mbars_keep h3 (k _ (by decide)), preload_keep h4 (k _ (by decide)), fun _ => hlow,
    preAddr_step (d' := ⟨s', a, b, c, e', f'⟩) h6 new hm hb
      (fun r hr => hk r (List.mem_append_right _ hr)) hn⟩

/-- A live address key of a preload state. -/
theorem pre5_key {s : Site} {a b c : Value} {e : Bool} {f : Value} {t : TState}
    (h : Pre5 Q L g ⟨s, a, b, c, e, f⟩ t) (k : AKey) (hl : k.live (Site.pc s) = true) :
    t.regs k.regN = some (k.val Q L g ⟨s, a, b, c, e, f⟩) := by
  rw [← AKey.reg_eq]; exact h.2.2.2.2.2 k hl

theorem pre5_regs {s : Site} {a b c : Value} {e : Bool} {f : Value} {t : TState}
    (h : Pre5 Q L g ⟨s, a, b, c, e, f⟩ t) :
    Preload Q L g ⟨s, a, b, c, e, f⟩ t := h.2.2.2.1

/-- The preload count is a 32-bit word. -/
theorem preN_lt (Q : Params) (L : Launch) (g : Nat) (d : D) : preN Q L g d < 2 ^ 32 := by
  simp only [preN, preload, min32]
  split <;> exact (by simp only [r32, truncBits, BitVec.toNat_ofNat]; omega)

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

end

end
