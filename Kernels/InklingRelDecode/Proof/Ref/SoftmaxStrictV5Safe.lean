-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5SafeA
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Typed
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsAdr

/-! ## Ref.SoftmaxStrictV5Safe -/

section

public section

/-! # No site of the native softmax is undefined behaviour (pure V5)

`safe_site`: at a concrete state of the native softmax control machine (`Ref.Softmax.AtD`) that
holds the typed invariant `Inv`, the event template of every site but the hand-off to the
epilogue is not undefined behaviour.

What the template reads comes from:
* the control registers of `AtD`: the `s_ready` poll's address and phase (`RoundRegs`), the
  `o_done` phase, and the Tensor Memory addresses over a zero base word (`Late`), whose lane
  quarter the broadcast word of the carry names (`Names`, at the four Tensor Memory sites);
* the frame of `AtD`: the `o_done` mbarrier address `%r623`, an input of the prologue (`hO`);
* the address table of the softmax value machine (`SoftmaxVals.adAt`, `hA`): the scratch store
  and read addresses `%r1533`, `%r500` and the `p_ready` arrival address `%r1709`;
* the typed invariant: the tags of the shuffled words and the stored Tensor Memory words
  (`TabOk`), and the even 64-bit bias pointers of the global loads (`EvOk`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert

noncomputable section
set_option maxRecDepth 100000

/-! ## The instructions of the sites -/

theorem c574 : kernel.code[574]? = some ⟨none, .setMaxReg true 256⟩ := by kernel_rfl
theorem c575 : kernel.code[575]? = some ⟨none, .barSync (.imm 1) false⟩ := by kernel_rfl
theorem c1257 : kernel.code[1257]? = some ⟨none, .mbarWait 2511 874 0 (.reg 875) true .cta⟩ := by
  kernel_rfl
theorem c2239 : kernel.code[2239]? = some ⟨none, .mbarWait 2608 623 0 (.reg 1532) true .cta⟩ :=
  by kernel_rfl
theorem c1013 : kernel.code[1013]? =
    some ⟨some (177, false), .mbarArrive 1709 0 (.imm 0) (.imm 1) false true .cta none⟩ := by
  kernel_rfl

/-- A full-mask `shfl.sync.b32` of mode `m` from `r` to `d` with lane operand `b`. -/
abbrev shflI (m : ShflMode) (d r : Nat) (b : Int) : Instr :=
  ⟨none, .warp ⟨.shfl m, some (.int .b 32), [some d], [.reg r, .imm b, .imm 31],
    some (.imm (-1))⟩⟩

theorem c1261 : kernel.code[1261]? = some (shflI .idx 944 464 0) := by kernel_rfl
theorem c1838 : kernel.code[1838]? = some (shflI .bfly 1521 1520 16) := by kernel_rfl
theorem c2234 : kernel.code[2234]? = some (shflI .bfly 1530 1529 16) := by kernel_rfl
theorem c2242 : kernel.code[2242]? = some (shflI .bfly 1535 507 8) := by kernel_rfl
theorem c2244 : kernel.code[2244]? = some (shflI .bfly 1537 1536 4) := by kernel_rfl
theorem c2246 : kernel.code[2246]? = some (shflI .bfly 1539 1538 2) := by kernel_rfl
theorem c2248 : kernel.code[2248]? = some (shflI .bfly 1541 1540 1) := by kernel_rfl
theorem c2253 : kernel.code[2253]? = some (shflI .bfly 1543 1542 2) := by kernel_rfl
theorem c2255 : kernel.code[2255]? = some (shflI .bfly 1545 1544 1) := by kernel_rfl

/-- The named barrier of the softmax's warpgroup. -/
abbrev barI : Instr := ⟨none, .barSyncN (.imm 0) (.imm 128) true⟩

theorem c999 : kernel.code[999]? = some barI := by kernel_rfl
theorem c1012 : kernel.code[1012]? = some barI := by kernel_rfl
theorem c2241 : kernel.code[2241]? = some barI := by kernel_rfl
theorem c2251 : kernel.code[2251]? = some barI := by kernel_rfl
theorem c2326 : kernel.code[2326]? = some barI := by kernel_rfl

theorem c1298 : kernel.code[1298]? = some ⟨none, .tcWaitLd⟩ := by kernel_rfl
theorem c2261 : kernel.code[2261]? = some ⟨none, .tcWaitLd⟩ := by kernel_rfl
theorem c1010 : kernel.code[1010]? = some ⟨none, .tcWaitSt⟩ := by kernel_rfl
theorem c2329 : kernel.code[2329]? = some ⟨none, .tcWaitSt⟩ := by kernel_rfl

theorem c1265 : kernel.code[1265]? = some
    ⟨none, .tcLd ((List.range 64).map (876 + ·)) 1676 (.s16x32bx2 64) none⟩ := by kernel_rfl
theorem c2260 : kernel.code[2260]? = some
    ⟨none, .tcLd ((List.range 64).map (1547 + ·)) 1611 (.s16x32bx2 64) none⟩ := by kernel_rfl
theorem c1009 : kernel.code[1009]? = some ⟨some (172, false),
    .tcSt 1676 ((List.range 32).map fun k => .reg (1677 + k)) (.s16x32bx2 32)⟩ := by kernel_rfl
theorem c2328 : kernel.code[2328]? = some ⟨some (171, false),
    .tcSt 1611 ((List.range 64).map fun k => .reg (1612 + k)) (.s16x32bx2 64)⟩ := by kernel_rfl

/-- A weak 32-bit `.shared::cta` access of the softmax's scratch words. -/
abbrev sharedA (k : MemKind) (base : Nat) (off : Int) (ds : List (Option Nat))
    (ss : List Opnd) : MemAccess :=
  { kind := k, space := some (.shared .cta), sem := .weak, scope := none, elem := .int .b 32,
    vec := 1, ext := .same, nc := false, noftz := false,
    hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
    addr := { base := .reg base 32, off := off }, dsts := ds, srcs := ss, mmio := false }

theorem c2250 : kernel.code[2250]? =
    some ⟨none, .mem (sharedA .store 1533 0 [] [.reg 1534])⟩ := by kernel_rfl
theorem c2252 : kernel.code[2252]? =
    some ⟨none, .mem (sharedA .load 500 212992 [some 1542] [])⟩ := by kernel_rfl

/-! ## Tables -/

theorem pre_gld : ∀ j : Fin 64, gld16 (680 + 2 * j.val) (2141 + j.val) = true := by
  decide +kernel
theorem nxt_gld : ∀ j : Fin 64, gld16 (1124 + 2 * j.val) (2211 + j.val) = true := by
  decide +kernel
theorem pre_even : ∀ j : Fin 64, evenAt (2141 + j.val) (680 + 2 * j.val) = true := by
  decide +kernel
theorem nxt_even : ∀ j : Fin 64, evenAt (2211 + j.val) (1124 + 2 * j.val) = true := by
  decide +kernel

theorem shfl_tags : tag4 (tagAt 464 1261) && tag4 (tagAt 1520 1838) && tag4 (tagAt 1529 2234) &&
    tag4 (tagAt 507 2242) && tag4 (tagAt 1536 2244) && tag4 (tagAt 1538 2246) &&
    tag4 (tagAt 1540 2248) && tag4 (tagAt 1542 2253) && tag4 (tagAt 1544 2255) &&
    tag4 (tagAt 1534 2250) = true := by
  decide +kernel

theorem st1009_tags : ∀ k : Fin 32, tag4 (tagAt (1677 + k.val) 1009) = true := by decide +kernel
theorem st2328_tags : ∀ k : Fin 64, tag4 (tagAt (1612 + k.val) 2328) = true := by decide +kernel

/-- The registers of a store's sources hold four-byte words. -/
theorem srcs4 {t : TState} {pc base n : Nat} (hT : TabOk pc t)
    (h : ∀ k : Fin n, tag4 (tagAt (base + k.val) pc) = true) :
    ∀ o ∈ (List.range n).map (fun k => Opnd.reg (base + k)),
      ∃ r v, o = .reg r ∧ t.regs r = some v ∧ v.bytes = 4 := by
  intro o ho
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ho
  obtain ⟨v, hv, hb⟩ := tag4_ok hT (h ⟨k, List.mem_range.mp hk⟩)
  exact ⟨_, v, rfl, hv, hb⟩

/-! ## The sites -/

variable {e : Ref.Softmax.Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}
  {t : TState} {ins : Instr} {i : Nat} {v : Softmax.Control.Carry}

/-- The tags of a state of the invariant at the pc of its site. -/
theorem tab_at {d : Ref.Softmax.D} (hat : Ref.Softmax.AtD e L g R0 d t) (hi : Inv L t) :
    TabOk (Ref.Softmax.Site.pc d.site) t := by
  have h := hi.2.2.2.2.1
  rwa [hat.1] at h

theorem even_at {d : Ref.Softmax.D} (hat : Ref.Softmax.AtD e L g R0 d t) (hi : Inv L t) :
    EvOk (Ref.Softmax.Site.pc d.site) t := by
  have h := hi.2.2.2.2.2.1
  rwa [hat.1] at h

theorem shfl_site {pc d r : Nat} {m : ShflMode} {b : Int} (hb0 : 0 ≤ b) (hb1 : b < 32)
    (hl : SoftLaunch L) (hT : TabOk pc t) (htag : tag4 (tagAt r pc) = true)
    (hc : kernel.code[pc]? = some ins) (hcode : kernel.code[pc]? = some (shflI m d r b))
    (f : Fault) : eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨w, hw, hby⟩ := tag4_ok hT htag
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
  exact shfl_ok hl.block hc hcode hw hby (PTX.V5.Core.readBits_imm (n := n) (by omega))
    (PTX.V5.Core.readBits_imm (n := 31) (by decide)) f

theorem safe_waitS (hl : SoftLaunch L) (hat : Ref.Softmax.AtD e L g R0 ⟨.waitS, i, v⟩ t)
    (hc : kernel.code[1257]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨-, h874, h875⟩ := hat.2.2.2.2.2.1.2.2.1
  have h0 := hl.room
  have h1 : L.sharedBase + i % 2 * 8 + 213280 < 2 ^ 32 := by omega
  rw [u32_lt h1] at h874
  have := hl.align
  exact wait_ok hc c1257 h874 h1 (by omega) h875 (by omega) f

theorem safe_waitO (hl : SoftLaunch L)
    (hO : R0 623 = some (Ref.Softmax.u32 (L.sharedBase + 213312)))
    (hat : Ref.Softmax.AtD e L g R0 ⟨.waitO, i, v⟩ t)
    (hc : kernel.code[2239]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have h1532 := hat.2.2.2.2.2.1.2.2.2.2
  have h623 : t.regs 623 = R0 623 :=
    hat.2.2.2.2.1 623 (Ref.Softmax.input_fresh (by simp))
  rw [hO] at h623
  have h0 := hl.room
  have h1 : L.sharedBase + 213312 < 2 ^ 32 := by omega
  rw [u32_lt h1] at h623
  have := hl.align
  exact wait_ok hc c2239 h623 h1 (by omega) h1532 (by omega) f

theorem safe_arrive (hl : SoftLaunch L)
    (hA : ∀ a ∈ SoftmaxVals.adAt t.pc, a.holds e L g t.regs)
    (hat : Ref.Softmax.AtD e L g R0 ⟨.arrive, i, v⟩ t)
    (hc : kernel.code[1013]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hpc : t.pc = 1013 := hat.1
  obtain ⟨x, -, -, h1709⟩ : SoftmaxVals.AA.holds e L g .c1709 t.regs :=
    hA .c1709 (by rw [hpc]; decide +kernel)
  have h0 := hl.room
  have h1 : L.sharedBase + x % 2 * 8 + 213296 < 2 ^ 32 := by omega
  rw [u32_lt h1] at h1709
  have := hl.align
  exact arrive_ok hc c1013 h1709 h1 (by omega) f

theorem safe_store10 (hl : SoftLaunch L) (hi : Inv L t)
    (hA : ∀ a ∈ SoftmaxVals.adAt t.pc, a.holds e L g t.regs)
    (hat : Ref.Softmax.AtD e L g R0 ⟨.store10, i, v⟩ t)
    (hc : kernel.code[2250]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hpc : t.pc = 2250 := hat.1
  have h1533 : t.regs 1533 =
      some (Ref.Softmax.u32 (L.sharedBase + 212992 + g % L.block / 32 % 4 * 4)) :=
    hA .a1533 (by rw [hpc]; decide +kernel)
  have h0 := hl.room
  have h1 : L.sharedBase + 212992 + g % L.block / 32 % 4 * 4 < 2 ^ 32 := by omega
  rw [u32_lt h1] at h1533
  have := hl.align
  obtain ⟨w, hw, hby⟩ := tag4_ok (tab_at hat hi) (r := 1534) (by
    have h := shfl_tags
    simp only [Bool.and_eq_true] at h
    exact h.2)
  have hsv : storeValue 32 w = .ok w := storeValue_of_bytes hby
  rw [tmpl_store_shared hc c2250 rfl rfl rfl rfl rfl rfl rfl hat.2.1 h1533 h1 (by decide)
    (show (L.sharedBase + 212992 + g % L.block / 32 % 4 * 4) % (32 / 8) = 0 by omega) hw]
  simp only [DType.width, hsv]
  intro h; cases h

theorem safe_ldL (hl : SoftLaunch L)
    (hA : ∀ a ∈ SoftmaxVals.adAt t.pc, a.holds e L g t.regs)
    (hat : Ref.Softmax.AtD e L g R0 ⟨.ldL, i, v⟩ t)
    (hc : kernel.code[2252]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hpc : t.pc = 2252 := hat.1
  have h500 : t.regs 500 = some (Ref.Softmax.u32 (L.sharedBase + g % L.block % 4 * 4)) :=
    hA .a500 (by rw [hpc]; decide +kernel)
  have h0 := hl.room
  have h1 : L.sharedBase + g % L.block % 4 * 4 < 2 ^ 32 := by omega
  rw [u32_lt h1] at h500
  have := hl.align
  rw [tmpl_load_shared_vec (ds := [1542]) (off := 212992) hc c2252 rfl rfl rfl rfl rfl rfl rfl
    rfl h500 (by omega) (by decide)
    (show (L.sharedBase + g % L.block % 4 * 4 + 212992) % (32 / 8 * 1) = 0 by omega)]
  intro h; cases h

theorem safe_ldS (hl : SoftLaunch L) (hb : e.base = b32 0) (hx : Names L g v.base)
    (hat : Ref.Softmax.AtD e L g R0 ⟨.ldS, i, v⟩ t)
    (hc : kernel.code[1265]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have h := hat.2.2.2.2.2.1.2.2.2.2 hb
  rw [offOf_names hx] at h
  exact tcLd_ok hl.block hc c1265 (by simp) (by omega) h f

theorem safe_ldO (hl : SoftLaunch L) (hb : e.base = b32 0) (hx : Names L g v.base)
    (hat : Ref.Softmax.AtD e L g R0 ⟨.ldO, i, v⟩ t)
    (hc : kernel.code[2260]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have h := hat.2.2.2.2.2.1.2.2.2.2 hb
  rw [offOf_names hx] at h
  exact tcLd_ok hl.block hc c2260 (by simp) (by omega) h f

theorem safe_tmemSt (hl : SoftLaunch L) (hb : e.base = b32 0) (hx : Names L g v.base)
    (hi : Inv L t) (hat : Ref.Softmax.AtD e L g R0 ⟨.tmemSt, i, v⟩ t)
    (hc : kernel.code[1009]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have h := hat.2.2.2.2.2.1.2.2.2.2 hb
  rw [offOf_names hx] at h
  exact tcSt_ok hl.block hc c1009 (by rw [List.length_map, List.length_range]; decide)
    (by omega) h (srcs4 (tab_at hat hi) st1009_tags) f

theorem safe_stO (hl : SoftLaunch L) (hb : e.base = b32 0) (hx : Names L g v.base)
    (hi : Inv L t) (hat : Ref.Softmax.AtD e L g R0 ⟨.stO, i, v⟩ t)
    (hc : kernel.code[2328]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have h := hat.2.2.2.2.2.1.2.2.2.2 hb
  rw [offOf_names hx] at h
  exact tcSt_ok hl.block hc c2328 (by rw [List.length_map, List.length_range]; decide)
    (by omega) h (srcs4 (tab_at hat hi) st2328_tags) f

theorem safe_pre {j : Fin 64} (hi : Inv L t) (hat : Ref.Softmax.AtD e L g R0 ⟨.pre j, i, v⟩ t)
    (hc : kernel.code[680 + 2 * j.val]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f :=
  gld16_ok hc (pre_gld j) hat.2.1 (even_at hat hi _ (pre_even j)) f

theorem safe_nxt {j : Fin 64} (hi : Inv L t) (hat : Ref.Softmax.AtD e L g R0 ⟨.nxt j, i, v⟩ t)
    (hc : kernel.code[1124 + 2 * j.val]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f :=
  gld16_ok hc (nxt_gld j) hat.2.1 (even_at hat hi _ (nxt_even j)) f

theorem plain_site {pc : Nat} {op : Op} (hl : SoftLaunch L) (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, op⟩) (hp : plainOk op = true) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact plainOk_tmpl hl.block hp f

/-- **No site of the native softmax but the hand-off to the epilogue is undefined behaviour.**
The Tensor Memory sites need the broadcast word of the carry to name the warp's lane group; the
`o_done` poll needs the prologue's mbarrier word `%r623`; the scratch store and read and the
`p_ready` arrival need the address table of the softmax value machine. -/
theorem safe_site {d : Ref.Softmax.D} (hl : SoftLaunch L) (hb : e.base = b32 0)
    (hO : R0 623 = some (Ref.Softmax.u32 (L.sharedBase + 213312)))
    (hA : ∀ a ∈ SoftmaxVals.adAt t.pc, a.holds e L g t.regs)
    (hat : Ref.Softmax.AtD e L g R0 d t) (hi : Inv L t) (hs : d.site ≠ .epilogue)
    (hx : (d.site = .ldS ∨ d.site = .ldO ∨ d.site = .stO ∨ d.site = .tmemSt) →
      Names L g d.held.base)
    (hc : kernel.code[Ref.Softmax.Site.pc d.site]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  rcases d with ⟨s, i, v⟩
  have hT := tab_at hat hi
  have tags := shfl_tags
  simp only [Bool.and_eq_true] at tags
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, t9⟩, -⟩ := tags
  cases s with
  | setMaxReg => exact plain_site hl hc c574 (by decide) f
  | bar0 => exact bar1_ok hc c575 f
  | pre j => exact safe_pre hi hat hc f
  | nxt j => exact safe_nxt hi hat hc f
  | waitS => exact safe_waitS hl hat hc f
  | shfl4 => exact shfl_site (by decide) (by decide) hl hT t1 hc c1261 f
  | ldS => exact safe_ldS hl hb (hx (.inl rfl)) hat hc f
  | waitLd => exact plain_site hl hc c1298 rfl f
  | shfl5 => exact shfl_site (by decide) (by decide) hl hT t2 hc c1838 f
  | shfl6 => exact shfl_site (by decide) (by decide) hl hT t3 hc c2234 f
  | waitO => exact safe_waitO hl hO hat hc f
  | bar22 => exact barN_ok hc c2241 f
  | shfl7 => exact shfl_site (by decide) (by decide) hl hT t4 hc c2242 f
  | shfl8 => exact shfl_site (by decide) (by decide) hl hT t5 hc c2244 f
  | shfl9 => exact shfl_site (by decide) (by decide) hl hT t6 hc c2246 f
  | shfl10 => exact shfl_site (by decide) (by decide) hl hT t7 hc c2248 f
  | store10 => exact safe_store10 hl hi hA hat hc f
  | bar23 => exact barN_ok hc c2251 f
  | ldL => exact safe_ldL hl hA hat hc f
  | shfl11 => exact shfl_site (by decide) (by decide) hl hT t8 hc c2253 f
  | shfl12 => exact shfl_site (by decide) (by decide) hl hT t9 hc c2255 f
  | ldO => exact safe_ldO hl hb (hx (.inr (.inl rfl))) hat hc f
  | waitLdO => exact plain_site hl hc c2261 rfl f
  | bar24 => exact barN_ok hc c2326 f
  | stO => exact safe_stO hl hb (hx (.inr (.inr (.inl rfl)))) hi hat hc f
  | waitStO => exact plain_site hl hc c2329 rfl f
  | bar20 => exact barN_ok hc c999 f
  | tmemSt => exact safe_tmemSt hl hb (hx (.inr (.inr (.inr rfl)))) hi hat hc f
  | tmemWait => exact plain_site hl hc c1010 rfl f
  | bar21 => exact barN_ok hc c1012 f
  | arrive => exact safe_arrive hl hA hat hc f
  | epilogue => exact absurd rfl hs

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end
