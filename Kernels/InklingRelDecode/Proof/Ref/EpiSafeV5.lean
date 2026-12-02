-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Values
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Lemmas.Hw.Isa.Tmpl
public import Kernels.InklingRelDecode.Proof.Ref.EpiStrictV5Run
public import Kernels.InklingRelDecode.Proof.Ref.Epilogue

public section

/-! # The epilogue's register-only sites are not undefined behaviour (`Ref/EpiSafeV5.lean`)

At a concrete state of the native epilogue machine (`Ref.Epilogue.AtD`), the event of the poll of
`o_final` (pc 2565), the lane shuffle (2603), the load wait (2608), the barriers (2846, 2849,
2850), the register request (2847), the role word store (2848) and the TMEM release (2851) is not
undefined behaviour: its operands are the registers the state predicate fixes, or immediates.
The launch facts are those of `EpiLaunch`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue
open PTX PTX.V5 PTX.V5.Core PTX.Proof Proof.Epilogue

noncomputable section

/-- The launch facts the epilogue's events need. -/
structure EpiLaunch (L : Launch) : Prop where
  block : L.block % 32 = 0
  align : L.sharedBase % 1024 = 0
  room : L.sharedBase + 213344 ≤ 2 ^ 32

/-- The sites whose event is fixed by the registers of the state predicate. -/
@[expose] def RegSite : Site → Prop
  | .wait | .shfl | .waitLd | .join | .setMax | .roleWord | .sync1 | .sync0 | .dealloc => True
  | _ => False

variable {e : Entry} {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}

private theorem widen_all (pc : Nat) (m : Tmpl) : widenMbarScope Assumptions.all pc m = m := by
  have h : Assumptions.all.any (·.clusterScopeMbar pc) = false := rfl
  simp [widenMbarScope, h]

private theorem safe_wait (hl : EpiLaunch L) (hat : AtD e L g d t) (hs : d.site = .wait)
    (hc : kernel.code[Site.pc d.site]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨-, -, -, -, hR⟩ := hat
  simp only [SiteRegs, hs] at hR
  obtain ⟨-, -, h624, h1760⟩ := hR
  rw [rFinal_eq] at h624
  rw [rZero_eq] at h1760
  rw [hs] at hc
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_mbarWait_5)
  have h1 : (L.sharedBase + oFinal) % 2 ^ 32 = L.sharedBase + oFinal := by
    have := hl.room
    unfold oFinal
    omega
  rw [h1] at h624
  have hm := mbarLoc_b32 (L := L) (g := g) h624 (by have := hl.room; unfold oFinal; omega)
    (by have := hl.align; unfold oFinal; omega)
  simp only [Cert.Shard5.instr_mbarWait_5, eventTmpl, widen_all, tmaTmpl, hm]
  simp [readBits, readReg, h1760, bind, Except.bind, pure, Except.pure, ofExec, b32]

private theorem safe_shfl (hl : EpiLaunch L) (hat : AtD e L g d t) (hs : d.site = .shfl)
    (hc : kernel.code[Site.pc d.site]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨-, -, -, -, hR⟩ := hat
  simp only [SiteRegs, hs] at hR
  have h464 := hR.2.2.2.2.1
  rw [rWarp_eq] at h464
  rw [hs] at hc
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_shfl_15)
  simp only [Cert.Shard5.instr_shfl_15, eventTmpl, warpTmpl, WarpInstr.rule, shflTmpl, readValue,
    readReg, h464, readBits, pure, Except.pure]
  rw [show (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 2 ^ 32 - 1 by decide]
  simp [hl.block, Value.bytes, b32]

private theorem barSync_imm_ok {t : TState} {id : Nat} {al : Bool} (hid : id < 16) (f : Fault) :
    eventTmpl Assumptions.all L g t (.barSync (.imm id) al) ≠ .ub f := by
  have hid' : (truncBits 32 (BitVec.ofInt 64 (id : Int))).toNat = id := by
    simp [truncBits]; omega
  simp only [eventTmpl, barTmpl, readBits, pure, Except.pure, hid']
  simp [show ¬ 16 ≤ id by omega]

private theorem safe_dealloc (hl : EpiLaunch L) (hb : e.base = b32 0) (hat : AtD e L g d t)
    (hs : d.site = .dealloc) (hc : kernel.code[Site.pc d.site]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨-, -, -, -, hR⟩ := hat
  simp only [SiteRegs, hs] at hR
  have h463 := hR.1.2
  rw [rBase_eq, hb] at h463
  rw [hs] at hc
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_tc_16)
  simp only [Cert.Shard5.instr_tc_16, eventTmpl, tcTmpl, hl.block, bind, Except.bind, pure,
    Except.pure]
  have h512 : readBits L g t 32 (.imm 512) = .ok (BitVec.ofNat 64 512) := rfl
  have h0 : readBits L g t 32 (.reg 463) = .ok (truncBits 32 0) := by
    simp [readBits, readReg, h463, b32, pure, Except.pure, bind, Except.bind]
  rw [h512, h0]
  simp [Tmem.validColumns, ofExec]

private theorem role_aligned (hl : EpiLaunch L) :
    wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + 0)) (213336 : Int) % (32 / 8 * 1) = 0 := by
  have h1 := hl.align
  have h2 := hl.room
  simp only [wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

private theorem safe_roleWord (hl : EpiLaunch L) (hat : AtD e L g d t) (hs : d.site = .roleWord)
    (hc : kernel.code[Site.pc d.site]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hsub : t.sub = 0 := hat.2.1
  rw [hs] at hc
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_store_76)
  simp only [Cert.Shard5.instr_store_76, eventTmpl]
  unfold memTmpl
  rw [show MemAccess.rule _ = some RuleId.threadAccess from rfl,
    show MemAccess.locSpace? _ = none from rfl]
  simp only [ite_true]
  unfold accessTmpl
  rw [accessAcc_of_weak rfl]
  have hv : readValue L g t 32 (.imm 50529027) =
      .ok (.bits 32 (truncBits 32 (BitVec.ofInt 64 50529027))) := rfl
  simp only [accessLoc, bind, Except.bind, pure, Except.pure, elemAcc, hsub]
  have ha := role_aligned hl
  simp only [Nat.add_zero, show 32 / 8 * 1 = 4 from rfl] at ha
  have hw : (DType.int IType.b 32).width = 32 := rfl
  have hsv' : storeValue 32 (Value.bits 32 (truncBits 32 50529027#64)) =
      .ok (Value.bits 32 (truncBits 32 50529027#64)) := storeValue_of_bytes rfl
  simp [ha, hv, hw, hsv']

/-- **The event of a register-only site of the epilogue is not undefined behaviour.** -/
theorem safe_regSite (hl : EpiLaunch L) (hb : e.base = b32 0) (hat : AtD e L g d t)
    (hs : RegSite d.site) (hc : kernel.code[Site.pc d.site]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  rcases d with ⟨s, v⟩
  cases s <;> simp only [RegSite] at hs
  · exact safe_wait hl hat rfl hc f
  · exact safe_shfl hl hat rfl hc f
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_tc_15)
    exact plainOk_tmpl hl.block rfl f
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_bar_44)
    exact barSync_imm_ok (by decide) f
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_setMaxReg_9)
    exact plainOk_tmpl hl.block (by decide) f
  · exact safe_roleWord hl hat rfl hc f
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_bar_45)
    exact barSync_imm_ok (by decide) f
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_bar_46)
    exact barSync_imm_ok (by decide) f
  · exact safe_dealloc hl hb hat rfl hc f

/-! ## The load and the stores -/

private theorem tcLd_ok64 {ds : List Nat} (hds : ds.length = 64) (hb : L.block % 32 = 0)
    {a : Nat} (hrb : readBits L g t 32 (.reg 1827) = .ok (BitVec.ofNat 64 a)) (ha : a < 2 ^ 64)
    (hok : tcDataAddressOk L g (.s16x32bx2 64) a = true) (f : Fault) :
    tcTmpl L g t (.tcLd ds 1827 (.s16x32bx2 64) none) ≠ .ub f := by
  have hc : (TcShape.s16x32bx2 64).countOk ds.length = true := by rw [hds]; decide
  have ha' : a % 18446744073709551616 = a := Nat.mod_eq_of_lt (by simpa using ha)
  simp [tcTmpl, hb, hc, hrb, BitVec.toNat_ofNat, ha', hok, ofExec, bind, Except.bind, pure,
    Except.pure]

/-- **The TMEM load of the O row is not undefined behaviour** at its address of a data lane. -/
private theorem safe_load (hl : EpiLaunch L) (hlane : tidOf L g < 128) (hat : AtD e L g d t)
    (hs : d.site = .load) (hq : TQ L g t) (hc : kernel.code[Site.pc d.site]? = some ins)
    (f : Fault) : eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hpc : t.pc = 2607 := by have := hat.1; rw [hs] at this; exact this
  obtain ⟨-, h1827⟩ := hq.2.2.1 hpc
  rw [hs] at hc
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_tc_14)
  simp only [Cert.Shard5.instr_tc_14]
  rw [eventTmpl_tcLd_noWait (by rw [hpc]; decide +kernel)]
  unfold tmAddr at h1827
  have ht : tidOf L g = g % L.block := rfl
  rw [ht] at h1827 hlane
  have hq4 : g % L.block / 32 < 4 := by omega
  have hlt : 256 + g % L.block / 32 * 2 ^ 21 < 2 ^ 32 := by omega
  have hrb := readBits_b32 (L := L) (g := g) h1827 hlt
  have hA : (256 + g % L.block / 32 * 2 ^ 21) % 2 ^ 16 = 256 := by omega
  have hB : (256 + g % L.block / 32 * 2 ^ 21) / 2 ^ 16 = g % L.block / 32 * 32 := by omega
  have hok : tcDataAddressOk L g (.s16x32bx2 64) (256 + g % L.block / 32 * 2 ^ 21) = true := by
    simp only [tcDataAddressOk, TcShape.splitOk, tmemLaneFieldOk, laneBase, TcShape.lanes,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hA, hB]
    refine ⟨by norm_num, by norm_num, Or.inr ⟨by omega, by omega⟩⟩
  exact tcLd_ok64 rfl hl.block hrb (by omega) hok f

/-- A weak global word store through an aligned 64-bit address of a four-byte value is not
undefined behaviour. -/
private theorem store_ok {a : MemAccess} {base r : Nat} {x : BitVec 64} {v : Value}
    (hrule : a.rule = some .threadAccess) (hsp : a.locSpace? = some .global)
    (hb : a.addr.base = .reg base 64) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hoff : a.addr.off = 0) (hw : a.elem.width = 32) (hsrc : a.srcs = [.reg r])
    (hsub : t.sub = 0) (hr : t.regs base = some (.bits 64 x)) (hx : x.toNat % 4 = 0)
    (hv : t.regs r = some v) (hby : v.bytes = 4) (f : Fault) :
    eventTmpl Assumptions.all L g t (.mem a) ≠ .ub f := by
  rw [eventTmpl, memTmpl_store hrule hsp hb hk hsem]
  have hby' : v.bytes = 32 / 8 := hby
  simp only [storeTmpl, effAddr, readBits, readReg, hr, hoff, hw, hsrc, hsub, elemAcc,
    readValue, bind, Except.bind, pure, Except.pure]
  simp [truncBits, BitVec.toNat_ofNat, hx, hv, storeValue_of_bytes hby']

private theorem toNat_add4 {x y : BitVec 64} (hx : x.toNat % 4 = 0) (hy : y.toNat % 4 = 0) :
    (x + y).toNat % 4 = 0 := by
  rw [BitVec.toNat_add]; omega

private theorem trunc64_4 {x : BitVec 64} (hx : x.toNat % 4 = 0) :
    (truncBits 64 x).toNat % 4 = 0 := by
  simp only [truncBits, BitVec.toNat_ofNat]; omega

private theorem madWide4 (x : W) {b : Nat} (hb : b % 4 = 0) :
    (madWide x 4 (BitVec.ofNat 64 b)).toNat % 4 = 0 := by
  have h4 : (imm32 4).toNat = 4 := by decide
  simp only [madWide, intBits, truncBits, intOf, toSigned, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, h4, ite_true]
  split_ifs <;> omega

private theorem shl2_4 (x : W) : (truncBits 64 (truncBits 64 x <<< 2)).toNat % 4 = 0 := by
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft]
  omega

theorem rowAddrW_4 {e : Entry} (ho : e.outBase % 4 = 0) (t : Nat) :
    (rowAddrW e t).toNat % 4 = 0 :=
  trunc64_4 (toNat_add4 (trunc64_4 (madWide4 _ ho)) (shl2_4 _))

theorem addrW_4 {e : Entry} (ho : e.outBase % 4 = 0) (t k : Nat) :
    (addrW e t k).toNat % 4 = 0 := by
  unfold addrW
  split_ifs
  · exact rowAddrW_4 ho t
  · refine trunc64_4 (toNat_add4 (trunc64_4 (rowAddrW_4 ho t)) (trunc64_4 ?_))
    simp only [BitVec.toNat_ofInt]
    omega

/-- The shape of the epilogue's word stores. -/
@[expose] def wstoreAt (pc base r : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨_, .mem a⟩ =>
    a.rule == some .threadAccess && a.locSpace? == some .global &&
      a.addr.base == .reg base 64 && a.kind == .store && a.sem == .weak && a.addr.off == 0 &&
      a.elem.width == 32 && a.srcs == [.reg r]
  | _ => false

private theorem wstore_ok {pc base r : Nat} (hc : kernel.code[pc]? = some ins)
    (h : wstoreAt pc base r = true) {x : BitVec 64} {v : Value} (hsub : t.sub = 0)
    (hr : t.regs base = some (.bits 64 x)) (hx : x.toNat % 4 = 0) (hv : t.regs r = some v)
    (hby : v.bytes = 4) (f : Fault) : eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  unfold wstoreAt at h
  rw [hc] at h
  split at h
  · rename_i gd a hins
    obtain rfl := Option.some.inj hins
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    exact store_ok h1 h2 h3 h4 h5 h6 h7 h8 hsub hr hx hv hby f
  · cases h

private theorem wstores : ∀ j : Fin 64, wstoreAt (storePc j) (2380 + j) (1832 + j) = true := by
  decide +kernel

/-- **The LSE store is not undefined behaviour** with an aligned LSE base. -/
private theorem safe_lse (hlb : e.lseBase % 4 = 0) (hat : AtD e L g d t) (hs : d.site = .lse)
    (hq : TQ L g t) (hc : kernel.code[Site.pc d.site]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨hpc, hsub, -, -, hR⟩ := hat
  rw [hs] at hpc hc
  simp only [SiteRegs, hs] at hR
  obtain ⟨⟨-, -, -, -, -, -, h2379⟩, -, -⟩ := hR
  rw [rLseAddr_eq] at h2379
  obtain ⟨⟨v, hv, hby⟩, -⟩ := hq.2.2.2.2.1 hpc
  exact wstore_ok hc (by decide +kernel : wstoreAt 2682 2379 1831 = true) hsub h2379
    (madWide4 _ hlb) hv hby f

/-- **An output word store is not undefined behaviour** with an aligned output base. -/
private theorem safe_store (ho : e.outBase % 4 = 0) {j : Fin 64} (hat : AtD e L g d t)
    (hs : d.site = .store j) (hq : TQ L g t) (hc : kernel.code[Site.pc d.site]? = some ins)
    (f : Fault) : eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨hpc, hsub, -, -, hR⟩ := hat
  rw [hs] at hpc hc
  simp only [SiteRegs, hs] at hR
  obtain ⟨⟨-, -, haddr⟩, -⟩ := hR
  have hr := haddr j le_rfl
  rw [rAddr_eq] at hr
  obtain ⟨-, hB⟩ := hq.2.2.2.2.2 j hpc
  obtain ⟨v, hv, hby⟩ := hB j j.isLt le_rfl (by omega)
  exact wstore_ok hc (wstores j) hsub hr (addrW_4 ho _ _) hv hby f

/-- **No site of the native epilogue but the exit is undefined behaviour**, at a state of the
machine with the data facts of its site, for a data lane with the zero TMEM base and aligned
output bases. -/
theorem safe_epi (hl : EpiLaunch L) (hb : e.base = b32 0) (ho : e.outBase % 4 = 0)
    (hlb : e.lseBase % 4 = 0) (hlane : tidOf L g < 128) (hat : AtD e L g d t) (hq : TQ L g t)
    (hs : d.site ≠ .exit) (hc : kernel.code[Site.pc d.site]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  rcases d with ⟨s, v⟩
  cases s with
  | load => exact safe_load hl hlane hat rfl hq hc f
  | lse => exact safe_lse hlb hat rfl hq hc f
  | store j => exact safe_store ho hat rfl hq hc f
  | exit => exact absurd rfl hs
  | _ => exact safe_regSite hl hb hat trivial hc f

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue
