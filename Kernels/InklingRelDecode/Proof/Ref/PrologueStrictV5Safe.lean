-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.InklingRelDecode.Proof.Cert.Shard0
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Lib.Frame5
import Kernels.InklingRelDecode.Proof.Ref.PrologueV5PreloadCode
public import Kernels.InklingRelDecode.Proof.Ref.PrologueV5Scan
public import Kernels.InklingRelDecode.Proof.Ref.PrologueVals

/-! ## Ref.PrologueStrictV5Safe -/

section

public section

/-! # No site of the prologue is undefined behaviour (pure V5)

`safe_site`: the event template of every site of the native value machine of the prologue
(`Ref.PrologueVals.machine`) but the exit, at a concrete state of the site, is not undefined
behaviour. The register values the template reads are those of `Ref.Prologue.AtD` (the request,
block-table and query addresses, the mbarrier addresses, the store addresses), aligned by the
launch's `Pre`; the packed query words of a store are the joins of two two-byte halves. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue Ref.Prologue

noncomputable section
set_option maxRecDepth 65536

variable {Q : Params} {L : Launch} {g : Nat} {w : Value}

/-! ## Templates that are not undefined behaviour -/

theorem sv_b64_mod (n : Nat) : b64 n = b64 (n % 2 ^ 64) := by
  simp only [b64, Value.bits.injEq, true_and]
  apply BitVec.eq_of_toNat_eq
  simp

theorem sv_u32 (n : Nat) : u32 n = b32 (n % 2 ^ 32) := rfl

/-- **A weak global load of an aligned address is not undefined behaviour.** -/
theorem sv_gload {gd : Option (Nat × Bool)} {a : MemAccess} {pc base bw dr n : Nat}
    {t : TState} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .mem a⟩)
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some .global)
    (hb : a.addr.base = .reg base bw) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = false) (hoff : a.addr.off = 0) (hd : a.regs = [dr])
    (hsub : t.sub = 0) (hreg : t.regs base = some (b64 n)) {k : Nat}
    (hwk : a.elem.width / 8 = k) (hw : 0 < k) (hdv : k ∣ 2 ^ 64) (hal : n % k = 0)
    (f : Fault) : eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  subst hwk
  rw [sv_b64_mod] at hreg
  rw [tmpl_load_global hc hcode hr hs hb hk hsem hnc hoff hd hsub hreg
    (Nat.mod_lt _ (by decide)) hw (by rw [Nat.mod_mod_of_dvd _ hdv]; exact hal)]
  intro h; cases h

/-- **A full-mask election is not undefined behaviour.** -/
theorem sv_elect {gd : Option (Nat × Bool)} {pc d p : Nat} {t : TState} {ins : Instr}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some
      ⟨gd, .warp ⟨.elect, none, [some d, some p], [], some (.imm (-1))⟩⟩) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  rw [tmpl_elect hc hcode (bits := truncBits 32 (BitVec.ofInt 64 (-1))) rfl
    (full_mask _ lane_lt)]
  intro h; cases h

/-- **An `mbarrier.init` of an aligned shared address is not undefined behaviour.** -/
theorem sv_init {gd : Option (Nat × Bool)} {pc r a : Nat} {t : TState} {ins : Instr}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .mbarInit r 0 (.imm 1)⟩)
    (hreg : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 8 = 0) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  rw [tmpl_mbar_init (n := 1) hc hcode hreg ha hal (by decide) (by decide)]
  intro h; cases h

/-- **An `mbarrier.arrive` of an aligned shared address is not undefined behaviour.** -/
theorem sv_arrive {gd : Option (Nat × Bool)} {pc r a : Nat} {t : TState} {ins : Instr}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some
      ⟨gd, .mbarArrive r 0 (.imm 65536) (.imm 1) false true .cta none⟩)
    (hreg : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 8 = 0) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  obtain ⟨sc', h⟩ := tmpl_mbar_arrive (A := Assumptions.all) (L := L) (g := g) (tx := 65536)
    (count := 1) hc hcode hreg ha hal (by decide) (by decide)
  rw [h]
  intro h; cases h

/-- **A `bar.sync 0, 128` is not undefined behaviour.** -/
theorem sv_barN {gd : Option (Nat × Bool)} {pc : Nat} {t : TState} {ins : Instr}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .barSyncN (.imm 0) (.imm 128) true⟩) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  rw [tmpl_bar_sync_n hc hcode (readBits_imm (n := 0) (by decide)) (by decide)
    (readBits_imm (n := 128) (by decide)) (by decide)]
  intro h; cases h

/-- **A warp-index broadcast is not undefined behaviour.** -/
theorem sv_shfl {gd : Option (Nat × Bool)} {pc dd : Nat} {t : TState} {ins : Instr}
    (hb : L.block % 32 = 0) (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨gd, .warp ⟨.shfl .idx, some (.int .b 32),
      some dd :: ((none : Option Nat).map some).toList, [.reg 464, .imm 0, .imm 31],
      some (.imm (-1))⟩⟩)
    (h464 : t.regs 464 = some (b32 (g % L.block / 32))) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    simp only [readBits, pure, Except.pure, Except.ok.injEq]
    decide
  have ha : readValue L g t 32 (.reg 464) = .ok (b32 (g % L.block / 32)) := by
    simp [readValue, readReg, h464, pure, Except.pure]
  rw [tmpl_shfl_idx hc hcode hm (by decide) hb ha rfl (readBits_imm (n := 0) (by decide))
    (readBits_imm (n := 31) (by decide))]
  intro h; cases h

/-- **A 32-bit store of two packed 2-byte values has a value**: four bytes, or a wider raw
pattern that the store truncates. -/
theorem sv_storeValue_join {a b : Value} (ha : a.bytes = 2) (hb : b.bytes = 2) :
    ∃ v, storeValue 32 (joinValue a b) = .ok v := by
  have hp : (Value.pair a b).bytes = 32 / 8 := by simp [Value.bytes, ha, hb]
  unfold joinValue
  split
  · rename_i whole n whole' off m
    split_ifs with h
    · simp only [Value.bytes] at ha hb
      exact ⟨_, storeValue_of_bytes (by rw [h.2.2]; omega)⟩
    · exact ⟨_, storeValue_of_bytes hp⟩
  · rename_i w x w' y
    split_ifs with h
    · simp only [Value.bytes] at ha hb
      by_cases h4 : 2 * w / 8 = 32 / 8
      · exact ⟨_, storeValue_of_bytes (by simp only [Value.bytes]; exact h4)⟩
      · have hlt : 32 / 8 < 2 * w / 8 := by omega
        refine ⟨.bits 32 (truncBits 32 (BitVec.ofNat 64 (x ||| y <<< w).toNat)), ?_⟩
        have h4' : (Value.bits (2 * w) (x ||| y <<< w)).bytes ≠ 32 / 8 := h4
        have hlt' : 32 / 8 < (Value.bits (2 * w) (x ||| y <<< w)).bytes := hlt
        simp only [storeValue, h4', hlt', ↓reduceIte]
        rfl
    · exact ⟨_, storeValue_of_bytes hp⟩
  · exact ⟨_, storeValue_of_bytes hp⟩

/-- **An element of a `st.shared.v4.b32` of an aligned address is not undefined behaviour.** -/
theorem sv_stv4 {gd : Option (Nat × Bool)} {a : MemAccess} {pc base src addr : Nat}
    {srcs : List Opnd} {v x : Value} {t : TState} {ins : Instr}
    (hc : kernel.code[pc]? = some ins) (hcode : kernel.code[pc]? = some ⟨gd, .mem a⟩)
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg base 32) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hoff : a.addr.off = ((0 : Nat) : Int)) (hsrcs : a.srcs = srcs) (hw : a.elem.width = 32)
    (hl : srcs.length = 4) (hsub : srcs[t.sub]? = some (.reg src))
    (hreg : t.regs base = some (b32 addr)) (ha : addr < 2 ^ 32) (hal : addr % 16 = 0)
    (hv : t.regs src = some v) (hx : storeValue 32 v = .ok x) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  rw [tmpl_store_shared_vec hc hcode hr hs hb hk hsem hoff hsrcs hsub hreg (by simpa using ha)
    (by rw [hw]; decide) (by rw [hw, hl]; simpa using hal) hv, hw, hx]
  intro h; cases h

/-- The wrapped address of the shared window plus an offset in the window. -/
theorem sv_wrap {sb off : Nat} {o : Int} (ho : o = (off : Int)) (hr : sb + off < 2 ^ 32) :
    wrapAddr 32 (BitVec.ofNat 64 (sb + 0)) o = sb + off := by
  subst ho
  simp only [wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  have e2 : ((off : Int) % ((2 ^ 64 : Nat) : Int)).toNat = off := by
    rw [Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
    exact Int.toNat_natCast off
  rw [e2]
  omega

theorem sv_toInt_mul8 {c : Nat} (hc : c < 2 ^ 32) (h8 : c % 8 = 0) :
    (BitVec.ofNat 32 (BitVec.ofNat 64 c).toNat).toInt * 2 % 16 = 0 := by
  have h64 : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h64, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  split <;> omega

/-- **A K/V tensor copy into the CTA's window is not undefined behaviour**: the map is the
parameter, the destination is 128-aligned, the barrier is an aligned location of the CTA, the
column is a multiple of 8. -/
theorem sv_copy {m : Mem0} (hp : Pre Q L m) (hcta : g / L.block < L.grid) {t : TState}
    {dst mb rc rr dv cv rv bv : Nat}
    (hmap : t.regs 1949 = some (.ptr 64 true (.param (param "1")) 0))
    (hd : t.regs dst = some (b32 dv)) (hcr : t.regs rc = some (b32 cv))
    (hr : t.regs rr = some (b32 rv)) (hdv : dv < 2 ^ 32) (hcv : cv < 2 ^ 32) (hrv : rv < 2 ^ 32)
    (h128 : dv % 128 = 0) (hcol : cv % 8 = 0)
    (hmbr : t.regs mb = some (b32 bv)) (hbv : bv < 2 ^ 32) (hb8 : bv % 8 = 0) (f : Fault) :
    eventTmpl Assumptions.all L g t (.cpTensor false false dst 0 (.reg 1949)
      [.reg rc, .reg rr] mb 0 none .tile none) ≠ .ub f := by
  have hmb : mbarLoc L g t mb 0 = .ok ⟨.shared, g / L.block, bv⟩ := mbarLoc_b32 hmbr hbv hb8
  have hal := hp.mapAlignment
  have hrg := hp.mapRange
  have hma : tensorMapAddress L g t (.reg 1949) = .ok Q.kvMap := by
    simp only [tensorMapAddress, readValue, readReg, hmap, hp.paramKv, bind, Except.bind,
      pure, Except.pure]
    simp [mapParam, ParamObjectDecl.bytes]
    omega
  have hval := Lib.mapKv_valid hp.kvAlign hp.slotStridePos hp.slotStrideAlign
    hp.slotStrideRange hp.rowsPos hp.rowsRange
  have hm : tensorMap L g t (.reg 1949) [.reg rc, .reg rr] .tile =
      .ok (Q.kvMap, ⟨1, mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩) := by
    simp [tensorMap, hma, hp.mapKvBind, hval, bind, Except.bind, pure, Except.pure]
    omega
  have hsh : sharedEffAddr L g t false dst 0 = .ok ⟨.shared, g / L.block, dv⟩ :=
    sharedEffAddr_b32 hd hdv
  have hvs : [Opnd.reg rc, .reg rr].mapM (readBits L g t 32) =
      .ok [BitVec.ofNat 64 cv, BitVec.ofNat 64 rv] := by
    simp [readBits_b32 (L := L) (g := g) hcr hcv, readBits_b32 (L := L) (g := g) hr hrv, bind,
      Except.bind, pure, Except.pure]
  have hbox : requireBoxAligned (mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass)
      (fun axis => (BitVec.ofNat 32 ([BitVec.ofNat 64 cv, BitVec.ofNat 64 rv].getD axis.val
        0).toNat).toInt) = .ok () := by
    refine (requireBoxAligned_eq_ok _ _).2 ?_
    unfold TensorDescriptor.BoxAligned
    exact sv_toInt_mul8 hcv hcol
  have hin : CtaInCluster L (g / L.block) (g / L.block) := ⟨hcta, hcta, rfl⟩
  have hroute : TensorRoute L (g / L.block) false .one ⟨.shared, g / L.block, dv⟩
      ⟨.shared, g / L.block, bv⟩ := by
    refine ⟨hp.launchValid.1, rfl, rfl, hin, hin, fun _ => ⟨rfl, rfl⟩, ?_⟩
    rw [sameCtaGroup_iff]
    exact ⟨hin, rfl⟩
  have h128' : (⟨.shared, g / L.block, dv⟩ : Loc).addr % 128 = 0 := h128
  simp only [eventTmpl, tensorTmpl, cachePolicyRead, tensorLoadCopy, hm, hsh, hmb, hvs, hbox,
    h128', TensorMode.transfer, TensorMode.rowCoordinates, bind, Except.bind, pure, Except.pure,
    ↓reduceIte, Bool.false_eq_true]
  simp [hroute, ofExec]

/-! ## The code of the event sites -/

theorem sv_el_code : ∀ i : Fin 12, ∃ gd d p, kernel.code[Site.pc (.el i)]? =
    some ⟨gd, .warp ⟨.elect, none, [some d, some p], [], some (.imm (-1))⟩⟩
  | 0 => ⟨_, _, _, Cert.Shard0.code_elect_0⟩ | 1 => ⟨_, _, _, Cert.Shard0.code_elect_1⟩
  | 2 => ⟨_, _, _, Cert.Shard0.code_elect_2⟩ | 3 => ⟨_, _, _, Cert.Shard0.code_elect_3⟩
  | 4 => ⟨_, _, _, Cert.Shard0.code_elect_4⟩ | 5 => ⟨_, _, _, Cert.Shard0.code_elect_5⟩
  | 6 => ⟨_, _, _, Cert.Shard0.code_elect_6⟩ | 7 => ⟨_, _, _, Cert.Shard0.code_elect_7⟩
  | 8 => ⟨_, _, _, Cert.Shard0.code_elect_8⟩ | 9 => ⟨_, _, _, Cert.Shard0.code_elect_9⟩
  | 10 => ⟨_, _, _, Cert.Shard0.code_elect_10⟩ | 11 => ⟨_, _, _, Cert.Shard0.code_elect_11⟩

theorem sv_pel_code (b : Fin 3) (j : Fin 4) : ∃ gd d p, kernel.code[Site.pc (.pel b j)]? =
    some ⟨gd, .warp ⟨.elect, none, [some d, some p], [], some (.imm (-1))⟩⟩ := by
  fin_cases b <;> fin_cases j <;> exact ⟨_, _, _, pl_pel_code _ _⟩

theorem sv_init_code : ∀ i : Fin 12, ∃ gd, kernel.code[Site.pc (.init i)]? =
    some ⟨gd, .mbarInit (613 + i.val) 0 (.imm 1)⟩
  | 0 => ⟨_, Cert.Shard0.code_mbarInit_0⟩ | 1 => ⟨_, Cert.Shard0.code_mbarInit_1⟩
  | 2 => ⟨_, Cert.Shard0.code_mbarInit_2⟩ | 3 => ⟨_, Cert.Shard0.code_mbarInit_3⟩
  | 4 => ⟨_, Cert.Shard0.code_mbarInit_4⟩ | 5 => ⟨_, Cert.Shard0.code_mbarInit_5⟩
  | 6 => ⟨_, Cert.Shard0.code_mbarInit_6⟩ | 7 => ⟨_, Cert.Shard0.code_mbarInit_7⟩
  | 8 => ⟨_, Cert.Shard0.code_mbarInit_8⟩ | 9 => ⟨_, Cert.Shard0.code_mbarInit_9⟩
  | 10 => ⟨_, Cert.Shard0.code_mbarInit_10⟩ | 11 => ⟨_, Cert.Shard0.code_mbarInit_11⟩

theorem sv_mbarOff (j : Fin 12) : mbarOff j % 8 = 0 ∧ mbarOff j ≤ 213328 := by
  revert j; decide

/-- The address register of mbarrier `j` holds its aligned shared address. -/
theorem sv_mbar_reg {m : Mem0} (hp : Pre Q L m) {t : TState} {j : Fin 12}
    (h : t.regs (regMbar j) = some (u32 (L.sharedBase + mbarOff j))) :
    t.regs (613 + j.val) = some (b32 (L.sharedBase + mbarOff j)) ∧
      L.sharedBase + mbarOff j < 2 ^ 32 ∧ (L.sharedBase + mbarOff j) % 8 = 0 := by
  have room := hp.sharedRange
  have al := hp.sharedAlignment
  have ho := sv_mbarOff j
  unfold sharedBytes at room
  rw [rMbar, sv_u32, Nat.mod_eq_of_lt (by omega)] at h
  exact ⟨h, by omega, by omega⟩

/-- The code at `pc` is the tensor copy with these registers. -/
@[expose] def svPtcShape (pc d rc rr mb : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨_, .cpTensor false false d' 0 (.reg 1949) [.reg c, .reg r] m 0 none .tile none⟩ =>
    d' == d && c == rc && r == rr && m == mb
  | _ => false

theorem sv_ptc_shape : ∀ (b : Fin 3) (j : Fin 4), svPtcShape (Site.pc (.ptc b j)) (regDst b j)
    (Data.Tag.reg (.col b ⟨j.val % 2, by omega⟩)) (Data.Tag.reg (.row b ⟨j.val / 2, by omega⟩))
    (613 + 2 * b.val) = true := by
  decide +kernel

theorem sv_ptc_tags : ∀ (b : Fin 3) (j : Fin 4),
    Data.Tag.col b ⟨j.val % 2, by omega⟩ ∈ Data.tags (.ptc b j) ∧
      Data.Tag.row b ⟨j.val / 2, by omega⟩ ∈ Data.tags (.ptc b j) := by
  decide +kernel

theorem sv_ptc_inst {pc d rc rr mb : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (h : svPtcShape pc d rc rr mb = true) : ∃ gd, ins = ⟨gd, .cpTensor false false d 0
      (.reg 1949) [.reg rc, .reg rr] mb 0 none .tile none⟩ := by
  unfold svPtcShape at h
  rw [hc] at h
  split at h
  · rename_i gd d' c r m heq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    simp only [Option.some.injEq] at heq
    exact ⟨_, heq⟩
  · cases h

/-- The code of query store `i`: a `st.shared.v4.b32` of the address register `746 + 5 i` with
the four packed words. -/
theorem sv_store_code : ∀ i : Fin 8, ∃ gd a, kernel.code[Site.pc (.stq i 0)]? =
    some ⟨gd, .mem a⟩ ∧ a.rule = some .threadAccess ∧ a.locSpace? = some .shared ∧
    a.addr.base = .reg (746 + 5 * i.val) 32 ∧ a.kind = .store ∧ a.sem = .weak ∧
    a.addr.off = ((0 : Nat) : Int) ∧ a.elem.width = 32 ∧
    a.srcs = [.reg (747 + 5 * i.val + 0), .reg (747 + 5 * i.val + 1),
      .reg (747 + 5 * i.val + 2), .reg (747 + 5 * i.val + 3)]
  | 0 => ⟨_, _, Cert.Shard1.code_store_0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 1 => ⟨_, _, Cert.Shard1.code_store_1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 2 => ⟨_, _, Cert.Shard1.code_store_2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 3 => ⟨_, _, Cert.Shard1.code_store_3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 4 => ⟨_, _, Cert.Shard1.code_store_4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 5 => ⟨_, _, Cert.Shard1.code_store_5, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 6 => ⟨_, _, Cert.Shard1.code_store_6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 7 => ⟨_, _, Cert.Shard1.code_store_7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sv_qw_mem : ∀ (i : Fin 8) (j : Fin 4), Data.Tag.qw i j ∈ Data.tags (.stq i j) := by
  decide +kernel

theorem sv_qswz : ∀ t : Fin 128, qSwz t.val % 16 = 0 ∧ qSwz t.val < 2048 := by decide +kernel

theorem sv_qv_bytes {d : Prologue.Data.D} (hq : ∀ k : Fin 64, (d.v.q k).bytes = 2)
    (k : Fin 64) : (Ref.PrologueVals.qv L g d k).bytes = 2 := by
  unfold Ref.PrologueVals.qv
  split
  · exact hq k
  · rfl

theorem sv_readReg {t : TState} {r : Nat} {v : Value} (hr : t.regs r = some v) :
    readValue L g t 32 (.reg r) = .ok v := by
  simp [readValue, readReg, hr, pure, Except.pure]

/-- **No site of the prologue but the exit is undefined behaviour.** -/
theorem safe_site {m : Mem0} (hp : Pre Q L m) (hg : g < L.threads) (hlane : g % L.block < 128)
    {d : Prologue.Data.D} {t : TState} {ins : Instr}
    (hat : (Ref.PrologueVals.machine Q L g w).AtD d t)
    (hi : (Ref.PrologueVals.machine Q L g w).inv d)
    (hq : ∀ k : Fin 64, (d.v.q k).bytes = 2)
    (hs : d.c.site ≠ .exit) (hc : kernel.code[Site.pc d.c.site]? = some ins)
    (f : Fault) : eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  have hb : L.block % 32 = 0 := by rw [hp.block]
  obtain ⟨⟨R0, -, hsub, -, -, hE, hF, hR⟩, hD⟩ := hat
  obtain ⟨⟨s, a, b, c, e, bc⟩, v⟩ := d
  cases s with
  | sMax =>
    rw [tmpl_set_max_reg hc Cert.Shard0.code_setMaxReg_0 (by decide)]
    intro h; cases h
  | ld i =>
    have hc4 := hp.cuAlign
    have hs4 := hp.seqAlign
    fin_cases i
    · have reg := hR.2.1
      rw [rReq] at reg
      exact sv_gload hc Cert.Shard0.code_load_1 rfl rfl rfl rfl rfl rfl rfl rfl hsub reg
        (k := 4) rfl
        (by decide) (by decide) (by simp only [reqAddr]; omega) f
    · have reg := hR.2.2.1
      rw [rReq] at reg
      exact sv_gload hc Cert.Shard0.code_load_2 rfl rfl rfl rfl rfl rfl rfl rfl hsub reg
        (k := 4) rfl
        (by decide) (by decide) (by simp only [reqAddr]; omega) f
    · have reg := hR.2.2.2.1
      rw [rReq] at reg
      exact sv_gload hc Cert.Shard0.code_load_3 rfl rfl rfl rfl rfl rfl rfl rfl hsub reg
        (k := 4) rfl
        (by decide) (by decide) (by simp only [reqAddr]; omega) f
  | el i =>
    obtain ⟨_, _, _, hcode⟩ := sv_el_code i
    exact sv_elect hc hcode f
  | init i =>
    obtain ⟨_, hcode⟩ := sv_init_code i
    obtain ⟨reg, ha, hal⟩ := sv_mbar_reg hp (hR.2.2.1.2 i (by omega))
    exact sv_init hc hcode reg ha hal f
  | fnc0 =>
    rw [tmpl_fence_proxy hc Cert.Shard0.code_fence_0]
    intro h; cases h
  | bar2 => exact sv_barN hc Cert.Shard0.code_bar_2 f
  | pb b j => exact sv_barN hc (pl_pb_code b j) f
  | arr k =>
    obtain ⟨reg, ha, hal⟩ := sv_mbar_reg hp (hR.2.2.1.2 ⟨2 * k.val, by omega⟩ (by simp; omega))
    exact sv_arrive hc (pl_arr_code k) reg ha hal f
  | psh k =>
    obtain ⟨-, -, -, h464, -⟩ := entry_regs (regs := t.regs) hE hF
    fin_cases k <;> exact sv_shfl hb hc (pl_psh_code _) h464 f
  | pel b j =>
    obtain ⟨_, _, _, hcode⟩ := sv_pel_code b j
    exact sv_elect hc hcode f
  | fnc1 =>
    rw [tmpl_fence_proxy hc Cert.Shard1.code_fence_1]
    intro h; cases h
  | bar18 =>
    rw [tmpl_bar_sync hc Cert.Shard1.code_bar_18 (readBits_imm (n := 1) (by decide))
      (by decide)]
    intro h; cases h
  | exit => exact absurd rfl hs
  | lb k h =>
    have hb4 := hp.btAlign
    have reg := hR.2.2.2.2.2 (.blk k h) (by fin_cases k <;> fin_cases h <;> rfl)
    simp only [AKey.reg, AKey.val, rBlk] at reg
    fin_cases k <;> fin_cases h <;>
      exact sv_gload hc (pl_lb_code _ _) rfl rfl rfl rfl rfl rfl rfl rfl hsub reg (k := 4) rfl
        (by decide) (by decide) (by simp only [blkAddr, btRowN]; omega) f
  | ldq j =>
    have hq2 := hp.qAlign
    have reg := hR.2 j
    rw [rLane] at reg
    exact sv_gload hc (q_code j) rfl rfl rfl rfl rfl rfl rfl rfl hsub reg (k := 2)
      (by simp [DType.width]) (by decide) (by decide)
      (by simp only [qLaneN, qPtrN, qOrigN]; omega) f
  | ptc k j =>
    have hcta : g / L.block < L.grid := by
      rw [Launch.threads] at hg
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
    obtain ⟨gd, rfl⟩ := sv_ptc_inst hc (sv_ptc_shape k j)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hmap, -⟩ := entry_regs (regs := t.regs) hE hF
    obtain ⟨hp5, -, hdst⟩ := hR
    obtain ⟨reg, ha, hal⟩ :=
      sv_mbar_reg hp (hp5.2.2.1.2 ⟨2 * k.val, by omega⟩ (by simp; omega))
    have hcol := hD _ (sv_ptc_tags k j).1
    have hrow := hD _ (sv_ptc_tags k j).2
    simp only [Ref.PrologueVals.tval, Ref.PrologueVals.colVal, Ref.PrologueVals.rowVal,
      sv_u32] at hcol hrow
    rw [sv_u32] at hdst
    have room := hp.sharedRange
    have al := hp.sharedAlignment
    unfold sharedBytes at room
    have hh8 : (Q.headCols * ctaY L g) % 8 = 0 := Nat.mod_eq_zero_of_dvd
      ((Nat.dvd_of_mod_eq_zero hp.headColsAlign).trans (Nat.dvd_mul_right _ _))
    have hw2 : (word bc).toNat % 2 < 2 := Nat.mod_lt _ (by omega)
    have hk := k.isLt
    have hj := j.isLt
    refine sv_copy hp hcta hmap hdst hcol hrow (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_ ?_ reg ha hal f
    · simp only [copyBaseN, copyOff]
      omega
    · omega
  | stq i j =>
    obtain ⟨gd, a, hcode, hr, hl, hbase, hk, hsem, hoff, hw, hsrcs⟩ := sv_store_code i
    obtain ⟨-, -, hst⟩ := hR
    rw [rStq, sv_u32] at hst
    have hsrc := hD _ (sv_qw_mem i j)
    obtain ⟨x, hx⟩ := sv_storeValue_join (sv_qv_bytes hq ⟨8 * i.val + 2 * j.val, by omega⟩)
      (sv_qv_bytes hq ⟨8 * i.val + 2 * j.val + 1, by omega⟩)
    have room := hp.sharedRange
    have al := hp.sharedAlignment
    unfold sharedBytes at room
    obtain ⟨sw1, sw2⟩ : qSwz (g % L.block) % 16 = 0 ∧ qSwz (g % L.block) < 2048 :=
      sv_qswz ⟨_, hlane⟩
    have gr : qGroup i.val < 8 := by unfold qGroup; omega
    refine sv_stv4 hc hcode hr hl hbase hk hsem hoff hsrcs hw rfl ?_ hst
      (Nat.mod_lt _ (by decide)) ?_ hsrc hx f
    · rw [hsub]
      fin_cases j <;> rfl
    · simp only [qStoreAddr, tidOf]
      omega
  | st8 =>
    have room := hp.sharedRange
    have al := hp.sharedAlignment
    unfold sharedBytes at room
    rw [tmpl_store_sharedSym_vec hc Cert.Shard1.code_store_8
      (haddr := sv_wrap (sb := L.sharedBase) (off := 213336) (by decide) (by omega))
      (hal := by change (L.sharedBase + 213336) % 4 = 0; omega) (hsrc := by rw [hsub]; rfl)
      (v := .bits 32 (truncBits 32 (BitVec.ofInt 64 16777730))) (hv := rfl)
      (hsv := storeValue_of_bytes rfl)]
    intro h; cases h
  | st9 j =>
    have room := hp.sharedRange
    have al := hp.sharedAlignment
    unfold sharedBytes at room
    obtain ⟨-, hrq, -, hpl, -⟩ := hR
    have h493 := hpl.2.1
    have h487 := hrq.2.2.2.2.2.2.2.2.1
    rw [rN3] at h493
    rw [rLimit] at h487
    fin_cases j
    · rw [tmpl_store_sharedSym_vec hc Cert.Shard1.code_store_9
        (haddr := sv_wrap (sb := L.sharedBase) (off := 212992) (by decide) (by omega))
        (hal := by change (L.sharedBase + 212992) % 8 = 0; omega) (hsrc := by rw [hsub]; rfl)
        (hv := sv_readReg h493) (hsv := storeValue_of_bytes rfl)]
      intro h; cases h
    · rw [tmpl_store_sharedSym_vec hc Cert.Shard1.code_store_9
        (haddr := sv_wrap (sb := L.sharedBase) (off := 212992) (by decide) (by omega))
        (hal := by change (L.sharedBase + 212992) % 8 = 0; omega) (hsrc := by rw [hsub]; rfl)
        (hv := sv_readReg h487) (hsv := storeValue_of_bytes rfl)]
      intro h; cases h

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict

end

end
