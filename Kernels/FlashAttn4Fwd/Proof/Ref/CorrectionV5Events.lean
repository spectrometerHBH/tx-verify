-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOpsRun
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths8
import Lemmas.V5.Arith
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Tma
import Tactics.PccClose
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths9
import Mathlib.Tactic.IntervalCases
import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.ThreadKit

public section

/-! # Event shapes and register projections of the correction warps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction

section
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState} {e : Event}
  {o : Option TState} {ins : Instr}

/-- A register fact of a list the register file satisfies. -/
theorem holds_mem {R : Nat → Option Value} : ∀ {l : List (Nat × Value)} {r : Nat} {v : Value},
    Holds R l → (r, v) ∈ l → R r = some v
  | [], _, _, _, h => by cases h
  | (k, w) :: l, r, v, ⟨hk, hl⟩, h => by
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hk
    · exact holds_mem hl h

/-- A register of a state of `d`, read off `regsOf`. -/
theorem atD_reg {d : D} (h : AtD L g d t) {r : Nat} {v : Value} (hm : (r, v) ∈ regsOf L g d) :
    t.regs r = some v :=
  holds_mem h.2.2.2.2 hm

/-- Read a register of the site's register list. -/
macro "regv" h:term:max r:term:max v:term:max : term => `(atD_reg (r := $r) (v := $v) $h (by
  simp [regsOf, entryRegs, headRegs, setupRegs, itemRegs, tripRegs, innerRegs]))

theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

theorem kOf_lt (L : Launch) (g : Nat) : kOf L g < 4 := Nat.mod_lt _ (by decide)

theorem ev_readBits_word {r x : Nat} (hr : t.regs r = some (b32 x)) (hx : x < 2 ^ 32) :
    readBits L g t 32 (.reg r) = .ok (BitVec.ofNat 64 x) := readBits_b32 hr hx

/-- `bar.sync r, 64` with `r` holding `id < 16`. -/
theorem ev_barReg (hpre : Pre P L mem0) {pc r id : Nat}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .barSyncN (.reg r) (.imm 64) true⟩)
    (hr : t.regs r = some (b32 id)) (hid : id < 16)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e o) :
    e = ⟨pc, .bar id (some 64) .sync⟩ := by
  obtain ⟨he, -⟩ := site_bar_sync_n hc hcode (ev_readBits_word hr (by omega))
    (by simp only [BitVec.toNat_ofNat]; omega) (readBits_imm (by decide)) (by decide) hf
  rw [he, hpre.block]
  simp only [BitVec.toNat_ofNat]
  congr
  · omega

theorem ev_wrap0 {a : Nat} (h : a < 2 ^ 32) : wrapAddr 32 (BitVec.ofNat 64 a) 0 = a := by
  rw [wrapAddr, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    PTX.V5.Arith.truncBits_toNat, BitVec.toNat_ofNat]
  omega

/-- An arrival of one on the leader CTA's barrier at `off`, through its `mapa` pointer. -/
theorem ev_arriveLead (hpre : Pre P L mem0) (hg : g < L.threads) {pc r c off : Nat}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .mbarArrive r 0 (.imm 0) (.reg c) true true .cta none⟩)
    (hr : t.regs r = some (leadPtr L g off)) (hcnt : t.regs c = some (b32 1))
    (hoff : off < 1024) (h8 : off % 8 = 0)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e o) :
    e.pc = pc ∧ ∃ rel sc, e.kind = .arrive (leadLoc L g off) 0 1 rel sc := by
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have hcta : g / L.block < L.grid := cta_lt hg
  have hgr := hpre.grid
  have hcl := hpre.cluster
  have hv := hpre.oneDimLaunch.1
  have hm := mbarAt_clusterPtr (L := L) (g := g) (t := t) (base := r)
    (cta := 2 * (g / L.block / 2)) (ptrOff := BitVec.ofNat 64 (L.sharedBase + off)) (off := 0)
    hr hg (by omega)
    (by simp only [Launch.oneDim_clusterOfCta hv, hcl]; omega)
    (by simp only [BitVec.toNat_ofNat]; omega)
    (by rw [ev_wrap0 (by omega)]; omega)
  obtain ⟨sc, he, -⟩ := site_mbar_arrive_at hc hcode (by simpa using hm)
    (readBits_imm (n := 0) (by decide)) (ev_readBits_word hcnt (by decide)) hf
  refine ⟨by rw [he], true, sc, ?_⟩
  rw [he]
  rw [ev_wrap0 (by omega)]
  rfl

/-- An arrival of one on the thread's CTA's barrier at `off`, with a state destination. -/
theorem ev_arriveOwn (hpre : Pre P L mem0) {pc r c off : Nat} {st : Option Nat}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .mbarArrive r 0 (.imm 0) (.reg c) false true .cta st⟩)
    (hr : t.regs r = some (b32 (sb L + off))) (hcnt : t.regs c = some (b32 1))
    (hoff : off < 1024) (h8 : off % 8 = 0)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e o) :
    e.pc = pc ∧ ∃ rel sc, e.kind = .arrive (ownLoc L g off) 0 1 rel sc := by
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have hm := mbarLoc_b32 (L := L) (g := g) hr (by simp only [sb]; omega)
    (by simp only [sb]; omega)
  obtain ⟨sc, he, -⟩ := site_mbar_arrive_at (cluster := false) hc hcode (by simpa using hm)
    (readBits_imm (n := 0) (by decide)) (ev_readBits_word hcnt (by decide)) hf
  exact ⟨by rw [he], true, sc, by rw [he]; rfl⟩

/-- A poll of the thread's CTA's barrier at `off` with the parity `x % 2` a register holds. -/
theorem ev_waitOwn (hpre : Pre P L mem0) {pc p r q off x : Nat}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .mbarWait p r 0 (.reg q) true .cta⟩)
    (hr : t.regs r = some (b32 (sb L + off))) (hq : t.regs q = some (b32 (x % 2)))
    (hoff : off < 1024) (h8 : off % 8 = 0)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e o) :
    e.pc = pc ∧ ∃ ok acq sc, e.kind = .wait (ownLoc L g off) (x % 2) ok acq sc := by
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have hm := mbarLoc_b32 (L := L) (g := g) hr (by simp only [sb]; omega)
    (by simp only [sb]; omega)
  obtain ⟨ok, sc, he, -⟩ := site_mbar_wait_at hc hcode hm
    (ev_readBits_word hq (by omega)) hf
  refine ⟨by rw [he], ok, true, sc, ?_⟩
  rw [he]
  simp only [BitVec.toNat_ofNat]
  have : x % 2 % 2 ^ 64 = x % 2 := Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.mod_mod]
  rfl

theorem ev_sync (hpre : Pre P L mem0) (st : Fin 2) (gen : Gen) {d : D} (hs : d.site = .sync st gen)
    (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  have hk := kOf_lt L g
  obtain rfl | rfl := fin2_cases st <;> cases gen
  · rw [ev_barReg hpre hc Cert.Shard7.code_bar_12 (regv hat rBar0 (b32 (kOf L g + 3))) (by omega)
      hf]
    exact ⟨rfl, rfl⟩
  · rw [ev_barReg hpre hc Cert.Shard7.code_bar_14 (regv hat rBar0 (b32 (kOf L g + 3))) (by omega)
      hf]
    exact ⟨rfl, rfl⟩
  · rw [ev_barReg hpre hc Cert.Shard8.code_bar_16 (regv hat rBar0 (b32 (kOf L g + 3))) (by omega)
      hf]
    exact ⟨rfl, rfl⟩
  · rw [ev_barReg hpre hc Cert.Shard7.code_bar_13 (regv hat rBar1 (b32 (kOf L g + 7))) (by omega)
      hf]
    exact ⟨rfl, by simp⟩
  · rw [ev_barReg hpre hc Cert.Shard7.code_bar_15 (regv hat rBar1 (b32 (kOf L g + 7))) (by omega)
      hf]
    exact ⟨rfl, by simp⟩
  · rw [ev_barReg hpre hc Cert.Shard8.code_bar_17 (regv hat rBar1 (b32 (kOf L g + 7))) (by omega)
      hf]
    exact ⟨rfl, by simp⟩

theorem ev_free (hpre : Pre P L mem0) (hg : g < L.threads) (st : Fin 2) {d : D}
    (hs : d.site = .free st) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  obtain rfl | rfl := fin2_cases st
  · exact ev_arriveLead hpre hg hc Cert.Shard7.code_mbarArrive_14
      (regv hat rLead144 (leadPtr L g 144)) (regv hat rPh1 (b32 1)) (by decide) (by decide) hf
  · exact ev_arriveLead hpre hg hc Cert.Shard7.code_mbarArrive_15
      (regv hat rLead152 (leadPtr L g 152)) (regv hat rPh1 (b32 1)) (by decide) (by decide) hf

theorem ev_oFree (hpre : Pre P L mem0) (hg : g < L.threads) (st : Fin 2) (fin : Bool) {d : D}
    (hs : d.site = .oFree st fin) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  obtain rfl | rfl := fin2_cases st <;> cases fin
  · exact ev_arriveLead hpre hg hc Cert.Shard7.code_mbarArrive_17
      (regv hat rLead144 (leadPtr L g 144)) (regv hat (rOneT 0) (b32 1)) (by decide) (by decide)
      hf
  · exact ev_arriveLead hpre hg hc Cert.Shard8.code_mbarArrive_23
      (regv hat rLead144 (leadPtr L g 144)) (regv hat rOneF (b32 1)) (by decide) (by decide) hf
  · exact ev_arriveLead hpre hg hc Cert.Shard8.code_mbarArrive_19
      (regv hat rLead152 (leadPtr L g 152)) (regv hat (rOneT 1) (b32 1)) (by decide) (by decide)
      hf
  · exact ev_arriveLead hpre hg hc Cert.Shard9.code_mbarArrive_26
      (regv hat rLead152 (leadPtr L g 152)) (regv hat rOneF (b32 1)) (by decide) (by decide) hf

theorem ev_credit (hpre : Pre P L mem0) (c : Fin 6) {d : D}
    (hs : d.site = .credit c) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  fin_cases c
  · exact ev_arriveOwn hpre hc Cert.Shard7.code_mbarArrive_16 (regv hat rB240 (b32 (sb L + 240)))
      (regv hat rOne0 (b32 1)) (by decide) (by decide) hf
  · exact ev_arriveOwn hpre hc Cert.Shard7.code_mbarArrive_18 (regv hat rB248 (b32 (sb L + 248)))
      (regv hat (rOneT 0) (b32 1)) (by decide) (by decide) hf
  · exact ev_arriveOwn hpre hc Cert.Shard8.code_mbarArrive_20 (regv hat rB240 (b32 (sb L + 240)))
      (regv hat (rOneT 1) (b32 1)) (by decide) (by decide) hf
  · exact ev_arriveOwn hpre hc Cert.Shard8.code_mbarArrive_21 (regv hat rB248 (b32 (sb L + 248)))
      (regv hat rOneF (b32 1)) (by decide) (by decide) hf
  · exact ev_arriveOwn hpre hc Cert.Shard8.code_mbarArrive_22 (regv hat rB240 (b32 (sb L + 240)))
      (regv hat rOneF (b32 1)) (by decide) (by decide) hf
  · exact ev_arriveOwn hpre hc Cert.Shard8.code_mbarArrive_25 (regv hat rB248 (b32 (sb L + 248)))
      (regv hat rOneF (b32 1)) (by decide) (by decide) hf

theorem ev_staged (hpre : Pre P L mem0) (st : Fin 2) {d : D}
    (hs : d.site = .staged st) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  obtain rfl | rfl := fin2_cases st
  · exact ev_arriveOwn hpre hc Cert.Shard8.code_mbarArrive_24 (regv hat rB256 (b32 (sb L + 256)))
      (regv hat rOneF (b32 1)) (by decide) (by decide) hf
  · exact ev_arriveOwn hpre hc Cert.Shard9.code_mbarArrive_27 (regv hat rB264 (b32 (sb L + 264)))
      (regv hat rOneF (b32 1)) (by decide) (by decide) hf

theorem ev_oWait (hpre : Pre P L mem0) (st : Fin 2) {d : D}
    (hs : d.site = .oWait st) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  obtain rfl | rfl := fin2_cases st
  · exact ev_waitOwn hpre hc Cert.Shard8.code_mbarWait_36 (regv hat rB192 (b32 (sb L + 192)))
      (regv hat rPh0 (b32 (i % 2))) (by decide) (by decide) hf
  · exact ev_waitOwn hpre hc Cert.Shard8.code_mbarWait_38 (regv hat rB200 (b32 (sb L + 200)))
      (regv hat rPh0 (b32 (i % 2))) (by decide) (by decide) hf

theorem ev_fWait (hpre : Pre P L mem0) (st : Fin 2) {d : D}
    (hs : d.site = .fWait st) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  obtain rfl | rfl := fin2_cases st
  · exact ev_waitOwn hpre hc Cert.Shard8.code_mbarWait_37 (regv hat rB272 (b32 (sb L + 272)))
      (regv hat rPh1 (b32 ((i + 1) % 2))) (by decide) (by decide) hf
  · exact ev_waitOwn hpre hc Cert.Shard8.code_mbarWait_39 (regv hat rB280 (b32 (sb L + 280)))
      (regv hat rPh1 (b32 ((i + 1) % 2))) (by decide) (by decide) hf

theorem ev_tailWait (hpre : Pre P L mem0) {d : D}
    (hs : d.site = .tailWait) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  exact ev_waitOwn hpre hc Cert.Shard9.code_mbarWait_40 (regv hat rB280 (b32 (sb L + 280)))
    (regv hat rPh1 (b32 ((i + 1) % 2))) (by decide) (by decide) hf

theorem ev_setMaxReg {d : D}
    (hs : d.site = .setMaxReg) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  obtain ⟨inst, he, -⟩ := site_set_max_reg hc Cert.Shard7.code_setMaxReg_5 (by decide) hf
  rw [he]
  exact ⟨rfl, inst, rfl⟩

theorem ev_bar0 (hpre : Pre P L mem0) {d : D}
    (hs : d.site = .bar0) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  obtain ⟨he, -⟩ := site_bar_sync_n hc Cert.Shard7.code_bar_11 (readBits_imm (n := 2) (by decide))
    (by decide) (readBits_imm (n := 416) (by decide)) (by decide) hf
  rw [he, hpre.block]
  exact ⟨rfl, rfl⟩

theorem ev_barEnd (hpre : Pre P L mem0) {d : D}
    (hs : d.site = .barEnd) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  obtain ⟨he, -⟩ := site_bar_arrive hc Cert.Shard9.code_bar_18 (readBits_imm (n := 2) (by decide))
    (by decide) (readBits_imm (n := 416) (by decide)) (by decide) (by decide) hf
  rw [he, hpre.block]
  exact ⟨rfl, rfl⟩

theorem ev_exit {d : D}
    (hs : d.site = .exit) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  obtain ⟨he, -⟩ := site_ret hc Cert.Shard9.code_exit_0 hf
  rw [he]
  exact ⟨rfl, rfl⟩

theorem ev_fence (st : Fin 2) {d : D}
    (hs : d.site = .fence st) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  obtain rfl | rfl := fin2_cases st
  · obtain ⟨he, -⟩ := site_fence_proxy hc Cert.Shard8.code_fence_2 hf
    rw [he]
    exact ⟨rfl, rfl⟩
  · obtain ⟨he, -⟩ := site_fence_proxy hc Cert.Shard9.code_fence_3 hf
    rw [he]
    exact ⟨rfl, rfl⟩

theorem ev_rwait (hpre : Pre P L mem0) (st : Fin 2) {d : D}
    (hs : d.site = .rwait st) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  obtain rfl | rfl := fin2_cases st
  · obtain ⟨he, -⟩ := site_tc_wait_st hc Cert.Shard7.code_tc_51 hb hf
    rw [he]
    exact ⟨rfl, rfl⟩
  · obtain ⟨he, -⟩ := site_tc_wait_st hc Cert.Shard8.code_tc_68 hb hf
    rw [he]
    exact ⟨rfl, rfl⟩

theorem ev_vote (hpre : Pre P L mem0) (st : Fin 2) {d : D}
    (hs : d.site = .vote st) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  obtain rfl | rfl := fin2_cases st
  · obtain ⟨b, he, -⟩ := site_vote hc Cert.Shard7.code_vote_0 rfl (by decide) hb
      (regv hat (rLt 0) (.pred (ltOne aw))) hf
    rw [he]
    exact ⟨rfl, _, _, _, rfl⟩
  · obtain ⟨b, he, -⟩ := site_vote hc Cert.Shard7.code_vote_1 rfl (by decide) hb
      (regv hat (rLt 1) (.pred (ltOne aw))) hf
    rw [he]
    exact ⟨rfl, _, _, _, rfl⟩

/-- The load of the statistics word of stage `st` at `+332 + 512 st + 4 ρ`. -/
theorem ev_loadStat (hpre : Pre P L mem0) {pc d0 off : Nat} {a : MemAccess}
    (hc : kernel.code[pc]? = some ins) (hcode : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg rStat 32) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = false) (hoff : a.addr.off = (off : Int)) (hd : a.regs = [d0])
    (hw : a.elem.width = 32) (hoff' : off = 332 ∨ off = 844) (hsub : t.sub = 0)
    (hreg : t.regs rStat = some (b32 (sb L + 4 * rowOf L g)))
    (hf : Fires pc (eventTmpl asms L g t ins.op) e o) :
    e.pc = pc ∧ ∃ ac bs, e.kind = .rd ac bs ∧ ac.loc = ownLoc L g (off + 4 * rowOf L g) := by
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have hrow : rowOf L g < 128 := Nat.mod_lt _ (by decide)
  obtain ⟨bs, -, he, -⟩ := site_load_shared_vec hc hcode hr hs hb hk hsem hnc hoff hd hreg
    (by simp only [sb]; omega) (by rw [hw]; decide)
    (by rw [hw]; simp only [sb, List.length_singleton]; omega) hf
  refine ⟨by rw [he], _, bs, by rw [he], ?_⟩
  simp only [hsub, hw, ownLoc, sb, ctaOf]
  congr 1
  omega

theorem ev_ldA (hpre : Pre P L mem0) (st : Fin 2) {d : D}
    (hs : d.site = .ldA st) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  have hreg := regv hat rStat (b32 (sb L + 4 * rowOf L g))
  obtain rfl | rfl := fin2_cases st
  · obtain ⟨hp, ac, bs, h1, h2⟩ := ev_loadStat hpre hc Cert.Shard7.code_load_1 rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (.inl rfl) hat.2.1 hreg hf
    exact ⟨hp, ac, bs, h1, by rw [h2]; simp⟩
  · obtain ⟨hp, ac, bs, h1, h2⟩ := ev_loadStat hpre hc Cert.Shard7.code_load_2 rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (.inr rfl) hat.2.1 hreg hf
    exact ⟨hp, ac, bs, h1, by rw [h2]; simp⟩

theorem ev_ldL (hpre : Pre P L mem0) (st : Fin 2) {d : D}
    (hs : d.site = .ldL st) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  have hreg := regv hat rStat (b32 (sb L + 4 * rowOf L g))
  obtain rfl | rfl := fin2_cases st
  · obtain ⟨hp, ac, bs, h1, h2⟩ := ev_loadStat hpre hc Cert.Shard8.code_load_3 rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (.inl rfl) hat.2.1 hreg hf
    exact ⟨hp, ac, bs, h1, by rw [h2]; simp⟩
  · obtain ⟨hp, ac, bs, h1, h2⟩ := ev_loadStat hpre hc Cert.Shard8.code_load_4 rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (.inr rfl) hat.2.1 hreg hf
    exact ⟨hp, ac, bs, h1, by rw [h2]; simp⟩

/-! ### The Tensor Memory sites -/

/-- The instruction at `pc` is a sixteen-register `tcgen05.ld.32x32b` from the address in `ta`. -/
@[expose] def ldAtB (pc ta : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .tcLd ds ta' .s32x32b none⟩ => ta' == ta && ds.length == 16
  | _ => false

theorem ldAtB_spec {pc ta : Nat} (h : ldAtB pc ta = true) :
    ∃ ds, ds.length = 16 ∧ kernel.code[pc]? = some ⟨none, .tcLd ds ta .s32x32b none⟩ := by
  unfold ldAtB at h
  split at h
  · rename_i ds ta' hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨ds, h.2, by rw [hc, h.1]⟩
  · cases h

/-- The instruction at `pc` is a sixteen-register `tcgen05.st.32x32b` to the address in `ta`. -/
@[expose] def stAtB (pc ta : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .tcSt ta' ss .s32x32b⟩ =>
    ta' == ta && ss == (List.range 16).map fun k => .reg (regAt pc (1 + k))
  | _ => false

theorem stAtB_spec {pc ta : Nat} (h : stAtB pc ta = true) :
    kernel.code[pc]? = some ⟨none, .tcSt ta ((List.range 16).map fun k => .reg (regAt pc (1 + k)))
      .s32x32b⟩ := by
  unfold stAtB at h
  split at h
  · rename_i ta' ss hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [hc, h.1, h.2]
  · cases h

set_option maxRecDepth 100000 in
theorem ev_code_rld (st : Fin 2) (j : Fin 8) : ldAtB (Site.rld st j).pc (rTm st j) = true := by
  fin_cases st <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
theorem ev_code_fld (st : Fin 2) (j : Fin 8) : ldAtB (Site.fld st j).pc (rTm st j) = true := by
  fin_cases st <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
theorem ev_code_rst (st : Fin 2) (j : Fin 8) : stAtB (Site.rst st j).pc (rTm st j) = true := by
  fin_cases st <;> fin_cases j <;> decide +kernel

/-- A load the data-flow assumption selects has the implicit wait. -/
theorem ev_tcLdWait_of {pc : Nat} (h : Assumptions.tcLd.tcLdWait pc = true) :
    asms.any (·.tcLdWait pc) = true :=
  List.any_eq_true.mpr ⟨_, by simp [asms, Assumptions.all], h⟩

set_option maxRecDepth 100000 in
theorem ev_wait_rld (st : Fin 2) (j : Fin 8) :
    asms.any (·.tcLdWait (Site.rld st j).pc) = true := by
  apply ev_tcLdWait_of
  fin_cases st <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
theorem ev_wait_fld (st : Fin 2) (j : Fin 8) :
    asms.any (·.tcLdWait (Site.fld st j).pc) = true := by
  apply ev_tcLdWait_of
  fin_cases st <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
theorem ev_noWait_rst (st : Fin 2) (j : Fin 8) :
    asms.any (·.tcStWaitLd (Site.rst st j).pc) = false := by
  fin_cases st <;> fin_cases j <;> decide +kernel

/-- The Tensor Memory address of chunk `j` of stage `st` is in the setup's registers. -/
theorem ev_rTm_mem (st : Fin 2) (j : Fin 8) :
    (rTm st j, b32 (tmem L g (256 + 128 * st.val + 16 * j.val))) ∈ setupRegs L g := by
  fin_cases st <;> fin_cases j <;> simp [setupRegs]

theorem ev_tmem_lt (L : Launch) (g col : Nat) (h : col < 512) : tmem L g col < 2 ^ 32 := by
  have := kOf_lt L g
  simp only [tmem]
  omega

theorem ev_tmem_ok (L : Launch) (g col : Nat) (h : col < 512) :
    tcDataAddressOk L g .s32x32b (tmem L g col) = true := by
  have := kOf_lt L g
  have h1 : (2097152 * kOf L g + col) / 2 ^ 16 = 32 * kOf L g := by omega
  simp only [tcDataAddressOk, TcShape.splitOk, tmemLaneFieldOk, laneBase, tmem, h1,
    TcShape.lanes, kOf, tidOf]
  simp
  omega

theorem ev_rld (hpre : Pre P L mem0) (st : Fin 2) (j : Fin 8) {d : D}
    (hs : d.site = .rld st j) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  obtain ⟨ds, hl, hcode⟩ := ldAtB_spec (ev_code_rld st j)
  have hcol : 256 + 128 * st.val + 16 * j.val < 512 := by omega
  obtain ⟨vals, -, he, -⟩ := site_tc_ld_wait0 hc hcode (by rw [hat.1]; exact ev_wait_rld st j)
    hat.2.1 (fun _ => nofun) (by rw [hpre.block]) (atD_reg hat (List.mem_append_left _
      (List.mem_append_left _ (ev_rTm_mem st j)))) (ev_tmem_lt L g _ hcol) (by rw [hl]; rfl)
    (ev_tmem_ok L g _ hcol) hf
  rw [he]
  exact ⟨rfl, vals, rfl⟩

theorem ev_fld (hpre : Pre P L mem0) (st : Fin 2) (j : Fin 8) {d : D}
    (hs : d.site = .fld st j) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  obtain ⟨ds, hl, hcode⟩ := ldAtB_spec (ev_code_fld st j)
  have hcol : 256 + 128 * st.val + 16 * j.val < 512 := by omega
  obtain ⟨vals, -, he, -⟩ := site_tc_ld_wait0 hc hcode (by rw [hat.1]; exact ev_wait_fld st j)
    hat.2.1 (fun _ => nofun) (by rw [hpre.block]) (atD_reg hat (List.mem_append_left _
      (List.mem_append_left _ (ev_rTm_mem st j)))) (ev_tmem_lt L g _ hcol) (by rw [hl]; rfl)
    (ev_tmem_ok L g _ hcol) hf
  rw [he]
  exact ⟨rfl, vals, rfl⟩

theorem ev_rldW (st : Fin 2) (j : Fin 8) {d : D}
    (hs : d.site = .rldW st j) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  obtain ⟨ds, -, hcode⟩ := ldAtB_spec (ev_code_rld st j)
  obtain ⟨he, -⟩ := site_tc_ld_wait1 hc hcode (by rw [hat.1]; exact ev_wait_rld st j) hat.2.1 hf
  rw [he]
  exact ⟨rfl, rfl⟩

theorem ev_fldW (st : Fin 2) (j : Fin 8) {d : D}
    (hs : d.site = .fldW st j) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  obtain ⟨ds, -, hcode⟩ := ldAtB_spec (ev_code_fld st j)
  obtain ⟨he, -⟩ := site_tc_ld_wait1 hc hcode (by rw [hat.1]; exact ev_wait_fld st j) hat.2.1 hf
  rw [he]
  exact ⟨rfl, rfl⟩

/-! ### Value sizes of the stored words -/

/-- A value that, if a pair, is a pair of words. -/
@[expose] def PairOk (v : Value) : Prop := ∀ lo hi, v = .pair lo hi → lo.bytes = 4 ∧ hi.bytes = 4

/-- Both halves of a 64-bit split of such a value are words. -/
theorem ev_split_bytes {v : Value} (h : PairOk v) :
    (splitValue 64 v).1.bytes = 4 ∧ (splitValue 64 v).2.bytes = 4 := by
  cases v with
  | pair lo hi => exact h lo hi rfl
  | bits w x => exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

theorem ev_toValue_bytes (fmt : FloatFmt) (x : FVal) : (x.toValue fmt).bytes = fmt.bytes := by
  rcases x with neg | q | neg | p
  · cases neg <;> simp [FVal.toValue, Value.bytes]
  · rfl
  · simp [FVal.toValue, Value.bytes]
  · cases p <;> simp [FVal.toValue, Value.bytes]

theorem ev_erealValue_bytes (fmt : FloatFmt) (x : EReal) :
    (Assumption.erealValue fmt x).bytes = fmt.bytes := by
  unfold Assumption.erealValue
  split_ifs
  · exact ev_toValue_bytes fmt _
  · exact ev_toValue_bytes fmt _
  · rfl

theorem ev_toValue_notPair (fmt : FloatFmt) (x : FVal) : PairOk (x.toValue fmt) := by
  intro lo hi h
  rcases x with neg | q | neg | p
  · cases neg <;> simp [FVal.toValue] at h
  · simp [FVal.toValue] at h
  · simp [FVal.toValue] at h
  · cases p <;> simp [FVal.toValue] at h

/-- Every outcome of `mul.rn.f32x2` is a pair of words (or no pair). -/
theorem ev_mulE_pairOk {w c v : Value} (h : mulE w c = .ok v) : PairOk v := by
  unfold mulE PTX.V5.Step.idealOr at h
  cases hi : PTX.V5.Step.idealPair Assumption.mulEReal w c with
  | some r =>
    rw [hi, Option.getD_some] at h
    subst h
    unfold PTX.V5.Step.idealPair Assumption.bindRead at hi
    repeat' (first | split at hi | dsimp only at hi)
    all_goals (try (cases hi; done))
    cases hi
    intro lo hi' he
    cases he
    exact ⟨ev_erealValue_bytes .f32 _, ev_erealValue_bytes .f32 _⟩
  | none =>
    rw [hi, Option.getD_none] at h
    unfold coreFloat at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals (try (cases h; done))
    all_goals
      cases h
      first
        | exact ev_toValue_notPair _ _
        | (intro lo hi' he; cases he; exact ⟨ev_toValue_bytes .f32 _,
          ev_toValue_bytes .f32 _⟩)

theorem ev_rs_bytes (d : D) (q h : Nat) : (rs d q h).bytes = 4 := by
  have hp : PairOk (prodV d.o (rcPair d) q) := by
    unfold prodV okVal
    split
    · rename_i v hv
      exact ev_mulE_pairOk hv
    · intro lo hi h
      cases h
  unfold rs
  split_ifs
  · exact (ev_split_bytes hp).1
  · exact (ev_split_bytes hp).2

theorem ev_fw_bytes (d : D) (q : Nat) : (fw d q).bytes = 4 := by
  unfold fw PTX.V5.Domain.cvtPairV
  split
  · rename_i v hv
    unfold PTX.V5.Domain.cvtPairE PTX.V5.Domain.coreCvtPair at hv
    simp only [bind, Except.bind] at hv
    repeat' split at hv
    all_goals (try (cases hv; done))
    all_goals
      cases hv
      simp only [Value.bytes, ev_erealValue_bytes, ev_toValue_bytes]
      rfl
  · rfl

/-! ### The Tensor Memory stores and the staging stores -/

theorem ev_mapM_ok {ss : List Opnd}
    (h : ∀ o ∈ ss, ∃ r v, o = .reg r ∧ t.regs r = some v ∧ v.bytes = 4) :
    ∃ vals, ss.mapM (readValue L g t 32) = .ok vals ∧ vals.all (·.bytes = 4) = true := by
  induction ss with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons o os ih =>
    obtain ⟨r, v, rfl, hr, hb⟩ := h o List.mem_cons_self
    obtain ⟨vals, hm, ha⟩ := ih (fun o ho => h o (List.mem_cons_of_mem _ ho))
    refine ⟨v :: vals, ?_, ?_⟩
    · simp [List.mapM_cons, readValue, readReg, hr, hm, bind, Except.bind, pure, Except.pure]
    · simp [hb, ha]

theorem ev_rst (hpre : Pre P L mem0) (st : Fin 2) (j : Fin 8) {d : D}
    (hs : d.site = .rst st j) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  have hcode := stAtB_spec (ev_code_rst st j)
  have hcol : 256 + 128 * st.val + 16 * j.val < 512 := by omega
  obtain ⟨vals, hm, h4⟩ := ev_mapM_ok (L := L) (g := g) (t := t)
    (ss := (List.range 16).map fun k => .reg (regAt (Site.rst st j).pc (1 + k))) (by
      intro o ho
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ho
      have hk := List.mem_range.mp hk
      refine ⟨_, _, rfl, atD_reg hat ?_,
        ev_rs_bytes ⟨.rst st j, i, tt, aw, a, ol⟩ (k / 2) (k % 2)⟩
      simp only [regsOf, innerRegs]
      apply List.mem_append_right
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨⟨k / 2, by omega⟩, List.mem_finRange _,
        List.mem_map.mpr ⟨⟨k % 2, by omega⟩, List.mem_finRange _, ?_⟩⟩
      simp only [rRs, Prod.mk.injEq, and_true]
      congr 1
      omega)
  obtain ⟨he, -⟩ := site_tc_st hc hcode (by rw [hat.1]; exact ev_noWait_rst st j)
    (fun _ => nofun) (by rw [hpre.block]) (by rw [List.length_map, List.length_range]; rfl)
    (atD_reg hat (List.mem_append_left _ (List.mem_append_left _ (ev_rTm_mem st j))))
    (ev_tmem_lt L g _ hcol) (ev_tmem_ok L g _ hcol) hm h4 hf
  rw [he]
  exact ⟨rfl, vals, rfl⟩

/-- The four-element `st.shared.v4.b32 [base + off], {…}` at `pc`. -/
@[expose] def stvAcc (pc base off : Nat) : MemAccess :=
  { kind := .store, space := some (.shared .cta), sem := .weak, scope := none,
    elem := .int .b 32, vec := 4, ext := .same, nc := false, noftz := false,
    hints := ⟨none, none, none, none, none⟩, addr := ⟨.reg base 32, (off : Int)⟩, dsts := [],
    srcs := (List.range 4).map fun k => .reg (regAt pc (1 + k)), mmio := false }

@[expose] def stvAtB (pc base off : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .mem a⟩ => decide (a = stvAcc pc base off)
  | _ => false

theorem stvAtB_spec {pc base off : Nat} (h : stvAtB pc base off = true) :
    kernel.code[pc]? = some ⟨none, .mem (stvAcc pc base off)⟩ := by
  unfold stvAtB at h
  split at h
  · rename_i a hc
    rw [hc, of_decide_eq_true h]
  · cases h

/-- The staging chunk and offset of store `h` of chunk `j`. -/
abbrev fstC (j : Fin 8) (h : Fin 2) : Fin 8 := ⟨(2 * j.val + h.val) % 8, by omega⟩
abbrev fstOff (j : Fin 8) (h : Fin 2) : Nat := 16384 * ((2 * j.val + h.val) / 8)

set_option maxRecDepth 100000 in
theorem ev_code_fst (st : Fin 2) (j : Fin 8) (h : Fin 2) :
    stvAtB (Site.fst st j h 0).pc (rStg st (fstC j h)) (fstOff j h) = true := by
  fin_cases st <;> fin_cases j <;> fin_cases h <;> decide +kernel

theorem ev_rStg_mem (st : Fin 2) (c : Fin 8) :
    (rStg st c, b32 (stage L g st c.val)) ∈ setupRegs L g := by
  fin_cases st <;> fin_cases c <;> simp [setupRegs]

theorem ev_fst (hpre : Pre P L mem0) (st : Fin 2) (j : Fin 8) (h : Fin 2) (el : Fin 4) {d : D}
    (hs : d.site = .fst st j h el) (hat : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  have hpc : (Site.fst st j h el).pc = (Site.fst st j h 0).pc := rfl
  have hcode := stvAtB_spec (ev_code_fst st j h)
  rw [← hpc] at hcode
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have hk := kOf_lt L g
  have hln : lnOf L g < 32 := Nat.mod_lt _ (by decide)
  have hx : lnOf L g % 8 ^^^ (fstC j h).val < 2 ^ 3 :=
    Nat.xor_lt_two_pow (by omega) (by omega)
  have hreg := atD_reg hat (List.mem_append_left _ (List.mem_append_left _
    (ev_rStg_mem (L := L) (g := g) st (fstC j h))))
  have hq : (⟨(4 * h.val + el.val) / 4, by omega⟩ : Fin 2) = h := Fin.ext (by simp; omega)
  have hv := atD_reg hat (r := regAt (Site.fst st j h el).pc (1 + el.val))
    (v := fw ⟨.fst st j h el, i, tt, aw, a, ol⟩ (4 * h.val + el.val)) (by
      simp only [regsOf, innerRegs]
      apply List.mem_append_right
      refine List.mem_append_right _ (List.mem_map.mpr ⟨⟨4 * h.val + el.val, by omega⟩,
        List.mem_finRange _, ?_⟩)
      simp only [rFw, hq, Prod.mk.injEq, and_true]
      rw [hpc]
      congr 1
      omega)
  have hw32 : (DType.int IType.b 32).width = 32 := rfl
  have hx' : lnOf L g % 8 ^^^ (2 * j.val + h.val) % 8 < 2 ^ 3 := hx
  rcases site_store_shared_vec (off := fstOff j h) hc hcode rfl rfl rfl rfl rfl rfl rfl
    (by rw [hat.2.1]; simp [stvAcc, Site.sub, el.isLt])
    hreg (by unfold stage; simp only [sb, fstOff]; omega) (by simp [stvAcc, hw32])
    (by unfold stage; simp only [sb, fstOff, stvAcc, List.length_map, List.length_range, hw32]
        omega)
    hv hf with ⟨v', -, he, -⟩ | ⟨f, hsv, -, -⟩
  · rw [he]
    exact ⟨rfl, _, _, rfl⟩
  · rw [storeValue_of_bytes (by rw [ev_fw_bytes]; simp [stvAcc, hw32])] at hsv
    cases hsv

/-- **The event a correction state fires is the event of its site.** -/
theorem site_event (hpre : Pre P L mem0) (hg : g < L.threads) :
    Shape (machine L g) (Ev L g) := by
  intro d t ins e o hat _ hc hf
  change AtD L g d t at hat
  change kernel.code[d.site.pc]? = some ins at hc
  change Fires d.site.pc (eventTmpl asms L g t ins.op) e o at hf
  cases hs : d.site with
  | setMaxReg => exact ev_setMaxReg hs hc hf
  | bar0 => exact ev_bar0 hpre hs hc hf
  | free st => exact ev_free hpre hg st hs hat hc hf
  | sync st gen => exact ev_sync hpre st gen hs hat hc hf
  | credit c => exact ev_credit hpre c hs hat hc hf
  | ldA st => exact ev_ldA hpre st hs hat hc hf
  | vote st => exact ev_vote hpre st hs hat hc hf
  | rld st j => exact ev_rld hpre st j hs hat hc hf
  | rldW st j => exact ev_rldW st j hs hat hc hf
  | rst st j => exact ev_rst hpre st j hs hat hc hf
  | rwait st => exact ev_rwait hpre st hs hc hf
  | oFree st fin => exact ev_oFree hpre hg st fin hs hat hc hf
  | ldL st => exact ev_ldL hpre st hs hat hc hf
  | oWait st => exact ev_oWait hpre st hs hat hc hf
  | fWait st => exact ev_fWait hpre st hs hat hc hf
  | fld st j => exact ev_fld hpre st j hs hat hc hf
  | fldW st j => exact ev_fldW st j hs hat hc hf
  | fst st j h el => exact ev_fst hpre st j h el hs hat hc hf
  | fence st => exact ev_fence st hs hc hf
  | staged st => exact ev_staged hpre st hs hat hc hf
  | tailWait => exact ev_tailWait hpre hs hat hc hf
  | barEnd => exact ev_barEnd hpre hs hc hf
  | exit => exact ev_exit hs hc hf

/-- **The correction role's entry**: the prologue's hand-off is a state of `start`. -/
theorem entry {t : TState} (he : Entry L g .corr t) :
    (machine L g).AtD start t ∧ (machine L g).inv start := by
  refine ⟨⟨he.pc, he.sub, he.acc, he.fault, ?_⟩, ?_⟩
  · have hb := he.base
    have htot := he.tot 3907 rfl
    simp only [regsOf, entryRegs, Holds, and_true]
    refine ⟨hb.warp, ?_, hb.lead, hb.bar240, hb.sk, hb.bar256, hb.bar192, hb.bar272, htot, ?_⟩
    · rw [hb.smem]
      rfl
    · rw [hb.cluster, work]
      simp
  · constructor <;> simp [Site.inItem, Site.inTrip, Site.rescale]

/-- `site_event` in the argument order of the Flow-based tree, over the V5 `AtD`. -/
theorem site_event' (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {u : TState}
    (hi : Inv L g d) (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Ev L g d e :=
  site_event hpre hg (d := d) h hi hc hf

/-- No site's event is undefined behaviour. -/
theorem ev_not_ub {d : D} {pc : Nat} {f : Fault} (h : Ev L g d ⟨pc, .ub f⟩) : False := by
  obtain ⟨-, h⟩ := h
  cases hs : d.site <;> simp [hs] at h

/-- **Every correction site has a template that excludes undefined behaviour.** -/
theorem tmplOk (hpre : Pre P L mem0) (hg : g < L.threads) : (machine L g).TmplOk :=
  fun d t _ hat hi hc f htm => ev_not_ub (site_event hpre hg (d := d) (o := none) hat hi hc
    (by rw [htm]; exact ⟨rfl, rfl⟩))

/-! ### Register projections of the states -/

/-- At a site inside an item the registers are the setup's, the item's and the site's. -/
theorem regsOf_inItem {d : D} (h : d.site.inItem = true) :
    regsOf L g d = setupRegs L g ++ itemRegs L g d.i ++ innerRegs L d := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  cases s <;> simp_all [Site.inItem, regsOf]

/-- A setup register at a site inside an item. -/
theorem atD_setup {d : D} (h : AtD L g d t) (hin : d.site.inItem = true) {r : Nat} {v : Value}
    (hm : (r, v) ∈ setupRegs L g) : t.regs r = some v :=
  atD_reg h (by rw [regsOf_inItem hin]; exact List.mem_append_left _ (List.mem_append_left _ hm))

/-- An item register (work item, parities) at a site inside an item. -/
theorem atD_item {d : D} (h : AtD L g d t) (hin : d.site.inItem = true) {r : Nat} {v : Value}
    (hm : (r, v) ∈ itemRegs L g d.i) : t.regs r = some v :=
  atD_reg h (by rw [regsOf_inItem hin]; exact List.mem_append_left _ (List.mem_append_right _ hm))

/-- A register of the site at a site inside an item. -/
theorem atD_inner {d : D} (h : AtD L g d t) (hin : d.site.inItem = true) {r : Nat} {v : Value}
    (hm : (r, v) ∈ innerRegs L d) : t.regs r = some v :=
  atD_reg h (by rw [regsOf_inItem hin]; exact List.mem_append_right _ hm)

/-- The barriers and parities of the polls of the final part. -/
theorem atD_polls {d : D} (h : AtD L g d t) (hin : d.site.inItem = true) :
    t.regs rB192 = some (b32 (sb L + 192)) ∧ t.regs rB200 = some (b32 (sb L + 200)) ∧
    t.regs rB272 = some (b32 (sb L + 272)) ∧ t.regs rB280 = some (b32 (sb L + 280)) ∧
    t.regs rPh0 = some (b32 (d.i % 2)) ∧ t.regs rPh1 = some (b32 ((d.i + 1) % 2)) :=
  ⟨atD_setup h hin (by simp [setupRegs]), atD_setup h hin (by simp [setupRegs]),
    atD_setup h hin (by simp [setupRegs]), atD_setup h hin (by simp [setupRegs]),
    atD_item h hin (by simp [itemRegs]), atD_item h hin (by simp [itemRegs])⟩

/-- The barriers, counts and arrival pointers of an item's sites. -/
theorem atD_bars {d : D} (h : AtD L g d t) (hin : d.site.inItem = true) :
    t.regs rLead144 = some (leadPtr L g 144) ∧ t.regs rLead152 = some (leadPtr L g 152) ∧
    t.regs rBar0 = some (b32 (kOf L g + 3)) ∧ t.regs rBar1 = some (b32 (kOf L g + 7)) ∧
    t.regs rB240 = some (b32 (sb L + 240)) ∧ t.regs rB248 = some (b32 (sb L + 248)) ∧
    t.regs rB256 = some (b32 (sb L + 256)) ∧ t.regs rB264 = some (b32 (sb L + 264)) ∧
    t.regs rStat = some (b32 (sb L + 4 * rowOf L g)) :=
  ⟨atD_setup h hin (by simp [setupRegs]), atD_setup h hin (by simp [setupRegs]),
    atD_setup h hin (by simp [setupRegs]), atD_setup h hin (by simp [setupRegs]),
    atD_setup h hin (by simp [setupRegs]), atD_setup h hin (by simp [setupRegs]),
    atD_setup h hin (by simp [setupRegs]), atD_setup h hin (by simp [setupRegs]),
    atD_setup h hin (by simp [setupRegs])⟩

/-- The Tensor Memory address of chunk `j` of stage `st` at a site inside an item. -/
theorem atD_tmem {d : D} (h : AtD L g d t) (hin : d.site.inItem = true) (st : Fin 2)
    (j : Fin 8) : t.regs (rTm st j) = some (b32 (tmem L g (256 + 128 * st.val + 16 * j.val))) :=
  atD_setup h hin (ev_rTm_mem st j)

/-- The staging address of chunk `c` of stage `st` at a site inside an item. -/
theorem atD_stage {d : D} (h : AtD L g d t) (hin : d.site.inItem = true) (st : Fin 2)
    (c : Fin 8) : t.regs (rStg st c) = some (b32 (stage L g st c.val)) :=
  atD_setup h hin (ev_rStg_mem st c)

/-- The halves of the products a rescale store reads. -/
theorem atD_rst {d : D} (h : AtD L g d t) {st : Fin 2} {j : Fin 8} (hs : d.site = .rst st j)
    (q : Fin 8) (hh : Fin 2) : t.regs (rRs st j q hh) = some (rs d q.val hh.val) := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  refine atD_reg h ?_
  simp only [regsOf, innerRegs]
  apply List.mem_append_right
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨q, List.mem_finRange _,
    List.mem_map.mpr ⟨hh, List.mem_finRange _, rfl⟩⟩

/-- The half-precision words a staging store reads. -/
theorem atD_fw {d : D} (h : AtD L g d t) {st : Fin 2} {j : Fin 8} {hh : Fin 2} {el : Fin 4}
    (hs : d.site = .fst st j hh el) (q : Fin 8) : t.regs (rFw st j q) = some (fw d q.val) := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  refine atD_reg h ?_
  simp only [regsOf, innerRegs]
  apply List.mem_append_right
  exact List.mem_append_right _ (List.mem_map.mpr ⟨q, List.mem_finRange _, rfl⟩)

/-- The barrier and parity of the tail's drain. -/
theorem atD_tail {d : D} (h : AtD L g d t) (hs : d.site = .tailWait) :
    t.regs rB280 = some (b32 (sb L + 280)) ∧ t.regs rPh1 = some (b32 ((d.i + 1) % 2)) := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  exact ⟨regv h rB280 (b32 (sb L + 280)), regv h rPh1 (b32 ((i + 1) % 2))⟩

/-- The vote's comparison at a vote. -/
theorem atD_vote {d : D} (h : AtD L g d t) {st : Fin 2} (hs : d.site = .vote st) :
    t.regs (rLt st) = some (.pred (ltOne d.aw)) := by
  obtain ⟨s, i, tt, aw, a, ol⟩ := d
  simp only at hs
  subst hs
  exact regv h (rLt st) (.pred (ltOne aw))

end

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Correction
