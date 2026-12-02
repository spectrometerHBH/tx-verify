-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftStrict
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoftOpen
public import Kernels.TmlFa4Fwd.Proof.Ref.LocalUb
public import Kernels.TmlFa4Fwd.Proof.Ref.FactsSched
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tc
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

public section

/-! # The softmax lanes' freedom from undefined behaviour (`Ref/SoftStrictSites.lean`)

The control sites of the softmax code make no undefined behaviour under the carried invariant
`SoftStrict.QS` (`softSiteC_all`), which with the strict landings of `Ref/SoftStrict.lean` gives
the softmax role's `NoUb.RoleNoUb` (`LocalUb.SoftNoUb.roleNoUb_softmax_all`). -/

-- ===== SC =====
/-! # The softmax control sites fire no undefined behaviour under `QS` -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax PTX.Kernels.TmlFa4Fwd.Proof.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32 PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}


/-! ## Alignment and address helpers -/

private theorem al_add {a b : BitVec 64} (ha : a.toNat % 4 = 0) (hb : b.toNat % 4 = 0) :
    (a + b).toNat % 4 = 0 := by
  rw [BitVec.toNat_add]; omega

private theorem al_trunc {x : BitVec 64} (h : x.toNat % 4 = 0) (w : Nat) (hw : 2 ≤ w) :
    (truncBits w x).toNat % 4 = 0 := by
  simp only [truncBits, BitVec.toNat_ofNat]
  have h4 : 4 ∣ 2 ^ w := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
    exact ⟨2 ^ k, by rw [pow_add]; ring⟩
  have h64 : 4 ∣ 2 ^ 64 := ⟨2 ^ 62, by norm_num⟩
  rw [Nat.mod_mod_of_dvd _ h64, Nat.mod_mod_of_dvd _ h4]; exact h

private theorem al_ofNat {n : Nat} (h : n % 4 = 0) : (BitVec.ofNat 64 n).toNat % 4 = 0 := by
  simp only [BitVec.toNat_ofNat]; omega

private theorem al_ofInt4 (z : Int) : (BitVec.ofInt 64 (z * 4)).toNat % 4 = 0 := by
  simp only [BitVec.toNat_ofInt]
  omega

/-- A word address register `addrU base i` (unsigned index), with its offset. -/
private theorem addrU_al {base : Nat} (hb : base % 4 = 0) {i y : BitVec 64} {off : Int}
    (ho : off = 0 ∨ off = 4) (h : addrU base i = .bits 64 y) :
    (y + BitVec.ofInt 64 off).toNat % 4 = 0 := by
  simp only [addrU, Value.bits.injEq, true_and] at h
  subst h
  refine al_add (al_trunc (al_add (al_trunc (al_ofNat hb) 64 (by omega))
    (al_trunc (al_ofNat ?_) 64 (by omega))) 64 (by omega)) ?_
  · have : (i32 4).toNat = 4 := by decide
    rw [this]; omega
  · rcases ho with rfl | rfl <;> decide

/-- A word address register `addrS base i` (signed index), with its offset. -/
private theorem addrS_al {base : Nat} (hb : base % 4 = 0) {i y : BitVec 64} {off : Int}
    (ho : off = 0 ∨ off = 4) (h : addrS base i = .bits 64 y) :
    (y + BitVec.ofInt 64 off).toNat % 4 = 0 := by
  simp only [addrS, Value.bits.injEq, true_and] at h
  subst h
  have h4 : toSigned 32 (i32 4) = 4 := by decide
  refine al_add (al_trunc (al_add (al_trunc (al_ofNat hb) 64 (by omega))
    (al_trunc (al_trunc ?_ _ (by omega)) 64 (by omega))) 64 (by omega)) ?_
  · rw [h4]; exact al_ofInt4 _
  · rcases ho with rfl | rfl <;> decide

/-- The sub-step of a softmax site whose invariant forces the canonical (first) form. -/
private theorem sub0_of {d : Control.D} {t : TState} (hat : Control.AtD p L g d t)
    (hi : Control.Inv d) (hm : ∀ k acc, ¬ Control.midOk d.site k acc)
    (hb : ∀ b c, d.site ≠ .bld b c) : t.sub = 0 := by
  rw [hat.2.2.1]
  obtain ⟨s, v, k, acc⟩ := d
  simp only at hm hb ⊢
  have : (k = 0 ∧ acc = [] ∧ s.first = true) ∨ Control.midOk s k acc := by
    cases s <;> first | exact hi | exact absurd rfl (hb _ _)
  rcases this with ⟨rfl, -⟩ | h
  · rfl
  · exact absurd h (hm k acc)

/-! ## Shared vector loads -/

/-- **An aligned weak shared vector load of 32-bit elements fires no undefined behaviour.** -/
private theorem sharedV_noUb {pc b bw : Nat} {t : TState} {a : MemAccess} {e : Event}
    {o : Option TState} {x : BitVec 64}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = false) (hw : a.elem.width = 32) (hx : t.regs b = some (.bits 32 x))
    (hal : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 a.addr.off)).toNat %
      (4 * a.regs.length) = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) : ∀ f, e.kind ≠ .ub f := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc] at hf
  simp only [loadTmpl, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hf
  have heff : effAddr L g t .shared b a.addr.off = .ok ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 a.addr.off)).toNat⟩ := by
    simp [effAddr, sharedEffAddr, readReg, hx, readBits, bind, Except.bind, pure, Except.pure]
  rw [heff] at hf
  simp only [hw] at hf
  generalize hA : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 a.addr.off)).toNat = A at hf hal
  have hne : ¬ ((32 / 8 : Nat) = 0 ∨ A % (32 / 8 * a.regs.length) ≠ 0) := by
    simp only [show (32 / 8 : Nat) = 4 from rfl]; omega
  simp only [elemAcc, hne, ↓reduceIte, pure, Except.pure] at hf
  exact CorrSiteNoUb.noUb_of_read hf

/-- **A Bias chunk load at its exact address fires no undefined behaviour.** -/
private theorem bld_one_noUb (hp : Pre p L m) {pc base : Nat} {a : MemAccess} {t : TState}
    {e : Event} {o : Option TState} {x : BitVec 64} {off cc : Nat}
    (hr0 : a.rule = some .threadAccess) (hl : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg base 32) (hk : a.kind = .load) (hs : a.sem = .weak)
    (hnc : a.nc = false) (hoff : a.addr.off = (off : Int)) (hw32 : a.elem.width = 32)
    (hlen : a.regs.length = 4) (hreg : t.regs base = some (w32 x))
    (hval : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 (off : Int))).toNat =
      L.sharedBase + 166912 + 32768 * (Iface.warp L g / 4) + 16384 * (cc / 8) +
        128 * Iface.row L g + 16 * (cc % 8 ^^^ Iface.row L g % 8))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) : ∀ f, e.kind ≠ .ub f := by
  have hsb := hp.shared.1
  refine sharedV_noUb hr0 hl hb hk hs hnc hw32 hreg ?_ hf
  rw [hoff, hval, hlen]
  omega

private theorem noUb_barEnd (hp : Pre p L m) (l : Bool)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .barEnd l) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  rw [hs] at hc hf
  obtain ⟨he, -⟩ := site_bar_arrive hc Shard5.code_bar_13
    (readBits_imm (n := 2) (by decide)) (by decide)
    (readBits_imm (n := 416) (by decide)) (by decide) (by decide) hf
  rw [he] at hu; cases hu

private theorem noUb_pws (hp : Pre p L m) (r : Rd)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .pws r) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  rw [hs] at hc hf
  cases r
  · obtain ⟨_, he, -⟩ := site_warp_bar hc Shard4.code_bar_6 hm hmem hf
    rw [he] at hu; cases hu
  · obtain ⟨_, he, -⟩ := site_warp_bar hc Shard5.code_bar_9 hm hmem hf
    rw [he] at hu; cases hu
  · obtain ⟨_, he, -⟩ := site_warp_bar hc Shard5.code_bar_11 hm hmem hf
    rw [he] at hu; cases hu

private theorem noUb_pel (hp : Pre p L m) (r : Rd)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .pel r) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  rw [hs] at hc hf
  cases r
  · obtain ⟨_, _, he, -⟩ := site_elect hc Shard4.code_elect_58 hm hmem hf
    rw [he] at hu; cases hu
  · obtain ⟨_, _, he, -⟩ := site_elect hc Shard5.code_elect_59 hm hmem hf
    rw [he] at hu; cases hu
  · obtain ⟨_, _, he, -⟩ := site_elect hc Shard5.code_elect_60 hm hmem hf
    rw [he] at hu; cases hu

private theorem noUb_sldw (hp : Pre p L m) (c : Fin 4)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hi : Control.Inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .sldw c) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  simp only [Control.Inv, hs, Site.first, Control.midOk, Bool.false_eq_true, and_false,
    false_or] at hi
  have hsub1 : t.sub = 1 := by rw [hat.2.2.1, hi.1]; rfl
  have hwt : Assumptions.all.any (·.tcLdWait t.pc) = true := by
    rw [hat.1, hs, Assumptions.all_tcLdWait]; fin_cases c <;> kernel_rfl
  rw [hs] at hc hf
  fin_cases c
  · obtain ⟨he, -⟩ := site_tc_ld_wait1 hc Shard5.code_tc_35 hwt hsub1 hf
    rw [he] at hu; cases hu
  · obtain ⟨he, -⟩ := site_tc_ld_wait1 hc Shard5.code_tc_36 hwt hsub1 hf
    rw [he] at hu; cases hu
  · obtain ⟨he, -⟩ := site_tc_ld_wait1 hc Shard5.code_tc_37 hwt hsub1 hf
    rw [he] at hu; cases hu
  · obtain ⟨he, -⟩ := site_tc_ld_wait1 hc Shard5.code_tc_38 hwt hsub1 hf
    rw [he] at hu; cases hu

private theorem noUb_pwst (hp : Pre p L m) (r : Rd) (k : Fin 2)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .pwst r k) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  rw [hs] at hc hf
  cases r <;> fin_cases k
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_22)
    exact CorrSiteNoUb.tcWaitSt_noUb hb32 hf f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_24)
    exact CorrSiteNoUb.tcWaitSt_noUb hb32 hf f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_32)
    exact CorrSiteNoUb.tcWaitSt_noUb hb32 hf f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_34)
    exact CorrSiteNoUb.tcWaitSt_noUb hb32 hf f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_42)
    exact CorrSiteNoUb.tcWaitSt_noUb hb32 hf f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_44)
    exact CorrSiteNoUb.tcWaitSt_noUb hb32 hf f hu

private theorem noUb_word (hp : Pre p L m) (k : Epilogue.Scan)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hi : Control.Inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .word k) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  have hsub0 := sub0_of hat hi (fun _ _ => by simp [hs, Control.midOk]) (by simp [hs])
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  have hq4 := hp.alignment.2.2.2.2.2.2.2.2.1
  cases k
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_48)
    have hx := hsr.2.2
    rw [show dstAt 3109 = 7888 by decide +kernel] at hx
    exact CorrSiteNoUb.global_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx
      (addrU_al hq4 (.inl rfl) rfl) hf f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_49)
    have hx := hsr.2.2.2.2.2.2.2.2
    rw [show dstAt 3168 = 7890 by decide +kernel] at hx
    exact CorrSiteNoUb.global_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx
      (addrS_al hq4 (.inl rfl) rfl) hf f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_load_85)
    have hx := hsr.2.2.2.2
    rw [show dstAt 7620 = 8982 by decide +kernel] at hx
    exact CorrSiteNoUb.global_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx
      (addrU_al hq4 (.inl rfl) rfl) hf f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_load_86)
    have hx := hsr.2.2.2.2.2.2.2.2.2
    rw [show dstAt 7676 = 8984 by decide +kernel] at hx
    exact CorrSiteNoUb.global_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx
      (addrS_al hq4 (.inl rfl) rfl) hf f hu

private theorem noUb_q0 (hp : Pre p L m)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hi : Control.Inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .q0) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  have hsub0 := sub0_of hat hi (fun _ _ => by simp [hs, Control.midOk]) (by simp [hs])
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_50)
  have hx := hsr.2.2.2.2.2.1
  rw [show dstAt 3368 = 7892 by decide +kernel] at hx
  exact CorrSiteNoUb.global_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx
    (addrS_al hp.alignment.2.2.2.2.2.2.2.2.1 (.inl rfl) rfl) hf f hu

private theorem noUb_q1 (hp : Pre p L m)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hi : Control.Inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .q1) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  have hsub0 := sub0_of hat hi (fun _ _ => by simp [hs, Control.midOk]) (by simp [hs])
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_51)
  have hx := hsr.2.2.2.2.2.1
  rw [show dstAt 3368 = 7892 by decide +kernel] at hx
  exact CorrSiteNoUb.global_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx
    (addrS_al hp.alignment.2.2.2.2.2.2.2.2.1 (.inr rfl) rfl) hf f hu

private theorem noUb_uk (hp : Pre p L m)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hi : Control.Inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .uk) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  have hsub0 := sub0_of hat hi (fun _ _ => by simp [hs, Control.midOk]) (by simp [hs])
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_52)
  have hx := (hsr.2.2.2.2.2.2.2 trivial).2
  rw [show dstAt 3372 = 7893 by decide +kernel] at hx
  exact CorrSiteNoUb.global_load_noUb rfl rfl rfl rfl rfl rfl rfl rfl hsub0 hx
    (addrS_al hp.alignment.2.2.2.2.2.2.2.2.2.1 (.inl rfl) rfl) hf f hu

private theorem rBias1 : ∀ i : Fin 14, dstAt (3312 + 4 * i.val) = 2794 + 4 * i.val := by
  decide +kernel

private theorem rBias2 : ∀ i : Fin 14, dstAt (5049 + 4 * i.val) = 3982 + 4 * i.val := by
  decide +kernel

/-- **The first round's Bias loads fire no undefined behaviour.** -/
private theorem noUb_bldF (hp : Pre p L m) (hw : Iface.warp L g < 8) (c : Fin 16)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .bld false c) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  obtain ⟨-, -, ⟨-, -, -, -, -, -, h0, -, -, -, hB⟩, -⟩ := hsr
  rw [show dstAt 3302 = 2784 by decide +kernel] at h0
  replace hB : ∀ i : Fin 14, t.regs (2794 + 4 * i.val) =
      some (w32 (bAddr L g (bOffs.getD i.val 0))) := fun i => by
    rw [← rBias1]; exact hB i
  fin_cases c
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_53)
    exact bld_one_noUb hp (hf := hf) (off := 16384 * (0 / 8)) (cc := 0) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl h0 (BldL.bAddr0_hval hp hw (by decide) (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_54)
    have hr := hB ⟨13, by decide⟩
    rw [show bOffs.getD 13 0 = ((166912 + 16384 * (1 / 8) + 16 * (1 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 1) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_55)
    have hr := hB ⟨12, by decide⟩
    rw [show bOffs.getD 12 0 = ((166912 + 16384 * (2 / 8) + 16 * (2 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 2) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_56)
    have hr := hB ⟨11, by decide⟩
    rw [show bOffs.getD 11 0 = ((166912 + 16384 * (3 / 8) + 16 * (3 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 3) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_57)
    have hr := hB ⟨10, by decide⟩
    rw [show bOffs.getD 10 0 = ((166912 + 16384 * (4 / 8) + 16 * (4 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 4) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_58)
    have hr := hB ⟨9, by decide⟩
    rw [show bOffs.getD 9 0 = ((166912 + 16384 * (5 / 8) + 16 * (5 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 5) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_59)
    have hr := hB ⟨8, by decide⟩
    rw [show bOffs.getD 8 0 = ((166912 + 16384 * (6 / 8) + 16 * (6 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 6) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_60)
    have hr := hB ⟨7, by decide⟩
    rw [show bOffs.getD 7 0 = ((166912 + 16384 * (7 / 8) + 16 * (7 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 7) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_61)
    exact bld_one_noUb hp (hf := hf) (off := 16384 * (8 / 8)) (cc := 8) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl h0 (BldL.bAddr0_hval hp hw (by decide) (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_62)
    have hr := hB ⟨6, by decide⟩
    rw [show bOffs.getD 6 0 = ((166912 + 16384 * (9 / 8) + 16 * (9 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 9) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_63)
    have hr := hB ⟨5, by decide⟩
    rw [show bOffs.getD 5 0 = ((166912 + 16384 * (10 / 8) + 16 * (10 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 10) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_64)
    have hr := hB ⟨4, by decide⟩
    rw [show bOffs.getD 4 0 = ((166912 + 16384 * (11 / 8) + 16 * (11 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 11) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_65)
    have hr := hB ⟨3, by decide⟩
    rw [show bOffs.getD 3 0 = ((166912 + 16384 * (12 / 8) + 16 * (12 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 12) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_66)
    have hr := hB ⟨2, by decide⟩
    rw [show bOffs.getD 2 0 = ((166912 + 16384 * (13 / 8) + 16 * (13 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 13) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_67)
    have hr := hB ⟨1, by decide⟩
    rw [show bOffs.getD 1 0 = ((166912 + 16384 * (14 / 8) + 16 * (14 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 14) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_68)
    have hr := hB ⟨0, by decide⟩
    rw [show bOffs.getD 0 0 = ((166912 + 16384 * (15 / 8) + 16 * (15 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 15) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu

/-- **The Bias rounds' Bias loads fire no undefined behaviour.** -/
private theorem noUb_bldT (hp : Pre p L m) (hw : Iface.warp L g < 8) (c : Fin 16)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .bld true c) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hB, -, h0,
    -⟩⟩ := hsr
  replace h0 := h0 (by simp only [Site.pc, ↓reduceIte]; omega)
  rw [show dstAt 5188 = 4170 by decide +kernel] at h0
  replace hB : ∀ i : Fin 14, t.regs (3982 + 4 * i.val) =
      some (w32 (bAddr L g (bOffs.getD i.val 0))) := fun i => by
    rw [← rBias2]; exact hB i
  fin_cases c
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_69)
    exact bld_one_noUb hp (hf := hf) (off := 16384 * (0 / 8)) (cc := 0) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl h0 (BldL.bAddr0_hval hp hw (by decide) (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_70)
    have hr := hB ⟨13, by decide⟩
    rw [show bOffs.getD 13 0 = ((166912 + 16384 * (1 / 8) + 16 * (1 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 1) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_71)
    have hr := hB ⟨12, by decide⟩
    rw [show bOffs.getD 12 0 = ((166912 + 16384 * (2 / 8) + 16 * (2 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 2) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_72)
    have hr := hB ⟨11, by decide⟩
    rw [show bOffs.getD 11 0 = ((166912 + 16384 * (3 / 8) + 16 * (3 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 3) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_73)
    have hr := hB ⟨10, by decide⟩
    rw [show bOffs.getD 10 0 = ((166912 + 16384 * (4 / 8) + 16 * (4 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 4) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_74)
    have hr := hB ⟨9, by decide⟩
    rw [show bOffs.getD 9 0 = ((166912 + 16384 * (5 / 8) + 16 * (5 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 5) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_75)
    have hr := hB ⟨8, by decide⟩
    rw [show bOffs.getD 8 0 = ((166912 + 16384 * (6 / 8) + 16 * (6 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 6) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_76)
    have hr := hB ⟨7, by decide⟩
    rw [show bOffs.getD 7 0 = ((166912 + 16384 * (7 / 8) + 16 * (7 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 7) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_77)
    exact bld_one_noUb hp (hf := hf) (off := 16384 * (8 / 8)) (cc := 8) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl h0 (BldL.bAddr0_hval hp hw (by decide) (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_78)
    have hr := hB ⟨6, by decide⟩
    rw [show bOffs.getD 6 0 = ((166912 + 16384 * (9 / 8) + 16 * (9 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 9) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_79)
    have hr := hB ⟨5, by decide⟩
    rw [show bOffs.getD 5 0 = ((166912 + 16384 * (10 / 8) + 16 * (10 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 10) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_80)
    have hr := hB ⟨4, by decide⟩
    rw [show bOffs.getD 4 0 = ((166912 + 16384 * (11 / 8) + 16 * (11 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 11) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_81)
    have hr := hB ⟨3, by decide⟩
    rw [show bOffs.getD 3 0 = ((166912 + 16384 * (12 / 8) + 16 * (12 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 12) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_82)
    have hr := hB ⟨2, by decide⟩
    rw [show bOffs.getD 2 0 = ((166912 + 16384 * (13 / 8) + 16 * (13 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 13) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_83)
    have hr := hB ⟨1, by decide⟩
    rw [show bOffs.getD 1 0 = ((166912 + 16384 * (14 / 8) + 16 * (14 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 14) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_84)
    have hr := hB ⟨0, by decide⟩
    rw [show bOffs.getD 0 0 = ((166912 + 16384 * (15 / 8) + 16 * (15 % 8) : Nat) : Int)
      by decide] at hr
    exact bld_one_noUb hp (hf := hf) (off := 0) (cc := 15) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hr (BldL.bAddr_hval hp hw (by decide)) f hu


/-! ## Tensor Memory addresses -/

/-- The stage's Tensor Memory base of lane `T` of a 512-thread block. -/
private def tmT (T : Nat) : BitVec 64 :=
  or32 (sel (scmpi .gt .s (BitVec.ofNat 64 (T / 32)) 3) (i32 128) (i32 0))
    (andi (shl (truncBits 32 (BitVec.ofNat 64 T)) 16) 6291456)

private theorem tmT_tab : ∀ T : Fin 256,
    (truncBits 32 (tmT T.val)).toNat / 65536 = T.val / 32 % 4 * 32 ∧
    ∀ o ∈ ([32, 64, 80, 96, 112] : List Int),
      (truncBits 32 (ori (tmT T.val) o)).toNat / 65536 = T.val / 32 % 4 * 32 := by
  decide +kernel

private theorem tmS_T (hp : Pre p L m) : tmS L g = tmT (g % 512) := by
  simp only [tmS, tmT, stg, warpW, tidW, Launch.oneDim_tidOf hp.cluster.2.2, Dim3.get, hp.block]

private theorem tc_ok {x : BitVec 64} (h : (truncBits 32 x).toNat / 65536 = laneBase L g) :
    tcDataAddressOk L g .s32x32b (truncBits 32 x).toNat = true := by
  simp [tcDataAddressOk, TcShape.splitOk, tmemLaneFieldOk, TcShape.lanes, h]

private theorem tm0_ok (hp : Pre p L m) (hw : g % L.block / 32 < 8) :
    tcDataAddressOk L g .s32x32b (truncBits 32 (tmS L g)).toNat = true := by
  have hb := hp.block
  have hT : g % 512 < 256 := by rw [hb] at hw; omega
  refine tc_ok ?_
  rw [tmS_T hp, (tmT_tab ⟨g % 512, hT⟩).1]
  simp only [laneBase, hb]

private theorem tmo_ok (hp : Pre p L m) (hw : g % L.block / 32 < 8) {o : Int}
    (ho : o ∈ ([32, 64, 80, 96, 112] : List Int)) :
    tcDataAddressOk L g .s32x32b (truncBits 32 (ori (tmS L g) o)).toNat = true := by
  have hb := hp.block
  have hT : g % 512 < 256 := by rw [hb] at hw; omega
  refine tc_ok ?_
  rw [tmS_T hp, (tmT_tab ⟨g % 512, hT⟩).2 o ho]
  simp only [laneBase, hb]

/-! ## Typed sources -/

/-- A carried tag whose values are four bytes wide. -/
@[expose] def tag4 : Option VTag → Bool
  | some (.floatData .f32) | some (.float .f32) | some .floatOrNegInf | some (.bits 32) => true
  | _ => false

private theorem tag4_val {env : List (Nat × VTag)} {t : TState} {r : Nat} (ht : EnvTyped env t)
    (h : tag4 (env.lookup r) = true) : ∃ v, t.regs r = some v ∧ v.bytes = 4 := by
  cases hl : env.lookup r with
  | none => rw [hl] at h; cases h
  | some tg =>
    obtain ⟨v, hv, hs⟩ := ht r tg hl
    refine ⟨v, hv, ?_⟩
    rw [hl] at h
    cases tg with
    | floatData fmt =>
      cases fmt <;> simp [tag4] at h
      rcases hs with ⟨hb, -⟩ | rfl
      · exact hb
      · rfl
    | float fmt =>
      cases fmt <;> simp [tag4] at h
      obtain ⟨x, rfl⟩ := hs; rfl
    | floatOrNegInf => exact (negInfOrF32_bytes hs).1
    | bits w =>
      simp only [tag4] at h
      have hw : w = 32 := by revert h; split <;> simp_all
      subst hw
      obtain ⟨x, rfl⟩ := hs; rfl
    | _ => simp [tag4] at h

/-- The source registers at `pc` all carry four-byte tags. -/
@[expose] def srcOk (pc : Nat) (rs : List Nat) : Bool := rs.all fun x => tag4 ((qtS pc).lookup x)

private theorem srcOk_val {pc : Nat} {rs : List Nat} {t : TState} (ht : EnvTyped (qtS pc) t)
    (h : srcOk pc rs = true) : ∀ r ∈ rs, ∃ v, t.regs r = some v ∧ v.bytes = 4 := by
  intro r hr
  exact tag4_val ht (List.all_eq_true.mp h r hr)

private theorem mapM_bytes4 {t : TState} : ∀ rs : List Nat,
    (∀ r ∈ rs, ∃ v, t.regs r = some v ∧ v.bytes = 4) →
    ∃ vals, (rs.map Opnd.reg).mapM (readValue L g t 32) = .ok vals ∧
      vals.all (·.bytes = 4) = true
  | [], _ => ⟨[], rfl, rfl⟩
  | r :: rs, h => by
    obtain ⟨v, hv, hb⟩ := h r (by simp)
    obtain ⟨vs, hvs, hall⟩ := mapM_bytes4 rs (fun x hx => h x (by simp [hx]))
    refine ⟨v :: vs, ?_, ?_⟩
    · simp only [List.map_cons, List.mapM_cons, readValue, readReg, hv, hvs, bind, Except.bind,
        pure, Except.pure]
    · simp only [List.all_cons, hb, decide_true, Bool.true_and, hall]

/-! ## `tcgen05.st` -/

private theorem tcTmplSt_noUb {pc ta : Nat} {ss : List Opnd} {t : TState} {e : Event}
    {o : Option TState} {x : BitVec 64} {vals : List Value}
    (hr : t.regs ta = some (.bits 32 x)) (hb : L.block % 32 = 0)
    (hcnt : TcShape.s32x32b.countOk ss.length = true)
    (hok : tcDataAddressOk L g .s32x32b (truncBits 32 x).toNat = true)
    (hvs : ss.mapM (readValue L g t 32) = .ok vals) (h4 : vals.all (·.bytes = 4) = true)
    (hf : Fires pc (tcTmpl L g t (.tcSt ta ss .s32x32b)) e o) : ∀ f, e.kind ≠ .ub f := by
  simp only [tcTmpl, ofExec, TraceCorrSite.readBits_w32 hr, hb, hcnt, hok, hvs, h4, bind,
    Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hf
  intro f h
  simp only [Fires] at hf
  rw [hf.1] at h; cases h

/-- **A `tcgen05.st.32x32b` (with or without the load-wait hook) whose sources hold four-byte
values fires no undefined behaviour.** -/
private theorem tcSt_noUb' {pc ta : Nat} {ss : List Opnd} {rs : List Nat} {t : TState}
    {e : Event} {o : Option TState} {x : BitVec 64}
    (hr : t.regs ta = some (.bits 32 x)) (hb : L.block % 32 = 0)
    (hcnt : TcShape.s32x32b.countOk ss.length = true)
    (hok : tcDataAddressOk L g .s32x32b (truncBits 32 x).toNat = true)
    (hss : ss = rs.map Opnd.reg) (hregs : ∀ r ∈ rs, ∃ v, t.regs r = some v ∧ v.bytes = 4)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss .s32x32b)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  obtain ⟨vals, hvs, h4⟩ := mapM_bytes4 (L := L) (g := g) (t := t) rs hregs
  rw [← hss] at hvs
  cases hw : Assumptions.all.any (·.tcStWaitLd t.pc)
  · rw [eventTmpl_tcSt_noWait hw] at hf
    exact tcTmplSt_noUb hr hb hcnt hok hvs h4 hf
  · by_cases hs : t.sub = 0
    · rw [eventTmpl_tcSt_wait hw hs hb] at hf
      intro f h
      simp only [Fires] at hf
      rw [hf.1] at h; cases h
    · rw [eventTmpl_tcSt_afterWait hw hs] at hf
      obtain ⟨vals', hvs', h4'⟩ :=
        mapM_bytes4 (L := L) (g := g) (t := { t with sub := 0 }) rs hregs
      rw [← hss] at hvs'
      exact tcTmplSt_noUb (t := { t with sub := 0 }) hr hb hcnt hok hvs' h4' hf

/-- **The score loads fire no undefined behaviour.** -/
private theorem noUb_sldF (hp : Pre p L m) (hw : g % L.block / 32 < 8) (c : Fin 4)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hi : Control.Inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .sld .first c) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hsub0 := sub0_of hat hi (fun _ _ => by simp [hs, Control.midOk]) (by simp [hs])
  have hpc : t.pc = (Site.sld .first c).pc := by rw [hat.1, hs]
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  fin_cases c
  · obtain ⟨-, -, ⟨-, -, -, -, -, -, -, h, -⟩, -⟩ := hsr
    rw [show dstAt 3306 = 2788 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_15)
    exact CorrSiteNoUb.tcLd_noWait_noUb (by rw [hpc, Assumptions.all_tcLdWait]; decide) h
      hb32 (by decide) (tm0_ok hp hw) hf f hu
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, -, h, -⟩⟩ := hsr
    have h := h (by decide)
    rw [show dstAt 3445 = 2913 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_16)
    exact CorrSiteNoUb.tcLd_noWait_noUb (by rw [hpc, Assumptions.all_tcLdWait]; decide) h
      hb32 (by decide) (tmo_ok hp hw (by decide)) hf f hu
  · obtain ⟨-, -, ⟨-, -, -, -, -, -, -, -, h, -⟩, -⟩ := hsr
    rw [show dstAt 3307 = 2789 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_17)
    exact CorrSiteNoUb.tcLd_noWait_noUb (by rw [hpc, Assumptions.all_tcLdWait]; decide) h
      hb32 (by decide) (tmo_ok hp hw (by decide)) hf f hu
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩⟩ := hsr
    have h := h (by decide)
    rw [show dstAt 3480 = 2978 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_18)
    exact CorrSiteNoUb.tcLd_noWait_noUb (by rw [hpc, Assumptions.all_tcLdWait]; decide) h
      hb32 (by decide) (tmo_ok hp hw (by decide)) hf f hu

/-- **The score loads fire no undefined behaviour.** -/
private theorem noUb_sldB (hp : Pre p L m) (hw : g % L.block / 32 < 8) (c : Fin 4)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hi : Control.Inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .sld .bias c) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hsub0 := sub0_of hat hi (fun _ _ => by simp [hs, Control.midOk]) (by simp [hs])
  have hpc : t.pc = (Site.sld .bias c).pc := by rw [hat.1, hs]
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  fin_cases c
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, h, -⟩⟩ := hsr
    rw [show dstAt 5037 = 3970 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_25)
    exact CorrSiteNoUb.tcLd_noWait_noUb (by rw [hpc, Assumptions.all_tcLdWait]; decide) h
      hb32 (by decide) (tm0_ok hp hw) hf f hu
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [show dstAt 5039 = 3972 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_26)
    exact CorrSiteNoUb.tcLd_noWait_noUb (by rw [hpc, Assumptions.all_tcLdWait]; decide) h
      hb32 (by decide) (tmo_ok hp hw (by decide)) hf f hu
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [show dstAt 5040 = 3973 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_27)
    exact CorrSiteNoUb.tcLd_noWait_noUb (by rw [hpc, Assumptions.all_tcLdWait]; decide) h
      hb32 (by decide) (tmo_ok hp hw (by decide)) hf f hu
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [show dstAt 5038 = 3971 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_28)
    exact CorrSiteNoUb.tcLd_noWait_noUb (by rw [hpc, Assumptions.all_tcLdWait]; decide) h
      hb32 (by decide) (tmo_ok hp hw (by decide)) hf f hu

/-- **The score loads fire no undefined behaviour.** -/
private theorem noUb_sldP (hp : Pre p L m) (hw : g % L.block / 32 < 8) (c : Fin 4)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hi : Control.Inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .sld .plain c) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hsub0 := sub0_of hat hi (fun _ _ => by simp [hs, Control.midOk]) (by simp [hs])
  have hpc : t.pc = (Site.sld .plain c).pc := by rw [hat.1, hs]
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  fin_cases c
  · obtain ⟨-, -, -, ⟨-, -, -, h, -⟩⟩ := hsr
    rw [show dstAt 6666 = 5180 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_35)
    exact CorrSiteNoUb.tcLd_wait0_noUb (by rw [hpc, Assumptions.all_tcLdWait]; kernel_rfl)
      hsub0 h hb32 (by decide) (tm0_ok hp hw) hf f hu
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, h, -⟩⟩ := hsr
    rw [show dstAt 6668 = 5182 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_36)
    exact CorrSiteNoUb.tcLd_wait0_noUb (by rw [hpc, Assumptions.all_tcLdWait]; kernel_rfl)
      hsub0 h hb32 (by decide) (tmo_ok hp hw (by decide)) hf f hu
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [show dstAt 6669 = 5183 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_37)
    exact CorrSiteNoUb.tcLd_wait0_noUb (by rw [hpc, Assumptions.all_tcLdWait]; kernel_rfl)
      hsub0 h hb32 (by decide) (tmo_ok hp hw (by decide)) hf f hu
  · obtain ⟨-, -, -, ⟨-, -, -, -, h, -⟩⟩ := hsr
    rw [show dstAt 6667 = 5181 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_38)
    exact CorrSiteNoUb.tcLd_wait0_noUb (by rw [hpc, Assumptions.all_tcLdWait]; kernel_rfl)
      hsub0 h hb32 (by decide) (tmo_ok hp hw (by decide)) hf f hu

/-- **The P stores fire no undefined behaviour** once their sources carry four-byte tags. -/
private theorem noUb_pstF (hp : Pre p L m) (hw : g % L.block / 32 < 8) (q : Fin 4)
    (hsrc : srcOk (Site.pst .first q).pc (tsSrcs (Site.pst .first q).pc) = true)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hq : QS p g t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .pst .first q) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hpc : t.pc = (Site.pst .first q).pc := by rw [hat.1, hs]
  have hq1 : EnvTyped (qtS (Site.pst .first q).pc) t := hpc ▸ hq.1
  have hregs := srcOk_val hq1 hsrc
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  fin_cases q
  · obtain ⟨-, -, -, -, ⟨-, -, h, -⟩⟩ := hsr
    rw [show dstAt 3859 = 3223 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_19)
    exact tcSt_noUb' h hb32 (by decide) (tmo_ok hp hw (by decide)) (by decide +kernel)
      hregs hf f hu
  · obtain ⟨-, -, -, -, ⟨-, -, -, -, -, h, -⟩⟩ := hsr
    rw [show dstAt 3862 = 3226 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_20)
    exact tcSt_noUb' h hb32 (by decide) (tmo_ok hp hw (by decide)) (by decide +kernel)
      hregs hf f hu
  · obtain ⟨-, -, -, -, ⟨-, -, -, -, h, -⟩⟩ := hsr
    rw [show dstAt 3861 = 3225 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_21)
    exact tcSt_noUb' h hb32 (by decide) (tmo_ok hp hw (by decide)) (by decide +kernel)
      hregs hf f hu
  · obtain ⟨-, -, -, -, ⟨-, -, -, h, -⟩⟩ := hsr
    rw [show dstAt 3860 = 3224 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_23)
    exact tcSt_noUb' h hb32 (by decide) (tmo_ok hp hw (by decide)) (by decide +kernel)
      hregs hf f hu

/-- **The P stores fire no undefined behaviour** once their sources carry four-byte tags. -/
private theorem noUb_pstB (hp : Pre p L m) (hw : g % L.block / 32 < 8) (q : Fin 4)
    (hsrc : srcOk (Site.pst .bias q).pc (tsSrcs (Site.pst .bias q).pc) = true)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hq : QS p g t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .pst .bias q) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hpc : t.pc = (Site.pst .bias q).pc := by rw [hat.1, hs]
  have hq1 : EnvTyped (qtS (Site.pst .bias q).pc) t := hpc ▸ hq.1
  have hregs := srcOk_val hq1 hsrc
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  fin_cases q
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, hg, -⟩⟩ := hsr
    obtain ⟨h, -, -, -⟩ := hg (by decide)
    rw [show dstAt 6304 = 4821 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_29)
    exact tcSt_noUb' h hb32 (by decide) (tmo_ok hp hw (by decide)) (by decide +kernel)
      hregs hf f hu
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, hg, -⟩⟩ := hsr
    obtain ⟨-, -, -, h⟩ := hg (by decide)
    rw [show dstAt 6307 = 4824 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_30)
    exact tcSt_noUb' h hb32 (by decide) (tmo_ok hp hw (by decide)) (by decide +kernel)
      hregs hf f hu
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, hg, -⟩⟩ := hsr
    obtain ⟨-, -, h, -⟩ := hg (by decide)
    rw [show dstAt 6306 = 4823 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_31)
    exact tcSt_noUb' h hb32 (by decide) (tmo_ok hp hw (by decide)) (by decide +kernel)
      hregs hf f hu
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, hg, -⟩⟩ := hsr
    obtain ⟨-, h, -, -⟩ := hg (by decide)
    rw [show dstAt 6305 = 4822 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_33)
    exact tcSt_noUb' h hb32 (by decide) (tmo_ok hp hw (by decide)) (by decide +kernel)
      hregs hf f hu

/-- **The P stores fire no undefined behaviour** once their sources carry four-byte tags. -/
private theorem noUb_pstP (hp : Pre p L m) (hw : g % L.block / 32 < 8) (q : Fin 4)
    (hsrc : srcOk (Site.pst .plain q).pc (tsSrcs (Site.pst .plain q).pc) = true)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hq : QS p g t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .pst .plain q) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hpc : t.pc = (Site.pst .plain q).pc := by rw [hat.1, hs]
  have hq1 : EnvTyped (qtS (Site.pst .plain q).pc) t := hpc ▸ hq.1
  have hregs := srcOk_val hq1 hsrc
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  fin_cases q
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [show dstAt 6669 = 5183 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_39)
    exact tcSt_noUb' h hb32 (by decide) (tmo_ok hp hw (by decide)) (by decide +kernel)
      hregs hf f hu
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [show dstAt 6671 = 5185 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_40)
    exact tcSt_noUb' h hb32 (by decide) (tmo_ok hp hw (by decide)) (by decide +kernel)
      hregs hf f hu
  · obtain ⟨-, -, -, ⟨-, -, -, -, h, -⟩⟩ := hsr
    rw [show dstAt 6667 = 5181 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_41)
    exact tcSt_noUb' h hb32 (by decide) (tmo_ok hp hw (by decide)) (by decide +kernel)
      hregs hf f hu
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, h, -⟩⟩ := hsr
    rw [show dstAt 6670 = 5184 by decide +kernel] at h
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_43)
    exact tcSt_noUb' h hb32 (by decide) (tmo_ok hp hw (by decide)) (by decide +kernel)
      hregs hf f hu

/-! ## Statistics stores -/

private theorem statA_off_al (hp : Pre p L m) {off : Int} (ho : off = 368 ∨ off = 1392) :
    (truncBits 32 (truncBits 32 (statA L g) + BitVec.ofInt 64 off)).toNat % 4 = 0 := by
  have hal := Data.statA_al (g := g) hp
  generalize statA L g = x at hal ⊢
  rcases ho with rfl | rfl <;>
  · simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    norm_num
    omega

/-- **A statistics store whose source holds a four-byte value fires no undefined behaviour.** -/
private theorem st_noUb (hp : Pre p L m) {pc base src : Nat} {a : MemAccess} {t : TState}
    {e : Event} {o : Option TState} {v : Value}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg base 32) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hw : a.elem.width = 32) (hsrcs : a.srcs = [.reg src])
    (hoff : a.addr.off = 368 ∨ a.addr.off = 1392) (hsub : t.sub = 0)
    (hbase : t.regs base = some (w32 (statA L g))) (hv : t.regs src = some v)
    (h4 : v.bytes = 4)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) : ∀ f, e.kind ≠ .ub f := by
  refine CorrSiteNoUb.store_noUb hr hs hb hk hsem hw (loc := ⟨.shared, g / L.block,
    (truncBits 32 (truncBits 32 (statA L g) + BitVec.ofInt 64 a.addr.off)).toNat⟩) ?_ ?_
    (op := .reg src) ?_ (v := v) ?_ hf
  · simp [effAddr, sharedEffAddr, readReg, hbase, readBits, bind, Except.bind, pure, Except.pure]
  · rw [hsrcs, List.length_singleton, Nat.mul_one]
    exact statA_off_al hp hoff
  · rw [hsrcs, hsub]; rfl
  · simp only [readValue, readReg, hv, bind, Except.bind]
    exact storeValue_of_bytes h4

private theorem f1_bytes {v : Value} (h : XC.sat p v .f1) : v.bytes = 4 := by
  rcases h with ⟨x, rfl⟩ | rfl <;> rfl

/-- **The rescale-factor stores fire no undefined behaviour.** -/
private theorem noUb_stat (hp : Pre p L m) (pl : Bool)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hi : Control.Inv d) (hq : QS p g t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .stat pl) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hsub0 := sub0_of hat hi (fun _ _ => by simp [hs, Control.midOk]) (by simp [hs])
  have hpc : t.pc = (Site.stat pl).pc := by rw [hat.1, hs]
  have hx := hq.2
  rw [hpc] at hx
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  cases pl
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, h, -⟩⟩ := hsr
    have h := (h (by decide)).2
    rw [show dstAt 5681 = 4571 by decide +kernel] at h
    obtain ⟨v, hv, hc1⟩ := hx 1362 .f1 (by decide +kernel)
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_12)
    exact st_noUb hp rfl rfl rfl rfl rfl rfl rfl (.inl rfl) hsub0 h hv (f1_bytes hc1) hf f hu
  · obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩⟩ := hsr
    have h := h (by decide)
    rw [show dstAt 6889 = 5518 by decide +kernel] at h
    obtain ⟨v, hv, hc1⟩ := hx 1492 .f1 (by decide +kernel)
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_13)
    exact st_noUb hp rfl rfl rfl rfl rfl rfl rfl (.inl rfl) hsub0 h hv (f1_bytes hc1) hf f hu

/-- **The final row-sum and row-maximum stores fire no undefined behaviour** once their sources
carry four-byte tags. -/
private theorem noUb_fin (hp : Pre p L m) (k : Fin 2)
    (hsrc : srcOk 7614 [7257] = true ∧ srcOk 7615 [7256] = true)
    {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hi : Control.Inv d) (hq : QS p g t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .fin k) : ∀ f, e.kind ≠ .ub f := by
  intro f hu
  have hsub0 := sub0_of hat hi (fun _ _ => by simp [hs, Control.midOk]) (by simp [hs])
  have hpc : t.pc = (Site.fin k).pc := by rw [hat.1, hs]
  have hq1 := hq.1
  rw [hpc] at hq1
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  have h := hsr.2.2.2.2.1
  rw [show dstAt 7613 = 5814 by decide +kernel] at h
  rw [hs] at hc hf
  fin_cases k
  · obtain ⟨v, hv, h4⟩ := srcOk_val hq1 hsrc.1 7257 (by simp)
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_14)
    exact st_noUb hp rfl rfl rfl rfl rfl rfl rfl (.inl rfl) hsub0 h hv h4 hf f hu
  · obtain ⟨v, hv, h4⟩ := srcOk_val hq1 hsrc.2 7256 (by simp)
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_15)
    exact st_noUb hp rfl rfl rfl rfl rfl rfl rfl (.inr rfl) hsub0 h hv h4 hf f hu

/-- **The source tags the site obligation needs** (pst and fin sources carry four-byte tags in
`qtS`); decided once the generator counts a site's store sources as live. -/
@[expose] def SrcHyp : Prop :=
  (∀ r q, srcOk (Site.pst r q).pc (tsSrcs (Site.pst r q).pc) = true) ∧
    srcOk 7614 [7257] = true ∧ srcOk 7615 [7256] = true

/-- **No undefined behaviour at a softmax control site** under the carried invariant. -/
theorem siteNoUb (hp : Pre p L m) (hg : g < L.threads) (hw : g % L.block / 32 < 8)
    (hsrc : SrcHyp) {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t) (hi : Control.Inv d) (hq : QS p g t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∀ f, e.kind ≠ .ub f := by
  cases hs : d.site with
  | barEnd l => exact noUb_barEnd hp l hc hf hs
  | pws r => exact noUb_pws hp r hc hf hs
  | pel r => exact noUb_pel hp r hc hf hs
  | sldw c => exact noUb_sldw hp c hat hi hc hf hs
  | pwst r k => exact noUb_pwst hp r k hc hf hs
  | word k => exact noUb_word hp k hat hi hc hf hs
  | q0 => exact noUb_q0 hp hat hi hc hf hs
  | q1 => exact noUb_q1 hp hat hi hc hf hs
  | uk => exact noUb_uk hp hat hi hc hf hs
  | bld b c =>
    cases b
    · exact noUb_bldF hp hw c hat hc hf hs
    · exact noUb_bldT hp hw c hat hc hf hs
  | sld r c =>
    cases r
    · exact noUb_sldF hp hw c hat hi hc hf hs
    · exact noUb_sldB hp hw c hat hi hc hf hs
    · exact noUb_sldP hp hw c hat hi hc hf hs
  | pst r q =>
    cases r
    · exact noUb_pstF hp hw q (hsrc.1 _ q) hat hq hc hf hs
    · exact noUb_pstB hp hw q (hsrc.1 _ q) hat hq hc hf hs
    · exact noUb_pstP hp hw q (hsrc.1 _ q) hat hq hc hf hs
  | stat pl => exact noUb_stat hp pl hat hi hq hc hf hs
  | fin k => exact noUb_fin hp k hsrc.2 hat hi hq hc hf hs
  | _ =>
    intro f hu
    have hev := Control.shape hp hg hat hi hc hf
    simp [Control.Ev, hs, hu] at hev

/-- **`SoftSiteC` under `QS`.** -/
theorem softSiteC (hp : Pre p L m) (hsrc : SrcHyp) (hg : g < L.threads)
    (hw : g % L.block / 32 < 8) : SoftSiteC p L g (QS p g) := by
  intro c t ha hi hq f ho
  obtain ⟨ins, hc, hl, hgd⟩ := (Control.stepAtL hp hg hw c).site hi
  have hgd' : ins.guard = none := hgd
  have hc' : kernel.code[t.pc]? = some ins := by rw [ha.1]; exact hc
  rw [out_event ha.2.1 hc' (by rw [hgd']; rfl) hl] at ho
  have hT : eventTmpl Assumptions.all L g t ins.op = .ub f := Out.ev.inj ho
  have hf : Fires c.site.pc (eventTmpl Assumptions.all L g t ins.op) ⟨c.site.pc, .ub f⟩
      none := by
    rw [hT]; exact ⟨rfl, rfl⟩
  exact siteNoUb hp hg hw hsrc ha hi hq hc hf f rfl

/-- **`SoftSiteC` for every softmax lane** (the `hs`/HSITE premise of `codeStrictQ_soft` and
`siteQ_soft`). -/
theorem softSiteC_all (hp : Pre p L m) (hsrc : SrcHyp) :
    ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .softmax → SoftSiteC p L g (QS p g) :=
  fun _ hg hr => softSiteC hp hsrc hg (Facts.soft_of hr)

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Fin =====
/-! # The softmax lanes' strict code obligation, both premises discharged -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof

variable {p : Params} {L : Launch} {m : Mem0}

theorem srcHyp : SrcHyp :=
  ⟨by intro r q; cases r <;> fin_cases q <;> decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- **The softmax role's strict code obligation** with `Q g := QS p g`. -/
theorem codeStrictQ_softmax {X : Execution} (hp : Pre p L m) :
    LocalUb.NoUb.CodeStrictQ p L X .softmax (fun g => QS p g) :=
  codeStrictQ_soft' hp (softSiteC_all hp srcHyp)

end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.SoftNoUb
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The softmax site obligation with a carried invariant `Q` (as in `NoUb.roleNoUb_codeQ`). -/
@[expose] def SiteQ (p : Params) (L : Launch) (X : Execution) (Q : Nat → TState → Prop) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .softmax →
    ∀ k (d : (Thread.role p L g .softmax).D) e t o ins,
    X.get (g, k) = some e →
    V5.Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
    (Thread.role p L g .softmax).AtD d t → (Thread.role p L g .softmax).inv d → Q g t →
    kernel.code[(Thread.role p L g .softmax).pc d]? = some ins →
    Fires ((Thread.role p L g .softmax).pc d) (eventTmpl Assumptions.all L g t ins.op) e o →
    ∀ f, e.kind ≠ .ub f

theorem isSoft_of {g : Nat} (h : Role.ofWarp (Thread.warp L g) = .softmax) :
    Iface.IsSoft L g := by
  unfold Role.ofWarp at h
  unfold Iface.IsSoft Iface.warp
  unfold Thread.warp at h
  split_ifs at h; omega

/-- **The softmax lanes make no undefined behaviour and stop only at their exit**, from the
value machine's strict steps carrying `Q`, its sites' safety under `Q`, the lanes' data checks
(`SoftLoads`, `BiasWords`, which make the value machine follow them) and the read premise
`SoftReads`; the divisions (`Soft.softDiv`) from the scan schedule. -/
theorem roleNoUb_softmax (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : TraceSched.CollSched L} (hI : TraceScan.InputWords p X) (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hl : TraceSoft.SoftLoads L X) (hbw : TraceSoft.BiasWords p L X)
    (hr : Soft.SoftReads p L X) {Q : Nat → TState → Prop} (hq0 : NoUb.StartQ p L Q)
    (hs : NoUb.CodeStrictQ p L X .softmax Q) (hsite : SiteQ p L X Q) :
    NoUb.RoleNoUb p L X .softmax :=
  NoUb.roleNoUb_codeQ hp hX hq0 hs hsite
    (fun _ hg hw k c hc => TraceSoft.code_follows hp hX hl hbw hg (isSoft_of hw) k c hc)
    (Soft.roleStop_soft hp hX hr (Soft.softDiv hp hX hI hS hrb))

/-- **The softmax lanes make no undefined behaviour and stop only at their exit**, all premises
on the softmax code discharged: the carried invariant `SoftStrict.QS`, its startup
(`SoftStrict.startQS`), the strict steps (`SoftStrict.codeStrictQ_softmax`) and the sites'
safety (`SoftStrict.siteQ_soft` over `SoftStrict.softSiteC_all`). -/
theorem roleNoUb_softmax_all (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : TraceSched.CollSched L} (hI : TraceScan.InputWords p X)
    (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hl : TraceSoft.SoftLoads L X) (hbw : TraceSoft.BiasWords p L X)
    (hr : Soft.SoftReads p L X) : NoUb.RoleNoUb p L X .softmax :=
  roleNoUb_softmax hp hX hI hS hrb hl hbw hr SoftStrict.startQS
    (SoftStrict.codeStrictQ_softmax hp)
    (SoftStrict.siteQ_soft hp (SoftStrict.softSiteC_all hp SoftStrict.srcHyp))

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.SoftNoUb
