-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5LoadWait
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Common
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Mem
import Tactics.PccClose


public section

/-! # Event shapes of the softmax warps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-! ## The events of the sites -/

section events
variable {t : TState} {e : Event} {o : Option TState} {ins : Instr}

/-- A poll of the thread's CTA's barrier at `off`. -/
theorem ev_waitOwn (hpre : Pre P L mem0) {pc p r q off x : Nat}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .mbarWait p r 0 (.reg q) true .cta⟩)
    (hr : t.regs r = some (Prologue.sb L off)) (hq : t.regs q = some (b32 x)) (hx : x < 2 ^ 32)
    (hoff : off < 1024) (h8 : off % 8 = 0)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e o) :
    ∃ p ok acq sc, e.kind = .wait (ownLoc L g off) p ok acq sc := by
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have hm := mbarLoc_b32 (L := L) (g := g) hr (by omega) (by omega)
  obtain ⟨ok, sc, he, -⟩ := site_mbar_wait_at hc hcode hm (ev_readBits_word hq hx) hf
  rw [he]
  exact ⟨_, ok, true, sc, rfl⟩

/-- An arrival of one on the leader CTA's barrier at `off`, through its `mapa` pointer. -/
theorem ev_arriveLead (hpre : Pre P L mem0) (hg : g < L.threads) {pc r c off : Nat}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .mbarArrive r 0 (.imm 0) (.reg c) true true .cta none⟩)
    (hr : t.regs r = some (leadPtr L g off)) (hcnt : t.regs c = some (b32 1))
    (hoff : off < 1024) (h8 : off % 8 = 0)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e o) :
    ∃ tx n rel sc, e.kind = .arrive (leadLoc L g off) tx n rel sc := by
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
  have hw0 := ev_wrap0 (show L.sharedBase + off < 2 ^ 32 by omega)
  rw [he]
  exact ⟨_, _, true, sc, by rw [hw0]; rfl⟩

end events

section events2
variable {t : TState} {e : Event} {o : Option TState} {ins : Instr}

theorem ev_statsW (hpre : Pre P L mem0) (w : Fin 4) {d : D} (hs : d.site = .statsW w)
    (hat : AtD L g d t) (hi : Inv L g d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, ww, m, l⟩ := d
  simp only at hs; subst hs
  have hw8 := hi.warp
  have hoff : 240 + 8 * stOf L g < 1024 := by simp only [stOf]; omega
  have h8 : (240 + 8 * stOf L g) % 8 = 0 := by omega
  rcases fin4_cases w with rfl | rfl | rfl | rfl
  · exact ev_waitOwn hpre hc Cert.Shard2.code_mbarWait_30
      (regv hat rStats0Bar (Prologue.sb L (240 + 8 * stOf L g)))
      (regv hat rStatsPar (b32 (statsIdx L ⟨.statsW 0, i, tt, ww, m, l⟩ % 2)))
      (by have := Nat.mod_lt (statsIdx L ⟨.statsW 0, i, tt, ww, m, l⟩) (show 2 > 0 by decide)
          omega) hoff h8 hf
  · exact ev_waitOwn hpre hc Cert.Shard5.code_mbarWait_32
      (regv hat rStats1Bar (Prologue.sb L (240 + 8 * stOf L g)))
      (regv hat rStats1Par (b32 ((statsIdx L ⟨.statsW 1, i, tt, ww, m, l⟩ + 1) % 2)))
      (by have := Nat.mod_lt (statsIdx L ⟨.statsW 1, i, tt, ww, m, l⟩ + 1) (show 2 > 0 by decide)
          omega) hoff h8 hf
  · exact ev_waitOwn hpre hc Cert.Shard7.code_mbarWait_34
      (regv hat rStats2Bar (Prologue.sb L (240 + 8 * stOf L g)))
      (regv hat rStatsPar (b32 (statsIdx L ⟨.statsW 2, i, tt, ww, m, l⟩ % 2)))
      (by have := Nat.mod_lt (statsIdx L ⟨.statsW 2, i, tt, ww, m, l⟩) (show 2 > 0 by decide)
          omega) hoff h8 hf
  · exact ev_waitOwn hpre hc Cert.Shard7.code_mbarWait_35
      (regv hat rStats3Bar (Prologue.sb L (240 + 8 * stOf L g)))
      (regv hat rStatsPar (b32 (statsIdx L ⟨.statsW 3, i, tt, ww, m, l⟩ % 2)))
      (by have := Nat.mod_lt (statsIdx L ⟨.statsW 3, i, tt, ww, m, l⟩) (show 2 > 0 by decide)
          omega) hoff h8 hf

end events2

section events3
variable {t : TState} {e : Event} {o : Option TState} {ins : Instr}

theorem stAddrTbl_mem (L : Launch) (g : Nat) (lp : Bool) (c : Fin 4) {c' : Nat}
    (h : c' ≤ c.val) : (rStAddr lp c, b32 (tmem L g (64 + 16 * c.val))) ∈ stAddrTbl L g lp c' := by
  simp only [stAddrTbl, List.mem_filterMap]
  exact ⟨c, List.mem_finRange c, by simp [h]⟩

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

theorem ev_ld (hpre : Pre P L mem0) (lp : Bool) (c : Fin 4) {d : D} (hs : d.site = .ld lp c)
    (hat : AtD L g d t) (hi : Inv L g d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, ww, m, l⟩ := d
  simp only at hs; subst hs
  have hw8 := hi.warp
  have hcol : 32 * c.val < 128 := by omega
  have hr : t.regs (rLdAddr lp c) = some (b32 (tmem L g (32 * c.val))) := by
    apply atD_reg hat
    cases lp
    · simp only [regTbl, siteTbl, List.mem_append]
      exact .inr (.inl (ldAddrTbl_mem L g false c))
    · simp only [regTbl, siteTbl, List.mem_append]
      exact .inr (.inl (.inr (ldAddrTbl_mem L g true c)))
  obtain ⟨vals, -, he, -⟩ := site_tc_ld_wait0 hc (code_ld lp c) (by rw [hat.1]; exact wait_ld lp c)
    hat.2.1 (fun _ => nofun) (by rw [hpre.block]) hr (tmem_lt' hw8 (by omega)) (by rfl)
    (tmem_ok hpre.block hw8 hcol) hf
  rw [he]
  exact ⟨vals, rfl⟩

end events3

section events4
variable {t : TState} {e : Event} {o : Option TState} {ins : Instr}

theorem ev_pst (hpre : Pre P L mem0) (lp : Bool) (c : Fin 4) {d : D} (hs : d.site = .pst lp c)
    (hat : AtD L g d t) (hi : Inv L g d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, ww, m, l⟩ := d
  simp only at hs; subst hs
  have hw8 := hi.warp
  have hcol : 64 + 16 * c.val < 128 := by omega
  have hr : t.regs (rStAddr lp c) = some (b32 (tmem L g (64 + 16 * c.val))) := by
    apply atD_reg hat
    cases lp
    · simp only [regTbl, siteTbl, pTbl, List.mem_append]
      exact .inr (.inr (stAddrTbl_mem L g false c le_rfl))
    · simp only [regTbl, siteTbl, pTbl, List.mem_append]
      exact .inr (.inr (stAddrTbl_mem L g true c le_rfl))
  have hst := (atD_fam hat).2.1
  obtain ⟨vals, hm, h4⟩ := ev_mapM_ok (L := L) (g := g) (t := t)
    (ss := (List.range 16).map fun k => .reg (rSt lp c k)) (by
      intro o ho
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ho
      exact ⟨_, _, rfl, hst ⟨k, List.mem_range.mp hk⟩, stV_bytes L lp _ c k⟩)
  obtain ⟨he, -⟩ := site_tc_st hc (code_pst lp c) (by rw [hat.1]; exact noWait_pst lp c)
    (fun _ => nofun) (by rw [hpre.block]) (by rfl) hr (tmem_lt' hw8 (by omega))
    (tmem_ok hpre.block hw8 hcol) hm h4 hf
  rw [he]
  exact ⟨vals, rfl⟩

/-- A store of the statistics word. -/
theorem ev_word (hpre : Pre P L mem0) {pc r src : Nat} {v : Value} {a : MemAccess}
    (hc : kernel.code[pc]? = some ins) (hcode : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hr0 : a.rule = some .threadAccess) (hs0 : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg r 32) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hoff : a.addr.off = ((332 : Nat) : Int)) (hw : a.elem.width = 32) (hsrc : a.srcs = [.reg src])
    (hsub : t.sub = 0) (hr : t.regs r = some (Prologue.sb L (4 * tidOf L g)))
    (hv : t.regs src = some v) (hvb : v.bytes = 4)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e o) :
    ∃ sz acq rel sc el rx bs, e.kind = .wr ⟨statsWord L g, sz, acq, rel, sc, el, rx⟩ bs := by
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have ht : tidOf L g < 512 := by simp only [tidOf, hpre.block]; exact Nat.mod_lt _ (by decide)
  have hd := effAddr_shared_off (L := L) (g := g) (k := 332) hr (by omega)
  rw [← hoff] at hd
  rw [tmpl_store_shared_1 (A := asms) (v := v) (sv := v) hc hcode hr0 hs0 hb hk hsem hd
    (by rw [hw]; decide) (by rw [hw]; dsimp only; omega) hsrc hsub
    (by simp [readValue, readReg, hv, pure, Except.pure])
    (storeValue_of_bytes (by rw [hvb, hw]))] at hf
  obtain ⟨he, -⟩ := hf
  have hloc : (⟨.shared, g / L.block, L.sharedBase + 4 * tidOf L g + 332⟩ : Loc) =
      statsWord L g := by
    simp only [statsWord, ownLoc, ctaOf, sb, Loc.mk.injEq, true_and]
    omega
  rw [he]
  dsimp only
  rw [hloc]
  exact ⟨_, _, _, _, _, _, _, rfl⟩

end events4

section events5
variable {t : TState} {e : Event} {o : Option TState} {ins : Instr}

/-- `bar.arrive r, 64` with `r` holding `id < 16`. -/
theorem ev_barReg (hpre : Pre P L mem0) {pc r id : Nat}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .barArrive (.reg r) (.imm 64) true⟩)
    (hr : t.regs r = some (b32 id)) (hid : id < 16)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e o) :
    e.kind = .bar id (some 64) .arrive := by
  obtain ⟨he, -⟩ := site_bar_arrive hc hcode (ev_readBits_word hr (by omega))
    (by simp only [BitVec.toNat_ofNat]; omega) (readBits_imm (by decide)) (by decide) (by decide)
    hf
  rw [he, hpre.block]
  simp only [BitVec.toNat_ofNat]
  congr
  omega

theorem ev_site (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} (hat : AtD L g d t)
    (hi : Inv L g d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  have hw8 := hi.warp
  have hst : stOf L g < 2 := by simp only [stOf]; omega
  have hk := kOf_lt4 L g
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  have hl : laneOf L g < 32 := by simp only [laneOf]; omega
  obtain ⟨s, i, tt, ww, m, l⟩ := d
  cases s with
  | setMaxReg =>
    obtain ⟨inst, he, -⟩ := site_set_max_reg hc Cert.Shard2.code_setMaxReg_4 (by decide) hf
    rw [he]; exact ⟨inst, rfl⟩
  | bar0 =>
    obtain ⟨he, -⟩ := site_bar_sync_n hc Cert.Shard2.code_bar_4 (readBits_imm (n := 2) (by decide))
      (by decide) (readBits_imm (n := 416) (by decide)) (by decide) hf
    rw [he, hpre.block]; rfl
  | statsW w => exact ev_statsW hpre w rfl hat hi hc hf
  | sW lp =>
    have hoff : 128 + 8 * stOf L g < 1024 := by omega
    cases lp
    · exact ev_waitOwn hpre hc Cert.Shard2.code_mbarWait_31
        (regv hat rScore0Bar (Prologue.sb L (128 + 8 * stOf L g)))
        (regv hat rTilePar (b32 (tileIdx L ⟨.sW false, i, tt, ww, m, l⟩ % 2)))
        (by have := Nat.mod_lt (tileIdx L ⟨.sW false, i, tt, ww, m, l⟩) (show 2 > 0 by decide)
            omega) hoff (by omega) hf
    · exact ev_waitOwn hpre hc Cert.Shard5.code_mbarWait_33
        (regv hat rScore1Bar (Prologue.sb L (128 + 8 * stOf L g)))
        (regv hat rTilePar (b32 (tileIdx L ⟨.sW true, i, tt, ww, m, l⟩ % 2)))
        (by have := Nat.mod_lt (tileIdx L ⟨.sW true, i, tt, ww, m, l⟩) (show 2 > 0 by decide)
            omega) hoff (by omega) hf
  | ld lp c => exact ev_ld hpre lp c rfl hat hi hc hf
  | ldW lp c =>
    have hcode : kernel.code[(Site.ldW lp c).pc]? = some ⟨none, .tcLd
        ((List.range 32).map (rWord lp c)) (rLdAddr lp c) .s32x32b none⟩ := by
      cases lp
      · exact code_ld false c
      · exact code_ld true c
    have hw : asms.any (·.tcLdWait t.pc) = true := by
      rw [hat.1]
      cases lp
      · exact wait_ld false c
      · exact wait_ld true c
    obtain ⟨he, -⟩ := site_tc_ld_wait1 hc hcode hw (by rw [hat.2.1]; rfl) hf
    rw [he]; rfl
  | alphaSt =>
    exact ev_word hpre hc Cert.Shard5.code_store_0 rfl rfl rfl rfl rfl rfl rfl rfl hat.2.1
      (regv hat rAlphaAddr (Prologue.sb L (4 * tidOf L g)))
      (regv hat rAlpha (alphaV L ⟨.alphaSt, i, tt, ww, m, l⟩)) (alphaV_bytes L _) hf
  | lSt =>
    exact ev_word hpre hc Cert.Shard7.code_store_1 rfl rfl rfl rfl rfl rfl rfl rfl hat.2.1
      (regv hat rLAddr (Prologue.sb L (4 * tidOf L g))) (regv hat rSum l) hi.lBytes hf
  | gen j =>
    have hr : t.regs rNamed = some (b32 (kOf L g + 3 + 4 * stOf L g)) := by
      rcases fin3_cases j with rfl | rfl | rfl
      · exact regv hat rNamed (b32 (kOf L g + 3 + 4 * stOf L g))
      · exact regv hat rNamed (b32 (kOf L g + 3 + 4 * stOf L g))
      · exact regv hat rNamed (b32 (kOf L g + 3 + 4 * stOf L g))
    rcases fin3_cases j with rfl | rfl | rfl
    · exact ev_barReg hpre hc Cert.Shard3.code_bar_5 hr (by omega) hf
    · exact ev_barReg hpre hc Cert.Shard5.code_bar_7 hr (by omega) hf
    · exact ev_barReg hpre hc Cert.Shard7.code_bar_9 hr (by omega) hf
  | pst lp c => exact ev_pst hpre lp c rfl hat hi hc hf
  | pwait lp h =>
    cases lp <;> rcases fin2_cases h with rfl | rfl
    · obtain ⟨he, -⟩ := site_tc_wait_st hc Cert.Shard4.code_tc_22 hb hf; rw [he]; rfl
    · obtain ⟨he, -⟩ := site_tc_wait_st hc Cert.Shard5.code_tc_24 hb hf; rw [he]; rfl
    · obtain ⟨he, -⟩ := site_tc_wait_st hc Cert.Shard6.code_tc_32 hb hf; rw [he]; rfl
    · obtain ⟨he, -⟩ := site_tc_wait_st hc Cert.Shard6.code_tc_34 hb hf; rw [he]; rfl
  | pArr lp =>
    have hoff : 144 + 8 * stOf L g < 1024 := by omega
    cases lp
    · exact ev_arriveLead hpre hg hc Cert.Shard4.code_mbarArrive_10
        (regv hat rPLead (leadPtr L g (144 + 8 * stOf L g))) (regv hat (rPCnt false) (b32 1))
        hoff (by omega) hf
    · exact ev_arriveLead hpre hg hc Cert.Shard6.code_mbarArrive_12
        (regv hat rPLead (leadPtr L g (144 + 8 * stOf L g))) (regv hat (rPCnt true) (b32 1))
        hoff (by omega) hf
  | p2Arr lp =>
    have hoff : 160 + 8 * stOf L g < 1024 := by omega
    cases lp
    · exact ev_arriveLead hpre hg hc Cert.Shard5.code_mbarArrive_11
        (regv hat rP2Lead (leadPtr L g (160 + 8 * stOf L g))) (regv hat (rP2Cnt false) (b32 1))
        hoff (by omega) hf
    · exact ev_arriveLead hpre hg hc Cert.Shard6.code_mbarArrive_13
        (regv hat rP2Lead (leadPtr L g (160 + 8 * stOf L g))) (regv hat (rP2Cnt true) (b32 1))
        hoff (by omega) hf
  | warpBar lp =>
    cases lp
    · obtain ⟨inst, he, -⟩ := site_warp_bar hc Cert.Shard5.code_bar_6 readBits_m1
        (electMember_full hl) hf
      rw [he]; exact ⟨_, inst, rfl⟩
    · obtain ⟨inst, he, -⟩ := site_warp_bar hc Cert.Shard6.code_bar_8 readBits_m1
        (electMember_full hl) hf
      rw [he]; exact ⟨_, inst, rfl⟩
  | el lp =>
    cases lp
    · obtain ⟨inst, ld, he, -⟩ := site_elect hc Cert.Shard5.code_elect_52 readBits_m1
        (electMember_full hl) hf
      rw [he]; exact ⟨_, inst, ld, rfl⟩
    · obtain ⟨inst, ld, he, -⟩ := site_elect hc Cert.Shard6.code_elect_53 readBits_m1
        (electMember_full hl) hf
      rw [he]; exact ⟨_, inst, ld, rfl⟩
  | barEnd =>
    obtain ⟨he, -⟩ := site_bar_arrive hc Cert.Shard7.code_bar_10
      (readBits_imm (n := 2) (by decide)) (by decide) (readBits_imm (n := 416) (by decide))
      (by decide) (by decide) hf
    rw [he, hpre.block]; rfl
  | exit =>
    obtain ⟨he, -⟩ := site_ret hc Cert.Shard9.code_exit_0 hf
    rw [he]; rfl

/-- **The event a softmax state fires is the event of its site.** -/
theorem site_event (hpre : Pre P L mem0) (hg : g < L.threads) : Shape (machine L g) (Ev L g) :=
  fun hat hi hc hf => ev_site hpre hg hat hi hc hf

end events5

/-! ## 9. The loads -/

theorem setRegs_skel (t : TState) : ∀ (ds : List Nat) (vs : List Value),
    (setRegs t ds vs).pc = t.pc ∧ (setRegs t ds vs).sub = t.sub ∧
      (setRegs t ds vs).acc = t.acc ∧ (setRegs t ds vs).fault = t.fault
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | _ :: _, [] => ⟨rfl, rfl, rfl, rfl⟩
  | d :: ds, v :: vs => setRegs_skel (setReg t d v) ds vs

theorem setRegs_other (t : TState) : ∀ (ds : List Nat) (vs : List Value) {r : Nat}, r ∉ ds →
    (setRegs t ds vs).regs r = t.regs r
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | d :: ds, v :: vs, r, h => by
    simp only [List.mem_cons, not_or] at h
    rw [setRegs, setRegs_other (setReg t d v) ds vs h.2]
    simp [setReg, Function.update_of_ne h.1]

theorem setRegs_get (t : TState) : ∀ (ds : List Nat) (vs : List Value), ds.Nodup →
    ds.length = vs.length → ∀ j, j < ds.length →
      (setRegs t ds vs).regs (ds.getD j 0) = some (vs.getD j (b32 0))
  | [], _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, h, _, _ => by simp at h
  | d :: ds, v :: vs, hn, hl, j, hj => by
    rw [List.nodup_cons] at hn
    cases j with
    | zero =>
      simp only [List.getD_cons_zero]
      rw [setRegs, setRegs_other _ ds vs hn.1]
      simp [setReg]
    | succ j =>
      simp only [List.getD_cons_succ]
      exact setRegs_get (setReg t d v) ds vs hn.2 (by simpa using hl) j (by simpa using hj)

set_option maxRecDepth 100000 in
theorem ld_nodup (lp : Bool) (c : Fin 4) : ((List.range 32).map (rWord lp c)).Nodup := by
  cases lp <;> fin_cases c <;> decide +kernel

/-- No pack register is a load destination (checked by the kernel). -/
def packsFresh (lp : Bool) (c : Fin 4) : Bool :=
  (List.finRange 4).all fun c' => (List.range 16).all fun k =>
    !((List.range 32).map (rWord lp c)).contains (rPack lp c' k)

theorem packV_loadW {w : Nat → Value} {c c' : Nat} {vals : List Value} (h : c' < c) (k : Nat)
    (hk : k < 16) : packV (loadW w c vals) c' k = packV w c' k := by
  simp only [packV, loadW]
  split_ifs <;> first | rfl | omega

theorem ld_packs (lp : Bool) (c : Fin 4) :
    ∀ c' : Fin 4, ∀ k : Fin 16, rPack lp c' k.val ∉ (List.range 32).map (rWord lp c) := by
  have h : packsFresh lp c = true := by revert lp c; decide +kernel
  intro c' k hm
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h c' (List.mem_finRange c')) k.val
    (List.mem_range.mpr k.isLt)
  have h3 : ((List.range 32).map (rWord lp c)).contains (rPack lp c' k.val) = true :=
    List.contains_iff_mem.mpr hm
  rw [h3] at h2
  exact absurd h2 (by decide)

/-- The registers of a load's table are not its destinations (checked by the kernel). -/
def tblFresh (F : List (Nat × Value)) (ds : List Nat) : Bool :=
  (F.map Prod.fst).all fun r => !ds.contains r

theorem tblFresh_spec {F : List (Nat × Value)} {ds : List Nat} (h : tblFresh F ds = true) :
    ∀ r ∈ F.map Prod.fst, r ∉ ds := by
  intro r hr hd
  have := List.all_eq_true.mp h r hr
  simp [hd] at this

theorem step_ld0 (c : Fin 4) (d : D) (hs : d.site = .ld false c) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  have hfresh : tblFresh (regTbl L g ⟨.ld false c, i, tt, w, m, l⟩)
      ((List.range 32).map (rWord false c)) = true := by
    fin_cases c <;> kernel_rfl
  have hmem : (rLdAddr false c, b32 (tmem L g (32 * c.val))) ∈
      regTbl L g ⟨.ld false c, i, tt, w, m, l⟩ := by
    simp only [regTbl, siteTbl, List.mem_append]
    exact .inr (.inl (ldAddrTbl_mem L g false c))
  refine stepAt_tcLdLoad (code_ld false c) (fun _ _ => rfl) (fun _ => nofun)
    (fun hat hi => ⟨by rw [hat.1]; exact wait_ld false c, hat.2.1, tmem L g (32 * c.val),
      atD_reg hat hmem, tmem_lt' hi.warp (by omega)⟩) ?_
  intro t a vals hat hi _ hlen
  rw [List.length_map, List.length_range] at hlen
  refine Post.here (d' := (⟨.ldW false c, i, tt, loadW w c.val vals, m, l⟩ : D))
    (by simp [next]) ?_ (by inv_tac hi)
  obtain ⟨hp, hsu, ha, hf⟩ := setRegs_skel (PTX.next t) ((List.range 32).map (rWord false c)) vals
  have hother : ∀ r, r ∉ (List.range 32).map (rWord false c) →
      (setRegs (PTX.next t) ((List.range 32).map (rWord false c)) vals).regs r = t.regs r :=
    fun r hr => setRegs_other _ _ _ hr
  refine ⟨hat.1, rfl, ha.trans hat.2.2.1, hf.trans hat.2.2.2.1, ?_, ?_⟩
  · have hreg : regTbl L g ⟨.ldW false c, i, tt, loadW w c.val vals, m, l⟩ =
        regTbl L g ⟨.ld false c, i, tt, w, m, l⟩ := rfl
    rw [hreg]
    exact regsHold_iff.mpr (holds_frame (regsHold_iff.mp (atD_regs hat)) fun r hr =>
      hother r (tblFresh_spec hfresh r hr))
  · have hfam := atD_fam hat
    refine ⟨fun c' hc' k => ?_, fun j => ?_⟩
    · show (setRegs _ _ vals).regs _ = _
      rw [hother _ (ld_packs false c c' k)]
      show _ = some (packV (loadW w c.val vals) c'.val k.val)
      rw [packV_loadW hc' k.val k.isLt]
      exact hfam c' hc' k
    · have hj := setRegs_get (PTX.next t) _ vals (ld_nodup false c)
        (by rw [List.length_map, List.length_range, hlen]) j.val
        (by rw [List.length_map, List.length_range]; exact j.isLt)
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt,
        Option.map_some, Option.getD_some] at hj
      show (setRegs (PTX.next t) _ vals).regs (rWord false c j.val) = _
      rw [hj]
      simp only [loadW, show (32 * c.val + j.val) / 32 = c.val by omega,
        show (32 * c.val + j.val) % 32 = j.val by omega, ↓reduceIte]

theorem step_ld1 (c : Fin 4) (d : D) (hs : d.site = .ld true c) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  have hfresh : tblFresh (regTbl L g ⟨.ld true c, i, tt, w, m, l⟩)
      ((List.range 32).map (rWord true c)) = true := by
    fin_cases c <;> kernel_rfl
  have hmem : (rLdAddr true c, b32 (tmem L g (32 * c.val))) ∈
      regTbl L g ⟨.ld true c, i, tt, w, m, l⟩ := by
    simp only [regTbl, siteTbl, List.mem_append]
    exact .inr (.inl (.inr (ldAddrTbl_mem L g true c)))
  refine stepAt_tcLdLoad (code_ld true c) (fun _ _ => rfl) (fun _ => nofun)
    (fun hat hi => ⟨by rw [hat.1]; exact wait_ld true c, hat.2.1, tmem L g (32 * c.val),
      atD_reg hat hmem, tmem_lt' hi.warp (by omega)⟩) ?_
  intro t a vals hat hi _ hlen
  rw [List.length_map, List.length_range] at hlen
  refine Post.here (d' := (⟨.ldW true c, i, tt, loadW w c.val vals, m, l⟩ : D))
    (by simp [next]) ?_ (by inv_tac hi)
  obtain ⟨hp, hsu, ha, hf⟩ := setRegs_skel (PTX.next t) ((List.range 32).map (rWord true c)) vals
  have hother : ∀ r, r ∉ (List.range 32).map (rWord true c) →
      (setRegs (PTX.next t) ((List.range 32).map (rWord true c)) vals).regs r = t.regs r :=
    fun r hr => setRegs_other _ _ _ hr
  refine ⟨hat.1, rfl, ha.trans hat.2.2.1, hf.trans hat.2.2.2.1, ?_, ?_⟩
  · have hreg : regTbl L g ⟨.ldW true c, i, tt, loadW w c.val vals, m, l⟩ =
        regTbl L g ⟨.ld true c, i, tt, w, m, l⟩ := rfl
    rw [hreg]
    exact regsHold_iff.mpr (holds_frame (regsHold_iff.mp (atD_regs hat)) fun r hr =>
      hother r (tblFresh_spec hfresh r hr))
  · have hfam := atD_fam hat
    refine ⟨fun c' hc' k => ?_, fun j => ?_⟩
    · show (setRegs _ _ vals).regs _ = _
      rw [hother _ (ld_packs true c c' k)]
      show _ = some (packV (loadW w c.val vals) c'.val k.val)
      rw [packV_loadW hc' k.val k.isLt]
      exact hfam c' hc' k
    · have hj := setRegs_get (PTX.next t) _ vals (ld_nodup true c)
        (by rw [List.length_map, List.length_range, hlen]) j.val
        (by rw [List.length_map, List.length_range]; exact j.isLt)
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt,
        Option.map_some, Option.getD_some] at hj
      show (setRegs (PTX.next t) _ vals).regs (rWord true c j.val) = _
      rw [hj]
      simp only [loadW, show (32 * c.val + j.val) / 32 = c.val by omega,
        show (32 * c.val + j.val) % 32 = j.val by omega, ↓reduceIte]

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
