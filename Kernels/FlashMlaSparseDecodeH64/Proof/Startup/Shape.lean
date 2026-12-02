-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Machine
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Tma

public section
-- Merged from Shape.lean
/-! # The startup's events by state

The event a state of the startup fires is the event of its site (`Ev`, `shape`): the two
shuffles send, from every lane, the warpgroup index (`sh 0`) and the warp index as the code
computes it (`sh 1`); the elections, which only warp 0 reaches, elect among the full warp at
their pc; initialization `n` initializes the mbarrier `initFam n` of the thread's CTA with its
count; the fence is the mbarrier-initialization fence; the allocation requests 512 columns into
the shared word at `222752`, lane 0 stores the address there, and every lane reads it back; the
`trap` is undefined behaviour; the barrier is CTA barrier 0. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

abbrev facts (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  factsFrom (liveAt d.site.pc) (valueOf L g d)

/-- Facts at a startup event, including the sub-step of the transaction. -/
@[expose]
def AtFacts (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = d.site.pc ∧ t.sub = d.site.sub ∧ t.acc = [] ∧ t.fault = none ∧ Holds t.regs (facts L g d)

/-- Convert the pointwise startup invariant at the boundary with the role tables. -/
theorem siteAt_iff_facts {L : Launch} {g : Nat} {d : D} {t : TState} :
    (siteMachine L g).AtD d t ↔ AtFacts L g d t := by
  constructor
  · rintro ⟨hpc, hs, ha, hf, hr⟩
    exact ⟨hpc, hs, ha, hf, holds_of_pointwise hr⟩
  · rintro ⟨hpc, hs, ha, hf, hr⟩
    exact ⟨hpc, hs, ha, hf, fun r hm => holds_mem hr (mem_factsFrom hm)⟩

set_option maxRecDepth 100000

/-- The shared word that receives the Tensor Memory address. -/
abbrev tmemWordLoc (L : Launch) (g : Nat) : Loc := ⟨.shared, g / L.block, L.sharedBase + 222752⟩

/-- The event-shape table of the startup. -/
@[expose]
def Ev (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .sh 0 => ∃ r ok, e.kind = .shfl .idx (w32 (BitVec.ofNat 64 (tidOf L g / 128))) 0 31 r ok
  | .sh 1 => ∃ r ok, e.kind = .shfl .idx (w32 (shru (tw L g) 5)) 0 31 r ok
  | .elect _ => ∃ inst ld, e.pc = d.site.pc ∧ e.kind = .elect (2 ^ 32 - 1) inst ld
  | .init n => e.kind = .mbInit (mbarLoc L (g / L.block) (initFam n)) (initFam n).count
  | .fence => e.kind = .fenceMbarInit
  | .alloc => e.kind = .tc (.resource .one (some (tmemWordLoc L g)) (.alloc 512))
  | .allocSt => ∃ col, col < 2 ^ 16 ∧
      e.kind = .wr { loc := tmemWordLoc L g, size := 4 } (b32 col).toBytes
  | .ld => (∃ a bs, e.kind = .rd a bs ∧ a.loc = (⟨.shared, g / L.block,
      wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + 0)) 222752⟩ : Loc).at (4 * 0) ∧ a.size = 4) ∨
      ∃ f, e.kind = .ub f
  | .trap => e.kind = .ub .trap
  | .relinq => e.kind = .tc (.resource .one none .relinquish)
  | .bar => e.kind = .bar 0 none .sync
  | .enter _ => True

/-- The shape obligation at one startup site. -/
abbrev SiteShape (L : Launch) (g : Nat) (d : D) : Prop :=
  ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
    (siteMachine L g).AtD d t → (siteMachine L g).inv d → kernel.code[d.site.pc]? = some ins →
    Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o → Ev L g d e

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem electShape {t : TState} {dst : Option Nat} {p r : Nat} {ty : Option DType}
    {pc : Nat} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[pc]? = some ins)
    (hcert : kernel.code[pc]? = some ⟨none, .warp ⟨.elect, ty, [dst, some p], [], some (.reg r)⟩⟩)
    (hr : t.regs r = some (w32 (i32 (-1))))
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ inst ld, e.pc = pc ∧ e.kind = .elect (2 ^ 32 - 1) inst ld := by
  have hm : (i32 (-1)).toNat = 4294967295 := by decide
  obtain ⟨inst, ld, rfl, _⟩ := V5.site_elect (bits := i32 (-1)) hc hcert
    (by simp only [readBits, readReg, hr]; rfl)
    (by rw [hm]; exact V5.Core.electMember_full (Nat.mod_lt (g % L.block) (by decide))) hf
  exact ⟨inst, ld, rfl, congrArg (fun n => Kind.elect n inst ld) hm⟩

theorem shapeAt_elect (j : Fin 2) (x1 x2 : BitVec 64) :
    SiteShape L g ⟨.elect j, x1, x2⟩ := by
  intro t ins e o hat _ hc hf
  fin_cases j
  · exact electShape hc Shard0.code_elect_0
      (hat.2.2.2.2 _ (by cert_reg_mem)) hf
  · exact electShape hc Shard0.code_elect_1
      (hat.2.2.2.2 _ (by cert_reg_mem)) hf

theorem shapeAt_fence (x1 x2 : BitVec 64) :
    SiteShape L g ⟨.fence, x1, x2⟩ := by
  intro t ins e o _ _ hc hf
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_fence_0)
  simp only [eventTmpl, tmaTmpl, widenMbarScope] at hf
  split_ifs at hf <;> (simp only [Fires] at hf; rw [hf.1]; rfl)

theorem shapeAt_trap (x1 x2 : BitVec 64) :
    SiteShape L g ⟨.trap, x1, x2⟩ := by
  intro t ins e o _ _ hc hf
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_trap_0)
  simp only [eventTmpl, Fires] at hf
  rw [hf.1]
  rfl

/-- The read-back's aligned shared-symbol load reads a four-byte word. -/
theorem readbackTmpl (hp : Pre P L m) {t : TState} {ins : Instr}
    (hc : kernel.code[92]? = some ins) :
    eventTmpl Assumptions.all L g t ins.op =
      .read
        { loc := ⟨.shared, g / L.block,
            wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + 0)) 222752 + 4 * t.sub⟩
          size := 4
          elem := t.sub }
        (afterAccessLoad t .same 32 [Regs.reg_load_0_dst]) := by
  have hS := sharedBase_lt hp
  have hA := hp.sharedAlignment
  have hB := hp.sharedBase
  have hal : wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + 0)) 222752 % 4 = 0 := by
    simp only [wrapAddr, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    omega
  exact V5.tmpl_load_sharedSym_vec hc Shard0.code_load_0 (haddr := rfl) (hal := hal)

theorem shapeAt_ld (hp : Pre P L m) (x1 x2 : BitVec 64) : SiteShape L g ⟨.ld, x1, x2⟩ := by
  intro t ins e o hat _ hc hf
  rw [readbackTmpl hp hc] at hf
  obtain ⟨bs, _, rfl, _⟩ := hf
  refine .inl ⟨_, bs, rfl, ?_, rfl⟩
  simp only [Loc.at, show t.sub = 0 from hat.2.1]

/-- The address and count registers of initialization `n`. -/
def initRegs (n : Fin 23) : Nat × Nat :=
  [(Regs.reg_mbarInit_0_addr, Regs.reg_mbarInit_0_val),
   (Regs.reg_mbarInit_1_addr, Regs.reg_mbarInit_1_val),
   (Regs.reg_mbarInit_2_addr, Regs.reg_mbarInit_2_val),
   (Regs.reg_mbarInit_3_addr, Regs.reg_mbarInit_3_val),
   (Regs.reg_mbarInit_4_addr, Regs.reg_mbarInit_4_val),
   (Regs.reg_mbarInit_5_addr, Regs.reg_mbarInit_5_val),
   (Regs.reg_mbarInit_6_addr, Regs.reg_mbarInit_6_val),
   (Regs.reg_mbarInit_7_addr, Regs.reg_mbarInit_7_val),
   (Regs.reg_mbarInit_8_addr, Regs.reg_mbarInit_8_val),
   (Regs.reg_mbarInit_9_addr, Regs.reg_mbarInit_9_val),
   (Regs.reg_mbarInit_10_addr, Regs.reg_mbarInit_10_val),
   (Regs.reg_mbarInit_11_addr, Regs.reg_mbarInit_11_val),
   (Regs.reg_mbarInit_12_addr, Regs.reg_mbarInit_12_val),
   (Regs.reg_mbarInit_13_addr, Regs.reg_mbarInit_13_val),
   (Regs.reg_mbarInit_14_addr, Regs.reg_mbarInit_14_val),
   (Regs.reg_mbarInit_15_addr, Regs.reg_mbarInit_15_val),
   (Regs.reg_mbarInit_16_addr, Regs.reg_mbarInit_16_val),
   (Regs.reg_mbarInit_17_addr, Regs.reg_mbarInit_17_val),
   (Regs.reg_mbarInit_18_addr, Regs.reg_mbarInit_18_val),
   (Regs.reg_mbarInit_19_addr, Regs.reg_mbarInit_19_val),
   (Regs.reg_mbarInit_20_addr, Regs.reg_mbarInit_20_val),
   (Regs.reg_mbarInit_21_addr, Regs.reg_mbarInit_21_val),
   (Regs.reg_mbarInit_22_addr, Regs.reg_mbarInit_22_val)].getD n.val (0, 0)

theorem init_ins (n : Fin 23) :
    kernel.code[initPc n]? = some ⟨none, .mbarInit (initRegs n).1 0 (.reg (initRegs n).2)⟩ := by
  fin_cases n
  · exact Shard0.code_mbarInit_0
  · exact Shard0.code_mbarInit_1
  · exact Shard0.code_mbarInit_2
  · exact Shard0.code_mbarInit_3
  · exact Shard0.code_mbarInit_4
  · exact Shard0.code_mbarInit_5
  · exact Shard0.code_mbarInit_6
  · exact Shard0.code_mbarInit_7
  · exact Shard0.code_mbarInit_8
  · exact Shard0.code_mbarInit_9
  · exact Shard0.code_mbarInit_10
  · exact Shard0.code_mbarInit_11
  · exact Shard0.code_mbarInit_12
  · exact Shard0.code_mbarInit_13
  · exact Shard0.code_mbarInit_14
  · exact Shard0.code_mbarInit_15
  · exact Shard0.code_mbarInit_16
  · exact Shard0.code_mbarInit_17
  · exact Shard0.code_mbarInit_18
  · exact Shard0.code_mbarInit_19
  · exact Shard0.code_mbarInit_20
  · exact Shard0.code_mbarInit_21
  · exact Shard0.code_mbarInit_22

theorem init_live (n : Fin 23) :
    (initRegs n).1 ∈ liveAt (initPc n) ∧ (initRegs n).2 ∈ liveAt (initPc n) := by
  fin_cases n <;> decide +kernel

theorem init_vals (x1 x2 : BitVec 64) (n : Fin 23) :
    valueOf L g ⟨.init n, x1, x2⟩ (initRegs n).1 = b32 (L.sharedBase + (initFam n).off) ∧
      valueOf L g ⟨.init n, x1, x2⟩ (initRegs n).2 = b32 (initFam n).count := by
  fin_cases n <;> exact ⟨rfl, rfl⟩

/-- A certified initialization fires at the barrier address and keeps the register state. -/
theorem init_fired (hp : Pre P L m) (n : Fin 23) (x1 x2 : BitVec 64)
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtFacts L g ⟨.init n, x1, x2⟩ t) (hc : kernel.code[initPc n]? = some ins)
    (hf : Fires (initPc n) (eventTmpl Assumptions.all L g t ins.op) e o) :
    e = ⟨initPc n, .mbInit (mbarLoc L (g / L.block) (initFam n)) (initFam n).count⟩ ∧
      o = some (PTX.next t) := by
  have hbase := sharedBase_lt hp
  have hal : L.sharedBase % 1024 = 0 := hp.sharedBase ▸ hp.sharedAlignment
  obtain ⟨hl1, hl2⟩ := init_live n
  obtain ⟨hv1, hv2⟩ := init_vals (L := L) (g := g) x1 x2 n
  have hr1 := holds_mem hat.2.2.2.2 (mem_factsFrom hl1)
  have hr2 := holds_mem hat.2.2.2.2 (mem_factsFrom hl2)
  rw [hv1] at hr1
  rw [hv2] at hr2
  obtain ⟨hlo, hhi, hmod⟩ := (initFam n).off_range
  have hc0 : 0 < (initFam n).count ∧ (initFam n).count < 2 ^ 20 := by
    generalize initFam n = f; cases f <;> simp only [MbarFam.count] <;> decide
  have hm : PTX.mbarLoc L g t (initRegs n).1 0 =
      .ok (mbarLoc L (g / L.block) (initFam n)) :=
    V5.Core.mbarLoc_b32 hr1 (by omega) (by omega)
  have hn := V5.Core.readBits_b32 (L := L) (g := g) hr2 (by omega)
  have hv := V5.Core.toNat_ofNat_lt (n := (initFam n).count) (by omega)
  simpa only [hv] using V5.site_mbar_init_gen hc (init_ins n) hm hn
    (by rw [hv]; exact hc0.1) (by rw [hv]; exact hc0.2) hf

theorem shapeAt_init (hp : Pre P L m) (n : Fin 23) (x1 x2 : BitVec 64) :
    SiteShape L g ⟨.init n, x1, x2⟩ := by
  intro t ins e o hat _ hc hf
  rw [(init_fired hp n x1 x2 (siteAt_iff_facts.mp hat) hc hf).1]
  rfl

theorem allocOperands (hp : Pre P L m) {t : TState} {x1 x2 : BitVec 64}
    (hF : Holds t.regs (facts L g ⟨.alloc, x1, x2⟩)) :
    L.block % 32 = 0 ∧
      effAddr L g t .shared Regs.reg_tc_0_addr 0 = .ok (tmemWordLoc L g) ∧
      readBits L g t 32 (.reg Regs.reg_tc_0_val) = .ok (BitVec.ofNat 64 512) ∧
      (tmemWordLoc L g).addr % 4 = 0 := by
  have hr1 : t.regs Regs.reg_tc_0_addr = some (b32 (L.sharedBase + 222752)) :=
    holds_mem hF (mem_factsFrom (show Regs.reg_tc_0_addr ∈ liveAt 91 by decide +kernel))
  have hr2 : t.regs Regs.reg_tc_0_val = some (b32 512) :=
    holds_mem hF (mem_factsFrom (show Regs.reg_tc_0_val ∈ liveAt 91 by decide +kernel))
  have hbase := sharedBase_lt hp
  have ha : L.sharedBase % 1024 = 0 := hp.sharedBase ▸ hp.sharedAlignment
  refine ⟨by simp [hp.block], V5.Core.effAddr_b32 hr1 (by omega),
    V5.Core.readBits_b32 hr2 (by decide), ?_⟩
  change (L.sharedBase + 222752) % 4 = 0
  omega

/-- The allocation request and the lane-0 store of the result. -/
theorem shapeAt_alloc (hp : Pre P L m) (st : Bool) (x1 x2 : BitVec 64) :
    SiteShape L g ⟨if st then .allocSt else .alloc, x1, x2⟩ := by
  intro t ins e o hat _ hc hf
  have hF : Holds t.regs (facts L g ⟨.alloc, x1, x2⟩) := by
    cases st <;> exact (siteAt_iff_facts.mp hat).2.2.2.2
  obtain ⟨hb, hd, hn, ha⟩ := allocOperands (x1 := x1) (x2 := x2) hp hF
  cases st
  · have he := V5.site_tc_alloc hc Shard0.code_tc_0 hb hd hn ha (by decide) hat.2.1 hf
    exact congrArg Event.kind he.1
  · have hsub : t.sub = 1 := hat.2.1
    obtain ⟨col, hcol, he, _⟩ :=
      V5.site_tc_alloc_store hc Shard0.code_tc_0 hb hd hn ha (by decide) (by simp [hsub]) hf
    exact ⟨col, hcol, congrArg Event.kind he⟩

/-- The startup shuffles send the warpgroup and warp indices from the entry registers. -/
theorem shapeAt_sh (hp : Pre P L m) (j : Fin 2) (x1 x2 : BitVec 64) :
    SiteShape L g ⟨.sh j, x1, x2⟩ := by
  intro t ins e o hat _ hc hf
  have hb : L.block % 32 = 0 := by simp [hp.block]
  fin_cases j
  · have hr : t.regs Regs.reg_shfl_0_val = some (w32 (BitVec.ofNat 64 (tidOf L g / 128))) :=
      hat.2.2.2.2 _ (by cert_reg_mem)
    obtain ⟨r, ok, he, _⟩ := V5.site_shfl_idx (p := some Regs.reg_shfl_0_dst1)
      (mv := i32 (-1)) (bv := 0) (cv := 31) hc Shard0.code_shfl_0 rfl (by decide) hb
      (by simp only [readValue, readReg, hr]; rfl) rfl rfl rfl hf
    exact ⟨r, ok, congrArg Event.kind he⟩
  · have hr : t.regs Regs.reg_shfl_1_val = some (w32 (shru (tw L g) 5)) :=
      hat.2.2.2.2 _ (by cert_reg_mem)
    obtain ⟨r, ok, he, _⟩ := V5.site_shfl_idx (p := some Regs.reg_shfl_1_dst1)
      (mv := i32 (-1)) (bv := 0) (cv := 31) hc Shard0.code_shfl_1 rfl (by decide) hb
      (by simp only [readValue, readReg, hr]; rfl) rfl rfl rfl hf
    exact ⟨r, ok, congrArg Event.kind he⟩

theorem shapeAt_relinq (hp : Pre P L m) (x1 x2 : BitVec 64) :
    SiteShape L g ⟨.relinq, x1, x2⟩ := by
  intro t ins e o _ _ hc hf
  have he := V5.site_tc_relinquish hc Shard0.code_tc_1 (by simp [hp.block]) hf
  exact congrArg Event.kind he.1

theorem shapeAt_bar (x1 x2 : BitVec 64) :
    SiteShape L g ⟨.bar, x1, x2⟩ := by
  intro t ins e o _ _ hc hf
  have he := V5.site_bar_sync (id := 0) hc Shard0.code_bar_0 rfl (by decide) hf
  exact congrArg Event.kind he.1

/-- **The event a state of the startup fires is the event of its site.** -/
theorem shape (hp : Pre P L m) {d : D} : SiteShape L g d := by
  obtain ⟨s, x1, x2⟩ := d
  cases s with
  | sh j => exact shapeAt_sh hp j x1 x2
  | elect j => exact shapeAt_elect j x1 x2
  | init n => exact shapeAt_init hp n x1 x2
  | fence => exact shapeAt_fence x1 x2
  | alloc => exact shapeAt_alloc hp false x1 x2
  | allocSt => exact shapeAt_alloc hp true x1 x2
  | ld => exact shapeAt_ld hp x1 x2
  | trap => exact shapeAt_trap x1 x2
  | relinq => exact shapeAt_relinq hp x1 x2
  | bar => exact shapeAt_bar x1 x2
  | enter r => exact fun _ _ _ _ => trivial

end
/-- **A startup event is no wait and no exit**, and at the barrier site it is `bar.sync 0`. -/
theorem ev_quiet {d : D} {e : Event} (hev : Ev L g d e) (hx : exitOf d = none) :
    (∀ l q ok b sc, e.kind ≠ .wait l q ok b sc) ∧ e.kind ≠ .exit ∧
      (d.site = .bar → e.kind = .bar 0 none .sync) := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j => fin_cases j <;> obtain ⟨r, ok, hk⟩ := hev <;> simp [hk]
  | elect j => obtain ⟨inst, ld, -, hk⟩ := hev; simp [hk]
  | allocSt => obtain ⟨col, -, hk⟩ := hev; simp [hk]
  | ld => rcases hev with ⟨a, bs, hk⟩ | ⟨f, hk⟩ <;> simp [hk]
  | enter r => simp [exitOf] at hx
  | init n => simp only [Ev] at hev; simp [hev]
  | fence => simp only [Ev] at hev; simp [hev]
  | alloc => simp only [Ev] at hev; simp [hev]
  | trap => simp only [Ev] at hev; simp [hev]
  | relinq => simp only [Ev] at hev; simp [hev]
  | bar => simp only [Ev] at hev; simp [hev]

/-- **The startup's collectives**: no startup event is a vote, and a shuffle is fired at a
shuffle site. -/
theorem ev_coll {d : D} {e : Event} (hev : Ev L g d e) (hx : exitOf d = none) :
    voteClass e.kind = none ∧
      ∀ md a b c r ok, e.kind = .shfl md a b c r ok → ∃ j, d.site = .sh j := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j => fin_cases j <;> obtain ⟨r, ok, hk⟩ := hev <;> simp [hk, voteClass]
  | elect j => obtain ⟨inst, ld, -, hk⟩ := hev; simp [hk, voteClass]
  | allocSt => obtain ⟨col, -, hk⟩ := hev; simp [hk, voteClass]
  | ld => rcases hev with ⟨a, bs, hk⟩ | ⟨f, hk⟩ <;> simp [hk, voteClass]
  | enter r => simp [exitOf] at hx
  | init n => simp only [Ev] at hev; simp [hev, voteClass]
  | fence => simp only [Ev] at hev; simp [hev, voteClass]
  | alloc => simp only [Ev] at hev; simp [hev, voteClass]
  | trap => simp only [Ev] at hev; simp [hev, voteClass]
  | relinq => simp only [Ev] at hev; simp [hev, voteClass]
  | bar => simp only [Ev] at hev; simp [hev, voteClass]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
end
