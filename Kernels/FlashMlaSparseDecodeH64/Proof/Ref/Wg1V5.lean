-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.IdleSite
public import Lemmas.V5.Machine
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard4
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard5
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.AssumptionRules
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.ReturnV5
import Lemmas.V5.Cert.UnrollCheck
import Lemmas.V5.SiteStep.Sync

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1V5
open PTX PTX.V5 PTX.V5.Cert

variable {L : Launch} {g : Nat} {t : TState} {ins : Instr} {e : Event}
  {o : Option TState}

theorem releaseSite :
    ∃ i, kernel.code[1842]? = some i ∧ i.op.isLocal = false ∧ i.guard = none :=
  ⟨Shard3.instr_setMaxReg_1, Shard3.code_setMaxReg_1, rfl, rfl⟩

/-- Warpgroup 1 releases its registers and advances to the shuffle. -/
theorem release (hc : kernel.code[1842]? = some ins)
    (hf : Fires 1842 (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ i, e = ⟨1842, .setMaxReg false 72 i⟩ ∧ o = some (PTX.next t) :=
  site_set_max_reg hc Shard3.code_setMaxReg_1 rfl hf

theorem shuffleSite :
    ∃ i, kernel.code[1843]? = some i ∧ i.op.isLocal = false ∧ i.guard = none :=
  ⟨Shard3.instr_shfl_2, Shard3.code_shfl_2, rfl, rfl⟩

/-- The head shuffle sends the warp index and records the received word and validity. -/
theorem shuffle {word : BitVec 64} (hb : L.block = 384)
    (hc : kernel.code[1843]? = some ins) (hr : t.regs 464 = some (.bits 32 word))
    (hf : Fires 1843 (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ recv ok, e = ⟨1843, .shfl .idx (.bits 32 word) 0 31 recv ok⟩ ∧
      o = some (PTX.next (setReg (setReg t 558 recv) 10 (.pred ok))) := by
  exact site_shfl_idx (p := some 10) hc Shard3.code_shfl_2 rfl rfl
    (by rw [hb]) (by simp only [readValue, readReg, hr]; rfl) rfl rfl rfl hf

theorem idleBarSite :
    ∃ i, kernel.code[2604]? = some i ∧ i.op.isLocal = false ∧ i.guard = none :=
  ⟨Shard5.instr_bar_14, Shard5.code_bar_14, rfl, rfl⟩

/-- The idle warp participates in the full CTA's named barrier. -/
theorem idleBar (hb : L.block = 384) (hc : kernel.code[2604]? = some ins)
    (hid : t.regs 923 = some (.bits 32 12)) (hn : t.regs 924 = some (.bits 32 384))
    (hf : Fires 2604 (eventTmpl Assumptions.all L g t ins.op) e o) :
    e = ⟨2604, .bar 12 none .sync⟩ ∧ o = some (PTX.next t) := by
  have h := site_bar_sync_n (id := 12) (n := 384) hc Shard5.code_bar_14
    (by simp only [readBits, readReg, hid]; rfl) (by decide)
    (by simp only [readBits, readReg, hn]; rfl) (by decide) hf
  simpa [hb] using h

theorem topkLengthSite :
    ∃ i, kernel.code[2596]? = some i ∧ i.op.isLocal = false ∧ i.guard = none :=
  ⟨Shard5.instr_load_41, Shard5.code_load_41, rfl, rfl⟩

theorem extraLengthSite :
    ∃ i, kernel.code[2601]? = some i ∧ i.op.isLocal = false ∧ i.guard = none :=
  ⟨Shard5.instr_load_42, Shard5.code_load_42, rfl, rfl⟩

theorem topkLengthTmpl (hc : kernel.code[2596]? = some ins) :
    eventTmpl Assumptions.all L g t ins.op =
      loadTmpl Assumptions.all L g t .global true 32 [921] 3106 0 :=
  congrArg (fun i : Instr => eventTmpl Assumptions.all L g t i.op)
    (Option.some.inj (hc.symm.trans Shard5.code_load_41))

theorem extraLengthTmpl (hc : kernel.code[2601]? = some ins) :
    eventTmpl Assumptions.all L g t ins.op =
      loadTmpl Assumptions.all L g t .global true 32 [922] 3108 0 :=
  congrArg (fun i : Instr => eventTmpl Assumptions.all L g t i.op)
    (Option.some.inj (hc.symm.trans Shard5.code_load_42))

private theorem lengthLoad {pc dst base : Nat}
    (hf : Fires pc (loadTmpl Assumptions.all L g t .global true 32 [dst] base 0) e o) :
    (∃ acc bs, e.kind = .nc acc bs ∧ o = some (afterLoad t [dst] bs)) ∨
      (∃ f, e.kind = .ub f ∧ o = none) := by
  unfold loadTmpl at hf
  split at hf
  · exact .inr ⟨_, congrArg Event.kind hf.1, hf.2⟩
  · simp only [↓reduceIte] at hf
    split at hf
    · obtain ⟨bs, _, rfl, h⟩ := hf
      exact .inl ⟨_, bs, rfl, h⟩
    · exact .inr ⟨_, congrArg Event.kind hf.1, hf.2⟩

theorem lengthShape {pc dst base : Nat}
    (hf : Fires pc (loadTmpl Assumptions.all L g t .global true 32 [dst] base 0) e o) :
    (∃ acc bs, e.kind = .nc acc bs) ∨ ∃ f, e.kind = .ub f := by
  rcases lengthLoad hf with ⟨acc, bs, hk, _⟩ | ⟨f, hk, _⟩
  · exact .inl ⟨acc, bs, hk⟩
  · exact .inr ⟨f, hk⟩

private theorem lengthFired {u : TState} {pc dst base : Nat}
    (hf : Fires pc (loadTmpl Assumptions.all L g t .global true 32 [dst] base 0) e (some u)) :
    ∃ acc bs, e.kind = .nc acc bs ∧ u = afterLoad t [dst] bs := by
  rcases lengthLoad hf with ⟨acc, bs, hk, hu⟩ | ⟨_, _, hu⟩
  · exact ⟨acc, bs, hk, Option.some.inj hu⟩
  · cases hu

private theorem idleBarSetup (hp : t.pc = 2602) (hf : t.fault = none) :
    let u := PTX.next (PTX.next (setReg (setReg t 923 (.bits 32 12)) 924 (.bits 32 384)))
    Core.run kernel Assumptions.all L g 2 t = some u := by
  dsimp only
  apply runPath_generic Paths5.path_load_42_to_bar_14_ok
  refine execPath_step (t1 := PTX.next (setReg t 923 (.bits 32 12))) hp ?_ ?_
  · apply execInstr_unguarded hf rfl
    obtain ⟨pc, _, _, _, _, _⟩ := t
    change pc = 2602 at hp
    subst pc
    rfl
  · refine execPath_step (t := PTX.next (setReg t 923 (.bits 32 12))) ?_ ?_ rfl
    · simp only [PTX.next, setReg, hp]
    · have hFault : (PTX.next (setReg t 923 (.bits 32 12))).fault = none := hf
      apply execInstr_unguarded hFault rfl
      obtain ⟨pc, _, _, _, _, _⟩ := t
      change pc = 2602 at hp
      subst pc
      rfl

/-- The extra length load advances to barrier 12 on reconstructible bytes. -/
theorem extraLengthStep {u : TState} (hp : t.pc = 2601) (hs : t.sub = 0)
    (ha : t.acc = []) (ht : t.fault = none) (hc : kernel.code[2601]? = some ins)
    (hf : Fires 2601 (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    ∃ acc bs, e.kind = .nc acc bs ∧
      ((∃ f, rebuild 3 bs = .error f ∧ u.fault = some f) ∨
        ∃ v s, rebuild 3 bs = .ok v ∧
          Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s ∧
          s.pc = 2604 ∧ s.sub = 0 ∧ s.acc = [] ∧ s.fault = none ∧
          s.regs 923 = some (.bits 32 12) ∧ s.regs 924 = some (.bits 32 384)) := by
  rw [extraLengthTmpl hc] at hf
  obtain ⟨acc, bs, he, rfl⟩ := lengthFired hf
  refine ⟨acc, bs, he, ?_⟩
  cases hbs : rebuild 3 bs with
  | error f => exact .inl ⟨f, rfl, by simp [afterLoad, hbs]⟩
  | ok v =>
    rw [Core.afterLoad_ok hs ha hbs]
    let s0 := { setReg t 922 v with pc := t.pc + 1, sub := 0, acc := [] }
    let s := PTX.next (PTX.next (setReg (setReg s0 923 (.bits 32 12)) 924 (.bits 32 384)))
    refine .inr ⟨v, s, rfl, Core.run_rtg (idleBarSetup (by simp only [hp]) ht), ?_⟩
    exact ⟨by simp only [s, s0, hp, PTX.next, setReg], rfl, rfl, ht,
      by simp [s, PTX.next, setReg], by simp [s, PTX.next, setReg]⟩

/-- Zero is the null length pointer in the idle code. -/
abbrev nullPtr (ptr : BitVec 64) : Bool :=
  compare .eq .b 64 (truncBits 64 ptr) (truncBits 64 (BitVec.ofInt 64 0))

abbrev rowOffset (row : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((truncBits 32 row).toNat * (truncBits 32 (BitVec.ofInt 64 4)).toNat)

/-- The address computed for the extra length when its pointer is set. -/
abbrev extraAddr (ptr row : BitVec 64) : BitVec 64 :=
  truncBits 64 (truncBits 64 ptr + truncBits 64 (rowOffset row))

private theorem plainInt {pc : Nat} {i : IntInstr}
    (hp : t.pc = pc)
    (hpc : pc ∈ [1844, 1846, 1848, 2588, 2592, 2594, 2595, 2597, 2599, 2600]) :
    execLocalA Assumptions.all L g t (.int i) = execLocal L g t (.int i) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
  apply execLocalA_of_noSeg_noRule (asms_segment_free L g t)
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try rfl
  · have hA : t.pc ∉ paramAdds := by
      rw [hp]
      rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hB : t.pc ∉ prefetchTensorMapSites := by
      rw [hp]
      rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [Assumptions.paramPointers, hA, hB]
  · have hA : t.pc ∉ Assumptions.sharedBitsSites := by
      rw [hp]
      rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hB : Assumptions.peerPack t.pc = none := by
      rw [hp]
      rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [Assumptions.sharedBits, Assumptions.deadPackRule, hA,
      Assumptions.peerPackRule_of_none hB]

private def afterTest (t : TState) (pred target : Nat) (taken : Bool) : TState :=
  let u := PTX.next (setReg t pred (.pred taken))
  if taken then { u with pc := target } else PTX.skip u

private theorem lengthPointerRun {pc src pred dest : Nat} {ptr : BitVec 64}
    (hc : checkCodeTable kernel
      [(pc, ⟨none, .int ⟨.setp .eq none, .int .b 64, false, [some pred], [.reg src, .imm 0]⟩⟩),
        (pc + 1, ⟨some (pred, false), .bra dest false⟩)])
    (hsite : pc = 2592 ∨ pc = 2597) (hp : t.pc = pc) (hf : t.fault = none)
    (hr : t.regs src = some (.bits 64 ptr)) :
    Core.run kernel Assumptions.all L g 2 t = some (afterTest t pred dest (nullPtr ptr)) := by
  apply runPath_generic hc
  let u := PTX.next (setReg t pred (.pred (nullPtr ptr)))
  refine execPath_step (t1 := u) hp (execInstr_unguarded hf rfl ?_) ?_
  · rw [plainInt hp (by rcases hsite with rfl | rfl <;> simp)]
    change (do
      let x ← readBits L g t 64 (.reg src)
      let y ← readBits L g t 64 (.imm 0)
      pure (PTX.next (setReg t pred (.pred (compare .eq .b 64 x y))))) = .ok u
    rw [show readBits L g t 64 (.reg src) = .ok (truncBits 64 ptr) by
      simp only [readBits, readReg, hr]; rfl]
    rfl
  · refine execPath_step (t := u) (by simp only [u, PTX.next, setReg, hp]) ?_ rfl
    have hup : u.regs pred = some (.pred (nullPtr ptr)) := by simp [u, PTX.next, setReg]
    have hbranch : execLocalA Assumptions.all L g u (.bra dest false) =
        .ok { u with pc := dest } := by
      rw [execLocalA_of_noSeg_noRule (asms_segment_free L g u) (bra_rule u)]
      rfl
    simpa [afterTest, u] using
      execInstr_guarded_ite (neg := false) (show u.fault = none from hf) hup rfl hbranch

private theorem lengthAddressRun {pc src tmp dst : Nat} {ptr row : BitVec 64}
    (hc : checkCodeTable kernel
      [(pc, ⟨none, .int ⟨.mul .wide, .int .u 32, false, [some tmp], [.reg 460, .imm 4]⟩⟩),
        (pc + 1, ⟨none, .int ⟨.add, .int .s 64, false, [some dst], [.reg src, .reg tmp]⟩⟩)])
    (hsite : pc = 2594 ∨ pc = 2599) (hfresh : src ≠ tmp)
    (hp : t.pc = pc) (hf : t.fault = none) (hr : t.regs src = some (.bits 64 ptr))
    (hrow : t.regs 460 = some (.bits 32 row)) :
    let u := PTX.next (setReg t tmp (.bits 64 (rowOffset row)))
    let v := PTX.next (setReg u dst (.bits 64 (extraAddr ptr row)))
    Core.run kernel Assumptions.all L g 2 t = some v := by
  dsimp only
  apply runPath_generic hc
  let u := PTX.next (setReg t tmp (.bits 64 (rowOffset row)))
  refine execPath_step (t1 := u) hp (execInstr_unguarded hf rfl ?_) ?_
  · rw [plainInt hp (by rcases hsite with rfl | rfl <;> simp)]
    change (do
      let x ← readBits L g t 32 (.reg 460)
      let y ← readBits L g t 32 (.imm 4)
      pure (PTX.next (setReg t tmp (.bits 64 (BitVec.ofNat 64 (x.toNat * y.toNat)))))) = .ok u
    rw [show readBits L g t 32 (.reg 460) = .ok (truncBits 32 row) by
      simp only [readBits, readReg, hrow]; rfl]
    rfl
  · have hu : u.pc = pc + 1 := by simp only [u, PTX.next, setReg, hp]
    refine execPath_step (t := u) hu (execInstr_unguarded (show u.fault = none from hf) rfl ?_) rfl
    rw [plainInt hu (by rcases hsite with rfl | rfl <;> simp)]
    have hp' : u.regs src = some (.bits 64 ptr) := by
      simpa [u, PTX.next, setReg, Function.update, hfresh] using hr
    have hr' : u.regs tmp = some (.bits 64 (rowOffset row)) := by simp [u, PTX.next, setReg]
    change execInt L g u ⟨.add, .int .s 64, false, [some dst], [.reg src, .reg tmp]⟩ = _
    simp only [execInt, readValue, readBits, readReg, hp', hr', bind, Except.bind,
      pure, Except.pure, DType.width]
    rfl

/-- After the top-k length read, check for a fault and follow the extra pointer's branch. -/
theorem topkLengthStep {u : TState} {ptr row : BitVec 64}
    (hp : t.pc = 2596) (hs : t.sub = 0) (ha : t.acc = []) (ht : t.fault = none)
    (hptr : t.regs 3016 = some (.bits 64 ptr)) (hrow : t.regs 460 = some (.bits 32 row))
    (hc : kernel.code[2596]? = some ins)
    (hf : Fires 2596 (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    ∃ acc bs, e.kind = .nc acc bs ∧
      ((∃ f, rebuild 3 bs = .error f ∧ u.fault = some f) ∨
        ∃ v s, rebuild 3 bs = .ok v ∧
          Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s ∧
          s.sub = 0 ∧ s.acc = [] ∧ s.fault = none ∧
          (if nullPtr ptr then
            s.pc = 2604 ∧ s.regs 923 = some (.bits 32 12) ∧ s.regs 924 = some (.bits 32 384)
          else
            s.pc = 2601 ∧ s.regs 3108 = some (.bits 64 (extraAddr ptr row)))) := by
  rw [topkLengthTmpl hc] at hf
  obtain ⟨acc, bs, he, rfl⟩ := lengthFired hf
  refine ⟨acc, bs, he, ?_⟩
  cases hbs : rebuild 3 bs with
  | error f => exact .inl ⟨f, rfl, by simp [afterLoad, hbs]⟩
  | ok v =>
    rw [Core.afterLoad_ok hs ha hbs]
    let s0 := { setReg t 921 v with pc := t.pc + 1, sub := 0, acc := [] }
    have hstart := lengthPointerRun (L := L) (g := g) (t := s0)
      Paths5.path_load_41_branch_ok (.inr rfl) (by simp only [s0, hp]) ht
      (by simpa [s0, setReg] using hptr)
    by_cases hz : nullPtr ptr = true
    · simp only [hz, afterTest, ↓reduceIte] at hstart ⊢
      let s2 := { PTX.next (setReg s0 68 (.pred true)) with pc := 2602 }
      let s := PTX.next (PTX.next (setReg (setReg s2 923 (.bits 32 12)) 924 (.bits 32 384)))
      have hr := idleBarSetup (L := L) (g := g) (t := s2) rfl ht
      refine .inr ⟨v, s, rfl, Core.run_rtg (Core.run_comp hstart hr), rfl, rfl, ht, rfl, ?_, ?_⟩ <;>
        simp [s, PTX.next, setReg]
    · have hz' : nullPtr ptr = false := Bool.eq_false_iff.mpr hz
      simp only [hz', afterTest, Bool.false_eq_true, ↓reduceIte] at hstart ⊢
      let s2 := PTX.skip (PTX.next (setReg s0 68 (.pred false)))
      let s3 := PTX.next (setReg s2 3109 (.bits 64 (rowOffset row)))
      let s := PTX.next (setReg s3 3108 (.bits 64 (extraAddr ptr row)))
      have hpc : s2.pc = 2599 := by simp only [s2, s0, hp, PTX.skip, PTX.next, setReg]
      have hr := lengthAddressRun (L := L) (g := g)
        Paths5.path_load_41_fall_to_load_42_ok (.inr rfl) (by decide) hpc ht
        (by simpa [s2, s0, PTX.skip, PTX.next, setReg] using hptr)
        (by simpa [s2, s0, PTX.skip, PTX.next, setReg] using hrow)
      refine .inr ⟨v, s, rfl, Core.run_rtg (Core.run_comp hstart hr), rfl, rfl, ht, ?_, ?_⟩
      · simp only [s, s3, hpc, PTX.next, setReg]
      · simp [s, PTX.next, setReg]

abbrev testWord (cmp : Cmp) (word : BitVec 64) (imm : Int) : Bool :=
  compare cmp .b 32 (truncBits 32 word) (truncBits 32 (BitVec.ofInt 64 imm))

private theorem dispatchTest {pc pred target : Nat} {cmp : Cmp} {imm : Int} {word : BitVec 64}
    (hcert : checkCodeTable kernel
      [(pc, ⟨none, .int ⟨.setp cmp none, .int .b 32, false, [some pred], [.reg 558, .imm imm]⟩⟩),
        (pc + 1, ⟨some (pred, false), .bra target false⟩)])
    (hs : pc = 1844 ∨ pc = 1846 ∨ pc = 1848) (hcmp : cmp.intOk .b = true)
    (hp : t.pc = pc) (hf : t.fault = none) (hr : t.regs 558 = some (.bits 32 word)) :
    Core.run kernel Assumptions.all L g 2 t =
      some (afterTest t pred target (testWord cmp word imm)) := by
  apply runPath_generic hcert
  let taken := testWord cmp word imm
  let u := PTX.next (setReg t pred (.pred taken))
  refine execPath_step (t1 := u) hp ?_ ?_
  · apply execInstr_unguarded hf rfl
    rw [plainInt hp (by rcases hs with rfl | rfl | rfl <;> simp)]
    have hRule : (IntInstr.mk (.setp cmp none) (.int .b 32) false [some pred]
        [.reg 558, .imm imm]).rule = some .threadInt := by
      change (if cmp.intOk .b then some RuleId.threadInt else none) = _
      simp [hcmp]
    simp only [execLocal, Op.rule, hRule]
    change (do
      let x ← readBits L g t 32 (.reg 558)
      let y ← readBits L g t 32 (.imm imm)
      pure (PTX.next (setReg t pred (.pred (compare cmp .b 32 x y))))) = .ok u
    rw [show readBits L g t 32 (.reg 558) = .ok (truncBits 32 word) by
      simp only [readBits, readReg, hr]; rfl]
    rfl
  · refine execPath_step (t := u) (by simp only [u, PTX.next, setReg, hp]) ?_ rfl
    have hup : u.regs pred = some (.pred taken) := setReg_eq
    have hbranch : execLocalA Assumptions.all L g u (.bra target false) =
        .ok { u with pc := target } := by
      rw [execLocalA_of_noSeg_noRule (asms_segment_free L g u) (bra_rule u)]
      rfl
    have hstep := execInstr_guarded_ite (neg := false) (show u.fault = none from hf) hup
      (by rfl) hbranch
    simpa [afterTest, u, taken] using hstep

private theorem afterTest_regs {pred target r : Nat} {taken : Bool} (hne : r ≠ pred) :
    (afterTest t pred target taken).regs r = t.regs r := by
  cases taken <;> simp [afterTest, PTX.next, PTX.skip, setReg, Function.update, hne]

/-- The idle prefix compares the launch row with the decoded batch size. -/
theorem idleBatchEntry {row batch : BitVec 64} (hp : t.pc = 2588) (hs : t.sub = 0)
    (ha : t.acc = []) (hf : t.fault = none) (hr : t.regs 460 = some (.bits 32 row))
    (hb : t.regs 920 = some (.bits 32 batch)) :
    let past := compare .ge .s 32 (truncBits 32 row) (truncBits 32 batch)
    ∃ u, Core.run kernel Assumptions.all L g 2 t = some u ∧
      u.pc = (if past then 3611 else 2590) ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = none ∧
      ∀ r, r ≠ 66 → u.regs r = t.regs r := by
  dsimp only
  let past := compare .ge .s 32 (truncBits 32 row) (truncBits 32 batch)
  refine ⟨afterTest t 66 3611 past, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc : checkCodeTable kernel (Paths5.path_entry_branch.drop 1) :=
      checkCodeTable_of_slice_extractAt Shard5.shardCode_ok (pcs := [2588, 2589]) (by kernel_rfl)
    apply runPath_generic hc
    let u := PTX.next (setReg t 66 (.pred past))
    refine execPath_step (t1 := u) hp (execInstr_unguarded hf rfl ?_) ?_
    · rw [plainInt hp (by simp)]
      change (do
        let x ← readBits L g t 32 (.reg 460)
        let y ← readBits L g t 32 (.reg 920)
        pure (PTX.next (setReg t 66 (.pred (compare .ge .s 32 x y))))) = .ok u
      rw [show readBits L g t 32 (.reg 460) = .ok (truncBits 32 row) by
        simp only [readBits, readReg, hr]; rfl]
      rw [show readBits L g t 32 (.reg 920) = .ok (truncBits 32 batch) by
        simp only [readBits, readReg, hb]; rfl]
      rfl
    · refine execPath_step (t := u) (by simp only [u, PTX.next, setReg, hp]) ?_ rfl
      have hup : u.regs 66 = some (.pred past) := by simp [u, PTX.next, setReg]
      have hbranch : execLocalA Assumptions.all L g u (.bra 3611 false) =
          .ok { u with pc := 3611 } := by
        rw [execLocalA_of_noSeg_noRule (asms_segment_free L g u) (bra_rule u)]
        rfl
      simpa [afterTest, u, past] using
        execInstr_guarded_ite (neg := false) (show u.fault = none from hf) hup rfl hbranch
  · change (afterTest t 66 3611 past).pc = (if past then 3611 else 2590)
    cases past <;> simp [afterTest, PTX.next, PTX.skip, hp, setReg]
  · cases past <;> simp [afterTest, PTX.next, PTX.skip, setReg, hs]
  · cases past <;> simp [afterTest, PTX.next, PTX.skip, setReg, ha]
  · cases past <;> simp [afterTest, PTX.next, PTX.skip, setReg, hf]
  · intro r hne
    exact afterTest_regs hne

private def mmaMask (t : TState) : TState :=
  PTX.next (setReg (PTX.next (setReg (PTX.next (setReg t 794 (.bits 32 0xffffffff)))
    792 (.bits 32 0))) 793 (.bits 32 0))

private def tmaMask (t : TState) : TState :=
  PTX.next (setReg (PTX.next (setReg (PTX.next (setReg t 663 (.bits 32 0xffffffff)))
    661 (.bits 32 0))) 662 (.bits 32 0))

private theorem mmaSetup (hp : t.pc = 1850) (hf : t.fault = none) :
    Core.run kernel Assumptions.all L g 3 t = some (mmaMask t) := by
  apply runPath_generic Paths3.path_entry_fall_to_elect_6_ok
  obtain ⟨pc, _, _, _, _, fault⟩ := t
  change pc = 1850 at hp
  change fault = none at hf
  subst pc fault
  rfl

private theorem tmaSetup (hp : t.pc = 2162) (hf : t.fault = none) :
    Core.run kernel Assumptions.all L g 3 t = some (tmaMask t) := by
  apply runPath_generic Paths4.path_bar_11_fall_to_elect_7_ok
  obtain ⟨pc, _, _, _, _, fault⟩ := t
  change pc = 2162 at hp
  change fault = none at hf
  subst pc fault
  rfl

/-- The head's comparison and branch for warp 7. -/
theorem indexEntry {word : BitVec 64} (hp : t.pc = 1844) (hs : t.sub = 0) (ha : t.acc = [])
    (hf : t.fault = none) (hr : t.regs 558 = some (.bits 32 word))
    (h7 : testWord .eq word 7 = true) :
    ∃ u, Core.run kernel Assumptions.all L g 2 t = some u ∧ u.pc = 2332 ∧ u.sub = 0 ∧
      u.acc = [] ∧ u.fault = none ∧ ∀ r, r ≠ 11 → u.regs r = t.regs r := by
  refine ⟨afterTest t 11 2332 true, ?_, rfl, hs, ha, hf, ?_⟩
  · simpa only [h7] using
      dispatchTest (L := L) (g := g) Paths3.path_shfl_2_branch_ok (.inl rfl) rfl hp hf hr
  · intro r hm
    exact afterTest_regs hm

private theorem afterIndexTest {word : BitVec 64} (hp : t.pc = 1844) (hf : t.fault = none)
    (hr : t.regs 558 = some (.bits 32 word)) (h7 : testWord .eq word 7 = false) :
    Core.run kernel Assumptions.all L g 2 t = some (afterTest t 11 2332 false) := by
  simpa only [h7] using
    dispatchTest (L := L) (g := g) Paths3.path_shfl_2_branch_ok (.inl rfl) rfl hp hf hr

/-- The head's comparisons and election-mask setup for warp 5. -/
theorem tmaEntry {word : BitVec 64} (hp : t.pc = 1844) (hf : t.fault = none)
    (hr : t.regs 558 = some (.bits 32 word)) (h7 : testWord .eq word 7 = false)
    (h5 : testWord .eq word 5 = true) :
    ∃ u, Core.run kernel Assumptions.all L g 7 t = some u ∧ u.pc = 2165 ∧ u.sub = 0 ∧ u.acc = [] ∧
      u.fault = none ∧ u.regs 662 = some (.bits 32 0) ∧ u.regs 663 = some (.bits 32 0xffffffff) ∧
      ∀ r, r ∉ [11, 12, 661, 662, 663] → u.regs r = t.regs r := by
  let u := afterTest t 11 2332 false
  let v := afterTest u 12 2162 true
  have hu : u.pc = 1846 := by simp only [u, afterTest, PTX.next, PTX.skip, hp, setReg]; rfl
  have hv : v.pc = 2162 := rfl
  have hrun : Core.run kernel Assumptions.all L g 2 u = some v := by
    have hword : u.regs 558 = some (.bits 32 word) := (afterTest_regs (by decide)).trans hr
    simpa only [h5] using dispatchTest (L := L) (g := g) Paths3.path_entry_branch_ok
      (.inr (.inl rfl)) rfl hu hf hword
  refine ⟨tmaMask v, Core.run_comp (Core.run_comp (afterIndexTest hp hf hr h7) hrun)
    (tmaSetup hv hf), rfl, rfl, rfl, hf, ?_, ?_, ?_⟩
  · simp [tmaMask, PTX.next, setReg]
  · simp [tmaMask, PTX.next, setReg]
  · intro r hm
    simp only [List.mem_cons, List.not_mem_nil, not_or] at hm
    simp [tmaMask, PTX.next, setReg, Function.update, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]
    rw [show v.regs r = u.regs r from afterTest_regs hm.2.1]
    exact afterTest_regs hm.1

private theorem afterTmaTest {word : BitVec 64} (hp : t.pc = 1844) (hf : t.fault = none)
    (hr : t.regs 558 = some (.bits 32 word)) (h7 : testWord .eq word 7 = false)
    (h5 : testWord .eq word 5 = false) :
    let u := afterTest t 11 2332 false
    Core.run kernel Assumptions.all L g 4 t = some (afterTest u 12 2162 false) := by
  let u := afterTest t 11 2332 false
  have hu : u.pc = 1846 := by simp only [u, afterTest, PTX.next, PTX.skip, hp, setReg]; rfl
  refine Core.run_comp (n := 2) (afterIndexTest hp hf hr h7) ?_
  have hword : u.regs 558 = some (.bits 32 word) := (afterTest_regs (by decide)).trans hr
  simpa only [h5] using dispatchTest (L := L) (g := g) Paths3.path_entry_branch_ok
    (.inr (.inl rfl)) rfl hu hf hword

private theorem afterMmaTest {word : BitVec 64}
    (hp : t.pc = 1844) (hf : t.fault = none) (hr : t.regs 558 = some (.bits 32 word))
    (h7 : testWord .eq word 7 = false) (h5 : testWord .eq word 5 = false) :
    let u := afterTest (afterTest t 11 2332 false) 12 2162 false
    Core.run kernel Assumptions.all L g 6 t = some (afterTest u 13 2587 (testWord .ne word 4)) := by
  let u := afterTest (afterTest t 11 2332 false) 12 2162 false
  have hu : u.pc = 1848 := by simp only [u, afterTest, PTX.next, PTX.skip, hp, setReg]; rfl
  refine Core.run_comp (n := 2) (afterTmaTest hp hf hr h7 h5) ?_
  have hword : u.regs 558 = some (.bits 32 word) :=
    (afterTest_regs (by decide)).trans ((afterTest_regs (by decide)).trans hr)
  exact dispatchTest Paths3.path_entry_146_ok (.inr (.inr rfl)) rfl hu hf hword

/-- The head's comparisons for a warp that follows the idle code. -/
theorem idleEntry {word : BitVec 64} (hp : t.pc = 1844) (hf : t.fault = none)
    (hr : t.regs 558 = some (.bits 32 word)) (h7 : testWord .eq word 7 = false)
    (h5 : testWord .eq word 5 = false) (h4 : testWord .ne word 4 = true) :
    ∃ u, Core.run kernel Assumptions.all L g 6 t = some u ∧ u.pc = 2587 ∧ u.sub = 0 ∧
      u.acc = [] ∧ u.fault = none ∧ ∀ r, r ∉ [11, 12, 13] → u.regs r = t.regs r := by
  refine ⟨afterTest (afterTest (afterTest t 11 2332 false) 12 2162 false) 13 2587 true,
    ?_, rfl, rfl, rfl, hf, ?_⟩
  · simpa only [h4] using afterMmaTest (L := L) (g := g) hp hf hr h7 h5
  · intro r hm
    simp only [List.mem_cons, List.not_mem_nil, not_or] at hm
    exact (afterTest_regs hm.2.2.1).trans ((afterTest_regs hm.2.1).trans (afterTest_regs hm.1))

/-- The head's comparisons and election-mask setup for warp 4. -/
theorem mmaEntry {word : BitVec 64} (hp : t.pc = 1844) (hf : t.fault = none)
    (hr : t.regs 558 = some (.bits 32 word)) (h7 : testWord .eq word 7 = false)
    (h5 : testWord .eq word 5 = false) (h4 : testWord .ne word 4 = false) :
    ∃ u, Core.run kernel Assumptions.all L g 9 t = some u ∧ u.pc = 1853 ∧ u.sub = 0 ∧ u.acc = [] ∧
      u.fault = none ∧ u.regs 793 = some (.bits 32 0) ∧ u.regs 794 = some (.bits 32 0xffffffff) ∧
      ∀ r, r ∉ [11, 12, 13, 792, 793, 794] → u.regs r = t.regs r := by
  let v := afterTest (afterTest (afterTest t 11 2332 false) 12 2162 false) 13 2587 false
  have hrun : Core.run kernel Assumptions.all L g 6 t = some v := by
    simpa only [h4] using afterMmaTest (L := L) (g := g) hp hf hr h7 h5
  have hv : v.pc = 1850 := by simp only [v, afterTest, PTX.next, PTX.skip, hp, setReg]; rfl
  refine ⟨mmaMask v, Core.run_comp hrun (mmaSetup hv hf), ?_, rfl, rfl, hf, ?_, ?_, ?_⟩
  · simp only [mmaMask, PTX.next, setReg, hv]
  · simp [mmaMask, PTX.next, setReg]
  · simp [mmaMask, PTX.next, setReg]
  · intro r hm
    simp only [List.mem_cons, List.not_mem_nil, not_or] at hm
    simp [mmaMask, PTX.next, setReg, Function.update, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2]
    exact (afterTest_regs hm.2.2.1).trans ((afterTest_regs hm.2.1).trans (afterTest_regs hm.1))


/-- The concrete facts needed by each idle instruction. -/
@[expose]
def idleRegisters (topkPtr extraPtr row : BitVec 64) : IdleSite → TState → Prop
  | .ldA, t => t.regs 460 = some (.bits 32 row) ∧ t.regs 3016 = some (.bits 64 extraPtr) ∧
      t.regs 3106 = some (.bits 64 (extraAddr topkPtr row))
  | .ldB, t => t.regs 3108 = some (.bits 64 (extraAddr extraPtr row))
  | .bar, t => t.regs 923 = some (.bits 32 12) ∧ t.regs 924 = some (.bits 32 384)
  | .ret, _ => True

/-- Idle lane with the launch-selected entry and optional extra length read. -/
@[expose, reducible]
noncomputable def idleMachine (mode : SafetyMode) (L : Launch) (g : Nat) (entry : IdleSite)
    (topkPtr extraPtr row : BitVec 64) : SiteMachine mode kernel Assumptions.all L g where
  D := IdleSite
  init := entry
  pc := IdleSite.pc
  AtD s t := t.pc = s.pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧
    idleRegisters topkPtr extraPtr row s t
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk _ gd := gd = none
  guardOk_sound _ h := by cases h; rfl
  inv _ := True
  next := Wg1.idleNext (if nullPtr extraPtr then .bar else .ldB)

/-- The two certified pointer tests reach the first length read or barrier 12. -/
theorem idleLengthEntry {topkPtr extraPtr row : BitVec 64} (hp : t.pc = 2592)
    (hs : t.sub = 0) (ha : t.acc = []) (hf : t.fault = none)
    (hrow : t.regs 460 = some (.bits 32 row)) (htop : t.regs 3015 = some (.bits 64 topkPtr))
    (hextra : t.regs 3016 = some (.bits 64 extraPtr)) :
    let s := if nullPtr topkPtr then (if nullPtr extraPtr then .bar else .ldB) else .ldA
    ∃ u, Core.run kernel Assumptions.all L g (if nullPtr topkPtr then 6 else 4) t = some u ∧
      (idleMachine .inline L g s topkPtr extraPtr row).AtD s u := by
  dsimp only
  have hcert : checkCodeTable kernel (Paths5.path_entry_306.drop 2) :=
    checkCodeTable_of_slice_extractAt Shard5.shardCode_ok (pcs := [2592, 2593]) (by kernel_rfl)
  let u := afterTest t 67 2597 (nullPtr topkPtr)
  have hrun : Core.run kernel Assumptions.all L g 2 t = some u :=
    lengthPointerRun hcert (.inl rfl) hp hf htop
  by_cases htop0 : nullPtr topkPtr = true
  · have hpc : u.pc = 2597 := by simp [u, afterTest, htop0]
    have hfu : u.fault = none := by simp [u, afterTest, htop0, PTX.next, setReg, hf]
    have hsrc : u.regs 3016 = some (.bits 64 extraPtr) :=
      (afterTest_regs (by decide)).trans hextra
    let v := afterTest u 68 2602 (nullPtr extraPtr)
    have hv : Core.run kernel Assumptions.all L g 2 u = some v :=
      lengthPointerRun Paths5.path_load_41_branch_ok (.inr rfl) hpc hfu hsrc
    by_cases hextra0 : nullPtr extraPtr = true
    · simp only [htop0, hextra0, ↓reduceIte]
      let w := PTX.next (PTX.next (setReg (setReg v 923 (.bits 32 12)) 924 (.bits 32 384)))
      have hvpc : v.pc = 2602 := by simp [v, afterTest, hextra0]
      have hvf : v.fault = none := by simp [v, afterTest, hextra0, PTX.next, setReg, hfu]
      refine ⟨w, Core.run_comp (Core.run_comp hrun hv) (idleBarSetup hvpc hvf), ?_⟩
      refine ⟨by simp only [w, PTX.next, setReg, hvpc]; rfl, ?_, ?_, hvf, ?_, ?_⟩
      · simpa [w, v, u, afterTest, htop0, hextra0, PTX.next, setReg] using hs
      · simpa [w, v, u, afterTest, htop0, hextra0, PTX.next, setReg] using ha
      · simp [w, PTX.next, setReg]
      · simp [w, PTX.next, setReg]
    · simp only [htop0, hextra0, ↓reduceIte]
      let w := PTX.next (setReg (PTX.next (setReg v 3109 (.bits 64 (rowOffset row))))
        3108 (.bits 64 (extraAddr extraPtr row)))
      have hvpc : v.pc = 2599 := by simp [v, afterTest, hextra0, PTX.next, PTX.skip, hpc, setReg]
      have hvf : v.fault = none := by simp [v, afterTest, hextra0, PTX.next, PTX.skip, setReg, hfu]
      have hr := lengthAddressRun (L := L) (g := g)
        Paths5.path_load_41_fall_to_load_42_ok (.inr rfl) (by decide) hvpc hvf
        ((afterTest_regs (by decide)).trans hsrc)
        ((afterTest_regs (by decide)).trans ((afterTest_regs (by decide)).trans hrow))
      refine ⟨w, Core.run_comp (Core.run_comp hrun hv) hr, ?_⟩
      refine ⟨by simp only [w, PTX.next, setReg, hvpc]; rfl, ?_, ?_, hvf, ?_⟩
      · simp [w, v, u, afterTest, htop0, hextra0, PTX.next, PTX.skip, setReg]
      · simp [w, v, u, afterTest, htop0, hextra0, PTX.next, PTX.skip, setReg]
      · simp [idleRegisters, w, PTX.next, setReg]
  · simp only [htop0]
    let v := PTX.next (setReg (PTX.next (setReg u 3107 (.bits 64 (rowOffset row))))
      3106 (.bits 64 (extraAddr topkPtr row)))
    have hpc : u.pc = 2594 := by simp [u, afterTest, htop0, PTX.next, PTX.skip, hp, setReg]
    have hfu : u.fault = none := by simp [u, afterTest, htop0, PTX.next, PTX.skip, setReg, hf]
    have hru : u.regs 460 = some (.bits 32 row) := (afterTest_regs (by decide)).trans hrow
    have hsrc : u.regs 3016 = some (.bits 64 extraPtr) :=
      (afterTest_regs (by decide)).trans hextra
    have hr := lengthAddressRun (L := L) (g := g) Paths5.path_entry_fall_to_load_41_ok
      (.inl rfl) (by decide) hpc hfu ((afterTest_regs (by decide)).trans htop) hru
    refine ⟨v, Core.run_comp hrun hr, ?_⟩
    refine ⟨by simp only [v, PTX.next, setReg, hpc]; rfl, ?_, ?_, hfu, ?_, ?_, ?_⟩
    · simp [v, u, afterTest, htop0, PTX.next, PTX.skip, setReg]
    · simp [v, u, afterTest, htop0, PTX.next, PTX.skip, setReg]
    · simpa [v, PTX.next, setReg] using hru
    · simpa [v, PTX.next, setReg] using hsrc
    · simp [v, PTX.next, setReg]

/-- Each idle event has the certified landing state in either safety mode. -/
theorem idleStep (mode : SafetyMode) (hb : L.block = 384) {entry : IdleSite}
    {topkPtr extraPtr row : BitVec 64} (s : IdleSite) :
    (idleMachine mode L g entry topkPtr extraPtr row).StepAt s := by
  let C := idleMachine mode L g entry topkPtr extraPtr row
  cases s with
  | ret =>
    refine ⟨fun _ => ⟨⟨none, .ret⟩, ReturnV5.code rfl, rfl, rfl⟩, ?_⟩
    intro t e u ins _ _ hc hf
    exact (ReturnV5.noContinuation rfl hc hf).elim
  | bar =>
    refine ⟨fun _ => idleBarSite, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨hpc, hs, ha, ht, hid, hn⟩ := hat
    obtain ⟨_, hu⟩ := idleBar hb hc hid hn hf
    cases hu
    have hnext : (PTX.next t).pc = 2605 := by simp only [PTX.next, hpc]; rfl
    refine .inl (.inr ⟨.ret, { PTX.next t with pc := 3611 }, rfl,
      ReturnV5.fromIdle hnext ht, ?_⟩)
    exact SiteMachine.good_of_atD (C := C) ⟨rfl, hs, ha, ht, trivial⟩ trivial
  | ldB =>
    refine ⟨fun _ => extraLengthSite, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨hpc, hs, ha, ht, _⟩ := hat
    obtain ⟨_, bs, he, hnext⟩ := extraLengthStep hpc hs ha ht hc hf
    rcases hnext with ⟨_, hbs, hFault⟩ | ⟨_, v, hbs, hr, hpc', hs', ha', ht', h1, h2⟩
    · exact .inr ⟨by simp [idleMachine, Wg1.idleNext, Wg1.afterNc, he, hbs],
        Core.Machine.dead_of_fault hFault⟩
    · refine .inl (.inr ⟨.bar, v, by simp [idleMachine, Wg1.idleNext, Wg1.afterNc, he, hbs],
        hr, ?_⟩)
      exact SiteMachine.good_of_atD (C := C) ⟨hpc', hs', ha', ht', h1, h2⟩ trivial
  | ldA =>
    refine ⟨fun _ => topkLengthSite, ?_⟩
    intro t e u ins hat _ hc hf
    obtain ⟨hpc, hs, ha, ht, hrow, hptr, _⟩ := hat
    obtain ⟨_, bs, he, hnext⟩ := topkLengthStep hpc hs ha ht hptr hrow hc hf
    rcases hnext with ⟨_, hbs, hFault⟩ | ⟨_, v, hbs, hr, hs', ha', ht', hland⟩
    · exact .inr ⟨by simp [idleMachine, Wg1.idleNext, Wg1.afterNc, he, hbs],
        Core.Machine.dead_of_fault hFault⟩
    · by_cases hnull : nullPtr extraPtr = true
      · obtain ⟨hpc', h1, h2⟩ := ite_eq_left hnull ▸ hland
        refine .inl (.inr ⟨.bar, v, ?_, hr, ?_⟩)
        · simp [idleMachine, Wg1.idleNext, Wg1.afterNc, he, hbs, hnull]
        · exact SiteMachine.good_of_atD (C := C) ⟨hpc', hs', ha', ht', h1, h2⟩ trivial
      · obtain ⟨hpc', h1⟩ := ite_eq_right hnull ▸ hland
        refine .inl (.inr ⟨.ldB, v, ?_, hr, ?_⟩)
        · simp [idleMachine, Wg1.idleNext, Wg1.afterNc, he, hbs, hnull]
        · exact SiteMachine.good_of_atD (C := C) ⟨hpc', hs', ha', ht', h1⟩ trivial

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1V5
