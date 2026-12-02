-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard4
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard5
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard7
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.AssumptionRules
import Lemmas.Exec.Execution.EventFrameSource
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.SiteStep.Sync

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.ReturnV5
open PTX PTX.V5 PTX.V5.Cert PTX.EventFrame

variable {A : List Assumption} {L : Launch} {g pc : Nat}
  {t : TState} {ins : Instr} {e : Event}

/-- The common return instruction, shared by all of the roles. -/
theorem code (hp : pc = 3611) : kernel.code[pc]? = some ⟨none, .ret⟩ := by
  subst pc
  exact Shard7.code_exit_0

/-- The certified common return emits an exit and has no continuation. -/
theorem fired (hp : pc = 3611) (hc : kernel.code[pc]? = some ins) {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) : e = ⟨pc, .exit⟩ ∧ o = none := by
  exact site_ret hc (code hp) hf

theorem noContinuation (hp : pc = 3611) (hc : kernel.code[pc]? = some ins) {u : TState}
    (hf : Fires pc (eventTmpl A L g t ins.op) e (some u)) : False := by
  cases (fired hp hc hf).2

private theorem jump
    (hcode : checkCodeTable kernel [(pc, ⟨none, .bra 3611 true⟩)])
    (hp : t.pc = pc) (hf : t.fault = none) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) t { t with pc := 3611 } := by
  apply Core.run_rtg
  apply runPath_generic hcode
  apply execPath_step hp
  · apply execInstr_unguarded hf rfl
    rw [execLocalA_noSegment (asms_segment_free L g t), execLocalRule_of_none (bra_rule t)]
    rfl
  · rfl

/-- The branch after the idle barrier reaches the common return. -/
theorem fromIdle (hp : t.pc = 2605) (hf : t.fault = none) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) t { t with pc := 3611 } :=
  jump Paths5.path_entry_311_ok hp hf

theorem deallocSite :
    ∃ i, kernel.code[1840]? = some i ∧ i.op.isLocal = false ∧ i.guard = none :=
  ⟨Shard3.instr_tc_36, Shard3.code_tc_36, rfl, rfl⟩

/-- A continuing Tensor Memory deallocation takes the certified branch to the return. -/
theorem fromDeallocation {u : TState} (hp : t.pc = 1840) (ht : t.fault = none)
    (hc : kernel.code[1840]? = some ins)
    (hf : Fires 1840 (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u { t with pc := 3611 } := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard3.code_tc_36)
  have hframe : CallbackFrame (· = PTX.next t)
      (eventTmpl Assumptions.all L g t Shard3.instr_tc_36.op) := by
    simp only [Shard3.instr_tc_36, eventTmpl, tcTmpl]
    apply ofExec_frame
    repeat' first
      | rfl
      | exact True.intro
      | (apply allOk_bind; intro)
      | split
  have hu := callbackFrame_fires (P := (· = PTX.next t)) hframe hf
  subst u
  have hnext : (PTX.next t).pc = 1841 := by simp only [PTX.next, hp]
  exact jump Paths3.path_entry_143_ok hnext ht

private theorem closing {idReg countReg : Nat} {o : Option TState}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .barSyncN (.reg idReg) (.reg countReg) false⟩)
    (hid : t.regs idReg = some (.bits 32 12)) (hn : t.regs countReg = some (.bits 32 384))
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    e = ⟨pc, .bar 12 (if 384 = L.block then none else some 384) .sync⟩ ∧
      o = some (PTX.next t) := by
  have h := site_bar_sync_n (id := 12) (n := 384) hc hcode
    (by simp only [readBits, readReg, hid]; rfl) (by decide)
    (by simp only [readBits, readReg, hn]; rfl) (by decide) hf
  change e = ⟨pc, .bar 12 (if 384 = 0 ∨ 384 = L.block then none else some 384) .sync⟩ ∧
    o = some (PTX.next t) at h
  simpa only [Nat.reduceEqDiff, false_or] using h

theorem mmaBarSite :
    ∃ i, kernel.code[2160]? = some i ∧ i.op.isLocal = false ∧ i.guard = none :=
  ⟨Shard4.instr_bar_11, Shard4.code_bar_11, rfl, rfl⟩

theorem mmaBar {o : Option TState} (hc : kernel.code[2160]? = some ins)
    (hid : t.regs 918 = some (.bits 32 12)) (hn : t.regs 919 = some (.bits 32 384))
    (hf : Fires 2160 (eventTmpl Assumptions.all L g t ins.op) e o) :
    e = ⟨2160, .bar 12 (if 384 = L.block then none else some 384) .sync⟩ ∧
      o = some (PTX.next t) :=
  closing (idReg := Regs.reg_bar_11_src0) (countReg := Regs.reg_bar_11_src1)
    hc Shard4.code_bar_11 hid hn hf

theorem fromMmaBar (hp : t.pc = 2161) (hf : t.fault = none) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) t { t with pc := 3611 } :=
  jump Paths4.path_entry_222_ok hp hf

theorem tmaBarSite :
    ∃ i, kernel.code[2330]? = some i ∧ i.op.isLocal = false ∧ i.guard = none :=
  ⟨Shard4.instr_bar_12, Shard4.code_bar_12, rfl, rfl⟩

theorem tmaBar {o : Option TState} (hc : kernel.code[2330]? = some ins)
    (hid : t.regs 790 = some (.bits 32 12)) (hn : t.regs 791 = some (.bits 32 384))
    (hf : Fires 2330 (eventTmpl Assumptions.all L g t ins.op) e o) :
    e = ⟨2330, .bar 12 (if 384 = L.block then none else some 384) .sync⟩ ∧
      o = some (PTX.next t) :=
  closing (idReg := Regs.reg_bar_12_src0) (countReg := Regs.reg_bar_12_src1)
    hc Shard4.code_bar_12 hid hn hf

theorem fromTmaBar (hp : t.pc = 2331) (hf : t.fault = none) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) t { t with pc := 3611 } :=
  jump Paths4.path_entry_266_ok hp hf

theorem indexBarSite :
    ∃ i, kernel.code[2585]? = some i ∧ i.op.isLocal = false ∧ i.guard = none :=
  ⟨Shard5.instr_bar_13, Shard5.code_bar_13, rfl, rfl⟩

theorem indexBar {o : Option TState} (hc : kernel.code[2585]? = some ins)
    (hid : t.regs 659 = some (.bits 32 12)) (hn : t.regs 660 = some (.bits 32 384))
    (hf : Fires 2585 (eventTmpl Assumptions.all L g t ins.op) e o) :
    e = ⟨2585, .bar 12 (if 384 = L.block then none else some 384) .sync⟩ ∧
      o = some (PTX.next t) :=
  closing (idReg := Regs.reg_bar_13_src0) (countReg := Regs.reg_bar_13_src1)
    hc Shard5.code_bar_13 hid hn hf

theorem fromIndexBar (hp : t.pc = 2586) (hf : t.fault = none) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) t { t with pc := 3611 } :=
  jump Paths5.path_entry_304_ok hp hf

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.ReturnV5
