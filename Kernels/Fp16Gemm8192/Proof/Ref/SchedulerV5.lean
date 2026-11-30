-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.Scheduler
public import Kernels.Fp16Gemm8192.Proof.Support.AssumptionFacts
import Kernels.Fp16Gemm8192.Proof.Support.Cluster
import Kernels.Fp16Gemm8192.Proof.Cert.Shard2
import Kernels.Fp16Gemm8192.Proof.Cert.Paths2
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Paths4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.Isa.Tmpl
import Lemmas.Flow.Local
import Tactics.ExecRun

public section

/-! # Pure-PCC v5.3 step & event-spec proofs for the CLC scheduler (`Ref/SchedulerV5.lean`)

Proves `step_sched` (the exact `SiteMachine.StepAt` obligation for every Scheduler state) and
exact event specifications + no-UB (`tmpl_ok`) for all 13 Scheduler sites using `pcc_run`,
`Cert.Shard2`, `Cert.Paths2`, `Cert.Shard4`, `Cert.Paths4`, `Cert.Regs`, and
`Lemmas.V5.SiteStep.{Mem,Sync,Tma}`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Scheduler
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Cert
open Cert.Shard2 Cert.Paths2 Cert.Shard4 Cert.Regs

noncomputable section

/-! ## Private `pcc_run` & arithmetic helpers -/

private theorem execLocalA_prod_none {L : Launch} {g : Nat} {t : TState} {op : Op}
    (h : Assumption.FloatForm.ofOp op = none) :
    execLocalA Prod L g t op = execLocal L g t op :=
  execLocalA_of_noSeg_noRule
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> rfl)
    (prod_localRule_none h L g t)

private theorem execLocalA_prod_move (L : Launch) (g : Nat) (t : TState) (m : MoveInstr) :
    execLocalA Prod L g t (.move m) = execLocal L g t (.move m) :=
  execLocalA_prod_none rfl

private theorem execLocalA_prod_int (L : Launch) (g : Nat) (t : TState) (i : IntInstr) :
    execLocalA Prod L g t (.int i) = execLocal L g t (.int i) :=
  execLocalA_prod_none rfl

private theorem execLocalA_prod_bra (L : Launch) (g : Nat) (t : TState) (target : Nat) (u : Bool) :
    execLocalA Prod L g t (.bra target u) = execLocal L g t (.bra target u) :=
  execLocalA_prod_none rfl

private theorem flip_bits {a : Nat} (ha : a < 2) :
    truncBits 32 (BitVec.ofNat 64 a) ^^^ truncBits 32 (BitVec.ofInt 64 1) =
      BitVec.ofNat 64 (1 - a) := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> decide

private theorem truncBits_phase {a : Nat} (ha : a < 2) :
    (truncBits 32 (BitVec.ofNat 64 a)).toNat % 2 = a := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> decide

private theorem truncBits_ofNat_toNat {a : Nat} (ha : a < 2 ^ 32) :
    (truncBits 32 (BitVec.ofNat 64 a)).toNat = a := by
  have ha64 : a < 2 ^ 64 := by omega
  simp only [truncBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt ha]

private theorem add_b32_128 {a : Nat} (h : a + 128 < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) + truncBits 32 (BitVec.ofInt 64 128)) =
      BitVec.ofNat 64 (a + 128) := by
  apply BitVec.eq_of_toNat_eq
  have ha64 : a < 2 ^ 64 := by omega
  have hak64 : a + 128 < 2 ^ 64 := by omega
  have h128 : (BitVec.ofInt 64 128).toNat = 128 := by decide
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, h128,
    Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hak64,
    Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (by decide : 128 < 2 ^ 32),
    Nat.mod_eq_of_lt (by decide : 128 < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem add_b32_104 {a : Nat} (h : a + 104 < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) + truncBits 32 (BitVec.ofInt 64 104)) =
      BitVec.ofNat 64 (a + 104) := by
  apply BitVec.eq_of_toNat_eq
  have ha64 : a < 2 ^ 64 := by omega
  have hak64 : a + 104 < 2 ^ 64 := by omega
  have h104 : (BitVec.ofInt 64 104).toNat = 104 := by decide
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, h104,
    Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hak64,
    Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (by decide : 104 < 2 ^ 32),
    Nat.mod_eq_of_lt (by decide : 104 < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem add_b32_144 {a : Nat} (h : a + 144 < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) + truncBits 32 (BitVec.ofInt 64 144)) =
      BitVec.ofNat 64 (a + 144) := by
  apply BitVec.eq_of_toNat_eq
  have ha64 : a < 2 ^ 64 := by omega
  have hak64 : a + 144 < 2 ^ 64 := by omega
  have h144 : (BitVec.ofInt 64 144).toNat = 144 := by decide
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, h144,
    Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hak64,
    Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (by decide : 144 < 2 ^ 32),
    Nat.mod_eq_of_lt (by decide : 144 < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem add_b32_128' {a : Nat} (h : a + 128 < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 a + truncBits 32 (BitVec.ofInt 64 128)) =
      BitVec.ofNat 64 (a + 128) := by
  have ha : truncBits 32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    rw [truncBits_ofNat_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [← ha]; exact add_b32_128 h

private theorem add_b32_104' {a : Nat} (h : a + 104 < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 a + truncBits 32 (BitVec.ofInt 64 104)) =
      BitVec.ofNat 64 (a + 104) := by
  have ha : truncBits 32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    rw [truncBits_ofNat_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [← ha]; exact add_b32_104 h

private theorem truncBits_int_0 : truncBits 32 (BitVec.ofInt 64 0) = 0#64 := by decide
private theorem truncBits_int_1 : truncBits 32 (BitVec.ofInt 64 1) = 1#64 := by decide
private theorem truncBits_int_16 : truncBits 32 (BitVec.ofInt 64 16) = 16#64 := by decide
private theorem truncBits_int_neg1 :
    truncBits 32 (BitVec.ofInt 64 (-1)) = BitVec.ofNat 64 Loader.none32 := by decide

private theorem truncBits_int_neg1_toNat :
    (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = Loader.none32 := by decide

private abbrev rExitSkipFast : Nat :=
  match Cert.Paths4.path_bar_21_branch[0]? with
  | some (_, ins) => match ins.guard with | some (r, _) => r | none => 0
  | none => 0

private theorem rExitSkip_eq : rExitSkip = rExitSkipFast := by decide

private theorem setReg_ne {t : TState} {r r' : Nat} {v : Value} (h : r ≠ r') :
    (setReg t r' v).regs r = t.regs r := by
  simp [setReg, Function.update, h]

private theorem setReg_eq {t : TState} {r : Nat} {v : Value} :
    (setReg t r v).regs r = some v := by
  simp [setReg, Function.update]

private theorem electMember_full (L : Launch) (g : Nat) :
    electMember (truncBits 32 (BitVec.ofNat 64 4294967295)).toNat (laneOf L g) := by
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  have ht : (truncBits 32 (BitVec.ofNat 64 4294967295)).toNat = 4294967295 := by decide
  rw [ht]
  unfold electMember
  interval_cases laneOf L g <;> decide

private theorem readBits_reg_b32 {L : Launch} {g r a : Nat} {t : TState}
    (hr : t.regs r = some (b32 a)) :
    readBits L g t 32 (.reg r) = .ok (truncBits 32 (BitVec.ofNat 64 a)) := by
  simp [readBits, readReg, hr, b32, bind, Except.bind, pure, Except.pure]

private theorem readBits_imm_nat {L : Launch} {g n : Nat} {t : TState} (hn : n < 2 ^ 32) :
    readBits L g t 32 (.imm (n : Int)) = .ok (BitVec.ofNat 64 n) := by
  have hn64 : n < 2 ^ 64 := by omega
  have ho : ((n : Int) % ((2 ^ 64 : Nat) : Int)).toNat = n := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
  simp only [readBits, pure, Except.pure, Except.ok.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt, ho,
    Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt hn]

private theorem mk_eq_over {t : TState} {pc : Nat} {m : List (Nat × Value)}
    (hpc : t.pc = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hf : t.fault = none)
    (hm : Holds t.regs m) :
    t = { pc := pc, regs := toRegsOver m t.regs, cf := t.cf,
          sub := 0, acc := [], fault := none } := by
  cases t; simp only at hpc hsub hacc hf hm; subst hpc hsub hacc hf
  rw [toRegsOver_eq_of_holds hm]

private theorem fires_clcQuery_kind {A : List Assumption} {L : Launch} {g pc dst : Nat}
    {q : ClcQuery} {src : Opnd} {t : TState} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.clcQuery q dst src)) e o) :
    (∃ r, e.kind = .clcQuery q r) ∨ (∃ f, e.kind = .ub f) := by
  simp only [eventTmpl, clcTmpl, bind, Except.bind] at hf
  cases hr : readValue L g t 128 src with
  | error f => simp only [hr, ofExec, Fires] at hf; exact .inr ⟨f, by rw [hf.1]⟩
  | ok v =>
    cases v with
    | clc r =>
      cases hq : clcQueryValue q r with
      | error f => simp only [hr, hq, ofExec, Fires] at hf; exact .inr ⟨f, by rw [hf.1]⟩
      | ok res =>
        simp only [hr, hq, pure, Except.pure, ofExec, Fires] at hf
        exact .inl ⟨r, by rw [hf.1]⟩
    | _ =>
      simp only [hr, ofExec, Fires] at hf; exact .inr ⟨.typeMismatch, by rw [hf.1]⟩

/-! ## Event-specification lemmas for all 13 Scheduler sites -/

/-- `.elect`: full-mask warp election at `Ref.refPcs.schedPc .elect`. -/
theorem elect_event {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hs : d.site = .elect) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ inst leader, e = ⟨Ref.refPcs.schedPc .elect, .elect (2 ^ 32 - 1) inst leader⟩ ∧
      o = some (PTX.next (setReg t rElectDst (.pred (laneOf L g == leader)))) := by
  obtain ⟨site, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  have hmask : t.regs reg_elect_2_val = some (b32 4294967295) := hat.2.2.2.2.2.1
  obtain ⟨inst, leader, he, ho⟩ :=
    site_elect hc code_elect_2 (readBits_reg_b32 hmask) (electMember_full L g) hf
  have hm : (truncBits 32 (BitVec.ofNat 64 4294967295)).toNat = 2 ^ 32 - 1 := by decide
  rw [hm] at he
  exact ⟨inst, leader, he, ho⟩

/-- `.ackWait`: poll of own CTA's acknowledgement barrier with parity `d.ap`. -/
theorem ackWait_event_v5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hpre : Pre P L mem0) (hi : Inv d)
    (hs : d.site = .ackWait) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc', e = ⟨Ref.refPcs.schedPc .ackWait, .wait (ackBar L g) d.ap ok true sc'⟩ ∧
      o = some (PTX.next (setReg t rAckWaitDst (.pred ok))) := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  obtain ⟨site, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  have haddr : t.regs reg_mbarWait_13_addr = some (b32 (L.sharedBase + 128)) := hat.2.2.2.2.2.2.1
  have hap : t.regs reg_mbarWait_13_val = some (b32 ap) := hat.2.2.2.2.2.2.2.1
  have hm := mbarLoc_b32 (L := L) (g := g) haddr (by omega) (by omega)
  obtain ⟨ok, sc', he, ho⟩ := site_mbar_wait_at hc code_mbarWait_13 hm (readBits_reg_b32 hap) hf
  rw [truncBits_phase hi.ap] at he
  have hl : (⟨.shared, g / L.block, L.sharedBase + 128⟩ : Loc) = ackBar L g := by
    simp [ackBar, Bar.loc, Bar.off]
  exact ⟨ok, sc', by rw [he, hl], ho⟩

/-- `.tryCancel`: multicast cancellation request naming `respLoc L g` and `respBar L g`. -/
theorem tryCancel_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hpre : Pre P L mem0)
    (hs : d.site = .tryCancel) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.schedPc .tryCancel, .clcIssue ⟨respLoc L g, respBar L g, true⟩
      ((List.range L.grid).filter (fun c => L.clusterOfCta c == L.clusterOfCta (g / L.block)))⟩ ∧
      o = some (PTX.next t) := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  obtain ⟨site, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  have hdst : t.regs reg_clc_2_addr0 = some (b32 (L.sharedBase + 144)) := hat.2.2.2.2.2.1
  have hmb : t.regs reg_clc_2_addr1 = some (b32 (L.sharedBase + 104)) := hat.2.2.2.2.2.2.1
  have hd := effAddr_b32 (L := L) (g := g) hdst (by omega)
  have hm := mbarLoc_b32 (L := L) (g := g) hmb (by omega) (by omega)
  have h16 : (respLoc L g).addr % 16 = 0 := by simp; omega
  obtain ⟨he, ho⟩ := site_clc_try_cancel hc code_clc_2 hd hm h16 hf
  have hrb : (⟨.shared, g / L.block, L.sharedBase + 104⟩ : Loc) = respBar L g := by
    simp [respBar, Bar.loc, Bar.off]
  simpa [hrb] using And.intro he ho

/-- Multicast target membership for `.tryCancel`: every CTA of the cluster below `L.grid`. -/
theorem tryCancel_multicast {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState} {sp : Clc.Spec} {tg : List Nat}
    (hpre : Pre P L mem0) (hs : d.site = .tryCancel) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hk : e.kind = .clcIssue sp tg) :
    ∀ c', c' < L.grid → c' / 2 = g / L.block / 2 → c' ∈ tg := by
  obtain ⟨he, -⟩ := tryCancel_event hpre hs hat hc hf
  rw [he] at hk; cases hk
  intro c' hc' hcl
  simp [List.mem_filter, List.mem_range, hc', clusterOfCta_eq hpre, hcl]

/-- `.arriveTx`: expect-tx arrival of 16 bytes on own CTA's CLC response barrier. -/
theorem arriveTx_event_v5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hpre : Pre P L mem0)
    (hs : d.site = .arriveTx) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ sc', e = ⟨Ref.refPcs.schedPc .arriveTx, .arrive (respBar L g) 16 1 true sc'⟩ ∧
      o = some (PTX.next t) := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  obtain ⟨site, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  have hbar : t.regs reg_mbarArrive_9_addr = some (b32 (L.sharedBase + 104)) := hat.2.2.2.2.2.2.1
  have htx : t.regs reg_mbarArrive_9_val = some (b32 16) := hat.2.2.2.2.2.2.2.1
  have hm := mbarLoc_b32 (L := L) (g := g) hbar (by omega) (by omega)
  obtain ⟨sc', he, ho⟩ := site_mbar_arrive_at (cluster := false) hc code_mbarArrive_9
    (by simpa using hm) (readBits_reg_b32 htx) (readBits_imm_nat (n := 1) (by decide)) hf
  have hl : (⟨.shared, g / L.block, L.sharedBase + 104⟩ : Loc) = respBar L g := by
    simp [respBar, Bar.loc, Bar.off]
  have h16 : (truncBits 32 (BitVec.ofNat 64 16)).toNat = 16 := by decide
  have h1 : (BitVec.ofNat 64 1).toNat = 1 := by decide
  exact ⟨sc', by rw [he, hl, h16, h1], ho⟩

/-- `.clcWait`: poll of own CTA's CLC response barrier with parity `d.cp`. -/
theorem clcWait_event_v5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hpre : Pre P L mem0) (hi : Inv d)
    (hs : d.site = .clcWait) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc', e = ⟨Ref.refPcs.schedPc .clcWait, .wait (respBar L g) d.cp ok true sc'⟩ ∧
      o = some (PTX.next (setReg t rClcWaitDst (.pred ok))) := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  obtain ⟨site, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  have hbar : t.regs reg_mbarWait_14_addr = some (b32 (L.sharedBase + 104)) := hat.2.2.2.2.2.2.1
  have hcp : t.regs reg_mbarWait_14_val = some (b32 cp) := hat.2.2.2.2.2.2.2.2
  have hm := mbarLoc_b32 (L := L) (g := g) hbar (by omega) (by omega)
  obtain ⟨ok, sc', he, ho⟩ := site_mbar_wait_at hc code_mbarWait_14 hm (readBits_reg_b32 hcp) hf
  rw [truncBits_phase hi.cp] at he
  have hl : (⟨.shared, g / L.block, L.sharedBase + 104⟩ : Loc) = respBar L g := by
    simp [respBar, Bar.loc, Bar.off]
  exact ⟨ok, sc', by rw [he, hl], ho⟩

/-- Exact template for `.clcLoad`: 16-byte acquire shared load of `respLoc L g`. -/
theorem tmpl_clcLoad {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcLoad) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op =
      .read { loc := respLoc L g, size := 16, acquire := true, scope := .cta }
        (afterLoad t [rClcLoadDst]) := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  obtain ⟨site, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans code_load_1)
  have haddr : t.regs reg_load_1_addr = some (b32 (L.sharedBase + 144)) := hat.2.2.2.2.2.2.1
  have heff := effAddr_b32 (L := L) (g := g) haddr (by omega)
  dsimp only [instr_load_1, eventTmpl]
  rw [memTmpl_acquire (sp := .shared) (base := reg_load_1_addr) (w := 32) (d := reg_load_1_dst)
    rfl rfl rfl rfl rfl rfl]
  simp only [acquireLoadTmpl, loadTmpl, DType.width, heff, hat.2.1, bind, Except.bind,
    List.length_singleton]
  have helem : elemAcc (respLoc L g) 16 1 0 = .ok { loc := respLoc L g, size := 16 } := by
    unfold elemAcc
    have h16 : (respLoc L g).addr % 16 = 0 := by simp; omega
    simp [h16, Loc.at, pure, Except.pure]
  simp only [helem]
  rfl

/-- `.clcLoad`: 16-byte acquire read of `respLoc L g`. -/
theorem clcLoad_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hpre : Pre P L mem0)
    (hs : d.site = .clcLoad) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ bs, bs.length = 16 ∧
      e = ⟨Ref.refPcs.schedPc .clcLoad,
        .rd { loc := respLoc L g, size := 16, acquire := true, scope := .cta } bs⟩ ∧
      o = some (afterLoad t [rClcLoadDst] bs) := by
  rw [tmpl_clcLoad hpre hs hat hc] at hf
  obtain ⟨bs, hlen, he, ho⟩ := hf
  exact ⟨bs, hlen, by simpa [hs] using he, ho⟩

/-- `.clcStatus`: `is_canceled` query on `d.resp = .clc r`. -/
theorem clcStatus_event {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} {r : ClcResponse} (hs : d.site = .clcStatus)
    (hresp : d.resp = .clc r) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.schedPc .clcStatus, .clcQuery .isCanceled r⟩ ∧
      o = some (PTX.next (setReg t rClcStatusDst (.pred r.firstCta.isSome))) := by
  obtain ⟨site, ap, cp, resp, x⟩ := d; simp only at hs hresp; subst hs hresp
  have hreg : t.regs reg_clc_3_val = some (.clc r) := hat.2.2.2.2.2.2.1
  have hr : readValue L g t 128 (.reg reg_clc_3_val) = .ok (.clc r) := by
    simp [readValue, readReg, hreg, pure, Except.pure]
  exact site_clc_query hc code_clc_3 hr rfl hf

/-- `.clcFirst`: `first.x` query on a cancelling response `d.resp = .clc r`. -/
theorem clcFirst_event {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} {r : ClcResponse} {cx cy cz : BitVec 32}
    (hs : d.site = .clcFirst) (hresp : d.resp = .clc r) (hfc : r.firstCta = some (cx, cy, cz))
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.schedPc .clcFirst, .clcQuery (.first .x) r⟩ ∧
      o = some (PTX.next (setReg t rClcX (.bits 32 (BitVec.ofNat 64 cx.toNat)))) := by
  obtain ⟨site, ap, cp, resp, x⟩ := d; simp only at hs hresp; subst hs hresp
  have hreg : t.regs reg_clc_4_val = some (.clc r) := hat.2.2.2.2.2.2.1
  have hr : readValue L g t 128 (.reg reg_clc_4_val) = .ok (.clc r) := by
    simp [readValue, readReg, hreg, pure, Except.pure]
  have hv : clcQueryValue (.first .x) r = .ok (.bits 32 (BitVec.ofNat 64 cx.toNat)) := by
    simp [clcQueryValue, hfc, pure, Except.pure]
  exact site_clc_query hc code_clc_4 hr hv hf

/-- Any `clcQuery` fired at `.clcFirst` queries the response held in `d.resp`. -/
theorem clcFirst_resp_eq {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} {q : ClcQuery} {r r0 : ClcResponse}
    (hs : d.site = .clcFirst) (hresp : d.resp = .clc r0) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hk : e.kind = .clcQuery q r) : r = r0 := by
  cases hfc : r0.firstCta with
  | some c =>
    obtain ⟨cx, cy, cz⟩ := c
    obtain ⟨he, -⟩ := clcFirst_event hs hresp hfc hat hc hf
    rw [he] at hk; exact (Kind.clcQuery.inj hk).2.symm
  | none =>
    obtain ⟨site, ap, cp, resp, x⟩ := d; simp only at hs hresp; subst hs hresp
    obtain rfl := Option.some.inj (hc.symm.trans code_clc_4)
    have hreg : t.regs reg_clc_4_val = some (.clc r0) := hat.2.2.2.2.2.2.1
    simp only [instr_clc_4, eventTmpl, clcTmpl, readValue, readReg, hreg, clcQueryValue, hfc,
      ofExec, Fires, pure, Except.pure, bind, Except.bind] at hf
    rw [hf.1] at hk; cases hk

/-- `.clcFence`: async shared-CTA proxy fence at `Ref.refPcs.schedPc .clcFence`. -/
theorem clcFence_event {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hs : d.site = .clcFence)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.schedPc .clcFence, .fenceProxy (.async (some (.shared .cta))) none⟩ ∧
      o = some (PTX.next t) := by
  obtain ⟨site, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  exact site_fence_proxy hc code_fence_3 hf

/-- `.ack`: cluster-scope arrival on the cluster leader's acknowledgement barrier. -/
theorem ack_event_v5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .ack) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ sc', e = ⟨Ref.refPcs.schedPc .ack, .arrive (leadAck L g) 0 1 true sc'⟩ ∧
      o = some (PTX.next t) := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  have hcta := cta_lt hpre hg
  obtain ⟨site, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  have hv : t.regs reg_mbarArrive_10_addr = some (ackPtr L g) := hat.2.2.2.2.2.1
  have hm := mbarClusterLoc_ptr hv hg (by rw [hpre.grid] at hcta ⊢; omega)
    (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
  obtain ⟨sc', he, ho⟩ := site_mbar_arrive_at (cluster := true) hc code_mbarArrive_10
    (by simpa using hm) (readBits_imm_nat (n := 0) (by decide))
    (readBits_imm_nat (n := 1) (by decide)) hf
  have hl : (⟨.shared, 2 * (g / L.block / 2), L.sharedBase + 128⟩ : Loc) = leadAck L g := by
    simp [leadAck, Bar.loc, Bar.off]
  exact ⟨sc', by simpa [hl] using he, ho⟩

/-- `.exitArrive`: cluster barrier arrival at `Ref.refPcs.schedPc .exitArrive`. -/
theorem exitArrive_event {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hs : d.site = .exitArrive)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.schedPc .exitArrive, .cluster (.arrive true true)⟩ ∧ o = some (PTX.next t) := by
  obtain ⟨site, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  exact site_cluster hc code_bar_20 hf

/-- `.exitWait`: cluster barrier wait at `Ref.refPcs.schedPc .exitWait`. -/
theorem exitWait_event {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hs : d.site = .exitWait)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.schedPc .exitWait, .cluster (.wait true)⟩ ∧ o = some (PTX.next t) := by
  obtain ⟨site, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  exact site_cluster hc code_bar_21 hf

/-- `.exit`: thread return at `Ref.refPcs.schedPc .exit`. -/
theorem exit_event {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hs : d.site = .exit)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.schedPc .exit, .exit⟩ ∧ o = none := by
  obtain ⟨site, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  exact site_ret hc code_exit_0 hf

/-! ## No-UB guarantee across all 13 Scheduler sites -/

/-- The response a state holds at its queries: any response at `.clcStatus`, a cancelling one at
`.clcFirst`. -/
@[expose] def QueryResp (d : D) : Prop :=
  (d.site = .clcStatus → ∃ r, d.resp = .clc r) ∧
    (d.site = .clcFirst → ∃ r, d.resp = .clc r ∧ r.firstCta.isSome)

private theorem not_ub_of_fires {pc : Nat} {m : Tmpl}
    (h : ∀ f, Fires pc m ⟨pc, .ub f⟩ none → False) (f : Fault) : m ≠ .ub f :=
  fun hm => h f (by rw [hm]; exact ⟨rfl, rfl⟩)

/-- No Scheduler site produces an undefined-behaviour template under `Pre` and `QueryResp`. -/
theorem tmpl_ok {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads) (hi : Inv d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hq : QueryResp d) (f : Fault) : eventTmpl Prod L g t ins.op ≠ .ub f := by
  obtain ⟨site, ap, cp, resp, x⟩ := d
  cases site with
  | elect =>
    exact not_ub_of_fires (fun f hf => by
      obtain ⟨_, _, he, -⟩ := elect_event rfl hat hc hf; cases he) f
  | ackWait =>
    exact not_ub_of_fires (fun f hf => by
      obtain ⟨_, _, he, -⟩ := ackWait_event_v5 hpre hi rfl hat hc hf; cases he) f
  | tryCancel =>
    exact not_ub_of_fires (fun f hf => by
      obtain ⟨he, -⟩ := tryCancel_event hpre rfl hat hc hf; cases he) f
  | arriveTx =>
    exact not_ub_of_fires (fun f hf => by
      obtain ⟨_, he, -⟩ := arriveTx_event_v5 hpre rfl hat hc hf; cases he) f
  | clcWait =>
    exact not_ub_of_fires (fun f hf => by
      obtain ⟨_, _, he, -⟩ := clcWait_event_v5 hpre hi rfl hat hc hf; cases he) f
  | clcLoad =>
    rw [tmpl_clcLoad hpre rfl hat hc]; simp
  | clcStatus =>
    obtain ⟨rr, hr⟩ := hq.1 rfl
    exact not_ub_of_fires (fun f hf => by
      obtain ⟨he, -⟩ := clcStatus_event rfl hr hat hc hf; cases he) f
  | clcFirst =>
    obtain ⟨rr, hr, hsome⟩ := hq.2 rfl
    cases hfc : rr.firstCta with
    | none => simp [hfc] at hsome
    | some c =>
      obtain ⟨cx, cy, cz⟩ := c
      exact not_ub_of_fires (fun f hf => by
        obtain ⟨he, -⟩ := clcFirst_event rfl hr hfc hat hc hf; cases he) f
  | clcFence =>
    exact not_ub_of_fires (fun f hf => by
      obtain ⟨he, -⟩ := clcFence_event rfl hc hf; cases he) f
  | ack =>
    exact not_ub_of_fires (fun f hf => by
      obtain ⟨_, he, -⟩ := ack_event_v5 hpre hg rfl hat hc hf; cases he) f
  | exitArrive =>
    exact not_ub_of_fires (fun f hf => by
      obtain ⟨he, -⟩ := exitArrive_event rfl hc hf; cases he) f
  | exitWait =>
    exact not_ub_of_fires (fun f hf => by
      obtain ⟨he, -⟩ := exitWait_event rfl hc hf; cases he) f
  | exit =>
    exact not_ub_of_fires (fun f hf => by
      obtain ⟨he, -⟩ := exit_event rfl hc hf; cases he) f

/-! ## Shared local path segments (`pcc_run`) -/

/-- From PC `1087` with `rWarp = b32 10`, reach `.exitArrive` with `rExitSkip = .pred true`. -/
private theorem exit_entry_run {L : Launch} {g : Nat} {d : D} {t : TState}
    (hpc : t.pc = Cert.Paths4.pc_path_bulkCopy_48_to_bar_20) (hsub : t.sub = 0)
    (hacc : t.acc = []) (hf : t.fault = none) (hw : t.regs rWarp = some (b32 10)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) t t' ∧
      AtD L g { d with site := .exitArrive } t' := by
  have ht := mk_eq_over hpc hsub hacc hf (m := [(rWarp, b32 10)]) ⟨hw, trivial⟩
  have hev : ∃ t', execPath Prod L g Cert.Paths4.path_bulkCopy_48_to_bar_20 t = some t' ∧
      AtD L g { d with site := .exitArrive } t' := by
    rw [ht]; apply Exists.intro; refine ⟨?_, ?_⟩
    · dsimp only [Cert.Paths4.path_bulkCopy_48_to_bar_20, Cert.Paths4.path_entry_247]
      pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra]
    · simp only [AtD, RegsAt, Ref.refPcs, rExitSkip_eq, PTX.V5.Tactics.reduceToRegsOver]
      exact ⟨trivial, trivial, trivial, trivial, by decide⟩
  obtain ⟨t', hev, hat⟩ := hev
  exact ⟨t', run_rtg (runPath_generic Cert.Paths4.path_bulkCopy_48_to_bar_20_ok hev), hat⟩

/-- From PC `413` (`pc_path_entry_branch`) with `rWarp = b32 10`, `rAp = b32 ap`, `rCp = b32 cp`,
branch on `Loader.leader L g` and reach `loopHead L g`. -/
private theorem loop_head_run {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t : TState} (hpre : Pre P L mem0)
    (hpc : t.pc = pc_path_entry_branch) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hf : t.fault = none) (hw : t.regs rWarp = some (b32 10))
    (hap : t.regs rAp = some (b32 d.ap)) (hcp : t.regs rCp = some (b32 d.cp)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) t t' ∧
      AtD L g { d with site := loopHead L g } t' := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have ht := mk_eq_over hpc hsub hacc hf
    (m := [(rWarp, b32 10), (rCp, b32 d.cp), (rAp, b32 d.ap)]) ⟨hw, hcp, hap, trivial⟩
  have hctaid : (L.clusterCtaidOf (g / L.block)).get Dim.x = g / L.block % 2 := by
    rw [Launch.oneDim_clusterCtaidOf hpre.oneDimLaunch.1,
      Launch.oneDim_rankOfCta hpre.oneDimLaunch.1, hpre.cluster]; rfl
  have hbase_tb : truncBits 32 (BitVec.ofNat 64 L.sharedBase) = BitVec.ofNat 64 L.sharedBase := by
    apply BitVec.eq_of_toNat_eq
    rw [truncBits_ofNat_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hl : (g / L.block) % 2 = 0
  · have hctaid0 : (L.clusterCtaidOf (g / L.block)).get Dim.x = 0 := hctaid.trans hl
    have hlh : loopHead L g = .ackWait := by simp [loopHead, Loader.leader, hl]
    have h128 := add_b32_128' (a := L.sharedBase) (by omega)
    have hev : ∃ t', execPath Prod L g (path_entry_branch ++ path_entry_126) t = some t' ∧
        AtD L g { d with site := loopHead L g } t' := by
      rw [ht]; apply Exists.intro; refine ⟨?_, ?_⟩
      · dsimp only [path_entry_branch, path_entry_125, path_entry_126]
        pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra, sregValue, hctaid0]
      · simp only [hlh, AtD, RegsAt, Ref.refPcs, PTX.V5.Tactics.reduceToRegsOver,
          Nat.add_zero, hbase_tb, h128, b32, and_self]
    obtain ⟨t', hev, hat⟩ := hev
    exact ⟨t', run_rtg (runPath_generic
      (checkCodeTable_append path_entry_branch_ok path_entry_126_ok) hev), hat⟩
  · have h1 : (g / L.block) % 2 = 1 := by omega
    have hctaid1 : (L.clusterCtaidOf (g / L.block)).get Dim.x = 1 := hctaid.trans h1
    have hlh : loopHead L g = .arriveTx := by simp [loopHead, Loader.leader, hl]
    have h104 := add_b32_104' (a := L.sharedBase) (by omega)
    have hev : ∃ t', execPath Prod L g (path_entry_branch ++ path_clc_2_to_mbarArrive_9) t =
        some t' ∧ AtD L g { d with site := loopHead L g } t' := by
      rw [ht]; apply Exists.intro; refine ⟨?_, ?_⟩
      · dsimp only [path_entry_branch, path_entry_125, path_clc_2_to_mbarArrive_9, path_entry_130]
        pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra, sregValue, hctaid1]
      · simp only [hlh, AtD, RegsAt, Ref.refPcs, PTX.V5.Tactics.reduceToRegsOver,
          Nat.add_zero, hbase_tb, h104, truncBits_int_16, b32, and_self]
    obtain ⟨t', hev, hat⟩ := hev
    exact ⟨t', run_rtg (runPath_generic
      (checkCodeTable_append path_entry_branch_ok path_clc_2_to_mbarArrive_9_ok) hev), hat⟩

/-! ## Main step theorem (`step_sched`) -/

/-- The scheduler step invariant: bounded `ap, cp, x` plus leader-only `.ackWait`/`.tryCancel`. -/
@[expose] def StepInv (L : Launch) (g : Nat) (d : D) : Prop :=
  Inv d ∧ (d.site = .ackWait ∨ d.site = .tryCancel → Loader.leader L g = true)

private theorem loopHead_lead {L : Launch} {g : Nat} :
    loopHead L g = .ackWait ∨ loopHead L g = .tryCancel → Loader.leader L g = true := by
  intro h
  unfold loopHead at h
  split at h
  · assumption
  · rcases h with h | h <;> cases h

private theorem execMapa_ack {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads)
    (hlhs : t.regs reg_mbarArrive_10_addr_lhs = some (b32 (L.sharedBase + 128)))
    (hrhs : t.regs reg_mbarArrive_10_addr_rhs = some (b32 0)) :
    execSharedAddress L g t
      (.mapa false 32 reg_mbarArrive_10_addr (.reg reg_mbarArrive_10_addr_lhs)
        (.reg reg_mbarArrive_10_addr_rhs)) =
      .ok (PTX.next (setReg t reg_mbarArrive_10_addr (ackPtr L g))) := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hhl : readSharedAddress L g t 32 false true (.reg reg_mbarArrive_10_addr_lhs) =
      .ok ⟨.shared, g / L.block, L.sharedBase + 128⟩ :=
    readSharedAddress_bits hlhs (Or.inl rfl) hg (cta_lt hpre hg) (by omega)
  have hhr : readBits L g t 32 (.reg reg_mbarArrive_10_addr_rhs) = .ok 0 := by
    simp [readBits, readReg, hrhs, b32, truncBits, bind, Except.bind, pure, Except.pure]
  simp [execSharedAddress, hhl, hhr, map_zero hpre hg, ackPtr, bind, Except.bind, pure,
    Except.pure]

private theorem step_clcFence {P : Params} {L : Launch} {mem0 : Mem0} {g ap cp x : Nat}
    {resp : Value} {t u : TState} {e : Event} {ins : Instr}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hinv : Inv ⟨.clcFence, ap, cp, resp, x⟩)
    (hat : AtD L g ⟨.clcFence, ap, cp, resp, x⟩ t)
    (hc : kernel.code[Ref.refPcs.schedPc .clcFence]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc .clcFence) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g ⟨.clcFence, ap, cp, resp, x⟩ e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      AtD L g d' t' ∧ StepInv L g d' := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hpc := hat.1; have hsub := hat.2.1; have hacc := hat.2.2.1; have hft := hat.2.2.2.1
  have hregs := hat.2.2.2.2
  obtain ⟨rfl, ho⟩ := clcFence_event (d := ⟨.clcFence, ap, cp, resp, x⟩) rfl hc hf
  obtain rfl := Option.some.inj ho
  have hu_pc : (PTX.next t).pc = pc_path_fence_3_to_mbarArrive_10 := by
    simp only [PTX.next, hpc]; rfl
  have hu := mk_eq_over hu_pc (by simp [PTX.next, hsub]) (by simp [PTX.next, hacc])
    (by simp [PTX.next, hft])
    (m := [(rWarp, b32 10), (rClcX, b32 x), (rClcBase, b32 L.sharedBase),
      (rCp, b32 cp), (rAp, b32 ap)])
    ⟨by simp [PTX.next, hregs.1], by simp [PTX.next, hregs.2.2.1],
     by simp [PTX.next, hregs.2.1], by simp [PTX.next, hregs.2.2.2.2],
     by simp [PTX.next, hregs.2.2.2.1], trivial⟩
  have h128 := add_b32_128 (a := L.sharedBase) (by omega)
  have hpre1 : checkCodeTable Decoded.kernel (path_fence_3_to_mbarArrive_10.take 2) := by
    simpa [checkCodeTable, path_fence_3_to_mbarArrive_10, path_entry_137] using
      And.intro (codeTable_at path_fence_3_to_mbarArrive_10_ok (i := 0) rfl)
        (codeTable_at path_fence_3_to_mbarArrive_10_ok (i := 1) rfl)
  have hmid := codeTable_at path_fence_3_to_mbarArrive_10_ok (i := 2)
    (by rfl : path_fence_3_to_mbarArrive_10[2]? = some _)
  have hpost1 : checkCodeTable Decoded.kernel (path_fence_3_to_mbarArrive_10.drop 3) := by
    simpa [checkCodeTable, path_fence_3_to_mbarArrive_10, path_entry_137] using
      And.intro (codeTable_at path_fence_3_to_mbarArrive_10_ok (i := 3) rfl)
        (codeTable_at path_fence_3_to_mbarArrive_10_ok (i := 4) rfl)
  have hev1 : ∃ t1, execPath Prod L g (path_fence_3_to_mbarArrive_10.take 2) (PTX.next t) =
      some t1 ∧ t1.pc = 447 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      t1.regs rWarp = some (b32 10) ∧ t1.regs rClcX = some (b32 x) ∧
      t1.regs reg_mbarArrive_10_addr_lhs = some (b32 (L.sharedBase + 128)) ∧
      t1.regs reg_mbarArrive_10_addr_rhs = some (b32 0) ∧
      t1.regs rAp = some (b32 ap) ∧ t1.regs rCp = some (b32 cp) := by
    rw [hu]; apply Exists.intro; refine ⟨?_, ?_⟩
    · dsimp only [path_fence_3_to_mbarArrive_10, path_entry_137, List.take]
      pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, h128, truncBits_int_0, b32, and_self]
  obtain ⟨t1, hev1, h1pc, h1sub, h1acc, h1ft, h1w, h1x, h1lhs, h1rhs, h1ap, h1cp⟩ := hev1
  have hmapa_step : tauStep kernel Prod L g t1 =
      some (PTX.next (setReg t1 reg_mbarArrive_10_addr (ackPtr L g))) := by
    apply tauStep_of_execInstr hmid h1pc
    simp only [execInstr, h1ft, guardHolds, Op.isLocal, ↓reduceIte]
    rw [execLocalA_prod_none rfl, execLocal_shared (by rfl), execMapa_ack hpre hg h1lhs h1rhs]
    rfl
  have hmapa_rtg : Relation.ReflTransGen (Tau kernel Prod L g) t1
      (PTX.next (setReg t1 reg_mbarArrive_10_addr (ackPtr L g))) :=
    run_rtg (show run kernel Prod L g 1 t1 =
      some (PTX.next (setReg t1 reg_mbarArrive_10_addr (ackPtr L g))) by simp [run, hmapa_step])
  have ht2 := mk_eq_over (t := PTX.next (setReg t1 reg_mbarArrive_10_addr (ackPtr L g)))
    (pc := 448) (by simp [PTX.next, setReg, h1pc]) (by simp [PTX.next, setReg, h1sub])
    (by simp [PTX.next, setReg, h1acc]) (by simp [PTX.next, setReg, h1ft])
    (m := [(rWarp, b32 10), (rClcX, b32 x), (rAckPtr, ackPtr L g),
      (rCp, b32 cp), (rAp, b32 ap)])
    ⟨by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact h1w,
     by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact h1x,
     by simp only [PTX.next]; exact setReg_eq,
     by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact h1cp,
     by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact h1ap, trivial⟩
  have hev2 : ∃ t', execPath Prod L g (path_fence_3_to_mbarArrive_10.drop 3)
      (PTX.next (setReg t1 reg_mbarArrive_10_addr (ackPtr L g))) = some t' ∧
      AtD L g ⟨.ack, ap, cp, resp, x⟩ t' := by
    rw [ht2]; apply Exists.intro; refine ⟨?_, ?_⟩
    · dsimp only [path_fence_3_to_mbarArrive_10, path_entry_137, List.drop]
      pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra]
    · simp only [AtD, RegsAt, Ref.refPcs, PTX.V5.Tactics.reduceToRegsOver, b32, and_self]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, by decide, trivial⟩
  obtain ⟨t', hev2, hat'⟩ := hev2
  exact ⟨⟨.ack, ap, cp, resp, x⟩, t', by simp [next],
    ((run_rtg (runPath_generic hpre1 hev1)).trans hmapa_rtg).trans
      (run_rtg (runPath_generic hpost1 hev2)), hat', ⟨⟨hinv.ap, hinv.cp, hinv.x⟩, by simp⟩⟩

private theorem step_ack {P : Params} {L : Launch} {mem0 : Mem0} {g ap cp x : Nat}
    {resp : Value} {t u : TState} {e : Event} {ins : Instr}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hinv : Inv ⟨.ack, ap, cp, resp, x⟩)
    (hat : AtD L g ⟨.ack, ap, cp, resp, x⟩ t)
    (hc : kernel.code[Ref.refPcs.schedPc .ack]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc .ack) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g ⟨.ack, ap, cp, resp, x⟩ e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      AtD L g d' t' ∧ StepInv L g d' := by
  have hpc := hat.1; have hsub := hat.2.1; have hacc := hat.2.2.1; have hft := hat.2.2.2.1
  have hregs := hat.2.2.2.2
  obtain ⟨sc', rfl, ho⟩ := ack_event_v5 (d := ⟨.ack, ap, cp, resp, x⟩) hpre hg rfl hat hc hf
  obtain rfl := Option.some.inj ho
  have hu_pc : (PTX.next t).pc = pc_path_mbarArrive_10_branch := by
    simp only [PTX.next, hpc]; rfl
  have hu := mk_eq_over hu_pc (by simp [PTX.next, hsub]) (by simp [PTX.next, hacc])
    (by simp [PTX.next, hft])
    (m := [(rWarp, b32 10), (rClcX, b32 x), (rCp, b32 cp), (rAp, b32 ap)])
    ⟨by simp [PTX.next, hregs.1], by simp [PTX.next, hregs.2.2.2.1],
     by simp [PTX.next, hregs.2.2.2.2.2], by simp [PTX.next, hregs.2.2.2.2.1], trivial⟩
  by_cases hnone : x = Loader.none32
  · subst hnone
    have hev : ∃ t1, execPath Prod L g path_mbarArrive_10_branch (PTX.next t) = some t1 ∧
        t1.pc = Cert.Paths4.pc_path_bulkCopy_48_to_bar_20 ∧ t1.sub = 0 ∧ t1.acc = [] ∧
        t1.fault = none ∧ t1.regs rWarp = some (b32 10) := by
      rw [hu]; apply Exists.intro; refine ⟨?_, ?_⟩
      · dsimp only [path_mbarArrive_10_branch, path_entry_138]
        pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra]
      · simp only [PTX.V5.Tactics.reduceToRegsOver, b32, and_self]
    obtain ⟨t1, hev, h1pc, h1sub, h1acc, h1ft, h1w⟩ := hev
    obtain ⟨t', hr', hat'⟩ := exit_entry_run (d := ⟨.ack, ap, cp, resp, Loader.none32⟩)
      h1pc h1sub h1acc h1ft h1w
    exact ⟨⟨.exitArrive, ap, cp, resp, Loader.none32⟩, t', by simp [next],
      (run_rtg (runPath_generic path_mbarArrive_10_branch_ok hev)).trans hr', hat',
      ⟨⟨hinv.ap, hinv.cp, hinv.x⟩, by simp⟩⟩
  · have hx32 : (truncBits 32 (BitVec.ofNat 64 x)).toNat = x := truncBits_ofNat_toNat hinv.x
    have hne_dec : decide (x = Loader.none32) = false := decide_eq_false hnone
    have hev : ∃ t1, execPath Prod L g (path_mbarArrive_10_branch ++ path_entry_139)
        (PTX.next t) = some t1 ∧ t1.pc = pc_path_entry_branch ∧ t1.sub = 0 ∧ t1.acc = [] ∧
        t1.fault = none ∧ t1.regs rWarp = some (b32 10) ∧ t1.regs rAp = some (b32 ap) ∧
        t1.regs rCp = some (b32 cp) := by
      rw [hu]; apply Exists.intro; refine ⟨?_, ?_⟩
      · dsimp only [path_mbarArrive_10_branch, path_entry_138, path_entry_139]
        pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra,
          hx32, truncBits_int_neg1_toNat, Int.ofNat_inj, Nat.cast_inj, hne_dec]
      · simp only [PTX.V5.Tactics.reduceToRegsOver, b32, and_self]
    obtain ⟨t1, hev, h1pc, h1sub, h1acc, h1ft, h1w, h1ap, h1cp⟩ := hev
    obtain ⟨t', hr', hat'⟩ := loop_head_run (d := ⟨.ack, ap, cp, resp, x⟩) hpre
      h1pc h1sub h1acc h1ft h1w h1ap h1cp
    exact ⟨⟨loopHead L g, ap, cp, resp, x⟩, t', by simp [next, hnone],
      (run_rtg (runPath_generic
        (checkCodeTable_append path_mbarArrive_10_branch_ok path_entry_139_ok)
        hev)).trans hr', hat', ⟨⟨hinv.ap, hinv.cp, hinv.x⟩, loopHead_lead⟩⟩

/-- **Exact `SiteMachine.StepAt` transition proof for every Scheduler state.** -/
theorem step_sched {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hi : StepInv L g d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    (next L g d e = some none ∨
      ∃ d' t', next L g d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
        AtD L g d' t' ∧ StepInv L g d') ∨
    (next L g d e = none ∧ Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u) := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hbase_tb : truncBits 32 (BitVec.ofNat 64 L.sharedBase) = BitVec.ofNat 64 L.sharedBase := by
    apply BitVec.eq_of_toNat_eq
    rw [truncBits_ofNat_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hinv, hlead⟩ := hi
  obtain ⟨site, ap, cp, resp, x⟩ := d
  have hpc := hat.1; have hsub := hat.2.1; have hacc := hat.2.2.1; have hft := hat.2.2.2.1
  have hregs := hat.2.2.2.2
  cases site with
  | elect =>
    obtain ⟨inst, leader, rfl, ho⟩ := elect_event rfl hat hc hf
    cases hb : (laneOf L g == leader)
    · rw [hb] at ho; obtain rfl := Option.some.inj ho
      have hne : ¬ laneOf L g = leader := by simpa using hb
      have hu_pc : (PTX.next (setReg t rElectDst (.pred false))).pc =
          pc_path_elect_2_branch := by simp only [PTX.next, setReg, hpc]; rfl
      have hu := mk_eq_over hu_pc (by simp [PTX.next, setReg, hsub])
        (by simp [PTX.next, setReg, hacc]) (by simp [PTX.next, setReg, hft])
        (m := [(rWarp, b32 10), (rElectFlag, b32 0), (rElectDst, .pred false)])
        ⟨by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.1,
         by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2,
         by simp only [PTX.next]; exact setReg_eq, trivial⟩
      have hev : ∃ t1, execPath Prod L g path_elect_2_branch
          (PTX.next (setReg t rElectDst (.pred false))) = some t1 ∧
          t1.pc = Cert.Paths4.pc_path_bulkCopy_48_to_bar_20 ∧ t1.sub = 0 ∧ t1.acc = [] ∧
          t1.fault = none ∧ t1.regs rWarp = some (b32 10) := by
        rw [hu]; apply Exists.intro; refine ⟨?_, ?_⟩
        · dsimp only [path_elect_2_branch, path_entry_123]
          pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra]
        · simp only [PTX.V5.Tactics.reduceToRegsOver, b32, and_self]
      obtain ⟨t1, hev, h1pc, h1sub, h1acc, h1ft, h1w⟩ := hev
      obtain ⟨t', hr', hat'⟩ := exit_entry_run (d := ⟨.elect, ap, cp, resp, x⟩)
        h1pc h1sub h1acc h1ft h1w
      exact .inl (.inr ⟨⟨.exitArrive, ap, cp, resp, x⟩, t', by simp [next, hne],
        (run_rtg (runPath_generic path_elect_2_branch_ok hev)).trans hr', hat',
        ⟨⟨hinv.ap, hinv.cp, hinv.x⟩, by simp⟩⟩)
    · rw [hb] at ho; obtain rfl := Option.some.inj ho
      have hl' : laneOf L g = leader := by simpa using hb
      have hu_pc : (PTX.next (setReg t rElectDst (.pred true))).pc =
          pc_path_elect_2_branch := by simp only [PTX.next, setReg, hpc]; rfl
      have hu := mk_eq_over hu_pc (by simp [PTX.next, setReg, hsub])
        (by simp [PTX.next, setReg, hacc]) (by simp [PTX.next, setReg, hft])
        (m := [(rWarp, b32 10), (rElectFlag, b32 0), (rElectDst, .pred true)])
        ⟨by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.1,
         by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2,
         by simp only [PTX.next]; exact setReg_eq, trivial⟩
      have hev : ∃ t1, execPath Prod L g (path_elect_2_branch ++ path_entry_124)
          (PTX.next (setReg t rElectDst (.pred true))) = some t1 ∧
          t1.pc = pc_path_entry_branch ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
          t1.regs rWarp = some (b32 10) ∧ t1.regs rAp = some (b32 1) ∧
          t1.regs rCp = some (b32 0) := by
        rw [hu]; apply Exists.intro; refine ⟨?_, ?_⟩
        · dsimp only [path_elect_2_branch, path_entry_123, path_entry_124]
          pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra]
        · simp only [PTX.V5.Tactics.reduceToRegsOver, truncBits_int_0, truncBits_int_1, b32,
            and_self]
      obtain ⟨t1, hev, h1pc, h1sub, h1acc, h1ft, h1w, h1ap, h1cp⟩ := hev
      obtain ⟨t', hr', hat'⟩ := loop_head_run (d := ⟨.elect, 1, 0, resp, x⟩) hpre
        h1pc h1sub h1acc h1ft h1w h1ap h1cp
      exact .inl (.inr ⟨⟨loopHead L g, 1, 0, resp, x⟩, t', by simp [next, hl'],
        (run_rtg (runPath_generic (checkCodeTable_append path_elect_2_branch_ok path_entry_124_ok)
          hev)).trans hr', hat', ⟨⟨Nat.one_lt_two, Nat.zero_lt_two, hinv.x⟩, loopHead_lead⟩⟩)
  | ackWait =>
    obtain ⟨ok, sc', rfl, ho⟩ := ackWait_event_v5 hpre hinv rfl hat hc hf
    obtain rfl := Option.some.inj ho
    have hu_pc : (PTX.next (setReg t rAckWaitDst (.pred ok))).pc =
        pc_path_mbarWait_13_branch := by simp only [PTX.next, setReg, hpc]; rfl
    have hu := mk_eq_over hu_pc (by simp [PTX.next, setReg, hsub])
      (by simp [PTX.next, setReg, hacc]) (by simp [PTX.next, setReg, hft])
      (m := [(rWarp, b32 10), (rAckAddr, b32 (L.sharedBase + 128)), (rAckBase, b32 L.sharedBase),
        (rCp, b32 cp), (rAp, b32 ap), (rAckWaitDst, .pred ok)])
      ⟨by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.1,
       by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2.1,
       by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.1,
       by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2.2.2,
       by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2.2.1,
       by simp only [PTX.next]; exact setReg_eq, trivial⟩
    cases ok with
    | false =>
      have hev : ∃ t', execPath Prod L g (path_mbarWait_13_branch ++ path_entry_128)
          (PTX.next (setReg t rAckWaitDst (.pred false))) = some t' ∧
          AtD L g ⟨.ackWait, ap, cp, resp, x⟩ t' := by
        rw [hu]; apply Exists.intro; refine ⟨?_, ?_⟩
        · dsimp only [path_mbarWait_13_branch, path_entry_127, path_entry_128]
          pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra]
        · simp only [AtD, RegsAt, Ref.refPcs, PTX.V5.Tactics.reduceToRegsOver, b32, and_self]
      obtain ⟨t', hev, hat'⟩ := hev
      exact .inl (.inr ⟨⟨.ackWait, ap, cp, resp, x⟩, t', by simp [next],
        run_rtg (runPath_generic
          (checkCodeTable_append path_mbarWait_13_branch_ok path_entry_128_ok) hev),
        hat', ⟨hinv, hlead⟩⟩)
    | true =>
      have h144 := add_b32_144 (a := L.sharedBase) (by omega)
      have h104 := add_b32_104 (a := L.sharedBase) (by omega)
      have hfl := flip_bits hinv.ap
      have hap2 : ap < 2 := hinv.ap
      have hev : ∃ t', execPath Prod L g (path_mbarWait_13_branch ++ path_entry_129)
          (PTX.next (setReg t rAckWaitDst (.pred true))) = some t' ∧
          AtD L g ⟨.tryCancel, 1 - ap, cp, resp, x⟩ t' := by
        rw [hu]; apply Exists.intro; refine ⟨?_, ?_⟩
        · dsimp only [path_mbarWait_13_branch, path_entry_127, path_entry_129]
          pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra]
        · simp only [AtD, RegsAt, Ref.refPcs, PTX.V5.Tactics.reduceToRegsOver,
            h144, h104, hfl, b32, and_self]
      obtain ⟨t', hev, hat'⟩ := hev
      exact .inl (.inr ⟨⟨.tryCancel, 1 - ap, cp, resp, x⟩, t', by simp [next],
        run_rtg (runPath_generic
          (checkCodeTable_append path_mbarWait_13_branch_ok path_entry_129_ok) hev),
        hat', ⟨⟨show 1 - ap < 2 by omega, hinv.cp, hinv.x⟩, fun _ => hlead (.inl rfl)⟩⟩)
  | tryCancel =>
    obtain ⟨rfl, ho⟩ := tryCancel_event hpre rfl hat hc hf
    obtain rfl := Option.some.inj ho
    have hu_pc : (PTX.next t).pc = pc_path_clc_2_to_mbarArrive_9 := by
      simp only [PTX.next, hpc]; rfl
    have hu := mk_eq_over hu_pc (by simp [PTX.next, hsub]) (by simp [PTX.next, hacc])
      (by simp [PTX.next, hft]) (m := [(rWarp, b32 10), (rCp, b32 cp), (rAp, b32 ap)])
      ⟨by simp [PTX.next, hregs.1], by simp [PTX.next, hregs.2.2.2.2],
       by simp [PTX.next, hregs.2.2.2.1], trivial⟩
    have h104 := add_b32_104' (a := L.sharedBase) (by omega)
    have hev : ∃ t', execPath Prod L g path_clc_2_to_mbarArrive_9 (PTX.next t) = some t' ∧
        AtD L g ⟨.arriveTx, ap, cp, resp, x⟩ t' := by
      rw [hu]; apply Exists.intro; refine ⟨?_, ?_⟩
      · dsimp only [path_clc_2_to_mbarArrive_9, path_entry_130]
        pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra]
      · simp only [AtD, RegsAt, Ref.refPcs, PTX.V5.Tactics.reduceToRegsOver,
          Nat.add_zero, hbase_tb, h104, truncBits_int_16, b32, and_self]
    obtain ⟨t', hev, hat'⟩ := hev
    exact .inl (.inr ⟨⟨.arriveTx, ap, cp, resp, x⟩, t', by simp [next],
      run_rtg (runPath_generic path_clc_2_to_mbarArrive_9_ok hev), hat',
      ⟨⟨hinv.ap, hinv.cp, hinv.x⟩, by simp⟩⟩)
  | arriveTx =>
    obtain ⟨sc', rfl, ho⟩ := arriveTx_event_v5 hpre rfl hat hc hf
    obtain rfl := Option.some.inj ho
    have hu_pc : (PTX.next t).pc = pc_path_entry_131 := by simp only [PTX.next, hpc]; rfl
    have hu := mk_eq_over hu_pc (by simp [PTX.next, hsub]) (by simp [PTX.next, hacc])
      (by simp [PTX.next, hft])
      (m := [(rWarp, b32 10), (rClcBar, b32 (L.sharedBase + 104)), (rClcBase, b32 L.sharedBase),
        (rCp, b32 cp), (rAp, b32 ap)])
      ⟨by simp [PTX.next, hregs.1], by simp [PTX.next, hregs.2.2.1],
       by simp [PTX.next, hregs.2.1], by simp [PTX.next, hregs.2.2.2.2.2],
       by simp [PTX.next, hregs.2.2.2.2.1], trivial⟩
    have hev : ∃ t', execPath Prod L g path_entry_131 (PTX.next t) = some t' ∧
        AtD L g ⟨.clcWait, ap, cp, resp, x⟩ t' := by
      rw [hu]; apply Exists.intro; refine ⟨?_, ?_⟩
      · dsimp only [path_entry_131]
        pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra]
      · simp only [AtD, RegsAt, Ref.refPcs, PTX.V5.Tactics.reduceToRegsOver, b32, and_self]
    obtain ⟨t', hev, hat'⟩ := hev
    exact .inl (.inr ⟨⟨.clcWait, ap, cp, resp, x⟩, t', by simp [next],
      run_rtg (runPath_generic path_entry_131_ok hev), hat',
      ⟨⟨hinv.ap, hinv.cp, hinv.x⟩, by simp⟩⟩)
  | clcWait =>
    obtain ⟨ok, sc', rfl, ho⟩ := clcWait_event_v5 hpre hinv rfl hat hc hf
    obtain rfl := Option.some.inj ho
    have hu_pc : (PTX.next (setReg t rClcWaitDst (.pred ok))).pc =
        pc_path_mbarWait_14_branch := by simp only [PTX.next, setReg, hpc]; rfl
    have hu := mk_eq_over hu_pc (by simp [PTX.next, setReg, hsub])
      (by simp [PTX.next, setReg, hacc]) (by simp [PTX.next, setReg, hft])
      (m := [(rWarp, b32 10), (rClcBar, b32 (L.sharedBase + 104)), (rClcBase, b32 L.sharedBase),
        (rCp, b32 cp), (rAp, b32 ap), (rClcWaitDst, .pred ok)])
      ⟨by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.1,
       by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2.1,
       by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.1,
       by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2.2.2,
       by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2.2.1,
       by simp only [PTX.next]; exact setReg_eq, trivial⟩
    cases ok with
    | false =>
      have hev : ∃ t', execPath Prod L g (path_mbarWait_14_branch ++ path_entry_133)
          (PTX.next (setReg t rClcWaitDst (.pred false))) = some t' ∧
          AtD L g ⟨.clcWait, ap, cp, resp, x⟩ t' := by
        rw [hu]; apply Exists.intro; refine ⟨?_, ?_⟩
        · dsimp only [path_mbarWait_14_branch, path_entry_132, path_entry_133]
          pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra]
        · simp only [AtD, RegsAt, Ref.refPcs, PTX.V5.Tactics.reduceToRegsOver, b32, and_self]
      obtain ⟨t', hev, hat'⟩ := hev
      exact .inl (.inr ⟨⟨.clcWait, ap, cp, resp, x⟩, t', by simp [next],
        run_rtg (runPath_generic
          (checkCodeTable_append path_mbarWait_14_branch_ok path_entry_133_ok) hev),
        hat', ⟨hinv, by simp⟩⟩)
    | true =>
      have h144 := add_b32_144 (a := L.sharedBase) (by omega)
      have hfl := flip_bits hinv.cp
      have hcp2 : cp < 2 := hinv.cp
      have hev : ∃ t', execPath Prod L g (path_mbarWait_14_branch ++ path_entry_134)
          (PTX.next (setReg t rClcWaitDst (.pred true))) = some t' ∧
          AtD L g ⟨.clcLoad, ap, 1 - cp, resp, x⟩ t' := by
        rw [hu]; apply Exists.intro; refine ⟨?_, ?_⟩
        · dsimp only [path_mbarWait_14_branch, path_entry_132, path_entry_134]
          pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra]
        · simp only [AtD, RegsAt, Ref.refPcs, PTX.V5.Tactics.reduceToRegsOver,
            h144, hfl, b32, and_self]
      obtain ⟨t', hev, hat'⟩ := hev
      exact .inl (.inr ⟨⟨.clcLoad, ap, 1 - cp, resp, x⟩, t', by simp [next],
        run_rtg (runPath_generic
          (checkCodeTable_append path_mbarWait_14_branch_ok path_entry_134_ok) hev),
        hat', ⟨⟨hinv.ap, show 1 - cp < 2 by omega, hinv.x⟩, by simp⟩⟩)
  | clcLoad =>
    obtain ⟨bs, -, rfl, ho⟩ := clcLoad_event hpre rfl hat hc hf
    obtain rfl := Option.some.inj ho
    have hr := Flow.response_step (K := kernel) (A := Prod) (L := L) (g := g) (bs := bs)
      (pc := pc_load_1) (by decide)
      (codeTable_at path_load_1_to_clc_3_ok (i := 0) rfl)
      (codeTable_at path_load_1_to_clc_3_ok (i := 1) rfl)
      code_clc_3 hpc hsub hacc hft prod_noUnpack128 prod_noPack128
    cases hq : Flow.responseOf bs with
    | none =>
      exact .inr ⟨by simp [next, hq], hr.2 (Flow.responseOf_none.mp hq)⟩
    | some rr =>
      obtain ⟨t', hl, hpc', hsub', hacc', hft', hd, hframe⟩ := hr.1 rr (Flow.responseOf_some.mp hq)
      refine .inl (.inr ⟨⟨.clcStatus, ap, cp, .clc rr, x⟩, t', by simp [next, hq], hl,
        ⟨by rw [hpc']; rfl, hsub', hacc', hft', ?_⟩, ⟨⟨hinv.ap, hinv.cp, hinv.x⟩, by simp⟩⟩)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hframe _ (by decide)]; exact hregs.1
      · rw [hframe _ (by decide)]; exact hregs.2.1
      · exact hd
      · rw [hframe _ (by decide)]; exact hregs.2.2.2.1
      · rw [hframe _ (by decide)]; exact hregs.2.2.2.2
  | clcStatus =>
    obtain rfl := Option.some.inj (hc.symm.trans code_clc_3)
    obtain ⟨r, v, hr, hqv, rfl, rfl⟩ := fires_clcQuery hf
    have hresp : resp = .clc r := by
      simp only [readValue, readReg, show t.regs reg_clc_3_val = some resp from hregs.2.2.1,
        pure, Except.pure] at hr
      exact Except.ok.inj hr
    subst hresp
    simp only [clcQueryValue] at hqv; cases hqv
    have hix : Inv ⟨.clcFirst, ap, cp, .clc r, Loader.none32⟩ :=
      ⟨hinv.ap, hinv.cp, by show Loader.none32 < 2 ^ 32; decide⟩
    cases hfc : r.firstCta with
    | some c =>
      have hu_pc : (PTX.next (setReg t rClcStatusDst (.pred true))).pc =
          pc_path_clc_3_to_clc_4 := by simp only [PTX.next, setReg, hpc]; rfl
      have hu := mk_eq_over hu_pc (by simp [PTX.next, setReg, hsub])
        (by simp [PTX.next, setReg, hacc]) (by simp [PTX.next, setReg, hft])
        (m := [(rWarp, b32 10), (rClcBase, b32 L.sharedBase), (rCp, b32 cp), (rAp, b32 ap),
          (rClcResp, .clc r), (rClcStatusDst, .pred true)])
        ⟨by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.1,
         by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.1,
         by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2.2.2,
         by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2.2.1,
         by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2.1,
         by simp only [PTX.next]; exact setReg_eq, trivial⟩
      have hev : ∃ t', execPath Prod L g path_clc_3_to_clc_4
          (PTX.next (setReg t rClcStatusDst (.pred true))) = some t' ∧
          AtD L g ⟨.clcFirst, ap, cp, .clc r, Loader.none32⟩ t' := by
        rw [hu]; apply Exists.intro; refine ⟨?_, ?_⟩
        · dsimp only [path_clc_3_to_clc_4, path_entry_136]
          pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra]
        · simp only [AtD, RegsAt, Ref.refPcs, PTX.V5.Tactics.reduceToRegsOver, b32, and_self]
          exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, by decide, trivial⟩
      obtain ⟨t', hev, hat'⟩ := hev
      exact .inl (.inr ⟨⟨.clcFirst, ap, cp, .clc r, Loader.none32⟩, t', by simp [next, hfc],
        run_rtg (runPath_generic path_clc_3_to_clc_4_ok hev), hat', ⟨hix, by simp⟩⟩)
    | none =>
      have hu_pc : (PTX.next (setReg t rClcStatusDst (.pred false))).pc =
          pc_path_clc_3_to_clc_4 := by simp only [PTX.next, setReg, hpc]; rfl
      have hu := mk_eq_over hu_pc (by simp [PTX.next, setReg, hsub])
        (by simp [PTX.next, setReg, hacc]) (by simp [PTX.next, setReg, hft])
        (m := [(rWarp, b32 10), (rClcBase, b32 L.sharedBase), (rCp, b32 cp), (rAp, b32 ap),
          (rClcResp, .clc r), (rClcStatusDst, .pred false)])
        ⟨by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.1,
         by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.1,
         by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2.2.2,
         by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2.2.1,
         by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2.1,
         by simp only [PTX.next]; exact setReg_eq, trivial⟩
      have hskip_tbl : checkCodeTable Decoded.kernel [(pc_clc_4, instr_clc_4)] := by
        simp [checkCodeTable, code_clc_4]
      have hev : ∃ t', execPath Prod L g (path_clc_3_to_clc_4 ++ [(pc_clc_4, instr_clc_4)])
          (PTX.next (setReg t rClcStatusDst (.pred false))) = some t' ∧
          AtD L g ⟨.clcFence, ap, cp, .clc r, Loader.none32⟩ t' := by
        rw [hu]; apply Exists.intro; refine ⟨?_, ?_⟩
        · dsimp only [path_clc_3_to_clc_4, path_entry_136, instr_clc_4]
          pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra]
        · simp only [AtD, RegsAt, Ref.refPcs, PTX.V5.Tactics.reduceToRegsOver,
            truncBits_int_neg1, b32, and_self]
      obtain ⟨t', hev, hat'⟩ := hev
      exact .inl (.inr ⟨⟨.clcFence, ap, cp, .clc r, Loader.none32⟩, t', by simp [next, hfc],
        run_rtg (runPath_generic (checkCodeTable_append path_clc_3_to_clc_4_ok hskip_tbl) hev),
        hat', ⟨⟨hix.ap, hix.cp, hix.x⟩, by simp⟩⟩)
  | clcFirst =>
    obtain rfl := Option.some.inj (hc.symm.trans code_clc_4)
    obtain ⟨r, v, hr, hqv, rfl, rfl⟩ := fires_clcQuery hf
    have hresp : resp = .clc r := by
      simp only [readValue, readReg, show t.regs reg_clc_4_val = some resp from hregs.2.2.1,
        pure, Except.pure] at hr
      exact Except.ok.inj hr
    subst hresp
    obtain ⟨⟨cx, cy, cz⟩, hfc⟩ : ∃ c, r.firstCta = some c := by
      cases hfc : r.firstCta with
      | none => simp [clcQueryValue, hfc] at hqv
      | some c => exact ⟨c, rfl⟩
    simp only [clcQueryValue, hfc, pure, Except.pure] at hqv; cases hqv
    refine .inl (.inr ⟨⟨.clcFence, ap, cp, .clc r, cx.toNat⟩,
      PTX.next (setReg t rClcX (.bits 32 (BitVec.ofNat 64 cx.toNat))),
      by simp [next, hfc], .refl, ?_, ⟨⟨hinv.ap, hinv.cp, cx.isLt⟩, by simp⟩⟩)
    refine ⟨by simp only [PTX.next, setReg, hpc]; rfl, by simp [PTX.next, setReg, hsub],
      by simp [PTX.next, setReg, hacc], by simp [PTX.next, setReg, hft], ?_⟩
    refine ⟨by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.1,
      by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.1,
      by simp only [PTX.next, setReg_eq, b32],
      by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2.2.2.1,
      by simp only [PTX.next]; rw [setReg_ne (by decide)]; exact hregs.2.2.2.2.2⟩
  | clcFence => exact .inl (.inr (step_clcFence hpre hg hinv hat hc hf))
  | ack => exact .inl (.inr (step_ack hpre hg hinv hat hc hf))
  | exitArrive =>
    obtain ⟨rfl, ho⟩ := exitArrive_event rfl hc hf
    obtain rfl := Option.some.inj ho
    exact .inl (.inr ⟨⟨.exitWait, ap, cp, resp, x⟩, PTX.next t, by simp [next], .refl,
      ⟨by simp only [PTX.next, hpc]; rfl, by simp [PTX.next, hsub], by simp [PTX.next, hacc],
       by simp [PTX.next, hft], by simpa [RegsAt, PTX.next] using hregs⟩,
      ⟨⟨hinv.ap, hinv.cp, hinv.x⟩, by simp⟩⟩)
  | exitWait =>
    obtain ⟨rfl, ho⟩ := exitWait_event rfl hc hf
    obtain rfl := Option.some.inj ho
    have hu_pc : (PTX.next t).pc = Cert.Paths4.pc_path_bar_21_branch := by
      simp only [PTX.next, hpc]; rfl
    have hregs' : (PTX.next t).regs rExitSkipFast = some (.pred true) := by
      simpa [RegsAt, PTX.next, rExitSkip_eq] using hregs
    have hu := mk_eq_over hu_pc (by simp [PTX.next, hsub]) (by simp [PTX.next, hacc])
      (by simp [PTX.next, hft]) (m := [(rExitSkipFast, .pred true)]) ⟨hregs', trivial⟩
    have hev : ∃ t', execPath Prod L g Cert.Paths4.path_bar_21_branch (PTX.next t) = some t' ∧
        AtD L g ⟨.exit, ap, cp, resp, x⟩ t' := by
      rw [hu]; apply Exists.intro; refine ⟨?_, ?_⟩
      · dsimp only [Cert.Paths4.path_bar_21_branch, Cert.Paths4.path_entry_248]
        pcc_run [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra]
      · simp only [AtD, RegsAt, Ref.refPcs, and_self]
    obtain ⟨t', hev, hat'⟩ := hev
    exact .inl (.inr ⟨⟨.exit, ap, cp, resp, x⟩, t', by simp [next],
      run_rtg (runPath_generic Cert.Paths4.path_bar_21_branch_ok hev), hat',
      ⟨⟨hinv.ap, hinv.cp, hinv.x⟩, by simp⟩⟩)
  | exit =>
    exact (site_ret_succ hc code_exit_0 hf).elim

/-! ## Event-kind site dispatch corollaries -/

/-- Any mbarrier wait fired by a Scheduler thread is either `.ackWait` (on `ackBar`) or `.clcWait`
(on `respBar`). -/
theorem wait_site_v5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {m : Loc} {p : Nat} {ok acq : Bool}
    {sc : MbarScope} (hpre : Pre P L mem0) (hg : g < L.threads) (hi : Inv d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hk : e.kind = .wait m p ok acq sc) :
    (d.site = .ackWait ∧ m = ackBar L g ∧ p = d.ap) ∨
      (d.site = .clcWait ∧ m = respBar L g ∧ p = d.cp) := by
  obtain ⟨site, ap, cp, resp, x⟩ := d
  cases site with
  | ackWait =>
    obtain ⟨ok', sc', he, -⟩ := ackWait_event_v5 hpre hi rfl hat hc hf
    rw [he] at hk; simp only [Kind.wait.injEq] at hk
    exact .inl ⟨rfl, hk.1.symm, hk.2.1.symm⟩
  | clcWait =>
    obtain ⟨ok', sc', he, -⟩ := clcWait_event_v5 hpre hi rfl hat hc hf
    rw [he] at hk; simp only [Kind.wait.injEq] at hk
    exact .inr ⟨rfl, hk.1.symm, hk.2.1.symm⟩
  | elect => obtain ⟨_, _, he, -⟩ := elect_event rfl hat hc hf; rw [he] at hk; cases hk
  | tryCancel => obtain ⟨he, -⟩ := tryCancel_event hpre rfl hat hc hf; rw [he] at hk; cases hk
  | arriveTx => obtain ⟨_, he, -⟩ := arriveTx_event_v5 hpre rfl hat hc hf; rw [he] at hk; cases hk
  | clcLoad => obtain ⟨_, _, he, -⟩ := clcLoad_event hpre rfl hat hc hf; rw [he] at hk; cases hk
  | clcStatus =>
    obtain rfl := Option.some.inj (hc.symm.trans code_clc_3)
    rcases fires_clcQuery_kind hf with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [hk] at h' <;> cases h'
  | clcFirst =>
    obtain rfl := Option.some.inj (hc.symm.trans code_clc_4)
    rcases fires_clcQuery_kind hf with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [hk] at h' <;> cases h'
  | clcFence => obtain ⟨he, -⟩ := clcFence_event rfl hc hf; rw [he] at hk; cases hk
  | ack => obtain ⟨_, he, -⟩ := ack_event_v5 hpre hg rfl hat hc hf; rw [he] at hk; cases hk
  | exitArrive => obtain ⟨he, -⟩ := exitArrive_event rfl hc hf; rw [he] at hk; cases hk
  | exitWait => obtain ⟨he, -⟩ := exitWait_event rfl hc hf; rw [he] at hk; cases hk
  | exit => obtain ⟨he, -⟩ := exit_event rfl hc hf; rw [he] at hk; cases hk

/-- Any mbarrier arrive fired by a Scheduler thread is either `.arriveTx` (on `respBar`) or `.ack`
(on `leadAck`). -/
theorem arrive_site_v5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {m : Loc} {tx c : Nat} {rel : Bool}
    {sc : MbarScope} (hpre : Pre P L mem0) (hg : g < L.threads) (hi : Inv d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hk : e.kind = .arrive m tx c rel sc) :
    (d.site = .arriveTx ∧ m = respBar L g) ∨ (d.site = .ack ∧ m = leadAck L g) := by
  obtain ⟨site, ap, cp, resp, x⟩ := d
  cases site with
  | arriveTx =>
    obtain ⟨sc', he, -⟩ := arriveTx_event_v5 hpre rfl hat hc hf
    rw [he] at hk; simp only [Kind.arrive.injEq] at hk
    exact .inl ⟨rfl, hk.1.symm⟩
  | ack =>
    obtain ⟨sc', he, -⟩ := ack_event_v5 hpre hg rfl hat hc hf
    rw [he] at hk; simp only [Kind.arrive.injEq] at hk
    exact .inr ⟨rfl, hk.1.symm⟩
  | elect => obtain ⟨_, _, he, -⟩ := elect_event rfl hat hc hf; rw [he] at hk; cases hk
  | ackWait =>
    obtain ⟨_, _, he, -⟩ := ackWait_event_v5 hpre hi rfl hat hc hf; rw [he] at hk; cases hk
  | tryCancel => obtain ⟨he, -⟩ := tryCancel_event hpre rfl hat hc hf; rw [he] at hk; cases hk
  | clcWait =>
    obtain ⟨_, _, he, -⟩ := clcWait_event_v5 hpre hi rfl hat hc hf; rw [he] at hk; cases hk
  | clcLoad => obtain ⟨_, _, he, -⟩ := clcLoad_event hpre rfl hat hc hf; rw [he] at hk; cases hk
  | clcStatus =>
    obtain rfl := Option.some.inj (hc.symm.trans code_clc_3)
    rcases fires_clcQuery_kind hf with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [hk] at h' <;> cases h'
  | clcFirst =>
    obtain rfl := Option.some.inj (hc.symm.trans code_clc_4)
    rcases fires_clcQuery_kind hf with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [hk] at h' <;> cases h'
  | clcFence => obtain ⟨he, -⟩ := clcFence_event rfl hc hf; rw [he] at hk; cases hk
  | exitArrive => obtain ⟨he, -⟩ := exitArrive_event rfl hc hf; rw [he] at hk; cases hk
  | exitWait => obtain ⟨he, -⟩ := exitWait_event rfl hc hf; rw [he] at hk; cases hk
  | exit => obtain ⟨he, -⟩ := exit_event rfl hc hf; rw [he] at hk; cases hk

/-- Any `clcIssue` fired by a Scheduler thread is at `.tryCancel`. -/
theorem clcIssue_site_v5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {sp : Clc.Spec} {tg : List Nat}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hi : Inv d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hk : e.kind = .clcIssue sp tg) : d.site = .tryCancel := by
  obtain ⟨site, ap, cp, resp, x⟩ := d
  cases site with
  | tryCancel => rfl
  | elect => obtain ⟨_, _, he, -⟩ := elect_event rfl hat hc hf; rw [he] at hk; cases hk
  | ackWait =>
    obtain ⟨_, _, he, -⟩ := ackWait_event_v5 hpre hi rfl hat hc hf; rw [he] at hk; cases hk
  | arriveTx => obtain ⟨_, he, -⟩ := arriveTx_event_v5 hpre rfl hat hc hf; rw [he] at hk; cases hk
  | clcWait =>
    obtain ⟨_, _, he, -⟩ := clcWait_event_v5 hpre hi rfl hat hc hf; rw [he] at hk; cases hk
  | clcLoad => obtain ⟨_, _, he, -⟩ := clcLoad_event hpre rfl hat hc hf; rw [he] at hk; cases hk
  | clcStatus =>
    obtain rfl := Option.some.inj (hc.symm.trans code_clc_3)
    rcases fires_clcQuery_kind hf with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [hk] at h' <;> cases h'
  | clcFirst =>
    obtain rfl := Option.some.inj (hc.symm.trans code_clc_4)
    rcases fires_clcQuery_kind hf with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [hk] at h' <;> cases h'
  | clcFence => obtain ⟨he, -⟩ := clcFence_event rfl hc hf; rw [he] at hk; cases hk
  | ack => obtain ⟨_, he, -⟩ := ack_event_v5 hpre hg rfl hat hc hf; rw [he] at hk; cases hk
  | exitArrive => obtain ⟨he, -⟩ := exitArrive_event rfl hc hf; rw [he] at hk; cases hk
  | exitWait => obtain ⟨he, -⟩ := exitWait_event rfl hc hf; rw [he] at hk; cases hk
  | exit => obtain ⟨he, -⟩ := exit_event rfl hc hf; rw [he] at hk; cases hk

end
end PTX.Kernels.Fp16Gemm8192.Proof.Scheduler
