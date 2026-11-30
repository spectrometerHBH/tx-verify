-- SPDX-License-Identifier: Apache-2.0
module
public import Kernels.Fp16Gemm8192.Proof.Ref.Scheduler
public import Kernels.Fp16Gemm8192.Proof.Ref.ClcExitV5
import Kernels.Fp16Gemm8192.Proof.Support.Cluster
import Kernels.Fp16Gemm8192.Proof.Cert.Shard2
import Kernels.Fp16Gemm8192.Proof.Cert.Paths2
import Kernels.Fp16Gemm8192.Proof.Cert.Paths4
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Tactics.PccClose
public section
namespace PTX.Kernels.Fp16Gemm8192.Proof.Scheduler
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Cert.Shard2 Cert.Paths2
noncomputable section
set_option maxRecDepth 4096
local notation "CodeAt" => fun s ins => kernel.code[Ref.refPcs.schedPc s]? = some ins
local notation "FiresAt" => fun L g s t (ins : Instr) e o =>
  Fires (Ref.refPcs.schedPc s) (eventTmpl Prod L g t (Instr.op ins)) e o
section Events
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
variable {ins : Instr} {e : Event} {o : Option TState}
theorem elect_event (hs : d.site = .elect) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    ∃ inst leader, e = ⟨Ref.refPcs.schedPc .elect, .elect (2 ^ 32 - 1) inst leader⟩ ∧
      o = some (PTX.next (setReg t rElectDst (.pred (laneOf L g == leader)))) := by
  obtain ⟨s, ap, cp, resp, x⟩ := d; cases hs
  exact ClcExitV5.elect_full hat.2.2.2.2.2.1 hc code_elect_2 hf
theorem ackWait_event_v5 (hpre : Pre P L mem0) (hi : Inv d)
    (hs : d.site = .ackWait) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    ∃ ok sc', e = ⟨Ref.refPcs.schedPc .ackWait, .wait (ackBar L g) d.ap ok true sc'⟩ ∧
      o = some (PTX.next (setReg t rAckWaitDst (.pred ok))) := by
  obtain ⟨s, ap, cp, resp, x⟩ := d; cases hs
  have hb := hpre.sharedRange; unfold sharedBytes at hb
  have hal := hpre.sharedAlignment
  obtain ⟨ok, sc, he, ho⟩ := site_mbar_wait_at hc code_mbarWait_13
    (mbarLoc_b32 (L := L) (g := g) hat.2.2.2.2.2.2.1 (by omega) (by omega))
    (readBits_b32 hat.2.2.2.2.2.2.2.1 (by change ap < 2 ^ 32; have : ap < 2 := hi.ap; omega)) hf
  refine ⟨ok, sc, ?_, ho⟩; rw [he]
  have hap : ap < 2 := hi.ap
  pcc_norm [ackBar, Bar.loc, Bar.off]
theorem tryCancel_event (hpre : Pre P L mem0)
    (hs : d.site = .tryCancel) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    e = ⟨Ref.refPcs.schedPc .tryCancel, .clcIssue ⟨respLoc L g, respBar L g, true⟩
      ((List.range L.grid).filter (fun c => L.clusterOfCta c == L.clusterOfCta (g / L.block)))⟩ ∧
      o = some (PTX.next t) := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  obtain ⟨site, ap, cp, resp, x⟩ := d; cases hs
  have hdst : t.regs rCancelDst = some (b32 (L.sharedBase + 144)) := hat.2.2.2.2.2.1
  have hmb : t.regs rCancelMbar = some (b32 (L.sharedBase + 104)) := hat.2.2.2.2.2.2.1
  have hd := effAddr_b32 (L := L) (g := g) hdst (by omega)
  have hm := mbarLoc_b32 (L := L) (g := g) hmb (by omega) (by omega)
  have h16 : (respLoc L g).addr % 16 = 0 := by simp; omega
  have hcode : kernel.code[pc_clc_2]? = some instr_clc_2 := by shard_lookup shardCode_ok
  exact site_clc_try_cancel hc hcode hd hm h16 hf
theorem tryCancel_multicast {sp : Clc.Spec} {tg : List Nat}
    (hpre : Pre P L mem0) (hs : d.site = .tryCancel) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o)
    (hk : e.kind = .clcIssue sp tg) :
    ∀ c', c' < L.grid → c' / 2 = g / L.block / 2 → c' ∈ tg := by
  obtain ⟨he, -⟩ := tryCancel_event hpre hs hat hc hf
  rw [he] at hk; cases hk
  intro c' hc' hcl; simp [hc', clusterOfCta_eq hpre, hcl]
theorem arriveTx_event_v5 (hpre : Pre P L mem0)
    (hs : d.site = .arriveTx) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    ∃ sc', e = ⟨Ref.refPcs.schedPc .arriveTx, .arrive (respBar L g) 16 1 true sc'⟩ ∧
      o = some (PTX.next t) := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  obtain ⟨site, ap, cp, resp, x⟩ := d; cases hs
  have hbar : t.regs rClcBar = some (b32 (L.sharedBase + 104)) := hat.2.2.2.2.2.2.1
  have htx : t.regs rClcTx = some (b32 16) := hat.2.2.2.2.2.2.2.1
  have hm := mbarLoc_b32 (L := L) (g := g) hbar (by omega) (by omega)
  obtain ⟨sc', he, ho⟩ := site_mbar_arrive_at (cluster := false) hc code_mbarArrive_9
    (by simpa using hm) (readBits_b32 htx (by decide)) (readBits_imm (n := 1) (by decide)) hf
  exact ⟨sc', he, ho⟩
theorem ack_event_v5 (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .ack) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    ∃ sc', e = ⟨Ref.refPcs.schedPc .ack, .arrive (leadAck L g) 0 1 true sc'⟩ ∧
      o = some (PTX.next t) := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hcta := cta_lt hpre hg
  obtain ⟨site, ap, cp, resp, x⟩ := d; cases hs
  have hv : t.regs rAckPtr = some (ackPtr L g) := hat.2.2.2.2.2.1
  have hm := Domain.mbarClusterLoc_ptr hv hg (by rw [hpre.grid] at hcta ⊢; omega)
    (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
  obtain ⟨sc', he, ho⟩ := site_mbar_arrive_at (cluster := true) hc code_mbarArrive_10
    (by simpa using hm) (readBits_imm (n := 0) (by decide))
    (readBits_imm (n := 1) (by decide)) hf
  exact ⟨sc', he, ho⟩
theorem clcWait_event_v5 (hpre : Pre P L mem0) (hi : Inv d)
    (hs : d.site = .clcWait) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    ∃ ok sc', e = ⟨Ref.refPcs.schedPc .clcWait, .wait (respBar L g) d.cp ok true sc'⟩ ∧
      o = some (PTX.next (setReg t rClcWaitDst (.pred ok))) := by
  obtain ⟨s, ap, cp, resp, x⟩ := d; cases hs
  exact ClcExitV5.poll hpre hi.cp hat.2.2.2.2.2.2.1
    hat.2.2.2.2.2.2.2.2 hc code_mbarWait_14 hf
theorem tmpl_clcLoad (hpre : Pre P L mem0) (hs : d.site = .clcLoad) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) :
    eventTmpl Prod L g t ins.op =
      .read { loc := respLoc L g, size := 16, acquire := true, scope := .cta }
        (afterLoad t [rClcLoadDst]) := by
  obtain ⟨s, ap, cp, resp, x⟩ := d; cases hs
  exact ClcExitV5.load_template hpre hat.2.2.2.2.2.2.1 hat.2.1 hc code_load_1
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem clcLoad_event (hpre : Pre P L mem0)
    (hs : d.site = .clcLoad) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    ∃ bs, bs.length = 16 ∧
      e = ⟨Ref.refPcs.schedPc .clcLoad,
        .rd { loc := respLoc L g, size := 16, acquire := true, scope := .cta } bs⟩ ∧
      o = some (afterLoad t [rClcLoadDst] bs) := by
  rw [tmpl_clcLoad hpre hs hat hc] at hf
  obtain ⟨bs, hlen, he, ho⟩ := hf
  exact ⟨bs, hlen, by simpa [hs] using he, ho⟩
theorem clcStatus_event {r : ClcResponse} (hs : d.site = .clcStatus)
    (hresp : d.resp = .clc r) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o) :
    e = ⟨Ref.refPcs.schedPc .clcStatus, .clcQuery .isCanceled r⟩ ∧
      o = some (PTX.next (setReg t rClcStatusDst (.pred r.firstCta.isSome))) := by
  obtain ⟨s, ap, cp, resp, x⟩ := d; cases hs
  cases hresp
  exact ClcExitV5.status hat.2.2.2.2.2.2.1 hc code_clc_3 hf
theorem clcFirst_resp_eq {q : ClcQuery} {r r0 : ClcResponse}
    (hs : d.site = .clcFirst) (hresp : d.resp = .clc r0) (hat : AtD L g d t)
    (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e o)
    (hk : e.kind = .clcQuery q r) : r = r0 := by
  obtain ⟨s, ap, cp, resp, x⟩ := d; cases hs; cases hresp
  obtain rfl := Option.some.inj (hc.symm.trans code_clc_4)
  have hr : t.regs rClcResp = some (.clc r0) := hat.2.2.2.2.2.2.1
  simp only [instr_clc_4, eventTmpl, clcTmpl, readValue, readReg, hr, bind, Except.bind,
    pure, Except.pure] at hf
  cases hq : clcQueryValue (.first .x) r0
  · simp only [hq, ofExec, Fires] at hf
    rw [hf.1] at hk; cases hk
  · simp only [hq, ofExec, Fires] at hf
    rw [hf.1] at hk; exact (Kind.clcQuery.inj hk).2.symm
/-- The response held at a query site is valid for the operation there. -/
@[expose] def QueryResp (d : D) : Prop :=
  (d.site = .clcStatus → ∃ r, d.resp = .clc r) ∧
    (d.site = .clcFirst → ∃ r, d.resp = .clc r ∧ r.firstCta.isSome)
/-- Includes the restriction of cancellation requests to the cluster leader. -/
@[expose] def StepInv (L : Launch) (g : Nat) (d : D) : Prop :=
  Inv d ∧ (d.site = .ackWait ∨ d.site = .tryCancel → Loader.leader L g = true)
theorem tmpl_ok (hpre : Pre P L mem0) (hg : g < L.threads) (hi : Inv d)
    (hat : AtD L g d t) (hc : CodeAt d.site ins)
    (hq : QueryResp d) (f : Fault) : eventTmpl Prod L g t ins.op ≠ .ub f := by
  intro he
  have hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op)
      ⟨Ref.refPcs.schedPc d.site, .ub f⟩ none := he ▸ ⟨rfl, rfl⟩
  obtain ⟨s, ap, cp, resp, x⟩ := d
  cases s with
  | elect => obtain ⟨_, _, h, _⟩ := elect_event rfl hat hc hf; cases h
  | ackWait => obtain ⟨_, _, h, _⟩ := ackWait_event_v5 hpre hi rfl hat hc hf; cases h
  | tryCancel => obtain ⟨h, _⟩ := tryCancel_event hpre rfl hat hc hf; cases h
  | arriveTx => obtain ⟨_, h, _⟩ := arriveTx_event_v5 hpre rfl hat hc hf; cases h
  | clcWait => obtain ⟨_, _, h, _⟩ := clcWait_event_v5 hpre hi rfl hat hc hf; cases h
  | clcLoad => obtain ⟨_, _, h, _⟩ := clcLoad_event hpre rfl hat hc hf; cases h
  | clcStatus =>
    obtain ⟨r, hr⟩ := hq.1 rfl
    obtain rfl := Option.some.inj (hc.symm.trans code_clc_3)
    exact clcQuery_ok (hr ▸ hat.2.2.2.2.2.2.1) (.inl rfl) f he
  | clcFirst =>
    obtain ⟨r, hr, hsome⟩ := hq.2 rfl
    obtain rfl := Option.some.inj (hc.symm.trans code_clc_4)
    exact clcQuery_ok (hr ▸ hat.2.2.2.2.2.2.1) (.inr hsome) f he
  | clcFence => cases (ClcExitV5.fence hc code_fence_3 hf).1
  | ack => obtain ⟨_, h, _⟩ := ack_event_v5 hpre hg rfl hat hc hf; cases h
  | exitArrive => cases (ClcExitV5.exit_arrive hc hf).1
  | exitWait => cases (ClcExitV5.exit_wait hc hf).1
  | exit => cases (ClcExitV5.exit_event hc hf).1
end Events
private theorem flip_phase {n : Nat} (h : n < 2) : n ^^^ 1 = 1 - n := by
  interval_cases n <;> decide
local macro "sched_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    dsimp only [path_entry_123, path_entry_124, path_entry_125, path_entry_126, path_entry_127,
      path_entry_128, path_entry_129, path_entry_130, path_entry_131, path_entry_132,
      path_entry_133, path_entry_134, path_entry_136, path_entry_137, path_entry_138,
      path_entry_139, Cert.Paths4.path_entry_247, List.cons_append, List.nil_append]
    apply Exists.intro
    constructor
    · pcc_prod_run [Ref.refPcs, PTX.next, setReg, Function.update, pcc_arith,
        Arith.cmpNat, Int.natCast_inj, beq_iff_eq, beq_eq_false_iff_ne, decide_not, ne_eq,
        DType.width, b32, Nat.reducePow, Nat.mod_mod, Nat.add_zero, true_and, and_true,
        or_true, true_or, and_self, $ts,*]
      done
    · unfold AtD RegsAt
      and_intros
      all_goals first
        | rfl
        | assumption
        | (pcc_read_eval [Function.update, $ts,*]; done)
        | (pcc_read_eval [Function.update, $ts,*]
           pcc_close [DType.width, b32, $ts,*])
      all_goals first | rfl | assumption | omega))
private theorem follow {L : Launch} {g : Nat} {d d' : D} {e : Event} {u : TState}
    {path : List (Nat × Instr)} (hc : checkCodeTable kernel path)
    (hn : next L g d e = some (some d')) (hi : StepInv L g d')
    (hr : ∃ v, execPath Prod L g path u = some v ∧ AtD L g d' v) :
    ∃ d' v, next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u v ∧ AtD L g d' v ∧ StepInv L g d' := by
  obtain ⟨v, hv, hat⟩ := ClcExitV5.run_lands hc hr
  exact ⟨d', v, hn, hv, hat, hi⟩
local macro "route" d:term "via" hc:term "using"
    "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine .inl (.inr (follow (d' := $d) $hc ?_ ?_ ?_))
    · first | rfl | simp [Scheduler.next, $ts,*]
    · refine ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; first | assumption | decide⟩, ?_⟩
      first | (simp [Loader.leader, $ts,*]; done) | exact fun _ => by assumption
    · sched_run [$ts,*]))
abbrev StepResult (L : Launch) (g : Nat) (d : D) (e : Event) (u : TState) : Prop :=
  (next L g d e = some none ∨
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      AtD L g d' t' ∧ StepInv L g d') ∨
  (next L g d e = none ∧ Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u)
private abbrev StepSite (L : Launch) (g : Nat) (s : Site) : Prop :=
  ∀ {ap cp x : Nat} {r : Value} {t u : TState} {e : Event} {ins : Instr},
    let d : D := ⟨s, ap, cp, r, x⟩
    StepInv L g d → AtD L g d t → kernel.code[Ref.refPcs.schedPc s]? = some ins →
    Fires (Ref.refPcs.schedPc s) (eventTmpl Prod L g t ins.op) e (some u) → StepResult L g d e u
section Steps
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
local macro "step_inputs" ap:ident cp:ident x:ident resp:ident t:ident u:ident e:ident ins:ident
    d:ident hi:ident hat:ident hc:ident hf:ident hinv:ident hlead:ident hap:ident hcp:ident hx:ident
    hpc:ident hs0:ident ha0:ident hf0:ident hr:ident
    : tactic =>
  `(tactic| (
    intro $ap $cp $x $resp $t $u $e $ins $d $hi $hat $hc $hf
    dsimp only [$d:term] at $hi $hat $hc $hf ⊢
    obtain ⟨$hinv, $hlead⟩ := $hi
    have ⟨$hap, $hcp, $hx⟩ := $hinv
    dsimp only at $hap $hcp $hx
    have ⟨$hpc, $hs0, $ha0, $hf0, $hr⟩ := $hat
    simp only [RegsAt] at $hr:ident))
private theorem elect_exit_path {t : TState} {l ap cp x : Nat} {resp : Value}
    (h : AtD L g ⟨.elect, ap, cp, resp, x⟩ t) (hne : laneOf L g ≠ l) :
    ∃ v, execPath Prod L g (path_entry_123 ++ Cert.Paths4.path_entry_247)
      (PTX.next (setReg t rElectDst (.pred (laneOf L g == l)))) = some v ∧
      AtD L g ⟨.exitArrive, ap, cp, resp, x⟩ v := by
  obtain ⟨hpc, hs0, ha0, hf0, hw, _, hflag⟩ := h
  have hno : (laneOf L g == l) = false := beq_eq_false_iff_ne.mpr hne
  sched_run [hpc, hs0, ha0, hf0, hw, hflag, hno]
private theorem step_elect_aux (hpre : Pre P L mem0) : StepSite L g .elect := by
  step_inputs ap cp x resp t u e ins d hi hat hc hf hinv hlead hap hcp hx hpc hs0 ha0 hf0 hr
  have hb := hpre.sharedRange; unfold sharedBytes at hb
  have hdim := hpre.oneDimLaunch.1
  have hrank : (L.clusterCtaidOf (g / L.block)).get .x = g / L.block % 2 := by
    rw [Launch.oneDim_clusterCtaidOf hdim, Launch.oneDim_rankOfCta hdim, hpre.cluster]
    rfl
  have leadPath := Step.checkCodeTable_append path_entry_125_ok path_entry_126_ok
  have recvPath := Step.checkCodeTable_append path_entry_125_ok path_entry_130_ok
  obtain ⟨i, l, rfl, ho⟩ := elect_event rfl hat hc hf; obtain rfl := Option.some.inj ho
  obtain ⟨hw, _, hflag⟩ := hr
  by_cases he : laneOf L g = l
  · by_cases hl : g / L.block % 2 = 0
    · route ⟨.ackWait, 1, 0, resp, x⟩ via
        (Step.checkCodeTable_append path_entry_123_ok (Step.checkCodeTable_append
          path_entry_124_ok leadPath)) using
        [he, hl, Loader.leader, loopHead, hpc, hw, hflag, hs0, ha0, hrank, sregValue]
    · have hn : g / L.block % 2 = 1 := by omega
      route ⟨.arriveTx, 1, 0, resp, x⟩ via
        (Step.checkCodeTable_append path_entry_123_ok (Step.checkCodeTable_append
          path_entry_124_ok recvPath)) using
        [he, hl, hn, Loader.leader, loopHead, hpc, hw, hflag, hs0, ha0, hrank, sregValue]
  · exact .inl (.inr (follow
      (Step.checkCodeTable_append path_entry_123_ok Cert.Paths4.path_entry_247_ok)
      (by simp [next, he]) ⟨⟨hap, hcp, hx⟩, by simp⟩ (elect_exit_path hat he)))
private theorem step_ack_aux (hpre : Pre P L mem0) (hg : g < L.threads) :
    StepSite L g .ack := by
  step_inputs ap cp x resp t u e ins d hi hat hc hf hinv hlead hap hcp hx hpc hs0 ha0 hf0 hr
  have hb := hpre.sharedRange; unfold sharedBytes at hb
  have hdim := hpre.oneDimLaunch.1
  have hrank : (L.clusterCtaidOf (g / L.block)).get .x = g / L.block % 2 := by
    rw [Launch.oneDim_clusterCtaidOf hdim, Launch.oneDim_rankOfCta hdim, hpre.cluster]
    rfl
  have leadPath := Step.checkCodeTable_append path_entry_125_ok path_entry_126_ok
  have recvPath := Step.checkCodeTable_append path_entry_125_ok path_entry_130_ok
  obtain ⟨sc, rfl, ho⟩ := ack_event_v5 hpre hg rfl hat hc hf; obtain rfl := Option.some.inj ho
  obtain ⟨hw, _, _, hx0, hp, hq⟩ := hr
  have hxword := Nat.mod_eq_of_lt (show x < 4294967296 from hx)
  have hxnat := Arith.toNat_ofNat_of_lt (show x < 2 ^ 64 by omega)
  have hnone : (BitVec.ofInt 64 (-1)).toNat % 4294967296 = Loader.none32 := by decide
  by_cases hn : x = Loader.none32
  · route ⟨.exitArrive, ap, cp, resp, x⟩ via
      (Step.checkCodeTable_append path_entry_138_ok Cert.Paths4.path_entry_247_ok) using
      [hn, hpc, hw, hx0, hs0, ha0, hxword, hxnat, hnone]
  · by_cases hl : g / L.block % 2 = 0
    · route ⟨.ackWait, ap, cp, resp, x⟩ via
        (Step.checkCodeTable_append path_entry_138_ok (Step.checkCodeTable_append
          path_entry_139_ok leadPath)) using
        [hn, hl, Loader.leader, loopHead, hpc, hw, hx0, hp, hq, hs0, ha0, hrank,
          sregValue, hxword, hxnat, hnone]
    · have h1 : g / L.block % 2 = 1 := by omega
      route ⟨.arriveTx, ap, cp, resp, x⟩ via
        (Step.checkCodeTable_append path_entry_138_ok (Step.checkCodeTable_append
          path_entry_139_ok recvPath)) using
        [hn, hl, h1, Loader.leader, loopHead, hpc, hw, hx0, hp, hq, hs0, ha0, hrank,
          sregValue, hxword, hxnat, hnone]
private theorem step_clcFence_aux (hpre : Pre P L mem0) (hg : g < L.threads) :
    StepSite L g .clcFence := by
  step_inputs ap cp x resp t u e ins d hi hat hc hf hinv hlead hap hcp hx hpc hs0 ha0 hf0 hr
  have hb := hpre.sharedRange; unfold sharedBytes at hb
  obtain ⟨rfl, ho⟩ := ClcExitV5.fence hc code_fence_3 hf; obtain rfl := Option.some.inj ho
  obtain ⟨hw, hb0, hx0, hp, hq⟩ := hr
  have hcta := cta_lt hpre hg
  have ha128 : L.sharedBase + 128 < 4294967296 := by omega
  have hs32 : L.sharedBase < 4294967296 := by omega
  have ha64 := Arith.toNat_ofNat_of_lt (show L.sharedBase + 128 < 2 ^ 64 by omega)
  route ⟨.ack, ap, cp, resp, x⟩ via path_entry_137_ok using
    [hpc, hw, hb0, hx0, hp, hq, hs0, ha0, readSharedAddress, hg, hcta, ha128, ha64,
      map_zero hpre hg, ackPtr,
      Nat.mod_eq_of_lt ha128, Nat.mod_eq_of_lt hs32]
private theorem step_ackWait_aux (hpre : Pre P L mem0) : StepSite L g .ackWait := by
  step_inputs ap cp x resp t u e ins d hi hat hc hf hinv hlead hap hcp hx hpc hs0 ha0 hf0 hr
  have hb := hpre.sharedRange; unfold sharedBytes at hb
  obtain ⟨ok, sc, rfl, ho⟩ := ackWait_event_v5 hpre hinv rfl hat hc hf
  obtain rfl := Option.some.inj ho
  obtain ⟨hw, hb0, ha, hp, hq⟩ := hr
  have hlead' := hlead (.inl rfl)
  have haph := Nat.mod_eq_of_lt (show ap < 4294967296 by omega)
  have hfap := Nat.mod_eq_of_lt (show ap ^^^ 1 < 2 ^ 32 by rw [flip_phase hap]; omega)
  cases ok
  · route ⟨.ackWait, ap, cp, resp, x⟩ via
      (Step.checkCodeTable_append path_entry_127_ok path_entry_128_ok) using
      [hpc, hw, hb0, ha, hp, hq, hs0, ha0]
  · route ⟨.tryCancel, 1 - ap, cp, resp, x⟩ via
      (Step.checkCodeTable_append path_entry_127_ok path_entry_129_ok) using
      [hpc, hw, hb0, hp, hq, hs0, ha0, haph, flip_phase hap, hfap]
private theorem step_tryCancel_aux (hpre : Pre P L mem0) : StepSite L g .tryCancel := by
  step_inputs ap cp x resp t u e ins d hi hat hc hf hinv hlead hap hcp hx hpc hs0 ha0 hf0 hr
  have hb := hpre.sharedRange; unfold sharedBytes at hb
  obtain ⟨rfl, ho⟩ := tryCancel_event hpre rfl hat hc hf; obtain rfl := Option.some.inj ho
  obtain ⟨hw, _, _, hp, hq⟩ := hr
  route ⟨.arriveTx, ap, cp, resp, x⟩ via path_entry_130_ok using [hpc, hw, hp, hq, hs0, ha0]
private theorem step_arriveTx_aux (hpre : Pre P L mem0) : StepSite L g .arriveTx := by
  step_inputs ap cp x resp t u e ins d hi hat hc hf hinv hlead hap hcp hx hpc hs0 ha0 hf0 hr
  obtain ⟨sc, rfl, ho⟩ := arriveTx_event_v5 hpre rfl hat hc hf; obtain rfl := Option.some.inj ho
  obtain ⟨hw, hb0, ha, _, hp, hq⟩ := hr
  route ⟨.clcWait, ap, cp, resp, x⟩ via path_entry_131_ok using
    [hpc, hw, hb0, ha, hp, hq, hs0, ha0]
private theorem step_clcWait_aux (hpre : Pre P L mem0) : StepSite L g .clcWait := by
  step_inputs ap cp x resp t u e ins d hi hat hc hf hinv hlead hap hcp hx hpc hs0 ha0 hf0 hr
  have hb := hpre.sharedRange; unfold sharedBytes at hb
  obtain ⟨ok, sc, rfl, ho⟩ := clcWait_event_v5 hpre hinv rfl hat hc hf
  obtain rfl := Option.some.inj ho
  obtain ⟨hw, hb0, ha, hp, hq⟩ := hr
  have hcph := Nat.mod_eq_of_lt (show cp < 4294967296 by omega)
  have hfcp := Nat.mod_eq_of_lt (show cp ^^^ 1 < 2 ^ 32 by rw [flip_phase hcp]; omega)
  cases ok
  · route ⟨.clcWait, ap, cp, resp, x⟩ via
      (Step.checkCodeTable_append path_entry_132_ok path_entry_133_ok) using
      [hpc, hw, hb0, ha, hp, hq, hs0, ha0]
  · route ⟨.clcLoad, ap, 1 - cp, resp, x⟩ via
      (Step.checkCodeTable_append path_entry_132_ok path_entry_134_ok) using
      [hpc, hw, hb0, hp, hq, hs0, ha0, hcph, flip_phase hcp, hfcp]
private theorem step_clcLoad_aux (hpre : Pre P L mem0) : StepSite L g .clcLoad := by
  step_inputs ap cp x resp t u e ins d hi hat hc hf hinv hlead hap hcp hx hpc hs0 ha0 hf0 hr
  obtain ⟨bs, _, rfl, ho⟩ := clcLoad_event hpre rfl hat hc hf; obtain rfl := Option.some.inj ho
  have hd := ClcExitV5.decode_response (bs := bs) (L := L) (g := g) (pc := pc_load_1)
    (by decide) (codeTable_at path_entry_135_ok (i := 0) rfl)
    (codeTable_at path_entry_135_ok (i := 1) rfl) code_clc_3 hpc hs0 ha0 hf0
  cases h : Domain.responseOf bs with
  | none => exact .inr ⟨by simp [next, h], hd.2 h⟩
  | some r =>
    obtain ⟨v, hv, vp, vs, va, vf, vr, hframe⟩ := hd.1 r h
    obtain ⟨hw, hb0, _, hp, hq⟩ := hr
    refine .inl (.inr ⟨⟨.clcStatus, ap, cp, .clc r, x⟩, v, by simp [next, h],
      hv, ⟨vp, vs, va, vf, ?_⟩, ⟨⟨hap, hcp, hx⟩, by simp⟩⟩)
    exact ⟨(hframe _ (by decide)).trans hw, (hframe _ (by decide)).trans hb0,
      vr, (hframe _ (by decide)).trans hp, (hframe _ (by decide)).trans hq⟩
private theorem step_clcStatus_aux : StepSite L g .clcStatus := by
  step_inputs ap cp x resp t u e ins d hi hat hc hf hinv hlead hap hcp hx hpc hs0 ha0 hf0 hr
  obtain rfl := Option.some.inj (hc.symm.trans code_clc_3)
  obtain ⟨hw, hb0, hr0, hp, hq⟩ := hr
  obtain ⟨r, v, rfl, hqv, rfl, rfl⟩ := ClcExitV5.query_value hr0 hf
  cases hqv
  cases h : r.firstCta
  · have hskip := Step.checkCodeTable_cons code_clc_4 (Step.checkCodeTable_nil (K := kernel))
    route ⟨.clcFence, ap, cp, .clc r, Loader.none32⟩ via
      (Step.checkCodeTable_append path_entry_136_ok hskip) using
      [hpc, hw, hb0, hr0, hp, hq, hs0, ha0, h, instr_clc_4, Loader.none32]
  · route ⟨.clcFirst, ap, cp, .clc r, Loader.none32⟩ via path_entry_136_ok using
      [hpc, hw, hb0, hr0, hp, hq, hs0, ha0, h, Loader.none32]
private theorem step_clcFirst_aux : StepSite L g .clcFirst := by
  step_inputs ap cp x resp t u e ins d hi hat hc hf hinv hlead hap hcp hx hpc hs0 ha0 hf0 hr
  obtain rfl := Option.some.inj (hc.symm.trans code_clc_4)
  obtain ⟨hw, hb0, hr0, _, hp, hq⟩ := hr
  obtain ⟨r, v, rfl, hqv, rfl, rfl⟩ := ClcExitV5.query_value hr0 hf
  cases hh : r.firstCta with
  | none => simp [clcQueryValue, hh] at hqv
  | some c =>
    obtain ⟨cx, cy, cz⟩ := c
    simp only [clcQueryValue, hh, pure, Except.pure] at hqv
    cases hqv
    refine .inl (.inr ⟨⟨.clcFence, ap, cp, .clc r, cx.toNat⟩, _,
      by simp [next, hh], .refl, ?_, ⟨⟨hap, hcp, cx.isLt⟩, by simp⟩⟩)
    unfold AtD RegsAt
    pcc_frame [hpc, hs0, ha0, hf0, hw, hb0, hp, hq, Function.update, b32]
private theorem step_exitArrive_aux : StepSite L g .exitArrive := by
  step_inputs ap cp x resp t u e ins d hi hat hc hf hinv hlead hap hcp hx hpc hs0 ha0 hf0 hr
  obtain ⟨rfl, ho⟩ := ClcExitV5.exit_arrive hc hf; obtain rfl := Option.some.inj ho
  exact .inl (.inr ⟨⟨.exitWait, ap, cp, resp, x⟩, _, rfl, .refl,
    ⟨by rw [PTX.next, hpc]; rfl, hs0, ha0, hf0, hr⟩, ⟨⟨hap, hcp, hx⟩, by simp⟩⟩)
private theorem step_exitWait_aux : StepSite L g .exitWait := by
  step_inputs ap cp x resp t u e ins d hi hat hc hf hinv hlead hap hcp hx hpc hs0 ha0 hf0 hr
  obtain ⟨rfl, ho⟩ := ClcExitV5.exit_wait hc hf; obtain rfl := Option.some.inj ho
  obtain ⟨v, hv, vp, vs, va, vf, _⟩ :=
    ClcExitV5.exit_wait_run (L := L) (g := g) ⟨hpc, hs0, ha0, hf0, fun _ => hr⟩
  exact .inl (.inr ⟨⟨.exit, ap, cp, resp, x⟩, v, rfl, hv,
    ⟨vp, vs, va, vf, trivial⟩, ⟨⟨hap, hcp, hx⟩, by simp⟩⟩)
private theorem step_exit_aux : StepSite L g .exit := by
  step_inputs ap cp x resp t u e ins d hi hat hc hf hinv hlead hap hcp hx hpc hs0 ha0 hf0 hr
  have h := (ClcExitV5.exit_event hc hf).2
  cases h

end Steps

theorem step_sched {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hi : StepInv L g d)
    (hat : AtD L g d t) (hc : CodeAt d.site ins) (hf : FiresAt L g d.site t ins e (some u)) :
    StepResult L g d e u := by
  obtain ⟨s, ap, cp, resp, x⟩ := d
  cases s
  case elect => exact step_elect_aux hpre hi hat hc hf
  case ack => exact step_ack_aux hpre hg hi hat hc hf
  case clcFence => exact step_clcFence_aux hpre hg hi hat hc hf
  case ackWait => exact step_ackWait_aux hpre hi hat hc hf
  case tryCancel => exact step_tryCancel_aux hpre hi hat hc hf
  case arriveTx => exact step_arriveTx_aux hpre hi hat hc hf
  case clcWait => exact step_clcWait_aux hpre hi hat hc hf
  case clcLoad => exact step_clcLoad_aux hpre hi hat hc hf
  case clcStatus => exact step_clcStatus_aux hi hat hc hf
  case clcFirst => exact step_clcFirst_aux hi hat hc hf
  case exitArrive => exact step_exitArrive_aux hi hat hc hf
  case exitWait => exact step_exitWait_aux hi hat hc hf
  case exit => exact step_exit_aux hi hat hc hf
end
end PTX.Kernels.Fp16Gemm8192.Proof.Scheduler
