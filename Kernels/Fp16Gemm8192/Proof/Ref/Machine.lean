-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueV5
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderV5
import Kernels.Fp16Gemm8192.Proof.Ref.SchedulerV5
import Kernels.Fp16Gemm8192.Proof.Ref.MmaV5
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Epilogue
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0
import Kernels.Fp16Gemm8192.Proof.Cert.Shard2
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4

public section

/-! # A thread of the kernel as a Pure-PCC site machine

Glues the five Pure-PCC v5.3 role refinements (`PrologueV5`, `LoaderV5`, `SchedulerV5`, `MmaV5`,
`ConsumerV5Epilogue`) into `(code L g).Sound` (`sound`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.Flow

noncomputable section

/-! ### Per-role `site` obligations (instruction lookup, non-local, guard holds under `AtD`) -/

private theorem prologue_site_ok (L : Launch) (g : Nat) (p : Prologue.D) :
    ∃ ins, kernel.code[Ref.refPcs.proPc p.site]? = some ins ∧ ins.op.isLocal = false ∧
      ∀ t, Prologue.AtD L g p t → guardHolds t ins.guard = .ok true := by
  obtain ⟨s, w⟩ := p
  cases s with
  | shfl => exact ⟨_, Cert.Shard0.code_shfl_0, rfl, fun _ _ => rfl⟩
  | elect => exact ⟨_, Cert.Shard0.code_elect_0, rfl, fun _ _ => rfl⟩
  | init i => exact ⟨_, Prologue.code_init i, rfl, fun _ _ => rfl⟩
  | alloc => exact ⟨_, Cert.Shard0.code_tc_0, rfl, fun _ _ => rfl⟩
  | allocWrite => exact ⟨_, Cert.Shard0.code_tc_0, rfl, fun _ _ => rfl⟩
  | warpBar => exact ⟨_, Cert.Shard0.code_bar_0, rfl, fun _ _ => rfl⟩
  | fence => exact ⟨_, Cert.Shard0.code_fence_0, rfl, fun _ _ => rfl⟩
  | fenceInit => exact ⟨_, Cert.Shard0.code_fence_1, rfl, fun _ _ => rfl⟩
  | arrive => exact ⟨_, Cert.Shard0.code_bar_1, rfl, fun _ _ => rfl⟩
  | wait => exact ⟨_, Cert.Shard0.code_bar_2, rfl, fun _ _ => rfl⟩
  | setMaxReg => exact ⟨_, Cert.Shard0.code_setMaxReg_0, rfl, fun _ _ => rfl⟩
  | roleElect => exact ⟨_, Cert.Shard0.code_elect_1, rfl, fun _ _ => rfl⟩

private theorem mma_site_ok (L : Launch) (g : Nat) (m : Mma.D) :
    ∃ ins, kernel.code[Ref.refPcs.mmaPc m.site]? = some ins ∧ ins.op.isLocal = false ∧
      ∀ t, Mma.AtD L g m t → guardHolds t ins.guard = .ok true := by
  have mk : ∀ ins, kernel.code[Ref.refPcs.mmaPc m.site]? = some ins → ins.op.isLocal = false →
      ∃ ins, kernel.code[Ref.refPcs.mmaPc m.site]? = some ins ∧ ins.op.isLocal = false ∧
        ∀ t, Mma.AtD L g m t → guardHolds t ins.guard = .ok true := by
    intro ins hc hl
    refine ⟨ins, hc, hl, fun t ht => ?_⟩
    obtain ⟨ins', hc', -, hgd⟩ := Mma.guardOk ht
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    exact hgd
  obtain ⟨s, w, q, fp, ap, cp, resp, x⟩ := m
  cases s with
  | elect => exact mk _ Cert.Shard3.code_elect_3 rfl
  | clcWait => exact mk _ Cert.Shard3.code_mbarWait_15 rfl
  | clcLoad => exact mk _ Cert.Shard3.code_load_2 rfl
  | clcStatus => exact mk _ Cert.Shard3.code_clc_5 rfl
  | clcFirst => exact mk _ Cert.Shard3.code_clc_6 rfl
  | clcFence => exact mk _ Cert.Shard3.code_fence_4 rfl
  | ack => exact mk _ Cert.Shard3.code_mbarArrive_11 rfl
  | accWait => exact mk _ Cert.Shard3.code_mbarWait_16 rfl
  | full s =>
    match s with
    | ⟨0, _⟩ => exact mk _ Cert.Shard3.code_mbarWait_17 rfl
    | ⟨1, _⟩ => exact mk _ Cert.Shard3.code_mbarWait_18 rfl
    | ⟨2, _⟩ => exact mk _ Cert.Shard3.code_mbarWait_19 rfl
    | ⟨3, _⟩ => exact mk _ Cert.Shard3.code_mbarWait_20 rfl
  | mma s j =>
    match s, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact mk _ Cert.Shard3.code_mma_0 rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact mk _ Cert.Shard3.code_mma_1 rfl
    | ⟨0, _⟩, ⟨2, _⟩ => exact mk _ Cert.Shard3.code_mma_2 rfl
    | ⟨0, _⟩, ⟨3, _⟩ => exact mk _ Cert.Shard3.code_mma_3 rfl
    | ⟨1, _⟩, ⟨0, _⟩ => exact mk _ Cert.Shard3.code_mma_4 rfl
    | ⟨1, _⟩, ⟨1, _⟩ => exact mk _ Cert.Shard3.code_mma_5 rfl
    | ⟨1, _⟩, ⟨2, _⟩ => exact mk _ Cert.Shard3.code_mma_6 rfl
    | ⟨1, _⟩, ⟨3, _⟩ => exact mk _ Cert.Shard3.code_mma_7 rfl
    | ⟨2, _⟩, ⟨0, _⟩ => exact mk _ Cert.Shard3.code_mma_8 rfl
    | ⟨2, _⟩, ⟨1, _⟩ => exact mk _ Cert.Shard3.code_mma_9 rfl
    | ⟨2, _⟩, ⟨2, _⟩ => exact mk _ Cert.Shard3.code_mma_10 rfl
    | ⟨2, _⟩, ⟨3, _⟩ => exact mk _ Cert.Shard3.code_mma_11 rfl
    | ⟨3, _⟩, ⟨0, _⟩ => exact mk _ Cert.Shard3.code_mma_12 rfl
    | ⟨3, _⟩, ⟨1, _⟩ => exact mk _ Cert.Shard3.code_mma_13 rfl
    | ⟨3, _⟩, ⟨2, _⟩ => exact mk _ Cert.Shard3.code_mma_14 rfl
    | ⟨3, _⟩, ⟨3, _⟩ => exact mk _ Cert.Shard3.code_mma_15 rfl
  | commit s =>
    match s with
    | ⟨0, _⟩ => exact mk _ Cert.Shard3.code_tc_1 rfl
    | ⟨1, _⟩ => exact mk _ Cert.Shard3.code_tc_2 rfl
    | ⟨2, _⟩ => exact mk _ Cert.Shard3.code_tc_3 rfl
    | ⟨3, _⟩ => exact mk _ Cert.Shard3.code_tc_4 rfl
  | accCommit => exact mk _ Cert.Shard3.code_tc_5 rfl
  | exitArrive => exact mk _ Cert.Shard4.code_bar_20 rfl
  | exitWait => exact mk _ Cert.Shard4.code_bar_21 rfl
  | exit => exact mk _ Cert.Shard4.code_exit_0 rfl

private theorem sched_site_ok (L : Launch) (g : Nat) (sd : Scheduler.D) :
    ∃ ins, kernel.code[Ref.refPcs.schedPc sd.site]? = some ins ∧ ins.op.isLocal = false ∧
      ∀ t, Scheduler.AtD L g sd t → guardHolds t ins.guard = .ok true := by
  have mk : ∀ ins, kernel.code[Ref.refPcs.schedPc sd.site]? = some ins → ins.op.isLocal = false →
      ∃ ins, kernel.code[Ref.refPcs.schedPc sd.site]? = some ins ∧ ins.op.isLocal = false ∧
        ∀ t, Scheduler.AtD L g sd t → guardHolds t ins.guard = .ok true :=
    fun ins hc hl => ⟨ins, hc, hl, fun _ ht => Scheduler.guardOk ht hc⟩
  obtain ⟨s, ap, cp, resp, x⟩ := sd
  cases s with
  | elect => exact mk _ Cert.Shard2.code_elect_2 rfl
  | ackWait => exact mk _ Cert.Shard2.code_mbarWait_13 rfl
  | tryCancel => exact mk _ Cert.Shard2.code_clc_2 rfl
  | arriveTx => exact mk _ Cert.Shard2.code_mbarArrive_9 rfl
  | clcWait => exact mk _ Cert.Shard2.code_mbarWait_14 rfl
  | clcLoad => exact mk _ Cert.Shard2.code_load_1 rfl
  | clcStatus => exact mk _ Cert.Shard2.code_clc_3 rfl
  | clcFirst => exact mk _ Cert.Shard2.code_clc_4 rfl
  | clcFence => exact mk _ Cert.Shard2.code_fence_3 rfl
  | ack => exact mk _ Cert.Shard2.code_mbarArrive_10 rfl
  | exitArrive => exact mk _ Cert.Shard4.code_bar_20 rfl
  | exitWait => exact mk _ Cert.Shard4.code_bar_21 rfl
  | exit => exact mk _ Cert.Shard4.code_exit_0 rfl

/-! ### Register-anchor bridges between Prologue handoffs and role `AtD` predicates -/

private theorem reg_cons_tid : Prologue.regTid = Consumer.rTid := by decide +kernel
private theorem reg_cons_warp : Prologue.regWarp = Consumer.rWarp := by decide +kernel
private theorem reg_cons_param2 : Prologue.regParam2 = Consumer.rParam2 := by decide +kernel

private theorem reg_sched_warp : Prologue.regWarp = Scheduler.rWarp := by decide +kernel
private theorem reg_sched_mask : Prologue.regSchedElectMask = Scheduler.rElectMask := by
  decide +kernel
private theorem reg_sched_flag : Prologue.regSchedElectFlag = Scheduler.rElectFlag := by
  decide +kernel

private theorem reg_mma_w : Prologue.regWarp = Mma.rW := by decide +kernel
private theorem reg_mma_mask : Prologue.regMmaElectMask = Mma.rElectMask := by decide +kernel
private theorem reg_mma_flag : Prologue.regMmaElectFlag = Mma.rElectFlag := by decide +kernel
private theorem reg_mma_exit : Prologue.regExitNonZeroWarp = Mma.rExitPred := by decide +kernel

private theorem reg_loader_warp : Prologue.regWarp = Loader.rWarp := by decide +kernel
private theorem reg_loader_p0 : Prologue.regParam0 = Loader.rParamA := by decide +kernel
private theorem reg_loader_p1 : Prologue.regParam1 = Loader.rParamB := by decide +kernel
private theorem reg_loader_full0 : Prologue.regLoaderFull0 = Loader.rFullPtr 0 := by decide +kernel
private theorem reg_loader_cp : Prologue.regLoaderCp = Loader.rCp := by decide +kernel
private theorem reg_loader_row0 : Prologue.regLoaderRowA0 = Loader.rRow0 := by decide +kernel
private theorem reg_loader_row1 : Prologue.regLoaderRowA1 = Loader.rRow1 := by decide +kernel
private theorem reg_loader_colB : Prologue.regLoaderColB = Loader.rColB := by decide +kernel
private theorem reg_loader_q : Prologue.regLoaderQ = Loader.rQ := by decide +kernel
private theorem reg_loader_smem : Prologue.regLoaderSmem = Loader.rShared 0 := by decide +kernel
private theorem reg_loader_waddr : Prologue.regLoaderWait0Addr = Loader.rWaitAddr 0 := by
  decide +kernel
private theorem reg_loader_wpar : Prologue.regLoaderWait0Par = Loader.rWaitPar 0 := by
  decide +kernel
private theorem reg_loader_exit : Prologue.regExitNonZeroWarp = Loader.rExitPred := by
  decide +kernel

/-! ### Prologue step (intra-prologue + 4 role handoffs) -/

private theorem step_prologue {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {p : Prologue.D}
    {t u : TState} {e : Event} {ins : Instr}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hat : Prologue.AtD L g p t) (hi : Prologue.Inv p)
    (hc : kernel.code[Ref.refPcs.proPc p.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc p.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    (Prologue.next L g p e = some none ∨
      ∃ d' t', Prologue.next L g p e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ (code L g).Good (some d') t') := by
  cases hn : Prologue.next L g p e with
  | none =>
    exfalso
    obtain ⟨s, w⟩ := p
    cases s with
    | alloc =>
      obtain ⟨he, -⟩ := Prologue.event_alloc hpre rfl hat hc hf
      rw [he] at hn; simp [Prologue.next] at hn; split_ifs at hn
    | roleElect =>
      obtain ⟨inst, leader, he, -⟩ := Prologue.event_roleElect rfl hat hc hf
      rw [he] at hn; simp [Prologue.next] at hn; split_ifs at hn
    | shfl =>
      obtain ⟨recv, ok, he, -⟩ := Prologue.event_shfl hpre rfl hat hc hf
      rw [he] at hn; cases recv <;> simp [Prologue.next] at hn; split_ifs at hn
    | elect | init _ | allocWrite | warpBar | fence | fenceInit | arrive | wait | setMaxReg =>
      simp [Prologue.next] at hn; repeat' split_ifs at hn
  | some opt =>
    cases opt with
    | none => exact .inl rfl
    | some d' =>
      rcases d' with p' | r
      · obtain ⟨t', hrt, hat', hi'⟩ := Prologue.step_pro hpre hg hi hat hc hf hn
        exact .inr ⟨.inl p', t', rfl, hrt, hat', hi'⟩
      · obtain ⟨s, w⟩ := p
        cases s with
        | wait =>
          simp only [Prologue.next] at hn
          split_ifs at hn with h1 h2
          · cases hn
          · obtain rfl := Sum.inr.inj (Option.some.inj (Option.some.inj hn))
            obtain ⟨hw8, hwt⟩ := h2
            obtain ⟨t', hrt, hpc, hsub, hacc, hflt, htid, hw, hp2, -, -⟩ :=
              Prologue.handoff_cons hw8 hwt hat hc hf
            have htid256 : Consumer.tidOf L g < 256 := by omega
            refine .inr ⟨.inr (.cons Prologue.consStart), t', rfl, hrt,
              ⟨hpc, hsub, hacc, hflt, ?_, trivial⟩, ?_, htid256, ?_⟩
            · exact ⟨reg_cons_tid ▸ htid, reg_cons_warp ▸ hw, reg_cons_param2 ▸ hp2⟩
            · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            · intro h; simp [Prologue.consStart] at h
          · cases hn
        | setMaxReg =>
          simp only [Prologue.next] at hn
          split_ifs at hn with h11 h10 h89
          · cases hn
          · obtain rfl := Sum.inr.inj (Option.some.inj (Option.some.inj hn))
            subst h10
            obtain ⟨t', hrt, hpc, hsub, hacc, hflt, hmask, hflag, hw, -⟩ :=
              Prologue.handoff_sched hat hc hf
            refine .inr ⟨.inr (.sched Prologue.schedStart), t', rfl, hrt,
              ⟨hpc, hsub, hacc, hflt, reg_sched_warp ▸ hw, reg_sched_mask ▸ hmask,
                reg_sched_flag ▸ hflag⟩, ⟨by decide, by decide, by decide⟩, ?_⟩
            intro h; simp [Prologue.schedStart] at h
          · obtain rfl := Sum.inr.inj (Option.some.inj (Option.some.inj hn))
            obtain ⟨hlead, hnon⟩ := Prologue.handoff_mma hpre h89 hat hc hf
            cases hl : Loader.leader L g
            · obtain ⟨t', hrt, hpc, hsub, hacc, hflt, hexit, -⟩ := hnon hl
              refine .inr ⟨.inr (.mma (Prologue.mmaStart L g w)), t', rfl, hrt, ?_, ?_⟩
              · simp only [Prologue.mmaStart, hl, Bool.false_eq_true, ↓reduceIte]
                exact ⟨hpc, hsub, hacc, hflt, by
                  simp only [Mma.SiteRegs]; rw [← reg_mma_exit]; exact hexit⟩
              · refine ⟨?_, ?_, ?_⟩
                · refine ⟨h89, by simp [Prologue.mmaStart], by simp [Prologue.mmaStart],
                    by simp [Prologue.mmaStart], by simp [Prologue.mmaStart],
                    by simp [Prologue.mmaStart], by simp [Prologue.mmaStart]⟩
                · intro h; simp [Prologue.mmaStart, hl] at h
                · simp [Mma.Lead, Prologue.mmaStart, hl]
            · obtain ⟨t', hrt, hpc, hsub, hacc, hflt, hmask, hflag, hw, -⟩ := hlead hl
              refine .inr ⟨.inr (.mma (Prologue.mmaStart L g w)), t', rfl, hrt, ?_, ?_⟩
              · simp only [Prologue.mmaStart, hl, ↓reduceIte]
                exact ⟨hpc, hsub, hacc, hflt, by
                  simp only [Mma.SiteRegs]
                  exact ⟨by rw [← reg_mma_w]; exact hw, by rw [← reg_mma_flag]; exact hflag,
                    by rw [← reg_mma_mask]; exact hmask⟩⟩
              · refine ⟨?_, ?_, ?_⟩
                · refine ⟨h89, by simp [Prologue.mmaStart], by simp [Prologue.mmaStart],
                    by simp [Prologue.mmaStart], by simp [Prologue.mmaStart],
                    by simp [Prologue.mmaStart], by simp [Prologue.mmaStart]⟩
                · intro h; simp [Prologue.mmaStart, hl] at h
                · simp only [Mma.Lead, Prologue.mmaStart, hl, ↓reduceIte]
                  exact .inr (.inr (.inr (by simpa [Loader.leader] using hl)))
          · cases hn
        | roleElect =>
          obtain ⟨inst, leader, he, -⟩ := Prologue.event_roleElect rfl hat hc hf
          rw [he] at hn
          simp only [Prologue.next] at hn
          split_ifs at hn with hw11 hlane
          · obtain rfl := Sum.inr.inj (Option.some.inj (Option.some.inj hn))
            subst hw11
            obtain ⟨_, leader', he', heq, -⟩ := Prologue.handoff_loader hpre hg hat hc hf
            have hld : leader' = leader := by
              rw [he] at he'
              exact (Kind.elect.inj (Event.mk.inj he').2).2.2.symm
            subst hld
            obtain ⟨t', hrt, hpc, hsub, hacc, hflt, hwaddr, hwpar, -, hfull0, -, -, hrow0,
              hrow1, hcolB, hq, hcp, hsmem, hp0, hp1, -, hw⟩ := heq hlane
            have hm : Loader.claimM (g / L.block) < 16 := by
              simp only [Loader.claimM]; split_ifs <;> omega
            have hn' : Loader.claimN (g / L.block) < 32 := by
              simp only [Loader.claimN]; split_ifs <;> omega
            refine .inr ⟨.inr (.loader (Prologue.loaderStart L g)), t', rfl, hrt, ?_, ?_, ?_⟩
            · refine ⟨hpc, hsub, hacc, hflt, ⟨⟨reg_loader_warp ▸ hw, reg_loader_p0 ▸ hp0,
                reg_loader_p1 ▸ hp1, reg_loader_full0 ▸ hfull0, reg_loader_cp ▸ hcp⟩,
                reg_loader_row0 ▸ hrow0, reg_loader_row1 ▸ hrow1, reg_loader_colB ▸ hcolB,
                reg_loader_q ▸ hq⟩, reg_loader_smem ▸ hsmem, reg_loader_waddr ▸ hwaddr,
                reg_loader_wpar ▸ hwpar, fun h => by omega, fun h => by omega,
                fun h => by omega, fun h => by omega,
                ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩⟩
            · have hcl : g / L.block < 1024 := hpre.grid ▸ cta_lt hpre hg
              exact ⟨hm, hn', by simp [Prologue.loaderStart], by simp [Prologue.loaderStart],
                by simp [Prologue.loaderStart], by simp [Prologue.loaderStart]; omega⟩
            · intro b h; simp [Prologue.loaderStart] at h
          · obtain rfl := Sum.inr.inj (Option.some.inj (Option.some.inj hn))
            subst hw11
            obtain ⟨_, leader', he', -, hne⟩ := Prologue.handoff_loader hpre hg hat hc hf
            have hld : leader' = leader := by
              rw [he] at he'
              exact (Kind.elect.inj (Event.mk.inj he').2).2.2.symm
            subst hld
            obtain ⟨t', hrt, hpc, hsub, hacc, hflt, hexit, -⟩ := hne hlane
            refine .inr ⟨.inr (.loader Prologue.loaderIdle), t', rfl, hrt, ?_, ?_, ?_⟩
            · simp only [Prologue.loaderIdle]
              exact ⟨hpc, hsub, hacc, hflt, reg_loader_exit ▸ hexit⟩
            · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
            · intro b h; simp [Prologue.loaderIdle] at h
          · cases hn
        | shfl =>
          obtain ⟨recv, ok, he, -⟩ := Prologue.event_shfl hpre rfl hat hc hf
          rw [he] at hn; cases recv <;> simp [Prologue.next] at hn; split_ifs at hn <;> cases hn
        | alloc =>
          obtain ⟨he, -⟩ := Prologue.event_alloc hpre rfl hat hc hf
          rw [he] at hn; simp [Prologue.next] at hn; split_ifs at hn <;> cases hn
        | elect | init _ | allocWrite | warpBar | fence | fenceInit | arrive =>
          simp [Prologue.next] at hn; repeat' (split_ifs at hn <;> try cases hn)

/-! ### Top-level code-machine soundness -/

/-- Every thread of a launch satisfying the precondition is simulated by its code machine. -/
theorem sound {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) : (code L g).Sound where
  start := Prologue.start_atD (g := g) hpre
  steps := by
    intro d
    constructor
    · intro _
      rcases d with p | (l | m | s | c)
      · exact prologue_site_ok L g p
      · exact ⟨Loader.siteInstr l.site, Loader.code_site l.site,
          Loader.siteInstr_isLocal_false l.site, fun _ h => Loader.guardOk h⟩
      · exact mma_site_ok L g m
      · exact sched_site_ok L g s
      · exact Consumer.site_guardOk L g c
    · intro t e u ins hat hi hc hf
      rcases d with p | (l | m | s | c)
      · exact .inl (step_prologue hpre hg hat hi hc hf)
      · rcases Loader.step_loader hpre hg hi hat hc hf with
          (hn | ⟨d', t', hn, hr, hat', hi', hal'⟩) | ⟨hn, hdead⟩
        · exact .inl (.inl (by simp [code, hn]))
        · exact .inl (.inr ⟨.inr (.loader d'), t', by simp [code, hn], hr, hat', hi', hal'⟩)
        · exact .inr ⟨by simp [code, hn], hdead⟩
      · obtain ⟨hm, hq, hl⟩ := hi
        rcases Mma.step_mma hpre hg hm hq hl hat hc hf with
          (hn | ⟨d', t', hn, hr, hat', hi', hq', hl'⟩) | ⟨hn, hdead⟩
        · exact .inl (.inl (by simp [code, hn]))
        · exact .inl (.inr ⟨.inr (.mma d'), t', by simp [code, hn], hr, hat', hi', hq', hl'⟩)
        · exact .inr ⟨by simp [code, hn], hdead⟩
      · rcases Scheduler.step_sched hpre hg hi hat hc hf with
          (hn | ⟨d', t', hn, hr, hat', hi'⟩) | ⟨hn, hdead⟩
        · exact .inl (.inl (by simp [code, hn]))
        · exact .inl (.inr ⟨.inr (.sched d'), t', by simp [code, hn], hr, hat', hi'⟩)
        · exact .inr ⟨by simp [code, hn], hdead⟩
      · obtain ⟨hcInv, htid, -⟩ := hi
        rcases Consumer.step_cons rfl hpre hg htid hcInv hat hc hf with
          (hn | ⟨d', t', hn, hr, hat', hi'⟩) | ⟨hn, hdead⟩
        · exact .inl (.inl (by simp [code, hn]))
        · exact .inl (.inr ⟨.inr (.cons d'), t', by simp [code, hn], hr, hat', hi', htid,
            Consumer.next_ackFirst hn⟩)
        · exact .inr ⟨by simp [code, hn], hdead⟩

end
end PTX.Kernels.Fp16Gemm8192.Proof
