-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.V5.Machine
import Kernels.InklingRelDecode.Proof.Cert.Shard0
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Cert.Paths0
import Kernels.InklingRelDecode.Proof.Cert.Paths4
import Lemmas.Exec.Assumption.Facts
import Lemmas.V5.Step.Combinators
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.Arith
import Tactics.ExecRun
import Tactics.PccClose
import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Ref.Startup

public section

/-! # The startup as a pure V5 site machine

`machine Q L g` is the startup of `Ref/Startup.lean` as a deferred `V5.SiteMachine`: its states,
successors and invariant are the legacy startup's, its concrete states the semantic `AtD`. The
thread reaches the first state from the empty state (`start`) and every state other than the two
exits satisfies its step obligation (`stepAt`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Startup
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.InklingRelDecode
open PTX.Kernels.InklingRelDecode.Proof.Startup (Entry Site)
open PTX.Kernels.InklingRelDecode.Proof.Cert

noncomputable section
set_option maxRecDepth 4096

/-! ### The register anchors as numbers -/

private theorem rSplits : regSplits = 532 := by kernel_rfl
private theorem rHeadCols : regHeadCols = 531 := by kernel_rfl
private theorem rHeadRows : regHeadRows = 530 := by kernel_rfl
private theorem rPageRows : regPageRows = 529 := by kernel_rfl
private theorem rStrideBt : regStrideBt = 528 := by kernel_rfl
private theorem rBt : regBt = 2020 := by kernel_rfl
private theorem rKvDesc : regKvDesc = 1949 := by kernel_rfl
private theorem rTid : regTid = 462 := by kernel_rfl
private theorem rP3 : regP3 = 3 := by kernel_rfl
private theorem rSmem : regSmem = 534 := by kernel_rfl
private theorem rTmem : regTmem = 463 := by kernel_rfl
private theorem rWarp : regWarp = 464 := by kernel_rfl
private theorem rRecv : regRecv = 465 := by kernel_rfl
private theorem rStrideRel : regStrideRel = 527 := by kernel_rfl
private theorem rStrideQ : regStrideQ = 526 := by kernel_rfl
private theorem rScale : regScale = 525 := by kernel_rfl
private theorem rCu : regCu = 2022 := by kernel_rfl
private theorem rSeq : regSeq = 2021 := by kernel_rfl
private theorem rRel : regRel = 2019 := by kernel_rfl
private theorem rQ : regQ = 2018 := by kernel_rfl
private theorem rSplits128 : regSplits128 = 466 := by kernel_rfl

/-- The register anchors of the startup as the numbers of the decoded program. -/
theorem anchors :
    regP3 = 3 ∧ regTid = 462 ∧ regSplits = 532 ∧ regHeadCols = 531 ∧ regHeadRows = 530 ∧
      regPageRows = 529 ∧ regStrideBt = 528 ∧ regBt = 2020 ∧ regKvDesc = 1949 ∧
      regSmem = 534 ∧ regTmem = 463 ∧ regWarp = 464 ∧ regRecv = 465 ∧ regStrideRel = 527 ∧
      regStrideQ = 526 ∧ regScale = 525 ∧ regCu = 2022 ∧ regSeq = 2021 ∧ regRel = 2019 ∧
      regQ = 2018 ∧ regSplits128 = 466 :=
  ⟨rP3, rTid, rSplits, rHeadCols, rHeadRows, rPageRows, rStrideBt, rBt, rKvDesc, rSmem, rTmem,
    rWarp, rRecv, rStrideRel, rStrideQ, rScale, rCu, rSeq, rRel, rQ, rSplits128⟩

/-! ### The local steps of the startup are Core's -/

/-- The operations of the startup's local instructions. -/
private def coreOp : Op → Bool
  | .int _ | .move _ | .addr _ | .mem _ | .bra _ _ => true
  | _ => false

private theorem asms_localRule {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hop : coreOp op = true) : ∀ a ∈ Assumptions.all, a.localRule L g t op = none := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  cases op <;> simp only [coreOp, Bool.false_eq_true] at hop <;>
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | simp [Assumptions.lg2Exact, Assumptions.divFullExact, Assumptions.negExact]

private theorem asms_segFree {L : Launch} {g : Nat} {t : TState}
    (h : Assumptions.emuSites.contains t.pc = false) : SegFreeAt Assumptions.all L g t := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right
  · rfl
  · rfl
  · rfl
  · show (if Assumptions.emuSites.contains t.pc ∧ t.sub = 0 ∧ t.acc.isEmpty then _ else none) = none
    rw [h]
    simp
  all_goals rfl

/-- **A local step of the startup is Core's rule.** -/
private theorem local_core {L : Launch} {g : Nat} {t : TState} {op : Op}
    (h : Assumptions.emuSites.contains t.pc = false) (hop : coreOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op :=
  Core.execLocalA_of_noSeg_noRule (asms_segFree h) (asms_localRule hop)

/-- A certified path that lands in `Q`. -/
private theorem run_lands {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    {P : TState → Prop} (hc : checkCodeTable kernel path)
    (h : ∃ u, execPath Assumptions.all L g path t = some u ∧ P u) :
    ∃ u, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u ∧ P u := by
  obtain ⟨u, hu, hq⟩ := h
  exact ⟨u, run_rtg (runPath_generic hc hu), hq⟩

/-- Run a certified path of the startup's local instructions. -/
local macro "st_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try pcc_over_init)
    repeat
      apply execPath_step
      · first | rfl | (simp only [PTX.next, setReg, PTX.skip, $ts,*]; done)
      · first
        | apply execInstr_unguarded rfl rfl
          rw [local_core (by first | decide | (simp only [$ts,*]; decide)) rfl]
          pcc_local_eval_sym [$ts,*]
          done
        | apply execInstr_guarded_skip_mk
          pcc_read_eval [$ts,*]
          done
        | apply execInstr_guarded_take rfl
          · pcc_read_eval [$ts,*]
            done
          · rfl
          · rw [local_core (by first | decide | (simp only [$ts,*]; decide)) rfl]
            pcc_local_eval_sym [$ts,*]
            done
    try rfl))

/-- The concrete-state check after a run: the pc, the sub-step and the registers. -/
local macro "st_close" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try show AtD _ _ _ _ _)
    unfold AtD Common Regs
    (try unfold DpParams)
    simp only [rP3, rTid, rSplits, rHeadCols, rHeadRows, rPageRows, rStrideBt, rBt, rKvDesc,
      rSmem, rTmem, rWarp, rRecv, rStrideRel, rStrideQ, rScale, rCu, rSeq, rRel, rQ, rSplits128]
    and_intros
    all_goals first
      | rfl
      | (pcc_read_eval [Nat.reducePow, Nat.reduceMod, $ts,*]; done)
      | (pcc_read_eval [Nat.reducePow, Nat.reduceMod, $ts,*]
         simp only [Option.some.injEq, Value.pred.injEq, Value.bits.injEq, decide_eq_decide,
           BitVec.toNat_ofNat, true_and, b32, b64]
         first
           | omega
           | (simp only [eq_comm (a := false), decide_eq_false_iff_not]; omega)
           | (apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
                Nat.shiftLeft_eq, $ts,*]
              omega))))

/-! ### The launch facts -/

variable {Q : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem tid_x (hp : Pre Q L m) : sregValue L g ⟨.tid, some .x⟩ = some (g % 256) := by
  have hn : L.ntid = ⟨L.block, 1, 1⟩ := by rw [hp.ntid, hp.block]
  simp only [sregValue, Launch.tidOf, Dim3.coord, hn, Dim3.get, hp.block, Nat.mod_mod]

private theorem shared_lt (hp : Pre Q L m) : L.sharedBase < 4294967296 := by
  have := hp.sharedRange; unfold sharedBytes at this; omega

private theorem entryOf_eq (x : BitVec 64) :
    entryOf x = if x.toNat % 4294967296 < 4 then .dp else .worker := by
  have h : compare .lt .u 32 (truncBits 32 x) (truncBits 32 (BitVec.ofInt 64 4)) =
      decide (x.toNat % 4294967296 < 4) := by
    have h4 : (truncBits 32 (BitVec.ofInt 64 4)).toNat = 4 := by decide
    simp only [compare, h4, decide_eq_decide]
    simp only [truncBits, BitVec.toNat_ofNat]
    omega
  unfold entryOf
  rw [h]
  by_cases hx : x.toNat % 4294967296 < 4 <;> simp [hx]

private theorem next_over {t : TState} {n : Nat} (hpc : t.pc + 1 = n) (hf : t.fault = none) :
    PTX.next t = ⟨n, toRegsOver [] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  cases t; cases hf; subst hpc; rfl

private theorem next_setReg_over {t : TState} {n r : Nat} {v : Value} (hpc : t.pc + 1 = n)
    (hf : t.fault = none) :
    PTX.next (setReg t r v) = ⟨n, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  rw [setReg_over]; cases t; cases hf; subst hpc; rfl

/-- The registers of `Common` as numbers. -/
private theorem common_regs {t : TState} (h : Common Q L g t) :
    t.regs 3 = some (.pred (decide (g % L.block < 32))) ∧
    t.regs 462 = some (b32 (g % L.block)) ∧
    t.regs 532 = some (b32 Q.splits) ∧ t.regs 531 = some (b32 Q.headCols) ∧
    t.regs 530 = some (b32 Q.headRows) ∧ t.regs 529 = some (b32 Q.pageRows) ∧
    t.regs 528 = some (b32 Q.strideBt) ∧ t.regs 2020 = some (b64 Q.btBase) ∧
    t.regs 1949 = some (.ptr 64 true (.param (param "1")) 0) ∧
    t.regs 534 = some (b32 L.sharedBase) := by
  simpa only [Common, rP3, rTid, rSplits, rHeadCols, rHeadRows, rPageRows, rStrideBt, rBt,
    rKvDesc, rSmem] using h

/-- `Common` survives a write of a register it does not name. -/
private theorem common_update {t u : TState} (h : Common Q L g t) {r : Nat} {v : Value}
    (hr : r ≠ 3 ∧ r ≠ 462 ∧ r ≠ 532 ∧ r ≠ 531 ∧ r ≠ 530 ∧ r ≠ 529 ∧ r ≠ 528 ∧ r ≠ 2020 ∧
      r ≠ 1949 ∧ r ≠ 534)
    (hu : u.regs = Function.update t.regs r (some v)) : Common Q L g u := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := common_regs h
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hr
  simp only [Common, rP3, rTid, rSplits, rHeadCols, rHeadRows, rPageRows, rStrideBt, rBt,
    rKvDesc, rSmem, hu]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [Function.update_of_ne (by omega)] <;> assumption

private theorem stepAt_mk {d : D} {ins : Instr}
    (hcode : kernel.code[Site.pc d.site]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : Inv L g d →
      ins.guard = none ∨ (ins.guard = some (regP3, false) ∧ g % L.block < 32))
    (hpost : ∀ {t e u}, AtD Q L g d t → Inv L g d →
      Fires (Site.pc d.site) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      Step.Post (machine Q L g) d e u) :
    (machine Q L g).StepAt d where
  site hi := ⟨ins, hcode, hloc, hguard hi⟩
  step := by
    intro t e u ins' ha hi hc hf
    obtain rfl : ins' = ins := Option.some.inj (hc.symm.trans hcode)
    rcases hpost ha hi hf with hn | ⟨d', path, t', hn, ht, hx, hg⟩ | hd
    · exact .inl (.inl hn)
    · exact .inl (.inr ⟨d', t', hn, run_rtg (runPath_generic ht hx), hg⟩)
    · exact .inr hd

/-! ### The start -/

private theorem start_atD (hp : Pre Q L m) :
    ∃ t, Relation.ReflTransGen (Tau kernel Assumptions.all L g) {} t ∧
      AtD Q L g (init L g) t ∧ Inv L g (init L g) := by
  have h24 : L.params "_rel_verify_kernel_param_24" = some (BitVec.ofNat 64 Q.splits) :=
    hp.paramSplits
  have h23 : L.params "_rel_verify_kernel_param_23" = some (BitVec.ofNat 64 Q.headCols) :=
    hp.paramHeadCols
  have h22 : L.params "_rel_verify_kernel_param_22" = some (BitVec.ofNat 64 Q.headRows) :=
    hp.paramHeadRows
  have h21 : L.params "_rel_verify_kernel_param_21" = some (BitVec.ofNat 64 Q.pageRows) :=
    hp.paramPageRows
  have h18 : L.params "_rel_verify_kernel_param_18" = some (BitVec.ofNat 64 Q.strideBt) :=
    hp.paramStrideBt
  have h7 : L.params "_rel_verify_kernel_param_7" = some (BitVec.ofNat 64 Q.btBase) :=
    hp.paramBt
  have htid := tid_x (g := g) hp
  obtain ⟨_, _, hsb0, hpr0, hhr0, hhc0⟩ := hp.scalarsRange
  have hsp : Q.splits < 4294967296 := by have := hp.splitsRange; omega
  have hhc : Q.headCols < 4294967296 := by omega
  have hhr : Q.headRows < 4294967296 := by omega
  have hpr : Q.pageRows < 4294967296 := by omega
  have hsb : Q.strideBt < 4294967296 := by omega
  have hsm := shared_lt hp
  have htm : g % 256 < 4294967296 := by omega
  have htm' : g % 256 < 18446744073709551616 := by omega
  have hblk := hp.block
  by_cases hw : g % L.block < 32
  · simp only [init, hw, ↓reduceIte]
    apply run_lands Paths0.path_entry_0_ok
    rw [init_tstate_toRegs]
    dsimp only [Paths0.path_entry_0]
    apply Exists.intro
    refine ⟨?_, ?_, fun _ => hw⟩
    · st_run [h24, h23, h22, h21, h18, h7, htid, pcc_arith, DType.width]
    · st_close [Nat.mod_eq_of_lt hsp, Nat.mod_eq_of_lt hhc, Nat.mod_eq_of_lt hhr,
        Nat.mod_eq_of_lt hpr, Nat.mod_eq_of_lt hsb, Nat.mod_eq_of_lt hsm, Nat.mod_eq_of_lt htm,
        Nat.mod_eq_of_lt htm', Nat.add_zero, hblk]
  · have hw' : ¬ g % 256 < 32 := by rwa [hblk] at hw
    simp only [init, hw, ↓reduceIte]
    apply run_lands (Step.checkCodeTable_append Paths0.path_entry_0_ok
      (Step.checkCodeTable_cons Shard0.code_tc_0 Step.checkCodeTable_nil))
    rw [init_tstate_toRegs]
    dsimp only [Paths0.path_entry_0, Shard0.instr_tc_0, List.cons_append, List.nil_append]
    apply Exists.intro
    refine ⟨?_, ?_, fun h => by simp at h⟩
    · st_run [h24, h23, h22, h21, h18, h7, htid, pcc_arith, DType.width, Nat.reducePow,
        Nat.reduceMod, Nat.mod_eq_of_lt htm, Nat.mod_eq_of_lt htm', BitVec.toNat_ofNat, hw',
        decide_false]
    · st_close [Nat.mod_eq_of_lt hsp, Nat.mod_eq_of_lt hhc, Nat.mod_eq_of_lt hhr,
        Nat.mod_eq_of_lt hpr, Nat.mod_eq_of_lt hsb, Nat.mod_eq_of_lt hsm, Nat.mod_eq_of_lt htm,
        Nat.mod_eq_of_lt htm', Nat.add_zero, hblk]

/-! ### The steps -/

private theorem step_alloc (hp : Pre Q L m) (tm : Nat) (x : BitVec 64) (w : Value) :
    (machine Q L g).StepAt ⟨.alloc, tm, x, w⟩ := by
  refine stepAt_mk (ins := Shard0.instr_tc_0) Shard0.code_tc_0 rfl
    (fun hi => .inr ⟨by rw [rP3]; rfl, hi (.inl rfl)⟩) ?_
  intro t e u hat hi hf
  obtain ⟨hpc, hsub, hacc, hfl, hc, -⟩ := hat
  have h534 := (common_regs hc).2.2.2.2.2.2.2.2.2
  have hsm := shared_lt hp
  obtain ⟨rfl, hu⟩ := site_tc_alloc Shard0.code_tc_0 Shard0.code_tc_0 (by rw [hp.block])
    (effAddr_b32 h534 hsm) (readBits_imm (n := 512) (by decide))
    (by have := hp.sharedAlignment; dsimp; omega) (by decide) hsub hf
  obtain rfl := Option.some.inj hu
  by_cases hl : laneOf L g = 0
  · refine Step.Post.here (d' := (⟨.allocWr, tm, x, w⟩ : D)) (by simp [machine, succ, hl]) ?_
      (fun _ => hi (.inl rfl))
    simp only [hl, ↓reduceIte]
    exact ⟨hpc, rfl, hacc, hfl, hc, trivial⟩
  · refine Step.Post.here (d' := (⟨.bar0, tm, x, w⟩ : D)) (by simp [machine, succ, hl]) ?_
      (fun h => by simp at h)
    simp only [hl, ↓reduceIte]
    exact ⟨by simp [PTX.next, hpc, Site.pc], hsub, hacc, hfl, hc, trivial⟩

private theorem step_allocWr (hp : Pre Q L m) (tm : Nat) (x : BitVec 64) (w : Value) :
    (machine Q L g).StepAt ⟨.allocWr, tm, x, w⟩ := by
  refine stepAt_mk (ins := Shard0.instr_tc_0) Shard0.code_tc_0 rfl
    (fun hi => .inr ⟨by rw [rP3]; rfl, hi (.inr (.inl rfl))⟩) ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hsub, hacc, hfl, hc, -⟩ := hat
  have h534 := (common_regs hc).2.2.2.2.2.2.2.2.2
  have hsm := shared_lt hp
  obtain ⟨_, _, rfl, hu⟩ := site_tc_alloc_store Shard0.code_tc_0 Shard0.code_tc_0
    (by rw [hp.block]) (effAddr_b32 h534 hsm) (readBits_imm (n := 512) (by decide))
    (by have := hp.sharedAlignment; dsimp; omega) (by decide) (by simp [hsub, Site.sub]) hf
  obtain rfl := Option.some.inj hu
  refine Step.Post.here (d' := (⟨.bar0, tm, x, w⟩ : D)) (by simp [machine, succ]) ?_
    (fun h => by simp at h)
  exact ⟨by simp [hpc, Site.pc], rfl, hacc, hfl, hc, trivial⟩

private theorem step_bar0 (tm : Nat) (x : BitVec 64) (w : Value) :
    (machine Q L g).StepAt ⟨.bar0, tm, x, w⟩ := by
  refine stepAt_mk (ins := Shard0.instr_bar_0) Shard0.code_bar_0 rfl (fun _ => .inl rfl) ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hsub, hacc, hfl, hc, -⟩ := hat
  obtain ⟨rfl, hu⟩ := site_bar_sync Shard0.code_bar_0 Shard0.code_bar_0
    (readBits_imm (n := 0) (by decide)) (by decide) hf
  obtain rfl := Option.some.inj hu
  refine Step.Post.here (d' := (⟨.ld0, tm, x, w⟩ : D)) (by simp [machine, succ]) ?_
    (fun h => by simp at h)
  exact ⟨by simp [PTX.next, hpc, Site.pc], hsub, hacc, hfl, hc, trivial⟩

private theorem step_ld0 (hp : Pre Q L m) (tm : Nat) (x : BitVec 64) (w : Value) :
    (machine Q L g).StepAt ⟨.ld0, tm, x, w⟩ := by
  refine stepAt_mk (ins := Shard0.instr_load_0) Shard0.code_load_0 rfl (fun _ => .inl rfl) ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hsub, hacc, hfl, hc, -⟩ := hat
  have hsm := shared_lt hp
  have hal := hp.sharedAlignment
  have haddr : wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + 0)) 0 = L.sharedBase := by
    simp only [wrapAddr, truncBits, Nat.add_zero]
    have h0 : BitVec.ofNat 64 L.sharedBase + BitVec.ofInt 64 0 = BitVec.ofNat 64 L.sharedBase :=
      BitVec.add_zero _
    rw [h0, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [tmpl_load_sharedSym_vec (A := Assumptions.all) (L := L) (g := g) (t := t)
    Shard0.code_load_0 Shard0.code_load_0 (haddr := haddr)
    (hal := by simp only [DType.width]; omega)] at hf
  obtain ⟨bs, -, rfl, hu⟩ := hf
  have hu' := Option.some.inj hu
  cases hr : rebuild 3 bs with
  | error f =>
    refine Step.Post.fault (f := f) (by simp [machine, succ, hr]) ?_
    rw [hu']
    simp [afterAccessLoad, hr, bind, Except.bind]
  | ok v =>
    have hn : (machine Q L g).next ⟨.ld0, tm, x, w⟩ ⟨Site.pc .ld0, .rd
        { loc := ⟨.shared, g / L.block, L.sharedBase + 32 / 8 * t.sub⟩, size := 32 / 8,
          elem := t.sub } bs⟩ = some (some ⟨.bar1, (word32 v).getD 0, x, v⟩) := by
      simp only [machine, succ, hr]
      cases word32 v <;> rfl
    refine Step.Post.here hn ?_ (fun h => by simp at h)
    have hsub0 : t.sub = 0 := hsub
    have hu2 : u = { setReg t 463 v with pc := t.pc + 1, sub := 0, acc := [] } := by
      rw [hu']
      simp [afterAccessLoad, hr, hsub0, hacc, extendLoaded, setRegs, MemAccess.regs, bind,
        Except.bind, pure, Except.pure]
    subst hu2
    refine ⟨by simp [hpc, Site.pc], rfl, rfl, hfl,
      common_update hc (by omega) rfl, ?_⟩
    show (setReg t 463 v).regs regTmem = some v
    simp [rTmem, setReg]

private theorem step_bar1 (hp : Pre Q L m) (tm : Nat) (x : BitVec 64) (w : Value) :
    (machine Q L g).StepAt ⟨.bar1, tm, x, w⟩ := by
  refine stepAt_mk (ins := Shard0.instr_bar_1) Shard0.code_bar_1 rfl (fun _ => .inl rfl) ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hsub, hacc, hfl, hc, h463⟩ := hat
  obtain ⟨rfl, hu⟩ := site_bar_sync Shard0.code_bar_1 Shard0.code_bar_1
    (readBits_imm (n := 0) (by decide)) (by decide) hf
  obtain rfl := Option.some.inj hu
  by_cases hl : g % L.block < 32
  · refine Step.Post.here (d' := (⟨.relinq, tm, x, w⟩ : D)) (by simp [machine, succ, hl]) ?_
      (fun _ => hl)
    exact ⟨by simp [PTX.next, hpc, Site.pc], hsub, hacc, hfl, hc, h463⟩
  · refine Step.Post.lands (d' := (⟨.shfl, tm, x, w⟩ : D))
      (path := (15, Shard0.instr_tc_1) :: Paths0.path_entry_1) (by simp [machine, succ, hl])
      (Step.checkCodeTable_cons Shard0.code_tc_1 Paths0.path_entry_1_ok) ?_
    obtain ⟨h3, h462, h532, h531, h530, h529, h528, h2020, h1949, h534⟩ := common_regs hc
    have hpc' : t.pc + 1 = 15 := by rw [hpc]; rfl
    have hsub' : t.sub = 0 := hsub
    have h463' : t.regs 463 = some w := by simpa only [Regs, rTmem] using h463
    have hl' : ¬ g % 256 < 32 := by rwa [hp.block] at hl
    have hblk := hp.block
    rw [next_over hpc' hfl]
    dsimp only [Paths0.path_entry_1, Shard0.instr_tc_1]
    apply Exists.intro
    refine ⟨?_, ?_, fun h => by simp at h⟩
    · st_run [h3, h462, hblk, hl', decide_false, pcc_arith, DType.width]
    · st_close [h3, h462, h532, h531, h530, h529, h528, h2020, h1949, h534, h463', hsub', hacc,
        hblk]

private theorem step_relinq (hp : Pre Q L m) (tm : Nat) (x : BitVec 64) (w : Value) :
    (machine Q L g).StepAt ⟨.relinq, tm, x, w⟩ := by
  refine stepAt_mk (ins := Shard0.instr_tc_1) Shard0.code_tc_1 rfl
    (fun hi => .inr ⟨by rw [rP3]; rfl, hi (.inr (.inr rfl))⟩) ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hsub, hacc, hfl, hc, h463⟩ := hat
  obtain ⟨rfl, hu⟩ := site_tc_relinquish Shard0.code_tc_1 Shard0.code_tc_1 (by rw [hp.block]) hf
  obtain rfl := Option.some.inj hu
  refine Step.Post.lands (d' := (⟨.shfl, tm, x, w⟩ : D)) (path := Paths0.path_entry_1)
    (by simp [machine, succ]) Paths0.path_entry_1_ok ?_
  obtain ⟨h3, h462, h532, h531, h530, h529, h528, h2020, h1949, h534⟩ := common_regs hc
  have hpc' : t.pc + 1 = 16 := by rw [hpc]; rfl
  have hsub' : t.sub = 0 := hsub
  have h463' : t.regs 463 = some w := by simpa only [Regs, rTmem] using h463
  have hblk := hp.block
  rw [next_over hpc' hfl]
  dsimp only [Paths0.path_entry_1]
  apply Exists.intro
  refine ⟨?_, ?_, fun h => by simp at h⟩
  · st_run [h3, h462, hblk, pcc_arith, DType.width]
  · st_close [h3, h462, h532, h531, h530, h529, h528, h2020, h1949, h534, h463', hsub', hacc,
      hblk]

private theorem step_shfl (hp : Pre Q L m) (tm : Nat) (x0 : BitVec 64) (w : Value) :
    (machine Q L g).StepAt ⟨.shfl, tm, x0, w⟩ := by
  refine stepAt_mk (ins := Shard0.instr_shfl_0) Shard0.code_shfl_0 rfl (fun _ => .inl rfl) ?_
  intro t e u hat _ hf
  obtain ⟨hpc, hsub, hacc, hfl, hc, hr⟩ := hat
  have hr' : t.regs 463 = some w ∧ t.regs 464 = some (b32 (g % L.block / 32)) := by
    simpa only [Regs, rTmem, rWarp] using hr
  obtain ⟨h463, h464⟩ := hr'
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    simp only [readBits, pure, Except.pure, Except.ok.injEq]
    decide
  have ha : readValue L g t 32 (.reg 464) = .ok (b32 (g % L.block / 32)) := by
    simp [readValue, readReg, h464, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard0.code_shfl_0 Shard0.code_shfl_0
    hm (by decide) (by rw [hp.block]) ha rfl (readBits_imm (n := 0) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv
  case bits wd xv =>
    by_cases hw32 : wd = 32
    · subst hw32
      obtain ⟨h3, h462, h532, h531, h530, h529, h528, h2020, h1949, h534⟩ := common_regs hc
      have hpc' : t.pc + 1 = 18 := by rw [hpc]; rfl
      have hsub' : t.sub = 0 := hsub
      have hblk := hp.block
      have hsp : Q.splits < 4294967296 := by have := hp.splitsRange; omega
      by_cases hdp : xv.toNat % 4294967296 < 4
      · have hen : entryOf xv = .dp := by rw [entryOf_eq]; simp [hdp]
        obtain ⟨_, hsq, hsr, -⟩ := hp.scalarsRange
        have hsq' : Q.strideQ < 4294967296 := by omega
        have hsr' : Q.strideRel < 4294967296 := by omega
        obtain ⟨bits, -, h15, -⟩ := hp.paramScale
        have h15' : L.params "_rel_verify_kernel_param_15" = some (BitVec.ofNat 64 bits) := h15
        have h17 : L.params "_rel_verify_kernel_param_17" = some (BitVec.ofNat 64 Q.strideRel) :=
          hp.paramStrideRel
        have h16 : L.params "_rel_verify_kernel_param_16" = some (BitVec.ofNat 64 Q.strideQ) :=
          hp.paramStrideQ
        have h9 : L.params "_rel_verify_kernel_param_9" = some (BitVec.ofNat 64 Q.cuBase) :=
          hp.paramCu
        have h8 : L.params "_rel_verify_kernel_param_8" = some (BitVec.ofNat 64 Q.seqBase) :=
          hp.paramSeq
        have h6 : L.params "_rel_verify_kernel_param_6" = some (BitVec.ofNat 64 Q.relBase) :=
          hp.paramRel
        have h0 : L.params "_rel_verify_kernel_param_0" = some (BitVec.ofNat 64 Q.qBase) :=
          hp.paramQ
        refine Step.Post.lands (d' := (⟨.enter .dp, tm, xv, w⟩ : D))
          (path := Paths0.path_entry_2 ++ Paths0.path_entry_3) (by simp [machine, succ, hen])
          (Step.checkCodeTable_append Paths0.path_entry_2_ok Paths0.path_entry_3_ok) ?_
        dsimp only
        rw [next_setReg_over hpc' hfl]
        dsimp only [Paths0.path_entry_2, Paths0.path_entry_3, List.cons_append,
          List.nil_append]
        apply Exists.intro
        refine ⟨?_, ?_, fun h => by simp at h⟩
        · st_run [hdp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_true, h15',
            h17, h16, h9, h8, h6, h0, pcc_arith, DType.width]
        · st_close [h3, h462, h532, h531, h530, h529, h528, h2020, h1949, h534, h463, h464,
            hsub', hacc, hblk, h15, Option.getD_some, pcc_arith, Nat.mod_eq_of_lt hsq',
            Nat.mod_eq_of_lt hsr']
      · have hen : entryOf xv = .worker := by rw [entryOf_eq]; simp [hdp]
        refine Step.Post.lands (d' := (⟨.enter .worker, tm, xv, w⟩ : D))
          (path := Paths0.path_entry_2 ++ Paths4.path_entry_281) (by simp [machine, succ, hen])
          (Step.checkCodeTable_append Paths0.path_entry_2_ok Paths4.path_entry_281_ok) ?_
        dsimp only
        rw [next_setReg_over hpc' hfl]
        dsimp only [Paths0.path_entry_2, Paths4.path_entry_281, List.cons_append,
          List.nil_append]
        apply Exists.intro
        refine ⟨?_, ?_, fun h => by simp at h⟩
        · st_run [hdp, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_false, h532,
            pcc_arith, DType.width]
        · st_close [h3, h462, h532, h531, h530, h529, h528, h2020, h1949, h534, h463, h464,
            hsub', hacc, hblk, Nat.reduceLeDiff, Nat.mod_eq_of_lt hsp]
    · exact Step.Post.stop (by simp [machine, succ, hw32])
  all_goals exact Step.Post.stop (by simp [machine, succ])

/-- **The event of each startup state** (`Ev`). -/
theorem shape (hp : Pre Q L m) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : AtD Q L g d t) (hc : kernel.code[Site.pc d.site]? = some ins)
    (hf : Fires (Site.pc d.site) (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev L g d e := by
  obtain ⟨s, tm, x, w⟩ := d
  obtain ⟨hpc, hsub, hacc, hfl, hc', hr⟩ := hat
  have hsm := shared_lt hp
  cases s with
  | alloc =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_tc_0)
    have h534 := (common_regs hc').2.2.2.2.2.2.2.2.2
    obtain ⟨rfl, -⟩ := site_tc_alloc Shard0.code_tc_0 Shard0.code_tc_0 (by rw [hp.block])
      (effAddr_b32 h534 hsm) (readBits_imm (n := 512) (by decide))
      (by have := hp.sharedAlignment; dsimp; omega) (by decide) hsub hf
    rfl
  | allocWr =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_tc_0)
    have h534 := (common_regs hc').2.2.2.2.2.2.2.2.2
    obtain ⟨col, hcol, rfl, -⟩ := site_tc_alloc_store Shard0.code_tc_0 Shard0.code_tc_0
      (by rw [hp.block]) (effAddr_b32 h534 hsm) (readBits_imm (n := 512) (by decide))
      (by have := hp.sharedAlignment; dsimp; omega) (by decide) (by simp [hsub, Site.sub]) hf
    exact ⟨col, hcol, rfl⟩
  | bar0 =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_bar_0)
    obtain ⟨rfl, -⟩ := site_bar_sync Shard0.code_bar_0 Shard0.code_bar_0
      (readBits_imm (n := 0) (by decide)) (by decide) hf
    rfl
  | bar1 =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_bar_1)
    obtain ⟨rfl, -⟩ := site_bar_sync Shard0.code_bar_1 Shard0.code_bar_1
      (readBits_imm (n := 0) (by decide)) (by decide) hf
    rfl
  | ld0 =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_load_0)
    have hal := hp.sharedAlignment
    have haddr : wrapAddr 32 (BitVec.ofNat 64 (L.sharedBase + 0)) 0 = L.sharedBase := by
      simp only [wrapAddr, truncBits, Nat.add_zero]
      have h0 : BitVec.ofNat 64 L.sharedBase + BitVec.ofInt 64 0 = BitVec.ofNat 64 L.sharedBase :=
        BitVec.add_zero _
      rw [h0, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [tmpl_load_sharedSym_vec (A := Assumptions.all) (L := L) (g := g) (t := t)
      Shard0.code_load_0 Shard0.code_load_0 (haddr := haddr)
      (hal := by simp only [DType.width]; omega)] at hf
    obtain ⟨bs, -, rfl, -⟩ := hf
    have hsub0 : t.sub = 0 := hsub
    exact ⟨_, bs, rfl, by simp [hsub0], rfl, hsub0⟩
  | relinq =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_tc_1)
    obtain ⟨rfl, -⟩ := site_tc_relinquish Shard0.code_tc_1 Shard0.code_tc_1 (by rw [hp.block]) hf
    rfl
  | shfl =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_shfl_0)
    have h464 : t.regs 464 = some (b32 (g % L.block / 32)) := by
      simpa only [Regs, rTmem, rWarp] using hr.2
    have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
      simp only [readBits, pure, Except.pure, Except.ok.injEq]
      decide
    have ha : readValue L g t 32 (.reg 464) = .ok (b32 (g % L.block / 32)) := by
      simp [readValue, readReg, h464, pure, Except.pure]
    obtain ⟨recv, ok, rfl, -⟩ := site_shfl_idx (p := none) Shard0.code_shfl_0 Shard0.code_shfl_0
      hm (by decide) (by rw [hp.block]) ha rfl (readBits_imm (n := 0) (by decide))
      (readBits_imm (n := 31) (by decide)) hf
    exact ⟨recv, ok, rfl⟩
  | enter r => trivial

/-- **No startup site other than the exits has an undefined-behaviour template.** -/
theorem safe_site (hp : Pre Q L m) {d : D} {t : TState} {ins : Instr} (hat : AtD Q L g d t)
    (hx : ∀ r, d.site ≠ .enter r) (hc : kernel.code[Site.pc d.site]? = some ins) (f : Fault) :
    eventTmpl Assumptions.all L g t ins.op ≠ .ub f := by
  intro h
  have hev := shape hp hat hc (e := ⟨Site.pc d.site, .ub f⟩) (o := none)
    (by rw [h]; exact ⟨rfl, rfl⟩)
  obtain ⟨s, tm, x, w⟩ := d
  cases s <;> simp [Ev, Site.pc] at hev
  exact hx _ rfl

/-- **The step obligation of every state of the startup other than its exits.** -/
theorem stepAt (hp : Pre Q L m) (d : D) (hx : exit d = none) : (machine Q L g).StepAt d := by
  obtain ⟨s, tm, x, w⟩ := d
  cases s with
  | alloc => exact step_alloc hp tm x w
  | allocWr => exact step_allocWr hp tm x w
  | bar0 => exact step_bar0 tm x w
  | ld0 => exact step_ld0 hp tm x w
  | bar1 => exact step_bar1 hp tm x w
  | relinq => exact step_relinq hp tm x w
  | shfl => exact step_shfl hp tm x w
  | enter r => simp [exit] at hx

/-- **The start**: from the empty state the thread reaches the startup's first state. -/
theorem start (hp : Pre Q L m) :
    ∃ t, Relation.ReflTransGen (Tau kernel Assumptions.all L g) {} t ∧
      (machine Q L g).Good (some (machine Q L g).init) t := by
  obtain ⟨t, ht, ha, hi⟩ := start_atD (g := g) hp
  exact ⟨t, ht, SiteMachine.good_of_atD (C := machine Q L g) ha hi⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Startup

end
