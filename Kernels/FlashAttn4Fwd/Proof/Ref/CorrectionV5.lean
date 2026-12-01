-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Ctl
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

/-! # The correction warps as a V5 site machine: the data sites, `steps`, `entry`, `site_event`

The steps of the loads of the statistics words, the votes, the reciprocals and the polls of the
final part (`Scalar`), of the rescale chunks (`Rescale`), of the final chunks and their staging
stores (`Final`), of the setup and the item loop (`Setup`); the event of every site
(`site_event`), the role's entry (`entry`), the register projections of the states (`atD_*`), and
the assembled obligation `steps`. The control sites are in `CorrectionV5Ctl`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction

/-! ## TmpScalar -/

section
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section
set_option maxRecDepth 8192

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

theorem sc_holds_mem {R : Nat → Option Value} :
    ∀ {l : List (Nat × Value)} {r : Nat} {v : Value}, Holds R l → (r, v) ∈ l → R r = some v
  | [], _, _, _, hm => absurd hm (List.not_mem_nil)
  | (r', v') :: l, r, v, h, hm => by
    rcases List.mem_cons.mp hm with he | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact h.1
    · exact sc_holds_mem h.2 hm

/-- The comparison outcome of the correction code is the value layer's. -/
theorem sc_setpE_eq (cmp : Cmp) (va vb : Value) :
    setpE cmp va vb = PTX.Kernels.FlashAttn4Fwd.Proof.setpE (.ord cmp) false va vb := by
  unfold PTX.Kernels.FlashAttn4Fwd.Proof.setpE
  rfl

/-- `setp.cmp.f32 p, a, 0f…` at the correction code writes the outcome `setpE`. -/
theorem sc_exec_setp {t : TState} (hpc : t.pc ∉ segPcs) {cmp : Cmp} {p a k : Nat} {va : Value}
    (ha : t.regs a = some va) (hk : Assumption.isInfConst (.f32imm k) = false) :
    execLocalA asms L g t (.float { PTX.Kernels.FlashAttn4Fwd.Proof.setpI (.ord cmp) false with
      dsts := [some p], srcs := [.reg a, .f32imm k] }) =
      (setpE cmp va (.bits 32 (BitVec.ofNat 64 k))).map
        fun r => PTX.next (setReg t p (.pred r)) := by
  have hf : Assumption.FloatForm.ofOp (.float { PTX.Kernels.FlashAttn4Fwd.Proof.setpI (.ord cmp)
      false with dsts := [some p], srcs := [.reg a, .f32imm k] }) = some (.setp .f32) := by
    simp only [Assumption.isInfConst] at hk
    simpa [Assumption.FloatForm.ofOp, Assumption.isInfConst] using hk
  rw [local_ideal hpc hf (by simp) rfl, execIdeal_setp (Or.inl rfl) (OpndIs.reg ha) OpndIs.imm,
    sc_setpE_eq]
  unfold PTX.Kernels.FlashAttn4Fwd.Proof.setpE
  cases PTX.Kernels.FlashAttn4Fwd.Proof.idealSetp (.ord cmp) va (.bits 32 (BitVec.ofNat 64 k)) with
  | none => exact execLocal_setp_core (OpndIs.reg ha) OpndIs.imm
  | some r => rfl

/-- Every value of the reciprocal outcome has four bytes. -/
theorem sc_rcpE_four (va : Value) : PTX.Kernels.FlashAttn4Fwd.Proof.Four (rcpE va) := by
  intro v hv
  unfold rcpE at hv
  cases hr : rcpVal va with
  | none => rw [hr] at hv; exact PTX.Kernels.FlashAttn4Fwd.Proof.coreFloat_four rfl [va] v hv
  | some r =>
    rw [hr] at hv
    subst hv
    unfold rcpVal at hr
    obtain ⟨x, -, hr⟩ := PTX.Kernels.FlashAttn4Fwd.Proof.bindRead_ok hr
    split_ifs at hr with h1 h2
    · cases hr
    · cases hr; simp [Value.bytes, FloatFmt.bytes]

/-- `mov.b64 d, {a, b}` of two four-byte words at the correction code. -/
theorem sc_exec_pack {t : TState} (hpc : t.pc ∉ segPcs) {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (h4a : va.bytes = 4)
    (h4b : vb.bytes = 4) :
    execLocalA asms L g t (.move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (joinValue va vb))) := by
  rw [local_core hpc rfl rfl]
  simp [execLocal, Op.rule, MoveInstr.rule, execMove, readValue, readReg, ha, hb, h4a, h4b,
    DType.width, bind, Except.bind, pure, Except.pure]

/-- The reciprocal word has four bytes. -/
theorem sc_recipV_bytes (v : Value) : (recipV v).bytes = 4 := by
  unfold recipV okVal
  split
  · rename_i r hr
    unfold recipE at hr
    simp only [bind, Except.bind] at hr
    split at hr
    · cases hr
    · exact sc_rcpE_four _ r hr
  · rfl

theorem step_fWait0 (d : D) (hs : d.site = (.fWait 0)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_mbarWait_37) Cert.Shard8.code_mbarWait_37 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard8.instr_mbarWait_37] at hf
  obtain ⟨m, q, ok, acq, sc, rfl, rfl⟩ := fires_wait_cont hf
  rw [atD_over hat]
  have h4 := sc_recipV_bytes aw
  cases ok
  · refine lands_run (t' := ?tf) (d' := (⟨.fWait 0, i, tt, aw, a, o⟩ : D)) rfl
      (Step.checkCodeTable_append Cert.Paths8.path_entry_356_ok Cert.Paths8.path_entry_357_ok)
      ?runf ?atdf (by inv_tac hi)
    case runf =>
      simp only [PTX.next, PTX.setReg, Site.pc, Site.sub, Ref.Sites.mbarWait_37, Nat.reduceAdd]
      dsimp only [Cert.Paths8.path_entry_356, Cert.Paths8.path_entry_357, List.cons_append,
          List.nil_append]
      fa_run []
    case atdf =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarWait_37]
  · refine lands_run (t' := ?t2) (d' := (⟨.fld 0 0, i, tt, aw, a, o⟩ : D)) rfl
      (Step.checkCodeTable_append Cert.Paths8.path_entry_356_ok Cert.Paths8.path_entry_358_ok)
      ?run ?atd (by inv_tac hi)
    case run =>
      simp only [PTX.next, PTX.setReg, Site.pc, Site.sub, Ref.Sites.mbarWait_37, Nat.reduceAdd]
      dsimp only [Cert.Paths8.path_entry_356, Cert.Paths8.path_entry_358, List.cons_append,
          List.nil_append]
      fa_run []
      apply execPath_step rfl
      · apply execInstr_unguarded rfl rfl
        exact sc_exec_pack (notSeg (by dsimp only; omega)) (by pcc_read_eval [])
          (by pcc_read_eval []) h4 h4
      rfl
    case atd =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarWait_37, fcPair, rRcp, rFp]

/-- A scalar weak `ld.shared.b32 d, [base + k]`. -/
theorem sc_tmpl_load {t : TState} {a : MemAccess} {base bw d addr k : Nat}
    (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some .shared := by rfl)
    (hb : a.addr.base = .reg base bw := by rfl)
    (hk : a.kind = .load := by rfl) (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl) (hoff : a.addr.off = (k : Int) := by rfl)
    (hd : a.regs = [d] := by rfl) (hw : a.elem.width = 32 := by rfl)
    (hsub : t.sub = 0) (hreg : t.regs base = some (b32 addr)) (ha : addr + k < 2 ^ 32)
    (hal : (addr + k) % 4 = 0) :
    eventTmpl asms L g t (.mem a) =
      .read { loc := ⟨.shared, g / L.block, addr + k⟩, size := 4 } (afterLoad t [d]) := by
  simp only [eventTmpl]
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc, hoff, hd, hw]
  unfold loadTmpl
  rw [effAddr_shared_off hreg ha]
  simp only [bind, Except.bind, List.length_singleton, hsub]
  rw [elemAcc_ok (by decide) (by simpa using hal)]
  simp [Loc.at, Bool.false_eq_true, ↓reduceIte]

theorem sc_stat_lt (hpre : Pre P L mem0) (k : Nat) (hk : k ≤ 844) :
    L.sharedBase + 4 * rowOf L g + k < 2 ^ 32 := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have : rowOf L g < 128 := Nat.mod_lt _ (by decide)
  omega

theorem sc_stat_al (hpre : Pre P L mem0) (k : Nat) (hk : k % 4 = 0) :
    (L.sharedBase + 4 * rowOf L g + k) % 4 = 0 := by
  have hal := hpre.sharedAlignment
  omega

theorem step_ldL0 (hpre : Pre P L mem0) (d : D) (hs : d.site = (.ldL 0)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_load_3) Cert.Shard8.code_load_3 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  have hreg : t.regs rStat = some (b32 (sb L + 4 * rowOf L g)) := by
    have h := hat.2.2.2.2
    simp only [regsOf, setupRegs, List.cons_append, Holds] at h
    exact h.2.2.2.2.2.2.2.2.2.1
  dsimp only [Cert.Shard8.instr_load_3] at hf
  rw [sc_tmpl_load (k := 332) (hsub := hat.2.1) (hreg := hreg)
    (ha := sc_stat_lt hpre 332 (by decide)) (hal := sc_stat_al hpre 332 rfl)] at hf
  obtain ⟨bs, -, rfl, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  cases hb : rebuild 3 bs with
  | error f => exact Step.Post.fault (f := f) (by simp [next, hb]) (by simp [afterLoad, hb])
  | ok v =>
    have hu : afterLoad t [3254] bs =
        { setRegs t [3254] [v] with pc := t.pc + 1, sub := 0, acc := [] } := by
      simp [afterLoad, hb, hat.2.1, hat.2.2.1]
    rw [hu, atD_over hat]
    refine Step.Post.here (d' := (⟨.credit 4, i, tt, v, a, o⟩ : D)) (by simp [next, hb]) ?_
      (by inv_tac hi)
    regs_close [setRegs_single, PTX.next, Site.pc, Site.sub, Ref.Sites.load_3,
      Ref.Sites.mbarArrive_22, rL]

/-! ### The reciprocal of the row sum -/

theorem sc_classify_bytes {v : Value} {x : FVal} (h : classify .f32 v = .ok x) :
    v.bytes = 4 := by
  cases v with
  | nan f =>
    by_cases hf : f = .f32
    · subst hf; rfl
    · simp [classify, hf, throw, throwThe, MonadExceptOf.throw] at h
  | _ =>
    simp only [classify] at h
    split at h
    · split_ifs at h with hb
      exact hb
    · cases h

theorem sc_readEReal_bytes {v : Value} {x : EReal}
    (h : Assumption.readEReal .f32 v = some (.ok x)) : v.bytes = 4 := by
  have hd : ∀ {e : Exec FVal}, Assumption.readEReal.ofDatum e = some (.ok x) →
      ∃ y, e = .ok y := by
    intro e he
    rcases e with e | y
    · simp [Assumption.readEReal.ofDatum] at he
    · exact ⟨y, rfl⟩
  cases v with
  | float f y =>
    by_cases hf : f = .f32
    · subst hf; rfl
    · simp only [Assumption.readEReal, hf, ↓reduceIte] at h
      obtain ⟨y, hy⟩ := hd h
      exact sc_classify_bytes hy
  | _ =>
    simp only [Assumption.readEReal] at h
    obtain ⟨y, hy⟩ := hd h
    exact sc_classify_bytes hy

/-- A comparison that does not fault reads a four-byte first operand. -/
theorem sc_setpE_bytes {cmp : Cmp} {va vb : Value} {r : Bool} (h : setpE cmp va vb = .ok r) :
    va.bytes = 4 := by
  unfold setpE at h
  split at h
  · rename_i e he
    subst h
    unfold idealSetp at he
    obtain ⟨x, hx, -⟩ := PTX.Kernels.FlashAttn4Fwd.Proof.bindRead_ok he
    exact sc_readEReal_bytes hx
  · unfold coreSetp at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i x hx
      exact sc_classify_bytes hx

theorem sc_execLocal_rcp_core {t : TState} {d a : Nat} {va : Value} (ha : t.regs a = some va) :
    execLocal L g t (.float { rcpI with dsts := [some d], srcs := [.reg a] }) =
      (coreFloat rcpI [va]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { rcpI with dsts := [some d], srcs := [.reg a] } =
      FloatInstr.lane rcpI := rfl
  show _ = (PTX.Kernels.FlashAttn4Fwd.Proof.coreFloat rcpI [va]).map _
  cases hxa : classify .f32 va with
  | error e => core_float
  | ok xa =>
  cases hlane : FloatInstr.lane rcpI [xa] with
  | none => core_float
  | some o => cases o <;> core_float

/-- `rcp.approx.ftz.f32 d, a` at the correction code writes the outcome `rcpE`. -/
theorem sc_exec_rcp {t : TState} (hpc : t.pc ∉ segPcs) {d a : Nat} {va : Value}
    (ha : t.regs a = some va) :
    execLocalA asms L g t (.float { rcpI with dsts := [some d], srcs := [.reg a] }) =
      (rcpE va).map fun v => PTX.next (setReg t d v) := by
  rw [local_approx hpc rfl rfl]
  have hr := PTX.V5.Step.readERealOpnd_reg (t := t) (fmt := .f32) ha
  unfold rcpE rcpVal
  simp only [Assumption.execApproxExact, Assumption.readFinite, hr]
  rcases Assumption.readEReal .f32 va with _ | (e | x)
  · simp only [Assumption.bindRead, Option.getD_none]
    exact sc_execLocal_rcp_core ha
  · rfl
  · simp only [Assumption.bindRead]
    by_cases hx : x = ⊤ ∨ x = ⊥
    · simp only [hx, ↓reduceIte, Option.getD_none]
      exact sc_execLocal_rcp_core ha
    · by_cases h0 : x.toReal = 0
      · simp [hx, h0, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.map]
      · simp [hx, h0, pure, Except.pure, Except.map]

/-- **The three steps of the reciprocal**: the outcome `recipE` of the word in `l`, in `r`, or a
dead thread where a step faults. -/
theorem sc_recip {u : TState} {pc p l s r : Nat} {aw : Value}
    (hc : checkCodeTable kernel
      [(pc, ⟨none, .float { PTX.Kernels.FlashAttn4Fwd.Proof.setpI (.ord .ne) false with
          dsts := [some p], srcs := [.reg l, .f32imm 0] }⟩),
        (pc + 1, ⟨none, .int ⟨.selp, .float .f32, false, [some s],
          [.reg l, .f32imm 1065353216, .reg p]⟩⟩),
        (pc + 2, ⟨none, .float { rcpI with dsts := [some r], srcs := [.reg s] }⟩)])
    (hpc : 3700 ≤ pc) (hu : u.pc = pc) (hf : u.fault = none) (hpl : p ≠ l)
    (ha : u.regs l = some aw) :
    (∀ v, recipE aw = .ok v → ∃ ps : Bool, execPath asms L g
      [(pc, ⟨none, .float { PTX.Kernels.FlashAttn4Fwd.Proof.setpI (.ord .ne) false with
          dsts := [some p], srcs := [.reg l, .f32imm 0] }⟩),
        (pc + 1, ⟨none, .int ⟨.selp, .float .f32, false, [some s],
          [.reg l, .f32imm 1065353216, .reg p]⟩⟩),
        (pc + 2, ⟨none, .float { rcpI with dsts := [some r], srcs := [.reg s] }⟩)] u =
      some (PTX.next (setReg (PTX.next (setReg (PTX.next (setReg u p (.pred ps))) s
        (if ps then aw else one32))) r v))) ∧
    (∀ f, recipE aw = .error f →
      Core.Machine.Dead (K := kernel) (A := asms) (L := L) (g := g) u)
    := by
  have hc1 := codeTable_getElem? hc (List.mem_cons_self ..)
  have hc2 := codeTable_getElem? hc (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hc3 := codeTable_getElem? hc
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hex1 := sc_exec_setp (L := L) (g := g) (t := u) (notSeg (by omega)) (cmp := .ne) (p := p)
    (k := 0) ha (by decide)
  cases hps : setpE .ne aw (.bits 32 (BitVec.ofNat 64 0)) with
  | error f =>
    have hd : Core.Machine.Dead (K := kernel) (A := asms) (L := L) (g := g) u :=
      dead_of_error (f := f) (hu ▸ hc1) rfl hf (by rw [hex1, hps]; rfl)
    exact ⟨fun v hv => by simp [recipE, hps, zero32, bind, Except.bind] at hv, fun _ _ => hd⟩
  | ok ps =>
    set u1 := PTX.next (setReg u p (.pred ps))
    have e1 : execInstr asms L g ⟨none, .float { PTX.Kernels.FlashAttn4Fwd.Proof.setpI (.ord .ne)
        false with dsts := [some p], srcs := [.reg l, .f32imm 0] }⟩ u = some u1 :=
      execInstr_unguarded hf rfl (by rw [hex1, hps]; rfl)
    have hb : ps = true → aw.bytes = 4 := fun _ => sc_setpE_bytes hps
    set sv : Value := if ps then aw else one32
    set u2 := PTX.next (setReg u1 s sv)
    have hp1 : u1.regs p = some (.pred ps) := by simp [u1, PTX.next, setReg]
    have ha1 : u1.regs l = some aw := by
      simp [u1, PTX.next, setReg, Function.update_of_ne hpl.symm, ha]
    have hex2 : execLocalA asms L g u1 (.int ⟨.selp, .float .f32, false, [some s],
        [.reg l, .f32imm 1065353216, .reg p]⟩) = .ok u2 := by
      rw [local_core (notSeg (by simp [u1, PTX.next, setReg, hu]; omega)) rfl rfl]
      cases ps
      · simp [execLocal_selp (i := ⟨.selp, .float .f32, false, [some s],
          [.reg l, .f32imm 1065353216, .reg p]⟩) rfl, execMove, DType.width, readReg, hp1,
          readValue, readBits, sv, u2, one32, bind, Except.bind, pure, Except.pure, Value.bytes]
      · simp [execLocal_selp (i := ⟨.selp, .float .f32, false, [some s],
          [.reg l, .f32imm 1065353216, .reg p]⟩) rfl, execMove, DType.width, readReg, hp1,
          readValue, ha1, hb rfl, sv, u2, bind, Except.bind, pure, Except.pure]
    have hf1 : u1.fault = none := by simp [u1, PTX.next, setReg, hf]
    have e2 : execInstr asms L g ⟨none, .int ⟨.selp, .float .f32, false, [some s],
        [.reg l, .f32imm 1065353216, .reg p]⟩⟩ u1 = some u2 := execInstr_unguarded hf1 rfl hex2
    have hf2 : u2.fault = none := by simp [u2, PTX.next, setReg, hf1]
    have hs2 : u2.regs s = some sv := by simp [u2, PTX.next, setReg]
    have hex3 := sc_exec_rcp (L := L) (g := g) (t := u2)
      (notSeg (by simp [u2, u1, PTX.next, setReg, hu]; omega)) (d := r) hs2
    have hre : recipE aw = rcpE sv := by
      simp [recipE, hps, zero32, bind, Except.bind, sv]
    have hpc1 : u1.pc = pc + 1 := by simp [u1, PTX.next, setReg, hu]
    have hpc2 : u2.pc = pc + 2 := by simp [u2, PTX.next, setReg, hpc1]
    refine ⟨fun v hv => ⟨ps, ?_⟩, fun f hfl => ?_⟩
    · rw [hre] at hv
      rw [execPath_cons_some hu e1, execPath_cons_some hpc1 e2,
        execPath_cons_some hpc2 (execInstr_unguarded hf2 rfl (by rw [hex3, hv]; rfl))]
      rfl
    · rw [hre] at hfl
      have hr2 : run kernel asms L g 2 u = some u2 := by
        have := runPath_generic (K := kernel) (A := asms) (L := L) (g := g)
          (path := [(pc, ⟨none, .float { PTX.Kernels.FlashAttn4Fwd.Proof.setpI (.ord .ne) false
            with dsts := [some p], srcs := [.reg l, .f32imm 0] }⟩),
          (pc + 1, ⟨none, .int ⟨.selp, .float .f32, false, [some s],
            [.reg l, .f32imm 1065353216, .reg p]⟩⟩)]) (t := u) (t' := u2)
          (Step.checkCodeTable_cons hc1 (Step.checkCodeTable_cons hc2 Step.checkCodeTable_nil))
          (by rw [execPath_cons_some hu e1, execPath_cons_some hpc1 e2]; rfl)
        exact this
      exact dead_of_run hr2 (dead_of_error (f := f) (hpc2 ▸ hc3) rfl hf2
        (by rw [hex3, hfl]; rfl))

theorem step_credit4 (d : D) (hs : d.site = (.credit 4)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_mbarArrive_22) Cert.Shard8.code_mbarArrive_22
    rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard8.instr_mbarArrive_22] at hf
  obtain rfl := fires_arrive_cont hf
  rw [atD_over hat]
  set u0 := PTX.next (mbarStateDest _ (some 5067)) with hu0
  have hpc0 : u0.pc = 4298 := by
    simp [u0, PTX.next, mbarStateDest_some, Site.pc, Ref.Sites.mbarArrive_22]
  have hf0 : u0.fault = none := by simp [u0, PTX.next, mbarStateDest_some]
  have hr0 : u0.regs 3254 = some aw := by
    simp only [u0, PTX.next, mbarStateDest_some]
    pcc_read_eval [regsOf, setupRegs, itemRegs, innerRegs, rL]
  have hrs := sc_recip (L := L) (g := g) (pc := 4298) (p := 304) (l := 3254) (s := 3255)
    (r := 3256) (aw := aw) Cert.Paths8.path_entry_353_ok (by decide) hpc0 hf0 (by decide) hr0
  cases hx : recipE aw with
  | error f => exact Step.Post.dead (by simp [next, hx]) (hrs.2 f hx)
  | ok v =>
    obtain ⟨ps, hrun⟩ := hrs.1 v hx
    have hrv : recipV aw = v := by simp [recipV, okVal, hx]
    refine lands_run (d' := (⟨.oWait 0, i, tt, aw, rd32 v, o⟩ : D)) (by simp [next, hx])
      Cert.Paths8.path_entry_353_ok hrun ?_ (by inv_tac hi)
    regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarWait_36, hrv, rRcp, rL]

theorem step_fWait1 (d : D) (hs : d.site = (.fWait 1)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_mbarWait_39) Cert.Shard8.code_mbarWait_39 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard8.instr_mbarWait_39] at hf
  obtain ⟨m, q, ok, acq, sc, rfl, rfl⟩ := fires_wait_cont hf
  rw [atD_over hat]
  have h4 := sc_recipV_bytes aw
  cases ok
  · refine lands_run (t' := ?tf) (d' := (⟨.fWait 1, i, tt, aw, a, o⟩ : D)) rfl
      (Step.checkCodeTable_append Cert.Paths8.path_entry_370_ok Cert.Paths8.path_entry_371_ok)
      ?runf ?atdf (by inv_tac hi)
    case runf =>
      simp only [PTX.next, PTX.setReg, Site.pc, Site.sub, Ref.Sites.mbarWait_39, Nat.reduceAdd]
      dsimp only [Cert.Paths8.path_entry_370, Cert.Paths8.path_entry_371, List.cons_append,
          List.nil_append]
      fa_run []
    case atdf =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarWait_39]
  · refine lands_run (t' := ?t2) (d' := (⟨.fld 1 0, i, tt, aw, a, o⟩ : D)) rfl
      (Step.checkCodeTable_append Cert.Paths8.path_entry_370_ok Cert.Paths8.path_entry_372_ok)
      ?run ?atd (by inv_tac hi)
    case run =>
      simp only [PTX.next, PTX.setReg, Site.pc, Site.sub, Ref.Sites.mbarWait_39, Nat.reduceAdd]
      dsimp only [Cert.Paths8.path_entry_370, Cert.Paths8.path_entry_372, List.cons_append,
          List.nil_append]
      fa_run []
      apply execPath_step rfl
      · apply execInstr_unguarded rfl rfl
        exact sc_exec_pack (notSeg (by dsimp only; omega)) (by pcc_read_eval [])
          (by pcc_read_eval []) h4 h4
      rfl
    case atd =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarWait_39, fcPair, rRcp, rFp]

theorem step_ldL1 (hpre : Pre P L mem0) (d : D) (hs : d.site = (.ldL 1)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_load_4) Cert.Shard8.code_load_4 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  have hreg : t.regs rStat = some (b32 (sb L + 4 * rowOf L g)) := by
    have h := hat.2.2.2.2
    simp only [regsOf, setupRegs, List.cons_append, Holds] at h
    exact h.2.2.2.2.2.2.2.2.2.1
  dsimp only [Cert.Shard8.instr_load_4] at hf
  rw [sc_tmpl_load (k := 844) (hsub := hat.2.1) (hreg := hreg)
    (ha := sc_stat_lt hpre 844 (by decide)) (hal := sc_stat_al hpre 844 rfl)] at hf
  obtain ⟨bs, -, rfl, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  cases hb : rebuild 3 bs with
  | error f => exact Step.Post.fault (f := f) (by simp [next, hb]) (by simp [afterLoad, hb])
  | ok v =>
    have hu : afterLoad t [3577] bs =
        { setRegs t [3577] [v] with pc := t.pc + 1, sub := 0, acc := [] } := by
      simp [afterLoad, hb, hat.2.1, hat.2.2.1]
    rw [hu, atD_over hat]
    refine Step.Post.here (d' := (⟨.credit 5, i, tt, v, a, o⟩ : D)) (by simp [next, hb]) ?_
      (by inv_tac hi)
    regs_close [setRegs_single, PTX.next, Site.pc, Site.sub, Ref.Sites.load_4,
      Ref.Sites.mbarArrive_25, rL]

theorem step_credit5 (d : D) (hs : d.site = (.credit 5)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard8.instr_mbarArrive_25) Cert.Shard8.code_mbarArrive_25
    rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard8.instr_mbarArrive_25] at hf
  obtain rfl := fires_arrive_cont hf
  rw [atD_over hat]
  set u0 := PTX.next (mbarStateDest _ (some 5198)) with hu0
  have hpc0 : u0.pc = 4594 := by
    simp [u0, PTX.next, mbarStateDest_some, Site.pc, Ref.Sites.mbarArrive_25]
  have hf0 : u0.fault = none := by simp [u0, PTX.next, mbarStateDest_some]
  have hr0 : u0.regs 3577 = some aw := by
    simp only [u0, PTX.next, mbarStateDest_some]
    pcc_read_eval [regsOf, setupRegs, itemRegs, innerRegs, rL]
  have hrs := sc_recip (L := L) (g := g) (pc := 4594) (p := 305) (l := 3577) (s := 3578)
    (r := 3579) (aw := aw) Cert.Paths8.path_entry_367_ok (by decide) hpc0 hf0 (by decide) hr0
  cases hx : recipE aw with
  | error f => exact Step.Post.dead (by simp [next, hx]) (hrs.2 f hx)
  | ok v =>
    obtain ⟨ps, hrun⟩ := hrs.1 v hx
    have hrv : recipV aw = v := by simp [recipV, okVal, hx]
    refine lands_run (d' := (⟨.oWait 1, i, tt, aw, rd32 v, o⟩ : D)) (by simp [next, hx])
      Cert.Paths8.path_entry_367_ok hrun ?_ (by inv_tac hi)
    regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.mbarWait_38, hrv, rRcp, rL]

theorem step_ldA0 (hpre : Pre P L mem0) (d : D) (hs : d.site = (.ldA 0)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_load_1) Cert.Shard7.code_load_1 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  have hreg : t.regs rStat = some (b32 (sb L + 4 * rowOf L g)) := by
    have h := hat.2.2.2.2
    simp only [regsOf, setupRegs, List.cons_append, Holds] at h
    exact h.2.2.2.2.2.2.2.2.2.1
  dsimp only [Cert.Shard7.instr_load_1] at hf
  rw [sc_tmpl_load (k := 332) (hsub := hat.2.1) (hreg := hreg)
    (ha := sc_stat_lt hpre 332 (by decide)) (hal := sc_stat_al hpre 332 rfl)] at hf
  obtain ⟨bs, -, rfl, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  cases hb : rebuild 3 bs with
  | error f => exact Step.Post.fault (f := f) (by simp [next, hb]) (by simp [afterLoad, hb])
  | ok v =>
    have hu : afterLoad t [663] bs =
        { setRegs t [663] [v] with pc := t.pc + 1, sub := 0, acc := [] } := by
      simp [afterLoad, hb, hat.2.1, hat.2.2.1]
    rw [hu, atD_over hat]
    set u0 : TState := { setRegs _ [663] [v] with pc := _ + 1, sub := 0, acc := [] } with hu0
    have hpc0 : u0.pc = 3854 := by simp [u0, Site.pc, Ref.Sites.load_1]
    have hf0 : u0.fault = none := by simp [u0, setRegs_single, setReg]
    have hr0 : u0.regs 663 = some v := by
      simp only [u0, setRegs_single, setReg]
      pcc_read_eval [regsOf, setupRegs, itemRegs, innerRegs, tripRegs]
    have hex := sc_exec_setp (L := L) (g := g) (t := u0) (notSeg (by omega)) (cmp := .lt)
      (p := 299) (k := 1065353216) hr0 (by decide)
    have hc1 := codeTable_getElem? Cert.Paths7.path_entry_329_ok (List.mem_cons_self ..)
    cases hl : ltOneE v with
    | error f =>
      refine Step.Post.dead (by simp [next, hb, hl]) ?_
      exact dead_of_error (f := f) (hpc0 ▸ hc1) rfl hf0 (by
        refine hex.trans ?_
        rw [show setpE .lt v (.bits 32 (BitVec.ofNat 64 1065353216)) = ltOneE v from rfl, hl]
        rfl)
    | ok b =>
      refine lands_run (t' := ?t2) (d' := (⟨.vote 0, i, tt, v, rd32 v, o⟩ : D))
        (by simp [next, hb, hl])
        Cert.Paths7.path_entry_329_ok ?run ?atd (by inv_tac hi)
      case run =>
        refine execPath_step hpc0 (execInstr_unguarded hf0 rfl (hex.trans ?_)) rfl
        rw [show setpE .lt v (.bits 32 (BitVec.ofNat 64 1065353216)) = ltOneE v from rfl, hl]
        rfl
      case atd =>
        have hb' : ltOne v = b := by simp [ltOne, hl]
        regs_close [u0, setRegs_single, PTX.next, Site.pc, Site.sub, Ref.Sites.load_1,
          Ref.Sites.vote_0, rAl, rLt, hb']

theorem step_vote0 (hpre : Pre P L mem0) (d : D) (hs : d.site = (.vote 0)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_vote_0) Cert.Shard7.code_vote_0 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  have hreg : t.regs (rLt 0) = some (.pred (ltOne aw)) :=
    sc_holds_mem hat.2.2.2.2 (by simp [regsOf, innerRegs])
  obtain ⟨ballot, rfl, hu⟩ := site_vote (mv := BitVec.ofInt 64 (-1) |> truncBits 32)
    Cert.Shard7.code_vote_0 Cert.Shard7.code_vote_0 (by rfl) (by decide)
    (by rw [hpre.block]) hreg hf
  obtain rfl := Option.some.inj hu
  rw [atD_over hat]
  by_cases hz : ballot = 0
  · subst hz
    refine lands_run (t' := ?t2) (d' := (⟨.oFree 0 false, i, tt, aw, a, o⟩ : D))
      (by simp [next]) (Step.checkCodeTable_append Cert.Paths7.path_entry_330_ok
        Cert.Paths7.path_entry_339_ok) ?run ?atd (by inv_tac hi)
    case run =>
      simp only [PTX.next, PTX.setReg, Site.pc, Site.sub, Ref.Sites.vote_0, Nat.reduceAdd]
      dsimp only [Cert.Paths7.path_entry_330, Cert.Paths7.path_entry_339, List.cons_append,
          List.nil_append]
      fa_run []
    case atd =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.vote_0, rOneT]
  · have hz' : ballot.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
    refine lands_run (t' := ?t3) (d' := (⟨.rld 0 0, i, tt, aw, a, o⟩ : D))
      (by simp only [next]; rw [ite_eq_right_iff.mpr (fun h => absurd h hz)])
      Cert.Paths7.path_entry_330_ok ?run2 ?atd2 (by inv_tac hi)
    case run2 =>
      simp only [PTX.next, PTX.setReg, Site.pc, Site.sub, Ref.Sites.vote_0, Nat.reduceAdd]
      dsimp only [Cert.Paths7.path_entry_330]
      fa_run []
    case atd2 =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.vote_0, Ref.Sites.tmemLoad, rAl]

theorem step_ldA1 (hpre : Pre P L mem0) (d : D) (hs : d.site = (.ldA 1)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_load_2) Cert.Shard7.code_load_2 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  have hreg : t.regs rStat = some (b32 (sb L + 4 * rowOf L g)) := by
    have h := hat.2.2.2.2
    simp only [regsOf, setupRegs, List.cons_append, Holds] at h
    exact h.2.2.2.2.2.2.2.2.2.1
  dsimp only [Cert.Shard7.instr_load_2] at hf
  rw [sc_tmpl_load (k := 844) (hsub := hat.2.1) (hreg := hreg)
    (ha := sc_stat_lt hpre 844 (by decide)) (hal := sc_stat_al hpre 844 rfl)] at hf
  obtain ⟨bs, -, rfl, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  cases hb : rebuild 3 bs with
  | error f => exact Step.Post.fault (f := f) (by simp [next, hb]) (by simp [afterLoad, hb])
  | ok v =>
    have hu : afterLoad t [664] bs =
        { setRegs t [664] [v] with pc := t.pc + 1, sub := 0, acc := [] } := by
      simp [afterLoad, hb, hat.2.1, hat.2.2.1]
    rw [hu, atD_over hat]
    set u0 : TState := { setRegs _ [664] [v] with pc := _ + 1, sub := 0, acc := [] } with hu0
    have hpc0 : u0.pc = 4073 := by simp [u0, Site.pc, Ref.Sites.load_2]
    have hf0 : u0.fault = none := by simp [u0, setRegs_single, setReg]
    have hr0 : u0.regs 664 = some v := by
      simp only [u0, setRegs_single, setReg]
      pcc_read_eval [regsOf, setupRegs, itemRegs, innerRegs, tripRegs]
    have hex := sc_exec_setp (L := L) (g := g) (t := u0) (notSeg (by omega)) (cmp := .lt)
      (p := 301) (k := 1065353216) hr0 (by decide)
    have hc1 := codeTable_getElem? Cert.Paths7.path_entry_340_ok (List.mem_cons_self ..)
    cases hl : ltOneE v with
    | error f =>
      refine Step.Post.dead (by simp [next, hb, hl]) ?_
      exact dead_of_error (f := f) (hpc0 ▸ hc1) rfl hf0 (by
        refine hex.trans ?_
        rw [show setpE .lt v (.bits 32 (BitVec.ofNat 64 1065353216)) = ltOneE v from rfl, hl]
        rfl)
    | ok b =>
      refine lands_run (t' := ?t2) (d' := (⟨.vote 1, i, tt, v, rd32 v, o⟩ : D))
        (by simp [next, hb, hl])
        Cert.Paths7.path_entry_340_ok ?run ?atd (by inv_tac hi)
      case run =>
        refine execPath_step hpc0 (execInstr_unguarded hf0 rfl (hex.trans ?_)) rfl
        rw [show setpE .lt v (.bits 32 (BitVec.ofNat 64 1065353216)) = ltOneE v from rfl, hl]
        rfl
      case atd =>
        have hb' : ltOne v = b := by simp [ltOne, hl]
        regs_close [u0, setRegs_single, PTX.next, Site.pc, Site.sub, Ref.Sites.load_2,
          Ref.Sites.vote_1, rAl, rLt, hb']

theorem step_vote1 (hpre : Pre P L mem0) (d : D) (hs : d.site = (.vote 1)) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_vote_1) Cert.Shard7.code_vote_1 rfl
      (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  have hreg : t.regs (rLt 1) = some (.pred (ltOne aw)) :=
    sc_holds_mem hat.2.2.2.2 (by simp [regsOf, innerRegs])
  obtain ⟨ballot, rfl, hu⟩ := site_vote (mv := BitVec.ofInt 64 (-1) |> truncBits 32)
    Cert.Shard7.code_vote_1 Cert.Shard7.code_vote_1 (by rfl) (by decide)
    (by rw [hpre.block]) hreg hf
  obtain rfl := Option.some.inj hu
  rw [atD_over hat]
  by_cases hz : ballot = 0
  · subst hz
    refine lands_run (t' := ?t2) (d' := (⟨.oFree 1 false, i, tt, aw, a, o⟩ : D))
      (by simp [next]) (Step.checkCodeTable_append Cert.Paths7.path_entry_341_ok
        Cert.Paths8.path_entry_350_ok) ?run ?atd (by inv_tac hi)
    case run =>
      simp only [PTX.next, PTX.setReg, Site.pc, Site.sub, Ref.Sites.vote_1, Nat.reduceAdd]
      dsimp only [Cert.Paths7.path_entry_341, Cert.Paths8.path_entry_350, List.cons_append,
          List.nil_append]
      fa_run []
    case atd =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.vote_1, rOneT]
  · have hz' : ballot.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
    refine lands_run (t' := ?t3) (d' := (⟨.rld 1 0, i, tt, aw, a, o⟩ : D))
      (by simp only [next]; rw [ite_eq_right_iff.mpr (fun h => absurd h hz)])
      Cert.Paths7.path_entry_341_ok ?run2 ?atd2 (by inv_tac hi)
    case run2 =>
      simp only [PTX.next, PTX.setReg, Site.pc, Site.sub, Ref.Sites.vote_1, Nat.reduceAdd]
      dsimp only [Cert.Paths7.path_entry_341]
      fa_run []
    case atd2 =>
      regs_close [PTX.next, Site.pc, Site.sub, Ref.Sites.vote_1, Ref.Sites.tmemLoad, rAl]

end

end

/-! ## TmpSetup -/

section
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

theorem setup_items_pos (hpre : Pre P L mem0) : 0 < items L g ↔ clusterOf L g < totOf L := by
  have hG : 0 < nClusters L := by
    simp only [nClusters, hpre.grid, hpre.cluster]; have := hpre.clustersPos; omega
  simp only [items, StaticSchedule.count, Nat.div_pos_iff]
  omega

theorem setup_tot (hpre : Pre P L mem0) : totOf L = P.items := by
  have h1 := hpre.scheduleRange
  have h2 := hpre.clustersPos
  simp only [totOf, hpre.paramItems, Option.getD_some, BitVec.toNat_ofNat]
  omega

/-- A word below `2 ^ 31` read signed. -/
theorem setup_signed {n : Nat} (h : n < 2 ^ 31) :
    toSigned 32 (truncBits 32 (BitVec.ofNat 64 n)) = n := by
  rw [PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega),
    PTX.V5.Arith.toSigned_ofNat_of_lt (by decide) (by omega)]

/-! ### Bit arithmetic of the setup -/

/-- `and` with a run of `b` ones above bit `a`: the field `b` bits wide at bit `a`. -/
theorem setup_land_shift (x a b : Nat) :
    x &&& (2 ^ a * (2 ^ b - 1)) = x / 2 ^ a % 2 ^ b * 2 ^ a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 2 ^ a * (2 ^ b - 1) = (2 ^ b - 1) <<< a by
      rw [Nat.shiftLeft_eq, Nat.mul_comm],
    show x / 2 ^ a % 2 ^ b * 2 ^ a = (x / 2 ^ a % 2 ^ b) <<< a by rw [Nat.shiftLeft_eq],
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  by_cases h : a ≤ i
  · have e : a + (i - a) = i := by omega
    simp [h, e, Bool.and_comm]
  · simp [h]

theorem setup_and3968 (x : Nat) : x &&& 3968 = x / 128 % 32 * 128 :=
  setup_land_shift x 7 5

theorem setup_and112 (x : Nat) : x &&& 112 = x / 16 % 8 * 16 :=
  setup_land_shift x 4 3

theorem setup_and4 (x : Nat) : x &&& 4 = x / 4 % 2 * 4 := setup_land_shift x 2 1
theorem setup_and2 (x : Nat) : x &&& 2 = x / 2 % 2 * 2 := setup_land_shift x 1 1
theorem setup_and1 (x : Nat) : x &&& 1 = x % 2 := Nat.and_one_is_mod x

theorem setup_andNeg128 (x : Nat) : x &&& 4294967168 = x / 128 % 33554432 * 128 :=
  setup_land_shift x 7 25

/-- `or` of a multiple of `2^k` and a value below `2^k` is their sum. -/
theorem setup_lor_eq_add {x y : Nat} (k : Nat) (hx : x % 2 ^ k = 0) (hy : y < 2 ^ k) :
    x ||| y = x + y := by
  have e : x = 2 ^ k * (x / 2 ^ k) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)).symm
  rw [e, ← Nat.two_pow_add_eq_or_of_lt hy]

/-- `xor` of a multiple of `2^k` and a value below `2^k` is their sum. -/
theorem setup_xor_eq_add {x y : Nat} (k : Nat) (hx : x % 2 ^ k = 0) (hy : y < 2 ^ k) :
    x ^^^ y = x + y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, ← setup_lor_eq_add k hx hy, Nat.testBit_or]
  by_cases hi : i < k
  · have h := Nat.testBit_mod_two_pow x k i
    rw [hx, Nat.zero_testBit] at h
    simp only [hi, decide_true, Bool.true_and] at h
    rw [← h]; simp
  · have h := Nat.testBit_lt_two_pow (show y < 2 ^ i from
      Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h]; simp

theorem setup_lor12 {x y : Nat} (hx : x % 4096 = 0) (hy : y < 4096) : x ||| y = x + y :=
  setup_lor_eq_add 12 hx hy

theorem setup_lor21 {x y : Nat} (hx : x % 2097152 = 0) (hy : y < 2097152) : x ||| y = x + y :=
  setup_lor_eq_add 21 hx hy

theorem setup_xor128 {x y : Nat} (hx : x % 128 = 0) (hy : y < 128) : y ^^^ x = x + y := by
  rw [Nat.xor_comm]; exact setup_xor_eq_add 7 hx hy

/-- The swizzle's chunk bits of a staging row address. -/
theorem setup_xor1 (x : Nat) : x % 2 ^^^ 1 = (x + 1) % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega

theorem setup_div128 (sb h l c : Nat) (hal : sb % 1024 = 0) (hc : c % 128 = 0) :
    (sb + (h * 4096 + l * 128) + c) / 8 / 16 % 8 = (l + c / 128) % 8 := by
  rw [Nat.div_div_eq_div_mul]; omega

/-- The numbers of a word fact: unfold the bit operations into arithmetic. -/
macro "setup_nat" : tactic => `(tactic| (
  repeat (first
    | (simp (disch := omega) only [Nat.mod_eq_of_lt, setup_and3968, setup_and112,
        setup_andNeg128, setup_and4, setup_and2, setup_and1, setup_lor12, setup_lor21,
        setup_xor128, setup_xor1]; done)
    | simp (disch := omega) only [Nat.mod_eq_of_lt, setup_and3968, setup_and112,
        setup_andNeg128, setup_and4, setup_and2, setup_and1, setup_lor12, setup_lor21,
        setup_xor128, setup_xor1])))

/-- Normalize a word fact of the setup to an equation of numbers. -/
macro "setup_norm" hpre:term : tactic => `(tactic| (
  (try dsimp only [PTX.DType.kind?, Option.getD, PTX.DType.width])
  simp only [Option.some.injEq, Value.bits.injEq, b32, true_and]
  all_goals (
    apply BitVec.eq_of_toNat_eq
    have hblk := ($hpre).block
    have hsb' := ($hpre).sharedRange
    have hal' := ($hpre).sharedAlignment
    unfold sharedBytes at hsb'
    simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_and, BitVec.toNat_or,
      BitVec.toNat_xor, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
      BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Int.reducePow, Int.reduceMod, Int.reduceToNat, Nat.reducePow,
      Nat.reduceMod, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte, hblk, kOf, tidOf, rowOf, lnOf,
      warpOf, sb, neg32, tmem, Nat.cast_ofNat, BitVec.toNat_zero, Nat.zero_div,
      decide_eq_true_eq, Int.ofNat_eq_natCast, BitVec.toNat_neg]
    all_goals setup_nat
    all_goals (try split_ifs)
    all_goals (try simp only [Int.reduceMod, Int.reduceToNat, Int.reduceNeg, Nat.reduceMod,
      Nat.cast_ofNat, Int.natCast_inj] at *)
    all_goals (try setup_nat)
    all_goals (try (unfold stage; simp only [sb, kOf, tidOf, lnOf, hblk, Nat.xor_zero]))
    all_goals (try rw [Nat.mod_eq_of_lt (b := 18446744073709551616) (by omega)])
    all_goals (try rw [setup_div128 _ _ _ _ hal' (by decide)])
    all_goals (try omega))))

/-! ### The setup's temporaries

The registers the setup computes and reads only within it, named by their operands: the row's
warp index (`shr.u32 %r624, %r619, 5`), the no-item test (`setp.ge.s32 %p291`), the quotient
`sk / 128` (`%r2721`), the rounding test (`and.pred %p294`) and its word (`selp %r2723`), the lane
field `k << 21` (`%r2725`) and the swizzle's steps (`selp %r2727`, `%r2729`, `%r2731`). -/

abbrev setup_rKw : Nat := 624
abbrev setup_rNone : Nat := 291
abbrev setup_rQ : Nat := 2721
abbrev setup_rRound : Nat := 294
abbrev setup_rRnd : Nat := 2723
abbrev setup_rKs : Nat := 2725
abbrev setup_rSel2 : Nat := 2727
abbrev setup_rSel1 : Nat := 2729
abbrev setup_rSel0 : Nat := 2731

/-- Each name is the operand of its instruction. -/
theorem setup_regs_ok : regAt 3768 0 = setup_rKw ∧ regAt 3783 0 = setup_rNone ∧
    regAt 3788 0 = setup_rQ ∧ regAt 3792 0 = setup_rRound ∧ regAt 3793 0 = setup_rRnd ∧
    regAt 3797 0 = setup_rKs ∧ regAt 3801 0 = setup_rSel2 ∧ regAt 3804 0 = setup_rSel1 ∧
    regAt 3807 0 = setup_rSel0 := by
  decide +kernel

/-- The same concrete state, as the overlay of its facts at `pc`. -/
theorem setup_at_over {t : TState} {pc : Nat} {F : List (Nat × Value)} (h : At t pc F) :
    t = ⟨pc, toRegsOver F t.regs, t.cf, 0, [], none⟩ := by
  obtain ⟨hpc, hs, ha, hf, hr⟩ := h
  rw [toRegsOver_eq_of_holds hr]
  obtain ⟨pc', regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hs ha hf
  subst hpc hs ha hf
  rfl

/-- The registers after stage 1's first O-free arrival (`S` is `sk`, `W` the item register,
`T` the item count). -/
@[expose] def setup_F0 (L : Launch) (g S W T : Nat) : List (Nat × Value) :=
  [(rSb, b32 (sb L)), (rB240, b32 (sb L + 240)), (rSk, b32 S), (rB256, b32 (sb L + 256)),
   (rB192, b32 (sb L + 192)), (rB272, b32 (sb L + 272)), (rTot, b32 T), (rWork, b32 W),
   (rK, b32 (kOf L g)), (rTid, b32 (tidOf L g)), (rRow, b32 (rowOf L g)),
   (rLead144, leadPtr L g 144), (rPh1, b32 1), (rLead152, leadPtr L g 152)]

/-- The registers the setup carries from the item-count branch on. -/
@[expose] def setup_Fc (L : Launch) (g S W T : Nat) : List (Nat × Value) :=
  [(rSb, b32 (sb L)), (rB240, b32 (sb L + 240)), (rSk, b32 S), (rB256, b32 (sb L + 256)),
   (rB192, b32 (sb L + 192)), (rB272, b32 (sb L + 272)), (rTot, b32 T), (rWork, b32 W),
   (rTid, b32 (tidOf L g)), (rRow, b32 (rowOf L g)),
   (rLead144, leadPtr L g 144), (rPh1, b32 1), (rLead152, leadPtr L g 152),
   (rBar0, b32 (kOf L g + 3)), (rBar1, b32 (kOf L g + 7)), (setup_rKw, b32 (kOf L g)),
   (rStg 0 0, b32 (stage L g 0 0)), (rStg 1 0, b32 (stage L g 1 0)),
   (rB280, b32 (sb L + 280))]

/-- The registers at the item-count branch. -/
@[expose] def setup_F1 (L : Launch) (g S W T : Nat) : List (Nat × Value) :=
  setup_Fc L g S W T ++ [(setup_rNone, .pred (decide (T ≤ W)))]

/-- The registers after the trip count's division. -/
@[expose] def setup_F2 (L : Launch) (g S W T : Nat) : List (Nat × Value) :=
  setup_Fc L g S W T ++ [(setup_rQ, b32 (S / 128)), (setup_rRound, .pred false)]

private theorem setup_segA (hpre : Pre P L mem0) {S W T : Nat} (hW : W < 2 ^ 31)
    (hT : T < 2 ^ 31) {t : TState} (h : At t 3766 (setup_F0 L g S W T)) :
    ∃ t', execPath asms L g (Cert.Paths7.path_entry_323.take 18) t = some t' ∧
      At t' 3784 (setup_F1 L g S W T) := by
  rw [setup_at_over h]
  have hT' := setup_signed hT
  have hW' := setup_signed hW
  apply Exists.intro
  constructor
  · simp only [setup_F0]
    dsimp only [Cert.Paths7.path_entry_323, List.take]
    fa_run [hT', hW']
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [setup_F1, setup_Fc, List.cons_append, List.nil_append]
    and_intros
    all_goals first | trivial | pcc_read_eval [sb, Function.update_apply, hT', hW']
    all_goals setup_norm hpre

/-- The sign correction of the trip count's signed division of a non-negative `sk`. -/
theorem setup_ceil_inner {S : Nat} (hS : S < 2 ^ 31) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 S) +
      truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 25)).toNat then 0
        else truncBits 32 (BitVec.ofInt 64 (↑S / 2 ^ min (truncBits 32 (BitVec.ofInt 64 31)).toNat
          32)) >>> (truncBits 32 (BitVec.ofInt 64 25)).toNat)) = BitVec.ofNat 64 S := by
  have h25 : (truncBits 32 (BitVec.ofInt 64 25)).toNat = 25 := by decide
  have h31 : (truncBits 32 (BitVec.ofInt 64 31)).toNat = 31 := by decide
  have h0 : (S : Int) / 2 ^ min 31 32 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by simp; omega)
  rw [h25, h31, h0]
  apply BitVec.eq_of_toNat_eq
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, BitVec.toNat_ushiftRight, Nat.reduceLeDiff, ↓reduceIte]
  simp
  omega

/-- The trip count's signed division of a non-negative `sk` by `128`. -/
theorem setup_sdiv {S : Nat} (hS : S < 2 ^ 31) :
    truncBits 32 (BitVec.ofInt 64 (toSigned 32 (BitVec.ofNat 64 S) /
      2 ^ min (truncBits 32 (BitVec.ofInt 64 7)).toNat 32)) = BitVec.ofNat 64 (S / 128) := by
  have h7 : (truncBits 32 (BitVec.ofInt 64 7)).toNat = 7 := by decide
  rw [h7, PTX.V5.Arith.toSigned_ofNat_of_lt (by decide) (by omega)]
  have e : ((S : Int) / 2 ^ min 7 32) = ((S / 128 : Nat) : Int) := by
    rw [show min 7 32 = 7 from rfl]; omega
  rw [e, PTX.V5.Arith.truncBits_ofInt (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- The rounding predicate of the trip count: `sk` is a multiple of `128`. -/
theorem setup_round_pred {S : Nat} (hS : S < 2 ^ 31) (h128 : S % 128 = 0) :
    (decide (toSigned 32 (truncBits 32 (BitVec.ofInt 64 (-1))) < ↑S) &&
      decide (((truncBits 32 (BitVec.ofNat 64 S)).toNat : Int) ≠
        ((truncBits 32 (BitVec.ofNat 64 S &&& truncBits 32 (BitVec.ofInt 64 (-128)))).toNat :
          Int))) = false := by
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_and, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, Nat.reducePow, Int.reduceNeg]
  simp only [Nat.cast_ofNat, Int.reduceMod, Int.reduceToNat, Nat.reduceMod]
  simp (disch := omega) only [Nat.mod_eq_of_lt, setup_andNeg128]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not]
  right
  omega

private theorem setup_segB {S W T : Nat} (hlt : W < T)
    (hS : S < 2 ^ 31) (hS128 : S % 128 = 0) {t : TState} (h : At t 3784 (setup_F1 L g S W T)) :
    ∃ t', execPath asms L g
      ((3784, ⟨some (291, false), .bra 4892 false⟩) :: Cert.Paths7.path_entry_324.take 8) t =
        some t' ∧ At t' 3793 (setup_F2 L g S W T) := by
  rw [setup_at_over h]
  have hS' := setup_signed hS
  have hci := setup_ceil_inner hS
  have hsd := setup_sdiv hS
  have hrp := setup_round_pred hS hS128
  apply Exists.intro
  constructor
  · simp only [setup_F1, setup_Fc, List.cons_append, List.nil_append]
    dsimp only [Cert.Paths7.path_entry_324, List.take]
    apply execPath_step rfl
    · apply execInstr_guarded_skip_mk
      pcc_read_eval []
      simp only [Option.some.injEq, Value.pred.injEq, decide_eq_false_iff_not]
      omega
    fa_run [hS']
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [setup_F2, setup_Fc, List.cons_append, List.nil_append]
    and_intros
    all_goals first | trivial | pcc_read_eval [sb, Function.update_apply, hS', hci,
      hsd, hrp]

/-- `selp.b32 d, a, b, p` of two immediates. -/
theorem setup_selp {t : TState} {d p : Nat} {a b : Int} {c : Bool} (hpc : t.pc ∉ segPcs)
    (hp : t.regs p = some (.pred c)) :
    execLocalA asms L g t
        (.int ⟨.selp, .int .b 32, false, [some d], [.imm a, .imm b, .reg p]⟩) =
      .ok (PTX.next (setReg t d
        (.bits 32 (truncBits 32 (BitVec.ofInt 64 (if c then a else b)))))) := by
  rw [local_core hpc rfl rfl, execLocal_selp_of hp rfl rfl rfl rfl]
  cases c <;> rfl

/-- `pcc_read_eval` without its closing `decide`. -/
macro "setup_read" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
    PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
    PTX.V5.Cert.ite_bits, PTX.V5.Cert.ite_pred, Bool.bne_false, Bool.bne_true,
    PTX.V5.Tactics.reduceInsReg, PTX.V5.Cert.toRegsOver_insReg_apply,
    PTX.V5.Cert.toRegs_insReg_apply,
    PTX.next, PTX.skip, PTX.setReg, PTX.V5.Cert.update_toRegs, PTX.V5.Cert.update_toRegsOver,
    Nat.reduceBEq, Bool.false_eq_true, Bool.not_true, Bool.not_false,
    beq_self_eq_true, ↓reduceIte, $ts,*]
  (try with_reducible rfl)))

/-- A selection of immediates in a run, then the local steps after it. -/
macro "setup_sel" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  (try dsimp only [PTX.DType.kind?, Option.getD])
  apply execPath_step rfl
  · apply execInstr_unguarded rfl rfl
    rewrite [setup_selp (notSeg (by first | omega | (dsimp only; omega)))
      (by pcc_read_eval [$ts,*])]
    simp only [PTX.setReg, PTX.V5.Cert.setReg_mk_toRegsOver, PTX.V5.Cert.next_mk,
      PTX.V5.Cert.update_toRegsOver, Bool.false_eq_true, ↓reduceIte,
      PTX.V5.Tactics.reduceInsReg, PTX.V5.Cert.toRegsOver_insReg, Nat.reduceAdd]
    try rfl
  fa_run [$ts,*]))


/-- The registers after the selections of the swizzle. -/
@[expose] def setup_F3 (L : Launch) (g S W T : Nat) : List (Nat × Value) :=
  setup_Fc L g S W T ++ [(setup_rQ, b32 (S / 128)), (setup_rRnd, b32 0),
    (rStat, b32 (sb L + 4 * rowOf L g)), (rB248, b32 (sb L + 248)),
    (setup_rKs, b32 (2097152 * kOf L g)), (rTm 1 0, b32 (tmem L g 384)),
    (setup_rSel2, b32 (if tidOf L g / 4 % 2 = 0 then 64 else 4294967232)),
    (setup_rSel1, b32 (if tidOf L g / 2 % 2 = 0 then 32 else 4294967264)),
    (setup_rSel0, b32 (if tidOf L g % 2 = 1 then 4294967280 else 16))]

private theorem setup_segC (hpre : Pre P L mem0) {S W T : Nat} {t : TState}
    (h : At t 3793 (setup_F2 L g S W T)) :
    ∃ t', execPath asms L g ((Cert.Paths7.path_entry_324.drop 8).take 15) t = some t' ∧
      At t' 3808 (setup_F3 L g S W T) := by
  rw [setup_at_over h]
  apply Exists.intro
  constructor
  · simp only [setup_F2, setup_Fc, List.cons_append, List.nil_append]
    dsimp only [Cert.Paths7.path_entry_324, List.take, List.drop]
    setup_sel []
    setup_sel []
    setup_sel []
    setup_sel []
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    dsimp only [PTX.DType.kind?, Option.getD]
    simp only [setup_F3, setup_Fc, List.cons_append, List.nil_append]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32]
    all_goals setup_norm hpre

/-- The selections of the swizzle. -/
@[expose] def setup_Fsel (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(setup_rSel2, b32 (if tidOf L g / 4 % 2 = 0 then 64 else 4294967232)),
   (setup_rSel1, b32 (if tidOf L g / 2 % 2 = 0 then 32 else 4294967264)),
   (setup_rSel0, b32 (if tidOf L g % 2 = 1 then 4294967280 else 16))]

/-- The Tensor Memory addresses of the chunks but stage 1's first. -/
@[expose] def setup_Ftm (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(rTm 0 0, b32 (tmem L g 256)), (rTm 0 1, b32 (tmem L g 272)), (rTm 0 2, b32 (tmem L g 288)),
   (rTm 0 3, b32 (tmem L g 304)), (rTm 0 4, b32 (tmem L g 320)), (rTm 0 5, b32 (tmem L g 336)),
   (rTm 0 6, b32 (tmem L g 352)), (rTm 0 7, b32 (tmem L g 368)),
   (rTm 1 1, b32 (tmem L g 400)), (rTm 1 2, b32 (tmem L g 416)), (rTm 1 3, b32 (tmem L g 432)),
   (rTm 1 4, b32 (tmem L g 448)), (rTm 1 5, b32 (tmem L g 464)), (rTm 1 6, b32 (tmem L g 480)),
   (rTm 1 7, b32 (tmem L g 496))]

/-- The staging addresses of stage `st` but its first. -/
@[expose] def setup_Fst (L : Launch) (g : Nat) (st : Fin 2) : List (Nat × Value) :=
  [(rStg st 1, b32 (stage L g st 1)), (rStg st 2, b32 (stage L g st 2)),
   (rStg st 3, b32 (stage L g st 3)), (rStg st 4, b32 (stage L g st 4)),
   (rStg st 5, b32 (stage L g st 5)), (rStg st 6, b32 (stage L g st 6)),
   (rStg st 7, b32 (stage L g st 7))]

/-- The registers the setup keeps from the selections on. -/
@[expose] def setup_Fb (L : Launch) (g S : Nat) : List (Nat × Value) :=
  [(setup_rQ, b32 (S / 128)), (setup_rRnd, b32 0), (rStat, b32 (sb L + 4 * rowOf L g)),
   (rB248, b32 (sb L + 248)), (rTm 1 0, b32 (tmem L g 384))]

private theorem setup_segD1 (hpre : Pre P L mem0) {S W T : Nat} {t : TState}
    (h : At t 3808 (setup_F3 L g S W T)) :
    ∃ t', execPath asms L g ((Cert.Paths7.path_entry_324.drop 23).take 15) t = some t' ∧
      At t' 3823 (setup_Fc L g S W T ++ setup_Fb L g S ++ setup_Ftm L g ++ setup_Fsel L g) := by
  rw [setup_at_over h]
  apply Exists.intro
  constructor
  · simp only [setup_F3, setup_Fc, List.cons_append, List.nil_append]
    dsimp only [Cert.Paths7.path_entry_324, List.take, List.drop]
    fa_run []
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [setup_Fc, setup_Fb, setup_Ftm, setup_Fsel, List.cons_append, List.nil_append]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32]
    all_goals setup_norm hpre

theorem setup_xor_flip {x c k : Nat} (hx : x < 8) (hc : c < 8) (hk : k < 3)
    (hb : c / 2 ^ k % 2 = 0) :
    (x / 2 ^ k % 2 = 0 → (x ^^^ c) + 2 ^ k = x ^^^ (c + 2 ^ k)) ∧
      (x / 2 ^ k % 2 = 1 → (x ^^^ c) = (x ^^^ (c + 2 ^ k)) + 2 ^ k) := by
  revert hb
  interval_cases x <;> interval_cases c <;> interval_cases k <;> decide

/-- Chunk `c0 + 2^k` of the swizzled row from chunk `c0` (bit `k` clear). -/
theorem setup_stage_flip (st c0 k : Nat) (hk : k < 3) (hc0 : c0 < 8)
    (hb : c0 / 2 ^ k % 2 = 0) :
    (tidOf L g / 2 ^ k % 2 = 0 → stage L g st c0 + 16 * 2 ^ k = stage L g st (c0 + 2 ^ k)) ∧
      (tidOf L g / 2 ^ k % 2 = 1 → stage L g st c0 = stage L g st (c0 + 2 ^ k) + 16 * 2 ^ k) := by
  have hf := setup_xor_flip (x := lnOf L g % 8) (Nat.mod_lt _ (by decide)) hc0 hk hb
  have e : lnOf L g % 8 / 2 ^ k % 2 = tidOf L g / 2 ^ k % 2 := by
    simp only [lnOf]; interval_cases k <;> omega
  rw [e] at hf
  unfold stage
  constructor
  · intro h; have := hf.1 h; omega
  · intro h; have := hf.2 h; omega

theorem setup_stage_lt (hpre : Pre P L mem0) (st c : Nat) (hst : st < 2) (hc : c < 8) :
    stage L g st c < 2 ^ 31 := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hx : lnOf L g % 8 ^^^ c < 2 ^ 3 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by omega)
  have hk : kOf L g < 4 := Nat.mod_lt _ (by decide)
  have hl : lnOf L g < 32 := Nat.mod_lt _ (by decide)
  unfold stage
  simp only [sb]
  omega

/-- A staging address as a word. -/
theorem setup_trunc_stage (hpre : Pre P L mem0) (st c : Nat) (hst : st < 2) (hc : c < 8) :
    truncBits 32 (BitVec.ofNat 64 (stage L g st c)) = BitVec.ofNat 64 (stage L g st c) :=
  PTX.V5.Arith.truncBits_ofNat_of_lt (by decide)
    (Nat.lt_trans (setup_stage_lt hpre st c hst hc) (by decide))

/-- The step `±16` of the swizzle's bit 0. -/
theorem setup_flip0 (hpre : Pre P L mem0) (st c0 : Nat) (hst : st < 2) (hc0 : c0 < 8)
    (hb : c0 % 2 = 0) :
    truncBits 32 (BitVec.ofNat 64 (stage L g st c0) +
      truncBits 32 (BitVec.ofNat 64 (if tidOf L g % 2 = 1 then 4294967280 else 16))) =
      BitVec.ofNat 64 (stage L g st (c0 + 1)) := by
  have h := setup_stage_flip (L := L) (g := g) st c0 0 (by decide) hc0 (by simpa using hb)
  have h1 := setup_stage_lt (g := g) hpre st c0 hst hc0
  have h2 := setup_stage_lt (g := g) hpre st (c0 + 1) hst (by omega)
  simp only [pow_zero, Nat.div_one, Nat.mul_one] at h
  apply BitVec.eq_of_toNat_eq
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  split_ifs with hc <;> omega

/-- The step `±32` of the swizzle's bit 1. -/
theorem setup_flip1 (hpre : Pre P L mem0) (st c0 : Nat) (hst : st < 2) (hc0 : c0 < 8)
    (hb : c0 / 2 % 2 = 0) :
    truncBits 32 (BitVec.ofNat 64 (stage L g st c0) +
      truncBits 32 (BitVec.ofNat 64 (if tidOf L g / 2 % 2 = 0 then 32 else 4294967264))) =
      BitVec.ofNat 64 (stage L g st (c0 + 2)) := by
  have h := setup_stage_flip (L := L) (g := g) st c0 1 (by decide) hc0 (by simpa using hb)
  have h1 := setup_stage_lt (g := g) hpre st c0 hst hc0
  have h2 := setup_stage_lt (g := g) hpre st (c0 + 2) hst (by omega)
  simp only [pow_one] at h
  apply BitVec.eq_of_toNat_eq
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  split_ifs with hc <;> omega

/-- The step `±64` of the swizzle's bit 2. -/
theorem setup_flip2 (hpre : Pre P L mem0) (st c0 : Nat) (hst : st < 2) (hc0 : c0 < 8)
    (hb : c0 / 4 % 2 = 0) :
    truncBits 32 (BitVec.ofNat 64 (stage L g st c0) +
      truncBits 32 (BitVec.ofNat 64 (if tidOf L g / 4 % 2 = 0 then 64 else 4294967232))) =
      BitVec.ofNat 64 (stage L g st (c0 + 4)) := by
  have h := setup_stage_flip (L := L) (g := g) st c0 2 (by decide) hc0 (by simpa using hb)
  have h1 := setup_stage_lt (g := g) hpre st c0 hst hc0
  have h2 := setup_stage_lt (g := g) hpre st (c0 + 4) hst (by omega)
  simp only [show (2 : Nat) ^ 2 = 4 from rfl] at h
  apply BitVec.eq_of_toNat_eq
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  split_ifs with hc <;> omega

private theorem setup_segD2 (hpre : Pre P L mem0) {S W T : Nat} {t : TState}
    (h : At t 3823 (setup_Fc L g S W T ++ setup_Fb L g S ++ setup_Ftm L g ++ setup_Fsel L g)) :
    ∃ t', execPath asms L g ((Cert.Paths7.path_entry_324.drop 38).take 7) t = some t' ∧
      At t' 3830 (setup_Fc L g S W T ++ setup_Fb L g S ++ setup_Ftm L g ++ setup_Fsel L g ++
        setup_Fst L g 0) := by
  rw [setup_at_over h]
  apply Exists.intro
  constructor
  · simp only [setup_Fc, setup_Fb, setup_Ftm, setup_Fsel, List.cons_append, List.nil_append]
    dsimp only [Cert.Paths7.path_entry_324, List.take, List.drop]
    fa_run []
  · have f1 := setup_flip0 (g := g) hpre 0 0 (by decide) (by decide) (by decide)
    have f2 := setup_flip1 (g := g) hpre 0 0 (by decide) (by decide) (by decide)
    have f3 := setup_flip0 (g := g) hpre 0 2 (by decide) (by decide) (by decide)
    have f4 := setup_flip2 (g := g) hpre 0 0 (by decide) (by decide) (by decide)
    have f5 := setup_flip0 (g := g) hpre 0 4 (by decide) (by decide) (by decide)
    have f6 := setup_flip1 (g := g) hpre 0 4 (by decide) (by decide) (by decide)
    have f7 := setup_flip0 (g := g) hpre 0 6 (by decide) (by decide) (by decide)
    have f0 := setup_trunc_stage (g := g) hpre 0 0 (by decide) (by decide)
    simp only [Nat.reduceAdd] at f1 f2 f3 f4 f5 f6 f7
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [setup_Fc, setup_Fb, setup_Ftm, setup_Fsel, setup_Fst, List.cons_append,
      List.nil_append, Fin.isValue, Fin.val_zero]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32,
      truncBits_idem, f0, f1, f2, f3, f4, f5, f6, f7]

private theorem setup_segD3 (hpre : Pre P L mem0) {S W T : Nat} {t : TState}
    (h : At t 3830 (setup_Fc L g S W T ++ setup_Fb L g S ++ setup_Ftm L g ++ setup_Fsel L g ++
      setup_Fst L g 0)) :
    ∃ t', execPath asms L g ((Cert.Paths7.path_entry_324.drop 45).take 7) t = some t' ∧
      At t' 3837 (setup_Fc L g S W T ++ setup_Fb L g S ++ setup_Ftm L g ++ setup_Fst L g 0 ++
        setup_Fst L g 1) := by
  rw [setup_at_over h]
  apply Exists.intro
  constructor
  · simp only [setup_Fc, setup_Fb, setup_Ftm, setup_Fsel, setup_Fst, List.cons_append,
      List.nil_append, Fin.isValue, Fin.val_zero]
    dsimp only [Cert.Paths7.path_entry_324, List.take, List.drop]
    fa_run []
  · have f1 := setup_flip0 (g := g) hpre 1 0 (by decide) (by decide) (by decide)
    have f2 := setup_flip1 (g := g) hpre 1 0 (by decide) (by decide) (by decide)
    have f3 := setup_flip0 (g := g) hpre 1 2 (by decide) (by decide) (by decide)
    have f4 := setup_flip2 (g := g) hpre 1 0 (by decide) (by decide) (by decide)
    have f5 := setup_flip0 (g := g) hpre 1 4 (by decide) (by decide) (by decide)
    have f6 := setup_flip1 (g := g) hpre 1 4 (by decide) (by decide) (by decide)
    have f7 := setup_flip0 (g := g) hpre 1 6 (by decide) (by decide) (by decide)
    have f0 := setup_trunc_stage (g := g) hpre 1 0 (by decide) (by decide)
    simp only [Nat.reduceAdd] at f1 f2 f3 f4 f5 f6 f7
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [setup_Fc, setup_Fb, setup_Ftm, setup_Fst, List.cons_append,
      List.nil_append, Fin.isValue, Fin.val_zero, Fin.val_one]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32,
      truncBits_idem, f0, f1, f2, f3, f4, f5, f6, f7]

theorem setup_setp_lt1 {t : TState} {x : Nat} (hpc : t.pc ∉ segPcs)
    (hx : t.regs 662 = some (b32 x)) (hx31 : x < 2 ^ 31) :
    execLocalA asms L g t (.int ⟨.setp .lt none, .int .s 32, false, [some 298],
      [.reg 662, .imm 1]⟩) = .ok (PTX.next (setReg t 298 (.pred (decide (x < 1))))) := by
  rw [local_core hpc rfl rfl]
  have h1 : toSigned 32 (truncBits 32 (BitVec.ofInt 64 1)) = 1 := by decide
  have h2 := setup_signed hx31
  pcc_local_eval_sym [hx, h1, h2]
  have e : decide ((x : Int) < 1) = decide (x < 1) := by
    simp only [decide_eq_decide]; omega
  rw [e]

theorem setup_trips (hpre : Pre P L mem0) : trips L = P.sk / 128 := by
  have := hpre.skDiv128
  rw [trips, skOf_eq hpre]
  omega

/-- The loop bound `n - 1` of the trip counter. -/
theorem setup_nm1 {M : Nat} (h : M < 2 ^ 30) :
    truncBits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 (M + 1)) + truncBits 32 0#64) +
      truncBits 32 (BitVec.ofInt 64 (-1))) = BitVec.ofNat 64 M := by
  have hm : truncBits 32 (BitVec.ofInt 64 (-1)) = BitVec.ofNat 64 4294967295 := by decide
  have h0 : truncBits 32 0#64 = 0#64 := by decide
  rw [hm, h0, BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  rw [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_add, PTX.V5.Arith.truncBits_toNat,
    PTX.V5.Arith.truncBits_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have a1 : (M + 1) % 2 ^ 64 = M + 1 := Nat.mod_eq_of_lt (by omega)
  have a2 : (M + 1) % 2 ^ 32 = M + 1 := Nat.mod_eq_of_lt (by omega)
  have a3 : 4294967295 % 2 ^ 64 = 4294967295 := Nat.mod_eq_of_lt (by omega)
  have a4 : (M + 1 + 4294967295) % 2 ^ 64 = M + 1 + 4294967295 := Nat.mod_eq_of_lt (by omega)
  have a5 : (M + 1 + 4294967295) % 2 ^ 32 = M := by
    rw [show M + 1 + 4294967295 = M + 2 ^ 32 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show M < 2 ^ 32 by omega)]
  have a6 : M % 2 ^ 64 = M := Nat.mod_eq_of_lt (by omega)
  rw [a1, a2, a2, a3, a4, a5, a6]

private theorem setup_segE1 (hpre : Pre P L mem0) {W T : Nat} {t : TState}
    (hW : work L g 0 = W) (hT : totOf L = T)
    (h : At t 3837 (setup_Fc L g P.sk W T ++ setup_Fb L g P.sk ++ setup_Ftm L g ++
      setup_Fst L g 0 ++ setup_Fst L g 1)) :
    ∃ t', execPath asms L g (Cert.Paths7.path_entry_324.drop 52) t = some t' ∧
      At t' 3845 (setupRegs L g ++ itemRegs L g 0) := by
  rw [setup_at_over h]
  have hskr := hpre.skRange
  have hskd := hpre.skDiv128
  have hskp := hpre.skPos
  have htr := setup_trips hpre
  have hgr := hpre.grid
  have hcl := clusters_le hpre
  simp only [setup_Fc, setup_Fb, setup_Ftm, setup_Fst, List.cons_append, List.nil_append,
    Fin.isValue, Fin.val_zero, Fin.val_one]
  have hNT1 : 1 ≤ P.sk / 128 := by omega
  have hNT2 : P.sk / 128 < 2 ^ 24 := by omega
  generalize hNT : P.sk / 128 = NT at hNT1 hNT2 htr ⊢
  obtain ⟨M, rfl⟩ : ∃ M, NT = M + 1 := ⟨NT - 1, by omega⟩
  have hnm := setup_nm1 (M := M) (by omega)
  apply Exists.intro
  constructor
  · dsimp only [Cert.Paths7.path_entry_324, List.drop]
    fa_run []
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [setupRegs, itemRegs, List.cons_append, List.nil_append]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32, hW, hT, htr,
      Nat.add_sub_cancel, hnm]
    all_goals (try launch_norm hpre)
    all_goals (try simp only [nClusters, hpre.cluster, hgr,
      Nat.mul_div_cancel_left _ (show 0 < 2 by decide)])
    all_goals setup_norm hpre

private theorem setup_segE2 (hpre : Pre P L mem0) {t : TState} (i : Nat) (aw : Value) (a : ℝ)
    (o : List Value) (h : At t 3845 (setupRegs L g ++ itemRegs L g i)) :
    ∃ t', execPath asms L g Cert.Paths7.path_entry_325 t = some t' ∧
      AtD L g ⟨.sync 0 .first, i, 0, aw, a, o⟩ t' := by
  have htp := trips_pos hpre
  have htl := trips_lt hpre
  rw [setup_at_over h]
  simp only [setupRegs, itemRegs, List.cons_append, List.nil_append]
  apply Exists.intro
  constructor
  · dsimp only [Cert.Paths7.path_entry_325]
    apply execPath_step rfl
    · apply execInstr_unguarded rfl rfl
      exact setup_setp_lt1 (x := trips L - 1) (notSeg (by first | omega | (dsimp only; omega)))
        (by setup_read [b32]) (by omega)
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [regsOf, setupRegs, itemRegs, innerRegs, List.cons_append, List.nil_append]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32]
    simp only [Option.some.injEq, Value.pred.injEq, decide_eq_decide]
    omega

/-- No item: the branch past the loop reaches the tail's poll. -/
private theorem setup_tail {S W T : Nat} (hle : T ≤ W) {t : TState}
    (aw : Value) (a : ℝ) (o : List Value) (h : At t 3784 (setup_F1 L g S W T)) :
    ∃ t', execPath asms L g [(3784, ⟨some (291, false), .bra 4892 false⟩)] t = some t' ∧
      AtD L g ⟨.tailWait, 0, 0, aw, a, o⟩ t' := by
  rw [setup_at_over h]
  simp only [setup_F1, setup_Fc, List.cons_append, List.nil_append]
  apply Exists.intro
  constructor
  · apply execPath_step rfl
    · apply execInstr_guarded_take rfl
      · setup_read []
        simp only [Option.some.injEq, Value.pred.injEq, decide_eq_true_eq]
        omega
      · rfl
      · rw [local_core (notSeg (by first | omega | (dsimp only; omega))) (by rfl) (by rfl)]
        pcc_local_eval_sym []
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [regsOf]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32]

private theorem setup_path323 : Cert.Paths7.path_entry_323 =
    Cert.Paths7.path_entry_323.take 18 ++ [(3784, ⟨some (291, false), .bra 4892 false⟩)] := rfl

private theorem setup_path : Cert.Paths7.path_entry_323 ++
    (Cert.Paths7.path_entry_324 ++ Cert.Paths7.path_entry_325) =
    Cert.Paths7.path_entry_323.take 18 ++
      (((3784, ⟨some (291, false), .bra 4892 false⟩) :: Cert.Paths7.path_entry_324.take 8) ++
      ((Cert.Paths7.path_entry_324.drop 8).take 15 ++
      ((Cert.Paths7.path_entry_324.drop 23).take 15 ++
      ((Cert.Paths7.path_entry_324.drop 38).take 7 ++
      ((Cert.Paths7.path_entry_324.drop 45).take 7 ++
      (Cert.Paths7.path_entry_324.drop 52 ++ Cert.Paths7.path_entry_325)))))) := rfl

theorem setup_seq {A : List Assumption} {p1 p2 : List (Nat × Instr)} {t t1 t2 : TState}
    (h1 : execPath A L g p1 t = some t1) (h2 : execPath A L g p2 t1 = some t2) :
    execPath A L g (p1 ++ p2) t = some t2 := by
  rw [execPath_append, h1, Option.bind_some, h2]

/-- The state after stage 1's first O-free arrival, as the setup reads it. -/
theorem setup_start (hpre : Pre P L mem0) {t : TState} {tt : Nat} {aw : Value} {a : ℝ}
    {o : List Value} (hat : AtD L g ⟨.free 1, 0, tt, aw, a, o⟩ t) :
    At (PTX.next (mbarStateDest t none)) 3766
      (setup_F0 L g P.sk (work L g 0) (totOf L)) := by
  obtain ⟨hpc, hs, ha, hf, hr⟩ := hat
  refine ⟨by simp only [PTX.next, mbarStateDest_none, hpc]; rfl, ?_, ?_, ?_, ?_⟩
  · simp only [PTX.next, mbarStateDest_none]; exact hs
  · simp only [PTX.next, mbarStateDest_none]; exact ha
  · simp only [PTX.next, mbarStateDest_none]; exact hf
  · simp only [PTX.next, mbarStateDest_none]
    simp only [regsOf, entryRegs, headRegs, List.cons_append, List.nil_append, Holds,
      skOf_eq hpre] at hr
    simp only [setup_F0, Holds]
    tauto

theorem step_free1 (hpre : Pre P L mem0) (hg : g < L.threads) (d : D) (hs : d.site = .free 1) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_mbarArrive_15) Cert.Shard7.code_mbarArrive_15
    rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard7.instr_mbarArrive_15] at hf
  obtain rfl := fires_arrive_cont hf
  obtain rfl : i = 0 := hi.start (.inr (.inr ⟨1, rfl⟩))
  have h0 := setup_start hpre hat
  have htot := setup_tot (L := L) hpre
  have hcl := clusterOf_lt hpre hg
  have hsr := hpre.scheduleRange
  have hcp := hpre.clustersPos
  have hip := setup_items_pos (g := g) hpre
  have hW0 : work L g 0 = clusterOf L g := by simp [work]
  have hskr := hpre.skRange
  have hskd := hpre.skDiv128
  obtain ⟨t1, hx1, hA⟩ := setup_segA hpre (by omega) (by omega) h0
  by_cases hn : 0 < items L g
  · obtain ⟨t2, hx2, hB⟩ := setup_segB (by omega) hskr hskd hA
    obtain ⟨t3, hx3, hC⟩ := setup_segC hpre hB
    obtain ⟨t4, hx4, hD1⟩ := setup_segD1 hpre hC
    obtain ⟨t5, hx5, hD2⟩ := setup_segD2 hpre hD1
    obtain ⟨t6, hx6, hD3⟩ := setup_segD3 hpre hD2
    obtain ⟨t7, hx7, hE1⟩ := setup_segE1 hpre rfl rfl hD3
    obtain ⟨t8, hx8, hE2⟩ := setup_segE2 hpre 0 aw a o hE1
    refine lands_run (d' := (⟨.sync 0 .first, 0, 0, aw, a, o⟩ : D)) (by simp [next, hn])
      (Step.checkCodeTable_append Cert.Paths7.path_entry_323_ok
        (Step.checkCodeTable_append Cert.Paths7.path_entry_324_ok
          Cert.Paths7.path_entry_325_ok)) ?_ hE2
      ⟨fun _ => hn, fun h' => by simp [Site.inItem] at h', fun h' => by simp at h',
        fun h' => by simp [Site.inTrip] at h', fun h' => by simp [Site.rescale] at h'⟩
    rw [setup_path]
    exact setup_seq hx1 (setup_seq hx2 (setup_seq hx3 (setup_seq hx4 (setup_seq hx5
      (setup_seq hx6 (setup_seq hx7 hx8))))))
  · obtain ⟨t2, hx2, hT⟩ := setup_tail (by omega) aw a o hA
    refine lands_run (d' := (⟨.tailWait, 0, 0, aw, a, o⟩ : D)) (by simp [next, hn])
      Cert.Paths7.path_entry_323_ok ?_ hT
      ⟨fun h' => by simp [Site.inItem] at h', fun _ _ _ _ => by simp only; omega,
        fun h' => by simp at h', fun h' => by simp [Site.inTrip] at h',
        fun h' => by simp [Site.rescale] at h'⟩
    rw [setup_path323, execPath_append, hx1, Option.bind_some, hx2]

theorem setup_lt_items (hpre : Pre P L mem0) {i : Nat} :
    i < items L g ↔ work L g i < totOf L := by
  have hG : 0 < nClusters L := by
    simp only [nClusters, hpre.grid, hpre.cluster]; have := hpre.clustersPos; omega
  simp only [items, StaticSchedule.count, work]
  constructor
  · intro h
    have h1 : (i + 1) * nClusters L ≤ totOf L - clusterOf L g + nClusters L - 1 :=
      (Nat.le_div_iff_mul_le hG).mp h
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · intro h
    apply (Nat.le_div_iff_mul_le hG).mpr
    rw [Nat.succ_mul]
    omega

/-- The item register after `add.s32` of the cluster count. -/
theorem setup_add {W N : Nat} (h : W + N < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 W) + truncBits 32 (BitVec.ofNat 64 N)) =
      BitVec.ofNat 64 (W + N) := by
  rw [PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega),
    PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega), ← BitVec.ofNat_add,
    PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) h]

/-- The end of an item: the parities flip, the item register advances, and the loop's branch. -/
private theorem setup_segN (hpre : Pre P L mem0) {t : TState} {i : Nat}
    (hit : i < items L g) (hl : i + 1 < items L g)
    (h : At t 4887 (setupRegs L g ++ itemRegs L g i)) :
    ∃ t', execPath asms L g Cert.Paths9.path_entry_381 t = some t' ∧
      At t' 3845 (setupRegs L g ++ itemRegs L g (i + 1)) := by
  have hsr := hpre.scheduleRange
  have hcp := hpre.clustersPos
  have htot := setup_tot (L := L) hpre
  have hG : nClusters L = P.clusters := by simp only [nClusters, hpre.grid, hpre.cluster]; omega
  have h1 := (setup_lt_items (g := g) hpre).mp hit
  have h2 := (setup_lt_items (g := g) hpre).mp hl
  have hws : work L g (i + 1) = work L g i + nClusters L := by simp only [work]; ring
  rw [setup_at_over h]
  simp only [setupRegs, itemRegs, List.cons_append, List.nil_append]
  generalize hTo : totOf L = T at *
  generalize hN : nClusters L = N at *
  generalize hWi : work L g i = W at *
  have hT' := setup_signed (n := T) (by omega)
  have hWN := setup_add (W := W) (N := N) (by omega)
  have hsWN := setup_signed (n := W + N) (by omega)
  apply Exists.intro
  constructor
  · dsimp only [Cert.Paths9.path_entry_381]
    fa_run [hWN]
    apply execPath_step rfl
    · apply execInstr_guarded_take rfl
      · setup_read [hWN, hsWN, hT']
        simp only [Option.some.injEq, Value.pred.injEq, decide_eq_true_eq]
        omega
      · rfl
      · rw [local_core (notSeg (by first | omega | (dsimp only; omega))) (by rfl) (by rfl)]
        pcc_local_eval_sym []
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32, hTo, hN,
      hws, hWi, hWN]
    all_goals setup_norm hpre

private theorem setup_segNT (hpre : Pre P L mem0) {t : TState} {i : Nat}
    (aw : Value) (a : ℝ) (o : List Value) (hit : i < items L g) (hl : ¬ i + 1 < items L g)
    (h : At t 4887 (setupRegs L g ++ itemRegs L g i)) :
    ∃ t', execPath asms L g Cert.Paths9.path_entry_381 t = some t' ∧
      AtD L g ⟨.tailWait, i + 1, 0, aw, a, o⟩ t' := by
  have hsr := hpre.scheduleRange
  have hcp := hpre.clustersPos
  have htot := setup_tot (L := L) hpre
  have hG : nClusters L = P.clusters := by simp only [nClusters, hpre.grid, hpre.cluster]; omega
  have h1 := (setup_lt_items (g := g) hpre).mp hit
  have h2 : ¬ work L g (i + 1) < totOf L := fun h' => hl ((setup_lt_items hpre).mpr h')
  have hws : work L g (i + 1) = work L g i + nClusters L := by simp only [work]; ring
  rw [setup_at_over h]
  simp only [setupRegs, itemRegs, List.cons_append, List.nil_append]
  generalize hTo : totOf L = T at *
  generalize hN : nClusters L = N at *
  generalize hWi : work L g i = W at *
  have hT' := setup_signed (n := T) (by omega)
  have hWN := setup_add (W := W) (N := N) (by omega)
  have hsWN := setup_signed (n := W + N) (by omega)
  apply Exists.intro
  constructor
  · dsimp only [Cert.Paths9.path_entry_381]
    fa_run [hWN]
    apply execPath_step rfl
    · apply execInstr_guarded_skip_mk
      setup_read [hWN, hsWN, hT']
      simp only [Option.some.injEq, Value.pred.injEq, decide_eq_false_iff_not]
      omega
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [regsOf]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32, hTo, hN,
      hws, hWi, hWN]
    all_goals setup_norm hpre

/-- The state after stage 1's staged arrival. -/
theorem setup_end_start {t : TState} {i tt : Nat} {aw : Value} {a : ℝ} {o : List Value}
    (hat : AtD L g ⟨.staged 1, i, tt, aw, a, o⟩ t) :
    At (PTX.next (mbarStateDest t (some 5328))) 4887 (setupRegs L g ++ itemRegs L g i) := by
  obtain ⟨hpc, hs, ha, hf, hr⟩ := hat
  refine ⟨by simp only [PTX.next, mbarStateDest_pc, hpc]; rfl, ?_, ?_, ?_, ?_⟩
  · simp only [PTX.next, mbarStateDest_some]; exact hs
  · simp only [PTX.next, mbarStateDest_some]; exact ha
  · simp only [PTX.next, mbarStateDest_some]; exact hf
  · simp only [PTX.next, mbarStateDest_some]
    simp only [regsOf, innerRegs, setupRegs, itemRegs, List.cons_append, List.nil_append,
      Holds] at hr
    simp only [setupRegs, itemRegs, List.cons_append, List.nil_append, Holds,
      Function.update_apply]
    simp only [Nat.reduceEqDiff, ↓reduceIte, rB240, rB256, rB192, rB272, rTot, rLead144,
      rLead152, rBar0, rBar1, rStat, rB248, rB264, rB200, rB280, rNegN, rNclus, rNm1, rWork,
      rPh0, rPh1]
    tauto

theorem step_staged1 (hpre : Pre P L mem0) (d : D) (hs : d.site = .staged 1) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard9.instr_mbarArrive_27) Cert.Shard9.code_mbarArrive_27
    rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard9.instr_mbarArrive_27] at hf
  obtain rfl := fires_arrive_cont hf
  have hit : i < items L g := hi.item rfl
  have h0 := setup_end_start hat
  by_cases hl : i + 1 < items L g
  · obtain ⟨t1, hx1, hN⟩ := setup_segN hpre hit hl h0
    obtain ⟨t2, hx2, hE⟩ := setup_segE2 hpre (i + 1) aw a o hN
    refine lands_run (d' := (⟨.sync 0 .first, i + 1, 0, aw, a, o⟩ : D))
      (by simp [next, nextItem, hl])
      (Step.checkCodeTable_append Cert.Paths9.path_entry_381_ok Cert.Paths7.path_entry_325_ok)
      (setup_seq hx1 hx2) hE
      ⟨fun _ => hl, fun h' => by simp [Site.inItem] at h', fun h' => by simp at h',
        fun h' => by simp [Site.inTrip] at h', fun h' => by simp [Site.rescale] at h'⟩
  · obtain ⟨t1, hx1, hT⟩ := setup_segNT hpre aw a o hit hl h0
    refine lands_run (d' := (⟨.tailWait, i + 1, 0, aw, a, o⟩ : D))
      (by simp [next, nextItem, hl]) Cert.Paths9.path_entry_381_ok hx1 hT
      ⟨fun h' => by simp [Site.inItem] at h', fun _ _ _ _ => by simp only; omega,
        fun h' => by simp at h', fun h' => by simp [Site.inTrip] at h',
        fun h' => by simp [Site.rescale] at h'⟩

end

end

/-! ## TmpEvent -/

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

/-! ## The obligation of every state -/

section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- **Every correction state discharges its step obligation.** -/
theorem steps (hpre : Pre P L mem0) (hg : g < L.threads) : ∀ d, (machine L g).StepAt d := by
  intro d
  cases hs : d.site with
  | setMaxReg => exact step_setMaxReg d hs
  | bar0 => exact step_bar0 hpre hg d hs
  | free st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_free0 hpre hg d hs
    · exact step_free1 hpre hg d hs
  | sync st gen =>
    obtain rfl | rfl := fin2_cases st <;> cases gen
    · exact step_sync00 d hs
    · exact step_sync01 d hs
    · exact step_sync02 d hs
    · exact step_sync10 hpre d hs
    · exact step_sync11 d hs
    · exact step_sync12 d hs
  | credit c =>
    fin_cases c
    · exact step_credit0 d hs
    · exact step_credit1 d hs
    · exact step_credit2 hpre d hs
    · exact step_credit3 d hs
    · exact step_credit4 d hs
    · exact step_credit5 d hs
  | ldA st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_ldA0 hpre d hs
    · exact step_ldA1 hpre d hs
  | vote st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_vote0 hpre d hs
    · exact step_vote1 hpre d hs
  | rld st j => exact step_rld st j d hs
  | rldW st j => exact step_rldW st j d hs
  | rst st j => exact step_rst st j d hs
  | rwait st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_rwait0 d hs
    · exact step_rwait1 d hs
  | oFree st fin =>
    obtain rfl | rfl := fin2_cases st <;> cases fin
    · exact step_oFree0 d hs
    · exact step_oFreeF0 d hs
    · exact step_oFree1 d hs
    · exact step_oFreeF1 d hs
  | ldL st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_ldL0 hpre d hs
    · exact step_ldL1 hpre d hs
  | oWait st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_oWait0 d hs
    · exact step_oWait1 d hs
  | fWait st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_fWait0 d hs
    · exact step_fWait1 d hs
  | fld st j => exact step_fld st j d hs
  | fldW st j => exact step_fldW st j d hs
  | fst st j h el => exact step_fst st j h el d hs
  | fence st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_fence0 d hs
    · exact step_fence1 d hs
  | staged st =>
    obtain rfl | rfl := fin2_cases st
    · exact step_staged0 d hs
    · exact step_staged1 hpre d hs
  | tailWait => exact step_tailWait d hs
  | barEnd => exact step_barEnd d hs
  | exit => exact step_exit d hs

/-- **The correction role's machine is sound** from its entry: every state discharges its step
obligation, and the prologue's hand-off is a good state of `start`. -/
theorem entry_good {t : TState} (he : Entry L g .corr t) :
    (machine L g).Good (some (machine L g).init) t :=
  PTX.V5.SiteMachine.good_of_atD (entry he).1 (entry he).2

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Correction
