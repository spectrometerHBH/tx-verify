-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5CtlSites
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

/-! # Correction statistics loads, votes, and reciprocal steps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction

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

end PTX.Kernels.FlashAttn4Fwd.Proof.Correction
