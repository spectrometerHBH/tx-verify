-- SPDX-License-Identifier: Apache-2.0
module
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Glue
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Paths4
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
public import Tactics.PccClose

public section

namespace PTX.Kernels.Fp16Gemm8192.Proof.ClcExitV5
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
noncomputable section
set_option maxRecDepth 2048
/-- CLC response locations relative to the issuing CTA. -/
abbrev responseLoc (L : Launch) (g : Nat) : Loc := ⟨.shared, g / L.block, L.sharedBase + 144⟩
abbrev responseAccess (L : Launch) (g : Nat) : Acc :=
  { loc := responseLoc L g, size := 16, acquire := true, scope := .cta }
theorem poll {P : Params} {L : Launch} {mem0 : Mem0} {g pc dst base parity q : Nat}
    {t : TState} {ins : Instr} {sc : MbarScope} {e : Event} {o : Option TState}
    (hp : Pre P L mem0) (hq : q < 2)
    (ha : t.regs base = some (b32 (L.sharedBase + 104)))
    (hr : t.regs parity = some (b32 q))
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? =
      some ⟨none, .mbarWait dst base 0 (.reg parity) true sc⟩)
    (hf : Fires pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc', e = ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) q ok true sc'⟩ ∧
      o = some (PTX.next (setReg t dst (.pred ok))) := by
  have hb := hp.sharedRange; unfold sharedBytes at hb
  have hal := hp.sharedAlignment
  obtain ⟨ok, sc', he, ho⟩ := site_mbar_wait_at hc hcode
    (mbarLoc_b32 (L := L) (g := g) ha (by omega) (by omega))
    (readBits_b32 (L := L) (g := g) hr (by omega)) hf
  refine ⟨ok, sc', ?_, ho⟩
  rw [he]
  pcc_norm [Bar.loc, Bar.off, Nat.mod_eq_of_lt hq]
theorem load_template {P : Params} {L : Launch} {mem0 : Mem0} {g pc base dst : Nat}
    {t : TState} {ins : Instr} {m : MemAccess}
    (hp : Pre P L mem0) (ha : t.regs base = some (b32 (L.sharedBase + 144)))
    (hs : t.sub = 0) (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .mem m⟩)
    (hrule : m.rule = some .threadAccess) (hsp : m.locSpace? = some .shared)
    (haddr : m.addr.base = .reg base 32) (hoff : m.addr.off = 0)
    (hk : m.kind = .load) (hty : m.elem.width = 128) (hregs : m.regs = [dst])
    (hord : m.sem = .acquire) (hscope : m.scope.getD .cta = .cta) :
    eventTmpl Prod L g t ins.op = .read (responseAccess L g) (afterLoad t [dst]) := by
  have hb := hp.sharedRange; unfold sharedBytes at hb
  have hal := hp.sharedAlignment
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have heff := effAddr_b32 (L := L) (g := g) ha (by omega)
  dsimp only [eventTmpl]
  rw [memTmpl_acquire hrule hsp haddr hk hord hregs]
  have helem : elemAcc (responseLoc L g) 16 1 0 =
      .ok { loc := responseLoc L g, size := 16 } := by
    have h16 : (L.sharedBase + 144) % 16 = 0 := by omega
    simp [elemAcc, h16, Loc.at, pure, Except.pure]
  simp only [acquireLoadTmpl, loadTmpl, hscope, hoff, hty, heff, hs, bind, Except.bind,
    List.length_singleton, Nat.reduceDiv, helem]
  rfl
theorem status {L : Launch} {g pc src dst : Nat} {t : TState} {ins : Instr}
    {r : ClcResponse} {e : Event} {o : Option TState}
    (hr : t.regs src = some (.clc r)) (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .clcQuery .isCanceled dst (.reg src)⟩)
    (hf : Fires pc (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨pc, .clcQuery .isCanceled r⟩ ∧
      o = some (PTX.next (setReg t dst (.pred r.firstCta.isSome))) :=
  site_clc_query hc hcode (by simp [readValue, readReg, hr, pure, Except.pure]) rfl hf
theorem firstX {L : Launch} {g pc src dst : Nat} {guard : Option (Nat × Bool)}
    {t : TState} {ins : Instr} {r : ClcResponse} {x y z : BitVec 32} {e : Event}
    {o : Option TState} (hr : t.regs src = some (.clc r)) (hx : r.firstCta = some (x, y, z))
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨guard, .clcQuery (.first .x) dst (.reg src)⟩)
    (hf : Fires pc (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨pc, .clcQuery (.first .x) r⟩ ∧ o = some (PTX.next (setReg t dst (b32 x.toNat))) :=
  site_clc_query hc hcode (by simp [readValue, readReg, hr, pure, Except.pure])
    (by simp [clcQueryValue, hx, b32, pure, Except.pure]) hf
theorem fence {L : Launch} {g pc : Nat} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? =
      some ⟨none, .fence (.proxy (.async (some (.shared .cta))) none none)⟩)
    (hf : Fires pc (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨pc, .fenceProxy (.async (some (.shared .cta))) none⟩ ∧ o = some (PTX.next t) :=
  site_fence_proxy hc hcode hf
/-- Bridge a certified local path to the reachability relation used by role handoffs. -/
theorem run_lands {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    {Q : TState → Prop} (hc : checkCodeTable kernel path)
    (h : ∃ u, execPath Prod L g path t = some u ∧ Q u) :
    ∃ u, Relation.ReflTransGen (Tau kernel Prod L g) t u ∧ Q u := by
  obtain ⟨u, hu, hq⟩ := h
  exact ⟨u, run_rtg (runPath_generic hc hu), hq⟩
/-- Full-mask warp election shared by the prologue and scheduler. -/
theorem elect_full {L : Launch} {g pc src dst : Nat} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hr : t.regs src = some (b32 4294967295))
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? =
      some ⟨none, .warp ⟨.elect, none, [none, some dst], [], some (.reg src)⟩⟩)
    (hf : Fires pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ inst leader, e = ⟨pc, .elect (2 ^ 32 - 1) inst leader⟩ ∧
      o = some (PTX.next (setReg t dst (.pred (laneOf L g == leader)))) := by
  have hbit : ∀ k < 32, electMember (2 ^ 32 - 1) k := by decide +kernel
  exact site_elect hc hcode (readBits_b32 hr (by decide))
    (hbit _ (Nat.mod_lt _ (by decide))) hf
/-- All local paths through the CLC query and the prologue use Core operations. -/
theorem local_core {L : Launch} {g : Nat} {t : TState} {op : Op}
    (h : Assumption.FloatForm.ofOp op = none) :
    execLocalA Prod L g t op = execLocal L g t op :=
  Core.execLocalA_of_noSeg_noRule
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> rfl)
    (prod_localRule_none h L g t)
theorem segFree (pc : Nat) : SegFreePc Prod pc := by
  intro a ha L g t _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> rfl
/-- Invert a query with a continuation, recovering its response and result. -/
theorem query_value {L : Launch} {g pc src dst : Nat} {t u : TState} {q : ClcQuery}
    {e : Event} {v : Value} (hr : t.regs src = some v)
    (hf : Fires pc (eventTmpl Prod L g t (.clcQuery q dst (.reg src))) e (some u)) :
    ∃ r w, v = .clc r ∧ clcQueryValue q r = .ok w ∧
      e = ⟨pc, .clcQuery q r⟩ ∧ u = PTX.next (setReg t dst w) := by
  simp only [eventTmpl, clcTmpl, readValue, readReg, hr, bind, Except.bind, pure, Except.pure]
    at hf
  cases v <;> try solve | have hn : some u = none := hf.2; cases hn
  rename_i r
  cases h : clcQueryValue q r with
  | error _ =>
    simp only [h, ofExec] at hf
    have hn : some u = none := hf.2
    cases hn
  | ok w =>
    simp only [h, ofExec] at hf
    exact ⟨r, w, rfl, h, hf.1, Option.some.inj hf.2⟩
/-- The read may decode to a response or land at a certified UB end. -/
theorem decode_response {L : Launch} {g pc src lo hi dst query : Nat} {t : TState}
    {bs : List (Option Byte)} (hne : lo ≠ hi)
    (h1 : kernel.code[pc + 1]? =
      some ⟨none, .move ⟨.unpack, .int .b 128, [some lo, some hi], [.reg src]⟩⟩)
    (h2 : kernel.code[pc + 2]? =
      some ⟨none, .move ⟨.pack, .int .b 128, [some dst], [.reg lo, .reg hi]⟩⟩)
    (h3 : kernel.code[pc + 3]? = some ⟨none, .clcQuery .isCanceled query (.reg dst)⟩)
    (hp : t.pc = pc) (hs : t.sub = 0) (ha : t.acc = []) (hf : t.fault = none) :
    (∀ r, Domain.responseOf bs = some r →
      ∃ u, Relation.ReflTransGen (Tau kernel Prod L g) (afterLoad t [src] bs) u ∧
        u.pc = pc + 3 ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = none ∧ u.regs dst = some (.clc r) ∧
        ∀ n, n ∉ [src, lo, hi, dst] → u.regs n = t.regs n) ∧
    (Domain.responseOf bs = none → UbEnd kernel Prod L g (afterLoad t [src] bs)) := by
  have h := Domain.response_step (A := Prod) (L := L) (g := g) (bs := bs) hne h1 h2 h3 hp hs ha hf
    (fun _ _ _ _ _ _ => prod_localRule_none rfl _ _ _)
    (fun _ _ _ _ _ _ => prod_localRule_none rfl _ _ _) (segFree _) (segFree _)
  exact ⟨fun r hr => h.1 r (Domain.responseOf_some.mp hr), h.2 ∘ Domain.responseOf_none.mp⟩
/-- Evaluate concrete, non-float paths using the production Core rule. -/
macro "pcc_prod_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try pcc_over_init)
    repeat
      apply execPath_step
      · first | rfl | (simp only [PTX.next, setReg, PTX.skip, $ts,*]; done)
      · first
        | apply execInstr_unguarded rfl rfl
          rw [local_core (by rfl)]
          pcc_local_eval_sym [$ts,*]
          done
        | apply execInstr_guarded_skip_mk
          pcc_read_eval [$ts,*]
          done
        | apply execInstr_guarded_take rfl
          · pcc_read_eval [$ts,*]
            done
          · rfl
          · rw [local_core (by rfl)]
            pcc_local_eval_sym [$ts,*]
            done
    try rfl))

section Exit
open Cert.Shard4 Cert.Paths4
inductive ExitSite where
  | arrive | wait | exit
  deriving DecidableEq
@[expose] def exitPc : ExitSite → Nat
  | .arrive => 1088
  | .wait => 1089
  | .exit => 1096
/-- The guarded branch after the cluster wait bypasses the deallocation warp. -/
abbrev exitSkipReg : Nat := 42
@[expose] def ExitAt (s : ExitSite) (t : TState) : Prop :=
  t.pc = exitPc s ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧
    (s ≠ .exit → t.regs exitSkipReg = some (.pred true))
theorem exit_arrive {L : Launch} {g : Nat} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[exitPc .arrive]? = some ins)
    (hf : Fires (exitPc .arrive) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨exitPc .arrive, .cluster (.arrive true true)⟩ ∧ o = some (PTX.next t) :=
  site_cluster hc (show kernel.code[_]? = some instr_bar_20 by
    shard_lookup shardCode_ok) hf
theorem exit_wait {L : Launch} {g : Nat} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[exitPc .wait]? = some ins)
    (hf : Fires (exitPc .wait) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨exitPc .wait, .cluster (.wait true)⟩ ∧ o = some (PTX.next t) :=
  site_cluster hc (show kernel.code[_]? = some instr_bar_21 by
    shard_lookup shardCode_ok) hf
theorem exit_event {L : Launch} {g : Nat} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[exitPc .exit]? = some ins)
    (hf : Fires (exitPc .exit) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨exitPc .exit, .exit⟩ ∧ o = none :=
  site_ret hc (show kernel.code[_]? = some instr_exit_0 by
    shard_lookup shardCode_ok) hf
private theorem exit_path {L : Launch} {g : Nat} {t : TState} (h : ExitAt .wait t) :
    ∃ u, execPath Prod L g path_bar_21_branch (PTX.next t) = some u ∧ ExitAt .exit u := by
  obtain ⟨hp, hs, ha, hf, hr⟩ := h
  have hreg := hr (by decide)
  have hf' : (PTX.next t).fault = none := hf
  have hp' : (PTX.next t).pc = 1090 := by simp [PTX.next, hp, exitPc]
  dsimp only [path_bar_21_branch, path_entry_248]
  apply Exists.intro
  constructor
  · pcc_unroll_run [Assumptions.idealArith, Assumptions.clusterMbar, Assumptions.pollAgree,
      Assumption.clusterScopeMbarAt, Assumption.pollAgreeAt, hp', hs, ha, hreg, exitSkipReg, exitPc]
  · exact ⟨rfl, hs, ha, rfl, fun h => (h rfl).elim⟩
theorem exit_wait_run {L : Launch} {g : Nat} {t : TState} (h : ExitAt .wait t) :
    ∃ u, Relation.ReflTransGen (Tau kernel Prod L g) (PTX.next t) u ∧ ExitAt .exit u :=
  run_lands path_bar_21_branch_ok (exit_path h)
/-- Common fast exit for every role whose skip-deallocation guard is true. -/
@[expose] def exitMachine (mode : SafetyMode) (L : Launch) (g : Nat) :
    SiteMachine mode kernel Prod L g where
  D := ExitSite
  init := .arrive
  pc := exitPc
  AtD := ExitAt
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk_sound _ hg := by subst hg; rfl
  inv := fun _ => True
  next s _ := match s with
    | .arrive => some (some .wait)
    | .wait => some (some .exit)
    | .exit => some none
theorem exit_step (mode : SafetyMode) (L : Launch) (g : Nat) (s : ExitSite) :
    (exitMachine mode L g).StepAt s := by
  cases s with
  | arrive =>
    apply Step.stepAt_next (C := exitMachine mode L g) (d := ExitSite.arrive)
      (d' := ExitSite.wait) (path := []) code_bar_20 rfl rfl rfl
    · intro t e u _ _ hf
      exact Option.some.inj (exit_arrive code_bar_20 hf).2
    · intro t e ha _ _
      obtain ⟨hp, hs, ha, hf, hr⟩ := ha
      exact ⟨rfl, PTX.next t, rfl, ⟨by simp [PTX.next, hp, exitPc], hs, ha, hf,
        fun _ => hr (by decide)⟩, trivial⟩
  | wait =>
    apply Step.stepAt_next (C := exitMachine mode L g) (d := ExitSite.wait)
      (d' := ExitSite.exit) code_bar_21 rfl rfl path_bar_21_branch_ok
    · intro t e u _ _ hf
      exact Option.some.inj (exit_wait code_bar_21 hf).2
    · intro t e ha _ _
      obtain ⟨u, hu, hat⟩ := exit_path (L := L) (g := g) ha
      exact ⟨rfl, u, hu, hat, trivial⟩
  | exit =>
    exact Step.stepAt_exit (C := exitMachine mode L g) (d := ExitSite.exit)
      code_exit_0 (.inl rfl) rfl
/-- Reuse the exit transition while carrying a role's additional live registers. -/
theorem exit_step_with_frame (mode : SafetyMode) (L : Launch) (g : Nat) (s : ExitSite)
    {Frame : ExitSite → TState → Prop} {Inv : ExitSite → Prop}
    (h : SiteMachine.FrameStep (exitMachine mode L g) Frame Inv s) :
    ((exitMachine mode L g).withFrame Frame Inv).StepAt s :=
  SiteMachine.sub_stepAt_self (exit_step mode L g s) h

end Exit
end
end PTX.Kernels.Fp16Gemm8192.Proof.ClcExitV5
