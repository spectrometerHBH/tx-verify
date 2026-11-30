-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmaCopy.Proof.Contracts
import Kernels.TmaCopy.Proof.Cert
import Lemmas.V5.ThreadKit
import Lemmas.Kernel.Frame
import Lemmas.Kernel.Bound
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.SiteStep
import Tactics.ExecRun

public section

/-! # `tma_copy`: Pure-PCC v5.2 thread refinement (`Ref/Thread.lean`)

Certifies the opening local runs, wait-loop branch, and all 8 event sites directly against
`Cert.lean`'s semantic register anchors, O(N) site table, and O(N) basic-block paths using
`pcc_run` and `Lemmas.V5.SiteStep`, and exports `thread_facts : ThreadFacts pcs L A B X`. -/

namespace PTX.Kernels.TmaCopy.Proof
open PTX PTX.Proof PTX.Flow PTX.V5
open PTX.V5.Cert hiding At Holds

-- ExecRun quotes these names without importing their definitions.
open Lean in
local macro_rules
  | `(tactic| simp only [$lemmas,*]) => do
    let resolve : Syntax → Option Syntax
      | term@(.ident _ _ name []) =>
        if name.hasMacroScopes &&
            [`PTX.Proof.b32, `PTX.Proof.b64].contains name.eraseMacroScopes then
          some (mkIdentFrom term name.eraseMacroScopes)
        else none
      | _ => none
    let args := lemmas.elemsAndSeps
    unless args.any (fun arg => (arg.find? (resolve · |>.isSome)).isSome) do
      Macro.throwUnsupported
    let resolved := ⟨args.map (Syntax.replaceM (m := Id) resolve)⟩
    `(tactic| simp only [$resolved,*])

noncomputable section

/-- Concrete site PCs anchored to `Cert.lean`. -/
def pcs : SitePcs where
  init := pc_mbarInit_0
  fence := pc_fence_0
  arrive := pc_mbarArrive_0
  bulk := pc_bulkCopy_0
  wait := pc_mbarWait_0
  load := pc_load_0
  store := pc_store_0
  exit := pc_exit_0

private def pcsVal : SitePcs :=
  ⟨pc_mbarInit_0, pc_fence_0, pc_mbarArrive_0, pc_bulkCopy_0,
   pc_mbarWait_0, pc_load_0, pc_store_0, pc_exit_0⟩

private theorem pcs_eq : pcs = pcsVal := rfl

/-- **The kernel's poll is a canonical spin**: it heads a self loop whose branch alone reads its
predicate. -/
private theorem spin : ∃ exit, kernel.CanonicalSpin pcsVal.wait exit :=
  ⟨_, PTX.V5.Domain.canonicalSpin_of_selfLoop code_mbarWait_0
    (codeTable_at path_entry_2_ok (i := 0) rfl)
    (by decide) (by decide) (by decide +kernel) (by unfold Kernel.SpinPred; decide +kernel)⟩

private def facts (L : Launch) (A B : Nat) : Site → List (Nat × Value)
  | .init | .fence | .arrive | .bulk =>
    [(reg_mbarInit_0_addr, b32 (L.sharedBase + 16)),
     (reg_bulkCopy_0_addr0, b32 L.sharedBase),
     (reg_bulkCopy_0_addr1, b64 A),
     (reg_store_0_addr, b64 B)]
  | .wait =>
    [(reg_mbarInit_0_addr, b32 (L.sharedBase + 16)),
     (reg_bulkCopy_0_addr0, b32 L.sharedBase),
     (reg_store_0_addr, b64 B)]
  | .load => [(reg_bulkCopy_0_addr0, b32 L.sharedBase), (reg_store_0_addr, b64 B)]
  | .store v => [(reg_load_0_dst, v), (reg_store_0_addr, b64 B)]
  | .exit => []

private def next : Site → Event → Option (Option Site)
  | .init, _ => some (some .fence)
  | .fence, _ => some (some .arrive)
  | .arrive, _ => some (some .bulk)
  | .bulk, _ => some (some .wait)
  | .wait, e => match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then .load else .wait))
    | _ => none
  | .load, e => match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => some (some (.store v))
      | .error _ => none
    | _ => none
  | .store _, e => match e.kind with
    | .wr .. => some (some .exit)
    | _ => none
  | .exit, _ => none

private def code (L : Launch) (A B g : Nat) : Code kernel [] L g where
  D := Site
  init := if g = 0 then .init else .exit
  pc := pcsVal.pc
  facts := facts L A B
  inv := fun _ => True
  next := next

variable {L : Launch} {A B : Nat} {x : Value} {mem0 : Mem0} {g : Nat}

private theorem thread_lt_block (hpre : Pre L A B x mem0) (hg : g < L.threads) : g < L.block := by
  have := hpre.grid; unfold Launch.threads at hg; rw [this] at hg; omega

private theorem trunc32_ofNat_lt {n : Nat} (hn : n < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  have h64 : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h64]

private theorem trunc64_idem (v : BitVec 64) : truncBits 64 v = v := by
  apply BitVec.eq_of_toNat_eq; simp [truncBits, Nat.mod_eq_of_lt v.isLt]

private theorem start (hpre : Pre L A B x mem0) (hg : g < L.threads) :
    ∃ t, Relation.ReflTransGen (Tau kernel [] L g) {} t ∧
      At t (pcsVal.pc (code L A B g).init) (facts L A B (code L A B g).init) := by
  have hgb := thread_lt_block hpre hg
  have htid := Launch.oneDim_tidOf hpre.oneDimLaunch.1 g
  have hg32 : g < 2 ^ 32 := by have := hpre.block.2; omega
  have hg64 : g < 2 ^ 64 := by omega
  have hsr : sregValue L g { name := .tid, dim := some .x } = some g := by
    simp [sregValue, htid, Nat.mod_eq_of_lt hgb, Dim3.get]
  have hcmp : (toSigned 32 (truncBits 32 (BitVec.ofNat 64 g)) =
      toSigned 32 (truncBits 32 (BitVec.ofInt 64 0))) ↔ g = 0 := by
    rw [trunc32_ofNat_lt hg32,
      show truncBits 32 (BitVec.ofInt 64 0) = 0#64 by decide]
    simp only [toSigned, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg64, Nat.mod_eq_of_lt hg32]
    split_ifs <;> omega
  by_cases hg0 : g = 0
  · subst hg0
    have hS := hpre.sharedRange
    have hev : ∃ t', execPath [] L 0 (path_entry_0 ++ path_entry_1) {} = some t' ∧
        At t' (pcsVal.pc .init) (facts L A B .init) := by
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · dsimp only [path_entry_0, path_entry_1]
        pcc_run [hsr, hpre.param0, hpre.param1]
      · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        simp only [facts, Holds, toRegs, b32, b64, trunc64_idem,
          trunc32_ofNat_lt (by omega : L.sharedBase + 16 < 2 ^ 32),
          trunc32_ofNat_lt (by omega : L.sharedBase < 2 ^ 32), Nat.add_zero]
        trivial
    obtain ⟨t', hev, hAt⟩ := hev
    have hrun := runPath_generic (checkCodeTable_append path_entry_0_ok path_entry_1_ok) hev
    exact ⟨t', V5.Core.run_rtg hrun, by simpa [code] using hAt⟩
  · have hne : toSigned 32 (truncBits 32 (BitVec.ofNat 64 g)) ≠
        toSigned 32 (truncBits 32 (BitVec.ofInt 64 0)) := mt hcmp.mp hg0
    have hev : ∃ t', execPath [] L g path_entry_0 {} = some t' ∧
        At t' (pcsVal.pc .exit) (facts L A B .exit) := by
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · dsimp only [path_entry_0]
        rw [PTX.V5.Cert.init_tstate_toRegs]
        pcc_step [hsr]; pcc_step [hsr]
        apply execPath_step rfl (execInstr_guarded_take rfl
          (by simp only [PTX.V5.Tactics.reduceToRegs]
              exact congrArg (some ∘ Value.pred) (decide_eq_true hne))
          rfl (by rw [execLocalA_nil, execLocal_bra]; rfl))
        rfl
      · exact ⟨rfl, rfl, rfl, rfl, trivial⟩
    obtain ⟨t', hev, hAt⟩ := hev
    have hrun := runPath_generic path_entry_0_ok hev
    exact ⟨t', V5.Core.run_rtg hrun, by simpa [code, hg0] using hAt⟩

private theorem site_ok (s : Site) : ∃ ins, kernel.code[pcsVal.pc s]? = some ins ∧
    ins.op.isLocal = false ∧ Code.GuardTrue (facts L A B s) ins.guard := by
  cases s with
  | init => exact checkSitesLinear_unguarded_at siteCert_ok (i := 0) rfl rfl _
  | fence => exact checkSitesLinear_unguarded_at siteCert_ok (i := 1) rfl rfl _
  | arrive => exact checkSitesLinear_unguarded_at siteCert_ok (i := 2) rfl rfl _
  | bulk => exact checkSitesLinear_unguarded_at siteCert_ok (i := 3) rfl rfl _
  | wait => exact checkSitesLinear_unguarded_at siteCert_ok (i := 4) rfl rfl _
  | load => exact checkSitesLinear_unguarded_at siteCert_ok (i := 5) rfl rfl _
  | store _ => exact checkSitesLinear_unguarded_at siteCert_ok (i := 6) rfl rfl _
  | exit => exact checkSitesLinear_unguarded_at siteCert_ok (i := 7) rfl rfl _

private theorem sound (hpre : Pre L A B x mem0) (hg : g < L.threads) : (code L A B g).Sound where
  start := by
    obtain ⟨t, hr, ht⟩ := start hpre hg
    exact ⟨t, hr, ht, trivial⟩
  steps := fun s => ⟨fun _ => site_ok s, fun {t e u} ins h _ hc hf => by
    have hS := hpre.sharedRange
    have hS16 := hpre.sharedAlign
    have hA := hpre.rangeA
    have hB := hpre.rangeB
    cases s with
    | init =>
      obtain ⟨rfl, ho⟩ := site_mbar_init hc code_mbarInit_0 h.2.2.2.2.1 (by omega)
        (by omega) (by decide) (by decide) hf
      cases ho
      exact .inl (.inr ⟨.fence, _, rfl, .refl, At.next h, trivial⟩)
    | fence =>
      obtain ⟨rfl, ho⟩ := site_fence_proxy hc code_fence_0 hf
      cases ho
      exact .inl (.inr ⟨.arrive, _, rfl, .refl, At.next h, trivial⟩)
    | arrive =>
      obtain ⟨_, _, rfl, ho⟩ := site_mbar_arrive hc code_mbarArrive_0 h.2.2.2.2.1
        (by omega) (by omega) (by decide) (by decide) hf
      cases ho
      exact .inl (.inr ⟨.bulk, _, rfl, .refl, At.next h, trivial⟩)
    | bulk =>
      obtain ⟨hm, hb, ha, hBreg, -⟩ := h.2.2.2.2
      obtain ⟨rfl, ho⟩ := site_cp_bulk_g2s hc code_bulkCopy_0 hb (by omega) ha (by omega)
        hm (by omega) (by omega) (by decide) (by decide) (by decide) hS16 hpre.alignA
        (by simp only [bulkRangeOk, bulkSpaceEnd]; omega) hf
      cases ho
      exact .inl (.inr ⟨.wait, _, rfl, .refl,
        ⟨by simp [PTX.next, h.1, code, pcsVal, SitePcs.pc], h.2.1, h.2.2.1, h.2.2.2.1,
          hm, hb, hBreg, trivial⟩, trivial⟩)
    | wait =>
      obtain ⟨hm, hb, hBreg, -⟩ := h.2.2.2.2
      obtain ⟨ok, _, _, rfl, hu⟩ := site_mbar_wait hc code_mbarWait_0 hm (by omega) (by omega)
        (by decide) hf
      obtain rfl := hu u rfl
      have hstate : PTX.next (setReg t reg_mbarWait_0_dst (.pred ok)) =
          ⟨pc_path_entry_2, toRegsOver [(reg_mbarWait_0_dst, .pred ok)] t.regs,
            t.cf, 0, [], none⟩ := by
        cases t with
        | mk pc regs cf sub acc fault =>
          have hpc : pc = pcsVal.wait := h.1
          have hsub : sub = 0 := h.2.1
          have hacc : acc = [] := h.2.2.1
          have hflt : fault = none := h.2.2.2.1
          subst hpc; subst hsub; subst hacc; subst hflt
          simp only [PTX.next, setReg, TState.mk.injEq, and_true]
          refine ⟨rfl, ?_⟩
          funext r
          simp only [toRegsOver, Function.update]
          split_ifs with hr <;> simp_all
      cases ok
      · have hev : ∃ t', execPath [] L g path_entry_2
            (PTX.next (setReg t reg_mbarWait_0_dst (.pred false))) = some t' ∧
            At t' (pcsVal.pc .wait) (facts L A B .wait) := by
          rw [hstate]
          apply Exists.intro
          refine ⟨?_, ?_⟩
          · dsimp only [path_entry_2]; pcc_run
          · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
            simp only [facts, Holds, PTX.V5.Tactics.reduceToRegsOver, hm, hb, hBreg, and_self]
        obtain ⟨t', hev, hAt'⟩ := hev
        exact .inl (.inr ⟨.wait, t', rfl, V5.Core.run_rtg (runPath_generic path_entry_2_ok hev),
          hAt', trivial⟩)
      · have hev : ∃ t', execPath [] L g path_entry_2
            (PTX.next (setReg t reg_mbarWait_0_dst (.pred true))) = some t' ∧
            At t' (pcsVal.pc .load) (facts L A B .load) := by
          rw [hstate]
          apply Exists.intro
          refine ⟨?_, ?_⟩
          · dsimp only [path_entry_2]; pcc_run
          · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
            simp only [facts, Holds, PTX.V5.Tactics.reduceToRegsOver, hb, hBreg, and_self]
        obtain ⟨t', hev, hAt'⟩ := hev
        exact .inl (.inr ⟨.load, t', rfl, V5.Core.run_rtg (runPath_generic path_entry_2_ok hev),
          hAt', trivial⟩)
    | load =>
      obtain ⟨hb, hBreg, -⟩ := h.2.2.2.2
      obtain ⟨bs, rfl, ho⟩ := site_load_shared hc code_load_0 (hsub := h.2.1) (hreg := hb)
        (ha := by omega) (hal := by change L.sharedBase % 4 = 0; omega) (hf := hf)
      cases ho
      cases hv : rebuild 3 bs with
      | error f =>
        exact .inr ⟨by simp [code, next, hv],
          Machine.dead_of_fault (f := f) (by simp [afterLoad, hv])⟩
      | ok v =>
        rw [afterLoad_ok h.2.1 h.2.2.1 hv]
        refine .inl (.inr ⟨.store v, _, by simp [code, next, hv], .refl, ?_, trivial⟩)
        refine ⟨by simp [h.1, code, pcsVal, SitePcs.pc], rfl, rfl, h.2.2.2.1, ?_⟩
        simp [code, facts, Holds, setReg, Function.update, hBreg]
    | store v =>
      obtain ⟨hv, hBreg, -⟩ := h.2.2.2.2
      rcases site_store_global hc code_store_0 (hsub := h.2.1) (hreg := hBreg)
          (ha := by omega) (hal := hpre.alignB) (hv := hv) (hf := hf) with
        ⟨v', -, rfl, ho⟩ | ⟨f, -, rfl, ho⟩
      · cases ho
        exact .inl (.inr ⟨.exit, _, by simp [code, next], .refl,
          ⟨by simp [afterStore, h.2.1, h.1]; rfl, by simp [afterStore, h.2.1]; rfl,
            h.2.2.1, h.2.2.2.1, trivial⟩, trivial⟩)
      · cases ho
    | exit => exact (site_ret_succ hc code_exit_0 hf).elim⟩

section
variable {t : TState} (hpre : Pre L A B x mem0)
include hpre

private theorem tmpl_init (h : At t (pcsVal.pc .init) (facts L A B .init)) :
    (code L A B 0).tmpl (some .init) t = .mbInit (mbar L.sharedBase) 1 (PTX.next t) := by
  have hS := hpre.sharedRange; have hA16 := hpre.sharedAlign
  simp only [Code.tmpl, code, SitePcs.pc, pcsVal, kernel, code_mbarInit_0]
  simpa [mbar, Nat.zero_div] using tmpl_mbar_init (A := []) (L := L) (g := 0) code_mbarInit_0
    code_mbarInit_0 h.2.2.2.2.1 (by omega) (by omega) (by decide) (by decide)

omit hpre in
private theorem tmpl_fence :
    (code L A B 0).tmpl (some .fence) t =
      .fenceProxy (.async (some (.shared .cta))) none (PTX.next t) := by
  simp only [Code.tmpl, code, SitePcs.pc, pcsVal, kernel, code_fence_0]
  exact tmpl_fence_proxy code_fence_0 code_fence_0

private theorem tmpl_arrive (h : At t (pcsVal.pc .arrive) (facts L A B .arrive)) :
    (code L A B 0).tmpl (some .arrive) t = .arrive (mbar L.sharedBase) 16 (PTX.next t) := by
  have hS := hpre.sharedRange; have hA16 := hpre.sharedAlign
  simp only [Code.tmpl, code, SitePcs.pc, pcsVal, kernel, code_mbarArrive_0, instr_mbarArrive_0,
    eventTmpl, widenMbarScope]
  exact (V5.Core.tma_arrive (n := 16) h.2.2.2.2.1 (by omega) (by omega) (by decide)).trans
    (by simp [mbar, Nat.zero_div])

private theorem tmpl_bulk (h : At t (pcsVal.pc .bulk) (facts L A B .bulk)) :
    (code L A B 0).tmpl (some .bulk) t =
      .copy (bulkSpec { loc := gA A, size := 16 } { loc := buf L.sharedBase, size := 16 }
        (.mbarrier (mbar L.sharedBase)) .whole none) (PTX.next t) := by
  have hS := hpre.sharedRange; have hS16 := hpre.sharedAlign; have hA := hpre.rangeA
  obtain ⟨hm, hb, ha, -⟩ := h.2.2.2.2
  simp only [Code.tmpl, code, SitePcs.pc, pcsVal, kernel, code_bulkCopy_0]
  simpa [mbar, buf, gA, Nat.zero_div] using tmpl_cp_bulk_g2s (A := []) (L := L) (g := 0)
    code_bulkCopy_0 code_bulkCopy_0 hb (by omega) ha (by omega) hm (by omega) (by omega)
    (by decide) (by decide) (by decide) hS16 hpre.alignA
    (by simp only [bulkRangeOk, bulkSpaceEnd]; omega)

private theorem tmpl_wait (h : At t (pcsVal.pc .wait) (facts L A B .wait)) :
    (code L A B 0).tmpl (some .wait) t =
      .wait (mbar L.sharedBase) 0
        (fun ok => PTX.next (setReg t reg_mbarWait_0_dst (.pred ok))) := by
  have hS := hpre.sharedRange; have hA16 := hpre.sharedAlign
  simp only [Code.tmpl, code, SitePcs.pc, pcsVal, kernel, code_mbarWait_0, instr_mbarWait_0,
    eventTmpl, widenMbarScope]
  rw [V5.Core.tma_tryWait h.2.2.2.2.1 (by omega) (by omega), Nat.zero_div]; rfl

private theorem tmpl_load (h : At t (pcsVal.pc .load) (facts L A B .load)) :
    (code L A B 0).tmpl (some .load) t =
      .read { loc := buf L.sharedBase, size := 4 } (afterLoad t [reg_load_0_dst]) := by
  have hS := hpre.sharedRange; have hA16 := hpre.sharedAlign
  simp only [Code.tmpl, code, SitePcs.pc, pcsVal, kernel, code_load_0]
  simpa [buf, Nat.zero_div, DType.width] using tmpl_load_shared (A := []) (L := L) (g := 0)
    code_load_0 code_load_0 (hsub := h.2.1) (hreg := h.2.2.2.2.1) (ha := by omega)
    (hal := by change L.sharedBase % 4 = 0; omega)

private theorem tmpl_store {v : Value} (h : At t (pcsVal.pc (.store v)) (facts L A B (.store v))) :
    (code L A B 0).tmpl (some (.store v)) t =
      match storeValue 32 v with
      | .error f => .ub f
      | .ok v' => .write { loc := gB B, size := 4 } v'.toBytes
          (afterStore t [.reg reg_load_0_dst]) := by
  obtain ⟨hv, hBreg, -⟩ := h.2.2.2.2; have hB := hpre.rangeB
  simp only [Code.tmpl, code, SitePcs.pc, pcsVal, kernel, code_store_0]
  rw [tmpl_store_global (A := []) (L := L) (g := 0) code_store_0 code_store_0
    (hsub := h.2.1) (hreg := hBreg) (ha := by omega) (hal := hpre.alignB) (hv := hv)]
  rfl

end

private theorem tmpl_exit {t : TState} : (code L A B g).tmpl (some .exit) t = .exit := by
  simp only [Code.tmpl, code, SitePcs.pc, pcsVal, kernel, code_exit_0]
  exact tmpl_ret code_exit_0 code_exit_0

private abbrev refStateAt (L : Launch) (A B : Nat) (X : Execution) (g k : Nat) :
    Option (Option Site) :=
  Frame.stateAt (code L A B) X g k

private theorem along_zero {s : Site} {pre : List Event} (h : Along pcsVal L A B g s pre) :
    s ≠ .exit → g = 0 := by
  cases s <;> first | exact fun hs => absurd rfl hs | exact fun _ => h.1

private theorem site_tmpl (hpre : Pre L A B x mem0) {s : Site} {t : TState} {pre : List Event}
    (hJ : Along pcsVal L A B g s pre) (hat : (code L A B g).AtD s t) :
    SiteTmpl L A B s ((code L A B g).tmpl (some s) t) := by
  cases s with
  | exit => exact tmpl_exit
  | store v =>
    obtain ⟨rfl, -, bs, -, hv, hl⟩ := hJ
    have hb := rebuild_bytes_of_length hv hl
    rw [tmpl_store hpre hat, storeValue_of_bytes (by rw [hb])]
    exact .inl ⟨hb, _, rfl⟩
  | _ =>
    obtain rfl := along_zero hJ nofun
    first
      | exact ⟨_, tmpl_init hpre hat⟩
      | exact ⟨_, tmpl_fence⟩
      | exact ⟨_, tmpl_arrive hpre hat⟩
      | exact ⟨_, tmpl_bulk hpre hat⟩
      | exact ⟨_, tmpl_wait hpre hat⟩
      | exact ⟨_, tmpl_load hpre hat⟩

private theorem event_of_tmpl {s : Site} {m : Tmpl} {e : Event} {o : Option TState}
    (hm : SiteTmpl L A B s m) (hf : Fires (pcsVal.pc s) m e o) : SiteEvent pcsVal L A B s e := by
  cases s with
  | init => obtain ⟨u, rfl⟩ := hm; exact hf.1
  | fence => obtain ⟨u, rfl⟩ := hm; exact hf.1
  | arrive => obtain ⟨u, rfl⟩ := hm; exact hf.1
  | bulk => obtain ⟨u, rfl⟩ := hm; exact hf.1
  | wait => obtain ⟨k, rfl⟩ := hm; obtain ⟨ok, he, -⟩ := hf; exact ⟨ok, he⟩
  | load => obtain ⟨k, rfl⟩ := hm; obtain ⟨bs, -, he, -⟩ := hf; exact ⟨bs, he⟩
  | store v =>
    rcases hm with ⟨hv, u, rfl⟩ | ⟨hv, f, rfl⟩
    · exact .inl ⟨hv, hf.1⟩
    · exact .inr ⟨hv, f, hf.1⟩
  | exit => subst hm; exact hf.1

private theorem site_event (hpre : Pre L A B x mem0) {s : Site} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} {pre : List Event} (hJ : Along pcsVal L A B g s pre)
    (hat : (code L A B g).AtD s t) (hc : kernel.code[pcsVal.pc s]? = some ins)
    (hf : Fires (pcsVal.pc s) (eventTmpl [] L g t ins.op) e o) : SiteEvent pcsVal L A B s e := by
  have hm := site_tmpl hpre hJ hat
  simp only [Code.tmpl, code, hc] at hm
  exact event_of_tmpl hm hf

private theorem along_step (hpre : Pre L A B x mem0) {s s' : Site} {pre : List Event} {e : Event}
    {t : TState} {ins : Instr} {o : Option TState} (hJ : Along pcsVal L A B g s pre)
    (hat : (code L A B g).AtD s t) (hc : kernel.code[pcsVal.pc s]? = some ins)
    (hf : Fires (pcsVal.pc s) (eventTmpl [] L g t ins.op) e o) (hn : next s e = some (some s')) :
    Along pcsVal L A B g s' (pre ++ [e]) := by
  have hev := site_event hpre hJ hat hc hf
  cases s with
  | init => obtain ⟨h0, rfl⟩ := hJ; cases hn; rw [hev]; exact ⟨h0, rfl⟩
  | fence => obtain ⟨h0, rfl⟩ := hJ; cases hn; rw [hev]; exact ⟨h0, rfl⟩
  | arrive => obtain ⟨h0, rfl⟩ := hJ; cases hn; rw [hev]; exact ⟨h0, rfl⟩
  | bulk => obtain ⟨h0, rfl⟩ := hJ; cases hn; rw [hev]; exact ⟨h0, 0, by simp [issue]⟩
  | wait =>
    obtain ⟨h0, n, rfl⟩ := hJ
    obtain ⟨ok, rfl⟩ := hev
    cases ok
    · simp only [next, waitE] at hn; cases hn; exact ⟨h0, n + 1, by simp [List.replicate_succ']⟩
    · simp only [next, waitE] at hn; cases hn; exact ⟨h0, n, rfl⟩
  | load =>
    have hm := site_tmpl hpre hJ hat
    simp only [Code.tmpl, code, hc] at hm
    obtain ⟨k, hm⟩ := hm
    rw [hm] at hf
    obtain ⟨bs, hl, he, -⟩ := hf
    obtain ⟨h0, n, rfl⟩ := hJ
    obtain ⟨bs', rfl⟩ := hev
    obtain rfl : bs = bs' := by
      simp only [rdE, Event.mk.injEq, Kind.rd.injEq] at he; exact he.2.2.symm
    simp only [next, rdE] at hn
    split at hn
    · rename_i v hv; cases hn; exact ⟨h0, n, bs, by simp, hv, hl⟩
    · cases hn
  | store v =>
    obtain ⟨h0, n, bs, rfl, hv, -⟩ := hJ
    rcases hev with ⟨hb, rfl⟩ | ⟨-, f, rfl⟩
    · simp only [next, wrE] at hn; cases hn; exact .inr ⟨h0, n, bs, v, by simp, hv, hb⟩
    · simp [next] at hn
  | exit => simp [next] at hn

variable {X : Execution}

private theorem along (hpre : Pre L A B x mem0) (hX : Consistent L kernel [] mem0 X)
    (hg : g < L.threads) {k : Nat} {s : Site} (hσ : refStateAt L A B X g k = some (some s)) :
    Along pcsVal L A B g s ((X.tr g).take k) := by
  have htr := Frame.trace (C := code L A B) (fun _ h => sound hpre h) hX hg
  refine Code.run_inv (sound hpre hg) htr (Along pcsVal L A B g) ?_ ?_ k s hσ
  · show Along pcsVal L A B g (if g = 0 then .init else .exit) []
    split_ifs with hg0
    · exact ⟨hg0, rfl⟩
    · exact .inl ⟨hg0, rfl⟩
  · intro s s' pre e t ins o hJ hat _ hc hf hn
    exact along_step hpre hJ hat hc hf hn

private theorem next_ne (s : Site) (e : Event) : next s e ≠ some none := by
  cases s <;> simp only [next] <;> (repeat' split) <;> simp

private theorem tracked : Frame.Tracked (code L A B) X :=
  Frame.tracked_of_next fun _ s e => next_ne s e

private theorem event (hpre : Pre L A B x mem0) (hX : Consistent L kernel [] mem0 X) {k : Nat}
    {e : Event} {s : Site} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : refStateAt L A B X g k = some (some s)) : SiteEvent pcsVal L A B s e := by
  have hC : ∀ g < L.threads, (code L A B g).Sound := fun _ h => sound hpre h
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site hC hX he hσ
  exact site_event hpre (along hpre hX hg hσ) hat hc hf

private theorem end_last (hX : Consistent L kernel [] mem0 X) (hg : g < L.threads) {i : Nat}
    {e : Event} (he : X.get (g, i) = some e) (hk : Flow.Ends e) : i + 1 = (X.tr g).length := by
  obtain ⟨o, hr⟩ := hX.thr g hg
  exact Flow.Run.end_last hr he hk

private theorem dead (hpre : Pre L A B x mem0) (hX : Consistent L kernel [] mem0 X) {k : Nat}
    {e : Event} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : refStateAt L A B X g k = none) : ∃ pc f bs, e = ⟨pc, .ub f⟩ ∧ 0 < k ∧
      X.get (g, k - 1) = some (rdE pcsVal L.sharedBase bs) ∧
      ∀ v, rebuild 3 bs = .ok v → v.bytes ≠ 4 := by
  have hC : ∀ g < L.threads, (code L A B g).Sound := fun _ h => sound hpre h
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨i, s, hi, hs, hs'⟩ := Frame.first_stop tracked hg hσ
  obtain ⟨ei, hei⟩ : ∃ ei, X.get (g, i) = some ei :=
    ⟨_, List.getElem?_eq_getElem (show i < (X.tr g).length by omega)⟩
  have hn : next s ei = none := by rw [Frame.stateAt_succ hei, hs] at hs'; exact hs'
  have hlast : ¬ Flow.Ends ei := fun hend => by have := end_last hX hg hei hend; omega
  have hev := event hpre hX hg hei hs
  obtain ⟨bs, rfl, hbad⟩ : ∃ bs, ei = rdE pcsVal L.sharedBase bs ∧
      ∀ v, rebuild 3 bs = .ok v → False := by
    cases s with
    | wait => obtain ⟨ok, rfl⟩ := hev; simp [next, waitE] at hn
    | load => obtain ⟨bs, rfl⟩ := hev; refine ⟨bs, rfl, fun v hv => ?_⟩; simp [next, rdE, hv] at hn
    | store v =>
      rcases hev with ⟨-, rfl⟩ | ⟨-, f, rfl⟩
      · simp [next, wrE] at hn
      · exact absurd (.inl ⟨f, rfl⟩) hlast
    | exit => subst hev; exact absurd (.inr rfl) hlast
    | _ => simp [next] at hn
  have hi1 : i + 1 ≤ k := hi
  obtain ⟨e1, he1⟩ : ∃ e1, X.get (g, i + 1) = some e1 :=
    ⟨_, List.getElem?_eq_getElem (show i + 1 < (X.tr g).length by omega)⟩
  obtain ⟨pc, f, rfl⟩ : ∃ pc f, e1 = ⟨pc, .ub f⟩ := by
    rcases Frame.fired hC hX he1 with ⟨σ, o, hσ1, -⟩ | ⟨-, h⟩
    · rw [hs'] at hσ1; cases hσ1
    · exact h
  have hend := end_last hX hg he1 (.inl ⟨f, rfl⟩)
  obtain rfl : k = i + 1 := by omega
  rw [he1] at he; cases he
  exact ⟨pc, f, bs, rfl, by omega, by simpa using hei, fun v hv _ => hbad v hv⟩

private theorem fire (hpre : Pre L A B x mem0) (hX : Consistent L kernel [] mem0 X) {s : Site}
    {t : TState} (hg : g < L.threads) (hσ : refStateAt L A B X g (X.tr g).length = some (some s))
    (hrun : Run kernel [] L g {} (X.tr g) (some t)) :
    ∃ t1 m, Relation.ReflTransGen (Tau kernel [] L g) t t1 ∧ t1.pc = pcsVal.pc s ∧
      out kernel [] L g t1 = .ev m ∧ SiteTmpl L A B s m := by
  have hC : ∀ g < L.threads, (code L A B g).Sound := fun _ h => sound hpre h
  obtain ⟨t1, ins, hl, hat, -, hc, hout⟩ := Frame.end_at hC hg hrun hσ
  have hc' : kernel.code[pcsVal.pc s]? = some ins := hc
  have hm := site_tmpl hpre (along hpre hX hg hσ) hat
  simp only [Code.tmpl, code, hc'] at hm
  exact ⟨t1, _, hl, hat.1, hout, hm⟩

private def siteRank : Site → Nat
  | .init => 8 | .fence => 7 | .arrive => 6 | .bulk => 5 | .wait => 4 | .load => 3
  | .store _ => 2 | .exit => 1

private theorem rank_step {d d' : Site} {e : Event} (hn : next d e = some (some d')) :
    siteRank d' + (if e.counts then 1 else 0) ≤ siteRank d := by
  have hc : (if e.counts then 1 else 0) ≤ 1 := by split <;> omega
  obtain ⟨pc, k⟩ := e
  cases d with
  | wait =>
    cases k <;> simp only [next] at hn <;> try cases hn
    rename_i ok _ _
    cases ok <;> simp [siteRank, Event.counts]
  | load =>
    simp only [next] at hn
    split at hn
    · split at hn
      · cases hn; simp only [siteRank]; omega
      · cases hn
    · cases hn
  | store v =>
    simp only [next] at hn
    split at hn
    · cases hn; simp only [siteRank]; omega
    · cases hn
  | exit => simp [next] at hn
  | _ => cases hn; simp only [siteRank]; omega

/-- **The thread facts of a consistent execution.** -/
def thread_facts (hpre : Pre L A B x mem0) (hX : Consistent L kernel [] mem0 X) :
    ThreadFacts pcs L A B X := by
  rw [pcs_eq]
  exact
    { stateAt := refStateAt L A B X
      spin := spin
      tracked := tracked
      state_cases := fun he => by
        rcases Frame.fired (fun _ h => sound hpre h) hX he with ⟨σ, _, hσ, -⟩ | ⟨hσ, -⟩
        · cases σ with
          | none => exact absurd hσ (tracked _ _ (Frame.lt_of_get hX he))
          | some s => exact .inl ⟨s, hσ⟩
        · exact .inr hσ
      event := fun hg he hσ => event hpre hX hg he hσ
      along := fun hg _ hσ => along hpre hX hg hσ
      dead := fun hg he hσ => dead hpre hX hg he hσ
      end_dead := fun {g} _ hg hrun hσ => by
        have hne : X.tr g ≠ [] := by
          rintro hnil
          rw [refStateAt, hnil, List.length_nil, Frame.stateAt_zero] at hσ
          cases hσ
        exact ⟨hne, Frame.end_dead (fun _ h => sound hpre h) hg hrun hσ⟩
      fire := fun hg hσ hrun => fire hpre hX hg hσ hrun
      count_le := fun g hg => by
        have h := Frame.count_le (C := code L A B) (fun _ h => sound hpre h) hX hg tracked
          siteRank (fun _ => false) 0 (fun _ _ _ _ _ _ _ hn => by simpa using rank_step hn)
        have hr : siteRank (code L A B g).init ≤ 8 := by
          show siteRank (if g = 0 then .init else .exit) ≤ 8
          split <;> simp [siteRank]
        simp only [Nat.zero_mul, Nat.add_zero] at h
        omega }

end

end PTX.Kernels.TmaCopy.Proof
