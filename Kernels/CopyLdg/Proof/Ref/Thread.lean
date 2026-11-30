-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.CopyLdg.Proof.Contracts
import Kernels.CopyLdg.Proof.Cert
import Tactics.ExecRun
import Lemmas.V5.SiteStep
import Lemmas.V5.ThreadKit
import Lemmas.Async.NcReadOnly

public section

/-! # `copy_ldg`: Pure-PCC v5.2 reflective thread layer -/

namespace PTX.Kernels.CopyLdg.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Tactics
open PTX.V5.Cert hiding At Holds

local notation "Nc" => [Assumptions.ncInput]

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

private theorem execLocalA_nc {L : Launch} {g : Nat} {t : TState} {op : Op} :
    execLocalA Nc L g t op = execLocal L g t op := rfl

private inductive Site | load | store (v : Value) | exit

private def Site.pc : Site → Nat | .load => pc_load_0 | .store _ => pc_store_0 | .exit => pc_exit_0

private def facts (A B g : Nat) : Site → List (Nat × Value)
  | .load => [(reg_load_0_addr, b64 (A + 4 * g)),
              (reg_store_0_addr_lhs, b64 B), (reg_store_0_addr_rhs, b64 (4 * g))]
  | .store v => [(reg_store_0_val, v), (reg_store_0_addr, b64 (B + 4 * g))]
  | .exit => []

private def next : Site → Event → Option (Option Site)
  | .load, e => match e.kind with
    | .nc _ bs => match rebuild 3 bs with | .ok v => some (some (.store v)) | .error _ => none
    | _ => none
  | .store _, e => match e.kind with | .wr .. => some (some .exit) | _ => none
  | .exit, _ => none

private def code (L : Launch) (A B N g : Nat) : Code kernel Nc L g where
  D := Site; init := if g < N then .load else .exit; pc := Site.pc; facts := facts A B g
  inv := fun | .exit => True | _ => g < N; next := next

variable {L : Launch} {A B N : Nat} {x : Nat → Value} {mem0 : Mem0} {g : Nat}

private theorem trunc64_idem (y : BitVec 64) : truncBits 64 y = y :=
  BitVec.eq_of_toNat_eq (by simp [truncBits, Nat.mod_eq_of_lt y.isLt])

private theorem start (hpre : Pre L A B N x mem0) (hg : g < L.threads) :
    ∃ t, Relation.ReflTransGen (Tau kernel Nc L g) {} t ∧
      At t (code L A B N g).init.pc (facts A B g (code L A B N g).init) := by
  obtain ⟨hs3, hs2, hs1, -⟩ := sregValue_oneDim hpre.oneDimLaunch.1 g
  have hg32 : g < 2 ^ 32 := by have := hpre.threads32; omega
  have hN32 := hpre.n32
  have hmad : truncBits 32 (truncBits 32 (BitVec.ofNat 64 (g / L.block)) *
      truncBits 32 (BitVec.ofNat 64 L.block) + truncBits 32 (BitVec.ofNat 64 (g % L.block))) =
      BitVec.ofNat 64 g := by rw [trunc_mad, Nat.div_add_mod' g L.block, Nat.mod_eq_of_lt hg32]
  have hcmp : decide ((truncBits 32 (BitVec.ofNat 64 N)).toNat ≤
      (truncBits 32 (BitVec.ofNat 64 g)).toNat) = decide (N ≤ g) := by
    rw [truncBits_ofNat hg32 (by decide), truncBits_ofNat hN32 (by decide)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show g < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show N < 2 ^ 64 by omega)]
  by_cases hgN : g < N
  · have hdec : decide (N ≤ g) = false := decide_eq_false (by omega)
    have hrA := hpre.rangeA; have h4 : (truncBits 32 (4#64 : BitVec 64)).toNat = 4 := by decide
    have ⟨t', hev, hAt⟩ : ∃ t', execPath Nc L g (path_entry_0 ++ path_entry_1) {} = some t' ∧
        At t' pc_load_0 (facts A B g .load) := by
      refine ⟨_, by pcc_run [execLocalA_nc, hpre.param0, hpre.param1, hpre.param2,
        hs1, hs2, hs3, hmad, hcmp, hdec, trunc64_idem], rfl, rfl, rfl, rfl, ?_⟩
      simp [facts, Holds, reg_load_0_addr, reg_store_0_addr_lhs, reg_store_0_addr_rhs,
        b64, truncBits_ofNat hg32 (by decide)]
      refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
      · simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show A < 2 ^ 64 by omega), h4]; omega
      · simp only [BitVec.toNat_ofNat, h4]; omega
    have hrun := runPath_generic (checkCodeTable_append path_entry_0_ok path_entry_1_ok) hev
    exact ⟨t', V5.Core.run_rtg hrun,
      by simpa [code, hgN] using (show At t' Site.load.pc _ from hAt)⟩
  · have hdec : decide (N ≤ g) = true := decide_eq_true (by omega)
    have ⟨t', hev, hAt⟩ : ∃ t', execPath Nc L g path_entry_0 {} = some t' ∧
        At t' pc_exit_0 (facts A B g .exit) :=
      ⟨_, by pcc_run [execLocalA_nc, hpre.param0, hpre.param1, hpre.param2,
        hs1, hs2, hs3, hmad, hcmp, hdec, trunc64_idem], rfl, rfl, rfl, rfl, trivial⟩
    have hrun := runPath_generic path_entry_0_ok hev
    exact ⟨t', V5.Core.run_rtg hrun,
      by simpa [code, hgN] using (show At t' Site.exit.pc _ from hAt)⟩

private def SiteStep (A B g : Nat) (t : TState) (e : Event) (o : Option TState) : Site → Prop
  | .load => ∃ bs, e = ⟨pc_load_0, .nc (accA A g) bs⟩ ∧ o = some (afterLoad t [reg_load_0_dst] bs)
  | .store v =>
    (∃ w, storeValue 32 v = .ok w ∧ e = ⟨pc_store_0, .wr (accB B g) w.toBytes⟩ ∧
      o = some (afterStore t [.reg reg_store_0_val])) ∨
    (∃ f, storeValue 32 v = .error f ∧ e = ⟨pc_store_0, .ub f⟩ ∧ o = none)
  | .exit => e = ⟨pc_exit_0, .exit⟩ ∧ o = none

private theorem site_step (hpre : Pre L A B N x mem0) {s : Site} {t : TState} {e : Event}
    {o : Option TState} {ins : Instr} (hat : (code L A B N g).AtD s t)
    (hinv : (code L A B N g).inv s) (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Nc L g t ins.op) e o) : SiteStep A B g t e o s := by
  have h : At t s.pc (facts A B g s) := hat
  have hrA := hpre.rangeA; have haA := hpre.alignA
  have hrB := hpre.rangeB; have haB := hpre.alignB
  cases s with
  | load =>
    have hgN : g < N := hinv
    exact site_load_nc hc code_load_0 (hsub := h.2.1) (hreg := h.2.2.2.2.1) (ha := by omega)
      (hal := by change (A + 4 * g) % 4 = 0; omega) (hA := by rw [h.1]; rfl) (hf := hf)
  | store v =>
    have hgN : g < N := hinv
    exact site_store_global hc code_store_0 (hsub := h.2.1) (hreg := h.2.2.2.2.2.1)
      (ha := by omega) (hal := by change (B + 4 * g) % 4 = 0; omega)
      (hv := h.2.2.2.2.1) (hf := hf)
  | exit => exact site_ret hc code_exit_0 hf

private def SiteEvent (A B g : Nat) : Site → Event → Prop
  | .load, e => ∃ bs, e = ⟨pc_load_0, .nc (accA A g) bs⟩
  | .store v, e => (∃ w, storeValue 32 v = .ok w ∧ e = ⟨pc_store_0, .wr (accB B g) w.toBytes⟩) ∨
      ∃ f, storeValue 32 v = .error f ∧ e = ⟨pc_store_0, .ub f⟩
  | .exit, e => e = ⟨pc_exit_0, .exit⟩

private theorem site_event (hpre : Pre L A B N x mem0) {s : Site} {t : TState} {e : Event}
    {o : Option TState} {ins : Instr} (hat : (code L A B N g).AtD s t)
    (hinv : (code L A B N g).inv s) (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Nc L g t ins.op) e o) : SiteEvent A B g s e := by
  have hs := site_step hpre hat hinv hc hf
  cases s with
  | load => obtain ⟨bs, rfl, -⟩ := hs; exact ⟨bs, rfl⟩
  | store _ => rcases hs with ⟨w, h, rfl, -⟩ | ⟨f, h, rfl, -⟩
               · exact .inl ⟨w, h, rfl⟩
               · exact .inr ⟨f, h, rfl⟩
  | exit => exact hs.1

private theorem sound (hpre : Pre L A B N x mem0) (hg : g < L.threads) :
    (code L A B N g).Sound where
  start := let ⟨t, hr, ht⟩ := start hpre hg
           ⟨t, hr, ht, by by_cases hgN : g < N <;> simp [code, hgN]⟩
  steps := fun s => ⟨fun _ => by
      cases s with
      | load => exact ⟨_, code_load_0, rfl, trivial⟩
      | store _ => exact ⟨_, code_store_0, rfl, trivial⟩
      | exit => exact ⟨_, code_exit_0, rfl, trivial⟩,
    fun {t e u} ins h hinv hc hf => by
    have hs := site_step hpre h hinv hc hf
    cases s with
    | load =>
      obtain ⟨bs, rfl, ho⟩ := hs; cases ho
      cases hv : rebuild 3 bs with
      | error f =>
        exact .inr ⟨by simp [code, next, hv],
          Machine.dead_of_fault (f := f) (by simp [afterLoad, hv])⟩
      | ok v =>
        rw [afterLoad_ok h.2.1 h.2.2.1 hv]
        have hlhs : t.regs reg_store_0_addr_lhs = some (b64 B) := h.2.2.2.2.2.1
        have hrhs : t.regs reg_store_0_addr_rhs = some (b64 (4 * g)) := h.2.2.2.2.2.2.1
        have ht1 : { setReg t reg_load_0_dst v with pc := t.pc + 1, sub := 0, acc := [] } =
            ⟨pc_path_load_0_to_store_0, toRegsOver [(reg_load_0_dst, v)] t.regs,
              t.cf, 0, [], none⟩ := by
          rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
          have hpc : pc = pc_load_0 := h.1; have hf0 : fault = none := h.2.2.2.1
          subst hpc hf0; rw [setReg_over]
        rw [ht1]
        have ⟨t', hev, hAt'⟩ : ∃ t',
            execPath Nc L g path_load_0_to_store_0
              ⟨pc_path_load_0_to_store_0, toRegsOver [(reg_load_0_dst, v)] t.regs,
                t.cf, 0, [], none⟩ = some t' ∧ At t' pc_store_0 (facts A B g (.store v)) := by
          refine ⟨_, by pcc_run [execLocalA_nc, hlhs, hrhs, trunc64_idem], rfl, rfl, rfl, rfl, ?_⟩
          simp [facts, Holds, reg_store_0_val, reg_store_0_addr, b64, BitVec.ofNat_add]
        have hrun := runPath_generic path_load_0_to_store_0_ok hev
        exact .inl (.inr ⟨.store v, t', by simp [code, next, hv], V5.Core.run_rtg hrun, hAt', hinv⟩)
    | store v =>
      rcases hs with ⟨w, -, rfl, ho⟩ | ⟨-, -, -, ho⟩
      · cases ho; exact .inl (.inr ⟨.exit, _, by simp [code, next], .refl,
          ⟨by simp [afterStore, h.2.1, h.1]; rfl, by simp [afterStore, h.2.1]; rfl,
            h.2.2.1, h.2.2.2.1, trivial⟩, trivial⟩)
      · cases ho
    | exit => cases hs.2⟩

private def Along (A B N g : Nat) : Site → List Event → Prop
  | .load, pre => g < N ∧ pre = []
  | .store v, pre => g < N ∧ ∃ bs, pre = [⟨pc_load_0, .nc (accA A g) bs⟩] ∧ rebuild 3 bs = .ok v
  | .exit, pre => (¬ g < N ∧ pre = []) ∨ (g < N ∧ ∃ bs v w,
      pre = [⟨pc_load_0, .nc (accA A g) bs⟩, ⟨pc_store_0, .wr (accB B g) w.toBytes⟩] ∧
      rebuild 3 bs = .ok v ∧ storeValue 32 v = .ok w)

private theorem along {X : Execution} (hpre : Pre L A B N x mem0)
    (hX : Consistent L kernel Nc mem0 X) (hg : g < L.threads) :
    ∀ k s, Frame.stateAt (code L A B N) X g k = some (some s) →
      Along A B N g s ((X.tr g).take k) := by
  refine Code.run_inv (sound hpre hg) (Frame.trace (C := code L A B N) (fun _ h => sound hpre h)
    hX hg) (Along A B N g) (by by_cases hgN : g < N <;> simp [code, Along, hgN]) ?_
  intro s s' pre e t ins o hJ hat hinv hc hf hn
  cases s with
  | load =>
    obtain ⟨hgN, rfl⟩ := hJ; obtain ⟨bs, rfl⟩ := site_event hpre hat hinv hc hf
    simp only [code, next] at hn; split at hn
    · cases hn; exact ⟨hgN, bs, rfl, ‹_›⟩
    · cases hn
  | store v =>
    obtain ⟨hgN, bs, rfl, hv⟩ := hJ
    rcases site_event hpre hat hinv hc hf with ⟨w, hsv, rfl⟩ | ⟨_, _, heq⟩
    · simp only [code, next] at hn; cases hn; exact .inr ⟨hgN, bs, v, w, rfl, hv, hsv⟩
    · rw [heq] at hn; simp [code, next] at hn
  | exit => simp [code, next] at hn

private theorem next_ne (s : Site) (e : Event) : next s e ≠ some none := by
  cases s <;> simp only [next] <;> (repeat' split) <;> simp

private theorem tracked {X : Execution} : Frame.Tracked (code L A B N) X :=
  Frame.tracked_of_next fun _ s e => next_ne s e

private def Ref : Site → Prop | .store v => v.bytes = 4 | _ => True

private def Expect : Site → Event → Prop
  | .load, e => ∀ a bs, e.kind = .nc a bs → ∃ v, rebuild 3 bs = .ok v ∧ v.bytes = 4
  | _, _ => True

private def frag (L : Launch) (A B N g : Nat) : Fragment kernel Nc L g :=
  ⟨code L A B N g, SiteEvent A B g, fun _ => .any, Ref, Expect⟩

private theorem frag_ok (hpre : Pre L A B N x mem0) (hg : g < L.threads) : (frag L A B N g).Ok :=
  frag_ok_of_always_tracked (sound hpre hg) (fun hat hinv hc hf => site_event hpre hat hinv hc hf)
    next_ne
    (fun {s e} _ hJ hE hev => by
      cases s with
      | load => obtain ⟨bs, rfl⟩ := hev; obtain ⟨v, hv, hb⟩ := hE _ bs rfl
                simp [code, next, hv, Ref, hb]
      | store _ => rcases hev with ⟨_, -, rfl⟩ | ⟨_, hsv, rfl⟩
                   · simp [code, next, Ref]
                   · exact absurd hJ (storeValue_error_bytes hsv)
      | exit => subst hev; simp [code, next, Ends])
    (fun {s e} _ hJ hev f => by
      cases s with
      | load => obtain ⟨_, rfl⟩ := hev; simp
      | store _ => rcases hev with ⟨_, -, rfl⟩ | ⟨_, hsv, rfl⟩
                   · simp
                   · exact absurd hJ (storeValue_error_bytes hsv)
      | exit => subst hev; simp)

private theorem threadFacts {X : Execution} (hpre : Pre L A B N x mem0)
    (hX : Consistent L kernel Nc mem0 X) : ThreadFacts L A B N X := by
  have hevAt : ∀ {g k e}, X.get (g, k) = some e →
      (∃ s, Frame.stateAt (code L A B N) X g k = some (some s) ∧
        Along A B N g s ((X.tr g).take k) ∧ SiteEvent A B g s e) ∨
      (Frame.stateAt (code L A B N) X g k = none ∧ ∃ pc f, e = ⟨pc, .ub f⟩) :=
    fun he => event_at_of_along (fun _ h => sound hpre h) tracked (fun _ hg => along hpre hX hg)
      (fun _ _ {_ _ _ _ _} hat hinv hc hf => site_event hpre hat hinv hc hf) hX he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨g, k⟩ e he; rcases hevAt he with ⟨s, -, -, hev⟩ | ⟨-, _, f, rfl⟩
    · cases s with
      | load => obtain ⟨_, rfl⟩ := hev; exact .inl ⟨_, _, rfl⟩
      | store _ => rcases hev with ⟨_, -, rfl⟩ | ⟨f, -, rfl⟩
                   · exact .inr (.inl ⟨_, _, rfl⟩)
                   · exact .inr (.inr (.inr ⟨f, rfl⟩))
      | exit => subst hev; exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr ⟨f, rfl⟩))
  · intro g k pc a bs he; rcases hevAt he with ⟨s, -, hJ, hev⟩ | ⟨-, _, _, hf⟩
    · cases s with
      | load => obtain ⟨hgN, hp⟩ := hJ; obtain ⟨_, hb⟩ := hev
                simp only [Event.mk.injEq, Kind.nc.injEq] at hb
                exact ⟨by simp [hb.1, Assumptions.ncInput, Assumption.ncReadOnly],
                  (take_eq (List.getElem?_eq_some_iff.mp he).1 hp).1, hgN, hb.2.1⟩
      | store _ => rcases hev with ⟨_, -, hb⟩ | ⟨_, -, hb⟩ <;> simp at hb
      | exit => simp [SiteEvent] at hev
    · simp at hf
  · intro g k pc a bs he; rcases hevAt he with ⟨s, -, hJ, hev⟩ | ⟨-, _, _, hf⟩
    · cases s with
      | load => obtain ⟨_, hb⟩ := hev; simp at hb
      | store v =>
        obtain ⟨hgN, rb, hp, hv⟩ := hJ
        rcases hev with ⟨w, hsw, hb⟩ | ⟨_, _, hb⟩
        · simp only [Event.mk.injEq, Kind.wr.injEq] at hb
          obtain ⟨hk, h0⟩ := take_eq (List.getElem?_eq_some_iff.mp he).1 hp
          exact ⟨hk, hgN, hb.2.1, pc_load_0, rb, v, w, h0 0 (by simp), hv, hsw, hb.2.2⟩
        · simp at hb
      | exit => simp [SiteEvent] at hev
    · simp at hf
  · intro g k pc f he
    have hg : g < L.threads := Frame.lt_of_get hX he
    by_contra hno; simp only [not_and, not_exists, not_forall, not_not] at hno
    refine (Frame.thread_noUb (F := frag L A B N) (fun _ h => sound hpre h)
      (fun _ h => frag_ok hpre h) hX (by by_cases hgN : g < N <;> simp [frag, code, Ref, hgN])
      (n := k + 1) ?_).1 k (by omega) _ he f rfl
    intro j _ s e hj hσ _
    cases s with
    | load =>
      obtain ⟨bs, rfl⟩ := (Frame.fired_ev (F := frag L A B N) (fun _ h => sound hpre h)
        (fun _ h => frag_ok hpre h) hX hj hσ).1
      obtain ⟨hgN, hp⟩ := along hpre hX hg j .load hσ
      obtain ⟨rfl, -⟩ := take_eq (List.getElem?_eq_some_iff.mp hj).1 hp
      intro _ _ hk; simp only [Kind.nc.injEq] at hk; obtain ⟨-, rfl⟩ := hk
      obtain ⟨v, hv, hb⟩ := hno hgN pc_load_0 bs hj; exact ⟨v, hv, hb⟩
    | _ => trivial
  · intro g k pc he hgN; rcases hevAt he with ⟨s, -, hJ, hev⟩ | ⟨-, _, _, hf⟩
    · cases s with
      | load => obtain ⟨_, hb⟩ := hev; simp at hb
      | store _ => rcases hev with ⟨_, -, hb⟩ | ⟨_, -, hb⟩ <;> simp at hb
      | exit => rcases hJ with ⟨hge, -⟩ | ⟨-, _, _, _, hp, -, -⟩
                · exact absurd hgN hge
                · exact ⟨_, _, _, (take_eq (List.getElem?_eq_some_iff.mp he).1 hp).2 1 (by simp)⟩
    · simp at hf

private def rank : Site → Nat | .load => 2 | .store _ => 1 | .exit => 0

/-- **Thread-layer export**: facts, bound, and progress from the reflective PCC thread proof. -/
theorem threadBundle (hpre : Pre L A B N x mem0) : ThreadBundle L A B N mem0 where
  facts := fun _ hX => threadFacts hpre hX
  bound := bound_of_noTma_rank (C := code L A B N) (by rfl) (fun _ hg => sound hpre hg)
    (fun _ _ => tracked) (fun _ => rank) (fun _ _ d d' e hn => by
      have hc : (if e.counts then 1 else 0) ≤ 1 := by split <;> omega
      cases d <;> simp only [code, next] at hn <;> (repeat' split at hn) <;>
        (try cases hn) <;> simp only [rank] <;> omega)
    2 (fun _ _ => by simp only [code]; split <;> simp [rank])
  progress := progress_of_plain_flags (C := code L A B N) (by rfl) (by rfl) (by rfl)
    (by decide +kernel) (fun _ hg => sound hpre hg) (fun _ _ => tracked)
    (fun X _ hX e r he a ha => by
      simp only [List.mem_singleton] at ha; subst ha
      exact ncReadOnly_wf_snoc (hX.asm Assumptions.ncInput (by simp)) fun a bs hk _ => he a bs hk)

end

end PTX.Kernels.CopyLdg.Proof
