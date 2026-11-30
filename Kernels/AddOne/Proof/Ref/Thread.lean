-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.AddOne.Proof.Contracts
import Kernels.AddOne.Proof.Cert
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.SiteStep
import Lemmas.V5.ThreadKit
import Tactics.ExecRun

public section

/-! # `add_one`: Pure-PCC v5.2 reflective thread layer

Steps label/site-anchored paths (`path_entry_to_load_0`, `path_load_0_to_store_0`) and event sites
(`code_load_0`, `code_store_0`, `code_exit_0`) from `Proof/Cert.lean` via `pcc_run`, `SiteStep`,
and `ThreadKit` — zero raw PCs, zero raw PTX register names, zero hand-written `Instr` ASTs. -/

namespace PTX.Kernels.AddOne.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Tactics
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

private inductive Site | load | store (w : Value) | exit
private def Site.pc : Site → Nat | .load => pc_load_0 | .store _ => pc_store_0 | .exit => pc_exit_0

private def facts (A g : Nat) : Site → List (Nat × Value)
  | .load => [(reg_load_0_addr, b64 (A + 4 * g))]
  | .store w => [(reg_store_0_val, w), (reg_store_0_addr, b64 (A + 4 * g))]
  | .exit => []

private def addInit (v : Value) : TState :=
  ⟨pc_path_load_0_to_store_0, toRegs [(reg_load_0_dst, v)], none, 0, [], none⟩

private def stepAdd (L : Launch) (g : Nat) (v : Value) : Option Value :=
  match execPathOutcome [] L g path_load_0_to_store_0 (addInit v) with
  | some (.ok u) => u.regs reg_store_0_val
  | _ => none

private def next (L : Launch) (g : Nat) : Site → Event → Option (Option Site)
  | .load, e => match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => (stepAdd L g v).map (fun w => some (.store w))
      | .error _ => none
    | _ => none
  | .store _, e => match e.kind with | .wr .. => some (some .exit) | _ => none
  | .exit, _ => none

private def code (L : Launch) (A g : Nat) : Code kernel [] L g where
  D := Site; init := .load; pc := Site.pc; facts := facts A g; inv := fun _ => True
  next := next L g

variable {L : Launch} {A : Nat} {x : Nat → BitVec 32} {mem0 : Mem0} {g : Nat}

private theorem stepAdd_word (y : BitVec 32) : stepAdd L g (word y) = some (word (y + 1)) := by
  simp only [stepAdd, addInit, path_load_0_to_store_0, path_entry_1, execPathOutcome,
    execInstrOutcome, ↓reduceIte, guardHolds, Op.isLocal, execLocalA_nil, Op.varyingSregs,
    Opnd.varying?, List.filterMap_cons, List.filterMap_nil, List.isEmpty, pure, Except.pure]
  rw [execLocal_int (by rfl)]
  simp only [execInt, DType.width, readValue, readBits, readReg, word, PTX.next, setReg,
    update_toRegs, reduceToRegs, reduceInsReg, pure, Except.pure, bind, Except.bind]
  congr 3; apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofInt 64 1).toNat = 1 := by decide
  have h1' : (1 : BitVec 32).toNat = 1 := rfl
  have hy := y.isLt
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, h1, h1']; omega

private theorem exec_add_outcome {t : TState} {v : Value}
    (hpc : t.pc = pc_path_load_0_to_store_0) (hf : t.fault = none)
    (hv : t.regs reg_load_0_dst = some v) :
    match stepAdd L g v with
    | some w => execPathOutcome [] L g path_load_0_to_store_0 t =
        some (.ok (PTX.next (setReg t reg_store_0_val w)))
    | none => ∃ f, execPathOutcome [] L g path_load_0_to_store_0 t = some (.ub f) := by
  simp only [stepAdd, addInit, path_load_0_to_store_0, path_entry_1, execPathOutcome,
    execInstrOutcome, hpc, hf, ↓reduceIte, guardHolds, Op.isLocal, execLocalA_nil, Op.varyingSregs,
    Opnd.varying?, List.filterMap_cons, List.filterMap_nil, List.isEmpty, pure, Except.pure]
  rw [execLocal_int (by rfl), execLocal_int (by rfl)]
  cases v <;>
    simp only [execInt, DType.width, readValue, readBits, readReg, hv, PTX.next, setReg,
      update_toRegs, reduceToRegs, reduceInsReg, pure, Except.pure, bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]
  all_goals first
    | exact ⟨_, rfl⟩ | rfl
    | (generalize Value.bitPattern _ = p; cases p <;> first | exact ⟨_, rfl⟩ | rfl)
    | (cases ‹PtrTarget› <;> first
        | exact ⟨_, rfl⟩
        | (generalize offsetPointer _ (.ptr _ _ _ _) _ = p
           cases p with | ok => rfl | error f => exact ⟨f, rfl⟩))

private theorem start (hpre : Pre L A x mem0) (hg : g < L.threads) :
    ∃ t, Relation.ReflTransGen (Tau kernel [] L g) {} t ∧
      At t (code L A g).init.pc (facts A g (code L A g).init) := by
  have hgb : g < L.block := by simpa [Launch.threads, hpre.grid] using hg
  have hsreg : sregValue L g { name := .tid, dim := some .x } = some g := by
    simpa [Nat.mod_eq_of_lt hgb] using (sregValue_oneDim hpre.oneDimLaunch.1 g).1
  have htr64 : ∀ y : BitVec 64, truncBits 64 y = y := fun y =>
    BitVec.eq_of_toNat_eq (by simp [truncBits, Nat.mod_eq_of_lt y.isLt])
  have ⟨t', hev, hAt⟩ : ∃ t', execPath [] L g path_entry_to_load_0 {} = some t' ∧
      At t' pc_load_0 (facts A g .load) := by
    refine ⟨_, by pcc_run [hpre.param0, hsreg, htr64], rfl, rfl, rfl, rfl, ?_⟩
    simp [facts, Holds, reg_load_0_addr, b64]; apply BitVec.eq_of_toNat_eq
    have hbl := hpre.block32; have hrA := hpre.rangeA
    have h4 : (truncBits 32 (4#64 : BitVec 64)).toNat = 4 := by decide
    simp only [truncBits_ofNat (show g < 2 ^ 32 by omega) (by decide), BitVec.toNat_add,
      BitVec.toNat_ofNat, h4, Nat.mod_eq_of_lt (show A < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show g < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show g * 4 < 2 ^ 64 by omega)]; omega
  have hrun := runPath_generic path_entry_to_load_0_ok hev
  exact ⟨t', V5.Core.run_rtg hrun, hAt⟩

private def SiteEvent (A g : Nat) : Site → Event → Prop
  | .load, e => ∃ bs, e = ⟨pc_load_0, .rd (accA A g) bs⟩
  | .store w, e => (∃ v, storeValue 32 w = .ok v ∧ e = ⟨pc_store_0, .wr (accA A g) v.toBytes⟩) ∨
      ∃ f, storeValue 32 w = .error f ∧ e = ⟨pc_store_0, .ub f⟩
  | .exit, e => e = ⟨pc_exit_0, .exit⟩

private theorem site_event (hpre : Pre L A x mem0) (hg : g < L.threads) {s : Site} {t : TState}
    {e : Event} {o : Option TState} {ins : Instr} (hat : (code L A g).AtD s t)
    (hc : kernel.code[s.pc]? = some ins) (hf : Fires s.pc (eventTmpl [] L g t ins.op) e o) :
    SiteEvent A g s e := by
  have hgb : g < L.block := by simpa [Launch.threads, hpre.grid] using hg
  have hrA := hpre.rangeA; have haA := hpre.alignA
  cases s with
  | load =>
    obtain ⟨bs, rfl, -⟩ := site_load_global hc code_load_0 (hsub := hat.2.1)
      (hreg := hat.2.2.2.2.1) (ha := by omega) (hal := by show (A + 4 * g) % 4 = 0; omega)
      (hf := hf)
    exact ⟨bs, rfl⟩
  | store w =>
    rcases site_store_global hc code_store_0 (hsub := hat.2.1) (hreg := hat.2.2.2.2.2.1)
      (ha := by omega) (hal := by show (A + 4 * g) % 4 = 0; omega) (hv := hat.2.2.2.2.1)
      (hf := hf) with ⟨v', hsv, rfl, -⟩ | ⟨f, hsv, rfl, -⟩
    · exact .inl ⟨v', hsv, rfl⟩
    · exact .inr ⟨f, hsv, rfl⟩
  | exit => exact (site_ret hc code_exit_0 hf).1

private theorem sound (hpre : Pre L A x mem0) (hg : g < L.threads) : (code L A g).Sound where
  start := by obtain ⟨t, hr, ht⟩ := start hpre hg; exact ⟨t, hr, ht, trivial⟩
  steps := fun s =>
    ⟨fun _ => match s with
      | .load => checkSitesLinear_unguarded_at siteCert_ok (i := 0) rfl rfl _
      | .store _ => checkSitesLinear_unguarded_at siteCert_ok (i := 1) rfl rfl _
      | .exit => checkSitesLinear_unguarded_at siteCert_ok (i := 2) rfl rfl _,
    fun {t e u} ins h _ hc hf => by
      have hgb : g < L.block := by simpa [Launch.threads, hpre.grid] using hg
      have hrA := hpre.rangeA; have haA := hpre.alignA
      cases s with
      | load =>
        obtain ⟨bs, rfl, ho⟩ := site_load_global hc code_load_0 (hsub := h.2.1)
          (hreg := h.2.2.2.2.1) (ha := by omega) (hal := by show (A + 4 * g) % 4 = 0; omega)
          (hf := hf)
        cases ho; cases hv : rebuild 3 bs with
        | error f =>
          exact .inr ⟨by simp [code, next, hv],
            Machine.dead_of_fault (f := f) (by simp [afterLoad, hv])⟩
        | ok v =>
          rw [afterLoad_ok h.2.1 h.2.2.1 hv]
          have hadd := exec_add_outcome (L := L) (g := g)
            (t := { setReg t reg_load_0_dst v with pc := t.pc + 1, sub := 0, acc := [] }) (v := v)
            (by simp [h.1, code, Site.pc]) h.2.2.2.1 (by rw [setReg_over]; simp [toRegsOver])
          cases hw : stepAdd L g v with
          | none =>
            rw [hw] at hadd; obtain ⟨f, hadd⟩ := hadd
            obtain ⟨u', htu, hou⟩ := runPathOutcome_sound path_load_0_to_store_0_ok hadd
            exact .inr ⟨by simp [code, next, hv, hw], ⟨u', f, htu, hou⟩⟩
          | some w =>
            rw [hw] at hadd
            refine .inl (.inr ⟨.store w, _, by simp [code, next, hv, hw],
              runPathOutcome_sound path_load_0_to_store_0_ok hadd, ?_, trivial⟩)
            refine ⟨by simp [PTX.next, setReg, h.1, code, Site.pc], rfl, rfl, h.2.2.2.1, ?_⟩
            rw [setReg_over, setReg_over]; simp [code, facts, Holds, PTX.next, h.2.2.2.2.1]
      | store w =>
        rcases site_store_global hc code_store_0 (hsub := h.2.1) (hreg := h.2.2.2.2.2.1)
          (ha := by omega) (hal := by show (A + 4 * g) % 4 = 0; omega) (hv := h.2.2.2.2.1)
          (hf := hf) with ⟨v', -, rfl, ho⟩ | ⟨_, _, _, ho⟩
        · cases ho; exact .inl (.inr ⟨.exit, _, by simp [code, next], .refl,
            ⟨by simp [afterStore, h.2.1, h.1]; rfl, by simp [afterStore, h.2.1]; rfl,
              h.2.2.1, h.2.2.2.1, trivial⟩, trivial⟩)
        · cases ho
      | exit => exact absurd hf (site_ret_succ hc code_exit_0)⟩

private def Along (L : Launch) (A g : Nat) : Site → List Event → Prop
  | .load, pre => pre = []
  | .store w, pre => ∃ bs v, pre = [⟨pc_load_0, .rd (accA A g) bs⟩] ∧ rebuild 3 bs = .ok v ∧
      stepAdd L g v = some w
  | .exit, pre => ∃ bs v w w',
      pre = [⟨pc_load_0, .rd (accA A g) bs⟩, ⟨pc_store_0, .wr (accA A g) w'.toBytes⟩] ∧
      rebuild 3 bs = .ok v ∧ stepAdd L g v = some w ∧ storeValue 32 w = .ok w'

private theorem along {X : Execution} (hpre : Pre L A x mem0)
    (hX : Consistent L kernel [] mem0 X) (hg : g < L.threads) :
    ∀ k s, Frame.stateAt (code L A) X g k = some (some s) → Along L A g s ((X.tr g).take k) := by
  refine Code.run_inv (sound hpre hg)
    (Frame.trace (C := code L A) (fun _ h => sound hpre h) hX hg) (Along L A g) rfl ?_
  intro s s' pre e t ins o hJ hat _ hc hf hn
  have hev := site_event hpre hg hat hc hf
  cases s with
  | load =>
    subst hJ; obtain ⟨bs, rfl⟩ := hev; simp only [code, next] at hn
    cases hv : rebuild 3 bs with
    | error _ => simp [hv] at hn
    | ok v =>
      cases hw : stepAdd L g v with
      | none => simp [hv, hw] at hn
      | some w => simp [hv, hw] at hn; cases hn; exact ⟨bs, v, rfl, hv, hw⟩
  | store w =>
    obtain ⟨bs, v, rfl, hv, hw⟩ := hJ
    rcases hev with ⟨w', hsv, rfl⟩ | ⟨_, _, rfl⟩
    · simp only [code, next] at hn; cases hn; exact ⟨bs, v, w, w', rfl, hv, hw, hsv⟩
    · simp [code, next] at hn
  | exit => simp [code, next] at hn

private theorem next_ne (s : Site) (e : Event) : next L g s e ≠ some none := by
  cases s <;> simp only [next] <;> (repeat' split) <;> simp

private theorem tracked {X : Execution} : Frame.Tracked (code L A) X :=
  Frame.tracked_of_next fun _ s e => next_ne s e

private def Ref : Site → Prop | .store w => w.bytes = 4 | _ => True
private def Expect : Site → Event → Prop
  | .load, e => ∀ a bs, e.kind = .rd a bs → ∃ y : BitVec 32, rebuild 3 bs = .ok (word y)
  | _, _ => True
private def frag (L : Launch) (A g : Nat) : Fragment kernel [] L g :=
  ⟨code L A g, SiteEvent A g, fun _ => .any, Ref, Expect⟩

private theorem frag_ok (hpre : Pre L A x mem0) (hg : g < L.threads) : (frag L A g).Ok :=
  frag_ok_of_always_tracked (sound hpre hg) (fun hat _ hc hf => site_event hpre hg hat hc hf)
    (next_ne (L := L) (g := g))
    (fun {s e} _ hJ hE hev => by
      cases s with
      | load =>
        obtain ⟨bs, rfl⟩ := hev; obtain ⟨y, hv⟩ := hE _ bs rfl
        simp [code, next, hv, stepAdd_word, Ref]; rfl
      | store w =>
        rcases hev with ⟨_, -, rfl⟩ | ⟨_, hsv, rfl⟩
        · simp [code, next, Ref]
        · exact absurd hJ (storeValue_error_bytes hsv)
      | exit => subst hev; simp [code, next, Ends])
    (fun {s e} _ hJ hev f => by
      cases s with
      | load => obtain ⟨_, rfl⟩ := hev; simp
      | store w =>
        rcases hev with ⟨_, -, rfl⟩ | ⟨_, hsv, rfl⟩
        · simp
        · exact absurd hJ (storeValue_error_bytes hsv)
      | exit => subst hev; simp)

private theorem threadFacts {X : Execution} (hpre : Pre L A x mem0)
    (hX : Consistent L kernel [] mem0 X) : ThreadFacts L A X :=
  have ev_at := fun {g k e} (he : X.get (g, k) = some e) =>
    event_at_of_along (fun _ h => sound hpre h) tracked (fun _ h => along hpre hX h)
      (fun _ h {_ _ _ _ _} hat _ hc hf => site_event hpre h hat hc hf) hX he
  { kinds := fun {i e} he => by
      rcases ev_at (g := i.1) (k := i.2) he with ⟨s, -, -, hev⟩ | ⟨-, _, f, rfl⟩
      · cases s with
        | load => obtain ⟨_, rfl⟩ := hev; exact .inl ⟨_, _, rfl⟩
        | store _ =>
          rcases hev with ⟨_, -, rfl⟩ | ⟨f, -, rfl⟩
          · exact .inr (.inl ⟨_, _, rfl⟩)
          · exact .inr (.inr (.inr ⟨f, rfl⟩))
        | exit => subst hev; exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr ⟨f, rfl⟩))
    reads := fun he => by
      rcases ev_at he with ⟨s, -, hJ, hev⟩ | ⟨-, _, _, hf⟩
      · cases s with
        | load =>
          obtain ⟨_, hb⟩ := hev; simp only [Event.mk.injEq, Kind.rd.injEq] at hb
          exact ⟨(take_eq (List.getElem?_eq_some_iff.mp he).1 hJ).1, hb.2.1⟩
        | store _ => rcases hev with ⟨_, -, hb⟩ | ⟨_, -, hb⟩ <;> simp at hb
        | exit => simp [SiteEvent] at hev
      · simp at hf
    writes := fun he => by
      rcases ev_at he with ⟨s, -, hJ, hev⟩ | ⟨-, _, _, hf⟩
      · cases s with
        | load => obtain ⟨_, hb⟩ := hev; simp at hb
        | store _ =>
          obtain ⟨rb, v, hp, hv, hw⟩ := hJ
          rcases hev with ⟨w', hsw, hb⟩ | ⟨_, _, hb⟩
          · simp only [Event.mk.injEq, Kind.wr.injEq] at hb
            obtain ⟨hk, h0⟩ := take_eq (List.getElem?_eq_some_iff.mp he).1 hp
            refine ⟨hk, hb.2.1, pc_load_0, rb, h0 0 (by simp), fun y hy => ?_⟩
            rw [hy] at hv; cases hv; rw [stepAdd_word] at hw; cases hw
            rw [storeValue_of_bytes (by rfl : (word (y + 1)).bytes = 4)] at hsw; cases hsw
            exact hb.2.2
          · simp at hb
        | exit => simp [SiteEvent] at hev
      · simp at hf
    ub := fun {g k pc f} he => by
      have hg : g < L.threads := Frame.lt_of_get hX he
      by_contra hno; simp only [not_exists, not_and, not_forall, not_not] at hno
      refine (Frame.thread_noUb (F := frag L A) (fun _ h => sound hpre h)
        (fun _ h => frag_ok hpre h) hX trivial (n := k + 1) ?_).1 k (by omega) _ he f rfl
      intro j _ s e hj hσ _
      cases s with
      | load =>
        obtain ⟨bs, rfl⟩ := (Frame.fired_ev (F := frag L A) (fun _ h => sound hpre h)
          (fun _ h => frag_ok hpre h) hX hj hσ).1
        obtain ⟨rfl, -⟩ :=
          take_eq (List.getElem?_eq_some_iff.mp hj).1 (along hpre hX hg j .load hσ)
        intro a bs' hk; simp only [Kind.rd.injEq] at hk; obtain ⟨-, rfl⟩ := hk
        exact hno pc_load_0 bs hj
      | _ => trivial
    exit_write := fun he => by
      rcases ev_at he with ⟨s, -, hJ, hev⟩ | ⟨-, _, _, hf⟩
      · cases s with
        | load => obtain ⟨_, hb⟩ := hev; simp at hb
        | store _ => rcases hev with ⟨_, -, hb⟩ | ⟨_, -, hb⟩ <;> simp at hb
        | exit =>
          obtain ⟨_, _, _, _, hp, -, -, -⟩ := hJ
          exact ⟨_, _, _, (take_eq (List.getElem?_eq_some_iff.mp he).1 hp).2 1 (by simp)⟩
      · simp at hf }

private def rank : Site → Nat | .load => 2 | .store _ => 1 | .exit => 0

private theorem rank_step {d d' : Site} {e : Event}
    (hn : (code L A g).next d e = some (some d')) :
    rank d' + (if e.counts then 1 else 0) ≤ rank d := by
  have hc : (if e.counts then 1 else 0) ≤ 1 := by split <;> omega
  cases d <;> simp only [code, next, Option.map] at hn <;> (repeat' split at hn) <;>
    (cases hn; try (simp only [rank]; omega))

/-- **Thread-layer export**: facts, bound, and progress from the Pure-PCC v5.2 thread proof. -/
theorem threadBundle (hpre : Pre L A x mem0) : ThreadBundle L A mem0 where
  facts := fun _ hX => threadFacts hpre hX
  bound := bound_of_noTma_rank (C := code L A) (by rfl) (fun _ hg => sound hpre hg)
    (fun _ _ => tracked) (fun _ => rank) (fun _ _ _ _ _ hn => rank_step hn) 2 (fun _ _ => le_refl 2)
  progress := progress_of_plain_flags (C := code L A) (by rfl) (by rfl) (by rfl)
    (by decide +kernel) (fun _ hg => sound hpre hg) (fun _ _ => tracked)
    (fun _ _ _ => by simp [Execution.ExtWf])

end

end PTX.Kernels.AddOne.Proof
