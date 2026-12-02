-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertPath
public import Lemmas.V5.Cert.TypedRun
import Lemmas.V5.Arith
import Lemmas.V5.ThreadKit

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.V5.Cert (VTag EnvTyped)
open Lean Meta Elab Tactic CertLookup

/-- The instruction's sequential rule has no branch destination. -/
@[expose]
def sequentialOp : Op → Bool
  | .bra .. | .brx .. => false
  | _ => true

theorem sequential_nextPc {op : Op} (h : sequentialOp op = true) (pc : Nat) :
    nextPc op pc = pc + 1 := by
  cases op <;> simp_all [sequentialOp, nextPc]

theorem sequential_noTable {op : Op} (h : sequentialOp op = true) (pc : Nat) :
    ¬ BrxTarget op pc := by
  cases op <;> simp_all [sequentialOp, BrxTarget]

/-- Check a sequential slice preserves the specified registers. -/
@[expose]
def checkLinearFrame (ops : List Instr) (keep : List Nat) : Bool :=
  ops.all fun ins =>
    ins.op.isLocal && sequentialOp ins.op && keep.all fun r => !(writesRegs ins.op).contains r

theorem holds_of_mem {R : Nat → Option Value} :
    ∀ {F : List (Nat × Value)}, (∀ r v, (r, v) ∈ F → R r = some v) → Holds R F
  | [], _ => trivial
  | (r, v) :: fs, h => ⟨h r v (by simp), holds_of_mem (fun r v hm => h r v (by simp [hm]))⟩

section
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

private theorem frameLocalStep (hA : RulesFrame A) {t u : TState} {ins : Instr}
    (hc : K.code[t.pc]? = some ins) (hl : ins.op.isLocal = true) (hf : t.fault = none)
    (hS : V5.Core.SegFreePc A t.pc) (hτ : Tau K A L g t u) :
    (u.pc = t.pc + 1 ∨ u.pc = nextPc ins.op t.pc ∨ BrxTarget ins.op u.pc) ∧
      u.fault = none ∧ ∀ r, r ∉ writesRegs ins.op → u.regs r = t.regs r := by
  cases hg : guardHolds t ins.guard with
  | error f => simp [Tau, out, hf, hc, hg] at hτ
  | ok p =>
    cases p with
    | false =>
      have he := (V5.Core.out_skip (A := A) (L := L) (g := g) hf hc hg).symm.trans hτ
      cases he
      exact ⟨.inl rfl, hf, fun _ _ => rfl⟩
    | true =>
      cases hx : execLocalA A L g t ins.op with
      | error f =>
        change out K A L g t = .tau u at hτ
        rw [V5.Core.out_ub hf hc hg hl hx] at hτ
        cases hτ
      | ok v =>
        have he := (V5.Core.out_tau hf hc hg hl hx).symm.trans hτ
        cases he
        have h := execLocalA_frame hA hx hS
        exact ⟨.inr h.pc, h.fault.trans hf, h.regs⟩

/-- The native local runner preserves a frame across a certified sequential slice. -/
theorem linearRunRegisters (hA : RulesFrame A) {keep : List Nat} :
    ∀ (n pc : Nat) (ops : List Instr) {t u : TState},
      (K.code.drop pc).take n = ops → ops.length = n → checkLinearFrame ops keep = true →
      (∀ i < n, V5.Core.SegFreePc A (pc + i)) → t.pc = pc → t.fault = none →
      V5.Core.run K A L g n t = some u → ∀ r ∈ keep, u.regs r = t.regs r
  | 0, _, _, _, _, _, _, _, _, _, _, h, _, _ =>
    (Option.some.inj h).symm ▸ rfl
  | n + 1, pc, ops, t, u, hcode, hlen, check, hS, hpc, hf, hrun, r, hr => by
    have hbound : pc < K.code.length := by
      have h := congrArg List.length hcode
      simp only [List.length_take, List.length_drop, hlen] at h
      omega
    rw [List.drop_eq_getElem_cons hbound, List.take_succ_cons] at hcode
    subst ops
    have hdec := List.getElem?_eq_getElem hbound
    simp only [checkLinearFrame, List.all_cons, Bool.and_eq_true] at check
    obtain ⟨⟨⟨hl, hj⟩, hkeep⟩, hcheck⟩ := check
    rw [V5.Core.run] at hrun
    cases ht : V5.Core.tauStep K A L g t with
    | none => simp [ht] at hrun
    | some v =>
      rw [ht, Option.bind_some] at hrun
      have hc : K.code[t.pc]? = some K.code[pc] := hpc ▸ hdec
      have hseg : V5.Core.SegFreePc A t.pc := by
        rw [hpc, ← Nat.add_zero pc]
        exact hS 0 (by omega)
      obtain ⟨hp, hfv, hreg⟩ := frameLocalStep hA hc hl hf hseg (V5.Core.tauStep_iff.mp ht)
      have hv : v.pc = pc + 1 := by
        rcases hp with h | h | h
        · rw [h, hpc]
        · rw [h, sequential_nextPc hj, hpc]
        · exact (sequential_noTable hj _ h).elim
      rw [linearRunRegisters hA n (pc + 1) _ rfl
        (by simp only [List.length_cons] at hlen; omega) hcheck
        (fun i hi => by rw [Nat.add_assoc, Nat.add_comm 1 i]; exact hS (i + 1) (by omega))
        hv hfv hrun r hr, hreg]
      have h := List.all_eq_true.mp hkeep r hr
      simpa using h

/-- A scalar segment carries frame facts through the corresponding native local trace. -/
theorem frameLocalSegment (hA : RulesFrame A) {n s b : Nat} {F G H : List (Nat × Value)}
    {C : Prop} {ins : List Instr} (h : SegD K A L g n s F b G C)
    (hcode : (K.code.drop s).take n = ins) (hlen : ins.length = n)
    (check : checkLinearFrame ins (H.map Prod.fst) = true)
    (hS : ∀ i < n, V5.Core.SegFreePc A (s + i)) :
    SegD K A L g n s (F ++ H) b (G ++ H) C := by
  intro t ht
  obtain ⟨hF, hH⟩ := (holds_append ..).mp ht.2.2.2.2
  have hw := h t (At.mono ht hF)
  refine ⟨fun hc => ?_, hw.2⟩
  obtain ⟨u, hrun, hu⟩ := hw.1 hc
  have hreg := linearRunRegisters (L := L) (g := g) hA n s ins hcode hlen check hS
    ht.1 ht.2.2.2.1 hrun
  refine ⟨u, hrun, At.mono hu ((holds_append ..).mpr
    ⟨hu.2.2.2.2, holds_of_mem fun r v hm => ?_⟩)⟩
  rw [hreg r (List.mem_map_of_mem hm)]
  exact holds_mem hH hm

end

/-- A local register window ends at an unguarded event instruction. -/
@[expose]
def eventBoundary (K : Kernel) (pc : Nat) : Bool :=
  match K.code[pc]? with
  | some ins => ins.guard.isNone && !ins.op.isLocal
  | none => false

@[expose]
def directControl : Op → Bool
  | .brx .. => false
  | _ => true

/-- Check that every local continuation stays in the window or reaches an event instruction,
and that no instruction writes a register in the frame. -/
@[expose]
def checkRegisterWindow (K : Kernel) (pcs keep : List Nat) : Bool :=
  pcs.all fun pc =>
    match K.code[pc]? with
    | some ins => ins.op.isLocal && directControl ins.op &&
        keep.all (fun r => !(writesRegs ins.op).contains r) &&
        (pcs.contains (pc + 1) || eventBoundary K (pc + 1)) &&
        (pcs.contains (nextPc ins.op pc) || eventBoundary K (nextPc ins.op pc))
    | none => false

section
variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

private theorem frameWindowStep (hA : RulesFrame A) {pcs keep : List Nat}
    (check : checkRegisterWindow K pcs keep = true)
    (hS : ∀ p ∈ pcs, V5.Core.SegFreePc A p) {t u : TState}
    (ht : (pcs.contains t.pc || eventBoundary K t.pc) = true)
    (hτ : Tau K A L g t u) :
    (pcs.contains u.pc || eventBoundary K u.pc) = true ∧
      ∀ r ∈ keep, u.regs r = t.regs r := by
  have hft : t.fault = none := by
    cases h : t.fault with
    | none => rfl
    | some f => simp [Tau, out, h] at hτ
  cases hc : K.code[t.pc]? with
  | none => simp [Tau, out, hft, hc] at hτ
  | some ins =>
    rcases Bool.or_eq_true_iff.mp ht with hw | he
    · have hm := List.contains_iff_mem.mp hw
      have hcheck := List.all_eq_true.mp check t.pc hm
      rw [hc] at hcheck
      obtain ⟨⟨⟨⟨hl, hb⟩, hr⟩, hskip⟩, hnext⟩ := by
        simpa only [Bool.and_eq_true] using hcheck
      obtain ⟨hp, _, hreg⟩ := frameLocalStep hA hc hl hft (hS t.pc hm) hτ
      refine ⟨?_, fun r hm => hreg r ?_⟩
      · rcases hp with hp | hp | hp
        · rwa [hp]
        · rwa [hp]
        · cases h : ins.op <;> simp [BrxTarget, directControl, h] at hp hb
      · have h := List.all_eq_true.mp hr r hm
        simpa using h
    · simp only [eventBoundary, hc, Bool.and_eq_true, Option.isNone_iff_eq_none,
        Bool.not_eq_eq_eq_not, Bool.not_true] at he
      obtain ⟨hg, hl⟩ := he
      exact (V5.Core.not_tau_of_stops
        ⟨_, V5.Core.out_event hft hc (by rw [hg]; rfl) hl⟩ hτ).elim

/-- Preserve the selected register facts through any local trace in a certified window. -/
theorem registerWindowFacts (hA : RulesFrame A) {pcs : List Nat} {F : List (Nat × Value)}
    (check : checkRegisterWindow K pcs (F.map Prod.fst) = true)
    (hS : ∀ p ∈ pcs, V5.Core.SegFreePc A p) {t u : TState}
    (ht : (pcs.contains t.pc || eventBoundary K t.pc) = true) (hF : Holds t.regs F)
    (hτ : Relation.ReflTransGen (Tau K A L g) t u) : Holds u.regs F := by
  suffices h : (pcs.contains u.pc || eventBoundary K u.pc) = true ∧ Holds u.regs F by exact h.2
  induction hτ with
  | refl => exact ⟨ht, hF⟩
  | @tail v u _ hvu ih =>
    obtain ⟨hu, hreg⟩ := frameWindowStep hA check hS ih.1 hvu
    refine ⟨hu, holds_of_mem fun r x hm => ?_⟩
    rw [hreg r (List.mem_map_of_mem (f := Prod.fst) hm)]
    exact holds_mem ih.2 hm

/-- The local continuation retains the facts at every first event, or reaches a fault. -/
@[expose]
def LocalReach (K : Kernel) (A : List Assumption) (L : Launch) (g pc : Nat)
    (F G : List (Nat × Value)) : Prop :=
  ∀ u, At u pc F →
    (∀ t, Relation.ReflTransGen (Tau K A L g) u t → V5.Core.Stops K A L g t → Holds t.regs G) ∨
      V5.Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u

theorem LocalReach.weaken_start {pc : Nat} {F G F' : List (Nat × Value)}
    (h : LocalReach K A L g pc F G) (hF : ∀ R, Holds R F' → Holds R F) :
    LocalReach K A L g pc F' G :=
  fun u hu => h u (At.mono hu (hF _ hu.2.2.2.2))

theorem frameDeferredPath (hA : RulesFrame A) {S : List Nat} {s q : Nat}
    {F G H : List (Nat × Value)} (h : SegU K A L g s F q G)
    (check : checkRegisterWindow K S (H.map Prod.fst) = true)
    (hS : ∀ pc ∈ S, V5.Core.SegFreePc A pc)
    (hs : (S.contains s || eventBoundary K s) = true) : SegU K A L g s (F ++ H) q (G ++ H) := by
  intro t ht
  obtain ⟨hF, hH⟩ := (holds_append ..).mp ht.2.2.2.2
  rcases h t (At.mono ht hF) with ⟨u, hr, hu⟩ | hd
  · have hframe := registerWindowFacts hA check hS (ht.1 ▸ hs) hH hr
    exact .inl ⟨u, hr, At.mono hu ((holds_append ..).mpr ⟨hu.2.2.2.2, hframe⟩)⟩
  · exact .inr hd

/-- A framed register window transports facts up to any V5 stopping state. -/
theorem reachRegisterWindow (hA : RulesFrame A) {S : List Nat}
    {F H : List (Nat × Value)} {pc : Nat}
    (check : checkRegisterWindow K S (H.map Prod.fst) = true)
    (hS : ∀ p ∈ S, V5.Core.SegFreePc A p)
    (hpc : (S.contains pc || eventBoundary K pc) = true)
    (hF : ∀ R, Holds R F → Holds R H) :
    LocalReach K A L g pc F H :=
  fun _ hu => .inl fun _ ht _ =>
    registerWindowFacts hA check hS (hu.1 ▸ hpc) (hF _ hu.2.2.2.2) ht

private theorem valueAtFirstStop {t u : TState} {G : List (Nat × Value)}
    (path : Relation.ReflTransGen (Tau K A L g) t u)
    (h : (∀ v, Relation.ReflTransGen (Tau K A L g) u v → V5.Core.Stops K A L g v →
      Holds v.regs G) ∨ V5.Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u) :
    (∀ v, Relation.ReflTransGen (Tau K A L g) t v → V5.Core.Stops K A L g v →
      Holds v.regs G) ∨ V5.Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) t := by
  rcases h with hstop | hd
  · refine .inl fun v hv hs => hstop v ?_ hs
    rcases V5.Core.rtg_tau_total path hv with h' | h'
    · exact h'
    · rcases Relation.ReflTransGen.cases_head h' with he | ⟨_, h', _⟩
      · exact he ▸ .refl
      · exact (V5.Core.not_tau_of_stops hs h').elim
  · obtain ⟨v, f, hrun, hf⟩ := hd
    exact .inr ⟨v, f, path.trans hrun, hf⟩

/-- A successful scalar path stops at the selected V5 event with its register facts. -/
theorem pathToEvent {n a b : Nat} {F G H : List (Nat × Value)} {C : Prop} {ins : Instr}
    (h : SegD K A L g n a F b G C) (hc : K.code[b]? = some ins)
    (hg : V5.Cert.SiteGuardTrue G ins.guard) (hl : ins.op.isLocal = false)
    (hG : C → ∀ R, Holds R G → Holds R H) : LocalReach K A L g a F H := by
  intro t ht
  by_cases hC : C
  · obtain ⟨u, hrun, hu⟩ := (h t ht).1 hC
    have hc' : K.code[u.pc]? = some ins := hu.1 ▸ hc
    have hguard := V5.guardHolds_of_facts hu.2.2.2.2 hg
    have hstop : V5.Core.Stops K A L g u := ⟨_, V5.Core.out_event hu.2.2.2.1 hc' hguard hl⟩
    exact .inl (V5.SiteMachine.Over.DataStep.of_run (V5.Core.run_rtg hrun) hstop
      (hG hC _ hu.2.2.2.2))
  · exact .inr ((h t ht).2 hC)

/-- Compose a scalar path and a continuation at the first V5 stopping state. -/
theorem localPathThenReach {n a b : Nat} {F G H : List (Nat × Value)} {C : Prop}
    (h : SegD K A L g n a F b G C) (hR : LocalReach K A L g b G H) :
    LocalReach K A L g a F H := by
  intro t ht
  by_cases hc : C
  · obtain ⟨u, hl, hu⟩ := (h t ht).1 hc
    exact valueAtFirstStop (V5.Core.run_rtg hl) (hR u hu)
  · exact .inr ((h t ht).2 hc)

/-- Compose a deferred local path and a continuation at the first V5 stopping state. -/
theorem deferredPathThenReach {s q : Nat} {F G H : List (Nat × Value)}
    (h : SegU K A L g s F q G) (hR : LocalReach K A L g q G H) :
    LocalReach K A L g s F H := by
  intro t ht
  rcases h t ht with ⟨u, hl, hu⟩ | hd
  · exact valueAtFirstStop hl (hR u hu)
  · exact .inr hd

end

/-- Follow the indicated branch and carry all the other register facts unchanged. -/
theorem branchLocal {K A L g pc pred target uni F} (pick : Bool)
    (hc : K.code[pc]? = some ⟨some (pred, false), .bra target uni⟩)
    (hL : ∀ t a, a ∈ A → a.localRule L g t (.bra target uni) = none)
    (hA : V5.Core.SegFreePc A pc) :
    SegU K A L g pc ((pred, .pred pick) :: F) (if pick then target else pc + 1) F := by
  intro t ⟨hpc, hs, ha, hf, hp, hF⟩
  have hcode : K.code[t.pc]? = some ⟨some (pred, false), .bra target uni⟩ := hpc ▸ hc
  have hguard : guardHolds t (some (pred, false)) = .ok pick := by
    simp [guardHolds, readReg, hp, bind, Except.bind, pure, Except.pure]
  cases pick with
  | false =>
    exact .inl ⟨skip t, .single (V5.Core.out_skip hf hcode hguard),
      by simp [skip, hpc], rfl, rfl, hf, hF⟩
  | true =>
    have hlocal : execLocalA A L g t (.bra target uni) = .ok { t with pc := target } := by
      rw [V5.Core.execLocalA_of_noSeg_noRule (hA.at hpc) (hL t)]
      simp [execLocal, execBranch, Op.rule, pure, Except.pure]
    exact .inl ⟨{ t with pc := target }, .single (V5.Core.out_tau hf hcode hguard rfl hlocal),
      rfl, hs, ha, hf, hF⟩

/-- Execute a guarded branch whose tested register is already a fact. -/
theorem exactBranch {K A L g pc pred target uni F} (pick : Bool)
    (hc : K.code[pc]? = some ⟨some (pred, false), .bra target uni⟩)
    (hL : ∀ t a, a ∈ A → a.localRule L g t (.bra target uni) = none)
    (hA : V5.Core.SegFreePc A pc) (hp : (pred, .pred pick) ∈ F) :
    Seg K A L g 1 pc F (if pick then target else pc + 1) F := by
  intro t ht
  have hcode := ht.1 ▸ hc
  have hreg := holds_mem ht.2.2.2.2 hp
  have hguard : guardHolds t (some (pred, false)) = .ok pick := by
    simp [guardHolds, readReg, hreg, bind, Except.bind, pure, Except.pure]
  have hf := ht.2.2.2.1
  cases pick with
  | false =>
    have hstep := V5.Core.out_skip (A := A) (L := L) (g := g) hf hcode hguard
    refine ⟨skip t, ?_, ?_⟩
    · simp [V5.Core.run, V5.Core.tauStep, hstep]
    · exact ⟨congrArg (· + 1) ht.1, rfl, rfl, hf, ht.2.2.2.2⟩
  | true =>
    have hlocal : execLocalA A L g t (.bra target uni) = .ok { t with pc := target } := by
      rw [V5.Core.execLocalA_of_noSeg_noRule (hA.at ht.1) (hL t)]
      simp [execLocal, execBranch, Op.rule, pure, Except.pure]
    have hstep := V5.Core.out_tau hf hcode hguard rfl hlocal
    refine ⟨{ t with pc := target }, ?_, rfl, ht.2⟩
    simp [V5.Core.run, V5.Core.tauStep, hstep]

/-- A certified path reaches the predicted V5 state from the event's returned state. -/
theorem strictPathTo {mode : V5.SafetyMode} {K : Kernel} {A : List Assumption}
    {L : Launch} {g : Nat} {C : V5.SiteMachine mode K A L g} {d dn : C.D}
    {e : Event} {u : TState} {pc : Nat} {F G : List (Nat × Value)}
    (hn : C.next d e = some (some dn)) (hu : At u pc F)
    (hout : ∀ t, At t (C.pc dn) G → C.AtD dn t) (hi : C.inv dn)
    (hpath : ∃ n, Seg K A L g n pc F (C.pc dn) G) :
    ∃ v, C.next d e = some (some dn) ∧ Relation.ReflTransGen (Tau K A L g) u v ∧
      C.AtD dn v ∧ C.inv dn := by
  obtain ⟨n, hs⟩ := hpath
  obtain ⟨v, hr, hv⟩ := hs _ hu
  exact ⟨v, hn, V5.Core.run_rtg hr, hout _ hv, hi⟩

/-- Follow a continuing event and run the certified path from its returned state. -/
theorem continueStrictFor {mode : V5.SafetyMode} {K : Kernel} {A : List Assumption}
    {L : Launch} {g : Nat} {C : V5.SiteMachine mode K A L g} {d dn : C.D} {ins0 : Instr}
    {e : Event} {F G : List (Nat × Value)}
    (hc : K.code[C.pc d]? = some ins0)
    (hin : ∀ {t u}, C.AtD d t →
      Fires (C.pc d) (eventTmpl A L g t ins0.op) e (some u) → At u (C.pc d + 1) F)
    (hn : C.next d e = some (some dn))
    (hout : ∀ t, At t (C.pc dn) G → C.AtD dn t) (hi : C.inv dn)
    (hpath : ∃ n, Seg K A L g n (C.pc d + 1) F (C.pc dn) G) : C.StepFor d e := by
  intro t u ins ht _ hcode hf
  obtain rfl := Option.some.inj (hcode.symm.trans hc)
  obtain ⟨v, h⟩ := strictPathTo hn (hin ht hf) hout hi hpath
  exact .inl (.inr ⟨dn, v, h⟩)

/-- A continuing event takes a checked local path with concrete facts at its successor. -/
theorem advanceStrictFor {mode : V5.SafetyMode} {K : Kernel} {A : List Assumption}
    {L : Launch} {g : Nat} {C : V5.SiteMachine mode K A L g} {d dn : C.D} {ins0 : Instr}
    {e : Event} {F G : List (Nat × Value)}
    (hc : K.code[C.pc d]? = some ins0)
    (hfire : ∀ {t u}, Fires (C.pc d) (eventTmpl A L g t ins0.op) e (some u) → u = PTX.next t)
    (hn : C.next d e = some (some dn))
    (hin : ∀ t, C.AtD d t → At t (C.pc d) F)
    (hout : ∀ t, At t (C.pc dn) G → C.AtD dn t) (hi : C.inv dn)
    (hpath : ∃ n, Seg K A L g n (C.pc d + 1) F (C.pc dn) G) : C.StepFor d e :=
  continueStrictFor hc (fun ht hf => hfire hf ▸ (hin _ ht).next) hn hout hi hpath

/-- The last element of a store starts the successor's checked local path. -/
theorem finishStoreFor {mode : V5.SafetyMode} {K : Kernel} {A : List Assumption}
    {L : Launch} {g : Nat} {C : V5.SiteMachine mode K A L g} {d dn : C.D} {a : MemAccess}
    {gd : Option (Nat × Bool)} {e : Event} {F G : List (Nat × Value)}
    (hc : K.code[C.pc d]? = some ⟨gd, .mem a⟩) (hk : a.kind = .store)
    (hn : C.next d e = some (some dn))
    (hin : ∀ t, C.AtD d t → t.pc = C.pc d ∧ ¬ t.sub + 1 < a.srcs.length ∧
      t.acc = [] ∧ t.fault = none ∧ Holds t.regs F)
    (hout : ∀ t, At t (C.pc dn) G → C.AtD dn t) (hi : C.inv dn)
    (hpath : ∃ n, Seg K A L g n (C.pc d + 1) F (C.pc dn) G) : C.StepFor d e := by
  refine continueStrictFor hc ?_ hn hout hi hpath
  intro t u ht hf
  obtain ⟨_, _, _, rfl⟩ := V5.Core.fires_st hk hf
  obtain ⟨hp, hs, ha, he, hF⟩ := hin t ht
  simpa only [afterStore, hs, ↓reduceIte] using
    (show At { t with pc := t.pc + 1, sub := 0 } (C.pc d + 1) F from
      ⟨congrArg (· + 1) hp, rfl, ha, he, hF⟩)

/-- A scalar event takes a checked path to a strict V5 successor. -/
theorem advanceStrictSite {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {C : V5.SiteMachine .inline K A L g} {d dn : C.D} {op : Op}
    {F G : List (Nat × Value)}
    (hc : K.code[C.pc d]? = some ⟨none, op⟩) (hl : op.isLocal = false)
    (hg : C.guardOk d none)
    (hfire : ∀ {t e u}, Fires (C.pc d) (eventTmpl A L g t op) e (some u) → u = PTX.next t)
    (hn : ∀ e, C.next d e = some (some dn))
    (hin : ∀ t, C.AtD d t → At t (C.pc d) F)
    (hout : ∀ t, At t (C.pc dn) G → C.AtD dn t) (hi : C.inv dn)
    (hpath : ∃ n, Seg K A L g n (C.pc d + 1) F (C.pc dn) G) : C.StepAt d where
  site _ := ⟨_, hc, hl, hg⟩
  step := fun {_ e _} => advanceStrictFor hc hfire (hn e) hin hout hi hpath

/-- The V5 register tags used to certify a path. -/
abbrev TagEnv := List (Nat × VTag)

/-- A local path between states satisfying the same invariant. -/
@[expose]
def TagPath (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat)
    (Q : TState → Prop) (a : Nat) (F : List (Nat × Value)) (b : Nat) (G : List (Nat × Value)) :
    Prop :=
  ∀ t, At t a F → Q t → ∃ u, Relation.ReflTransGen (Tau K A L g) t u ∧ At u b G ∧ Q u

theorem TagPath.comp {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {Q : TState → Prop} {a b c : Nat} {F G H : List (Nat × Value)}
    (h : TagPath K A L g Q a F b G) (h' : TagPath K A L g Q b G c H) :
    TagPath K A L g Q a F c H := by
  intro t ht hQ
  obtain ⟨u, hrun, hu, hU⟩ := h t ht hQ
  obtain ⟨v, hrun', hv, hV⟩ := h' u hu hU
  exact ⟨v, hrun.trans hrun', hv, hV⟩

theorem TagPath.of_seg {K : Kernel} {A : List Assumption} {L : Launch} {g a b n : Nat}
    {Q : TState → Prop} {F G : List (Nat × Value)}
    (h : Seg K A L g n a F b G) (hq : ∀ {t u}, At t a F → Q t →
      Relation.ReflTransGen (Tau K A L g) t u → At u b G → Q u) :
    TagPath K A L g Q a F b G := by
  intro t ht hQ
  obtain ⟨u, hrun, hu⟩ := h t ht
  have hr := V5.Core.run_rtg hrun
  exact ⟨u, hr, hu, hq ht hQ hr hu⟩

/-- The tag of a fact's value, when a local instruction can read it. -/
@[expose]
def tagOf : Value → Option VTag
  | .bits w _ => some (.bits w)
  | .pred _ => some .pred
  | _ => none

/-- The tags `Ft` are those of facts of `F`. -/
@[expose]
def FactTags (F : List (Nat × Value)) : TagEnv → Prop
  | [] => True
  | (r, tg) :: rest => (match F.lookup r with
    | some v => tagOf v = some tg
    | none => False) ∧ FactTags F rest

theorem lookup_mem {α : Type} :
    ∀ {l : List (Nat × α)} {r : Nat} {v : α}, l.lookup r = some v → (r, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (r0, t0) :: ps, r, tg, h => by
    by_cases hr : (r == r0) = true
    · simp only [List.lookup, hr] at h
      obtain rfl := beq_iff_eq.mp hr
      obtain rfl := Option.some.inj h
      simp
    · have hr' : (r == r0) = false := by simpa using hr
      simp only [List.lookup, hr'] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookup_append {e1 e2 : TagEnv} {r : Nat} {tg : VTag} (h : (e1 ++ e2).lookup r = some tg) :
    e1.lookup r = some tg ∨ (e1.lookup r = none ∧ e2.lookup r = some tg) := by
  induction e1 with
  | nil => exact .inr ⟨rfl, h⟩
  | cons p ps ih =>
    by_cases hr : (r == p.1) = true
    · simp only [List.cons_append, List.lookup, hr] at h
      simp only [List.lookup, hr]
      exact .inl h
    · have hr' : (r == p.1) = false := by simpa using hr
      simp only [List.cons_append, List.lookup, hr'] at h
      simp only [List.lookup, hr']
      exact ih h

theorem typed_append {e1 e2 : TagEnv} {t : TState} (h1 : EnvTyped e1 t) (h2 : EnvTyped e2 t) :
    EnvTyped (e1 ++ e2) t := by
  intro r tg h
  rcases lookup_append h with h | ⟨-, h⟩
  · exact h1 r tg h
  · exact h2 r tg h

theorem typed_facts {F : List (Nat × Value)} {Ft : TagEnv} {t : TState} (hF : Holds t.regs F)
    (hT : FactTags F Ft) : EnvTyped Ft t := by
  induction Ft with
  | nil => intro r tg h; simp [List.lookup] at h
  | cons p ps ih =>
    obtain ⟨r0, tg0⟩ := p
    obtain ⟨hp, hps⟩ := hT
    intro r tg h
    by_cases hr : (r == r0) = true
    · simp only [List.lookup, hr] at h
      obtain rfl := Option.some.inj h
      obtain rfl := beq_iff_eq.mp hr
      cases hl : F.lookup r with
      | none => simp [hl] at hp
      | some v =>
        simp only [hl] at hp
        have hm := holds_lookup hF hl
        cases v <;> simp only [tagOf, Option.some.injEq, reduceCtorEq] at hp
        · subst hp; exact ⟨_, hm, _, rfl⟩
        · subst hp; exact ⟨_, hm, _, rfl⟩
    · have hr' : (r == r0) = false := by simpa using hr
      simp only [List.lookup, hr'] at h
      exact ih hps r tg h

/-- The tags an invariant `qt` asks of the registers at a program counter. -/
@[expose]
def QT (qt : Nat → TagEnv) (t : TState) : Prop := EnvTyped (qt t.pc) t


/-- Integer operations, moves and conversions to integers in Index's certified local paths. -/
@[expose]
def indexLocalOp : Op → Bool
  | .int _ | .move _ => true
  | .cvt c => match c.dst with
    | .int _ _ => true
    | _ => false
  | _ => false

/-- Local rules decline the checked integer instructions in this PC interval. -/
@[expose]
def PlainRules (A : List Assumption) (L : Launch) (g a b : Nat) : Prop :=
  ∀ t : TState, a ≤ t.pc → t.pc < b → ∀ op : Op, indexLocalOp op = true →
    ∀ x ∈ A, x.localRule L g t op = none

/-- No assumption overrides a segment starting in the PC interval. -/
@[expose]
def PlainSegs (A : List Assumption) (a b : Nat) : Prop :=
  ∀ pc, a ≤ pc → pc < b → V5.Core.SegFreePc A pc

/-- A certificate that every instruction in a path is checked without a local-rule override. -/
theorem typedPathRules {L : Launch} {g a b : Nat} {path : List (Nat × Instr)}
    (h : PlainRules Assumptions.all L g a b)
    (hchk : path.all (fun (pc, ins) => decide (a ≤ pc ∧ pc < b) && indexLocalOp ins.op) = true) :
    ∀ pc ins, (pc, ins) ∈ path → ∀ s, s.pc = pc →
      execLocalA Assumptions.all L g s ins.op = execLocal L g s ins.op := by
  intro pc ins hm s hs
  have hc := List.all_eq_true.mp hchk (pc, ins) hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact V5.Core.execLocalA_of_noSeg_noRule noSegments.segFreeAt
    (h s (hs ▸ hc.1.1) (hs ▸ hc.1.2) ins.op hc.2)

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- A successful local step preserves the boundary between event instructions. -/
private theorem tau_slots (hA : RulesFrame A) (hS : ∀ pc, V5.Core.SegFreePc A pc)
    {t u : TState} (hzero : t.sub = 0) (hnil : t.acc = [])
    (h : V5.Core.tauStep K A L g t = some u) :
    u.sub = 0 ∧ u.acc = [] := by
  unfold V5.Core.tauStep out at h
  cases hf : t.fault with
  | some f => rw [hf] at h; cases h
  | none =>
    rw [hf] at h
    cases hc : K.code[t.pc]? with
    | none => rw [hc] at h; cases h
    | some ins =>
      rw [hc] at h
      simp only at h
      cases hg : guardHolds t ins.guard with
      | error f => rw [hg] at h; cases h
      | ok b =>
        rw [hg] at h
        cases b with
        | false =>
          cases h
          exact ⟨rfl, rfl⟩
        | true =>
          cases hl : ins.op.isLocal with
          | false => simp [hl] at h
          | true =>
            simp only [hl, ↓reduceIte] at h
            cases he : execLocalA A L g t ins.op with
            | error f => rw [he] at h; cases h
            | ok t' =>
              rw [he] at h
              cases h
              have hframe := execLocalA_frame hA he (hS t.pc)
              exact ⟨hframe.sub.trans hzero, hframe.acc.trans hnil⟩

theorem run_slots (hA : RulesFrame A) (hS : ∀ pc, V5.Core.SegFreePc A pc)
    {n : Nat} {t u : TState} (hzero : t.sub = 0) (hnil : t.acc = [])
    (h : V5.Core.run K A L g n t = some u) :
    u.sub = 0 ∧ u.acc = [] := by
  induction n generalizing t with
  | zero =>
    cases h
    exact ⟨hzero, hnil⟩
  | succ n ih =>
    simp only [V5.Core.run] at h
    cases ht : V5.Core.tauStep K A L g t with
    | none => simp [ht] at h
    | some t' =>
      obtain ⟨hz, hn⟩ := tau_slots hA hS hzero hnil ht
      exact ih hz hn (by simpa only [ht, Option.bind_some] using h)


private theorem typedPathRun (qt : Nat → TagEnv) {L : Launch} {g a b : Nat}
    {Ft : TagEnv} {F : List (Nat × Value)} {path : List (Nat × Instr)} {clobber : List Nat}
    (hc : V5.Cert.checkCodeTable kernel path)
    (chk : V5.Cert.checkTypedPath (qt a ++ Ft) path clobber (qt b) = true)
    (hA : ∀ pc ins, (pc, ins) ∈ path → ∀ s, s.pc = pc →
      execLocalA Assumptions.all L g s ins.op = execLocal L g s ins.op)
    (hstart : path.head?.map Prod.fst = some a ∨ path = []) (hend : b = a + path.length)
    (hF : FactTags F Ft) {t : TState} (ht : At t a F) (hq : QT qt t) :
    ∃ u, V5.Core.run kernel Assumptions.all L g path.length t = some u ∧
      At u b [] ∧ QT qt u ∧ (∀ r, r ∉ clobber → u.regs r = t.regs r) := by
  have hq' : EnvTyped (qt a) t := by simpa only [QT, ht.1] using hq
  have ht' := typed_append hq' (typed_facts ht.2.2.2.2 hF)
  obtain ⟨u, hr, hp, hf, hu, hframe⟩ := V5.Cert.runPath_typed_sound hc chk hA hstart hend
    ht.1 ht.2.2.2.1 ht'
  obtain ⟨hs, ha⟩ := run_slots rulesFrame (fun _ => noSegments.segFreePc)
    ht.2.1 ht.2.2.1 hr
  exact ⟨u, hr, ⟨hp, hs, ha, hf, trivial⟩, by
    simpa only [QT, hp] using hu, hframe⟩

theorem strictTypedPath (qt : Nat → TagEnv) {L : Launch} {g a b : Nat}
    {Ft : TagEnv} {F G : List (Nat × Value)} {path : List (Nat × Instr)} {clobber : List Nat}
    (hc : V5.Cert.checkCodeTable kernel path)
    (chk : V5.Cert.checkTypedPath (qt a ++ Ft) path clobber (qt b) = true)
    (hA : ∀ pc ins, (pc, ins) ∈ path → ∀ s, s.pc = pc →
      execLocalA Assumptions.all L g s ins.op = execLocal L g s ins.op)
    (hstart : path.head?.map Prod.fst = some a ∨ path = []) (hend : b = a + path.length)
    (hF : FactTags F Ft) (hkeep : ((G.map Prod.fst).all fun r => !clobber.contains r) = true)
    (hout : ∀ p ∈ G, p ∈ F) : TagPath kernel Assumptions.all L g (QT qt) a F b G := by
  intro t ht hq
  obtain ⟨u, hr, hat, hu, hframe⟩ := typedPathRun qt hc chk hA hstart hend hF ht hq
  refine ⟨u, V5.Core.run_rtg hr, ⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, ?_⟩, hu⟩
  refine holds_of_mem fun r v hmem => ?_
  have hk : r ∉ clobber := by
    simpa using (List.all_eq_true.mp hkeep r (List.mem_map_of_mem hmem))
  rw [hframe r hk]
  exact holds_mem ht.2.2.2.2 (hout (r, v) hmem)


theorem exactTypedPath (qt : Nat → TagEnv) {L : Launch} {g a b : Nat}
    {Ft : TagEnv} {F G : List (Nat × Value)} {path : List (Nat × Instr)} {written : List Nat}
    (hc : V5.Cert.checkCodeTable kernel path)
    (chk : V5.Cert.checkTypedPath (qt a ++ Ft) path written (qt b) = true)
    (hA : ∀ pc ins, (pc, ins) ∈ path → ∀ s, s.pc = pc →
      execLocalA Assumptions.all L g s ins.op = execLocal L g s ins.op)
    (hstart : path.head?.map Prod.fst = some a ∨ path = []) (hend : b = a + path.length)
    (hF : FactTags F Ft) (hexact : Seg kernel Assumptions.all L g path.length a F b G) :
    TagPath kernel Assumptions.all L g (QT qt) a F b G := by
  intro t ht hq
  obtain ⟨u, hr, -, hQ, -⟩ := typedPathRun qt hc chk hA hstart hend hF ht hq
  obtain ⟨u', hr', hat⟩ := hexact t ht
  have eq := Option.some.inj (hr.symm.trans hr')
  subst u'
  exact ⟨u, V5.Core.run_rtg hr, hat, hQ⟩

section

variable {K : Kernel} {A : List Assumption} {L : Launch} {g a b : Nat}

/-- The decoding certifies an unguarded sequential local path that preserves the named registers. -/
@[expose]
def checkFramedPath (keep : List Nat) (ops : List Instr) : Bool :=
  ops.all fun ins =>
    ins.guard.isNone && ins.op.isLocal && sequentialOp ins.op &&
      (writesRegs ins.op).all (fun r => !keep.contains r)

private theorem framedCross (hA : RulesFrame A) (hFree : V5.Core.NoSegments A)
    {keep : List Nat} (hlen : b ≤ K.code.length)
    (hc : checkFramedPath keep ((K.code.drop a).take (b - a)) = true)
    {t : TState} (ha : a ≤ t.pc) (hb : t.pc ≤ b) (ht : At t t.pc []) :
    (∃ u, Relation.ReflTransGen (Tau K A L g) t u ∧ At u b [] ∧
      ∀ r ∈ keep, u.regs r = t.regs r) ∨ V5.UbEnd K A L g t := by
  by_cases hpc : t.pc = b
  · exact .inl ⟨t, .refl, hpc ▸ ht, fun _ _ => rfl⟩
  have hcPc : t.pc < K.code.length := by omega
  let ins := K.code[t.pc]'hcPc
  have hcode : K.code[t.pc]? = some ins := List.getElem?_eq_getElem hcPc
  have hindex : (((K.code.drop a).take (b - a))[t.pc - a]?) = some ins := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le ha]
    exact hcode
  obtain ⟨⟨⟨hg, hl⟩, hs⟩, hw⟩ := by
    simpa only [Bool.and_eq_true] using List.all_eq_true.mp hc _ (List.mem_of_getElem? hindex)
  have hg' : ins.guard = none := Option.isNone_iff_eq_none.mp hg
  have guard : guardHolds t ins.guard = .ok true := by rw [hg']; rfl
  cases hex : execLocalA A L g t ins.op with
  | error f =>
    exact .inr ⟨t, f, .refl, V5.Core.out_ub ht.2.2.2.1 hcode guard hl hex⟩
  | ok u =>
    have hτ := V5.Core.out_tau ht.2.2.2.1 hcode guard hl hex
    have frame := execLocalA_frame hA hex hFree.segFreePc
    have hpu : u.pc = t.pc + 1 := by
      rcases frame.pc with hp | hbr
      · rw [hp, sequential_nextPc hs]
      · exact absurd hbr (sequential_noTable hs _)
    have hu : At u u.pc [] :=
      ⟨rfl, frame.sub.trans ht.2.1, frame.acc.trans ht.2.2.1, frame.fault.trans ht.2.2.2.1, trivial⟩
    have keepReg : ∀ r ∈ keep, u.regs r = t.regs r := by
      intro r hr
      apply frame.regs
      intro hm
      have hw' := List.all_eq_true.mp hw r hm
      simp only [List.contains_iff_mem.mpr hr, Bool.not_true, Bool.false_eq_true] at hw'
    rcases framedCross hA hFree hlen hc (show a ≤ u.pc by omega) (show u.pc ≤ b by omega) hu with
      ⟨v, hl', hv, hf⟩ | hd
    · exact .inl ⟨v, .head hτ hl', hv, fun r hr => (hf r hr).trans (keepReg r hr)⟩
    · exact .inr (V5.Core.Machine.dead_of_tau hτ hd)
termination_by b - t.pc
decreasing_by omega

theorem framedSegment {L : Launch} {g a b : Nat} {F G : List (Nat × Value)}
    (hab : a ≤ b) (hlen : b ≤ kernel.code.length)
    (hc : checkFramedPath (G.map Prod.fst) ((kernel.code.drop a).take (b - a)) = true)
    (hG : ∀ p ∈ G, p ∈ F) : SegU kernel Assumptions.all L g a F b G := by
  intro t ht
  rcases framedCross rulesFrame noSegments hlen hc ht.1.ge (ht.1 ▸ hab)
      ⟨rfl, ht.2.1, ht.2.2.1, ht.2.2.2.1, trivial⟩ with ⟨u, hl, hu, hr⟩ | hd
  · refine .inl ⟨u, hl, At.mono hu ?_⟩
    refine holds_of_mem fun r v hm => ?_
    rw [hr r (List.mem_map_of_mem hm)]
    exact holds_mem ht.2.2.2.2 (hG (r, v) hm)
  · exact .inr hd

end

section

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- The tags `e'` are among the tags `e`. -/
@[expose]
def checkTagSubset (e' e : TagEnv) : Bool := e'.all fun p => e.lookup p.1 == some p.2

theorem typedSubset {e e' : TagEnv} {t : TState}
    (h : checkTagSubset e' e = true) (ht : EnvTyped e t) : EnvTyped e' t := by
  intro r tg hr
  have hm := lookup_mem hr
  simp only [checkTagSubset, List.all_eq_true, beq_iff_eq] at h
  exact ht r tg (h _ hm)

theorem typedSelectFact {Q : TState → Prop} {a b : Nat} {F G : List (Nat × Value)} {r : Nat}
    {x : Value} (hm : (r, x) ∈ F) (h : TagPath K A L g Q a ((r, x) :: F) b G) :
    TagPath K A L g Q a F b G := fun t ht hq =>
  h t ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, holds_mem ht.2.2.2.2 hm, ht.2.2.2.2⟩ hq

private theorem branchWithFrame {t : TState} {pc target p : Nat} {uni : Bool}
    {F : List (Nat × Value)}
    (hc : K.code[pc]? = some ⟨some (p, false), .bra target uni⟩) (pick : Bool) (h : At t pc F)
    (hp : t.regs p = some (.pred pick))
    (hL : ∀ a ∈ A, a.localRule L g t (.bra target uni) = none)
    (hA : V5.Core.SegFreePc A pc) :
    ∃ u, V5.Core.run K A L g 1 t = some u ∧ u.regs = t.regs ∧
      At u (if pick then target else pc + 1) F := by
  cases pick with
  | false =>
    refine ⟨skip t, ?_, rfl, by simp [skip, h.1], rfl, rfl, h.2.2.2.1, h.2.2.2.2⟩
    simp [V5.Core.run, V5.Core.tauStep, out, h.1, h.2.2.2.1, hc, guardHolds, readReg, hp,
      bind, Except.bind, pure, Except.pure]
  | true =>
    refine ⟨{t with pc := target}, ?_, rfl, rfl, h.2⟩
    simp [V5.Core.run, V5.Core.tauStep, out, h.1, h.2.2.2.1, hc, guardHolds, readReg, hp,
      bind, Except.bind, pure, Except.pure, hA.exec, execLocalRule_of_none hL, execLocal,
      Op.rule, execBranch, Op.isLocal]

/-- **A branch under the tag invariant.** -/
theorem typedBranch {qt : Nat → TagEnv} {pc pred target : Nat} {uni : Bool}
    {F : List (Nat × Value)} (pick : Bool)
    (hc : K.code[pc]? = some ⟨some (pred, false), .bra target uni⟩)
    (hL : ∀ t a, a ∈ A → a.localRule L g t (.bra target uni) = none)
    (hA : V5.Core.SegFreePc A pc)
    (hq : checkTagSubset (qt (if pick then target else pc + 1)) (qt pc) = true) :
    TagPath K A L g (QT qt) pc ((pred, .pred pick) :: F) (if pick then target else pc + 1) F := by
  intro t ht hQ
  obtain ⟨u, hl, hr, hu⟩ := branchWithFrame hc pick ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    ht.2.2.2.2.2⟩ ht.2.2.2.2.1 (hL t) hA
  refine ⟨u, V5.Core.run_rtg hl, hu.mono hu.2.2.2.2, ?_⟩
  have hQ' : EnvTyped (qt pc) t := by simpa [QT, ht.1] using hQ
  have : EnvTyped (qt (if pick then target else pc + 1)) u := by
    intro r tg hr'
    rw [hr]
    exact typedSubset hq hQ' r tg hr'
  simpa [QT, hu.1] using this

/-- **An exact piece that does not touch the tagged registers**: a strict segment whose stretch
preserves the tagged registers, as checked by `checkLinearFrame`, and whose tags are among those
of `qt a`. -/
theorem typedFrameSegment {qt : Nat → TagEnv} {a b n : Nat} {F G : List (Nat × Value)}
    (hA : RulesFrame A) (hseg : Seg K A L g n a F b G) (hn : n = b - a) (hlen : b ≤ K.code.length)
    (hab : a ≤ b) (hS : PlainSegs A a b)
    (hB : checkLinearFrame ((K.code.drop a).take n) ((qt b).map Prod.fst) = true)
    (hq : checkTagSubset (qt b) (qt a) = true) : TagPath K A L g (QT qt) a F b G := by
  intro t ht hQ
  obtain ⟨u, hu, hAt⟩ := hseg t ht
  have hlen' : ((K.code.drop a).take n).length = n := by
    simp only [List.length_take, List.length_drop]; omega
  have hrun : V5.Core.run K A L g n t = some u := hu
  have hfr := linearRunRegisters hA n a _ rfl hlen' hB
    (fun i hi => hS (a + i) (by omega) (by omega)) ht.1 ht.2.2.2.1 hrun
  refine ⟨u, V5.Core.run_rtg hu, hAt, ?_⟩
  have hQ' : EnvTyped (qt a) t := by simpa [QT, ht.1] using hQ
  have hT := typedSubset hq hQ'
  intro r tg hr
  rw [hAt.1] at hr
  rw [hfr r (List.mem_map_of_mem (f := Prod.fst) (lookup_mem hr))]
  exact hT r tg hr

/-- A branch under the tag invariant whose target's tags may include some that the state's
facts give (`ex`). -/
theorem typedBranchWithFacts {qt : Nat → TagEnv} {pc pred target : Nat} {uni : Bool} {ex : TagEnv}
    {F : List (Nat × Value)} (pick : Bool)
    (hc : K.code[pc]? = some ⟨some (pred, false), .bra target uni⟩)
    (hL : ∀ t a, a ∈ A → a.localRule L g t (.bra target uni) = none)
    (hA : V5.Core.SegFreePc A pc)
    (hex : ∀ t : TState, Holds t.regs F → EnvTyped ex t)
    (hq : ∀ x ∈ qt (if pick then target else pc + 1),
      (qt pc).lookup x.1 = some x.2 ∨ ex.lookup x.1 = some x.2) :
    TagPath K A L g (QT qt) pc ((pred, .pred pick) :: F) (if pick then target else pc + 1) F := by
  intro t ht hQ
  obtain ⟨u, hl, hr, hu⟩ := branchWithFrame hc pick ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
    ht.2.2.2.2.2⟩ ht.2.2.2.2.1 (hL t) hA
  refine ⟨u, V5.Core.run_rtg hl, hu.mono hu.2.2.2.2, ?_⟩
  have hQ' : EnvTyped (qt pc) t := by simpa [QT, ht.1] using hQ
  have hE : EnvTyped ex t := hex t ht.2.2.2.2.2
  have : EnvTyped (qt (if pick then target else pc + 1)) u := by
    intro r tg hr'
    rw [hr]
    rcases hq _ (lookup_mem hr') with h | h
    · exact hQ' r tg h
    · exact hE r tg h
  simpa [QT, hu.1] using this

/-- A fact whose bit pattern is nonzero tags its register `nz`. -/
theorem typedNonzeroFact {F : List (Nat × Value)} {t : TState} {r w : Nat} {x : BitVec 64}
    (hm : (r, .bits w x) ∈ F) (hz : x.toNat % 2 ^ w ≠ 0) (h : Holds t.regs F) :
    EnvTyped [(r, .nonzero w)] t := by
  intro r' tg hl
  simp only [List.lookup] at hl
  split at hl
  · rename_i hr
    simp only [beq_iff_eq] at hr
    simp only [Option.some.injEq] at hl
    subst hl; subst hr
    refine ⟨_, holds_mem h hm, x, rfl, ?_⟩
    have hword : intOf .u w (truncBits w x) = ↑(x.toNat % 2 ^ w) := by
      simp [intOf, V5.Arith.truncBits_toNat]
    rw [hword]
    exact_mod_cast hz
  · simp at hl


end

/-- Lookups certify the inclusion of a segment's unchanged output facts. -/
@[expose]
def SelectFacts (facts : List (Nat × Value)) : List (Nat × Value) → Prop
  | [] => True
  | (r, v) :: rest => facts.lookup r = some v ∧ SelectFacts facts rest

theorem SelectFacts.subset {facts output : List (Nat × Value)} (h : SelectFacts facts output) :
    ∀ p ∈ output, p ∈ facts := by
  induction output with
  | nil => simp
  | cons p rest ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact lookup_mem h.1
    · exact ih h.2 q hq

/-- The tags of selected inputs of a checked control path. -/
@[expose]
def checkFactTags (facts : List (Nat × Value)) : TagEnv → Bool
  | [] => true
  | (r, tag) :: rest => (facts.lookup r).any (fun v => tagOf v == some tag) &&
      checkFactTags facts rest

theorem checkFactTags_sound {F : List (Nat × Value)} :
    ∀ {Ft : TagEnv}, checkFactTags F Ft = true → FactTags F Ft
  | [], _ => trivial
  | (r, tag) :: rest, h => by
    simp only [checkFactTags, Bool.and_eq_true] at h
    refine ⟨?_, checkFactTags_sound h.2⟩
    cases hr : F.lookup r with
    | none => simp [hr, Option.any] at h
    | some v => simpa [hr, Option.any] using h.1

theorem restrictPlainSegs {A : List Assumption} {a b a' b' : Nat}
    (h : PlainSegs A a b) (h₁ : a ≤ a') (h₂ : b' ≤ b) : PlainSegs A a' b' :=
  fun pc ha hb => h pc (by omega) (by omega)

/-- Evaluate a checked path on the known inputs to propose a checkpoint state. -/
@[expose]
noncomputable def pathCheckpoint (A : List Assumption) (L : Launch) (g pc : Nat)
    (path : List (Nat × Instr)) (facts : List (Nat × Value)) : Option TState :=
  V5.Cert.execPath A L g path { pc := pc, regs := V5.Cert.toRegs facts }

private meta structure ControlPiece where
  start : Nat
  stop : Nat
  exactStep : Bool
  live : Array Nat

@[expose]
def carryFlags : Op → Bool × Bool
  | .int i =>
    match i.op with
    | .addCarry cin cout | .subCarry cin cout | .madCarry _ cin cout => (cin, cout)
    | _ => (false, false)
  | _ => (false, false)

/-- Keep producers of live registers and of required carry flags in exact path pieces. -/
private meta def controlPieces (start : Nat) (instrs : Array Expr) (targets : Array Nat) :
    MetaM (List ControlPiece) := do
  let mut live := targets
  let mut pieces := []
  let mut carryNeeded := false
  for j in [:instrs.size] do
    let i := instrs.size - j - 1
    let pc := start + i
    let ins := instrs[i]!
    let op ← whnfD (ins.getArg! 1)
    let writes ← decodedRegs (← mkAppM ``V5.Cert.instrWrites #[ins])
    let flags ← whnfD (← mkAppM ``carryFlags #[op])
    let cin := (← whnfD (flags.getArg! 2)).isConstOf ``Bool.true
    let cout := (← whnfD (flags.getArg! 3)).isConstOf ``Bool.true
    let exactStep := carryNeeded || writes.any live.contains
    carryNeeded := (carryNeeded && !cout) || (exactStep && cin)
    match pieces with
    | (p : ControlPiece) :: rest =>
      if p.exactStep == exactStep then
        pieces := { p with start := pc } :: rest
      else
        pieces := ⟨pc, pc + 1, exactStep, live⟩ :: pieces
    | [] => pieces := [⟨pc, pc + 1, exactStep, live⟩]
    if exactStep then
      let reads ← decodedRegs (← mkAppM ``V5.Cert.instrReads #[ins])
      live := live.filter (!writes.contains ·)
      for r in reads do
        unless live.contains r do
          live := live.push r
  return pieces

private meta def registerValues (facts : Expr) : MetaM (Std.HashMap Nat Expr) := do
  let (extra, table) ← splitCertFacts facts
  let mut values := {}
  if let some (rs, f) := table then
    for r in ← decodedRegs rs do
      values := values.insert r (mkApp f (mkNatLit r))
  for e in extra.reverse do
    let p ← whnfD e
    values := values.insert (← decodedNat (p.getArg! 2)) (p.getArg! 3)
  return values

private meta def registerTags (values : Std.HashMap Nat Expr) (regs : Array Nat) : MetaM Expr := do
  let pair ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``VTag]
  let mut tags := #[]
  for (r, v) in values.toList.mergeSort (fun x y => x.1 ≤ y.1) do
    unless regs.contains r do continue
    let v ← whnfD v
    if v.isAppOfArity ``Value.bits 2 then
      let w ← decodedNat (v.getArg! 0)
      let tag := mkApp (mkConst ``VTag.bits) (mkNatLit w)
      tags := tags.push (← mkAppM ``Prod.mk #[mkNatLit r, tag])
    else if v.isAppOfArity ``Value.pred 1 then
      tags := tags.push (← mkAppM ``Prod.mk #[mkNatLit r, mkConst ``VTag.pred])
  mkListLit pair tags.toList

private meta def evalControlPath
    (typed : Option (TSyntax `term × TSyntax `term × TSyntax `term))
    (close : TSyntax `Lean.Parser.Tactic.tacticSeq) : TacticM Unit :=
  withMainContext do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    let isTyped := typed.isSome
    let expected := if isTyped then ``TagPath else ``SegU
    let offset := if isTyped then 5 else 4
    unless target.isAppOfArity expected (offset + 4) do
      throwError "expected a control segment of type {expected}"
    let args := target.getAppArgs
    let start ← decodedNat args[offset]!
    let stop ← decodedNat args[offset + 2]!
    unless start ≤ stop do throwError "backward control path"
    let mut input := args[offset + 1]!
    let finish := args[offset + 3]!
    let outputs ← registerValues finish
    let pair ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Value]
    let code ← mkAppM ``Kernel.code #[args[0]!]
    let instrPair ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Instr]
    let mut instrs := #[]
    let mut instructions := #[]
    let mut remaining ← mkAppM ``List.drop #[mkNatLit start, code]
    for pc in [start:stop] do
      let cell ← whnfD remaining
      unless cell.isAppOfArity ``List.cons 3 do throwError "no instruction at {pc}"
      let ins ← whnfD (cell.getArg! 1)
      instrs := instrs.push (← mkAppM ``Prod.mk #[mkNatLit pc, ins])
      instructions := instructions.push ins
      remaining := cell.getArg! 2
    let pieces ← controlPieces start instructions outputs.toArray.unzip.1
    for p in if pieces.isEmpty then [⟨start, stop, false, #[]⟩] else pieces do
      let last := p.stop == stop
      let lo := p.start - start
      let hi := p.stop - start
      let known ← registerValues input
      let output ← if last then pure finish else do
        let checkpoint ← if p.exactStep then do
          let path ← mkListLit instrPair (instrs.extract lo hi).toList
          let result ← whnfD (← mkAppM ``pathCheckpoint
            #[args[1]!, args[2]!, args[3]!, mkNatLit p.start, path, input])
          unless result.isAppOfArity ``Option.some 2 do
            throwError "cannot evaluate the path to checkpoint {p.stop}"
          pure (some (result.getArg! 1))
          else pure none
        let mut entries := #[]
        for r in p.live do
          let value ← match checkpoint with
            | some t => do
              let result ← whnfD (← mkAppM ``TState.regs #[t, mkNatLit r])
              unless result.isAppOfArity ``Option.some 2 do
                throwError "cannot compute register {r} at checkpoint {p.stop}"
              pure (result.getArg! 1)
            | none =>
              let some value := known[r]? | throwError "missing register {r} at {p.start}"
              pure value
          entries := entries.push (← mkAppM ``Prod.mk #[mkNatLit r, value])
        mkListLit pair entries.toList
      unless last do
        let mid ← Term.exprToSyntax output
        let pc := quote p.stop
        evalTactic (← if isTyped then
          `(tactic| refine TagPath.comp (b := $pc) (G := $mid) ?_ ?_)
          else `(tactic| refine SegU.comp (b := $pc) (G := $mid) ?_ ?_))
      let keys ← Term.exprToSyntax (← quotedRegs (← decodedRegs
        (← mkAppM ``List.map #[← mkAppOptM ``Prod.fst
          #[some (mkConst ``Nat), mkConst ``Value], output])))
      let n := quote (p.stop - p.start)
      if let some (qt, rules, segments) := typed then
        let mut regs := #[]
        for ins in instructions.extract lo hi do
          regs := regs ++ (← decodedRegs (← mkAppM ``V5.Cert.instrReads #[ins]))
        let ft ← Term.exprToSyntax (← registerTags known regs)
        let mut proof ← `(term| (show V5.Cert.checkCodeTable kernel [] from rfl))
        for pc in (List.range (p.stop - p.start)).reverse do
          let literal : TSyntax `num := ⟨Syntax.mkNumLit (toString (p.start + pc))⟩
          proof ← `(term| certPathCons (mla_code% $literal) $proof)
        let mut written := #[]
        for ins in instructions.extract lo hi do
          written := written ++ (← decodedRegs (← mkAppM ``V5.Cert.instrWrites #[ins]))
        let writes ← Term.exprToSyntax (← quotedRegs written)
        if p.exactStep then
          evalTactic (← `(tactic| focus
            first
            | refine exactTypedPath $qt (Ft := $ft) (written := $writes) $proof
                (by decide +kernel) (typedPathRules $rules (by decide +kernel))
                (by decide +kernel) rfl (checkFactTags_sound (by rfl)) ?_
            | refine typedFrameSegment rulesFrame (n := $n) ?_ rfl
                (by decide +kernel) (by decide +kernel)
                (restrictPlainSegs $segments (by decide +kernel) (by decide +kernel))
                (by decide +kernel) (by decide +kernel)
            intro t ht
            cert_path_frame ht using $close))
        else
          evalTactic (← `(tactic| focus
            refine strictTypedPath $qt (Ft := $ft) (clobber := $writes) $proof
              (by decide +kernel) (typedPathRules $rules (by decide +kernel))
              (by decide +kernel) rfl (checkFactTags_sound (by rfl))
              (by
                change (List.all $keys (fun r => !(List.contains $writes r))) = true
                decide +kernel) ?_
            apply SelectFacts.subset
            repeat' apply And.intro rfl
            exact True.intro))
      else if p.exactStep then
        evalTactic (← `(tactic| focus
          apply SegU.of_seg (n := $n)
          intro t ht
          cert_path_frame ht using $close))
      else
        evalTactic (← `(tactic| focus
          apply framedSegment (by decide +kernel) (by decide +kernel)
            (by
              change checkFramedPath $keys _ = true
              decide +kernel)
          apply SelectFacts.subset
          repeat' apply And.intro rfl
          exact True.intro))
      input ← instantiateMVars output

/-- Discharge a control stretch whose intermediate instructions may fault. -/
elab "ctl_seg " "using " close:tacticSeq : tactic => evalControlPath none close

macro "ctl_seg" : tactic => `(tactic| ctl_seg using rfl)

/-- Discharge a control stretch under a register typing invariant. -/
elab "typed_ctl_seg " qt:term:max ", " rules:term:max ", " segments:term:max : tactic => do
  evalControlPath (some (qt, rules, segments)) (← `(tacticSeq| rfl))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
