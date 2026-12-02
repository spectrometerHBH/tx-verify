-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Words
public import Kernels.InklingRelDecode.Proof.Softmax.Data.Round
public import Kernels.InklingRelDecode.Proof.Softmax.Data.WordsCheck
public import Kernels.InklingRelDecode.Proof.Softmax.Data.WordsScan

/-! ## Softmax.Data.Update -/

section

public section

/-! # The round's registers as the rescale run leaves them -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

noncomputable section
variable {L : Launch}

theorem dFS_round {s : Site} (hr : inRound s = true) (v : Vals) (h1 : s ≠ .waitLdO)
    (h2 : s ≠ .bar24) (h3 : s ≠ .stO) :
    dFS L s v = [(498, scaleW L), (1914, v.m)] ++ alphaFacts L v := by
  cases s <;> simp_all [dFS, inRound]

/-- The round's facts are among the facts of every site of the round. -/
theorem round_sub {s : Site} (hr : inRound s = true) (v : Vals) :
    ∀ x ∈ [(498, scaleW L), (1914, v.m)] ++ alphaFacts L v, x ∈ dFS L s v := by
  by_cases h1 : s = .waitLdO
  · subst h1; exact round_sub_rs0 v
  by_cases h2 : s = .bar24 ∨ s = .stO
  · rcases h2 with rfl | rfl <;> exact round_sub_rs2 v
  rw [dFS_round hr v h1 (fun h => h2 (.inl h)) (fun h => h2 (.inr h))]
  exact fun _ h => h

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.Phase -/

section

public section

/-! # The facts of the update crossing by position

On the way from the round to the barrier of pc 999 the thread runs through code the control
machine decides by branches (the first round's skip, the skipped rescale, the end of the O
rescale). The facts are given by position: the round's before pc 949, the new running maximum
from pc 950 to pc 999. The control machine says where the thread stops. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (Holds)
open PTX.V5.Core (Stops)
open RegisterFacts (factsFrom holds_factsFrom_mono holds_mem holds_of_mem holds_of_pointwise)
open RegisterFacts (mem_factsFrom)
open PhaseFacts (TabAt evAtB inIvs phi rtg_table tabScan)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {L : Launch} {g : Nat}

/-- After the update (pcs 950 to 999) the running maximum is the new one. -/
@[expose] def updPost (pc : Nat) : Bool := decide (950 ≤ pc ∧ pc ≤ 999)

@[expose] def updKeys (pc : Nat) : List Nat :=
  if updPost pc then [498, 1914] else [498, 1914, 1522, 168, 507]

@[expose] def updSpec (pc : Nat) : Bool := decide (pc = 949)

/-- The values before the update. -/
@[expose] def updV1 (L : Launch) (m mx : Value) : Nat → Value := Lib.alphaVal (scaleW L) m mx

/-- The values after the update. -/
@[expose] def updV2 (L : Launch) (m mx : Value) (r : Nat) : Value :=
  if r = 1914 then Lib.mNext (scaleW L) m mx else Lib.alphaVal (scaleW L) m mx r

/-- **The update step**: the table's facts of pc 949 give those of pc 950. -/
theorem upd_spec {ivs : List (Nat × Nat)} (hiv : inIvs ivs 950 = true) (m mx : Value) :
    ∀ pc, updSpec pc = true → inIvs ivs pc = true → ∀ t t1 : TState, t.pc = pc →
      TabAt updKeys updPost (updV1 L m mx) (updV2 L m mx) t →
      Tau kernel Assumptions.all L g t t1 →
      ((inIvs ivs t1.pc || evAtB kernel t1.pc) = true ∧
        TabAt updKeys updPost (updV1 L m mx) (updV2 L m mx) t1) ∨
        V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t1 := by
  intro pc hsp _ t t1 hpc hT ht1
  simp only [updSpec, decide_eq_true_eq] at hsp
  subst hsp
  obtain ⟨hsub, hacc, hH⟩ := hT
  have hfault : t.fault = none := by
    unfold Tau out at ht1
    cases hf : t.fault with
    | none => rfl
    | some f => rw [hf] at ht1; cases ht1
  have hpost : updPost 949 = false := by decide
  have hF : Holds t.regs (factsFrom [1914, 1522, 168, 498] (Lib.alphaVal (scaleW L) m mx)) := by
    rw [hpc] at hH
    simp only [phi, hpost, Bool.false_eq_true, ↓reduceIte, updKeys] at hH
    exact holds_factsFrom_mono hH (by decide)
  let c := scaleW L
  obtain ⟨b, hb⟩ := Ref.SoftmaxVals.alphaVal_168 c m mx
  have regPred := holds_mem hF (mem_factsFrom (show 168 ∈ [1914, 1522, 168, 498] by simp))
  have regM := holds_mem hF (mem_factsFrom (show 1914 ∈ [1914, 1522, 168, 498] by simp))
  have regMx := holds_mem hF (mem_factsFrom (show 1522 ∈ [1914, 1522, 168, 498] by simp))
  have regC := holds_mem hF (mem_factsFrom (show 498 ∈ [1914, 1522, 168, 498] by simp))
  rw [hb] at regPred
  rw [alphaVal_m] at regM
  rw [alphaVal_mx] at regMx
  rcases Ref.SoftmaxVals.upd_step (L := L) (g := g) hpc hfault regPred regM regMx with hex | hex
  · exact ((V5.Core.not_tau_of_stops ⟨_, hex.choose_spec⟩) ht1).elim
  · have he : t1 = PTX.next (setReg t 1914 (if b then m else mx)) := by
      exact (Out.tau.inj (ht1.symm.trans hex))
    subst t1
    have hpc' : (PTX.next (setReg t 1914 (if b then m else mx))).pc = 950 := by
      simp [PTX.next, setReg, hpc]
    refine .inl ⟨by rw [hpc']; simp [hiv], by simpa [PTX.next, setReg] using hsub,
      by simpa [PTX.next, setReg] using hacc, ?_⟩
    have hp : updPost 950 = true := by decide
    simp only [hpc', phi, updKeys, hp, ↓reduceIte, factsFrom, List.map_cons, List.map_nil, Holds]
    have hsel : Lib.mNext (scaleW L) m mx = if b then m else mx :=
      Ref.SoftmaxVals.mNext_eq hb
    exact ⟨by simpa [PTX.next, setReg, updV2] using regC,
      by simp [PTX.next, setReg, updV2, hsel], trivial⟩

/-- The table's facts at a position that the machine's data facts follow from. -/
theorem phi_round {s : Site} (hs : s = .waitO ∨ s = .ldO) (v : Vals) {R : Nat → Option Value}
    (h : Holds R (phi updKeys updPost (updV1 L v.m v.mx) (updV2 L v.m v.mx) s.pc)) :
    Holds R (dFS L s v) := by
  rcases hs with rfl | rfl
  all_goals
    refine holds_of_mem fun r x hm => holds_mem h ?_
    simp [dFS, inRound, alphaFacts, phi, updKeys, updPost, updV1, factsFrom, Site.pc,
      alphaVal_c, alphaVal_m, alphaVal_mx] at hm ⊢
    exact hm

theorem phi_bar20 (m mx : Value) (v : Vals) (hv : v.m = Lib.mNext (scaleW L) m mx)
    {R : Nat → Option Value}
    (h : Holds R (phi updKeys updPost (updV1 L m mx) (updV2 L m mx) 999)) :
    Holds R (dFS L .bar20 v) := by
  refine holds_of_mem fun r x hm => holds_mem h ?_
  simp [dFS, inRound, phi, updKeys, updPost, updV2, factsFrom, alphaVal_c, hv] at hm ⊢
  exact hm

/-- **The data step after the event**: the facts by position at the stop the control machine
names (`F`, the facts of the stop's site). -/
theorem goal_tab {ivs : List (Nat × Nat)} {keys : Nat → List Nat} {post spec : Nat → Bool}
    {V1 V2 : Nat → Value} {F : List (Nat × Value)} {u : TState} {q : Nat}
    (hscan : tabScan kernel ivs keys post spec = true)
    (hS : ∀ pc, inIvs ivs pc = true → spec pc = false → V5.Core.SegFreePc Assumptions.all pc)
    (hspec : ∀ pc, spec pc = true → inIvs ivs pc = true → ∀ t t1 : TState, t.pc = pc →
      TabAt keys post V1 V2 t →
      Tau kernel Assumptions.all L g t t1 →
      ((inIvs ivs t1.pc || evAtB kernel t1.pc) = true ∧ TabAt keys post V1 V2 t1) ∨
        V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t1)
    (hu : (inIvs ivs u.pc || evAtB kernel u.pc) = true) (hT : TabAt keys post V1 V2 u)
    (hstops : (∀ t'', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t'' →
      Stops kernel Assumptions.all L g t'' → t''.pc = q) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u)
    (hconv : ∀ R, Holds R (phi keys post V1 V2 q) → Holds R F) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Holds t'.regs F) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  by_cases hD : V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u
  · exact .inr hD
  refine .inl fun t' hr hs => ?_
  rcases hstops with hst | hd
  · rcases rtg_table (g := g) Lib.rulesFrame hscan hS hspec hu hT hr with
      ⟨-, -, -, hh⟩ | hd
    · rw [hst t' hr hs] at hh
      exact hconv _ hh
    · exact absurd hd hD
  · exact absurd hd hD

/-- The round's data facts are the table's before the update. -/
theorem dFS_phi {s : Site} (hs : inRound s = true) (v : Vals) {pc : Nat} (hpc : updPost pc = false)
    {R : Nat → Option Value} (h : Holds R (dFS L s v)) :
    Holds R (phi updKeys updPost (updV1 L v.m v.mx) (updV2 L v.m v.mx) pc) := by
  replace h : Holds R ([(498, scaleW L), (1914, v.m)] ++ alphaFacts L v) :=
    holds_of_mem fun r x hm => holds_mem h (round_sub hs v _ hm)
  refine holds_of_pointwise fun r hr => ?_
  simp only [updKeys, hpc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  simp only [hpc, Bool.false_eq_true, ↓reduceIte, updV1]
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [alphaVal_c]; exact holds_mem h (by simp)
  · rw [alphaVal_m]; exact holds_mem h (by simp)
  · rw [alphaVal_mx]; exact holds_mem h (by simp [alphaFacts])
  · exact holds_mem h (by simp [alphaFacts])
  · exact holds_mem h (by simp [alphaFacts])

/-- The state after an event that keeps the registers of the table. -/
theorem tab_of {t u : TState} {s : Site} (hs : inRound s = true) (v : Vals)
    (hreg : Holds t.regs (dFS L s v)) (hsub : u.sub = 0) (hacc : u.acc = []) {pc : Nat}
    (hpc : u.pc = pc) (hpost : updPost pc = false)
    (hkept : ∀ r ∈ [498, 1914, 1522, 168, 507], u.regs r = t.regs r) :
    TabAt updKeys updPost (updV1 L v.m v.mx) (updV2 L v.m v.mx) u := by
  refine ⟨hsub, hacc, ?_⟩
  rw [hpc]
  have h2 := dFS_phi hs v hpost hreg
  refine holds_of_mem fun r y hm => ?_
  obtain ⟨r', hr', he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  simp only [updKeys, hpost, Bool.false_eq_true, ↓reduceIte] at hr'
  rw [hkept r' hr']
  exact holds_mem h2 hm

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.WordsJump -/

section

public section

/-! # The moves of the bias words as jumps of the table

Each position of `wSpec` is one instruction, an item of a run: its step gives the table's facts
of the next position (`jump_item`), from the Boolean checks `wOk` and the values of `wV1`/`wV2`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Core (run)
open RegisterFacts (holds_mem holds_of_pointwise mem_factsFrom)
open LocalFacts (dead_of_error tau_of_ok)
open PhaseFacts (TabAt TabGood inIvs)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {L : Launch} {g : Nat}

theorem wval {k : WK} {ws : Nat → Value} {pc : Nat} {sp : WSp} (h : wSpec pc = some sp)
    (hws : 679 ≤ pc → pc < 807 → inIvs (wIvs k) pc = true → ∀ i, ws i = dflt)
    (hin : inIvs (wIvs k) pc = true) (hp : pc = 1122 ∨ wPost (pc + 1) = wPost pc)
    (hn : pc ≠ 1122 ∨ ∀ r ∈ wKeys k 1123, ¬(r = 332 ∨ 334 ≤ r ∧ r < 397)) :
    ∀ r ∈ wKeys k (pc + 1), (if wPost (pc + 1) then wV2 ws else wV1 ws) r =
      sp.upd (if wPost pc then wV2 ws else wV1 ws) r := by
  intro r hr
  unfold wSpec at h
  split_ifs at h with h1 h2 h3 h4 h5
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = false := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = false := by simp [wPost]; omega
    simp only [e0, e1, WSp.upd, WSp.out, WSp.dst, Bool.false_eq_true, ↓reduceIte,
      wV1_199, mv16E, dflt_bytes]
    split_ifs with hd
    · have : r = 263 + (pc - 679) / 2 := hd
      subst this
      rw [wV1_pre ws (by omega), hws h1.1 h1.2.1 hin]
      rfl
    · rfl
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = false := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = false := by simp [wPost]; omega
    simp only [e0, e1, WSp.upd, WSp.out, WSp.dst, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hd
    · have : r = 1916 + (pc - 816) := hd
      subst this
      rw [wV1_pack ws (by omega), wV1_pre ws (by omega), show 264 + 2 * (pc - 816) =
        263 + (2 * (pc - 816) + 1) by omega, wV1_pre ws (by omega)]
      rfl
    · rfl
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = false := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = false := by simp [wPost]; omega
    simp only [e0, e1, WSp.upd, WSp.out, WSp.dst, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hd
    · have hm : 1947 - (pc - 1014) = 1916 + (31 - (pc - 1014)) := by omega
      rw [hm] at hd
      subst hd
      rw [wV1_pack ws (by omega), wV1_nxt ws (by omega), wV1_nxt ws (by omega)]
      rfl
    · rfl
  · obtain rfl := Option.some.inj h
    subst h4
    have e0 : wPost 1122 = false := by decide
    have e1 : wPost (1122 + 1) = true := by decide
    simp only [e0, e1, WSp.upd, WSp.out, WSp.dst, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hd
    · subst hd
      rw [wV2_333]
      rfl
    · rcases hn with hn | hn
      · exact absurd rfl hn
      · exact wV2_of ws (hn r hr)
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = true := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = true := by simp [wPost]; omega
    simp only [e0, e1, WSp.upd, WSp.out, WSp.dst, ↓reduceIte, wV2_333,
      mv16E, dflt_bytes]
    split_ifs with hd
    · have : r = nxtReg ((pc - 1123) / 2) := hd
      subst this
      rw [wV2_nxt ws (by omega)]
      rfl
    · rfl

theorem wMove_exec (sp : WSp) {t : TState} (hp : intPc t.pc = true)
    (W : Nat → Value) (hW : ∀ r ∈ sp.srcs, t.regs r = some (W r)) :
    execLocalA Assumptions.all L g t sp.op =
      (sp.out W).map fun v => PTX.next (setReg t sp.dst v) := by
  have hemu : Assumptions.emuSites.contains t.pc = false := by
    exact emu_lt (of_decide_eq_true hp).1
  exact Ref.SoftmaxVals.wsp_exec W hemu hW

/-- **The moves of a path are jumps of its table.** -/
theorem w_jump (k : WK) (ws : Nat → Value)
    (hws : ∀ pc, 679 ≤ pc → pc < 807 → inIvs (wIvs k) pc = true → ∀ i, ws i = dflt) :
    ∀ pc, wSpecB pc = true → inIvs (wIvs k) pc = true → ∀ t : TState, t.pc = pc →
      t.fault = none → TabAt (wKeys k) wPost (wV1 ws) (wV2 ws) t →
      (∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t w ∧ t ≠ w ∧
        TabGood kernel (wIvs k) (wKeys k) wPost (wV1 ws) (wV2 ws) w) ∨
        V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  intro pc hsp hin t hpc hf hT
  obtain ⟨sp, h⟩ := Option.isSome_iff_exists.mp hsp
  obtain ⟨hc, hk⟩ := wok_of k h
  simp only [wOkC, h, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  simp only [wOk, h, hin, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hk
  obtain ⟨⟨hint, hcode⟩, hp⟩ := hc
  obtain ⟨⟨⟨hrd, hcov⟩, hreg⟩, hn⟩ := hk
  obtain ⟨hsub, hacc, hR⟩ := hT
  let V := if wPost pc then wV2 ws else wV1 ws
  have hread : ∀ r ∈ sp.srcs, t.regs r = some (V r) := by
    intro r hr
    have hk : r ∈ wKeys k pc := by simpa using List.all_eq_true.mp hrd r hr
    rw [hpc] at hR
    exact holds_mem hR (mem_factsFrom hk)
  have hExec := wMove_exec (L := L) (g := g) sp (hpc ▸ hint) V hread
  have hfetch := hpc ▸ sp.code_of hcode
  have hlocal : sp.op.isLocal = true := by cases sp <;> rfl
  cases hv : sp.out V with
  | error f =>
    exact .inr (dead_of_error hfetch hlocal hf (by simpa [hv, Except.map] using hExec))
  | ok v =>
    let w := next (setReg t sp.dst v)
    have htau : Tau kernel Assumptions.all L g t w :=
      tau_of_ok hfetch hlocal hf (by simpa [hv, Except.map, w] using hExec)
    have hwpc : w.pc = pc + 1 := by simp [w, next, setReg, hpc]
    refine .inl ⟨w, .single htau, fun e => by rw [← e] at hwpc; omega, ?_⟩
    refine ⟨hwpc ▸ (by simpa using hreg), hsub, hacc, ?_⟩
    rw [hwpc]
    apply holds_of_pointwise
    intro r hr
    have he := wval h (hws pc) hin hp (by
      rcases hn with hn | hn
      · exact .inl hn
      · exact .inr (fun r hr => by
          have := List.all_eq_true.mp hn r hr
          simp at this
          omega)) r hr
    change (if wPost (pc + 1) then wV2 ws else wV1 ws) r = sp.upd V r at he
    rw [he]
    by_cases hd : r = sp.dst
    · simp [w, next, setReg, WSp.upd, hd, hv, Ref.Vals.okVal]
    · have hk : r ∈ wKeys k pc := by
        have := List.all_eq_true.mp hcov r hr
        simpa [hd] using this
      rw [hpc] at hR
      simpa [w, next, setReg, WSp.upd, Function.update_of_ne hd, hd] using
        holds_mem hR (mem_factsFrom (val := V) hk)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end
