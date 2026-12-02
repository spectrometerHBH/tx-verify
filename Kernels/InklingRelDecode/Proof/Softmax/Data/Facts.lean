-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Softmax.Data.Machine

/-! ## Softmax.Data.Shape -/

section

public section

/-! # Where the round's sites sit in the control machine's successor

The round's sites (`inRound`) lead to each other and to `bar20` only, `bar20` from the three sites
the words are updated at; the shuffle of pc 1838 leads into the round; the sites before the loop
(`early`) have no successor outside them but the loop's. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

/-- The sites before the loop. -/
@[expose] def early : Site → Bool
  | .setMaxReg | .bar0 | .pre _ => true
  | _ => false

private theorem loop_round (e : Entry) (t i : Nat) : inRound (loopSite e t i) = false := by
  unfold loopSite; split <;> first | rfl | (split <;> rfl)

private theorem loop_early (e : Entry) (t i : Nat) : early (loopSite e t i) = false := by
  unfold loopSite; split <;> first | rfl | (split <;> rfl)

/-- **The successor of a control state** keeps the round's sites together. -/
theorem next_shape {e : Entry} {L : Launch} {g : Nat} {d dn : Control.D} {ev : Event}
    (step : Control.next e L g d ev = some (some dn)) :
    (d.site = .shfl5 → dn.site = .shfl6) ∧
    (d.site ≠ .shfl5 → inRound d.site = false → inRound dn.site = false) ∧
    (inRound d.site = true → inRound dn.site = true ∨
      (dn.site = .bar20 ∧ (d.site = .shfl6 ∨ d.site = .shfl12 ∨ d.site = .waitStO))) ∧
    (early dn.site = true → early d.site = true) := by
  obtain ⟨s, i, v⟩ := d
  cases s <;> simp only [Control.next, advance] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals dsimp only
  all_goals (try simp only [loop_round, loop_early]); all_goals simp_all [inRound, early]

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.Site -/

section

public section

/-! # Softmax register facts by site

The site determines which data facts are present. The running maximum is preserved across
events that do not update it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.EventFrame Control

noncomputable section

/-- The registers of the data facts of a site. -/
@[expose] def dKeys (s : Site) : List Nat :=
  match s with
  | .setMaxReg | .bar0 => [525]
  | .pre _ => [525, 498]
  | .epilogue => []
  | .waitLdO => (Ref.SoftmaxVals.rsFacts0 fun _ => b32 0).map Prod.fst
  | .bar24 | .stO => (Ref.SoftmaxVals.rsFacts2 fun _ => b32 0).map Prod.fst
  | s => [498, 1914] ++ if inRound s then [1522, 168, 507] else []

theorem dFS_keys (L : Launch) (s : Site) (v : Vals) : (dFS L s v).map Prod.fst = dKeys s := by
  cases s <;> rfl

/-- The sites whose events change a word of the data facts (or, for the preloads, may). -/
@[expose] def plainB : Site → Bool
  | .shfl5 | .shfl6 | .shfl12 | .waitStO | .ldO | .bar0 | .pre _ => false
  | _ => true

/-- The words of the data facts do not change at an event of a plain site. -/
theorem record_main {L : Launch} {d : D} (ev : Event) (z : Site) (h : plainB d.c.site = true) :
    (record L d ev z).main d.v := by
  unfold record
  split <;> simp_all [Vals.main, plainB] <;> split <;> simp

/-- The running maximum does not change at the other sites' events. -/
theorem record_m {L : Launch} {d : D} (ev : Event) (z : Site) (h6 : d.c.site ≠ .shfl6)
    (h12 : d.c.site ≠ .shfl12) (hw : d.c.site ≠ .waitStO) (h0 : d.c.site ≠ .bar0)
    (hp : ∀ j, d.c.site ≠ .pre j) : (record L d ev z).m = d.v.m := by
  unfold record
  split <;> simp_all <;> split <;> simp

/-- ... nor at a preload that does not leave the preloads. -/
theorem record_main_pre {L : Launch} {d : D} (ev : Event) (z : Site) (j : Fin 64)
    (h : d.c.site = .pre j) (hz : ¬loopB z) : (record L d ev z).main d.v := by
  unfold record
  split <;> simp_all [Vals.main, loopB]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.TabGoal -/

section

public section

/-! # Facts by position with jumps, at the first stop

The table's facts hold at the first stop after a state of the region, or the thread is dead
(`goal_tabJ`), given the stop's position; a segment of a generated run is a jump of the table
(`jump_segU`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (Holds)
open PTX.V5.Core (Stops)
open LocalFacts (SegU)
open PhaseFacts (TabAt TabGood evAtB inIvs phi rtg_tableJ tabScan)
open PTX PTX.Proof

noncomputable section
variable {L : Launch} {g : Nat}

/-- **The table's facts hold at the first stop**, or the thread is dead. -/
theorem goal_tabJ {ivs : List (Nat × Nat)} {keys : Nat → List Nat} {post spec : Nat → Bool}
    {V1 V2 : Nat → Value} {F : List (Nat × Value)} {u : TState} {q : Nat}
    (hscan : tabScan kernel ivs keys post spec = true)
    (hS : ∀ pc, inIvs ivs pc = true → spec pc = false → V5.Core.SegFreePc Assumptions.all pc)
    (hjump : ∀ pc, spec pc = true → inIvs ivs pc = true → ∀ t : TState, t.pc = pc →
      t.fault = none → TabAt keys post V1 V2 t →
      (∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t w ∧ t ≠ w ∧
        TabGood kernel ivs keys post V1 V2 w) ∨
        V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t)
    (hu : TabGood kernel ivs keys post V1 V2 u)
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
  · rcases rtg_tableJ Lib.rulesFrame hscan hS hjump hu hr hs with ⟨-, -, -, hh⟩ | hd
    · rw [hst t' hr hs] at hh
      exact hconv _ hh
    · exact absurd hd hD
  · exact absurd hd hD

/-- **A segment of a run is a jump of the table.** -/
theorem jump_segU {ivs : List (Nat × Nat)} {keys : Nat → List Nat} {post : Nat → Bool}
    {V1 V2 : Nat → Value} {s q : Nat} {F G : List (Nat × Value)}
    (h : SegU kernel Assumptions.all L g s F q G) (hne : s ≠ q)
    (hq : (inIvs ivs q || evAtB kernel q) = true)
    (hF : ∀ R, Holds R (phi keys post V1 V2 s) → Holds R F)
    (hG : ∀ R, Holds R G → Holds R (phi keys post V1 V2 q)) :
    ∀ t : TState, t.pc = s → t.fault = none → TabAt keys post V1 V2 t →
      (∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t w ∧ t ≠ w ∧
        TabGood kernel ivs keys post V1 V2 w) ∨
        V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  intro t hpc hf hT
  obtain ⟨hsub, hacc, hH⟩ := hT
  rcases h t ⟨hpc, hsub, hacc, hf, hF _ (hpc ▸ hH)⟩ with ⟨u, hr, hu⟩ | hd
  · obtain ⟨hu1, hu2, hu3, -, hu5⟩ := hu
    refine .inl ⟨u, hr, fun e => hne (by rw [← hpc, e, hu1]), ?_, hu2, hu3, ?_⟩
    · rwa [hu1]
    · rw [hu1]
      exact hG _ hu5
  · exact .inr hd

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.Words -/

section

public section

/-! # The bias words and their packs

The 64 bias words (16 bits) of the preloads (registers 263 to 326) and of the loop's loads
(registers 332 and 334 to 396), and the 32 packs of their pairs (registers 1916 to 1947) that the
first window reads. `wF` is the family of facts of a state: the words loaded so far (`Vals.ld`) and
the packs of the words of the round before (`Vals.cur`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof

noncomputable section

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end
