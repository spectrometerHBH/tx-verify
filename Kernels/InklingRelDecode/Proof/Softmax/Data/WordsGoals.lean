-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Lib.WindowEntry
public import Kernels.InklingRelDecode.Proof.Softmax.Data.WordsProof

/-! ## Softmax.Data.Cross -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PhaseFacts (inIvs pcsOf pcsOf_contains)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section

theorem hseg_ivs {ivs : List (Nat × Nat)} {spec : Nat → Bool}
    (h : ((pcsOf ivs).all fun pc => !Assumptions.emuSites.contains pc) = true) :
    ∀ pc, inIvs ivs pc = true → spec pc = false → V5.Core.SegFreePc Assumptions.all pc := by
  intro pc hp _
  refine Kernels.InklingRelDecode.Proof.segFree ?_
  have : pc ∈ pcsOf ivs := List.contains_iff_mem.mp (by rw [pcsOf_contains]; exact hp)
  simpa using List.all_eq_true.mp h pc this

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.HalfWin -/

section

public section

/-! # The windows of the bias path, checked

The setup code of the softmax (pcs 576 to 948, the loop's first loads and the epilogue's start) is
one window `ceWin`: local steps stay inside and none enters it, so a state of a lane inside it
comes from the state after an event at its edge. The events that matter for the bias registers are
the barrier of pc 575, the 64 preloads and the arrival of pc 1013. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Kernels.InklingRelDecode.Proof.Lib

set_option maxRecDepth 100000

noncomputable section

/-- The window of the setup: the code after the barrier of pc 575 and the arrival of pc 1013. -/
@[expose] def ceWin : List (Nat × Nat) := [(576, 948), (1013, 1261), (2560, 2603), (2609, 2846)]
/-- The part of it from the arrival of pc 1013 on. -/
@[expose] def hiWin : List (Nat × Nat) := [(1013, 1261), (2560, 2603), (2609, 2846)]
/-- The part of it from the loop's loads on. -/
@[expose] def hi2Win : List (Nat × Nat) := [(1049, 1261), (2560, 2603), (2609, 2846)]
/-- The part of it without the arrival's code. -/
@[expose] def loWin : List (Nat × Nat) := [(576, 948), (1049, 1261), (2560, 2603), (2609, 2846)]

theorem ce_fwd : fwdOk ceWin [] = true := by decide +kernel
theorem ce_enter : enterOk ceWin 0 = true := by decide +kernel
theorem ce_zero : inS ceWin 0 = false := by decide +kernel
theorem hi_fwd : fwdOk hiWin [] = true := by decide +kernel
theorem hi2_fwd : fwdOk hi2Win [] = true := by decide +kernel
theorem lo_fwd : fwdOk loWin [] = true := by decide +kernel
theorem ce_events : ∀ q ∈ entryEvents ceWin, q = 575 ∨ (680 ≤ q ∧ q ≤ 806 ∧ q % 2 = 0) ∨
    q = 1012 ∨ q = 1013 ∨ 1124 ≤ q := by decide +kernel

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.Derived -/

section

public section

/-! # The constants the softmax's setup code derives from the launch

Before the loop the thread computes, from its thread index and the words past the first token, the
words the mask reads: the lane's half of the head (`p1`, `p2`, registers 1 and 2), the lane's
column offset (register 1956) and the 32 pairs of column positions (registers 1961 to 1992).
Six shard-certified runs compute them in order. Each run uses the previous facts (`G0` to `G6`,
most recent first). `derV` is the value of each register in the last list. The entry (`bar0`)
and the last preload (`pre 63`) stop in a loop
site after the runs; the table `tk` lists, for each position of that path, the registers whose
facts hold there. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (b32 run run_rtg)
open RegisterFacts (factsFrom holds_mem holds_of_pointwise lookupD lookup_holds lookup_some)
open RegisterFacts (mem_factsFrom)
open LocalFacts (SegD frameB)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- Register destinations for the entry operands read by the setup runs. -/
@[expose] def entryInputRegs : List Nat :=
  [Ref.Startup.regTid, Ref.Prologue.regLen, Ref.Prologue.regPrior, Ref.Startup.regScale]

@[simp] theorem entryInputRegs_eq : entryInputRegs = [462, 481, 482, 525] := by kernel_rfl

/-- The facts before the first run: the thread index, the query length, the words past and the
scale parameter (registers 462, 481, 482 and 525). -/
@[expose] def G0 (e : Entry) (L : Launch) (g : Nat) : List (Nat × Value) :=
  entryInputRegs.zip [b32 (g % L.block), b32 e.qlen, e.prior, scaleVal L]

@[expose] def G1 (e : Entry) (L : Launch) (g : Nat) : List (Nat × Value) :=
  Gen.en_facts1 (lookupD (G0 e L g)) ++ G0 e L g

@[expose] def G2 (e : Entry) (L : Launch) (g : Nat) : List (Nat × Value) :=
  Gen.dv_facts1 (lookupD (G1 e L g)) ++ G1 e L g

@[expose] def G3 (e : Entry) (L : Launch) (g : Nat) : List (Nat × Value) :=
  Gen.e8_facts1 (lookupD (G2 e L g)) ++ G2 e L g

@[expose] def G4 (e : Entry) (L : Launch) (g : Nat) : List (Nat × Value) :=
  Gen.ng_facts1 (lookupD (G3 e L g)) ++ G3 e L g

@[expose] def G5 (e : Entry) (L : Launch) (g : Nat) : List (Nat × Value) :=
  Gen.ie_facts1 (lookupD (G4 e L g)) ++ G4 e L g

@[expose] def G6 (e : Entry) (L : Launch) (g : Nat) : List (Nat × Value) :=
  Gen.io_facts3 (lookupD (G5 e L g)) ++ G5 e L g

/-- **The derived constants**: the value of each register after the six runs. -/
@[expose] def derV (e : Entry) (L : Launch) (g : Nat) : Nat → Value := lookupD (G6 e L g)

/-- The registers of the facts before the loop's first preload: the lane's half of the head
(1, 2), the token offset (496), the column offsets (798, 1956), the scale word (498) and the
reciprocal of the scale (805). -/
@[expose] def keysB : List Nat := [1, 2, 496, 798, 1956, 498, 805]

/-- The registers of the loop: the halves, the column offset, the negated scale word (499) and
the 33 pairs of positions, the first the reciprocal of the scale twice. -/
@[expose] def keysC : List Nat := [1, 2, 1956, 499] ++ (List.range 33).map (1960 + ·)

/-- The facts of a site: none before the preloads and at the end, `keysB` in the preloads. -/
@[expose] def derF (e : Entry) (L : Launch) (g : Nat) : Site → List (Nat × Value)
  | .setMaxReg | .bar0 | .epilogue => []
  | .pre _ => factsFrom keysB (derV e L g)
  | _ => factsFrom keysC (derV e L g)

/-! ### The lists' lookups -/

theorem lookup_app_left : ∀ {F G : List (Nat × Value)} {r : Nat} {v : Value},
    F.lookup r = some v → (F ++ G).lookup r = some v
  | [], _, _, _, h => by simp [List.lookup] at h
  | (q, w) :: F, G, r, v, h => by
    by_cases hq : r = q
    · simpa [List.lookup, hq] using h
    · have hb : (r == q) = false := by simpa using hq
      simp only [List.cons_append, List.lookup, hb] at h ⊢
      exact lookup_app_left (F := F) (G := G) h

theorem lookup_app_right : ∀ {F G : List (Nat × Value)} {r : Nat}, r ∉ F.map Prod.fst →
    (F ++ G).lookup r = G.lookup r
  | [], _, _, _ => rfl
  | (q, w) :: F, G, r, h => by
    have hq : r ≠ q := fun e => h (by simp [e])
    have hb : (r == q) = false := by simpa using hq
    simp only [List.cons_append, List.lookup, hb]
    exact lookup_app_right (F := F) (G := G) (fun e => h (by simp [e]))

/-- A fact list on top of another: its registers read through it. -/
theorem holds_head {R : Nat → Option Value} {F G : List (Nat × Value)} {K live : List Nat}
    (hK : F.map Prod.fst = K) (h : Holds R F) (hl : live.all (fun r => K.contains r) = true) :
    Holds R (factsFrom live (lookupD (F ++ G))) := by
  refine holds_of_pointwise fun r hr => ?_
  have hk : r ∈ F.map Prod.fst := by simpa [hK] using List.all_eq_true.mp hl r hr
  obtain ⟨v, hv⟩ := lookup_some hk
  rw [show lookupD (F ++ G) r = v by simp [lookupD, lookup_app_left hv]]
  exact lookup_holds h hv

/-- A fact list under another: the registers the top does not list read through to it. -/
theorem holds_tail {R : Nat → Option Value} {F G : List (Nat × Value)} {K live : List Nat}
    (hK : F.map Prod.fst = K) (h : Holds R (factsFrom live (lookupD (F ++ G))))
    (hl : live.all (fun r => !K.contains r) = true) :
    Holds R (factsFrom live (lookupD G)) := by
  refine holds_of_pointwise fun r hr => ?_
  have hk : r ∉ F.map Prod.fst := by simpa [hK] using List.all_eq_true.mp hl r hr
  have := holds_mem h (mem_factsFrom (val := lookupD (F ++ G)) hr)
  simpa [lookupD, lookup_app_right hk] using this

/-- The converse: facts read from the lower list read the same through the top that lists none
of them. -/
theorem holds_up {R : Nat → Option Value} {F G : List (Nat × Value)} {K live : List Nat}
    (hK : F.map Prod.fst = K) (h : Holds R (factsFrom live (lookupD G)))
    (hl : live.all (fun r => !K.contains r) = true) :
    Holds R (factsFrom live (lookupD (F ++ G))) := by
  refine holds_of_pointwise fun r hr => ?_
  have hk : r ∉ F.map Prod.fst := by simpa [hK] using List.all_eq_true.mp hl r hr
  have := holds_mem h (mem_factsFrom (val := lookupD G) hr)
  simpa [lookupD, lookup_app_right hk] using this

/-! ### A run as a jump of the table -/

/-- **A generated run is a jump**: from a state with the run's start facts and facts `H` that its
code does not write, local steps reach a state at the run's end with its facts and `H`. -/
theorem jump_gen {n s b : Nat} {F G H : List (Nat × Value)} {C : Prop} {ins : List Instr}
    (seg : SegD kernel Assumptions.all L g n s F b G C) (hcode : (kernel.code.drop s).take n = ins)
    (hlen : ins.length = n) (hB : frameB ins (H.map Prod.fst) = true)
    (hS : ∀ i < n, V5.Core.SegFreePc Assumptions.all (s + i)) (hne : s ≠ b) {t : TState}
    (ht : At t s (F ++ H)) :
    (∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t w ∧ t ≠ w ∧
      At w b (G ++ H)) ∨
    V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  have h := SegD.frame Lib.rulesFrame seg hcode hlen hB hS t ht
  by_cases hC : C
  · obtain ⟨w, hr, hw⟩ := h.1 hC
    refine .inl ⟨w, run_rtg hr, fun e => hne ?_, hw⟩
    rw [← ht.1, e, hw.1]
  · exact .inr (h.2 hC)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.WordsGoal -/

section

public section

/-! # The bias words at the first stop

The table's facts hold at the first stop after a state of the path, or the thread is dead
(`words_goal`), and the facts of the stop's site follow from them (`conv_nxt0`, `conv_waitS`,
`conv_arrive`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (Holds)
open PTX.V5.Core (Stops)
open RegisterFacts (holds_append holds_mem holds_of_mem mem_factsFrom)
open PhaseFacts (TabGood inIvs pcsOf phi)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {L : Launch} {g : Nat}

theorem wtab_emu (k : WK) :
    ((pcsOf (wIvs k)).all fun pc => !Assumptions.emuSites.contains pc) = true := by
  cases k <;> decide +kernel

/-- The table's facts hold at the first stop, or the thread is dead. -/
theorem words_goal {k : WK} {ws : Nat → Value}
    (hws : ∀ pc, 679 ≤ pc → pc < 807 → inIvs (wIvs k) pc = true → ∀ i, ws i = dflt)
    {u : TState} {q : Nat} {F : List (Nat × Value)}
    (hu : TabGood kernel (wIvs k) (wKeys k) wPost (wV1 ws) (wV2 ws) u)
    (hstops : (∀ t'', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t'' →
      Stops kernel Assumptions.all L g t'' → t''.pc = q) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u)
    (hconv : ∀ R, Holds R (phi (wKeys k) wPost (wV1 ws) (wV2 ws) q) → Holds R F) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Holds t'.regs F) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  exact goal_tabJ (wtab_scan k) (hseg_ivs (wtab_emu k)) (w_jump k ws hws) hu hstops hconv

theorem wk_pack (k : WK) {q : Nat} (hq : q = 1124 ∨ q = 1257) :
    ∀ m, m < 32 → 1916 + m ∈ wKeys k q := by
  rcases hq with rfl | rfl <;> cases k <;> decide +kernel

theorem wk_nxt (k : WK) : ∀ i, i < 64 → nxtReg i ∈ wKeys k 1257 := by
  cases k <;> decide +kernel

theorem wk_arr : ∀ i, i < 64 → nxtReg i ∈ wKeys .b 1013 := by decide +kernel

theorem phi_mem {keys : Nat → List Nat} {post : Nat → Bool} {V1 V2 : Nat → Value} {pc r : Nat}
    (h : r ∈ keys pc) : (r, (if post pc then V2 else V1) r) ∈ phi keys post V1 V2 pc :=
  mem_factsFrom h

/-- The packs of the table's words are among its facts at a loop's first sites. -/
theorem conv_packs {k : WK} {ws : Nat → Value} {R : Nat → Option Value} {q : Nat}
    (hq : q = 1124 ∨ q = 1257) (h : Holds R (phi (wKeys k) wPost (wV1 ws) (wV2 ws) q)) :
    Holds R (packF ws) := by
  refine holds_of_mem fun r x hm => ?_
  obtain ⟨m, hm', he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hm32 := List.mem_range.mp hm'
  have hp : wPost q = true := by rcases hq with rfl | rfl <;> decide
  have := holds_mem h (phi_mem (post := wPost) (V1 := wV1 ws) (V2 := wV2 ws)
    (wk_pack k hq m hm32))
  simp only [hp, ↓reduceIte] at this
  rwa [wV2_of ws (by omega), wV1_pack ws hm32] at this

theorem conv_nxt0 {k : WK} {ws : Nat → Value} {R : Nat → Option Value} {v' : Vals}
    (hc : v'.cur = ws) (h : Holds R (phi (wKeys k) wPost (wV1 ws) (wV2 ws) (Site.nxt 0).pc)) :
    Holds R (wFS (.nxt 0) v') := by
  have : wFS (.nxt 0) v' = packF v'.cur := rfl
  rw [this, hc]
  exact conv_packs (Or.inl rfl) h

theorem conv_waitS {k : WK} {ws : Nat → Value} {R : Nat → Option Value} {v' : Vals}
    (hc : v'.cur = ws) (hl : v'.ld = fun _ => dflt)
    (h : Holds R (phi (wKeys k) wPost (wV1 ws) (wV2 ws) Site.waitS.pc)) :
    Holds R (wFS .waitS v') := by
  have e : wFS .waitS v' = packF v'.cur ++ wordF nxtReg v'.ld 64 := rfl
  rw [e, hc, hl]
  refine (holds_append _ _ _).mpr ⟨conv_packs (Or.inr rfl) h, ?_⟩
  refine holds_of_mem fun r x hm => ?_
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hi' := List.mem_range.mp hi
  have := holds_mem h (phi_mem (post := wPost) (V1 := wV1 ws) (V2 := wV2 ws) (wk_nxt k i hi'))
  simp only [show wPost Site.waitS.pc = true by decide, ↓reduceIte, wV2_nxt ws hi'] at this
  exact this

theorem conv_arrive {ws : Nat → Value} {R : Nat → Option Value} {v' : Vals} (hl : v'.ld = ws)
    (h : Holds R (phi (wKeys .b) wPost (wV1 ws) (wV2 ws) (Site.arrive).pc)) :
    Holds R (wFS .arrive v') := by
  have e : wFS .arrive v' = wordF nxtReg v'.ld 64 := rfl
  rw [e, hl]
  refine holds_of_mem fun r x hm => ?_
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hi' := List.mem_range.mp hi
  have := holds_mem h (phi_mem (post := wPost) (V1 := wV1 ws) (V2 := wV2 ws) (wk_arr i hi'))
  simp only [show wPost Site.arrive.pc = false by decide, Bool.false_eq_true, ↓reduceIte,
    wV1_nxt ws hi'] at this
  exact this

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end
