-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Mma
public meta import Lean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop

public section

/-! # The MMA warp's reference invariant (`Ref/TraceMmaRef.lean`)

The counts of the MMA warp's ledger (`Mma.cls`: successful polls and commits per barrier,
elections won and lost) at every state of its site machine (`Mma.code`) are closed forms in the
state's place in the pipeline (`Mma.Site.ord`) and the number `r` of loop rounds done (`RefQ`),
and every step keeps them (`ref_step`).

* **Place.** `Site.ord` numbers the pipeline's sites in program order: `0` before the pipeline,
  `1`–`16` the first K/V block, `20`–`49` one loop round, `60`–`85` the tail, `100` the second
  pass and the end after it. A site at place `x` has been passed `pq x q r` times at place `q`.
* **Loop registers** (`LoopRegs`): the K/V slot `(2r + 1) mod 3`, its parity, the P parity
  `r mod 2` and the accumulate flag `r ≠ 0`; the trip counter `r - B` in the loop.
* **Counts** (`acqAt`, `commitAt`, `electAll`, `shAt`); the lane wins all elections or none.
* **Words** (`WordQ`): the pipeline's broadcasts deliver their operand (`RecvAt`, a warp
  uniformity fact proved above this file), so past the broadcast `sh k` of its region the word
  `s k` is `Mma.shSrc L v k`; past the Q broadcast the Q descriptors are those of the site's stage.

Ported from the old tree's `Mma/{Ref,RefScan,RefPoll,RefElect,RefNext}.lean`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceMma
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Mma

/-! ### Destructing a shape hypothesis -/

open Lean Meta Elab Tactic in
/-- Split a shape hypothesis into its cases, naming witnesses and substituting equations with a
variable side (copied from `Lemmas/Flow/Step/SiteShape.lean`). -/
meta partial def shapeDestructR (g : MVarId) (h : FVarId) : MetaM (List MVarId) :=
  g.withContext do
  let ty ← whnfR (← instantiateMVars (← h.getType))
  if ty.isAppOfArity ``Or 2 then
    let gs ← g.cases h
    return (← gs.toList.mapM fun sg => do
      let some f := sg.fields[0]? | return [sg.mvarId]
      shapeDestructR sg.mvarId f.fvarId!).flatten
  if ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``And 2 then
    let gs ← g.cases h
    let some sg := gs[0]? | return []
    let some f := sg.fields[1]? | return [sg.mvarId]
    return ← shapeDestructR sg.mvarId f.fvarId!
  if let some (_, a, b) := ty.eq? then
    if a.isFVar || b.isFVar then
      try return [← subst g h] catch _ => return [g]
  return [g]

open Lean Meta Elab Tactic in
elab "shape_destructR " h:ident : tactic => withMainContext do
  let fv := (← getLocalDeclFromUserName h.getId).fvarId
  replaceMainGoal (← shapeDestructR (← getMainGoal) fv)

noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-! ### Loop counters on 32-bit words -/

theorem i32_addi (x : Int) : addi (i32 x) 1 = i32 (x + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

theorem toSigned_r32 (x : BitVec 64) :
    -2 ^ 31 ≤ toSigned 32 (r32 x) ∧ toSigned 32 (r32 x) < 2 ^ 31 := by
  simp only [toSigned, r32, truncBits, BitVec.toNat_ofNat]
  split_ifs <;> omega

theorem ne_m1 {x : Int} (h1 : -2 ^ 32 < x) (h2 : x ≤ 0) :
    scmpi .ne .b (i32 x) (-1) = true ↔ x ≠ -1 := by
  simp only [scmpi, PTX.compare, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    decide_eq_true_eq, ne_eq]
  omega

theorem neg32_eq (x : BitVec 64) : Mma.neg32 x = i32 (0 - toSigned 32 (r32 x)) := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  simp only [Mma.neg32, r32, i32, truncBits, toSigned, BitVec.toNat_ofNat, BitVec.toNat_sub,
    BitVec.toNat_ofInt]
  split_ifs <;> omega

/-! ### The invariant -/

/-- The count conjuncts at place `q` with `r` rounds done, on a lane that wins every election
(`w`) or none. -/
structure RefQ (p : Params) (L : Launch) (g : Nat) (q : Nat) (v : V) (n : Cnt → Nat) (r : Nat)
    (w : Bool) : Prop where
  pre : q < 20 → r = 0
  regs : 20 ≤ q ∧ q < 100 → LoopRegs v r
  loop : 20 ≤ q ∧ q < 60 → (r : Int) + 1 < Bs p L g v ∧ v.trip = i32 (r - Bs p L g v)
  tail : 60 ≤ q ∧ q < 100 → (r : Int) + 1 = Bs p L g v ∨ (r = 0 ∧ Bs p L g v < 2)
  acq : ∀ o, n (.acquire (bl L g o)) = acqAt q r o
  com : ∀ o, n (.commit (bl L g o)) = if w then commitAt q r o else 0
  won : n .won = if w then electAll q r else 0
  lost : n .lost = if w then 0 else electAll q r
  ps : v.ps = shAt q r

/-- The MMAs of a block before MMA `j` of it at its site. -/
@[expose] def jOff : Site → Nat
  | .qk _ j => j.val
  | .pv _ j => j.val
  | .mw _ true => 6
  | .mw _ false => 8
  | _ => 0

/-- The MMAs before place `q` with `r` rounds done: eight per block passed (the places of the
last MMAs of the blocks `qk 0`, `qk 1`, `pv 0`, `qk 2`, `pv 1`, `qk 3`, `pv 2`, `pv 3`). -/
@[expose] def mmPl (q r : Nat) : Nat :=
  8 * (pq 6 q r + pq 12 q r + pq 28 q r + pq 32 q r + pq 41 q r + pq 45 q r + pq 72 q r +
    pq 79 q r)

/-- The MMAs the committing lane has issued at site `s` with `r` rounds done. -/
@[expose] def mmaAt (s : Site) (r : Nat) : Nat := mmPl s.ord r + jOff s

/-- The sites only the lane that wins the elections is at. -/
@[expose] def mmSite : Site → Bool
  | .qk _ _ | .pv _ _ | .mw _ true => true
  | _ => false

/-- The conjuncts at a state with `r` rounds done on a lane that wins all elections (`w`) or
none. -/
@[expose] def RQ (p : Params) (L : Launch) (g : Nat) (s : Site) (v : V) (n : Cnt → Nat) (r : Nat)
    (w : Bool) : Prop :=
  RefQ p L g s.ord v n r w ∧ (s.ord ∈ cmQ → w = true) ∧ (mmSite s = true → w = true) ∧
    n .mma = if w then mmaAt s r else 0

/-- The count conjuncts at a state. -/
@[expose] def RC (p : Params) (L : Launch) (g : Nat) (s : Site) (v : V) (n : Cnt → Nat) : Prop :=
  ∃ r w, RQ p L g s v n r w

/-- What an election must return for the counts to continue: the lane wins it if it won one
before, and loses it if it lost one before. -/
@[expose] def ExpectElect (L : Launch) (g : Nat) (n : Cnt → Nat) (e : Event) : Prop :=
  ∀ m inst ld, e.kind = .elect m inst ld →
    (0 < n .won → ld = laneOf L g) ∧ (0 < n .lost → ld ≠ laneOf L g)

/-- The pipeline's broadcasts (and the Q broadcast) deliver their operand. -/
@[expose] def RecvAt (d : D) (e : Event) : Prop :=
  ∀ md a b c r o, e.kind = .shfl md a b c r o → (d.site = .bcast ∨ ∃ k, d.site = .sh k) → r = a

/-! ### Barrier addresses -/

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem sb_lt (hp : Pre p L m) : L.sharedBase < 2 ^ 18 := by
  have := hp.shared.2.1; omega

theorem smLoc_add (hp : Pre p L m) {x : BitVec 64} {o : Nat} (hx : x.toNat = L.sharedBase + o)
    (ho : o < 2 ^ 20) : smLoc L g x 0 = bl L g o := by
  have := sb_lt hp
  simp only [smLoc, bl, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
    hx, Loc.mk.injEq, true_and]
  omega

theorem slotAddr_toNat (hp : Pre p L m) {k : Nat} (hk : k < 3) :
    (slotAddr L (iw k)).toNat = L.sharedBase + 8 * k := by
  have := sb_lt hp
  interval_cases k <;>
    simp [slotAddr, add32, shl, r32, i32, sbW, truncBits] <;> omega

theorem bl_inj {o o' : Nat} : bl L g o = bl L g o' ↔ o = o' := by
  simp [bl]

/-- The next slot of the ring after slot `(2r + 1) mod 3`, and its parity. -/
theorem slot1_eq {v : V} {r : Nat} (h : LoopRegs v r) :
    slot1 v = iw ((2 * r + 2) % 3) ∧ kvp1 v = iw ((2 * r + 2) / 3 % 2) := by
  obtain ⟨hs, hk, -, -⟩ := h
  simp only [slot1, kvp1, hs, hk]
  have h6 : r % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases hr : r % 6
  · rw [show (2 * r + 1) % 3 = 1 by omega, show (2 * r + 1) / 3 % 2 = 0 by omega,
      show (2 * r + 2) % 3 = 2 by omega, show (2 * r + 2) / 3 % 2 = 0 by omega]; decide
  · rw [show (2 * r + 1) % 3 = 0 by omega, show (2 * r + 1) / 3 % 2 = 1 by omega,
      show (2 * r + 2) % 3 = 1 by omega, show (2 * r + 2) / 3 % 2 = 1 by omega]; decide
  · rw [show (2 * r + 1) % 3 = 2 by omega, show (2 * r + 1) / 3 % 2 = 1 by omega,
      show (2 * r + 2) % 3 = 0 by omega, show (2 * r + 2) / 3 % 2 = 0 by omega]; decide
  · rw [show (2 * r + 1) % 3 = 1 by omega, show (2 * r + 1) / 3 % 2 = 0 by omega,
      show (2 * r + 2) % 3 = 2 by omega, show (2 * r + 2) / 3 % 2 = 0 by omega]; decide
  · rw [show (2 * r + 1) % 3 = 0 by omega, show (2 * r + 1) / 3 % 2 = 1 by omega,
      show (2 * r + 2) % 3 = 1 by omega, show (2 * r + 2) / 3 % 2 = 1 by omega]; decide
  · rw [show (2 * r + 1) % 3 = 2 by omega, show (2 * r + 1) / 3 % 2 = 1 by omega,
      show (2 * r + 2) % 3 = 0 by omega, show (2 * r + 2) / 3 % 2 = 0 by omega]; decide

theorem smLoc_addi (hp : Pre p L m) (n : Int) (h0 : 0 ≤ n) (h1 : n < 2 ^ 20) :
    smLoc L g (addi (sbW L) n) 0 = bl L g n.toNat := by
  have := sb_lt hp
  simp only [smLoc, bl, addi, r32, i32, sbW, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt, Loc.mk.injEq, true_and]
  omega

theorem smLoc_sbW (hp : Pre p L m) (n : Int) (h0 : 0 ≤ n) (h1 : n < 2 ^ 20) :
    smLoc L g (sbW L) n = bl L g n.toNat := by
  have := sb_lt hp
  simp only [smLoc, bl, sbW, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
    Loc.mk.injEq, true_and]
  omega

theorem smLoc_sb144 (hp : Pre p L m) :
    smLoc L g (BitVec.ofNat 64 (L.sharedBase + 144)) 0 = bl L g 144 := by
  have := sb_lt hp
  simp only [smLoc, bl, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
    Loc.mk.injEq, true_and]
  omega

theorem smLoc_slot (hp : Pre p L m) {k : Nat} (hk : k < 3) :
    smLoc L g (addi (slotAddr L (iw k)) 32) 0 = bl L g (32 + 8 * k) := by
  have := sb_lt hp
  have h := slotAddr_toNat hp hk
  refine smLoc_add hp ?_ (by omega)
  generalize slotAddr L (iw k) = x at h ⊢
  simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt, h]
  omega

theorem smLoc_slot56 (hp : Pre p L m) {k : Nat} (hk : k < 3) :
    smLoc L g (slotAddr L (iw k)) 56 = bl L g (56 + 8 * k) := by
  have := sb_lt hp
  have h := slotAddr_toNat hp hk
  generalize slotAddr L (iw k) = x at h ⊢
  simp only [smLoc, bl, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
    Loc.mk.injEq, true_and, h]
  omega

/-- The barrier of the poll inside PV block `b`. -/
theorem mw_loc (hp : Pre p L m) (b : Fin 4) :
    smLoc L g (mwOp L b) 0 = bl L g (if b.val % 2 = 0 then 112 else 120) := by
  unfold mwOp
  split
  · exact smLoc_addi hp 112 (by decide) (by decide)
  · exact smLoc_addi hp 120 (by decide) (by decide)

/-- The barrier of commit `c`; the ring releases read the loop registers. -/
theorem cm_loc (hp : Pre p L m) {v : V} {r : Nat} (c : Fin 12)
    (hR : c.val = 4 ∨ c.val = 6 ∨ c.val = 9 → LoopRegs v r) :
    smLoc L g (cmOp L v c).1 (cmOp L v c).2 = bl L g (cmO r c) := by
  fin_cases c
  all_goals simp only [cmOp, cmO, Fin.isValue, Fin.reduceFinMk, Fin.val_mk, List.getD_cons_succ,
    List.getD_cons_zero]
  · exact smLoc_addi hp 80 (by decide) (by decide)
  · exact smLoc_sbW hp 88 (by decide) (by decide)
  · exact smLoc_sbW hp 56 (by decide) (by decide)
  · exact smLoc_addi hp 80 (by decide) (by decide)
  · rw [(hR (by decide)).1]; exact smLoc_slot56 hp (by omega)
  · exact smLoc_addi hp 88 (by decide) (by decide)
  · rw [(slot1_eq (hR (by decide))).1]; exact smLoc_slot56 hp (by omega)
  · exact smLoc_sbW hp 16 (by decide) (by decide)
  · exact smLoc_sbW hp 24 (by decide) (by decide)
  · rw [(hR (by decide)).1]; exact smLoc_slot56 hp (by omega)
  · exact smLoc_sb144 hp
  · exact smLoc_sbW hp 152 (by decide) (by decide)

/-! ### Moving between places -/

/-- The places of the sites the counts read. -/
@[expose]
def cnt : List Nat := [1, 2, 9, 20, 21, 27, 29, 35, 40, 64, 65, 71, 73, 78, 8, 14, 16, 34, 43, 47,
  49, 61, 63, 81, 83, 85, 5, 11, 31, 44, 7, 13, 15, 33, 42, 46, 48, 60, 62, 80, 82, 84, 25, 38,
  69, 76, 3, 4, 10, 22, 23, 24, 30, 36, 37, 66, 67, 68, 74, 75]

/-- A move from place `q` to place `q'` in one region that passes no counted site except `x0`
(`x0 = 1000` for none). -/
@[expose] def qmove (x0 q q' : Nat) : Bool :=
  (decide (q < 20) == decide (q' < 20)) &&
    (decide (20 ≤ q ∧ q < 60) == decide (20 ≤ q' ∧ q' < 60)) &&
    (decide (60 ≤ q ∧ q < 100) == decide (60 ≤ q' ∧ q' < 100)) && decide (q ≤ x0) &&
    cnt.all (fun x => decide (x < q') == (decide (x < q) || decide (x = x0)))

theorem pq_move {x0 q q' x : Nat} (r : Nat) (h : qmove x0 q q' = true) (hx : x ∈ cnt) :
    pq x q' r = pq x q r + if x = x0 then 1 else 0 := by
  simp only [qmove, Bool.and_eq_true, beq_iff_eq, decide_eq_decide, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h6 : x < q' ↔ (x < q ∨ x = x0) := by
    rw [← decide_eq_decide, Bool.decide_or]; exact h5 x hx
  unfold pq
  split_ifs <;> omega

theorem ringCount_succ {n k : Nat} (hk : k < 3) :
    ringCount (n + 1) k = ringCount n k + if n % 3 = k then 1 else 0 := by
  unfold ringCount
  split_ifs <;> omega

theorem qmove_regions {x0 q q' : Nat} (hm : qmove x0 q q' = true) :
    (q < 20 ↔ q' < 20) ∧ (20 ≤ q ∧ q < 60 ↔ 20 ≤ q' ∧ q' < 60) ∧
      (60 ≤ q ∧ q < 100 ↔ 60 ≤ q' ∧ q' < 100) := by
  simp only [qmove, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at hm
  exact ⟨hm.1.1.1.1, hm.1.1.1.2, hm.1.1.2⟩

theorem ite_add0 {c : Prop} [Decidable c] (a b : Nat) :
    (if c then a + b else 0) = (if c then a else 0) + (if c then b else 0) := by
  split <;> simp

theorem ringCount_add_ite {n k : Nat} {c : Prop} [Decidable c] (hk : k < 3) :
    ringCount (n + if c then 1 else 0) k = ringCount n k + if c ∧ n % 3 = k then 1 else 0 := by
  split <;> simp_all [ringCount_succ hk]

/-- The ring sites among the counted places. -/
@[expose] def ringA (x0 : Nat) : Bool := x0 == 2 || x0 == 20 || x0 == 29 || x0 == 64
@[expose] def ringR (x0 : Nat) : Bool := x0 == 16 || x0 == 43 || x0 == 49 || x0 == 81

/-- What a move passing `x0` adds to the counts of the barrier at offset `o`. -/
@[expose] def acqD (x0 q r o : Nat) : Nat :=
  (if o = 0 then (if x0 = 1 then 1 else 0) else 0) +
    (if o = 8 then (if x0 = 9 then 1 else 0) else 0) +
    (if o = 96 then (if x0 = 21 then 1 else 0) + (if x0 = 65 then 1 else 0) else 0) +
    (if o = 104 then (if x0 = 35 then 1 else 0) + (if x0 = 73 then 1 else 0) else 0) +
    (if o = 112 then (if x0 = 27 then 1 else 0) + (if x0 = 71 then 1 else 0) else 0) +
    (if o = 120 then (if x0 = 40 then 1 else 0) + (if x0 = 78 then 1 else 0) else 0) +
    (if 32 ≤ o ∧ o < 56 ∧ o % 8 = 0 then
      (if ringA x0 = true ∧ ringAcq q r % 3 = (o - 32) / 8 then 1 else 0) else 0)

@[expose] def comD (x0 q r o : Nat) : Nat :=
  (if o = 80 then (if x0 = 8 then 1 else 0) + (if x0 = 34 then 1 else 0) else 0) +
    (if o = 88 then (if x0 = 14 then 1 else 0) + (if x0 = 47 then 1 else 0) else 0) +
    (if o = 16 then (if x0 = 61 then 1 else 0) else 0) +
    (if o = 24 then (if x0 = 63 then 1 else 0) else 0) +
    (if o = 144 then (if x0 = 83 then 1 else 0) else 0) +
    (if o = 152 then (if x0 = 85 then 1 else 0) else 0) +
    (if 56 ≤ o ∧ o < 80 ∧ o % 8 = 0 then
      (if ringR x0 = true ∧ ringRel q r % 3 = (o - 56) / 8 then 1 else 0) else 0)

/-- What a move passing `x0` adds to the pipeline's broadcasts. -/
@[expose] def shD (x0 : Nat) : Nat :=
  (if x0 = 3 then 1 else 0) + (if x0 = 4 then 1 else 0) + (if x0 = 10 then 1 else 0) +
    (if x0 = 22 then 1 else 0) + (if x0 = 23 then 1 else 0) + (if x0 = 24 then 1 else 0) +
    (if x0 = 30 then 1 else 0) + (if x0 = 36 then 1 else 0) + (if x0 = 37 then 1 else 0) +
    (if x0 = 66 then 1 else 0) + (if x0 = 67 then 1 else 0) + (if x0 = 68 then 1 else 0) +
    (if x0 = 74 then 1 else 0) + (if x0 = 75 then 1 else 0)

@[expose] def elD (x0 : Nat) : Nat :=
  (if x0 = 5 then 1 else 0) + (if x0 = 11 then 1 else 0) + (if x0 = 31 then 1 else 0) +
    (if x0 = 44 then 1 else 0) + (if x0 = 7 then 1 else 0) + (if x0 = 13 then 1 else 0) +
    (if x0 = 15 then 1 else 0) + (if x0 = 33 then 1 else 0) + (if x0 = 42 then 1 else 0) +
    (if x0 = 46 then 1 else 0) + (if x0 = 48 then 1 else 0) + (if x0 = 60 then 1 else 0) +
    (if x0 = 62 then 1 else 0) + (if x0 = 80 then 1 else 0) + (if x0 = 82 then 1 else 0) +
    (if x0 = 84 then 1 else 0) + (if x0 = 25 then 1 else 0) + (if x0 = 38 then 1 else 0) +
    (if x0 = 69 then 1 else 0) + (if x0 = 76 then 1 else 0)

theorem pq_move' {x0 q q' : Nat} (r : Nat) (h : qmove x0 q q' = true) (x : Nat) (hx : x ∈ cnt) :
    pq x q' r = pq x q r + if x0 = x then 1 else 0 := by
  rw [pq_move r h hx]; simp only [eq_comm]

theorem ringAcq_move {x0 q q' : Nat} (r : Nat) (h : qmove x0 q q' = true) :
    ringAcq q' r = ringAcq q r + if ringA x0 = true then 1 else 0 := by
  simp only [ringAcq, pq_move' r h _ (by decide : 2 ∈ cnt), pq_move' r h _ (by decide : 20 ∈ cnt),
    pq_move' r h _ (by decide : 29 ∈ cnt), pq_move' r h _ (by decide : 64 ∈ cnt), ringA,
    Bool.or_eq_true, beq_iff_eq]
  split_ifs <;> omega

theorem ringRel_move {x0 q q' : Nat} (r : Nat) (h : qmove x0 q q' = true) :
    ringRel q' r = ringRel q r + if ringR x0 = true then 1 else 0 := by
  simp only [ringRel, pq_move' r h _ (by decide : 16 ∈ cnt), pq_move' r h _ (by decide : 43 ∈ cnt),
    pq_move' r h _ (by decide : 49 ∈ cnt), pq_move' r h _ (by decide : 81 ∈ cnt), ringR,
    Bool.or_eq_true, beq_iff_eq]
  split_ifs <;> omega

theorem acqAt_move {x0 q q' : Nat} (r o : Nat) (h : qmove x0 q q' = true) :
    acqAt q' r o = acqAt q r o + acqD x0 q r o := by
  have hk : (o - 32) / 8 < 3 ∨ ¬ (32 ≤ o ∧ o < 56 ∧ o % 8 = 0) := by omega
  simp only [acqAt, acqD, ringAcq_move r h]
  simp (disch := decide) only [pq_move' r h]
  by_cases hr : 32 ≤ o ∧ o < 56 ∧ o % 8 = 0
  · simp only [hr, and_self, ↓reduceIte, ringCount_add_ite (by omega : (o - 32) / 8 < 3), ite_add0]
    omega
  · simp only [hr, ↓reduceIte, ite_add0]
    omega

theorem commitAt_move {x0 q q' : Nat} (r o : Nat) (h : qmove x0 q q' = true) :
    commitAt q' r o = commitAt q r o + comD x0 q r o := by
  simp only [commitAt, comD, ringRel_move r h]
  simp (disch := decide) only [pq_move' r h]
  by_cases hr : 56 ≤ o ∧ o < 80 ∧ o % 8 = 0
  · simp only [hr, and_self, ↓reduceIte, ringCount_add_ite (by omega : (o - 56) / 8 < 3), ite_add0]
    omega
  · simp only [hr, ↓reduceIte, ite_add0]
    omega

theorem electAll_move {x0 q q' : Nat} (r : Nat) (h : qmove x0 q q' = true) :
    electAll q' r = electAll q r + elD x0 := by
  simp only [electAll, elD]
  simp (disch := decide) only [pq_move' r h]
  omega

theorem shAt_move {x0 q q' : Nat} (r : Nat) (h : qmove x0 q q' = true) :
    shAt q' r = shAt q r + shD x0 := by
  simp only [shAt, shD]
  simp (disch := decide) only [pq_move' r h]
  omega

/-- **A move from place `q` to `q'` passing `x0`**: the counts grow by what `x0` adds. -/
theorem refQ_move {x0 q q' : Nat} {v v' : V} {n n' : Cnt → Nat} {r : Nat} {w : Bool}
    (hQ : RefQ p L g q v n r w) (hm : qmove x0 q q' = true)
    (ha : ∀ o, n' (.acquire (bl L g o)) = n (.acquire (bl L g o)) + acqD x0 q r o)
    (hc : ∀ o, n' (.commit (bl L g o)) = n (.commit (bl L g o)) + if w then comD x0 q r o else 0)
    (hw : n' .won = n .won + if w then elD x0 else 0)
    (hl : n' .lost = n .lost + if w then 0 else elD x0)
    (hv : 20 ≤ q ∧ q < 100 → v'.slot = v.slot ∧ v'.kvp = v.kvp ∧ v'.pp = v.pp ∧
      v'.accum = v.accum ∧ v'.trip = v.trip ∧ blocks p L g v' = blocks p L g v)
    (hps : v'.ps = v.ps + shD x0) :
    RefQ p L g q' v' n' r w := by
  obtain ⟨g1, g2, g3⟩ := qmove_regions hm
  have hq100 : 20 ≤ q' ∧ q' < 100 → 20 ≤ q ∧ q < 100 := fun h => by
    by_cases h' : q' < 60
    · have := g2.mpr ⟨h.1, h'⟩; omega
    · have := g3.mpr ⟨by omega, h.2⟩; omega
  refine ⟨fun h => hQ.pre (g1.mpr h), fun h => ?_, fun h => ?_, fun h => ?_, fun o => ?_,
    fun o => ?_, ?_, ?_, by rw [hps, hQ.ps, shAt_move r hm]⟩
  · obtain ⟨h1, h2, h3, h4, -, -⟩ := hv (hq100 h)
    obtain ⟨e1, e2, e3, e4⟩ := hQ.regs (hq100 h)
    exact ⟨h1.trans e1, h2.trans e2, h3.trans e3, h4.trans e4⟩
  · obtain ⟨-, -, -, -, h5, h6⟩ := hv (hq100 ⟨h.1, by omega⟩)
    have hB : Bs p L g v' = Bs p L g v := by simp only [Bs, h6]
    rw [hB, h5]
    exact hQ.loop (g2.mpr h)
  · obtain ⟨-, -, -, -, -, h6⟩ := hv (hq100 ⟨by omega, h.2⟩)
    have hB : Bs p L g v' = Bs p L g v := by simp only [Bs, h6]
    rw [hB]
    exact hQ.tail (g3.mpr h)
  · rw [ha, hQ.acq, acqAt_move r o hm]
  · rw [hc, hQ.com, commitAt_move r o hm]; cases w <;> simp
  · rw [hw, hQ.won, electAll_move r hm]; cases w <;> simp
  · rw [hl, hQ.lost, electAll_move r hm]; cases w <;> simp

/-! ### Quiet events -/

/-- An event the counts do not see: no successful poll, commit or election. -/
@[expose] def quietK : Kind → Bool
  | .wait _ _ true _ _ | .tc (.commit _) | .elect .. => false
  | _ => true

theorem bump_quiet {n : Cnt → Nat} {e : Event} (hk : quietK e.kind = true) :
    (∀ l, SiteMachine.bump (cls L g) n e (.acquire l) = n (.acquire l)) ∧
      (∀ l, SiteMachine.bump (cls L g) n e (.commit l) = n (.commit l)) ∧
      SiteMachine.bump (cls L g) n e .won = n .won ∧
      SiteMachine.bump (cls L g) n e .lost = n .lost := by
  obtain ⟨pc, k⟩ := e
  refine ⟨fun l => ?_, fun l => ?_, ?_, ?_⟩ <;>
    cases k with
    | tc tk => cases tk <;> simp_all [SiteMachine.bump, cls, quietK]
    | wait m par ok a sc => cases ok <;> simp_all [SiteMachine.bump, cls, quietK]
    | _ => simp_all [SiteMachine.bump, cls, quietK]

theorem qmove_refl {q : Nat} (hq : q ≤ 1000) : qmove 1000 q q = true := by
  simp only [qmove, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, beq_iff_eq]
  refine ⟨hq, fun x hx => ?_⟩
  have : x ≠ 1000 := by rintro rfl; exact absurd hx (by decide)
  simp [this]

theorem acqD_none (q r o : Nat) : acqD 1000 q r o = 0 := by simp [acqD, ringA]
theorem comD_none (q r o : Nat) : comD 1000 q r o = 0 := by simp [comD, ringR]

/-- The MMA count across a step that is not an election. -/
theorem mm_move {s s' : Site} {n : Cnt → Nat} {e : Event} {r : Nat} {w : Bool}
    (h1 : mmSite s = true → w = true) (h2 : n .mma = if w then mmaAt s r else 0)
    (hms : mmSite s' = true → mmSite s = true) (hmm : cls L g .mma e = true → mmSite s = true)
    (hma : mmaAt s' r = mmaAt s r + if cls L g .mma e then 1 else 0) :
    (mmSite s' = true → w = true) ∧
      SiteMachine.bump (cls L g) n e .mma = if w then mmaAt s' r else 0 := by
  refine ⟨fun h => h1 (hms h), ?_⟩
  simp only [SiteMachine.bump, h2, hma]
  cases hc : cls L g .mma e <;> cases w <;> simp_all

/-- The MMA count across an election, with the election's outcome. -/
theorem mm_elect {s s' : Site} {v : V} {n : Cnt → Nat} {r : Nat} {w : Bool} {pc inst ld : Nat}
    (hQ : RefQ p L g s.ord v n r w) (h2 : n .mma = if w then mmaAt s r else 0)
    (hE : ExpectElect L g n ⟨pc, .elect (2 ^ 32 - 1) inst ld⟩)
    (hfm : electAll s.ord r = 0 → mmaAt s r = 0)
    (hma : ld = laneOf L g → mmaAt s' r = mmaAt s r) :
    SiteMachine.bump (cls L g) n ⟨pc, .elect (2 ^ 32 - 1) inst ld⟩ .mma =
      if decide (ld = laneOf L g) then mmaAt s' r else 0 := by
  have hEl := hE _ inst ld rfl
  have hc : cls L g .mma ⟨pc, .elect (2 ^ 32 - 1) inst ld⟩ = false := rfl
  simp only [SiteMachine.bump, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, h2]
  have hw := hQ.won
  have hl := hQ.lost
  by_cases hld : ld = laneOf L g <;> cases w <;> simp only [hld, decide_true, decide_false,
    ↓reduceIte, Bool.false_eq_true] at hw hl ⊢
  all_goals first
    | rfl
    | (rw [hma hld]; done)
    | (have h0 : electAll s.ord r = 0 := by
         by_contra h0; exact hEl.2 (by omega) hld
       rw [hma hld, hfm h0])
    | (have h0 : electAll s.ord r = 0 := by
         by_contra h0; exact hld (hEl.1 (by omega))
       rw [hfm h0])

/-- A quiet step to a place that passes no counted site keeps the counts. -/
theorem refc_quiet {s s' : Site} {v v' : V} {n : Cnt → Nat} {e : Event} {r : Nat} {w : Bool}
    (hQ : RQ p L g s v n r w) (hk : quietK e.kind = true)
    (hm : qmove 1000 s.ord s'.ord = true) (hcm : s'.ord ∈ cmQ → s.ord ∈ cmQ)
    (hv : 20 ≤ s.ord ∧ s.ord < 100 → v'.slot = v.slot ∧ v'.kvp = v.kvp ∧ v'.pp = v.pp ∧
      v'.accum = v.accum ∧ v'.trip = v.trip ∧ blocks p L g v' = blocks p L g v)
    (hps : v'.ps = v.ps)
    (hms : mmSite s' = true → mmSite s = true) (hmm : cls L g .mma e = true → mmSite s = true)
    (hma : mmaAt s' r = mmaAt s r + if cls L g .mma e then 1 else 0) :
    RC p L g s' v' (SiteMachine.bump (cls L g) n e) := by
  have hb := bump_quiet (L := L) (g := g) (n := n) hk
  have hM := mm_move hQ.2.2.1 hQ.2.2.2 hms hmm hma
  refine ⟨r, w, refQ_move hQ.1 hm (fun o => ?_) (fun o => ?_) ?_ ?_ hv (by simp [hps, shD]),
    fun h => hQ.2.1 (hcm h), hM.1, hM.2⟩
  · rw [hb.1, acqD_none]; rfl
  · rw [hb.2.1, comD_none]; simp
  · rw [hb.2.2.1]; simp [elD]
  · rw [hb.2.2.2]; simp [elD]

theorem ord_le (s : Site) : s.ord ≤ 1000 := by
  cases s with
  | wt k => fin_cases k <;> decide
  | sh k => fin_cases k <;> decide
  | eq b => fin_cases b <;> decide
  | ep b => fin_cases b <;> decide
  | qk b j => fin_cases b <;> simp [Site.ord]
  | pv b j => fin_cases b <;> fin_cases j <;> decide
  | mw b l => fin_cases b <;> simp [Site.ord]
  | ce c => fin_cases c <;> decide
  | cm c => fin_cases c <;> decide
  | word k => cases k <;> decide
  | down k => cases k <;> decide
  | up k j => cases k <;> simp [Site.ord, scanLate]
  | total k => cases k <;> decide
  | vote l => cases l <;> decide
  | pre l => cases l <;> decide
  | tiles l => cases l <;> decide
  | relinq l => cases l <;> decide
  | bar2 l => cases l <;> decide
  | dealloc l => cases l <;> decide
  | exit l => cases l <;> decide
  | _ => decide

theorem setS_same (v : V) (x : BitVec 64) (k : Fin 14) :
    (setS v x k).slot = v.slot ∧ (setS v x k).kvp = v.kvp ∧ (setS v x k).pp = v.pp ∧
      (setS v x k).accum = v.accum ∧ (setS v x k).trip = v.trip ∧
      blocks p L g (setS v x k) = blocks p L g v := by
  fin_cases k <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A broadcast of the pipeline: the next site, with the broadcast's word recorded. -/
theorem refc_sh (k : Fin 14) {v : V} {x : BitVec 64} {n : Cnt → Nat} {e : Event} {r : Nat}
    {w : Bool} (hQ : RQ p L g (.sh k) v n r w)
    (hk : quietK e.kind = true) (hc : cls L g .mma e = false) :
    RC p L g (shNext k) { setS v x k with ps := v.ps + 1 } (SiteMachine.bump (cls L g) n e) := by
  have hb := bump_quiet (L := L) (g := g) (n := n) hk
  have hM := mm_move (L := L) (g := g) (s' := shNext k) hQ.2.2.1 hQ.2.2.2
    (by fin_cases k <;> simp [shNext, mmSite]) (fun h => by rw [hc] at h; cases h)
    (by rw [hc]; fin_cases k <;> simp [mmaAt, mmPl, jOff, shNext, Site.ord, pq])
  refine ⟨r, w, refQ_move (x0 := (Site.sh k).ord) hQ.1 ?_ (fun o => ?_) (fun o => ?_) ?_ ?_
    (fun _ => setS_same (p := p) (L := L) (g := g) v x k) ?_, fun h => ?_, hM.1, hM.2⟩
  · fin_cases k <;> decide
  · rw [hb.1]; fin_cases k <;> simp [acqD, ringA, Site.ord]
  · rw [hb.2.1]; fin_cases k <;> simp [comD, ringR, Site.ord]
  · rw [hb.2.2.1]; fin_cases k <;> simp [elD, Site.ord]
  · rw [hb.2.2.2]; fin_cases k <;> simp [elD, Site.ord]
  · show v.ps + 1 = v.ps + _; fin_cases k <;> simp [shD, Site.ord]
  · fin_cases k <;> simp [Site.ord, shNext, cmQ] at h

/-- A successful poll of the barrier at offset `o0`. -/
theorem refc_poll {s s' : Site} {v : V} {n : Cnt → Nat} {r : Nat} {w : Bool} {o0 pc par : Nat}
    {sc : MbarScope} (hQ : RQ p L g s v n r w)
    (hm : qmove s.ord s.ord s'.ord = true) (hcm : s'.ord ∈ cmQ → s.ord ∈ cmQ)
    (hD : ∀ o, acqD s.ord s.ord r o = if o = o0 then 1 else 0)
    (hC : ∀ o, comD s.ord s.ord r o = 0) (hE : elD s.ord = 0)
    (hms : mmSite s' = true → mmSite s = true) (hma : mmaAt s' r = mmaAt s r)
    (hS : shD s.ord = 0 := by decide) :
    RC p L g s' v (SiteMachine.bump (cls L g) n ⟨pc, .wait (bl L g o0) par true true sc⟩) := by
  have hM := mm_move (L := L) (g := g) (e := ⟨pc, .wait (bl L g o0) par true true sc⟩) hQ.2.2.1
    hQ.2.2.2 hms
    (by simp [cls]) (by simp [hma, cls])
  refine ⟨r, w, refQ_move hQ.1 hm (fun o => ?_) (fun o => ?_) ?_ ?_
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by simp [hS]), fun h => hQ.2.1 (hcm h), hM.1, hM.2⟩
  · rw [hD]
    by_cases ho : o = o0
    · subst ho; simp [SiteMachine.bump, cls]
    · have : ¬ bl L g o0 = bl L g o := fun h => ho (bl_inj.mp h).symm
      simp [SiteMachine.bump, cls, ho, this]
  · rw [hC]; simp [SiteMachine.bump, cls]
  · rw [hE]; simp [SiteMachine.bump, cls]
  · rw [hE]; simp [SiteMachine.bump, cls]

/-- A commit to the barrier at offset `o0`, on the lane that wins the elections. -/
theorem refc_commit {s : Site} {q' : Nat} {v : V} {n : Cnt → Nat} {r : Nat} {w : Bool}
    {o0 pc : Nat} {sp : TcCommit.Spec}
    (hQ : RefQ p L g s.ord v n r w ∧ (s.ord ∈ cmQ → w = true)) (hs : s.ord ∈ cmQ)
    (hm : qmove s.ord s.ord q' = true) (hloc : sp.mbar = bl L g o0)
    (hA : ∀ o, acqD s.ord s.ord r o = 0)
    (hD : ∀ o, comD s.ord s.ord r o = if o = o0 then 1 else 0) (hE : elD s.ord = 0)
    (hS : shD s.ord = 0 := by decide) :
    RefQ p L g q' v (SiteMachine.bump (cls L g) n ⟨pc, .tc (.commit sp)⟩) r w := by
  have hw := hQ.2 hs
  subst hw
  refine refQ_move hQ.1 hm (fun o => ?_) (fun o => ?_) ?_ ?_
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by simp [hS])
  · rw [hA]; simp [SiteMachine.bump, cls]
  · rw [hD]
    by_cases ho : o = o0
    · subst ho; simp [SiteMachine.bump, cls, hloc]
    · have : ¬ bl L g o0 = bl L g o := fun h => ho (bl_inj.mp h).symm
      simp [SiteMachine.bump, cls, hloc, ho, this]
  · rw [hE]; simp [SiteMachine.bump, cls]
  · rw [hE]; simp [SiteMachine.bump, cls]

/-- An election: the lane wins all elections or none (`Expect`), so the counts continue with
`w` the outcome. -/
theorem refc_elect {s : Site} {q' : Nat} {v v' : V} {n : Cnt → Nat} {r : Nat} {w : Bool}
    {pc inst ld : Nat} (hQ : RefQ p L g s.ord v n r w)
    (hE : ExpectElect L g n ⟨pc, .elect (2 ^ 32 - 1) inst ld⟩)
    (hm : qmove s.ord s.ord q' = true)
    (hA : ∀ o, acqD s.ord s.ord r o = 0) (hC : ∀ o, comD s.ord s.ord r o = 0)
    (hel : elD s.ord = 1)
    (hfirst : electAll s.ord r = 0 → ∀ o, commitAt s.ord r o = 0)
    (hv : 20 ≤ s.ord ∧ s.ord < 100 → v'.slot = v.slot ∧ v'.kvp = v.kvp ∧ v'.pp = v.pp ∧
      v'.accum = v.accum ∧ v'.trip = v.trip ∧ blocks p L g v' = blocks p L g v)
    (hps : v'.ps = v.ps := by rfl) (hS : shD s.ord = 0 := by decide) :
    RefQ p L g q' v' (SiteMachine.bump (cls L g) n ⟨pc, .elect (2 ^ 32 - 1) inst ld⟩) r
      (decide (ld = laneOf L g)) := by
  have hEl := hE _ inst ld rfl
  have key : (ld = laneOf L g → w = false → electAll s.ord r = 0) ∧
      (ld ≠ laneOf L g → w = true → electAll s.ord r = 0) := by
    refine ⟨fun hl hw => ?_, fun hl hw => ?_⟩
    · have := hQ.lost; rw [hw] at this; simp only [Bool.false_eq_true, ↓reduceIte] at this
      by_contra h0; exact hEl.2 (by omega) hl
    · have := hQ.won; rw [hw] at this; simp only [↓reduceIte] at this
      by_contra h0; exact hl (hEl.1 (by omega))
  have hQ' : RefQ p L g s.ord v n r (decide (ld = laneOf L g)) := by
    by_cases hl : ld = laneOf L g <;> cases w <;> simp only [hl, decide_true, decide_false] <;>
      first
      | exact hQ
      | (have h0 := key.1 hl rfl
         exact ⟨hQ.pre, hQ.regs, hQ.loop, hQ.tail, hQ.acq, fun o => by
           rw [hQ.com o]; simp [hfirst h0 o], by rw [hQ.won]; simp [h0],
           by rw [hQ.lost]; simp [h0], hQ.ps⟩)
      | (have h0 := key.2 hl rfl
         exact ⟨hQ.pre, hQ.regs, hQ.loop, hQ.tail, hQ.acq, fun o => by
           rw [hQ.com o]; simp [hfirst h0 o], by rw [hQ.won]; simp [h0],
           by rw [hQ.lost]; simp [h0], hQ.ps⟩)
  refine refQ_move hQ' hm (fun o => ?_) (fun o => ?_) ?_ ?_ hv (by simp [hps, hS])
  · rw [hA]; simp [SiteMachine.bump, cls]
  · rw [hC]; simp [SiteMachine.bump, cls]
  · rw [hel]; by_cases hl : ld = laneOf L g <;> simp [SiteMachine.bump, cls, hl]
  · rw [hel]; by_cases hl : ld = laneOf L g <;> simp [SiteMachine.bump, cls, hl]

/-- A move that passes a commit the lane does not issue (it lost the election). -/
theorem refQ_skip {q q' : Nat} {v : V} {n : Cnt → Nat} {r : Nat}
    (hQ : RefQ p L g q v n r false) (hm : qmove q q q' = true)
    (hA : ∀ o, acqD q q r o = 0) (hE : elD q = 0) (hS : shD q = 0 := by decide) :
    RefQ p L g q' v n r false :=
  refQ_move hQ hm (fun o => by simp [hA]) (fun o => by simp) (by simp) (by simp [hE])
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by simp [hS])

/-- An election whose successor is no commit site. -/
theorem refc_elect' {s s' : Site} {v v' : V} {n : Cnt → Nat} {r : Nat} {w : Bool}
    {pc inst ld : Nat} (hQ : RefQ p L g s.ord v n r w) (h2 : n .mma = if w then mmaAt s r else 0)
    (hE : ExpectElect L g n ⟨pc, .elect (2 ^ 32 - 1) inst ld⟩)
    (hm : qmove s.ord s.ord s'.ord = true)
    (hA : ∀ o, acqD s.ord s.ord r o = 0) (hC : ∀ o, comD s.ord s.ord r o = 0)
    (hel : elD s.ord = 1) (hfirst : electAll s.ord r = 0 → ∀ o, commitAt s.ord r o = 0)
    (hv : 20 ≤ s.ord ∧ s.ord < 100 → v'.slot = v.slot ∧ v'.kvp = v.kvp ∧ v'.pp = v.pp ∧
      v'.accum = v.accum ∧ v'.trip = v.trip ∧ blocks p L g v' = blocks p L g v)
    (hcm : s'.ord ∉ cmQ) (hms : mmSite s' = true → ld = laneOf L g)
    (hfm : electAll s.ord r = 0 → mmaAt s r = 0)
    (hma : ld = laneOf L g → mmaAt s' r = mmaAt s r) (hps : v'.ps = v.ps := by rfl)
    (hS : shD s.ord = 0 := by decide) :
    RC p L g s' v' (SiteMachine.bump (cls L g) n ⟨pc, .elect (2 ^ 32 - 1) inst ld⟩) :=
  ⟨r, _, refc_elect hQ hE hm hA hC hel hfirst hv hps hS, fun h => absurd h hcm,
    fun h => by simp [hms h], mm_elect hQ h2 hE hfm hma⟩

theorem shD_ce (c : Fin 12) : shD (Site.ce c).ord = 0 := by fin_cases c <;> decide
theorem shD_cm (c : Fin 12) : shD (Site.cm c).ord = 0 := by fin_cases c <;> decide

/-- The election before commit `c` on the lane that wins it: the counts at the commit. -/
theorem refc_win {c : Fin 12} {v : V} {n : Cnt → Nat} {r : Nat} {w : Bool} {pc inst ld : Nat}
    (hQ : RefQ p L g (Site.ce c).ord v n r w)
    (hE : ExpectElect L g n ⟨pc, .elect (2 ^ 32 - 1) inst ld⟩) (hl : ld = laneOf L g)
    (hm : qmove (Site.ce c).ord (Site.ce c).ord (Site.cm c).ord = true)
    (hA : ∀ o, acqD (Site.ce c).ord (Site.ce c).ord r o = 0)
    (hC : ∀ o, comD (Site.ce c).ord (Site.ce c).ord r o = 0) (hel : elD (Site.ce c).ord = 1)
    (hfirst : electAll (Site.ce c).ord r = 0 → ∀ o, commitAt (Site.ce c).ord r o = 0)
    (h2 : n .mma = if w then mmaAt (.ce c) r else 0)
    (hfm : electAll (Site.ce c).ord r = 0 → mmaAt (.ce c) r = 0)
    (hma : ld = laneOf L g → mmaAt (.cm c) r = mmaAt (.ce c) r) :
    RC p L g (.cm c) v (SiteMachine.bump (cls L g) n ⟨pc, .elect (2 ^ 32 - 1) inst ld⟩) := by
  have h := refc_elect (v' := v) hQ hE hm hA hC hel hfirst (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    rfl (shD_ce c)
  have hM := mm_elect hQ h2 hE hfm hma
  rw [decide_eq_true hl] at h hM
  exact ⟨r, true, h, fun _ => rfl, fun _ => rfl, hM⟩

/-- The election before commit `c` on a lane that loses it: the counts after the commit. -/
theorem refc_lose {c : Fin 12} {v : V} {n : Cnt → Nat} {r : Nat} {w : Bool} {pc inst ld : Nat}
    (hQ : RefQ p L g (Site.ce c).ord v n r w)
    (hE : ExpectElect L g n ⟨pc, .elect (2 ^ 32 - 1) inst ld⟩) (hl : ld ≠ laneOf L g)
    (hm : qmove (Site.ce c).ord (Site.ce c).ord (Site.cm c).ord = true)
    (hA : ∀ o, acqD (Site.ce c).ord (Site.ce c).ord r o = 0)
    (hC : ∀ o, comD (Site.ce c).ord (Site.ce c).ord r o = 0) (hel : elD (Site.ce c).ord = 1)
    (hfirst : electAll (Site.ce c).ord r = 0 → ∀ o, commitAt (Site.ce c).ord r o = 0)
    (hm2 : qmove (Site.cm c).ord (Site.cm c).ord ((Site.cm c).ord + 1) = true)
    (hA2 : ∀ o, acqD (Site.cm c).ord (Site.cm c).ord r o = 0) (hE2 : elD (Site.cm c).ord = 0) :
    RefQ p L g ((Site.cm c).ord + 1) v
      (SiteMachine.bump (cls L g) n ⟨pc, .elect (2 ^ 32 - 1) inst ld⟩) r false := by
  have h := refc_elect (v' := v) hQ hE hm hA hC hel hfirst (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    rfl (shD_ce c)
  rw [decide_eq_false hl] at h
  exact refQ_skip h hm2 hA2 hE2 (shD_cm c)

/-! ### The loop's entry and end -/

/-- The loop registers after a round. -/
@[expose] def endV (v : V) : V :=
  { v with
    slot := sel (scmpi .eq .b (addi (slot1 v) 1) 3) (i32 0) (addi (slot1 v) 1),
    kvp := xor32 (kvp1 v) (sel (scmpi .eq .b (addi (slot1 v) 1) 3) (i32 1) (i32 0)),
    pp := xori v.pp 1, trip := addi v.trip 1, accum := i32 1 }

theorem loopEnd_eq (d : D) : loopEnd d =
    if scmpi .ne .b (addi d.v.trip 1) (-1) then ⟨.wt 3, endV d.v⟩ else ⟨.ce 7, endV d.v⟩ := rfl

theorem loopEnd_regs {v : V} {r : Nat} (h : LoopRegs v r) : LoopRegs (endV v) (r + 1) := by
  have h1 := slot1_eq h
  obtain ⟨-, -, hp, -⟩ := h
  obtain ⟨hs1, hk1⟩ := h1
  simp only [LoopRegs, endV, hs1, hk1, hp]
  have h6 : r % 6 < 6 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, ?_, by simp [iw]⟩
  · interval_cases hr : r % 6
    all_goals first
      | (rw [show (2 * r + 2) % 3 = 2 by omega, show (2 * (r + 1) + 1) % 3 = 0 by omega]; decide)
      | (rw [show (2 * r + 2) % 3 = 1 by omega, show (2 * (r + 1) + 1) % 3 = 2 by omega]; decide)
      | (rw [show (2 * r + 2) % 3 = 0 by omega, show (2 * (r + 1) + 1) % 3 = 1 by omega]; decide)
  · interval_cases hr : r % 6
    all_goals first
      | (rw [show (2 * r + 2) % 3 = 2 by omega, show (2 * r + 2) / 3 % 2 = 0 by omega,
          show (2 * (r + 1) + 1) / 3 % 2 = 1 by omega]; decide)
      | (rw [show (2 * r + 2) % 3 = 1 by omega, show (2 * r + 2) / 3 % 2 = 1 by omega,
          show (2 * (r + 1) + 1) / 3 % 2 = 1 by omega]; decide)
      | (rw [show (2 * r + 2) % 3 = 0 by omega, show (2 * r + 2) / 3 % 2 = 0 by omega,
          show (2 * (r + 1) + 1) / 3 % 2 = 0 by omega]; decide)
  · rcases Nat.mod_two_eq_zero_or_one r with h2 | h2
    · rw [h2, show (r + 1) % 2 = 1 by omega]; decide
    · rw [h2, show (r + 1) % 2 = 0 by omega]; decide

/-- A place that is no commit site. -/
macro "not_cm" : term =>
  `(fun h => absurd h (by simp [Site.ord, cmQ, ceNext, scAt, scanLate]))

/-- The rounds done after commit `c`'s successor. -/
@[expose] def rStep (c : Fin 12) (r : Nat) : Nat := if c.val = 6 then r + 1 else r

/-- The successor of commit `c`, from the place after it. -/
theorem ceNext_ref0 {c : Fin 12} {s0 : Site} {v : V} {n : Cnt → Nat} {r : Nat} {w : Bool}
    (hQ : RefQ p L g ((Site.cm c).ord + 1) v n r w) :
    ∃ r', r' = rStep c r ∧
      RefQ p L g (ceNext p L g ⟨s0, v⟩ c).site.ord (ceNext p L g ⟨s0, v⟩ c).v n r' w ∧
      ((ceNext p L g ⟨s0, v⟩ c).site.ord ∈ cmQ → w = true) := by
  fin_cases c
  case «2» =>
    replace hQ : RefQ p L g 17 v n r w := hQ
    have hr := hQ.pre (by decide)
    subst hr
    simp only [ceNext, enterLoop]
    have hB := toSigned_r32 (blocks p L g v)
    have h2 : toSigned 32 (i32 2) = 2 := by decide
    split <;> rename_i hlt <;> simp only [scmpi, PTX.compare, decide_eq_true_eq, h2] at hlt
    · refine ⟨0, rfl, ?_, not_cm⟩
      show RefQ p L g 60 _ n 0 w
      refine ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, rfl, rfl, rfl⟩,
        fun h => absurd h (by decide), fun _ => .inr ⟨rfl, ?_⟩, fun o => ?_, fun o => ?_, ?_, ?_,
        ?_⟩
      · show toSigned 32 (r32 (blocks p L g v)) < 2
        exact hlt
      all_goals first
        | (rw [hQ.acq]; simp [acqAt, ringAcq, pq])
        | (rw [hQ.com]; simp [commitAt, ringRel, pq])
        | (rw [hQ.won]; simp [electAll, pq])
        | (rw [hQ.lost]; simp [electAll, pq])
        | (simp only [hQ.ps]; simp [shAt, pq])
    · refine ⟨0, rfl, ?_, not_cm⟩
      show RefQ p L g 20 _ n 0 w
      refine ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, rfl, rfl, rfl⟩,
        fun _ => ⟨?_, ?_⟩, fun h => absurd h (by decide), fun o => ?_, fun o => ?_, ?_, ?_, ?_⟩
      · show (0 : Int) + 1 < toSigned 32 (r32 (blocks p L g v))
        omega
      · simp only [Bs, neg32_eq]; rfl
      all_goals first
        | (rw [hQ.acq]; simp [acqAt, ringAcq, pq])
        | (rw [hQ.com]; simp [commitAt, ringRel, pq])
        | (rw [hQ.won]; simp [electAll, pq])
        | (rw [hQ.lost]; simp [electAll, pq])
        | (simp only [hQ.ps]; simp [shAt, pq])
  case «6» =>
    replace hQ : RefQ p L g 50 v n r w := hQ
    have hR := loopEnd_regs (hQ.regs (by decide))
    obtain ⟨hlt, htrip⟩ := hQ.loop (by decide)
    have hB := toSigned_r32 (blocks p L g v)
    have ht : (endV v).trip = i32 (((r + 1 : Nat) : Int) - Bs p L g v) := by
      simp only [endV, htrip, i32_addi]; congr 1; push_cast; ring
    have hBe : Bs p L g (endV v) = Bs p L g v := rfl
    simp only [ceNext, loopEnd_eq]
    split <;> rename_i hne <;> rw [htrip, i32_addi] at hne
    · have hne' := (ne_m1 (by simp only [Bs] at hlt hB ⊢; omega) (by omega)).mp hne
      refine ⟨r + 1, rfl, ?_, not_cm⟩
      show RefQ p L g 20 (endV v) n (r + 1) w
      refine ⟨fun h => absurd h (by decide), fun _ => hR, fun _ => ⟨?_, ?_⟩,
        fun h => absurd h (by decide), fun o => ?_, fun o => ?_, ?_, ?_, ?_⟩
      · rw [hBe]; push_cast; omega
      · rw [hBe]; exact ht
      all_goals first
        | (rw [hQ.acq]; simp [acqAt, ringAcq, pq]; done)
        | (rw [hQ.com]; simp [commitAt, ringRel, pq]; done)
        | (rw [hQ.won]; simp [electAll, pq] <;> omega)
        | (rw [hQ.lost]; simp [electAll, pq] <;> omega)
        | (simp only [endV, hQ.ps]; simp [shAt, pq] <;> omega)
    · have hne' : ¬ ((r : Int) - Bs p L g v + 1 ≠ -1) := fun h =>
        hne ((ne_m1 (by simp only [Bs] at hlt hB ⊢; omega) (by omega)).mpr h)
      refine ⟨r + 1, rfl, ?_, not_cm⟩
      show RefQ p L g 60 (endV v) n (r + 1) w
      refine ⟨fun h => absurd h (by decide), fun _ => hR, fun h => absurd h (by decide),
        fun _ => .inl ?_, fun o => ?_, fun o => ?_, ?_, ?_, ?_⟩
      · rw [hBe]; push_cast; omega
      all_goals first
        | (rw [hQ.acq]; simp [acqAt, ringAcq, pq]; done)
        | (rw [hQ.com]; simp [commitAt, ringRel, pq]; done)
        | (rw [hQ.won]; simp [electAll, pq] <;> omega)
        | (rw [hQ.lost]; simp [electAll, pq] <;> omega)
        | (simp only [endV, hQ.ps]; simp [shAt, pq] <;> omega)
  case «11» =>
    replace hQ : RefQ p L g 86 v n r w := hQ
    simp only [ceNext, passStart, ↓reduceIte]
    split_ifs <;> refine ⟨r, rfl, ?_, not_cm⟩ <;>
      show RefQ p L g 100 _ n r w <;>
      refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun o => ?_, fun o => ?_, ?_,
        ?_, ?_⟩
    all_goals first
      | (rw [hQ.acq]; simp [acqAt, ringAcq, pq]; done)
      | (rw [hQ.com]; simp [commitAt, ringRel, pq]; done)
      | (rw [hQ.won]; simp [electAll, pq]; done)
      | (rw [hQ.lost]; simp [electAll, pq]; done)
      | (simp only [hQ.ps]; simp [shAt, pq]; done)
  all_goals exact ⟨r, rfl, hQ, not_cm⟩

/-- The successor of commit `c` is no MMA site, and its MMA count is the place's. -/
theorem ceNext_mm {c : Fin 12} {s0 : Site} {v : V} {r : Nat} :
    mmSite (ceNext p L g ⟨s0, v⟩ c).site = false ∧
      mmaAt (ceNext p L g ⟨s0, v⟩ c).site (rStep c r) =
        mmPl ((Site.cm c).ord + 1) r := by
  fin_cases c <;> simp only [ceNext, enterLoop, loopEnd_eq, passStart] <;> (try split_ifs) <;>
    simp [mmSite, mmaAt, mmPl, jOff, Site.ord, pq, rStep, scanLate] <;> omega

/-- The successor of commit `c`, from the place after it. -/
theorem ceNext_ref {c : Fin 12} {s0 : Site} {v : V} {n : Cnt → Nat} {r : Nat} {w : Bool}
    (hQ : RefQ p L g ((Site.cm c).ord + 1) v n r w)
    (hmm : n .mma = if w then mmPl ((Site.cm c).ord + 1) r else 0) :
    RC p L g (ceNext p L g ⟨s0, v⟩ c).site (ceNext p L g ⟨s0, v⟩ c).v n := by
  obtain ⟨r', hr, hQ', hcm⟩ := ceNext_ref0 (s0 := s0) hQ
  obtain ⟨h1, h2⟩ := ceNext_mm (p := p) (L := L) (g := g) (c := c) (s0 := s0) (v := v) (r := r)
  subst hr
  exact ⟨_, w, hQ', hcm, ⟨fun h => absurd (h1.symm.trans h) (by decide), by rw [hmm, h2]⟩⟩

/-- A commit, then its successor. -/
theorem refc_commit_next {c : Fin 12} {s0 : Site} {v : V} {n : Cnt → Nat} {r : Nat} {w : Bool}
    {o0 pc : Nat} {sp : TcCommit.Spec}
    (hQ : RefQ p L g (Site.cm c).ord v n r w ∧ ((Site.cm c).ord ∈ cmQ → w = true))
    (hs : (Site.cm c).ord ∈ cmQ)
    (hm : qmove (Site.cm c).ord (Site.cm c).ord ((Site.cm c).ord + 1) = true)
    (hloc : sp.mbar = bl L g o0) (hA : ∀ o, acqD (Site.cm c).ord (Site.cm c).ord r o = 0)
    (hD : ∀ o, comD (Site.cm c).ord (Site.cm c).ord r o = if o = o0 then 1 else 0)
    (hE : elD (Site.cm c).ord = 0)
    (hmm : n .mma = if w then mmaAt (.cm c) r else 0) :
    RC p L g (ceNext p L g ⟨s0, v⟩ c).site (ceNext p L g ⟨s0, v⟩ c).v
      (SiteMachine.bump (cls L g) n ⟨pc, .tc (.commit sp)⟩) :=
  ceNext_ref (refc_commit (s := .cm c) hQ hs hm hloc hA hD hE (shD_cm c)) (by
    have hc : cls L g .mma ⟨pc, .tc (.commit sp)⟩ = false := rfl
    simp only [SiteMachine.bump, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hmm]
    fin_cases c <;> simp [mmaAt, mmPl, jOff, Site.ord, pq])

theorem afterTiles_ord {d d' : D} {x : BitVec 64}
    (h : (afterTiles p L g d x).map some = some (some d')) :
    (d'.site.ord = 0 ∧ (d'.site = .q0 ∨ d'.site = .relinq false)) ∧ d'.v.ps = d.v.ps := by
  simp only [afterTiles] at h
  split_ifs at h <;> simp at h
  all_goals (subst h; simp [Site.ord])

/-- The places of concrete sites as numbers. -/
macro "ord_simp" : tactic => `(tactic| simp only [Site.ord, Fin.isValue, Fin.coe_ofNat_eq_mod,
  Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero, wtNext, shNext, qkDone, pvDone,
  ↓reduceIte, Bool.false_eq_true])

/-- What a move between concrete places adds to the counts. -/
macro "cnt_tac" : tactic => `(tactic| (
  first
    | (intro o; (try ord_simp); simp [acqD, comD, ringA, ringR, ringAcq, ringRel, pq, cmO,
        Fin.coe_ofNat_eq_mod, List.getD_cons_succ, List.getD_cons_zero] <;>
        (try split_ifs) <;> omega)
    | ((try ord_simp); simp [elD])
    | (intro h o
       simp only [Site.ord, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ,
         List.getD_cons_zero] at h ⊢
       simp [electAll, commitAt, ringRel, pq, ringCount] at h ⊢ <;> omega)))

set_option hygiene false in
/-- Before the pipeline no loop round is done: `r = 0` from the reference invariant. -/
macro "pre_r" : tactic => `(tactic| try (
  have hr := hQ.1.pre
  simp only [Site.ord, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ,
    List.getD_cons_zero, Nat.reduceLT, true_implies, false_implies] at hr
  try subst hr))

set_option hygiene false in
/-- The location of a poll or commit as the barrier at its offset. -/
macro "loc_tac" : tactic => `(tactic| (
  simp only [wtOp, mwOp, cmOp, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, ↓reduceIte] at *
  first
    | rw [(slot1_eq (hQ.1.regs (by decide))).1, smLoc_slot hp (by omega)]
    | rw [(slot1_eq (hQ.1.regs (by decide))).1, smLoc_slot56 hp (by omega)]
    | rw [(hQ.1.regs (by decide)).1, smLoc_slot hp (by omega)]
    | rw [(hQ.1.regs (by decide)).1, smLoc_slot56 hp (by omega)]
    | rw [smLoc_sb144 hp]
    | simp (disch := decide) only [smLoc_addi hp, smLoc_sbW hp, smLoc_sb144 hp, Int.toNat_zero,
        Int.reduceToNat]))

set_option hygiene false in
/-- A quiet step of a branch `hn : X = d'` (or its symmetric form). -/
macro "rq_quiet" : tactic => `(tactic| (
  first | subst hn | (simp only [Option.some.injEq] at hn; subst hn)
  exact refc_quiet hQ (by simp [quietK])
    (by simp only [Site.ord, scanLate, loopOf, Fin.isValue, shNext, qkDone,
      pvDone, wtNext, ↓reduceIte, Bool.false_eq_true]; decide)
    (by simp only [Site.ord, scanLate, loopOf, Fin.isValue, shNext, qkDone,
      pvDone, wtNext, ↓reduceIte, Bool.false_eq_true]; decide)
    (by first
      | (intro h; simp [Site.ord, scanLate, Fin.isValue] at h; done)
      | exact (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      | exact (fun _ => setS_same _ _ _))
    rfl (fun h => by revert h; simp [mmSite, shNext, qkDone, pvDone, wtNext])
    (fun h => by revert h; simp [cls, mmSite])
    (by first
      | (simp [mmaAt, mmPl, jOff, Site.ord, pq, cls, shNext, qkDone, pvDone, wtNext, scanLate,
          loopOf]; done)
      | (simp_all [mmaAt, mmPl, jOff, Site.ord, pq, cls, qkDone, pvDone, Fin.val_add] <;> omega))))

/-- No MMA before the first election. -/
macro "mfm_tac" : tactic => `(tactic| (
  intro h
  simp only [Site.ord, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ,
    List.getD_cons_zero] at h ⊢
  simp [electAll, mmaAt, mmPl, jOff, Site.ord, pq] at h ⊢ <;> omega))

/-- The step obligation of the counts at site `s`. -/
@[expose] def StepRef (p : Params) (L : Launch) (g : Nat) (s : Site) : Prop :=
  ∀ (v : V) (n : Cnt → Nat) (r : Nat) (w : Bool) (pc : Nat) (k : Kind) (d' : D),
    RQ p L g s v n r w →
    ExpectElect L g n ⟨pc, k⟩ → Ev p L g ⟨s, v⟩ ⟨pc, k⟩ → (∀ f, k ≠ .ub f) →
    succ p L g ⟨s, v⟩ ⟨pc, k⟩ = some (some d') →
      RC p L g d'.site d'.v (SiteMachine.bump (cls L g) n ⟨pc, k⟩)

/-! ### The steps of the counts -/

set_option hygiene false in
macro "scan_step" : tactic => `(tactic| (
  intro v n r w pc kd d' hQ hE hev hub hn
  all_goals simp only [Ev] at hev
  all_goals shape_destructR hev
  all_goals simp only [succ, word32, scAt, afterTotal, loopHead, scanExit, passStart,
    reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hn
  all_goals repeat' split at hn
  all_goals first | (cases hn; done) | rq_quiet))

theorem step_word (k : Epilogue.Scan) : StepRef p L g (.word k) := by cases k <;> scan_step
theorem step_down (k : Epilogue.Scan) : StepRef p L g (.down k) := by cases k <;> scan_step
theorem step_up (k : Epilogue.Scan) (j : Fin 5) : StepRef p L g (.up k j) := by
  cases k <;> fin_cases j <;> scan_step
theorem step_total (k : Epilogue.Scan) : StepRef p L g (.total k) := by cases k <;> scan_step
theorem step_vote (l : Bool) : StepRef p L g (.vote l) := by cases l <;> scan_step
theorem step_pre (l : Bool) : StepRef p L g (.pre l) := by cases l <;> scan_step
theorem step_bar1 : StepRef p L g .bar1 := by scan_step
theorem step_ldAlloc : StepRef p L g .ldAlloc := by scan_step
theorem step_bcast : StepRef p L g .bcast := by scan_step
theorem step_q0 : StepRef p L g .q0 := by scan_step
theorem step_q1 : StepRef p L g .q1 := by scan_step
theorem step_uk : StepRef p L g .uk := by scan_step
theorem step_relinq (l : Bool) : StepRef p L g (.relinq l) := by cases l <;> scan_step
theorem step_bar2 (l : Bool) : StepRef p L g (.bar2 l) := by cases l <;> scan_step
theorem step_dealloc (l : Bool) : StepRef p L g (.dealloc l) := by cases l <;> scan_step

theorem step_exit (l : Bool) : StepRef p L g (.exit l) := by
  intro v n r w pc kd d' hQ hE hev hub hn
  simp [succ] at hn

/-- The counts across the tile count's broadcast. -/
theorem step_tiles (l : Bool) : StepRef p L g (.tiles l) := by
  intro v n r w pc kd d' hQ hE hev hub hn
  cases l <;> simp only [Ev] at hev <;> shape_destructR hev <;>
    simp only [succ, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hn <;> split at hn
  all_goals first | (cases hn; done) | skip
  · obtain ⟨s', v'⟩ := d'
    obtain ⟨h, hps⟩ := afterTiles_ord hn
    simp only at h hps
    obtain ⟨h, hs⟩ := h
    exact refc_quiet hQ (by simp [quietK]) (by rw [h]; decide) (by rw [h]; decide)
      (fun h => by simp [Site.ord] at h) hps
      (by rcases hs with hs | hs <;> rw [hs] <;> simp [mmSite]) (by simp [cls])
      (by rcases hs with hs | hs <;> rw [hs] <;> simp [mmaAt, mmPl, jOff, Site.ord, pq, cls])
  · rq_quiet

/-- The counts across a broadcast of the pipeline. -/
theorem step_sh (k : Fin 14) : StepRef p L g (.sh k) := by
  intro v n r w pc kd d' hQ hE hev hub hn
  fin_cases k <;> simp only [Ev] at hev <;> shape_destructR hev <;>
    simp only [succ, word32, reduceCtorEq] at hn <;> repeat' split at hn
  all_goals first | (cases hn; done) | skip
  all_goals simp only [Option.some.injEq] at hn
  all_goals subst hn
  all_goals exact refc_sh _ hQ rfl rfl

/-- The counts across a QK MMA. -/
theorem step_qk (b : Fin 4) (j : Fin 8) : StepRef p L g (.qk b j) := by
  intro v n r w pc kd d' hQ hE hev hub hn
  fin_cases b <;> simp only [Ev] at hev <;> shape_destructR hev <;> simp only [succ] at hn <;>
    split at hn
  all_goals rq_quiet

/-- The counts across a PV MMA. -/
theorem step_pv (b : Fin 4) (j : Fin 8) : StepRef p L g (.pv b j) := by
  intro v n r w pc kd d' hQ hE hev hub hn
  fin_cases b <;> fin_cases j <;> simp only [Ev] at hev <;> shape_destructR hev <;>
    simp only [succ, Fin.isValue, Fin.reduceFinMk] at hn
  all_goals rq_quiet

/-- The counts across a poll outside the PV blocks. -/
theorem step_wt (hp : Pre p L m) (k : Fin 10) : StepRef p L g (.wt k) := by
  intro v n r w pc kd d' hQ hE hev hub hn
  fin_cases k <;> simp only [Ev] at hev <;> shape_destructR hev <;>
    simp only [succ, reduceCtorEq] at hn
  all_goals first | (cases hn; done) | skip
  all_goals split at hn <;> rename_i hok <;> simp only [Option.some.injEq] at hn <;> subst hn
  all_goals pre_r
  all_goals first
    | (exact refc_quiet hQ (by simp_all [quietK]) (qmove_refl (ord_le _)) id
        (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl id (by simp [cls]) (by simp [cls]))
    | (subst hok; loc_tac
       exact refc_poll hQ (by decide) (by decide) (by cnt_tac) (by cnt_tac) (by cnt_tac)
         (by simp [mmSite, wtNext]) (by simp [mmaAt, mmPl, jOff, Site.ord, pq, wtNext]))

/-- The counts across the poll inside a PV block. -/
theorem step_mw (hp : Pre p L m) (b : Fin 4) (ld : Bool) : StepRef p L g (.mw b ld) := by
  intro v n r w pc kd d' hQ hE hev hub hn
  fin_cases b <;> cases ld <;> simp only [Ev] at hev <;> shape_destructR hev <;>
    simp only [succ, reduceCtorEq] at hn
  all_goals first | (cases hn; done) | skip
  all_goals split at hn <;> rename_i hok <;> simp only [Option.some.injEq] at hn <;> subst hn
  all_goals pre_r
  all_goals first
    | (exact refc_quiet hQ (by simp_all [quietK]) (qmove_refl (ord_le _)) id
        (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl id (by simp [cls]) (by simp [cls]))
    | (subst hok; rw [mw_loc hp]; simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
         ↓reduceIte] at *
       exact refc_poll hQ (by decide) (by decide) (by cnt_tac) (by cnt_tac) (by cnt_tac)
         (by simp [mmSite, pvDone]) (by simp [mmaAt, mmPl, jOff, Site.ord, pq, pvDone] <;> omega))

/-- The counts across the election before a QK block. -/
theorem step_eq (b : Fin 4) : StepRef p L g (.eq b) := by
  intro v n r w pc kd d' hQ hE hev hub hn
  all_goals fin_cases b
  all_goals simp only [Ev] at hev
  all_goals shape_destructR hev
  all_goals simp only [succ, reduceCtorEq] at hn
  all_goals first | (cases hn; done) | skip
  all_goals simp only [Option.some.injEq] at hn
  all_goals subst hn
  all_goals try dsimp only
  all_goals pre_r
  all_goals split
  all_goals exact refc_elect' hQ.1 hQ.2.2.2 hE (by decide) (by cnt_tac) (by cnt_tac) (by cnt_tac)
                  (by cnt_tac) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by decide)
                  (fun h => by first | (simp [mmSite, qkDone, pvDone] at h; done) | simp_all)
                  (by mfm_tac)
                  (fun hl => by first | (simp [mmaAt, mmPl, jOff, Site.ord, pq]; done)
                                      | exact absurd hl.symm ‹_›)

/-- The counts across the election before a PV block. -/
theorem step_ep (b : Fin 4) : StepRef p L g (.ep b) := by
  intro v n r w pc kd d' hQ hE hev hub hn
  all_goals fin_cases b
  all_goals simp only [Ev] at hev
  all_goals shape_destructR hev
  all_goals simp only [succ, reduceCtorEq] at hn
  all_goals first | (cases hn; done) | skip
  all_goals simp only [Option.some.injEq] at hn
  all_goals subst hn
  all_goals try dsimp only
  all_goals pre_r
  all_goals split
  all_goals exact refc_elect' hQ.1 hQ.2.2.2 hE (by decide) (by cnt_tac) (by cnt_tac) (by cnt_tac)
                  (by cnt_tac) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by decide)
                  (fun h => by first | (simp [mmSite, qkDone, pvDone] at h; done) | simp_all)
                  (by mfm_tac)
                  (fun hl => by first | (simp [mmaAt, mmPl, jOff, Site.ord, pq]; done)
                                      | exact absurd hl.symm ‹_›)

/-- The counts across the election before a commit. -/
theorem step_ce (c : Fin 12) : StepRef p L g (.ce c) := by
  intro v n r w pc kd d' hQ hE hev hub hn
  fin_cases c <;> simp only [Ev] at hev <;> shape_destructR hev <;>
    simp only [succ, reduceCtorEq] at hn
  all_goals first | (cases hn; done) | skip
  all_goals simp only [Option.some.injEq] at hn
  all_goals subst hn
  all_goals try dsimp only
  all_goals pre_r
  all_goals split <;> rename_i hl
  all_goals first
    | exact refc_win hQ.1 hE hl.symm (by decide) (by cnt_tac) (by cnt_tac) (by cnt_tac)
        (by cnt_tac) hQ.2.2.2 (by mfm_tac)
        (fun _ => by simp [mmaAt, mmPl, jOff, Site.ord, pq])
    | exact ceNext_ref (refc_lose hQ.1 hE (Ne.symm hl) (by decide) (by cnt_tac) (by cnt_tac)
        (by cnt_tac) (by cnt_tac) (by decide) (by cnt_tac) (by cnt_tac))
        (by rw [mm_elect (s' := .bar1) hQ.1 hQ.2.2.2 hE (by mfm_tac)
              (fun h => absurd h (Ne.symm hl))]
            simp [Ne.symm hl])

/-- The counts across a commit. -/
theorem step_cm (hp : Pre p L m) (c : Fin 12) : StepRef p L g (.cm c) := by
  intro v n r w pc kd d' hQ hE hev hub hn
  fin_cases c <;> simp only [Ev] at hev <;> shape_destructR hev
  all_goals first | exact absurd rfl (hub _) | skip
  all_goals simp only [succ] at hn
  all_goals simp only [Option.some.injEq] at hn
  all_goals subst hn
  all_goals pre_r
  all_goals rename_i hk hloc _
  all_goals subst hk
  all_goals rw [cm_loc hp _ (fun hc => hQ.1.regs (by revert hc; decide))] at hloc
  all_goals
    exact refc_commit_next ⟨hQ.1, hQ.2.1⟩ (by decide) (by decide) hloc (by cnt_tac) (by cnt_tac)
      (by cnt_tac) hQ.2.2.2

/-- **The counts and loop registers are kept by every step** on an event of the state's shape
that is not undefined behaviour and whose election returns what `ExpectElect` asks. -/
theorem rc_step (hp : Pre p L m) {d d' : D} {n : Cnt → Nat} {e : Event}
    (hJ : RC p L g d.site d.v n) (hE : ExpectElect L g n e) (hev : Ev p L g d e)
    (hub : ∀ f, e.kind ≠ .ub f) (hn : succ p L g d e = some (some d')) :
    RC p L g d'.site d'.v (SiteMachine.bump (cls L g) n e) := by
  obtain ⟨r, w, hQ⟩ := hJ
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, k⟩ := e
  have h : StepRef p L g s := by
    cases s with
    | bar1 => exact step_bar1
    | ldAlloc => exact step_ldAlloc
    | bcast => exact step_bcast
    | word sk => exact step_word sk
    | down sk => exact step_down sk
    | up sk j => exact step_up sk j
    | total sk => exact step_total sk
    | vote l => exact step_vote l
    | pre l => exact step_pre l
    | tiles l => exact step_tiles l
    | q0 => exact step_q0
    | q1 => exact step_q1
    | uk => exact step_uk
    | wt k => exact step_wt hp k
    | sh k => exact step_sh k
    | eq b => exact step_eq b
    | qk b j => exact step_qk b j
    | ep b => exact step_ep b
    | pv b j => exact step_pv b j
    | mw b ld => exact step_mw hp b ld
    | ce c => exact step_ce c
    | cm c => exact step_cm hp c
    | relinq l => exact step_relinq l
    | bar2 l => exact step_bar2 l
    | dealloc l => exact step_dealloc l
    | exit l => exact step_exit l
  exact h v n r w pc k d' hQ hE hev hub hn

/-! ### The broadcast words -/

/-- The Q descriptors' base, which the broadcast before the scan sends. -/
@[expose] def qxR (L : Launch) : BitVec 64 := ori (andi (shru (addi (sbW L) 35840) 4) 16320) 65536

/-- The Q descriptors of stage `st` (stage 0 is the Q base moved back by one stage). -/
@[expose] def qdOfR (L : Launch) (st : Nat) (i : Fin 8) : BitVec 64 :=
  if st = 0 then qstep (qinit (qxR L) i) (-2048) else qinit (qxR L) i

/-- The places at which the Q descriptors point at stage 0 (between the elections of the first
and the second QK block of a pass). -/
@[expose] def stepped (q : Nat) : Bool := decide (5 < q ∧ q ≤ 11 ∨ 31 < q ∧ q ≤ 44)

/-- The broadcast words of a state. -/
@[expose] def sAt (v : V) : Fin 14 → BitVec 64
  | 0 => v.s0 | 1 => v.s1 | 2 => v.s2 | 3 => v.s3 | 4 => v.s4 | 5 => v.s5 | 6 => v.s6
  | 7 => v.s7 | 8 => v.s8 | 9 => v.s9 | 10 => v.s10 | 11 => v.s11 | 12 => v.s12 | 13 => v.s13

/-- The end of the region of broadcast `k`. -/
@[expose] def winHi (k : Fin 14) : Nat :=
  [1000, 1000, 1000, 60, 60, 60, 60, 60, 60, 100, 100, 100, 100, 100].getD k.val 0

/-- Place `q` lies past broadcast `k` in the broadcast's region. -/
@[expose] def win (q : Nat) (k : Fin 14) : Bool := decide ((Site.sh k).ord < q ∧ q < winHi k)

/-- **The broadcast words**: past the Q broadcast the Q descriptors are those of the site's
stage, and past broadcast `k` in its region the word `s k` is its operand. -/
structure WordQ (L : Launch) (s : Site) (v : V) (_r : Nat) : Prop where
  qd : s.early = false → ∀ i, v.qd i = qdOfR L (if stepped s.ord then 0 else 1) i
  sh : ∀ k, win s.ord k = true → sAt v k = shSrc L v k

theorem WordQ.any {s : Site} {v : V} {r r' : Nat} (h : WordQ L s v r) : WordQ L s v r' :=
  ⟨h.qd, h.sh⟩

theorem shSrc_congr {v v' : V} (h : v'.slot = v.slot) (k : Fin 14) :
    shSrc L v' k = shSrc L v k := by
  fin_cases k <;> simp [shSrc, slot1, h]

/-- A step keeps the words when it changes none of them and passes no broadcast. -/
theorem wq_move {s s' : Site} {v v' : V} {r r' : Nat} (h : WordQ L s v r)
    (he : s'.early = false → s.early = false)
    (hst : s'.early = false → stepped s'.ord = stepped s.ord)
    (hw : ∀ k, win s'.ord k = true → win s.ord k = true)
    (hs : ∀ k, sAt v' k = sAt v k) (hq : v'.qd = v.qd)
    (hsl : ∀ k, win s'.ord k = true → shSrc L v' k = shSrc L v k) : WordQ L s' v' r' := by
  refine ⟨fun h' i => ?_, fun k hk => ?_⟩
  · rw [hq, h.qd (he h'), hst h']
  · rw [hs, hsl k hk, h.sh k (hw k hk)]

/-! #### The Q descriptors' moves -/

theorem toNat_tb32 (y : BitVec 64) : (truncBits 32 y).toNat = y.toNat % 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]; omega

theorem dhi_lt : dhi.toNat < 2 ^ 32 := by
  simp only [dhi, i32, truncBits, BitVec.toNat_ofNat]; omega

theorem toNat_join {lo : BitVec 64} (hlo : lo.toNat < 2 ^ 32) :
    (lo ||| dhi <<< 32).toNat = lo.toNat + dhi.toNat * 2 ^ 32 := by
  have hd := dhi_lt
  have h64 : dhi.toNat * 2 ^ 32 < 2 ^ 64 :=
    calc dhi.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hd (by positivity)
      _ = 2 ^ 64 := by norm_num
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt h64, ← Nat.shiftLeft_eq,
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq]
  omega

/-- A move of a joined descriptor moves its low word. -/
theorem qstep_join {lo : BitVec 64} (hlo : lo.toNat < 2 ^ 32) (off : Int) :
    qstep (lo ||| dhi <<< 32) off = addi lo off ||| dhi <<< 32 := by
  have hd := dhi_lt
  have hj := toNat_join hlo
  have h1 : truncBits 32 (lo ||| dhi <<< 32) = lo := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_tb32, hj]
    omega
  have h2 : truncBits 32 (BitVec.ofNat 64 ((lo ||| dhi <<< 32).toNat / 2 ^ 32)) = dhi := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_tb32, hj, BitVec.toNat_ofNat]
    omega
  unfold qstep
  rw [h1, h2]

theorem toNat_addi (x : BitVec 64) {n : Nat} (hx : x.toNat + n < 2 ^ 32) :
    (addi x (n : Int)).toNat = x.toNat + n := by
  simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

theorem toNat_addi_lt (x : BitVec 64) (n : Int) : (addi x n).toNat < 2 ^ 32 := by
  simp only [addi, truncBits, BitVec.toNat_ofNat]
  omega

theorem toNat_addi_c (x : BitVec 64) (n : Int) (c : Nat) (hc : (i32 n).toNat = c) :
    (addi x n).toNat = (x.toNat % 2 ^ 32 + c) % 2 ^ 32 := by
  show (truncBits 32 (truncBits 32 x + i32 n)).toNat = _
  rw [toNat_tb32, BitVec.toNat_add, toNat_tb32, hc]
  have : x.toNat % 2 ^ 32 + c < 2 ^ 64 := by
    have h2 : c < 2 ^ 32 := by rw [← hc]; simp only [i32, toNat_tb32]; omega
    omega
  rw [Nat.mod_eq_of_lt this]

theorem addi_back {lo : BitVec 64} (h1 : 2048 ≤ lo.toNat) (h2 : lo.toNat < 2 ^ 32) :
    addi (addi lo (-2048)) 2048 = lo := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_addi_c _ _ 2048 (by decide), toNat_addi_c _ _ (2 ^ 32 - 2048) (by decide)]
  omega

theorem qx_bounds : 65536 ≤ (qxR L).toNat ∧ (qxR L).toNat < 2 ^ 17 := by
  have hb : (i32 65536).toNat = 65536 := by decide
  have ha : (r32 (andi (shru (addi (sbW L) 35840) 4) 16320)).toNat < 2 ^ 17 := by
    rw [toNat_tb32]
    have : (andi (shru (addi (sbW L) 35840) 4) 16320).toNat ≤ (i32 16320).toNat := by
      simp only [andi, BitVec.toNat_and]; exact Nat.and_le_right
    have h16 : (i32 16320).toNat = 16320 := by decide
    omega
  unfold qxR ori
  rw [BitVec.toNat_or, hb]
  exact ⟨Nat.right_le_or, Nat.or_lt_two_pow ha (by norm_num)⟩

theorem qlo_bounds (i : Fin 8) :
    2048 ≤ (qlo (qxR L) i).toNat ∧ (qlo (qxR L) i).toNat < 2 ^ 32 := by
  have hx := qx_bounds (L := L)
  unfold qlo
  split
  · omega
  · have hq : ∃ n : Nat, qoff i = n ∧ n ≤ 1030 := by
      fin_cases i <;> simp [qoff] <;> first | exact ⟨_, rfl, by decide⟩ | omega
    obtain ⟨n, hn, hn'⟩ := hq
    rw [hn, toNat_addi _ (by omega)]
    omega

/-- **The Q descriptors move back**: the second QK block's election undoes the first's move. -/
theorem qd_back (i : Fin 8) : qstep (qstep (qinit (qxR L) i) (-2048)) 2048 = qinit (qxR L) i := by
  have hl := qlo_bounds (L := L) i
  simp only [qinit]
  rw [qstep_join hl.2, qstep_join (toNat_addi_lt _ _), addi_back hl.1 hl.2]

/-! #### The steps of the words -/

theorem ord_le100 (s : Site) : s.ord ≤ 100 := by
  cases s with
  | wt k => fin_cases k <;> decide
  | sh k => fin_cases k <;> decide
  | eq b => fin_cases b <;> decide
  | ep b => fin_cases b <;> decide
  | qk b j => fin_cases b <;> simp [Site.ord]
  | pv b j => fin_cases b <;> fin_cases j <;> decide
  | mw b l => fin_cases b <;> simp [Site.ord]
  | ce c => fin_cases c <;> decide
  | cm c => fin_cases c <;> decide
  | word k => cases k <;> decide
  | down k => cases k <;> decide
  | up k j => cases k <;> simp [Site.ord, scanLate]
  | total k => cases k <;> decide
  | vote l => cases l <;> decide
  | pre l => cases l <;> decide
  | tiles l => cases l <;> decide
  | relinq l => cases l <;> decide
  | bar2 l => cases l <;> decide
  | dealloc l => cases l <;> decide
  | exit l => cases l <;> decide
  | _ => decide

theorem qmove_lt {x0 q q' : Nat} (hm : qmove x0 q q' = true) {x : Nat} (hx : x ∈ cnt)
    (hne : x ≠ x0) : (x < q' ↔ x < q) := by
  simp only [qmove, Bool.and_eq_true, beq_iff_eq, decide_eq_decide, List.all_eq_true,
    decide_eq_true_eq] at hm
  have h6 : x < q' ↔ (x < q ∨ x = x0) := by
    rw [← decide_eq_decide, Bool.decide_or]; exact hm.2 x hx
  rw [h6]; simp [hne]

theorem sh_cnt (k : Fin 14) : (Site.sh k).ord ∈ cnt := by fin_cases k <;> decide

/-- A move that passes no broadcast keeps the windows. -/
theorem win_qmove {x0 q q' : Nat} (hm : qmove x0 q q' = true) (h1 : q ≤ 100) (h2 : q' ≤ 100)
    (hx0 : ∀ k : Fin 14, (Site.sh k).ord ≠ x0) (k : Fin 14) : win q' k = win q k := by
  have hl := qmove_lt hm (sh_cnt k) (hx0 k)
  obtain ⟨g1, g2, g3⟩ := qmove_regions hm
  have hh : (q' < winHi k ↔ q < winHi k) := by
    fin_cases k <;> simp only [winHi, Fin.isValue, List.getD_cons_succ, List.getD_cons_zero] <;>
      omega
  simp only [win, decide_eq_decide]
  exact and_congr hl hh

theorem stepped_qmove {x0 q q' : Nat} (hm : qmove x0 q q' = true)
    (hx0 : x0 ≠ 5 ∧ x0 ≠ 11 ∧ x0 ≠ 31 ∧ x0 ≠ 44) : stepped q' = stepped q := by
  have h5 := qmove_lt hm (x := 5) (by decide) (by omega)
  have h11 := qmove_lt hm (x := 11) (by decide) (by omega)
  have h31 := qmove_lt hm (x := 31) (by decide) (by omega)
  have h44 := qmove_lt hm (x := 44) (by decide) (by omega)
  simp only [stepped, decide_eq_decide]
  omega

/-- A step keeps the words when it changes none of them and passes no broadcast. -/
theorem wq_moveQ {x0 : Nat} {s s' : Site} {v v' : V} {r r' : Nat} (h : WordQ L s v r)
    (hm : qmove x0 s.ord s'.ord = true) (hx : ∀ k : Fin 14, (Site.sh k).ord ≠ x0)
    (hx0 : x0 ≠ 5 ∧ x0 ≠ 11 ∧ x0 ≠ 31 ∧ x0 ≠ 44)
    (he : s'.early = false → s.early = false)
    (hs : ∀ k, sAt v' k = sAt v k) (hq : v'.qd = v.qd)
    (hsl : ∀ k, shSrc L v' k = shSrc L v k) : WordQ L s' v' r' :=
  wq_move h he (fun _ => stepped_qmove hm hx0)
    (fun k hk => by rwa [win_qmove hm (ord_le100 _) (ord_le100 _) hx k] at hk) hs hq
    (fun k _ => hsl k)

/-- A successful poll or an election: a move passing its own place, changing no word. -/
theorem wq_self {s s' : Site} {v : V} {r r' : Nat} (h : WordQ L s v r)
    (hm : qmove s.ord s.ord s'.ord = true) (hx : ∀ k : Fin 14, (Site.sh k).ord ≠ s.ord)
    (hx0 : s.ord ≠ 5 ∧ s.ord ≠ 11 ∧ s.ord ≠ 31 ∧ s.ord ≠ 44)
    (he : s'.early = false → s.early = false) : WordQ L s' v r' :=
  wq_moveQ h hm hx hx0 he (fun _ => rfl) rfl (fun _ => rfl)

/-- A move passing no counted site. -/
theorem nx1000 : (∀ k : Fin 14, (Site.sh k).ord ≠ 1000) ∧
    (1000 ≠ 5 ∧ 1000 ≠ 11 ∧ 1000 ≠ 31 ∧ 1000 ≠ 44) := by decide

set_option hygiene false in
/-- A step that changes no word and passes no counted site. -/
macro "wq_quiet" : tactic => `(tactic| (
  first | subst hn | (simp only [Option.some.injEq] at hn; subst hn)
  exact wq_moveQ h
    (by simp only [Site.ord, scanLate, loopOf, Fin.isValue, shNext, qkDone,
      pvDone, wtNext, ↓reduceIte, Bool.false_eq_true]; decide) nx1000.1 nx1000.2
    (fun h' => by first | rfl | (simp [Site.early] at h'))
    (fun k => by fin_cases k <;> rfl) rfl (fun k => shSrc_congr rfl k)))

theorem shSrc_low {v v' : V} (k : Fin 14) (hk : k.val < 3) : shSrc L v' k = shSrc L v k := by
  fin_cases k <;> first | (simp at hk; done) | rfl

/-- The places of the successors of commit `c`. -/
@[expose] def ceTargets (c : Fin 12) : List Nat :=
  [[9], [15], [20, 60], [35], [44], [48], [20, 60], [62], [64], [82], [84], [100]].getD c.val []

theorem ceNext_ord {c : Fin 12} {s0 : Site} {v : V} :
    (ceNext p L g ⟨s0, v⟩ c).site.ord ∈ ceTargets c := by
  fin_cases c <;> simp only [ceNext, enterLoop, loopEnd_eq, passStart] <;> (try split_ifs) <;>
    simp [ceTargets, Site.ord, scanLate]

theorem ce_tab : ∀ c : Fin 12, ∀ t ∈ ceTargets c, stepped t = stepped (Site.cm c).ord ∧
    stepped t = stepped (Site.ce c).ord ∧ ∀ k : Fin 14, win t k = true →
      win (Site.cm c).ord k = true ∧ win (Site.ce c).ord k = true ∧
        (k.val < 3 ∨ (c.val ≠ 2 ∧ c.val ≠ 6)) := by
  decide

theorem ceNext_v {c : Fin 12} {s0 : Site} {v : V} :
    (ceNext p L g ⟨s0, v⟩ c).v.qd = v.qd ∧ (∀ k, sAt (ceNext p L g ⟨s0, v⟩ c).v k = sAt v k) ∧
      (c.val ≠ 2 → c.val ≠ 6 → (ceNext p L g ⟨s0, v⟩ c).v.slot = v.slot) := by
  fin_cases c <;> simp only [ceNext, enterLoop, loopEnd_eq, passStart] <;> (try split_ifs) <;>
    exact ⟨by first | rfl | trivial, fun k => by fin_cases k <;> first | rfl | trivial,
      fun h1 h2 => by first | rfl | trivial | (simp at h1; done) | (simp at h2; done)⟩

/-- The words across the successor of commit `c`, from its election or its commit. -/
theorem wq_ceNext {c : Fin 12} {s0 s : Site} {v : V} {r r' : Nat} (h : WordQ L s v r)
    (hs : s = .ce c ∨ s = .cm c) :
    WordQ L (ceNext p L g ⟨s0, v⟩ c).site (ceNext p L g ⟨s0, v⟩ c).v r' := by
  obtain ⟨hq, hsA, hsl⟩ := ceNext_v (p := p) (L := L) (g := g) (c := c) (s0 := s0) (v := v)
  obtain ⟨t1, t2, t3⟩ := ce_tab c _ ceNext_ord
  have he : s.early = false := by rcases hs with rfl | rfl <;> rfl
  refine ⟨fun _ i => ?_, fun k hk => ?_⟩
  · rw [hq, h.qd he i]
    rcases hs with rfl | rfl
    · rw [t2]
    · rw [t1]
  · obtain ⟨w1, w2, w3⟩ := t3 k hk
    rw [hsA, h.sh k (by rcases hs with rfl | rfl <;> assumption)]
    rcases w3 with hk3 | ⟨c2, c6⟩
    · exact (shSrc_low k hk3).symm
    · exact (shSrc_congr (hsl c2 c6) k).symm

/-- The step obligation of the words at site `s`. -/
@[expose] def StepW (p : Params) (L : Launch) (g : Nat) (s : Site) : Prop :=
  ∀ (v : V) (r : Nat) (pc : Nat) (k : Kind) (d' : D), WordQ L s v r →
    RecvAt ⟨s, v⟩ ⟨pc, k⟩ → Ev p L g ⟨s, v⟩ ⟨pc, k⟩ → (∀ f, k ≠ .ub f) →
    succ p L g ⟨s, v⟩ ⟨pc, k⟩ = some (some d') → WordQ L d'.site d'.v r

set_option hygiene false in
macro "w_scan" : tactic => `(tactic| (
  intro v r pc kd d' h hR hev hub hn
  all_goals simp only [Ev] at hev
  all_goals shape_destructR hev
  all_goals simp only [succ, word32, scAt, afterTotal, loopHead, scanExit, passStart,
    reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hn
  all_goals repeat' split at hn
  all_goals first | (cases hn; done) | wq_quiet))

theorem wstep_bcast : StepW p L g .bcast := by
  intro v r pc kd d' h hR hev hub hn
  simp only [Ev] at hev
  obtain ⟨recv, ok, rfl⟩ := hev
  have hx := hR _ _ _ _ _ _ rfl (.inl rfl)
  subst hx
  simp only [succ, word32, Option.some.injEq] at hn
  subst hn
  by_cases hc : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = true <;>
    simp only [passStart, hc, Bool.false_eq_true, ↓reduceIte, scAt] <;>
    exact ⟨fun _ i => by simp [qdOfR, stepped, Site.ord, scanLate, qxR],
      fun k hk => by revert hk; fin_cases k <;> simp [win, winHi, Site.ord, scanLate]⟩

theorem sAt_setS (v : V) (x : BitVec 64) (k j : Fin 14) :
    sAt (setS v x k) j = if j = k then x else sAt v j := by
  fin_cases k <;> fin_cases j <;> rfl

theorem wstep_sh (k : Fin 14) : StepW p L g (.sh k) := by
  intro v r pc kd d' h hR hev hub hn
  simp only [Ev] at hev
  obtain ⟨recv, ok, rfl⟩ := hev
  have hx := hR _ _ _ _ _ _ rfl (.inr ⟨k, rfl⟩)
  subst hx
  simp only [succ, word32, Option.some.injEq] at hn
  subst hn
  have hst : stepped (shNext k).ord = stepped (Site.sh k).ord := by fin_cases k <;> decide
  have hw : ∀ j, win (shNext k).ord j = true → j = k ∨ win (Site.sh k).ord j = true := by
    fin_cases k <;> decide
  refine ⟨fun _ i => ?_, fun j hj => ?_⟩
  · have hq : (setS v (shSrc L v k) k).qd = v.qd := by fin_cases k <;> rfl
    simp only [hq, hst]; exact h.qd rfl i
  · have hsl : (setS v (shSrc L v k) k).slot = v.slot := by fin_cases k <;> rfl
    show sAt (setS v (shSrc L v k) k) j = shSrc L (setS v (shSrc L v k) k) j
    rw [shSrc_congr hsl]
    rcases hw j hj with rfl | hj'
    · rw [sAt_setS]; simp
    · have hjk : j ≠ k := by rintro rfl; revert hj'; fin_cases j <;> decide
      rw [← h.sh j hj', sAt_setS]; simp [hjk]

theorem wstep_eq (b : Fin 4) : StepW p L g (.eq b) := by
  intro v r pc kd d' h hR hev hub hn
  simp only [Ev] at hev
  shape_destructR hev
  all_goals simp only [succ, reduceCtorEq, Option.some.injEq] at hn
  all_goals first | (cases hn; done) | skip
  subst hn
  have key : ∀ s' : Site, (s' = .qk b 0 ∨ s' = qkDone b) →
      qmove (Site.eq b).ord (Site.eq b).ord s'.ord = true ∧
        stepped s'.ord = (b.val % 2 == 0) ∧ stepped (Site.eq b).ord = (b.val % 2 == 1) := by
    intro s' hs'
    rcases hs' with rfl | rfl <;> fin_cases b <;> decide
  have hx : ∀ k : Fin 14, (Site.sh k).ord ≠ (Site.eq b).ord := by
    intro k; fin_cases b <;> fin_cases k <;> decide
  have fin : ∀ s' : Site, (s' = .qk b 0 ∨ s' = qkDone b) →
      WordQ L s' { v with qd := fun i => qstep (v.qd i) (qkOff b) } r := by
    intro s' hs'
    have h3 := key s' hs'
    refine ⟨fun _ i => ?_, fun k hk => ?_⟩
    · simp only [h3.2.1]
      rw [h.qd rfl i, h3.2.2]
      fin_cases b <;> simp [qdOfR, qkOff, qd_back]
    · rw [win_qmove h3.1 (ord_le100 _) (ord_le100 _) hx k] at hk
      exact h.sh k hk
  dsimp only
  split
  · exact fin _ (.inl rfl)
  · exact fin _ (.inr rfl)

theorem wstep_ce (c : Fin 12) : StepW p L g (.ce c) := by
  intro v r pc kd d' h hR hev hub hn
  simp only [Ev] at hev
  shape_destructR hev
  all_goals simp only [succ, reduceCtorEq, Option.some.injEq] at hn
  all_goals first | (cases hn; done) | skip
  subst hn
  split
  · have hm : qmove (Site.ce c).ord (Site.ce c).ord (Site.cm c).ord = true := by
      fin_cases c <;> decide
    exact wq_moveQ h hm (by fin_cases c <;> decide) (by fin_cases c <;> decide) (fun _ => rfl)
      (fun _ => rfl) rfl (fun _ => rfl)
  · exact wq_ceNext h (.inl rfl)

theorem wstep_cm (c : Fin 12) : StepW p L g (.cm c) := by
  intro v r pc kd d' h hR hev hub hn
  simp only [succ, Option.some.injEq] at hn
  subst hn
  exact wq_ceNext h (.inr rfl)

theorem wstep_tiles (l : Bool) : StepW p L g (.tiles l) := by
  intro v r pc kd d' h hR hev hub hn
  cases l <;> simp only [Ev] at hev <;> shape_destructR hev <;>
    simp only [succ, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at hn <;> split at hn
  all_goals first | (cases hn; done) | skip
  · simp only [afterTiles, Option.map] at hn
    split_ifs at hn <;> simp at hn <;> subst hn <;>
      exact wq_moveQ h (by simp only [Site.ord]; decide) nx1000.1 nx1000.2 (fun _ => rfl)
        (fun k => by fin_cases k <;> rfl) rfl (fun k => shSrc_congr rfl k)
  · wq_quiet

theorem wstep_exit (l : Bool) : StepW p L g (.exit l) := by
  intro v r pc kd d' h hR hev hub hn
  simp [succ] at hn

theorem wstep_qk (b : Fin 4) (j : Fin 8) : StepW p L g (.qk b j) := by
  intro v r pc kd d' h hR hev hub hn
  fin_cases b <;> simp only [succ] at hn <;> split at hn
  all_goals wq_quiet

theorem wstep_pv (b : Fin 4) (j : Fin 8) : StepW p L g (.pv b j) := by
  intro v r pc kd d' h hR hev hub hn
  fin_cases b <;> fin_cases j <;> simp only [succ, Fin.isValue, Fin.reduceFinMk] at hn
  all_goals wq_quiet

set_option hygiene false in
/-- A successful poll or an election: a move passing its own place. -/
macro "wq_own" : tactic => `(tactic| (
  dsimp only
  exact wq_self h (by decide) (by decide) (by decide) (fun _ => rfl)))

theorem wstep_wt (k : Fin 10) : StepW p L g (.wt k) := by
  intro v r pc kd d' h hR hev hub hn
  fin_cases k <;> simp only [Ev] at hev <;> shape_destructR hev <;>
    simp only [succ, reduceCtorEq] at hn
  all_goals first | (cases hn; done) | skip
  all_goals split at hn <;> simp only [Option.some.injEq] at hn <;> subst hn
  all_goals first | exact h | wq_own

theorem wstep_mw (b : Fin 4) (ld : Bool) : StepW p L g (.mw b ld) := by
  intro v r pc kd d' h hR hev hub hn
  fin_cases b <;> cases ld <;> simp only [Ev] at hev <;> shape_destructR hev <;>
    simp only [succ, reduceCtorEq] at hn
  all_goals first | (cases hn; done) | skip
  all_goals split at hn <;> simp only [Option.some.injEq] at hn <;> subst hn
  all_goals first | exact h | wq_own

theorem wstep_ep (b : Fin 4) : StepW p L g (.ep b) := by
  intro v r pc kd d' h hR hev hub hn
  fin_cases b <;> simp only [Ev] at hev <;> shape_destructR hev <;>
    simp only [succ, reduceCtorEq] at hn
  all_goals first | (cases hn; done) | skip
  all_goals simp only [Option.some.injEq] at hn
  all_goals subst hn
  all_goals split
  all_goals wq_own

/-- **The words are kept by every step** whose broadcasts deliver their operands. -/
theorem word_step {d d' : D} {e : Event} {r : Nat} (h : WordQ L d.site d.v r) (hR : RecvAt d e)
    (hev : Ev p L g d e) (hub : ∀ f, e.kind ≠ .ub f) (hn : succ p L g d e = some (some d')) :
    WordQ L d'.site d'.v r := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, k⟩ := e
  have hS : StepW p L g s := by
    cases s with
    | bar1 => w_scan
    | ldAlloc => w_scan
    | bcast => exact wstep_bcast
    | word sk => cases sk <;> w_scan
    | down sk => cases sk <;> w_scan
    | up sk j => cases sk <;> fin_cases j <;> w_scan
    | total sk => cases sk <;> w_scan
    | vote l => cases l <;> w_scan
    | pre l => cases l <;> w_scan
    | tiles l => exact wstep_tiles l
    | q0 => w_scan
    | q1 => w_scan
    | uk => w_scan
    | wt k => exact wstep_wt k
    | sh k => exact wstep_sh k
    | eq b => exact wstep_eq b
    | qk b j => exact wstep_qk b j
    | ep b => exact wstep_ep b
    | pv b j => exact wstep_pv b j
    | mw b ld => exact wstep_mw b ld
    | ce c => exact wstep_ce c
    | cm c => exact wstep_cm c
    | relinq l => cases l <;> w_scan
    | bar2 l => cases l <;> w_scan
    | dealloc l => cases l <;> w_scan
    | exit l => exact wstep_exit l
  exact hS v r pc k d' h hR hev hub hn

/-! ### The invariant and its step -/

/-- **The reference invariant of the MMA warp** at a state `d` with ledger `n`. -/
@[expose] def Ref (p : Params) (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) : Prop :=
  ∃ r w, RQ p L g d.site d.v n r w ∧ WordQ L d.site d.v r

/-- The invariant at the machine's first state. -/
theorem ref_init : Ref p L g ⟨.bar1, {}⟩ (fun _ => 0) := by
  refine ⟨0, false, ⟨⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun o => ?_, fun o => ?_, ?_, ?_, ?_⟩, fun h => absurd h
    (by decide), fun h => absurd h (by decide), ?_⟩, ⟨fun h => absurd h (by decide),
    fun k hk => absurd hk (by revert k; decide)⟩⟩
  all_goals simp [acqAt, electAll, shAt, ringAcq, ringCount, pq, Site.ord] <;> omega

/-- **Every step keeps the invariant**: a step of the machine on an event of the state's shape
that is not undefined behaviour, whose election returns what `ExpectElect` asks and whose
broadcast delivers its operand (`RecvAt`). -/
theorem ref_step (hp : Pre p L m) {d d' : D} {n : Cnt → Nat} {e : Event} (hJ : Ref p L g d n)
    (hE : ExpectElect L g n e) (hR : RecvAt d e) (hev : Ev p L g d e) (hub : ∀ f, e.kind ≠ .ub f)
    (hn : succ p L g d e = some (some d')) : Ref p L g d' (SiteMachine.bump (cls L g) n e) := by
  obtain ⟨r, w, hQ, hW⟩ := hJ
  obtain ⟨r', w', hQ'⟩ := rc_step hp ⟨r, w, hQ⟩ hE hev hub hn
  exact ⟨r', w', hQ', (word_step hW hR hev hub hn).any⟩

/-! ### Reading the invariant -/

/-- The rounds done, from the ledger: the successful polls of stage 0's P-full object. -/
@[expose] def rnd (L : Launch) (g q : Nat) (n : Cnt → Nat) : Nat :=
  n (.acquire (bl L g 96)) - (if 21 < q ∧ q < 60 then 1 else 0) - (if 65 < q then 1 else 0)

theorem rnd_eq {q : Nat} {v : V} {n : Cnt → Nat} {r : Nat} {w : Bool}
    (hQ : RefQ p L g q v n r w) : r = rnd L g q n := by
  have h := hQ.acq 96
  have hpre := hQ.pre
  have ha : acqAt q r 96 = pq 21 q r + pq 65 q r := by simp [acqAt]
  simp only [rnd, h, ha, pq]
  split_ifs <;> omega


theorem shl_iw0 : shl (iw 0) 15 = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp [shl, iw, i32, r32, truncBits]

theorem s0_eq (hp : Pre p L m) :
    ori (andi (shru (BitVec.ofNat 64 (L.sharedBase + 68608)) 4) 16320) 65536 =
      slotDesc L (iw 0) 65536 := by
  have := sb_lt hp
  have ha : BitVec.ofNat 64 (L.sharedBase + 68608) =
      addi (add32 (sbW L) (shl (iw 0) 15)) 68608 := by
    rw [shl_iw0]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_addi_c _ _ 68608 (by decide)]
    simp only [add32, r32, sbW, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
    have h0 : (0 : BitVec 64).toNat = 0 := rfl
    simp only [h0]
    omega
  have key : ∀ y y' : BitVec 64, y = y' →
      ori (andi (shru y 4) 16320) 65536 = ori (andi (shru y' 4) 16320) 65536 := by
    rintro _ _ rfl; rfl
  exact key _ _ ha

theorem qk_words (hp : Pre p L m) {d : D} {n : Cnt → Nat} {b : Fin 4} {j : Fin 8}
    (hJ : Ref p L g d n) (hs : d.site = .qk b j) :
    ∃ r w, RQ p L g d.site d.v n r w ∧
      qkAcc d.v b = iw (128 * (b.val % 2)) ∧
      qkStart d.v b = slotDesc L (iw (2 * (if b.val < 2 then 0 else r + 1) % 3)) 65536 ∧
      ∀ i, d.v.qd i = qdOfR L (b.val % 2) i := by
  obtain ⟨r, w, hQ, hW⟩ := hJ
  obtain ⟨s, v⟩ := d
  dsimp only at hs hQ hW ⊢
  subst hs
  have ho : (Site.qk b j).ord = [6, 12, 32, 45].getD b.val 0 := rfl
  have hb4 := b.isLt
  have hw : ∀ k, (b.val < 2 → k = 0) → (¬ b.val < 2 → k = 6) → win (Site.qk b j).ord k = true := by
    intro k h1 h2; rw [ho]; fin_cases b
    all_goals first | (rw [h1 (by decide)]; decide) | (rw [h2 (by decide)]; decide)
  refine ⟨r, w, hQ, ?_, ?_, fun i => ?_⟩
  · have e1 : qkAcc v b = sAt v (if b.val % 2 = 0 then 1 else 2) := by
      unfold qkAcc; split <;> rfl
    rw [e1, hW.sh _ (by rw [ho]; fin_cases b <;> decide)]
    fin_cases b <;> rfl
  · by_cases hb : b.val < 2
    · have e1 : qkStart v b = sAt v 0 := by unfold qkStart; simp [hb, sAt]
      rw [e1, hW.sh _ (hw 0 (fun _ => rfl) (fun h => absurd hb h)),
        ite_eq_left_of_eq_true _ _ (eq_true hb)]
      exact s0_eq hp
    · have e1 : qkStart v b = sAt v 6 := by unfold qkStart; simp [hb, sAt]
      have hR := slot1_eq (hQ.1.regs (by
        rw [ho]; fin_cases b <;> first | decide | exact absurd (by decide) hb))
      rw [e1, hW.sh _ (hw 6 (fun h => absurd h hb) (fun _ => rfl)),
        ite_eq_right_of_eq_false _ _ (eq_false hb)]
      simp only [shSrc, hR.1]
      congr 2
      try omega
  · rw [hW.qd rfl i, ho]
    fin_cases b <;> rfl

theorem pv_place {s : Site} {b : Fin 4}
    (hs : s = .ep b ∨ (∃ j, s = .pv b j) ∨ ∃ ld, s = .mw b ld) :
    [25, 38, 69, 76].getD b.val 0 ≤ s.ord ∧ s.ord ≤ [28, 41, 72, 79].getD b.val 0 := by
  rcases hs with rfl | ⟨j, rfl⟩ | ⟨ld, rfl⟩ <;> fin_cases b <;> simp [Site.ord] <;>
    split_ifs <;> omega

theorem pv_words {d : D} {n : Cnt → Nat} {b : Fin 4} (hJ : Ref p L g d n)
    (hs : d.site = .ep b ∨ (∃ j, d.site = .pv b j) ∨ ∃ ld, d.site = .mw b ld) :
    ∃ r w, RQ p L g d.site d.v n r w ∧
      pvAcc d.v b = iw (256 + 128 * (b.val % 2)) ∧ pvA d.v b = iw (128 * (b.val % 2) + 64) ∧
      pvB d.v b = slotDesc L (iw ((2 * r + 1) % 3)) 67108864 ∧
      d.v.accum = iw (if r = 0 then 0 else 1) := by
  obtain ⟨r, w, hQ, hW⟩ := hJ
  obtain ⟨s, v⟩ := d
  dsimp only at hs hQ hW ⊢
  have hq := pv_place hs
  have hR := hQ.1.regs (by fin_cases b <;> simp at hq <;> omega)
  have hwin : ∀ k : Fin 14, (Site.sh k).ord < [25, 38, 69, 76].getD b.val 0 →
      [28, 41, 72, 79].getD b.val 0 < winHi k → win s.ord k = true := by
    intro k h1 h2; simp only [win, decide_eq_true_eq]; omega
  refine ⟨r, w, hQ, ?_, ?_, ?_, hR.2.2.2⟩
  · have e : pvAcc v b = sAt v ([5, 8, 11, 13].getD b.val 0) := by fin_cases b <;> rfl
    rw [e, hW.sh _ (hwin _ (by fin_cases b <;> decide) (by fin_cases b <;> decide))]
    fin_cases b <;> rfl
  · have e : pvA v b = sAt v ([3, 7, 9, 12].getD b.val 0) := by fin_cases b <;> rfl
    rw [e, hW.sh _ (hwin _ (by fin_cases b <;> decide) (by fin_cases b <;> decide))]
    fin_cases b <;> rfl
  · have e : pvB v b = sAt v ([4, 4, 10, 10].getD b.val 0) := by
      fin_cases b <;> simp [pvB, sAt]
    rw [e, hW.sh _ (hwin _ (by fin_cases b <;> decide) (by fin_cases b <;> decide))]
    fin_cases b <;> simp [shSrc, hR.1]

theorem toNat_iw {x : Nat} (hx : x < 2 ^ 31) : (truncBits 32 (iw x)).toNat = x := by
  simp only [iw, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- A poll's event: the poll of its location with its parity. -/
theorem ev_poll {d : D} {e : Event} (hs : isPoll d.site = true) (hev : Ev p L g d e) :
    (∃ ok, e.kind = .wait (pollLoc L g d) (pollPar L d) ok true .cta) ∨ ∃ f, e.kind = .ub f := by
  obtain ⟨s, v⟩ := d
  cases s <;> simp [isPoll] at hs <;> simpa [Ev, pollLoc, pollPar] using hev

theorem acq_ring {q r x : Nat} (hx : x < 3) :
    acqAt q r (32 + 8 * x) = ringCount (ringAcq q r) x := by
  have h0 : 32 + 8 * x ≠ 0 := by omega
  have h8 : 32 + 8 * x ≠ 8 := by omega
  have h96 : 32 + 8 * x ≠ 96 := by omega
  have h104 : 32 + 8 * x ≠ 104 := by omega
  have h112 : 32 + 8 * x ≠ 112 := by omega
  have h120 : 32 + 8 * x ≠ 120 := by omega
  have hr : 32 ≤ 32 + 8 * x ∧ 32 + 8 * x < 56 ∧ (32 + 8 * x) % 8 = 0 := by omega
  have hx' : (32 + 8 * x - 32) / 8 = x := by omega
  simp only [acqAt, h0, h8, h96, h104, h112, h120, hr, hx', ↓reduceIte, and_self]
  omega

theorem acq0 {q r : Nat} : acqAt q r 0 = pq 1 q r := by simp [acqAt]
theorem acq8 {q r : Nat} : acqAt q r 8 = pq 9 q r := by simp [acqAt]
theorem acq96 {q r : Nat} : acqAt q r 96 = pq 21 q r + pq 65 q r := by simp [acqAt]
theorem acq104 {q r : Nat} : acqAt q r 104 = pq 35 q r + pq 73 q r := by simp [acqAt]
theorem acq112 {q r : Nat} : acqAt q r 112 = pq 27 q r + pq 71 q r := by simp [acqAt]
theorem acq120 {q r : Nat} : acqAt q r 120 = pq 40 q r + pq 78 q r := by simp [acqAt]
theorem acq32 {q r : Nat} : acqAt q r 32 = ringCount (ringAcq q r) 0 := by
  simpa using acq_ring (q := q) (r := r) (x := 0) (by decide)

/-- The location and parity of each poll. -/
theorem poll_wt (hp : Pre p L m) {v : V} {n : Cnt → Nat} {r : Nat} {w : Bool} (k : Fin 10)
    (hQ : RQ p L g (.wt k) v n r w) :
    pollLoc L g ⟨.wt k, v⟩ = bl L g (pollO r (.wt k)) ∧
      pollPar L ⟨.wt k, v⟩ = acqAt (Site.wt k).ord r (pollO r (.wt k)) % 2 := by
  have h0 : (truncBits 32 (i32 0)).toNat = 0 := rfl
  fin_cases k
  · obtain rfl := hQ.1.pre (by decide)
    refine ⟨smLoc_sbW hp 0 (by decide) (by decide), ?_⟩
    show (truncBits 32 (i32 0)).toNat % 2 = acqAt 1 0 0 % 2
    rw [h0, acq0]; simp [pq]
  · obtain rfl := hQ.1.pre (by decide)
    refine ⟨smLoc_addi hp 32 (by decide) (by decide), ?_⟩
    show (truncBits 32 (i32 0)).toNat % 2 = acqAt 2 0 32 % 2
    rw [h0, acq32]; simp [ringAcq, ringCount, pq]
  · obtain rfl := hQ.1.pre (by decide)
    refine ⟨smLoc_addi hp 8 (by decide) (by decide), ?_⟩
    show (truncBits 32 (i32 0)).toNat % 2 = acqAt 9 0 8 % 2
    rw [h0, acq8]; simp [pq]
  · have hR := hQ.1.regs (by decide)
    refine ⟨?_, ?_⟩
    · show smLoc L g (addi (slotAddr L v.slot) 32) 0 = bl L g (32 + 8 * ((2 * r + 1) % 3))
      rw [hR.1]; exact smLoc_slot hp (by omega)
    · show (truncBits 32 v.kvp).toNat % 2 = acqAt 20 r (32 + 8 * ((2 * r + 1) % 3)) % 2
      rw [hR.2.1, toNat_iw (by omega), acq_ring (by omega)]
      simp only [ringAcq, ringCount, pq]; split_ifs <;> omega
  · have hR := hQ.1.regs (by decide)
    refine ⟨smLoc_addi hp 96 (by decide) (by decide), ?_⟩
    show (truncBits 32 v.pp).toNat % 2 = acqAt 21 r 96 % 2
    rw [hR.2.2.1, toNat_iw (by omega), acq96]; simp only [pq]; split_ifs <;> omega
  · have hR := hQ.1.regs (by decide)
    have h1 := slot1_eq hR
    refine ⟨?_, ?_⟩
    · show smLoc L g (addi (slotAddr L (slot1 v)) 32) 0 = bl L g (32 + 8 * ((2 * r + 2) % 3))
      rw [h1.1]; exact smLoc_slot hp (by omega)
    · show (truncBits 32 (kvp1 v)).toNat % 2 = acqAt 29 r (32 + 8 * ((2 * r + 2) % 3)) % 2
      rw [h1.2, toNat_iw (by omega), acq_ring (by omega)]
      simp only [ringAcq, ringCount, pq]; split_ifs <;> omega
  · have hR := hQ.1.regs (by decide)
    refine ⟨smLoc_addi hp 104 (by decide) (by decide), ?_⟩
    show (truncBits 32 v.pp).toNat % 2 = acqAt 35 r 104 % 2
    rw [hR.2.2.1, toNat_iw (by omega), acq104]; simp only [pq]; split_ifs <;> omega
  · have hR := hQ.1.regs (by decide)
    refine ⟨?_, ?_⟩
    · show smLoc L g (addi (slotAddr L v.slot) 32) 0 = bl L g (32 + 8 * ((2 * r + 1) % 3))
      rw [hR.1]; exact smLoc_slot hp (by omega)
    · show (truncBits 32 v.kvp).toNat % 2 = acqAt 64 r (32 + 8 * ((2 * r + 1) % 3)) % 2
      rw [hR.2.1, toNat_iw (by omega), acq_ring (by omega)]
      simp only [ringAcq, ringCount, pq]; split_ifs <;> omega
  · have hR := hQ.1.regs (by decide)
    refine ⟨smLoc_addi hp 96 (by decide) (by decide), ?_⟩
    show (truncBits 32 v.pp).toNat % 2 = acqAt 65 r 96 % 2
    rw [hR.2.2.1, toNat_iw (by omega), acq96]; simp only [pq]; split_ifs <;> omega
  · have hR := hQ.1.regs (by decide)
    refine ⟨smLoc_addi hp 104 (by decide) (by decide), ?_⟩
    show (truncBits 32 v.pp).toNat % 2 = acqAt 73 r 104 % 2
    rw [hR.2.2.1, toNat_iw (by omega), acq104]; simp only [pq]; split_ifs <;> omega

theorem poll_mw (hp : Pre p L m) {v : V} {n : Cnt → Nat} {r : Nat} {w : Bool} (b : Fin 4)
    (ld : Bool) (hQ : RQ p L g (.mw b ld) v n r w) :
    pollLoc L g ⟨.mw b ld, v⟩ = bl L g (pollO r (.mw b ld)) ∧
      pollPar L ⟨.mw b ld, v⟩ = acqAt (Site.mw b ld).ord r (pollO r (.mw b ld)) % 2 := by
  have hR := hQ.1.regs (by fin_cases b <;> simp [Site.ord])
  refine ⟨mw_loc hp b, ?_⟩
  show (truncBits 32 v.pp).toNat % 2 = _
  rw [hR.2.2.1, toNat_iw (by omega)]
  fin_cases b
  · show _ = acqAt 27 r 112 % 2
    rw [acq112]; simp only [pq]; split_ifs <;> omega
  · show _ = acqAt 40 r 120 % 2
    rw [acq120]; simp only [pq]; split_ifs <;> omega
  · show _ = acqAt 71 r 112 % 2
    rw [acq112]; simp only [pq]; split_ifs <;> omega
  · show _ = acqAt 78 r 120 % 2
    rw [acq120]; simp only [pq]; split_ifs <;> omega

/-- **A poll's object and parity**: the object at offset `pollO r s` of the lane's CTA, and the
parity of the lane's earlier successful polls of it. -/
theorem poll_at (hp : Pre p L m) {d : D} {n : Cnt → Nat} (hJ : Ref p L g d n)
    (hs : isPoll d.site = true) :
    ∃ r w, RQ p L g d.site d.v n r w ∧ pollLoc L g d = bl L g (pollO r d.site) ∧
      pollPar L d = n (.acquire (bl L g (pollO r d.site))) % 2 := by
  obtain ⟨r, w, hQ, -⟩ := hJ
  obtain ⟨s, v⟩ := d
  refine ⟨r, w, hQ, ?_⟩
  rw [hQ.1.acq]
  cases s <;> simp [isPoll] at hs
  case wt k => exact poll_wt hp k hQ
  case mw b ld => exact poll_mw hp b ld hQ

theorem cm_reg (c : Fin 12) :
    c.val = 4 ∨ c.val = 6 ∨ c.val = 9 → 20 ≤ (Site.cm c).ord ∧ (Site.cm c).ord < 100 := by
  revert c; decide

/-- **A commit's object**: on the lane that wins the elections, the object at offset `cmO r c`. -/
theorem cm_at (hp : Pre p L m) {d : D} {n : Cnt → Nat} {c : Fin 12} (hJ : Ref p L g d n)
    (hs : d.site = .cm c) :
    ∃ r w, RQ p L g d.site d.v n r w ∧ w = true ∧
      smLoc L g (cmOp L d.v c).1 (cmOp L d.v c).2 = bl L g (cmO r c) := by
  obtain ⟨r, w, hQ, -⟩ := hJ
  obtain ⟨s, v⟩ := d
  dsimp only at hs hQ ⊢
  subst hs
  have hc : (Site.cm c).ord ∈ cmQ := by fin_cases c <;> decide
  have hreg := cm_reg c
  exact ⟨r, w, hQ, hQ.2.1 hc, cm_loc hp c (fun h => hQ.1.regs (hreg h))⟩

/-- At a site only the winning lane reaches, the lane has won an election. -/
theorem won_pos {d : D} {n : Cnt → Nat} (hJ : Ref p L g d n)
    (hs : mmSite d.site = true ∨ d.site.ord ∈ cmQ) : 0 < n .won := by
  obtain ⟨r, w, hQ, -⟩ := hJ
  obtain ⟨s, v⟩ := d
  dsimp only at hs hQ ⊢
  have hw : w = true := by
    rcases hs with h | h
    · exact hQ.2.2.1 h
    · exact hQ.2.1 h
  have h5 : 5 < s.ord := by
    rcases hs with h | h
    · cases s with
      | qk b j => fin_cases b <;> simp [Site.ord]
      | pv b j => fin_cases b <;> simp [Site.ord] <;> split_ifs <;> omega
      | mw b ld => fin_cases b <;> simp [Site.ord]
      | _ => simp [mmSite] at h
    · simp [cmQ] at h; omega
  rw [hQ.1.won, hw]
  have e5 : pq 5 s.ord r = 1 := by simp only [pq]; split_ifs <;> omega
  have e6 : pq 5 s.ord r ≤ electAll s.ord r := by unfold electAll; omega
  simp only [↓reduceIte]
  omega

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceMma
