-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Proof.Ref.Thread_Sound
public import Kernels.FlashKdaFwd.Proof.Ref.Compute_Interface
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Kernels.FlashKdaFwd.Proof.Ref.Compute_Trace
import Kernels.FlashKdaFwd.Proof.Ref.TransitionEquationsV5
public import Kernels.FlashKdaFwd.Proof.Schedule.Defs
public import Kernels.FlashKdaFwd.Proof.Ref.Kinds_Fires
public import Kernels.FlashKdaFwd.Proof.Values.Contract
public import Kernels.FlashKdaFwd.Proof.Protocol.UnionClass
import Kernels.FlashKdaFwd.Proof.Ref.ParamBridge
public import Kernels.FlashKdaFwd.Proof.Contracts

open PTX.Kernels.FlashKdaFwd.Protocol (AccessOf AsyncOf)
open PTX.V5 (okPoll arrivesOn arrivals okPoll_wait arrivesOn_arrive)

/-! # Compute phase trace consequences -/

section

public section

/-! # The Compute phase: from sites to positions, and the control side of "not dead"

What the exports of the phase share, beyond the phase theorem (`Trace.lean: inv_at`, `traces`)
and the closed forms of the events (`Events.lean`, `Access.lean`):

* **From a site to its position.** `SK.ofSite s` is the kind (`SK`) of a site of the tile
  loop; `SK.at_iff` says `k.At s ↔ SK.ofSite s = some k`; `pos_unique`: two positions below 268
  with the same kind of site are the same position, so the site of a state of the invariant
  determines its position in the tile (`skTab.idxOf`: `pos_idx`).
* **The exit site.** No position of the invariant is at `bar_7` (`RefAt.ne_bar7`); a followed
  state at `bar_7` after the entry has the exit condition at an earlier or the same position
  (`out_of_bar7`).
* **The successor is a state at the seven control positions** (`ok_control`): from the
  invariant and the event actually fired at the entry, a poll, the named barrier, the fence or
  an arrival, `Thread.next` is `some (some _)`: no breakpoint, no address out of range, and
  `mapa` succeeds. At the 262 other positions the successor function is one of the forms of
  `StepLib.lean` (`mxNext`, `rdNext`, `stNext`, `wrNext`, with `ldRow`, `stRecv`, `across`),
  whose only outcomes other than a state are data conditions: bytes that are unknown or do not
  form values, and the conditions of the floating-point runs.
* **The operation of a matrix event** (`matrix_op`): a `.matrix op own recv` event fired by the
  instruction `.matrix i` has `op = i.op`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g t : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {tt : TState} {ins : Instr} {e : Event} {o : Option TState}

/-! ### From a site to its position -/

/-- The kind of a site of the tile loop (none for the sites of other kinds). -/
@[expose]
def SK.ofSite : Site → Option SK
  | .mbarWait j => some (.wait j)
  | .matrixLoad j => some (.ld j)
  | .matrixLoadMx j _ => some (.ldMx j)
  | .warpMma j => some (.mma j)
  | .matrixMove j => some (.mv j)
  | .matrixStore j => some (.st j)
  | .matrixStoreWr j _ => some (.stWr j)
  | .load j => some (.load j)
  | .bar j => some (.bar j)
  | .fenceProxy j => some (.fence j)
  | .mbarArrive j => some (.arrive j)
  | _ => none

theorem SK.at_iff {k : SK} {s : Site} : k.At s ↔ SK.ofSite s = some k := by
  constructor
  · intro h
    cases k <;> simp only [SK.At] at h <;> first
      | (subst h; rfl)
      | (obtain ⟨row, rfl⟩ := h; rfl)
  · intro h
    cases s <;> simp only [SK.ofSite, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      first
        | rfl
        | exact ⟨_, rfl⟩

/-- The positions of a tile have pairwise different kinds of sites. -/
theorem pos_idx : ∀ n < 268, skTab.idxOf (skOf n) = n := by decide +kernel

/-- **The kind of the site determines the position.** -/
theorem pos_unique {n m : Nat} (hn : n < 268) (hm : m < 268) (h : skOf n = skOf m) : n = m := by
  rw [← pos_idx n hn, ← pos_idx m hm, h]

/-- The position of a state of the invariant whose site is of kind `k`. -/
theorem pos_of_site {k : SK} {n : Nat} {s : Site} (hn : n < 268) (hat : (skOf n).At s)
    (hk : SK.ofSite s = some k) : n = skTab.idxOf k := by
  have h := SK.at_iff.mp hat
  rw [hk] at h
  rw [← pos_idx n hn, Option.some.inj h]

/-! ### The exit site -/

/-- No position of the invariant is at `bar_7`. -/
theorem RefAt.ne_bar7 {pos : Pos} {s : D} (h : RefAt P L g pos s) : s.site ≠ .bar 7 := by
  intro hs
  cases pos with
  | entry =>
    have h5 : s.site = .bar 5 := h.site
    rw [hs] at h5
    exact absurd (Site.bar.inj h5) (by decide)
  | tile t n =>
    have hn : n < 268 := h.facts.pos
    have hat : (skOf n).At s.site := h.site
    rw [hs] at hat
    have hi := pos_of_site hn hat (k := .bar 7) rfl
    have hbad : skTab.idxOf (SK.bar 7) = 268 := by decide +kernel
    omega

/-- **A followed state at `bar_7`** of a thread that was at the entry at `k0`: the exit
condition held at a followed state between the entry and it. -/
theorem out_of_bar7 (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {k0 k : Nat} {s0 s : D} (h0 : At (code L) X g k0 s0)
    (hin : In P L X g k0 s0) (hk0 : k0 ≤ k) (hk : k ≤ (X.tr g).length)
    (hs : At (code L) X g k s) (h7 : s.site = .bar 7) :
    ∃ j s1, k0 ≤ j ∧ j ≤ k ∧ At (code L) X g j s1 ∧ Out P L X g k0 j s1 := by
  rcases inv_at hpre hX hg h0 hin hk0 hk hs with ⟨pos, hR, -⟩ | h
  · exact absurd h7 hR.ne_bar7
  · exact h

/-! ### The successor is a state at the control positions -/

/-- The control positions: the entry, the two polls, the named barrier, the fence and the two
arrivals. -/
@[expose]
def Pos.control : Pos → Prop
  | .entry => True
  | .tile _ n => n ≤ 1 ∨ 264 ≤ n

/-- **No dead control transition**: at a control position the successor of the event actually
fired is a state. -/
theorem ok_control (hpre : Pre P L mem0) (hg : g < L.threads) {pos : Pos} {s : D}
    (h : RefAt P L g pos s) (hctl : pos.control) (hat : (code L g).AtD s tt)
    (hc : kernel.code[s.site.pc]? = some ins)
    (hf : Fires s.site.pc (eventTmpl Assumptions.all L g tt ins.op) e o) :
    ∃ s', Thread.next L g s e = some (some s') := by
  obtain ⟨site, w, p, x⟩ := s
  cases pos with
  | entry =>
    obtain rfl : site = .bar 5 := h.site
    exact ⟨_, next_bar_5 _ _ _ _⟩
  | tile t n =>
    have hn : n < 268 := h.facts.pos
    have hctl' : n ≤ 1 ∨ 264 ≤ n := hctl
    obtain rfl | rfl | rfl | rfl | rfl | rfl :
        n = 0 ∨ n = 1 ∨ n = 264 ∨ n = 265 ∨ n = 266 ∨ n = 267 := by omega
    · obtain rfl : site = .mbarWait 7 := h.site
      obtain ⟨ok, rfl⟩ := ev_pollE hpre h.facts hat hc hf
      exact ⟨after_mbarWait_7 L g ⟨.mbarWait 7, w, p, x⟩ ok, next_mbarWait_7 _ _ _ _⟩
    · obtain rfl : site = .mbarWait 8 := h.site
      obtain ⟨ok, rfl⟩ := ev_pollF hpre h.facts hat hc hf
      exact ⟨after_mbarWait_8 L g ⟨.mbarWait 8, w, p, x⟩ ok, next_mbarWait_8 _ _ _ _⟩
    · obtain rfl : site = .bar 6 := h.site
      exact ⟨_, next_bar_6 _ _ _ _⟩
    · obtain rfl : site = .fenceProxy 2 := h.site
      exact ⟨_, next_fenceProxy_2 _ _ _ _⟩
    · obtain rfl : site = .mbarArrive 4 := h.site
      obtain ⟨d', hd, -, -⟩ := tl_arriveF (s := .mbarArrive 4) hpre hg h.facts
      exact ⟨d', by rw [next_mbarArrive_4, hd]⟩
    · obtain rfl : site = .mbarArrive 5 := h.site
      exact ⟨_, next_mbarArrive_5 _ _ _ _⟩

/-! ### The operation of a matrix event -/

/-- **A matrix event has the operation of its instruction.** -/
theorem matrix_op {i : MatrixInstr} {pc : Nat} {op : MatrixOp} {own recv : List (Option Byte)}
    (hf : Fires pc (matrixTmpl L g tt i) e o) (hk : e.kind = .matrix op own recv) :
    op = i.op := by
  unfold matrixTmpl at hf
  split at hf
  · split at hf
    · rename_i m hrule hop
      unfold matrixMoveTmpl at hf
      dsimp only at hf
      rw [hop]
      repeat' split at hf
      all_goals first
        | (obtain ⟨recv', rfl, -⟩ := hf; cases hk; rfl)
        | (obtain ⟨bs, -, rfl, -⟩ := hf; cases hk)
        | (obtain ⟨rfl, -⟩ := hf; cases hk)
    · rename_i d a hrule hop hd hs
      rw [hop]
      split at hf
      · obtain ⟨rfl, -⟩ := hf
        cases hk
      · obtain ⟨recv', rfl, -⟩ := hf
        cases hk
        rfl
    · rename_i s hrule hop
      rw [hop]
      split at hf
      · obtain ⟨rfl, -⟩ := hf
        cases hk
      · obtain ⟨recv', rfl, -⟩ := hf
        cases hk
        rfl
    · obtain ⟨rfl, -⟩ := hf
      cases hk
  · obtain ⟨rfl, -⟩ := hf
    cases hk

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute

end
end

section

public section

/-! # The Compute phase: static facts about the sites of the 268 positions of a tile

Helper of `ExportsProgress.lean` (the Compute share of the progress contract
`Proof/Schedule/Defs.lean: RefProgress`). The contract speaks of a state of the thread
machine through its *site* (the event instruction the state is at): the instruction index
`Site.pc`, the sub-step `Site.sub` (1 at the second event of an `ldmatrix` or a `stmatrix`), the
kind `Site.kind` and the class `siteCls` (poll, warp collective, matrix event, free). The
invariant of the Compute phase (`Inv.lean`) speaks of the *position* `n < 268` of the state in
the straight line of the 268 events of a tile, whose site is of the kind `skOf n` (table
`skTab`). This file reads the first off the second, by evaluated checks over the 268 positions:

* `SK.site k`: one site of each kind `k` (the second event of an `ldmatrix` or a `stmatrix`
  carries the bytes of the first event; the instruction, the sub-step and the kind do not depend
  on them: `SK.at_site`). `pcOf n`, `kindOf n`: the instruction index and the kind of the site
  of position `n`.
* `pc_tab`: the instructions of the positions are 2144 to 2928 (inside the compute loop, 2106 to
  2944), and those after the named barrier (instruction 2913) are the positions from 265 on.
* `mxPcs`: the instruction indices of the 182 warp matrix instructions, a literal list;
  `mxPcs_eq`: it is the list of `Top.matrixSites` (the consumer's table). `matBefore_at`: the
  consumer's count `matBefore` of a site of position `n` is the invariant's `matOf n`.
* `mx_tab`: a position whose event is a matrix event is at least 3, has fewer than 182 matrix
  events of its tile before it, is at the instruction of that ordinal in `mxPcs`, and neither it
  nor the position before it is a `bar.sync`.
* `wait_tab`, `bar_tab`, `kind_tab`: the polls are the positions 0 and 1; the one `bar.sync` is
  position 264; no position is a shuffle, an election, the exit or a bulk-group wait.
* `posOf s`: the position read off a site (`posOf_eq`); `matrixSites_op`, `mxPcs_site`: an
  entry of `Top.matrixSites` is a warp matrix instruction of the code with its operation.
* `matrix_tmpl`: the event template of a warp matrix instruction at the sub-step of its matrix
  event is undefined behaviour or a matrix event with the instruction's operation.
* `unblocking_of_fired`: an event fired at a site that is no `bar.sync` and no bulk-group wait
  never blocks its thread (`V5.Progress.Unblocking`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute
open PTX PTX.Proof PTX.PCC PTX.V5.Progress
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX.Kernels.FlashKdaFwd.Proof.Progress (siteCls kindCls siteCls_kind matBefore
  matBefore_eq op_of_matrix_kind)

noncomputable section

/-! ### One site of each kind -/

/-- A site of kind `k`: the one whose carried bytes (at the second event of an `ldmatrix` or a
`stmatrix`) are the empty list. -/
@[expose]
def SK.site : SK → Site
  | .wait j => .mbarWait j
  | .ld j => .matrixLoad j
  | .ldMx j => .matrixLoadMx j []
  | .mma j => .warpMma j
  | .mv j => .matrixMove j
  | .st j => .matrixStore j
  | .stWr j => .matrixStoreWr j []
  | .load j => .load j
  | .bar j => .bar j
  | .fence j => .fenceProxy j
  | .arrive j => .mbarArrive j

/-- The instruction, the sub-step and the kind of a site of kind `k` are those of `k.site`. -/
theorem SK.at_site {k : SK} {s : Site} (h : k.At s) :
    s.pc = k.site.pc ∧ s.sub = k.site.sub ∧ s.kind = k.site.kind := by
  cases k <;> simp only [SK.At] at h <;> first
    | (subst h; exact ⟨rfl, rfl, rfl⟩)
    | (obtain ⟨row, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩)

/-- The instruction index of position `n` of a tile. -/
@[expose]
def pcOf (n : Nat) : Nat := (skOf n).site.pc

/-- The kind of the site of position `n` of a tile. -/
@[expose]
def kindOf (n : Nat) : SiteKind := (skOf n).site.kind

/-- The instruction of the site of a position. -/
theorem pc_at {n : Nat} {s : Site} (h : (skOf n).At s) : s.pc = pcOf n := (SK.at_site h).1

/-- The kind of the site of a position. -/
theorem kind_at {n : Nat} {s : Site} (h : (skOf n).At s) : s.kind = kindOf n :=
  (SK.at_site h).2.2

/-- The class of the site of a position, by its kind. -/
theorem cls_at {n : Nat} {s : Site} (h : (skOf n).At s) : siteCls s = kindCls (kindOf n) := by
  rw [siteCls_kind, kind_at h]

/-! ### The instructions of the positions -/

/-- **The instructions of the positions**: from 2144 (the first poll) to 2928 (the second
arrival), and after the named barrier (instruction 2913) exactly from position 265 on. -/
theorem pc_tab : ∀ n < 268, 2144 ≤ pcOf n ∧ pcOf n ≤ 2928 ∧ (2913 < pcOf n ↔ 265 ≤ n) := by
  decide +kernel

/-- The instruction indices of the 182 warp matrix instructions of the tile loop (44
`ldmatrix`, 104 `mma.sync`, 16 `movmatrix`, 18 `stmatrix`), in program order. -/
@[expose]
def mxPcs : List Nat :=
  [2194, 2196, 2197, 2198, 2200, 2201, 2202, 2203, 2205, 2207, 2208, 2209, 2210, 2211, 2212, 2213,
   2214, 2215, 2216, 2217, 2219, 2221, 2222, 2223, 2224, 2225, 2226, 2227, 2228, 2229, 2230, 2231,
   2233, 2235, 2236, 2237, 2238, 2239, 2240, 2241, 2242, 2243, 2244, 2245, 2247, 2249, 2250, 2251,
   2252, 2253, 2254, 2255, 2256, 2257, 2258, 2259, 2261, 2263, 2264, 2265, 2266, 2267, 2268, 2269,
   2270, 2271, 2272, 2273, 2275, 2277, 2278, 2279, 2280, 2281, 2282, 2283, 2284, 2285, 2286, 2287,
   2289, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303, 2304, 2305,
   2309, 2311, 2313, 2375, 2376, 2377, 2378, 2379, 2380, 2441, 2442, 2443, 2444, 2445, 2446, 2460,
   2461, 2462, 2463, 2464, 2465, 2466, 2479, 2480, 2481, 2482, 2483, 2484, 2503, 2505, 2510, 2515,
   2516, 2517, 2518, 2520, 2543, 2564, 2565, 2566, 2567, 2568, 2570, 2593, 2614, 2615, 2616, 2617,
   2618, 2620, 2643, 2664, 2665, 2666, 2667, 2668, 2670, 2693, 2714, 2715, 2716, 2717, 2718, 2720,
   2743, 2764, 2765, 2766, 2767, 2768, 2770, 2793, 2814, 2815, 2816, 2817, 2818, 2820, 2843, 2864,
   2865, 2866, 2867, 2868, 2889, 2910]

/-- `mxPcs` is the list of the instruction indices of the consumer's table of the warp matrix
instructions (one evaluated scan of the code). -/
theorem mxPcs_eq : Top.matrixSites.map (·.1) = mxPcs := by decide +kernel

/-- **The matrix events of the tile before a position**, counted as the consumer counts them
(the matrix instructions below the position's instruction, and its own at the row write of a
`stmatrix`), are the invariant's `matOf`. -/
theorem mat_tab : ∀ n < 268, (mxPcs.filter (· < pcOf n)).length +
    (if kindOf n = .matrixStoreWr then 1 else 0) = matOf n := by
  decide +kernel

/-- **The consumer's count `matBefore` of the site of a position is `matOf`.** -/
theorem matBefore_at {n : Nat} {s : Site} (hn : n < 268) (h : (skOf n).At s) :
    matBefore s = matOf n := by
  have hp := pc_tab n hn
  rw [matBefore_eq (by rw [pc_at h]; omega), pc_at h, kind_at h, ← mat_tab n hn, ← mxPcs_eq,
    List.filter_map, List.length_map]
  rfl

/-- **The positions of the matrix events**: at least 3; fewer than 182 matrix events of the tile
before them; at the instruction of that ordinal among the warp matrix instructions; and neither
the position nor the one before it is a `bar.sync`. -/
theorem mx_tab : ∀ n < 268, kindCls (kindOf n) = .matrix →
    3 ≤ n ∧ matOf n < 182 ∧ mxPcs[matOf n]? = some (pcOf n) ∧ kindOf n ≠ .bar ∧
      kindOf (n - 1) ≠ .bar := by
  decide +kernel

/-- The polls of a tile are its positions 0 and 1. -/
theorem wait_tab : ∀ n < 268, kindOf n = .mbarWait → n ≤ 1 := by decide +kernel

/-- The one `bar.sync` of a tile is its position 264. -/
theorem bar_tab : ∀ n < 268, kindOf n = .bar → n = 264 := by decide +kernel

/-- No position of a tile is a shuffle or an election, the exit or a bulk-group wait. -/
theorem kind_tab : ∀ n < 268,
    kindCls (kindOf n) ≠ .coll ∧ kindOf n ≠ .exit ∧ kindOf n ≠ .bulkWait := by
  decide +kernel

/-! ### The position, read off the site -/

/-- The position in the tile of a site of the tile loop: the index of its kind in the table
`skTab` (0 for a site of another kind). -/
@[expose]
def posOf (s : Site) : Nat :=
  match SK.ofSite s with
  | some k => skTab.idxOf k
  | none => 0

/-- **The position read off the site of a state at position `n` is `n`.** -/
theorem posOf_eq {n : Nat} {s : Site} (hn : n < 268) (h : (skOf n).At s) : posOf s = n := by
  have h' := SK.at_iff.mp h
  simp only [posOf, h']
  exact pos_idx n hn

/-! ### The consumer's table of the warp matrix instructions -/

/-- **An entry of `Top.matrixSites` is a warp matrix instruction of the code, with its
operation.** -/
theorem matrixSites_op {j pc : Nat} {op : MatrixOp} (h : Top.matrixSites[j]? = some (pc, op)) :
    ∃ ins i, kernel.code[pc]? = some ins ∧ ins.op = .matrix i ∧ i.op = op := by
  have hm := List.mem_of_getElem? h
  unfold Top.matrixSites at hm
  obtain ⟨⟨ins, pc'⟩, hz, hf⟩ := List.mem_filterMap.mp hm
  have hc := List.mem_zipIdx_iff_getElem?.mp hz
  dsimp only at hf
  split at hf
  · rename_i m hop
    cases hf
    exact ⟨ins, m, hc, hop, rfl⟩
  · cases hf

/-- The instruction at an index of `mxPcs` is the warp matrix instruction of the same ordinal
in `Top.matrixSites`. -/
theorem mxPcs_site {j pc : Nat} (h : mxPcs[j]? = some pc) :
    ∃ op, Top.matrixSites[j]? = some (pc, op) := by
  rw [← mxPcs_eq, List.getElem?_map] at h
  cases hj : Top.matrixSites[j]? with
  | none => rw [hj] at h; cases h
  | some e =>
    rw [hj] at h
    obtain ⟨pc', op⟩ := e
    cases h
    exact ⟨op, rfl⟩

/-! ### The template of a matrix event -/

variable {L : Launch} {g : Nat} {t : TState}

/-- **The template of a warp matrix instruction at the sub-step of its matrix event** (the
first event of a `stmatrix`, the second of an `ldmatrix`, the one event of an `mma` or a
`movmatrix`) is undefined behaviour or a matrix event with the instruction's operation. -/
theorem matrix_tmpl {i : MatrixInstr} {κ : SiteKind}
    (hκ : Ref.opKind t.sub (.matrix i) = some κ) (hm : kindCls κ = .matrix) :
    (∃ f, matrixTmpl L g t i = .ub f) ∨ ∃ own k, matrixTmpl L g t i = .matrix i.op own k := by
  unfold matrixTmpl
  split
  · split
    · -- a matrix load or store
      rename_i m hrule hop
      simp only [Ref.opKind, hop] at hκ
      rw [hop]
      unfold matrixMoveTmpl
      dsimp only
      split
      · -- `stmatrix`
        rename_i hst
        simp only [hst, ↓reduceIte, Option.some.injEq] at hκ
        split
        · split
          · exact .inl ⟨_, rfl⟩
          · exact .inr ⟨_, _, rfl⟩
        · rename_i hs
          simp only [hs, ↓reduceIte] at hκ
          subst hκ
          cases hm
      · -- `ldmatrix`
        rename_i hst
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at hκ
        split at hκ
        · rename_i h32
          simp only [Option.some.injEq] at hκ
          split
          · rename_i hs
            simp only [hs.2, ↓reduceIte] at hκ
            subst hκ
            cases hm
          · exact .inr ⟨_, _, rfl⟩
        · cases hκ
    · -- `movmatrix`
      rename_i d a hrule hop hd hs
      rw [hop]
      split
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, _, rfl⟩
    · -- `mma`
      rename_i s hrule hop
      rw [hop]
      split
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, _, rfl⟩
    · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩

/-! ### Events that never block -/

/-- **An event fired at a site that is no `bar.sync` and no bulk-group wait never blocks its
thread**: by the table `firedAt` of the kinds of events of each kind of site, it is no barrier
arrival and no bulk-group wait, and the program has no other blocking kind of event. -/
theorem unblocking_of_fired {k : Kind} {κ : SiteKind} (h : firedAt k κ = true)
    (hb : κ ≠ .bar) (hw : κ ≠ .bulkWait) : Unblocking k := by
  cases k <;> first
    | trivial
    | (cases κ <;> first | exact absurd rfl hb | exact absurd rfl hw | cases h)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute

end
end

section

public section

/-! # The memory accesses of the Compute phase as one statement over the positions

`Access.lean` has one lemma per position of a tile with a memory access (`acc_<n>`: the row read
of an `ldmatrix`, the row write of an `stmatrix`, a scalar load; 80 positions). The exports of
the phase need them as one statement about "the event at position `n`". This file is that case
analysis and nothing else:

* `addrOf n`: the entry of the phase's table `addrTab` for position `n`: the register that holds
  the address of the access, the constant the instruction adds and the size in bytes (size 0:
  the position has no memory access);
* `accOf P L g t n`: the footprint of the access at position `n` of tile `t` of thread `g`: the
  bytes of the thread's own block (`g / L.block`) from the closed form of the register plus the
  constant;
* `isWr k`: the kind of site `k` (`SK`, `Forms.lean`) is the row write of an `stmatrix`;
* `acc_at`: at a position with an access, the event is a read of `accOf P L g t n` (and the
  position is no row write) or the write of `accOf P L g t n` with the bytes `row.reduceOption`
  of the row the site carries (and the position is a row write). It is never undefined
  behaviour;
* `st_row`: when the successor of the matrix event of an `stmatrix` is a state, that state is at
  the instruction's second site (`matrixStoreWr j row`) and the row it carries is 16 known
  bytes. This is why the write event of an `stmatrix` carries 16 bytes.

A *position* is the index (0 to 267) of an event in the straight line of the 268 events of one
tile (`Inv.lean`). Everything here is in the namespace `Compute.Proto`, the namespace of the
phase's exports for the protocol contracts (`ExportsProtocol.lean`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute.Proto
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g t : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {tt : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- The address register, the added constant and the size in bytes of the memory access of
position `n` (size 0: no memory access at the position). -/
@[expose]
def addrOf (n : Nat) : Nat × Nat × Nat := addrTab.getD n (0, 0, 0)

/-- The footprint of the memory access at position `n` of tile `t` of thread `g`: in the shared
memory of the thread's own block, at the closed form of the address register plus the
instruction's constant. -/
@[expose]
def accOf (P : Params) (L : Launch) (g t n : Nat) : Acc :=
  { loc := ⟨.shared, g / L.block, regVal P g t (addrOf n).1 + (addrOf n).2.1⟩,
    size := (addrOf n).2.2 }

/-- The kind of site is the row write of an `stmatrix` (the second event of the instruction). -/
@[expose]
def isWr : SK → Bool
  | .stWr _ => true
  | _ => false

/-- The positions of a tile with a memory access. -/
@[expose]
def accPos : List Nat :=
  [2, 4, 6, 8, 14, 16, 18, 24, 30, 32, 34, 40, 46, 48, 50, 56, 62, 64, 66, 72, 78, 80, 82, 88, 94,
   96, 98, 104, 110, 112, 114, 120, 130, 132, 134, 136, 137, 150, 165, 167, 168, 170, 171, 176,
   178, 179, 181, 183, 188, 190, 191, 193, 195, 200, 202, 203, 205, 207, 212, 214, 215, 217, 219,
   224, 226, 227, 229, 231, 236, 238, 239, 241, 243, 248, 250, 251, 253, 255, 261, 263]

theorem acc_pos : ∀ n < 268, (addrOf n).2.2 ≠ 0 → n ∈ accPos := by decide +kernel

/-- **The event at a position with a memory access**: a read of the position's footprint, or
(at the row write of an `stmatrix`) the write of the bytes of the site's row to it. -/
theorem acc_at (hpre : Pre P L mem0) {n : Nat} {site : Site} (h : Tile P L g t n w p x)
    (hs : (skOf n).At site) (hat : (code L g).AtD ⟨site, w, p, x⟩ tt)
    (hc : kernel.code[site.pc]? = some ins)
    (hf : Fires site.pc (eventTmpl Assumptions.all L g tt ins.op) e o)
    (ha : (addrOf n).2.2 ≠ 0) :
    (∃ bs, e.kind = .rd (accOf P L g t n) bs ∧ isWr (skOf n) = false) ∨
      ∃ j row, site = .matrixStoreWr j row ∧
        e.kind = .wr (accOf P L g t n) row.reduceOption ∧ isWr (skOf n) = true := by
  have hmem := acc_pos n h.pos ha
  simp only [accPos, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl : site = .matrixLoad 0 := hs
    obtain ⟨bs, rfl⟩ := acc_2 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 1 := hs
    obtain ⟨bs, rfl⟩ := acc_4 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 2 := hs
    obtain ⟨bs, rfl⟩ := acc_6 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 3 := hs
    obtain ⟨bs, rfl⟩ := acc_8 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 4 := hs
    obtain ⟨bs, rfl⟩ := acc_14 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 5 := hs
    obtain ⟨bs, rfl⟩ := acc_16 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 6 := hs
    obtain ⟨bs, rfl⟩ := acc_18 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 7 := hs
    obtain ⟨bs, rfl⟩ := acc_24 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 8 := hs
    obtain ⟨bs, rfl⟩ := acc_30 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 9 := hs
    obtain ⟨bs, rfl⟩ := acc_32 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 10 := hs
    obtain ⟨bs, rfl⟩ := acc_34 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 11 := hs
    obtain ⟨bs, rfl⟩ := acc_40 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 12 := hs
    obtain ⟨bs, rfl⟩ := acc_46 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 13 := hs
    obtain ⟨bs, rfl⟩ := acc_48 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 14 := hs
    obtain ⟨bs, rfl⟩ := acc_50 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 15 := hs
    obtain ⟨bs, rfl⟩ := acc_56 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 16 := hs
    obtain ⟨bs, rfl⟩ := acc_62 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 17 := hs
    obtain ⟨bs, rfl⟩ := acc_64 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 18 := hs
    obtain ⟨bs, rfl⟩ := acc_66 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 19 := hs
    obtain ⟨bs, rfl⟩ := acc_72 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 20 := hs
    obtain ⟨bs, rfl⟩ := acc_78 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 21 := hs
    obtain ⟨bs, rfl⟩ := acc_80 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 22 := hs
    obtain ⟨bs, rfl⟩ := acc_82 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 23 := hs
    obtain ⟨bs, rfl⟩ := acc_88 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 24 := hs
    obtain ⟨bs, rfl⟩ := acc_94 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 25 := hs
    obtain ⟨bs, rfl⟩ := acc_96 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 26 := hs
    obtain ⟨bs, rfl⟩ := acc_98 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 27 := hs
    obtain ⟨bs, rfl⟩ := acc_104 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 28 := hs
    obtain ⟨bs, rfl⟩ := acc_110 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 29 := hs
    obtain ⟨bs, rfl⟩ := acc_112 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 30 := hs
    obtain ⟨bs, rfl⟩ := acc_114 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 31 := hs
    obtain ⟨bs, rfl⟩ := acc_120 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 32 := hs
    obtain ⟨bs, rfl⟩ := acc_130 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 33 := hs
    obtain ⟨bs, rfl⟩ := acc_132 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 34 := hs
    obtain ⟨bs, rfl⟩ := acc_134 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 159 := hs
    obtain ⟨bs, rfl⟩ := acc_136 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 160 := hs
    obtain ⟨bs, rfl⟩ := acc_137 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 35 := hs
    obtain ⟨bs, rfl⟩ := acc_150 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 0 row := hs
    obtain rfl := acc_165 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 1 row := hs
    obtain rfl := acc_167 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 36 := hs
    obtain ⟨bs, rfl⟩ := acc_168 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 161 := hs
    obtain ⟨bs, rfl⟩ := acc_170 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 162 := hs
    obtain ⟨bs, rfl⟩ := acc_171 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 37 := hs
    obtain ⟨bs, rfl⟩ := acc_176 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 163 := hs
    obtain ⟨bs, rfl⟩ := acc_178 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 164 := hs
    obtain ⟨bs, rfl⟩ := acc_179 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 2 row := hs
    obtain rfl := acc_181 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 3 row := hs
    obtain rfl := acc_183 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 38 := hs
    obtain ⟨bs, rfl⟩ := acc_188 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 165 := hs
    obtain ⟨bs, rfl⟩ := acc_190 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 166 := hs
    obtain ⟨bs, rfl⟩ := acc_191 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 4 row := hs
    obtain rfl := acc_193 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 5 row := hs
    obtain rfl := acc_195 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 39 := hs
    obtain ⟨bs, rfl⟩ := acc_200 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 167 := hs
    obtain ⟨bs, rfl⟩ := acc_202 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 168 := hs
    obtain ⟨bs, rfl⟩ := acc_203 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 6 row := hs
    obtain rfl := acc_205 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 7 row := hs
    obtain rfl := acc_207 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 40 := hs
    obtain ⟨bs, rfl⟩ := acc_212 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 169 := hs
    obtain ⟨bs, rfl⟩ := acc_214 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 170 := hs
    obtain ⟨bs, rfl⟩ := acc_215 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 8 row := hs
    obtain rfl := acc_217 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 9 row := hs
    obtain rfl := acc_219 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 41 := hs
    obtain ⟨bs, rfl⟩ := acc_224 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 171 := hs
    obtain ⟨bs, rfl⟩ := acc_226 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 172 := hs
    obtain ⟨bs, rfl⟩ := acc_227 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 10 row := hs
    obtain rfl := acc_229 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 11 row := hs
    obtain rfl := acc_231 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 42 := hs
    obtain ⟨bs, rfl⟩ := acc_236 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 173 := hs
    obtain ⟨bs, rfl⟩ := acc_238 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 174 := hs
    obtain ⟨bs, rfl⟩ := acc_239 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 12 row := hs
    obtain rfl := acc_241 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 13 row := hs
    obtain rfl := acc_243 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain rfl : site = .matrixLoad 43 := hs
    obtain ⟨bs, rfl⟩ := acc_248 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 175 := hs
    obtain ⟨bs, rfl⟩ := acc_250 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain rfl : site = .load 176 := hs
    obtain ⟨bs, rfl⟩ := acc_251 hpre h hat hc hf
    exact .inl ⟨bs, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 14 row := hs
    obtain rfl := acc_253 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 15 row := hs
    obtain rfl := acc_255 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 16 row := hs
    obtain rfl := acc_261 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩
  · obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr 17 row := hs
    obtain rfl := acc_263 hpre h hat hc hf
    exact .inr ⟨_, row, rfl, rfl, rfl⟩

/-- The positions of the matrix event of an `stmatrix` (its first event). -/
@[expose]
def stPos : List Nat :=
  [164, 166, 180, 182, 192, 194, 204, 206, 216, 218, 228, 230, 240, 242, 252, 254, 260, 262]

theorem st_pos : ∀ n < 268, isWr (skOf (n + 1)) = true → n ∈ stPos := by decide +kernel

/-- The state behind the matrix event of an `stmatrix`, when it is a state: at the second
site of the instruction, with the 16 bytes received, all known. -/
theorem stRecv_row {d d' : D} {recv : List (Option Byte)} {s : List (Option Byte) → Site}
    (h : stRecv d recv s = some (some d')) :
    d'.site = s recv ∧ recv.length = 16 ∧ recv.all Option.isSome = true := by
  unfold stRecv at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj (Option.some.inj h)
    exact ⟨rfl, hc.1, hc.2⟩
  · cases h

/-- **The row of an `stmatrix` write**: the successor of the matrix event of an `stmatrix`
(position `n`, the row write being position `n + 1`) is at the row-write site of the
instruction and carries 16 known bytes. -/
theorem st_row {n : Nat} {site : Site} {s' : D} (hn : n < 268)
    (hw : isWr (skOf (n + 1)) = true) (hs : (skOf n).At site)
    (hnext : Thread.next L g ⟨site, w, p, x⟩ e = some (some s')) :
    ∃ j row, s'.site = .matrixStoreWr j row ∧ row.length = 16 ∧
      row.all Option.isSome = true := by
  have hmem := st_pos n hn hw
  simp only [stPos, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · obtain rfl : site = .matrixStore 0 := hs
    rw [next_matrixStore_0] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 1 := hs
    rw [next_matrixStore_1] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 2 := hs
    rw [next_matrixStore_2] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 3 := hs
    rw [next_matrixStore_3] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 4 := hs
    rw [next_matrixStore_4] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 5 := hs
    rw [next_matrixStore_5] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 6 := hs
    rw [next_matrixStore_6] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 7 := hs
    rw [next_matrixStore_7] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 8 := hs
    rw [next_matrixStore_8] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 9 := hs
    rw [next_matrixStore_9] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 10 := hs
    rw [next_matrixStore_10] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 11 := hs
    rw [next_matrixStore_11] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 12 := hs
    rw [next_matrixStore_12] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 13 := hs
    rw [next_matrixStore_13] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 14 := hs
    rw [next_matrixStore_14] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 15 := hs
    rw [next_matrixStore_15] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 16 := hs
    rw [next_matrixStore_16] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩
  · obtain rfl : site = .matrixStore 17 := hs
    rw [next_matrixStore_17] at hnext
    obtain ⟨op, own, recv, -, hf⟩ := stNext_some hnext
    obtain ⟨h1, h2, h3⟩ := stRecv_row hf
    exact ⟨_, recv, h1, h2, h3⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute.Proto

end
end

section

public section

/-! # The Compute phase: the memory accesses by position, in the value layer's forms

Tools for `ExportsValues.lean` (the exports of the Compute phase to the value layer's contract
`Values.ComputeRef` and to the frame fields of `Top.DirectFacts`). The core of the phase
(`Access.lean`) has one lemma per accessing position of a tile (`acc_<n>`: the event is the read
or the write of a stated footprint). This file puts them in one statement and compares the
footprints with the address forms of the value layer.

**Words.** A *position* `n < 268` is an index in the straight line of the 268 events of one
tile of a compute thread (`Inv.lean`); `skOf n` is the kind of its site. A position is
*accessing* when its event reads or writes memory: the row read of an `ldmatrix` (44
positions), the row write of an `stmatrix` (18) and a scalar load (18); `accPos` lists the 80 of
them. The *window* of a block is its shared memory, which starts at the address
`S = P.sharedBase`. `tid g` is the index of thread `g` in its block (below 128 for a compute
thread).

* `kindOf`, `siteOf`: the kind (`SiteKind`, of `Ref/Kinds`) and one site (hence the
  instruction index) of the sites of a kind `SK` of the phase; `kind_of_at`, `pc_of_at`.
* `accPos`, `acc_of_kind`: the accessing positions are the positions whose site is a read or a
  write.
* `AccEv`, `access_at`: **the event at an accessing position**: at the instruction of the
  site, the read (or, at a row write, the write of the bytes carried by the site) of `sz` bytes
  at the address `regVal P g t r + c` in the window of the thread's own block, where
  `(r, c, sz)` is the position's entry of the core's table `addrTab`.
* `addr_frame`: that footprint lies in the first 95104 bytes of the window (the bfloat16 state
  copy, the three input stages and the two output stages).
* `Form`, `Form.val`: an address of the tile loop as the value layer writes it: `S + c +
  s * (t % 3) + o * (t % 2) + k * gate + bits`, where `t` is the tile, `t % 3` its input stage,
  `t % 2` its output stage, `gate` the position of the tile's first gate logit in its buffer
  (`gate P g`) and `bits` a sum of weights over the set bits of the thread index
  (`Values.bitsOff`). `regForms` gives the form of each of the 48 address registers and
  `regForms_ok` proves it against the core's closed forms (`regVal`); `posForm n` is the form
  and the size of the access at position `n`, and `posForm_val` its correctness.
* `ld_table`, `st_table`, `sc_table`: the forms of the positions are the entries of the value
  layer's generated tables `Values.Gen.loadForms` (the `j`-th `ldmatrix`), `storeForms` (the
  `j`-th `stmatrix`) and `scalarForms` (the scalar load at an instruction index). Both sides
  come from `Gen/Tables/matrix_table.json`; the kernel of Lean compares them here.

Abbreviations: `S = P.sharedBase`; `%rN` is register `306 + N` of the thread machine. The
declarations are in the namespace `Ref.Compute.Vals`, apart from those of the other export
files of the phase. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute.Vals
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g t : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {tt : TState} {ins : Instr} {e : Event} {o : Option TState}

/-! ### The kind and the instruction of a site of the phase -/

/-- The kind (`SiteKind`, the constructor of the site) of the sites of kind `k`. -/
@[expose]
def kindOf : SK → SiteKind
  | .wait _ => .mbarWait
  | .ld _ => .matrixLoad
  | .ldMx _ => .matrixLoadMx
  | .mma _ => .warpMma
  | .mv _ => .matrixMove
  | .st _ => .matrixStore
  | .stWr _ => .matrixStoreWr
  | .load _ => .load
  | .bar _ => .bar
  | .fence _ => .fenceProxy
  | .arrive _ => .mbarArrive

/-- One site of kind `k`: for the two kinds whose sites carry the bytes of the instruction's
first event, the site that carries none. All sites of a kind are at one instruction. -/
@[expose]
def siteOf : SK → Site
  | .wait j => .mbarWait j
  | .ld j => .matrixLoad j
  | .ldMx j => .matrixLoadMx j []
  | .mma j => .warpMma j
  | .mv j => .matrixMove j
  | .st j => .matrixStore j
  | .stWr j => .matrixStoreWr j []
  | .load j => .load j
  | .bar j => .bar j
  | .fence j => .fenceProxy j
  | .arrive j => .mbarArrive j

/-- A site of kind `k` has the kind `kindOf k`. -/
theorem kind_of_at {k : SK} {s : Site} (h : k.At s) : s.kind = kindOf k := by
  cases k <;> simp only [SK.At] at h <;> first
    | (subst h; rfl)
    | (obtain ⟨row, rfl⟩ := h; rfl)

/-- A site of kind `k` is at the instruction of `siteOf k`. -/
theorem pc_of_at {k : SK} {s : Site} (h : k.At s) : s.pc = (siteOf k).pc := by
  cases k <;> simp only [SK.At] at h <;> first
    | (subst h; rfl)
    | (obtain ⟨row, rfl⟩ := h; rfl)

/-! ### The accessing positions -/

/-- The 80 accessing positions of a tile: the row reads of the 44 `ldmatrix`, the row writes of
the 18 `stmatrix` and the 18 scalar loads. -/
@[expose]
def accPos : List Nat :=
  [2, 4, 6, 8, 14, 16, 18, 24, 30, 32, 34, 40, 46, 48, 50, 56, 62, 64, 66, 72, 78, 80, 82, 88, 94,
   96, 98, 104, 110, 112, 114, 120, 130, 132, 134, 136, 137, 150, 165, 167, 168, 170, 171, 176,
   178, 179, 181, 183, 188, 190, 191, 193, 195, 200, 202, 203, 205, 207, 212, 214, 215, 217, 219,
   224, 226, 227, 229, 231, 236, 238, 239, 241, 243, 248, 250, 251, 253, 255, 261, 263]

/-- The kinds of sites that fire a memory read, a memory write or a tensor copy. -/
@[expose]
def accKinds : List SiteKind :=
  [.load, .loadEl1, .loadEl2, .loadEl3, .matrixLoad, .store, .matrixStoreWr, .tensorCopy]

/-- The sites of the three kinds of accessing positions are in `accKinds`. -/
theorem ld_acc : SiteKind.matrixLoad ∈ accKinds := by decide
theorem stWr_acc : SiteKind.matrixStoreWr ∈ accKinds := by decide
theorem load_acc : SiteKind.load ∈ accKinds := by decide

/-- **A position whose site reads or writes memory is an accessing position.** -/
theorem acc_of_kind : ∀ n < 268, kindOf (skOf n) ∈ accKinds → n ∈ accPos := by decide +kernel

/-- An accessing position is a position of a tile. -/
theorem accPos_lt : ∀ n ∈ accPos, n < 268 := by decide +kernel

/-- **The event of an accessing position** `n` of tile `t`, at the site `site`: at the
instruction of the site, a read of the footprint that the position's entry `(r, c, sz)` of
`addrTab` names (`sz` bytes at `regVal P g t r + c` in the window of the thread's own block)
at a position that is no row write, or, at the second event of an `stmatrix`, the write of that
footprint with the bytes the site carries. -/
@[expose]
def AccEv (P : Params) (L : Launch) (g t n : Nat) (site : Site) (e : Event) : Prop :=
  ∃ r c sz, addrTab[n]? = some (r, c, sz) ∧ e.pc = site.pc ∧
    ((∃ bs, kindOf (skOf n) ≠ .matrixStoreWr ∧ e.kind =
        .rd { loc := ⟨.shared, g / L.block, regVal P g t r + c⟩, size := sz } bs) ∨
      ∃ j row, site = .matrixStoreWr j row ∧ e.kind =
        .wr { loc := ⟨.shared, g / L.block, regVal P g t r + c⟩, size := sz } row.reduceOption)

set_option hygiene false in
/-- An accessing position with a read, from its lemma of `Access.lean`. -/
local macro "acc_rd " lem:ident : tactic => `(tactic| (
  obtain rfl : site = _ := hs
  obtain ⟨bs, rfl⟩ := $lem hpre h hat hc hf
  exact ⟨_, _, _, rfl, rfl, .inl ⟨bs, by decide, rfl⟩⟩))

set_option hygiene false in
/-- An accessing position with a write, from its lemma of `Access.lean`. -/
local macro "acc_wr " lem:ident : tactic => `(tactic| (
  obtain ⟨row, rfl⟩ : ∃ row, site = .matrixStoreWr _ row := hs
  obtain rfl := $lem hpre h hat hc hf
  exact ⟨_, _, _, rfl, rfl, .inr ⟨_, row, rfl, rfl⟩⟩))

/-- **The event at an accessing position**, from the facts of the position, the concrete state
and the firing fact of the site's instruction: the 80 lemmas `acc_<n>` in one statement. -/
theorem access_at (hpre : Pre P L mem0) {n : Nat} {site : Site} (h : Tile P L g t n w p x)
    (hs : (skOf n).At site) (hat : (code L g).AtD ⟨site, w, p, x⟩ tt)
    (hc : kernel.code[site.pc]? = some ins)
    (hf : Fires site.pc (eventTmpl Assumptions.all L g tt ins.op) e o) (hn : n ∈ accPos) :
    AccEv P L g t n site e := by
  simp only [accPos, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · acc_rd acc_2
  · acc_rd acc_4
  · acc_rd acc_6
  · acc_rd acc_8
  · acc_rd acc_14
  · acc_rd acc_16
  · acc_rd acc_18
  · acc_rd acc_24
  · acc_rd acc_30
  · acc_rd acc_32
  · acc_rd acc_34
  · acc_rd acc_40
  · acc_rd acc_46
  · acc_rd acc_48
  · acc_rd acc_50
  · acc_rd acc_56
  · acc_rd acc_62
  · acc_rd acc_64
  · acc_rd acc_66
  · acc_rd acc_72
  · acc_rd acc_78
  · acc_rd acc_80
  · acc_rd acc_82
  · acc_rd acc_88
  · acc_rd acc_94
  · acc_rd acc_96
  · acc_rd acc_98
  · acc_rd acc_104
  · acc_rd acc_110
  · acc_rd acc_112
  · acc_rd acc_114
  · acc_rd acc_120
  · acc_rd acc_130
  · acc_rd acc_132
  · acc_rd acc_134
  · acc_rd acc_136
  · acc_rd acc_137
  · acc_rd acc_150
  · acc_wr acc_165
  · acc_wr acc_167
  · acc_rd acc_168
  · acc_rd acc_170
  · acc_rd acc_171
  · acc_rd acc_176
  · acc_rd acc_178
  · acc_rd acc_179
  · acc_wr acc_181
  · acc_wr acc_183
  · acc_rd acc_188
  · acc_rd acc_190
  · acc_rd acc_191
  · acc_wr acc_193
  · acc_wr acc_195
  · acc_rd acc_200
  · acc_rd acc_202
  · acc_rd acc_203
  · acc_wr acc_205
  · acc_wr acc_207
  · acc_rd acc_212
  · acc_rd acc_214
  · acc_rd acc_215
  · acc_wr acc_217
  · acc_wr acc_219
  · acc_rd acc_224
  · acc_rd acc_226
  · acc_rd acc_227
  · acc_wr acc_229
  · acc_wr acc_231
  · acc_rd acc_236
  · acc_rd acc_238
  · acc_rd acc_239
  · acc_wr acc_241
  · acc_wr acc_243
  · acc_rd acc_248
  · acc_rd acc_250
  · acc_rd acc_251
  · acc_wr acc_253
  · acc_wr acc_255
  · acc_wr acc_261
  · acc_wr acc_263

/-! ### The footprint lies in the data part of the window -/

/-- The class of the address of each accessing position: a row of 16 bytes at a register of
the bfloat16 state copy, of the input stage or of the output stage; a gate logit (2 bytes at
`%r1642` plus 36864 or 36880); a decay factor (4 bytes at `%r1708` plus a multiple of 4 from
49280 to 49760). -/
theorem addr_class : ∀ n ∈ accPos,
    ((addrTab.getD n (0, 0, 0)).2.1 = 0 ∧ (addrTab.getD n (0, 0, 0)).2.2 = 16 ∧
      ((addrTab.getD n (0, 0, 0)).1 ∈ accRegs ∨ (addrTab.getD n (0, 0, 0)).1 ∈ inRegs ∨
        (addrTab.getD n (0, 0, 0)).1 ∈ outRegs)) ∨
    ((addrTab.getD n (0, 0, 0)).1 = 1948 ∧
      ((addrTab.getD n (0, 0, 0)).2.1 = 36864 ∨ (addrTab.getD n (0, 0, 0)).2.1 = 36880) ∧
      (addrTab.getD n (0, 0, 0)).2.2 = 2) ∨
    ((addrTab.getD n (0, 0, 0)).1 = 2014 ∧ 49280 ≤ (addrTab.getD n (0, 0, 0)).2.1 ∧
      (addrTab.getD n (0, 0, 0)).2.1 ≤ 49760 ∧ (addrTab.getD n (0, 0, 0)).2.1 % 4 = 0 ∧
      (addrTab.getD n (0, 0, 0)).2.2 = 4) := by
  decide +kernel

/-- **The footprint of an accessing position lies in the first 95104 bytes of the window** of
the block: the bfloat16 state copy (bytes 0 to 32767), the three input stages (32768 to 86911)
and the two output stages (86912 to 95103). The eleven mbarriers are at 98304 and above. -/
theorem addr_frame (hpre : Pre P L mem0) (hc : tid g < 128) {n r c sz : Nat} (hn : n ∈ accPos)
    (ha : addrTab[n]? = some (r, c, sz)) :
    P.sharedBase ≤ regVal P g t r + c ∧ regVal P g t r + c + sz ≤ P.sharedBase + 95104 := by
  have h := addr_class n hn
  have hd : addrTab.getD n (0, 0, 0) = (r, c, sz) := by
    rw [List.getD_eq_getElem?_getD, ha]
    rfl
  simp only [hd] at h
  have b3 : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have b2 : t % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases h with ⟨rfl, rfl, hr | hr | hr⟩ | ⟨rfl, hcc, rfl⟩ | ⟨rfl, h1, h2, h3, rfl⟩
  · have := acc_addr hpre hc (t := t) hr
    omega
  · have := in_addr hpre hc (t := t) hr
    omega
  · have := out_addr hpre hc (t := t) hr
    omega
  · have := gate_addr hpre hc (t := t) hcc
    omega
  · have := decay_addr hpre hc (t := t) h1 h2 h3
    omega

/-! ### The addresses in the value layer's form -/

/-- **The form of a shared address of the tile loop**: the address is
`S + c + s * (t % 3) + o * (t % 2) + k * gate + bits`, with `t` the tile, `gate` the position
of the tile's first gate logit in its buffer, and `bits` the sum of the weights `ws` over the
set bits of the thread's index in its block. -/
structure Form where
  /-- The constant offset from the start of the window. -/
  c : Nat
  /-- The coefficient of the input stage `t % 3` (18048, the size of an input stage, or 0). -/
  s : Nat
  /-- The coefficient of the output stage `t % 2` (4096, the size of an output stage, or 0). -/
  o : Nat
  /-- The coefficient of the gate position (2 for the gate logits, else 0). -/
  k : Nat
  /-- The weights of the seven bits of the thread index. -/
  ws : List Nat
@[expose] section
deriving instance DecidableEq for Form
end

/-- The address of a form, for tile `t` of thread `g`. -/
@[expose]
def Form.val (f : Form) (P : Params) (g t : Nat) : Nat :=
  P.sharedBase +
    (f.c + f.s * (t % 3) + f.o * (t % 2) + f.k * gate P g + Values.bitsOff f.ws (tid g))

/-- The weights of the lane's row in a 512-byte piece of an input array: `16 * lane`. -/
@[expose]
def wLane : List Nat := [16, 32, 64, 128, 256, 0, 0]
/-- The weights of the lane's row in the warp's part of `v` and of the output stage. -/
@[expose]
def wWarp : List Nat := [16, 32, 64, 128, 256, 1024, 2048]
/-- The weights of the lane's first row of the bfloat16 state copy. -/
@[expose]
def wAcc : List Nat := [16, 32, 64, 2048, 128, 512, 1024]
/-- The weights of the lane's row of a piece of `k_restored` (read transposed). -/
@[expose]
def wKr : List Nat := [16, 32, 64, 256, 128, 0, 0]
/-- The weights of the lane's pair of gate logits. -/
@[expose]
def wGate : List Nat := [0, 0, 2, 4, 8, 0, 0]
/-- The weights of the lane's entry of the FP32 decay factors. -/
@[expose]
def wDecay : List Nat := [0, 0, 4, 8, 16, 0, 0]

/-! The sum of each list of weights over the bits of a thread index below 128, in the form of
the core's offsets (`laneOff`, `warpOff`, `accOff`, `krOff`, `gateOff`, `gtOff`). -/

theorem bits_lane : ∀ x < 128, Values.bitsOff wLane x = 16 * (x % 32) := by decide +kernel
theorem bits_warp : ∀ x < 128, Values.bitsOff wWarp x = 1024 * (x / 32) + 16 * (x % 32) := by
  decide +kernel
theorem bits_acc : ∀ x < 128, Values.bitsOff wAcc x =
    512 * (x / 32) + 16 * (x % 8) + 128 * (x / 16 % 2) + 2048 * (x / 8 % 2) := by
  decide +kernel
theorem bits_kr : ∀ x < 128, Values.bitsOff wKr x =
    16 * (x % 8) + 256 * (x / 8 % 2) + 128 * (x / 16 % 2) := by
  decide +kernel
theorem bits_gate : ∀ x < 128, Values.bitsOff wGate x = 2 * (x / 4 % 8) := by decide +kernel
theorem bits_decay : ∀ x < 128, Values.bitsOff wDecay x = 4 * (x / 4 % 8) := by decide +kernel

/-- **The form of each address register of the tile loop** (48 registers: the sixteen rows of
the bfloat16 state copy, the 28 rows of the input stage, the two rows of the output stage, the
base of the gate logits `%r1642` and the base of the decay factors `%r1708`). -/
@[expose]
def regForms : List (Nat × Form) :=
  [(1160, ⟨0, 0, 0, 0, wAcc⟩), (1916, ⟨28928, 0, 0, 0, wAcc⟩), (1887, ⟨24832, 0, 0, 0, wAcc⟩),
   (1857, ⟨20736, 0, 0, 0, wAcc⟩), (1827, ⟨16640, 0, 0, 0, wAcc⟩), (1797, ⟨12544, 0, 0, 0, wAcc⟩),
   (1767, ⟨8448, 0, 0, 0, wAcc⟩), (1737, ⟨4352, 0, 0, 0, wAcc⟩), (1467, ⟨28672, 0, 0, 0, wAcc⟩),
   (1416, ⟨24576, 0, 0, 0, wAcc⟩), (1365, ⟨20480, 0, 0, 0, wAcc⟩), (1314, ⟨16384, 0, 0, 0, wAcc⟩),
   (1263, ⟨12288, 0, 0, 0, wAcc⟩), (1212, ⟨8192, 0, 0, 0, wAcc⟩), (1177, ⟨4096, 0, 0, 0, wAcc⟩),
   (1161, ⟨256, 0, 0, 0, wAcc⟩), (1158, ⟨36992, 18048, 0, 0, wLane⟩),
   (1159, ⟨41088, 18048, 0, 0, wLane⟩), (1175, ⟨37504, 18048, 0, 0, wLane⟩),
   (1176, ⟨41600, 18048, 0, 0, wLane⟩), (1210, ⟨38016, 18048, 0, 0, wLane⟩),
   (1211, ⟨42112, 18048, 0, 0, wLane⟩), (1261, ⟨38528, 18048, 0, 0, wLane⟩),
   (1262, ⟨42624, 18048, 0, 0, wLane⟩), (1312, ⟨39040, 18048, 0, 0, wLane⟩),
   (1313, ⟨43136, 18048, 0, 0, wLane⟩), (1363, ⟨39552, 18048, 0, 0, wLane⟩),
   (1364, ⟨43648, 18048, 0, 0, wLane⟩), (1414, ⟨40064, 18048, 0, 0, wLane⟩),
   (1415, ⟨44160, 18048, 0, 0, wLane⟩), (1465, ⟨40576, 18048, 0, 0, wLane⟩),
   (1466, ⟨44672, 18048, 0, 0, wLane⟩), (1556, ⟨32768, 18048, 0, 0, wWarp⟩),
   (1561, ⟨33280, 18048, 0, 0, wWarp⟩), (1562, ⟨49792, 18048, 0, 0, wLane⟩),
   (1948, ⟨0, 18048, 0, 2, wGate⟩), (1619, ⟨50304, 18048, 0, 0, wLane⟩),
   (1672, ⟨86912, 0, 4096, 0, wWarp⟩), (1677, ⟨87424, 0, 4096, 0, wWarp⟩),
   (1682, ⟨45184, 18048, 0, 0, wKr⟩), (2014, ⟨0, 18048, 0, 0, wDecay⟩),
   (1703, ⟨45696, 18048, 0, 0, wKr⟩), (1732, ⟨46208, 18048, 0, 0, wKr⟩),
   (1762, ⟨46720, 18048, 0, 0, wKr⟩), (1792, ⟨47232, 18048, 0, 0, wKr⟩),
   (1822, ⟨47744, 18048, 0, 0, wKr⟩), (1852, ⟨48256, 18048, 0, 0, wKr⟩),
   (1882, ⟨48768, 18048, 0, 0, wKr⟩)]

/-- **The registers hold the addresses of their forms**: the closed form `regVal` of each
address register is the value of its form, for a compute thread. -/
theorem regForms_ok (hc : tid g < 128) : ∀ q ∈ regForms, regVal P g t q.1 = q.2.val P g t := by
  have h1 := bits_lane (tid g) hc
  have h2 := bits_warp (tid g) hc
  have h3 := bits_acc (tid g) hc
  have h4 := bits_kr (tid g) hc
  have h5 := bits_gate (tid g) hc
  have h6 := bits_decay (tid g) hc
  simp only [regForms, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  all_goals
    rv_simp
    simp only [Form.val, h1, h2, h3, h4, h5, h6, laneOff, warpOff, accOff, krOff, gtOff, gateOff]
    omega

/-- The form of the address register `r` (none for a register that holds no address). -/
@[expose]
def regForm (r : Nat) : Option Form := (regForms.find? fun q => q.1 == r).map (·.2)

/-- **The form and the size of the access at position `n`**: the form of the position's
address register with the instruction's constant added, and the number of bytes (none for a
position without an access). -/
@[expose]
def posForm (n : Nat) : Option (Form × Nat) :=
  match addrTab[n]? with
  | some (r, c, sz) => (regForm r).map fun f => ({ f with c := f.c + c }, sz)
  | none => none

/-- **The address of the access at a position is the value of the position's form.** -/
theorem posForm_val (hc : tid g < 128) {n r c sz sz' : Nat} {f : Form}
    (ha : addrTab[n]? = some (r, c, sz)) (hf : posForm n = some (f, sz')) :
    sz = sz' ∧ regVal P g t r + c = f.val P g t := by
  simp only [posForm, ha, regForm, Option.map_eq_some_iff, Prod.mk.injEq] at hf
  obtain ⟨f0, ⟨q, hq, rfl⟩, rfl, rfl⟩ := hf
  have hm := List.mem_of_find?_eq_some hq
  have hr : q.1 = r := by simpa using List.find?_some hq
  have hv := regForms_ok (P := P) (t := t) hc q hm
  rw [hr] at hv
  refine ⟨rfl, ?_⟩
  rw [hv]
  simp only [Form.val]
  omega

/-! ### The value layer's tables -/

/-- **The row read of the `j`-th `ldmatrix`** has the form of the `j`-th entry of the value
layer's `loadForms` (constant, coefficient of the input stage, weights) and 16 bytes. -/
theorem ld_table : ∀ j : Fin 44, posForm (skTab.idxOf (.ld j)) =
    (Values.Gen.loadForms[j.val]?).map fun q => (⟨q.1, q.2.1, 0, 0, q.2.2⟩, 16) := by
  decide +kernel

/-- **The row write of the `j`-th `stmatrix`** has the form of the `j`-th entry of the value
layer's `storeForms` (constant, coefficient of the output stage, weights) and 16 bytes. -/
theorem st_table : ∀ j : Fin 18, posForm (skTab.idxOf (.stWr j)) =
    (Values.Gen.storeForms[j.val]?).map fun q => (⟨q.1, 0, q.2.1, 0, q.2.2⟩, 16) := by
  decide +kernel

/-- **The scalar loads**: a position whose site is at the instruction of an entry
`(pc, sz, c, ck, ws)` of the value layer's `scalarForms` is a scalar load with the entry's
form (the coefficient of the input stage is 18048) and size. -/
theorem sc_table : ∀ q ∈ Values.Gen.scalarForms, ∀ n < 268, (siteOf (skOf n)).pc = q.1 →
    kindOf (skOf n) = .load ∧
      posForm n = some (⟨q.2.2.1, 18048, 0, q.2.2.2.1, q.2.2.2.2⟩, q.2.1) := by
  decide +kernel

/-- No entry of `scalarForms` is at the instruction of the phase's entry (`bar_5`). -/
theorem sc_entry : ∀ q ∈ Values.Gen.scalarForms, q.1 ≠ (Site.bar 5).pc := by decide +kernel

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute.Vals

end
end

section

public section

/-! # The Compute share of the progress contract

`Proof/Schedule/Defs.lean: RefProgress` is what the progress instance and the termination
bound need from the reference layer about a followed state `d` of a thread (the state of its
machine before its `k`-th event) and the counts over its earlier events. This file proves the
share of the Compute phase: a compute thread (thread index below 128 in its block) from its
`bar.sync 0` at instruction 1402 (the phase's entry) through the tile loop (instructions 2106
to 2944) up to, but without, its `bar.sync 0` at 3113 (the phase's exit; that state belongs to
the epilogue). Every statement is about a state with the phase invariant `Inv P L X g j0 k s`
(`Inv.lean`: the state is at a *position*, the entry or position `n < 268` of tile `t`, with the
position's registers, ledger and number of counted events since the entry at trace index `j0`),
and is written in the consumer's vocabulary (`siteCls`, `bar0Of`, `bar8Of`, `matBefore`,
`roundOf`, `pollerOf`, `collOf` of `Schedule/Defs.lean`), so that the assembly proves a field
on the states of this phase by one application. The theorems, by field:

* **The numbers** (`Nums.tile`, `Nums.left`). `tileOf P g d`: the tile index of a state of a
  compute thread, read off the state: 0 up to instruction 1402, the tile count from 3113 on,
  and in between the tile count minus what the loop counter `%r1800` still has to count (the
  register holds `2^32 - (T - t)` in tile `t`). `leftOf P g d`: the counted events (all events
  but failed polls) of the phase that the thread still has to make: `1 + 268 T` up to
  instruction 1402, none from 3113 on, and `268 (T - t) - n` at position `n` of tile `t`, with
  `n` read off the site (`posOf`). `tileOf_eq`, `leftOf_eq`: at a state of the phase they are
  the position's tile and `1 + 268 T` minus the position's count of events. `tilesOf_cta`: the
  tile count is the consumer's `ctaTiles`. `leftOf_start`, `leftOf_end`, `leftOf_entry`,
  `leftOf_exit`, `leftOf_le`: the values outside the tile loop, for the measure of the assembly.
* `tileOf_le`, `tileOf_start`, `tileOf_end`, `tile_matrix_compute`: fields `tile_le`,
  `tile_start` and `tile_end` (all three hold of `tileOf` at every state, by its definition)
  and `tile_matrix`.
* `bar0_compute`, `bar8_compute`, `matrix_compute`: the ledger fields `bar0`, `bar8`, `matrix`;
  `bar0_out`, `bar8_out`, `matrix_out`: the same at the exit state, with the tile count as
  the tile index.
* `arrLoadEmpty_compute`, `arrStoreFull_compute` (and `arr_out` at the exit): fields
  `arrLoadEmpty`, `arrStoreFull`. `not_leader`: a compute thread is neither the load leader nor
  the store leader, so `arrLoadFull`, `arrStoreEmpty` and `arrState` are vacuous for it.
* `poll_compute`, `pollStage_compute`: fields `poll` and `pollStage` at the two polls of a
  tile (the "empty" mbarrier of the tile's output stage at instruction 2144, the "full"
  mbarrier of its input stage at 2186).
* `region_compute`: field `region`. `not_coll_compute`, `not_exit_compute`: no state of the
  phase is at a shuffle, an election or the exit, so `collAt` is vacuous here; `exitAt` holds at
  every followed state by `Ref.exit_site_pc` and needs nothing of a phase.
* `barStep_compute`: field `barStep` for the two barriers of the phase (the `bar.sync 0` at
  1402 and the named barrier at 2913).
* `leftOf_dec`: field `left_dec` for every step from a state of the phase.
* `matrixShape_compute`, `matrixPrev_compute`: fields `matrixShape` and `matrixPrev`, about a
  thread's last state.
* `frame_compute`, `frame_out`, `coll_compute`, `coll_out`: a class of events that no kind of
  site of the phase can fire keeps its count from the entry to every state of the phase and to
  its first exit; field `coll` (shuffles and elections) is the instance the contract needs.
* `Ev`, `ev_at`: the event at a state of the phase, in closed form at the seven control
  positions and by its kind elsewhere. `Untouched`, `untouched_of`, `frame_ev`: the count
  transport for a class that none of these events belongs to, also when sites of the phase can
  fire events of the class on other objects; `state_counts_compute`, `state_counts_out`: the
  arrivals on, the tensor loads completing on and the successful polls of the state mbarrier
  (the classes of the field `arrState`) are those at the entry.
* `step_compute`, `inv_before`, `entry_le`: one step of the invariant with the counted events of
  both positions; before a state of the phase the thread has not left the phase.

Abbreviations: `T = tilesOf P g` is the number of tiles of the sequence of the thread's block;
a *followed state* at trace index `k` is `Frame.stateAt (code L) X g k = some (some s)`
(`At (code L) X g k s`); `c = g / L.block` is the thread's block. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.V5.Progress (Unblocking isWarpColl)
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses loadLeader storeLeader bar0Pcs ctaTiles)
open PTX.Kernels.FlashKdaFwd.Proof.Progress (siteCls kindCls siteCls_kind matBefore
  matBefore_eq op_of_matrix_kind bar0Of bar8Of collOf collPcs roundOf pollerOf)

noncomputable section
set_option maxRecDepth 8000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### The tile index and the counted events left, read off a state -/

/-- The tile of a position: 0 at the entry. -/
@[expose]
def tileAt : Pos → Nat
  | .entry => 0
  | .tile t _ => t

/-- **The tile index of a state of a compute thread, read off the state**: 0 up to instruction
1402 (the startup and the entry of the phase); the tile count from instruction 3113 on (the
exit of the phase and the epilogue); in the tile loop the tile count minus what the loop
counter `%r1800` (register 2106, which holds `2^32 - (T - t)` in tile `t`) still has to
count. -/
@[expose]
def tileOf (P : Params) (g : Nat) (d : D) : Nat :=
  if d.site.pc ≤ 1402 then 0
  else if 3113 ≤ d.site.pc then tilesOf P g
  else tilesOf P g - (4294967296 - (d.w 2106).toNat)

/-- **The counted events of the phase that a compute thread at a state still has to make, read
off the state**: all of them, the barrier at 1402 and 268 per tile, up to instruction 1402;
none from instruction 3113 on; in the tile loop 268 per tile from the state's on, minus the
position of the state in its tile. -/
@[expose]
def leftOf (P : Params) (g : Nat) (d : D) : Nat :=
  if d.site.pc ≤ 1402 then 1 + 268 * tilesOf P g
  else if 3113 ≤ d.site.pc then 0
  else 268 * (tilesOf P g - tileOf P g d) - posOf d.site

/-- The tile count of the thread's block is the consumer's `ctaTiles P (g / L.block)`. -/
theorem tilesOf_cta (hpre : Pre P L mem0) (g : Nat) : tilesOf P g = ctaTiles P (g / L.block) := by
  simp only [tilesOf, seqOf, ctaTiles, hpre.block]

/-- The entry site, `bar_5`, is instruction 1402. -/
theorem entry_pc : (Site.bar 5).pc = 1402 := by decide

/-- The exit site, `bar_7`, is instruction 3113. -/
theorem exit_pc : (Site.bar 7).pc = 3113 := by decide

/-- The loop counter is among the registers of every position of a tile. -/
theorem counter_mem : ∀ n < 268, 2106 ∈ regKeys.take (cntOf n) := by decide +kernel

/-- **Field `tile_start`**: the tile index is 0 up to instruction 1402. -/
theorem tileOf_start {d : D} (h : d.site.pc ≤ 1402) : tileOf P g d = 0 := by
  simp only [tileOf, h, ↓reduceIte]

/-- **Field `tile_end`**: the tile index is the tile count from instruction 3113 on. -/
theorem tileOf_end {d : D} (h : 3113 ≤ d.site.pc) : tileOf P g d = tilesOf P g := by
  unfold tileOf
  rw [ite_eq_right (by omega), ite_eq_left h]

/-- **Field `tile_le`**: the tile index read off any state is at most the tile count. -/
theorem tileOf_le (P : Params) (g : Nat) (d : D) : tileOf P g d ≤ tilesOf P g := by
  unfold tileOf
  split_ifs <;> omega

/-- At the exit state of the phase the tile index is the tile count. -/
theorem tileOf_exit {d : D} (h : Exit P g d) : tileOf P g d = tilesOf P g :=
  tileOf_end (by rw [h.site, exit_pc])

/-- **The tile index read off a state of the phase is the tile of its position.** -/
theorem tileOf_eq (hpre : Pre P L mem0) {pos : Pos} {d : D} (hr : RefAt P L g pos d) :
    tileOf P g d = tileAt pos := by
  cases pos with
  | entry =>
    have hs : d.site = .bar 5 := hr.site
    simp only [tileOf, hs, entry_pc, le_refl, ↓reduceIte, tileAt]
  | tile t n =>
    have hf : Tile P L g t n d.w d.p d.x := hr.facts
    have hp := pc_tab n hf.pos
    have hpc : d.site.pc = pcOf n := pc_at hr.site
    have hT := tiles_lt hpre g (P := P)
    have hlt := hf.lt
    have hw : d.w 2106 = W (4294967296 - (tilesOf P g - t)) :=
      hf.regs 2106 (counter_mem n hf.pos)
    have hn : (d.w 2106).toNat = 4294967296 - (tilesOf P g - t) := by
      rw [hw, toNat_W (by omega)]
    simp only [tileOf, tileAt, hpc]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hn]
    omega

/-- The counted events since the entry at a position are fewer than those of the phase. -/
theorem idx_le {pos : Pos} {d : D} (hr : RefAt P L g pos d) :
    pos.idx ≤ 268 * tilesOf P g := by
  cases pos with
  | entry => exact Nat.zero_le _
  | tile t n =>
    have hf : Tile P L g t n d.w d.p d.x := hr.facts
    have hlt := hf.lt
    have hpos := hf.pos
    simp only [Pos.idx]
    omega

/-- **The counted events left read off a state of the phase**: those of the whole phase
(`1 + 268 T`) minus those since the entry. -/
theorem leftOf_eq (hpre : Pre P L mem0) {pos : Pos} {d : D} (hr : RefAt P L g pos d) :
    leftOf P g d = 1 + 268 * tilesOf P g - pos.idx := by
  have ht := tileOf_eq hpre hr
  cases pos with
  | entry =>
    have hs : d.site = .bar 5 := hr.site
    simp only [leftOf, hs, entry_pc, le_refl, ↓reduceIte, Pos.idx, Nat.sub_zero]
  | tile t n =>
    have hf : Tile P L g t n d.w d.p d.x := hr.facts
    have hp := pc_tab n hf.pos
    have hpc : d.site.pc = pcOf n := pc_at hr.site
    have hlt := hf.lt
    have hpos := hf.pos
    simp only [leftOf, ht, tileAt, hpc, posOf_eq hf.pos hr.site, Pos.idx]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    omega

/-! ### Where the states of the phase are -/

section
variable {j0 k : Nat} {s : D}

/-- A state of the phase is at or after the entry. -/
theorem entry_le (hI : Inv P L X g j0 k s) : j0 ≤ k := by
  obtain ⟨-, -, -, h, -⟩ := hI
  exact h

/-- A thread with a state of the phase is a compute thread. -/
theorem compute_of_inv (hI : Inv P L X g j0 k s) : tid g < 128 := by
  obtain ⟨pos, hr, -⟩ := hI
  cases pos with
  | entry => exact (show Entry P g s from hr.facts).compute
  | tile t n => exact (show Tile P L g t n s.w s.p s.x from hr.facts).compute

/-- **The instruction of a state of the phase**: 1402 (the entry) or one of the tile loop, from
the first poll (2144) to the second arrival (2928). -/
theorem site_compute (hI : Inv P L X g j0 k s) :
    s.site.pc = 1402 ∨ (2144 ≤ s.site.pc ∧ s.site.pc ≤ 2928) := by
  obtain ⟨pos, hr, -⟩ := hI
  cases pos with
  | entry =>
    have hs : s.site = .bar 5 := hr.site
    exact .inl (by rw [hs, entry_pc])
  | tile t n =>
    have hp := pc_tab n (show Tile P L g t n s.w s.p s.x from hr.facts).pos
    rw [← pc_at hr.site] at hp
    exact .inr ⟨hp.1, hp.2.1⟩

/-- **Field `region`** at a state of the phase: it is at instruction 1402 or in the compute loop
(2106 to 2944), and its thread is a compute thread. -/
theorem region_compute (hpre : Pre P L mem0) (hI : Inv P L X g j0 k s) :
    (1402 < s.site.pc → s.site.pc ≤ 2105 → 128 ≤ g % L.block ∧ g % L.block < 160) ∧
      (2105 < s.site.pc → s.site.pc ≤ 2944 → g % L.block < 128) ∧
      (2944 < s.site.pc → s.site.pc ≤ 3112 → 160 ≤ g % L.block) := by
  have hc := compute_of_inv hI
  have hs := site_compute hI
  rw [block_mod hpre]
  refine ⟨fun h1 h2 => ?_, fun _ _ => hc, fun h1 h2 => ?_⟩ <;> omega

/-- The kind of the site of a state of the phase: a `bar.sync` at the entry, the kind of the
position's site in the tile loop. -/
theorem kind_compute (hI : Inv P L X g j0 k s) :
    s.site.kind = .bar ∨ ∃ n < 268, s.site.kind = kindOf n := by
  obtain ⟨pos, hr, -⟩ := hI
  cases pos with
  | entry =>
    have hs : s.site = .bar 5 := hr.site
    exact .inl (by rw [hs]; rfl)
  | tile t n =>
    exact .inr ⟨n, (show Tile P L g t n s.w s.p s.x from hr.facts).pos, kind_at hr.site⟩

/-- **No state of the phase is at a shuffle or an election** (field `collAt` is vacuous in the
phase). -/
theorem not_coll_compute (hI : Inv P L X g j0 k s) : siteCls s.site ≠ .coll := by
  rw [siteCls_kind]
  rcases kind_compute hI with h | ⟨n, hn, h⟩
  · rw [h]
    decide
  · rw [h]
    exact (kind_tab n hn).1

/-- **No state of the phase is at the exit.** (Field `exitAt` needs nothing of a phase: an exit
event is fired at instruction 3835 from every followed state, `Ref.exit_site_pc`.) -/
theorem not_exit_compute (hI : Inv P L X g j0 k s) : s.site.kind ≠ .exit := by
  rcases kind_compute hI with h | ⟨n, hn, h⟩
  · rw [h]
    decide
  · rw [h]
    exact (kind_tab n hn).2.1

/-! ### The tile index -/

/-- **Field `tile_matrix`** at a state of the phase: a state at a matrix event belongs to a
compute thread inside a tile. -/
theorem tile_matrix_compute (hpre : Pre P L mem0) (hI : Inv P L X g j0 k s)
    (hm : siteCls s.site = .matrix) : g % L.block < 128 ∧ tileOf P g s < tilesOf P g := by
  have hc := compute_of_inv hI
  obtain ⟨pos, hr, -⟩ := hI
  rw [block_mod hpre, tileOf_eq hpre hr]
  refine ⟨hc, ?_⟩
  cases pos with
  | entry =>
    have hs : s.site = .bar 5 := hr.site
    rw [hs] at hm
    cases hm
  | tile t n => exact (show Tile P L g t n s.w s.p s.x from hr.facts).lt

/-- Up to instruction 1402 all counted events of the phase are left: the barrier at 1402 and
268 per tile. -/
theorem leftOf_start {d : D} (h : d.site.pc ≤ 1402) :
    leftOf P g d = 1 + 268 * tilesOf P g := by
  simp only [leftOf, h, ↓reduceIte]

/-- From instruction 3113 on no counted event of the phase is left. -/
theorem leftOf_end {d : D} (h : 3113 ≤ d.site.pc) : leftOf P g d = 0 := by
  unfold leftOf
  rw [ite_eq_right (by omega), ite_eq_left h]

/-- The counted events left at the entry state of the phase. -/
theorem leftOf_entry {d : D} (h : Entry P g d) : leftOf P g d = 1 + 268 * tilesOf P g :=
  leftOf_start (by rw [h.site, entry_pc])

/-- The counted events left at the exit state of the phase: none. -/
theorem leftOf_exit {d : D} (h : Exit P g d) : leftOf P g d = 0 :=
  leftOf_end (by rw [h.site, exit_pc])

/-- At every state of the phase at most `1 + 268 T` counted events are left. -/
theorem leftOf_le (hpre : Pre P L mem0) (hI : Inv P L X g j0 k s) :
    leftOf P g s ≤ 1 + 268 * tilesOf P g := by
  obtain ⟨pos, hr, -⟩ := hI
  rw [leftOf_eq hpre hr]
  omega

end

/-! ### The ledger, count by count -/

/-- The counts of a ledger of the tile loop (`ledAt`), in the terms of the contracts. -/
theorem ledAt_read {c : Nat} {es : List Event} {a b n c' d m : Nat}
    (h : ledOf L c es = ledAt a b n c' d m) :
    es.countP (Execution.isBarId 0) = 6 ∧ es.countP (Execution.isBarId 8) = n ∧
      es.countP isMatrix = m ∧
      (∀ o : Fin 2, okPolls ((Bar.storeEmpty o).loc L c) es = uses 2 a o.val) ∧
      (∀ st : Fin 3, okPolls ((Bar.loadFull st).loc L c) es = uses 3 b st.val) ∧
      (∀ o : Fin 2, arrivals ((Bar.storeFull o).loc L c) es = uses 2 c' o.val) ∧
      ∀ st : Fin 3, arrivals ((Bar.loadEmpty st).loc L c) es = uses 3 d st.val := by
  refine ⟨congrArg Led.bar0 h, congrArg Led.bar8 h, congrArg Led.mats h, fun o => ?_,
    fun st => ?_, fun o => ?_, fun st => ?_⟩
  · fin_cases o
    · exact congrArg Led.pe0 h
    · exact congrArg Led.pe1 h
  · fin_cases st
    · exact congrArg Led.pf0 h
    · exact congrArg Led.pf1 h
    · exact congrArg Led.pf2 h
  · fin_cases o
    · exact congrArg Led.af0 h
    · exact congrArg Led.af1 h
  · fin_cases st
    · exact congrArg Led.ae0 h
    · exact congrArg Led.ae1 h
    · exact congrArg Led.ae2 h

/-- The counts of the ledger at the entry, in the terms of the contracts. -/
theorem ledEntry_read {c : Nat} {es : List Event} (h : ledOf L c es = ledEntry) :
    es.countP (Execution.isBarId 0) = 5 ∧ es.countP (Execution.isBarId 8) = 0 ∧
      es.countP isMatrix = 0 ∧
      (∀ o : Fin 2, arrivals ((Bar.storeFull o).loc L c) es = 0) ∧
      ∀ st : Fin 3, arrivals ((Bar.loadEmpty st).loc L c) es = 0 := by
  refine ⟨congrArg Led.bar0 h, congrArg Led.bar8 h, congrArg Led.mats h, fun o => ?_,
    fun st => ?_⟩
  · fin_cases o
    · exact congrArg Led.af0 h
    · exact congrArg Led.af1 h
  · fin_cases st
    · exact congrArg Led.ae0 h
    · exact congrArg Led.ae1 h
    · exact congrArg Led.ae2 h

/-- Six `bar.sync 0` instructions lie below an instruction from 1403 to 3113. -/
theorem bar0Of_mid {pc : Nat} (h1 : 1402 < pc) (h2 : pc ≤ 3113) : bar0Of pc = 6 := by
  have e1 : decide (85 < pc) = true := decide_eq_true (by omega)
  have e2 : decide (110 < pc) = true := decide_eq_true (by omega)
  have e3 : decide (379 < pc) = true := decide_eq_true (by omega)
  have e4 : decide (620 < pc) = true := decide_eq_true (by omega)
  have e5 : decide (621 < pc) = true := decide_eq_true (by omega)
  have e6 : decide (1402 < pc) = true := decide_eq_true (by omega)
  have e7 : decide (3113 < pc) = false := decide_eq_false (by omega)
  have e8 : decide (3775 < pc) = false := decide_eq_false (by omega)
  have e9 : decide (3834 < pc) = false := decide_eq_false (by omega)
  simp [bar0Of, bar0Pcs, List.filter, e1, e2, e3, e4, e5, e6, e7, e8, e9]

/-- No matrix instruction lies below the entry. -/
theorem matBefore_entry : matBefore (.bar 5) = 0 := by
  rw [matBefore_eq (by rw [entry_pc]; omega), entry_pc]
  have h : (mxPcs.filter (· < 1402)).length = 0 := by decide +kernel
  rw [← mxPcs_eq, List.filter_map, List.length_map] at h
  exact h

/-- From the exit on the consumer counts no matrix event of a current tile. -/
theorem matBefore_exit : matBefore (.bar 7) = 0 := by
  unfold matBefore
  rw [ite_eq_left (by rw [exit_pc])]

section
variable {j0 k : Nat} {s : D}

/-- **Field `bar0`** at a state of the phase. -/
theorem bar0_compute (hI : Inv P L X g j0 k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) = bar0Of s.site.pc := by
  have hs := site_compute hI
  obtain ⟨pos, hr, hl, -⟩ := hI
  cases pos with
  | entry =>
    have hs : s.site = .bar 5 := hr.site
    rw [(ledEntry_read hl).1, hs, entry_pc]
    decide
  | tile t n =>
    have hp := pc_tab n (show Tile P L g t n s.w s.p s.x from hr.facts).pos
    rw [← pc_at hr.site] at hp
    rw [(ledAt_read hl).1, bar0Of_mid (by omega) (by omega)]

/-- **Field `bar0`** at the exit of the phase. -/
theorem bar0_out (ho : Out P L X g j0 k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) = bar0Of s.site.pc := by
  obtain ⟨he, hl, -⟩ := ho
  rw [(ledAt_read hl).1, he.site, exit_pc, bar0Of_mid (by omega) (by omega)]

/-- **Field `bar8`** at a state of the phase: one named barrier per finished tile, and the
current tile's from instruction 2914 on. -/
theorem bar8_compute (hpre : Pre P L mem0) (hI : Inv P L X g j0 k s) :
    ((X.tr g).take k).countP (Execution.isBarId 8) = bar8Of s.site.pc (tileOf P g s) := by
  obtain ⟨pos, hr, hl, -⟩ := hI
  rw [tileOf_eq hpre hr]
  cases pos with
  | entry =>
    have hs : s.site = .bar 5 := hr.site
    rw [(ledEntry_read hl).2.1, hs, entry_pc]
    rfl
  | tile t n =>
    have hp := pc_tab n (show Tile P L g t n s.w s.p s.x from hr.facts).pos
    rw [(ledAt_read hl).2.1, pc_at hr.site]
    simp only [bar8Of, tileAt, ind]
    split_ifs <;> omega

/-- **Field `bar8`** at the exit of the phase, where the tile index is the tile count. -/
theorem bar8_out (ho : Out P L X g j0 k s) :
    ((X.tr g).take k).countP (Execution.isBarId 8) = bar8Of s.site.pc (tileOf P g s) := by
  obtain ⟨he, hl, -⟩ := ho
  rw [(ledAt_read hl).2.1, tileOf_exit he, he.site, exit_pc]
  rfl

/-- **Field `matrix`** at a state of the phase: 182 matrix events per finished tile, and those
of the current tile before the state's site. -/
theorem matrix_compute (hpre : Pre P L mem0) (hI : Inv P L X g j0 k s) :
    ((X.tr g).take k).countP isMatrix = 182 * tileOf P g s + matBefore s.site := by
  obtain ⟨pos, hr, hl, -⟩ := hI
  rw [tileOf_eq hpre hr]
  cases pos with
  | entry =>
    have hs : s.site = .bar 5 := hr.site
    rw [(ledEntry_read hl).2.2.1, hs, matBefore_entry]
    rfl
  | tile t n =>
    rw [(ledAt_read hl).2.2.1,
      matBefore_at (show Tile P L g t n s.w s.p s.x from hr.facts).pos hr.site]
    rfl

/-- **Field `matrix`** at the exit of the phase, where the tile index is the tile count. -/
theorem matrix_out (ho : Out P L X g j0 k s) :
    ((X.tr g).take k).countP isMatrix = 182 * tileOf P g s + matBefore s.site := by
  obtain ⟨he, hl, -⟩ := ho
  rw [(ledAt_read hl).2.2.1, tileOf_exit he, he.site, matBefore_exit]
  rfl

/-- A stage of a two-stage pipeline is used at least as often among more tiles. -/
theorem uses2_mono {a b : Nat} (h : a ≤ b) (o : Nat) : uses 2 a o ≤ uses 2 b o := by
  unfold uses
  omega

/-- **Field `arrLoadEmpty`** at a state of the phase: one arrival on the "empty" mbarrier of an
input stage per finished tile of the stage. -/
theorem arrLoadEmpty_compute (hpre : Pre P L mem0) (hI : Inv P L X g j0 k s) (st : Fin 3) :
    uses 3 (tileOf P g s) st.val ≤
      arrivals ((Bar.loadEmpty st).loc L (g / L.block)) ((X.tr g).take k) := by
  obtain ⟨pos, hr, hl, -⟩ := hI
  rw [tileOf_eq hpre hr]
  cases pos with
  | entry =>
    rw [(ledEntry_read hl).2.2.2.2 st]
    have h3 := st.isLt
    simp only [tileAt, uses]
    omega
  | tile t n => exact le_of_eq ((ledAt_read hl).2.2.2.2.2.2 st).symm

/-- **Field `arrStoreFull`** at a state of the phase: one arrival on the "full" mbarrier of an
output stage per finished tile of the stage (and the current tile's from its second-last
event on). -/
theorem arrStoreFull_compute (hpre : Pre P L mem0) (hI : Inv P L X g j0 k s) (o : Fin 2) :
    uses 2 (tileOf P g s) o.val ≤
      arrivals ((Bar.storeFull o).loc L (g / L.block)) ((X.tr g).take k) := by
  obtain ⟨pos, hr, hl, -⟩ := hI
  rw [tileOf_eq hpre hr]
  cases pos with
  | entry =>
    rw [(ledEntry_read hl).2.2.2.1 o]
    have h2 := o.isLt
    simp only [tileAt, uses]
    omega
  | tile t n =>
    rw [(ledAt_read hl).2.2.2.2.2.1 o]
    exact uses2_mono (Nat.le_add_right _ _) _

/-- **Fields `arrLoadEmpty` and `arrStoreFull`** at the exit of the phase, where the tile index
is the tile count. -/
theorem arr_out (ho : Out P L X g j0 k s) :
    (∀ st : Fin 3, uses 3 (tileOf P g s) st.val ≤
        arrivals ((Bar.loadEmpty st).loc L (g / L.block)) ((X.tr g).take k)) ∧
      ∀ o : Fin 2, uses 2 (tileOf P g s) o.val ≤
        arrivals ((Bar.storeFull o).loc L (g / L.block)) ((X.tr g).take k) := by
  obtain ⟨he, hl, -⟩ := ho
  rw [tileOf_exit he]
  exact ⟨fun st => le_of_eq ((ledAt_read hl).2.2.2.2.2.2 st).symm,
    fun o => le_of_eq ((ledAt_read hl).2.2.2.2.2.1 o).symm⟩

end

/-- **A compute thread is neither the load leader nor the store leader of its block**, so the
fields `arrLoadFull`, `arrStoreEmpty` and `arrState` are vacuous for it. -/
theorem not_leader (hpre : Pre P L mem0) (hc : tid g < 128) :
    g ≠ loadLeader L (g / L.block) ∧ g ≠ storeLeader L (g / L.block) := by
  have hb := hpre.block
  have hm := Nat.div_add_mod g L.block
  simp only [loadLeader, storeLeader, Protocol.thr, tid] at hc ⊢
  rw [hb] at hm ⊢
  constructor <;> omega

/-! ### The two polls of a tile -/

/-- A site of the class of the polls is of the kind `mbarWait`. -/
theorem kind_of_poll {κ : SiteKind} (h : kindCls κ = .poll) : κ = .mbarWait := by
  cases κ <;> first | rfl | cases h

/-- The tiles before `t` that use the output stage of tile `t`. -/
theorem uses2_self (t : Nat) : uses 2 t (t % 2) = t / 2 := by
  unfold uses
  omega

/-- The tiles before `t` that use the input stage of tile `t`. -/
theorem uses3_self (t : Nat) : uses 3 t (t % 3) = t / 3 := by
  unfold uses
  omega

/-- **A poll state of the phase**, in closed form: it is in a tile `tl` (the tile index read
off the state), and it is the first poll, of the "empty" mbarrier of the tile's output stage,
which the thread has polled successfully `tl / 2` times, or the second poll, of the "full"
mbarrier of the tile's input stage, polled successfully `tl / 3` times; every event the state
can fire is that poll, with the parity the mbarrier has then. -/
theorem poll_fire (hpre : Pre P L mem0) {j0 k : Nat} {s : D} (hI : Inv P L X g j0 k s)
    (hp : siteCls s.site = .poll) :
    ∃ tl, tileOf P g s = tl ∧ tl < tilesOf P g ∧ 1402 < s.site.pc ∧
      ((okPolls ((Bar.storeEmpty (stage2 tl)).loc L (g / L.block)) ((X.tr g).take k) = tl / 2 ∧
        ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
          (code L g).AtD s t → kernel.code[s.site.pc]? = some ins →
          Fires s.site.pc (eventTmpl Assumptions.all L g t ins.op) e o →
          ∃ ok, e = ⟨2144, .wait ((Bar.storeEmpty (stage2 tl)).loc L (g / L.block))
            ((tl / 2 + 1) % 2) ok true .cta⟩) ∨
      (okPolls ((Bar.loadFull (stage3 tl)).loc L (g / L.block)) ((X.tr g).take k) = tl / 3 ∧
        ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
          (code L g).AtD s t → kernel.code[s.site.pc]? = some ins →
          Fires s.site.pc (eventTmpl Assumptions.all L g t ins.op) e o →
          ∃ ok, e = ⟨2186, .wait ((Bar.loadFull (stage3 tl)).loc L (g / L.block))
            (tl / 3 % 2) ok true .cta⟩)) := by
  have hsite := site_compute hI
  obtain ⟨pos, hr, hl, -⟩ := hI
  have ht := tileOf_eq hpre hr
  obtain ⟨site, w, p, x⟩ := s
  cases pos with
  | entry =>
    have hs : site = .bar 5 := hr.site
    rw [show (D.mk site w p x).site = site from rfl, hs] at hp
    cases hp
  | tile tl n =>
    have hf : Tile P L g tl n w p x := hr.facts
    have hat : (skOf n).At site := hr.site
    have hn : n ≤ 1 := wait_tab n hf.pos (kind_of_poll (by rw [← cls_at hat]; exact hp))
    have hpc : 1402 < (D.mk site w p x).site.pc := by
      have := pc_tab n hf.pos
      rw [show (D.mk site w p x).site.pc = pcOf n from pc_at hat]
      omega
    refine ⟨tl, ht, hf.lt, hpc, ?_⟩
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · obtain rfl : site = .mbarWait 7 := hat
      refine .inl ⟨?_, fun hat hc hfire => ev_pollE hpre hf hat hc hfire⟩
      rw [(ledAt_read hl).2.2.2.1 (stage2 tl)]
      exact uses2_self tl
    · obtain rfl : site = .mbarWait 8 := hat
      refine .inr ⟨?_, fun hat hc hfire => ev_pollF hpre hf hat hc hfire⟩
      rw [(ledAt_read hl).2.2.2.2.1 (stage3 tl)]
      exact uses3_self tl

/-- **Field `poll`** at a poll state of the phase: the polled mbarrier is the "empty" mbarrier
of an output stage or the "full" mbarrier of an input stage of the thread's block; the thread
is a compute thread of that block (a poller of both); its successful polls of the mbarrier are
one per earlier tile of the stage (`roundOf` of the tile index); the instruction is past 1402;
and every wait event the state can fire is on that mbarrier, with the parity of those polls
plus the mbarrier's offset (1 for an "empty" mbarrier, 0 for a "full" one). -/
theorem poll_compute (hpre : Pre P L mem0) {j0 k : Nat} {s : D} (hI : Inv P L X g j0 k s)
    (hp : siteCls s.site = .poll) :
    ∃ b : Bar, pollerOf L (g / L.block) b g ∧
      okPolls (b.loc L (g / L.block)) ((X.tr g).take k) ≤ roundOf b (tileOf P g s) ∧
      (s.site.pc ≤ 1402 → b = .state) ∧
      ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
        (code L g).AtD s t → kernel.code[s.site.pc]? = some ins →
        Fires s.site.pc (eventTmpl Assumptions.all L g t ins.op) e o →
        ∀ l q ok acq sc, e.kind = .wait l q ok acq sc →
          l = b.loc L (g / L.block) ∧
            q % 2 = (okPolls l ((X.tr g).take k) + b.delta) % 2 := by
  have hc : g % L.block < 128 := by rw [block_mod hpre]; exact compute_of_inv hI
  obtain ⟨tl, ht, hlt, hpc, ⟨hcnt, hfire⟩ | ⟨hcnt, hfire⟩⟩ := poll_fire hpre hI hp
  · refine ⟨.storeEmpty (stage2 tl), ⟨rfl, hc⟩, ?_, fun h => absurd h (by omega), ?_⟩
    · rw [hcnt, ht]
      exact le_of_eq (uses2_self tl).symm
    · intro t ins e o hat hcode hf l q ok acq sc hk
      obtain ⟨ok', rfl⟩ := hfire hat hcode hf
      cases hk
      refine ⟨rfl, ?_⟩
      rw [hcnt]
      show (tl / 2 + 1) % 2 % 2 = (tl / 2 + 1) % 2
      omega
  · refine ⟨.loadFull (stage3 tl), ⟨rfl, hc⟩, ?_, fun h => absurd h (by omega), ?_⟩
    · rw [hcnt, ht]
      exact le_of_eq (uses3_self tl).symm
    · intro t ins e o hat hcode hf l q ok acq sc hk
      obtain ⟨ok', rfl⟩ := hfire hat hcode hf
      cases hk
      refine ⟨rfl, ?_⟩
      rw [hcnt]
      show tl / 3 % 2 % 2 = (tl / 3 + 0) % 2
      omega

/-- **Field `pollStage`** at a poll state of the phase: a wait event that the state fires on
the "full" mbarrier of input stage `st` has `st` = the tile index modulo 3, and the tile index
is below the tile count; the state fires no wait event on a "full" mbarrier of the output
pipeline (which the store leader polls). -/
theorem pollStage_compute (hpre : Pre P L mem0) {j0 k : Nat} {s : D}
    (hI : Inv P L X g j0 k s) (hp : siteCls s.site = .poll)
    {t : TState} {ins : Instr} {e : Event} {o : Option TState} (hat : (code L g).AtD s t)
    (hcode : kernel.code[s.site.pc]? = some ins)
    (hf : Fires s.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) (q : Nat)
    (ok acq : Bool) (sc : MbarScope) :
    (∀ st : Fin 3, e.kind = .wait ((Bar.loadFull st).loc L (g / L.block)) q ok acq sc →
        st.val = tileOf P g s % 3 ∧ tileOf P g s < tilesOf P g) ∧
      (∀ st : Fin 2, e.kind = .wait ((Bar.storeFull st).loc L (g / L.block)) q ok acq sc →
        st.val = tileOf P g s % 2 ∧ tileOf P g s < tilesOf P g) := by
  obtain ⟨tl, ht, hlt, hpc, ⟨hcnt, hfire⟩ | ⟨hcnt, hfire⟩⟩ := poll_fire hpre hI hp
  · obtain ⟨ok', rfl⟩ := hfire hat hcode hf
    refine ⟨fun st hk => ?_, fun st hk => ?_⟩
    · have h := (Kind.wait.inj hk).1
      cases (Bar.loc_inj h).1
    · have h := (Kind.wait.inj hk).1
      cases (Bar.loc_inj h).1
  · obtain ⟨ok', rfl⟩ := hfire hat hcode hf
    refine ⟨fun st hk => ?_, fun st hk => ?_⟩
    · have h := (Kind.wait.inj hk).1
      obtain rfl : stage3 tl = st := Bar.loadFull.inj (Bar.loc_inj h).1
      rw [ht]
      exact ⟨rfl, hlt⟩
    · have h := (Kind.wait.inj hk).1
      cases (Bar.loc_inj h).1

/-! ### One step from a state of the phase -/

/-- The successor of a followed state along the thread's event, from the two states. -/
theorem next_of_at {k : Nat} {e : Event} {s s' : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hσ' : Frame.stateAt (code L) X g (k + 1) = some (some s')) :
    Thread.next L g s e = some (some s') := by
  rw [Frame.stateAt_succ he, hσ] at hσ'
  exact hσ'

/-- **One step from a state of the phase**: the successor along the thread's event is a state
of the phase, at a position with as many counted events more as the event counts (one, or none
for a failed poll), or it is the exit state, and the event was the last counted one of the
phase. -/
theorem step_compute (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {j0 k : Nat} {s s' : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P L X g j0 k s)
    (hn : Thread.next L g s e = some (some s')) :
    ∃ pos, RefAt P L g pos s ∧
      ((∃ pos', RefAt P L g pos' s' ∧ Inv P L X g j0 (k + 1) s' ∧
          pos'.idx = pos.idx + (if e.counts = true then 1 else 0)) ∨
        (Out P L X g j0 (k + 1) s' ∧
          1 + 268 * tilesOf P g = pos.idx + (if e.counts = true then 1 else 0))) := by
  obtain ⟨pos, hR, hled, hjk, hcnt⟩ := hI
  obtain ⟨tt, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
  refine ⟨pos, hR, ?_⟩
  rcases good hpre hg hR hat hc hf hn with ⟨pos', hR', hl, hi⟩ | ⟨hx, hl, hi⟩
  · exact .inl ⟨pos', hR', ⟨pos', hR', by rw [ledOf_succ he, hled, hl], by omega,
      by rw [counted_succ hjk he, hcnt, hi]⟩, hi⟩
  · exact .inr ⟨⟨hx, by rw [ledOf_succ he, hled, hl], by omega,
      by rw [counted_succ hjk he, hcnt, hi]⟩, hi⟩

/-- **Field `left_dec`** for a step from a state of the phase, with the counted events left read
off the states: the successor is a state of the phase or the exit state, and it has one event
less left when the event counts (every event but a failed poll); at the exit state none is
left. A global measure of the form `E g + leftOf P g d` on the states of this phase, with `E g`
at least the measure of the exit state, therefore satisfies the field on the steps of the
phase. -/
theorem leftOf_dec (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {j0 k : Nat} {s s' : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P L X g j0 k s)
    (hn : Thread.next L g s e = some (some s')) :
    (Inv P L X g j0 (k + 1) s' ∨ Out P L X g j0 (k + 1) s') ∧
      leftOf P g s' + (if e.counts then 1 else 0) = leftOf P g s := by
  obtain ⟨pos, hR, ⟨pos', hR', hI', hi⟩ | ⟨hO, hi⟩⟩ := step_compute hpre hX hg he hσ hI hn
  · refine ⟨.inl hI', ?_⟩
    rw [leftOf_eq hpre hR, leftOf_eq hpre hR']
    have h1 := idx_le hR'
    generalize (if e.counts = true then 1 else 0) = c at hi ⊢
    omega
  · refine ⟨.inr hO, ?_⟩
    rw [leftOf_eq hpre hR, leftOf_exit hO.1]
    generalize (if e.counts = true then 1 else 0) = c at hi ⊢
    omega

/-- **Field `barStep`** for the two barriers of the phase. A barrier event at a state of the
phase is fired at sub-step 0, at the entry (the `bar.sync 0` at instruction 1402, tile index 0)
or at the named barrier of a tile (instruction 2913). The successor is at a later instruction
and its tile index is not smaller; it is a state of the phase (the first poll of tile 0, or
the fence of the same tile) or, from the entry of a sequence without tiles, the exit state at
instruction 3113 (where the tile index is the tile count, 0). -/
theorem barStep_compute (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hg : g < L.threads)
    {j0 k pc id : Nat} {cnt : Option Nat} {m : BarMode} {s s' : D}
    (he : X.get (g, k) = some ⟨pc, .bar id cnt m⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P L X g j0 k s)
    (hσ' : Frame.stateAt (code L) X g (k + 1) = some (some s')) :
    s.site.sub = 0 ∧ s.site.pc < s'.site.pc ∧ tileOf P g s ≤ tileOf P g s' ∧
      (Inv P L X g j0 (k + 1) s' ∨ Out P L X g j0 (k + 1) s') := by
  have hn := next_of_at he hσ hσ'
  obtain ⟨⟨j, hj⟩, hsub, -⟩ := bar_site_pc (sounds hpre) hX he hσ rfl
  obtain ⟨pos, hR, h⟩ := step_compute hpre hX hg he hσ hI hn
  have hcount : (if (Event.mk pc (.bar id cnt m)).counts = true then 1 else 0) = 1 := rfl
  rw [hcount] at h
  refine ⟨hsub, ?_⟩
  have ht := tileOf_eq hpre hR
  cases pos with
  | entry =>
    have hs : s.site = .bar 5 := hR.site
    have hpc : s.site.pc = 1402 := by rw [hs, entry_pc]
    rcases h with ⟨pos', hR', hI', hi⟩ | ⟨hO, hi⟩
    · refine ⟨?_, by rw [ht]; exact Nat.zero_le _, .inl hI'⟩
      cases pos' with
      | entry => simp only [Pos.idx] at hi; omega
      | tile t' n' =>
        have hp := pc_tab n' (show Tile P L g t' n' s'.w s'.p s'.x from hR'.facts).pos
        rw [hpc, pc_at hR'.site]
        omega
    · refine ⟨?_, by rw [ht]; exact Nat.zero_le _, .inr hO⟩
      rw [hpc, hO.1.site, exit_pc]
      omega
  | tile t n =>
    have hf : Tile P L g t n s.w s.p s.x := hR.facts
    have hat : (skOf n).At s.site := hR.site
    have hk : kindOf n = .bar := (kind_at hat).symm.trans (congrArg Site.kind hj)
    obtain rfl := bar_tab n hf.pos hk
    rcases h with ⟨pos', hR', hI', hi⟩ | ⟨hO, hi⟩
    · cases pos' with
      | entry => simp only [Pos.idx] at hi; omega
      | tile t' n' =>
        have hn' := (show Tile P L g t' n' s'.w s'.p s'.x from hR'.facts).pos
        have hat' : (skOf n').At s'.site := hR'.site
        simp only [Pos.idx] at hi
        obtain ⟨rfl, rfl⟩ : t' = t ∧ n' = 265 := by omega
        have h1 := pc_tab 264 (by omega)
        have h2 := pc_tab 265 (by omega)
        refine ⟨?_, ?_, .inl hI'⟩
        · rw [pc_at hat, pc_at hat']
          omega
        · rw [ht, tileOf_eq hpre hR']
          exact le_rfl
    · simp only [Pos.idx] at hi
      omega

/-! ### Earlier states of the thread -/

/-- The counted events since the entry grow with the trace index. -/
theorem counted_mono (j0 : Nat) {k k' : Nat} (h : k ≤ k') :
    counted X g j0 k ≤ counted X g j0 k' := by
  unfold counted
  exact ((List.take_sublist_take_left h).drop j0).countP_le

/-- **Before a state of the phase the thread has not left the phase**: with the entry condition
at the followed state at `k0` and the invariant at `k`, every followed state between the two
satisfies the invariant. (At the exit the thread has made `1 + 268 T` counted events since the
entry, more than at any position.) -/
theorem inv_before (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {k0 k i : Nat} {s0 s si : D} (h0 : At (code L) X g k0 s0)
    (hin : In P L X g k0 s0) (hI : Inv P L X g k0 k s) (hk : k ≤ (X.tr g).length)
    (hki : k0 ≤ i) (hik : i ≤ k) (hsi : At (code L) X g i si) : Inv P L X g k0 i si := by
  rcases inv_at hpre hX hg h0 hin hki (by omega) hsi with h | ⟨j, s1, h1, h2, -, -, -, -, hc⟩
  · exact h
  · obtain ⟨pos, hr, -, -, hcnt⟩ := hI
    have hm := counted_mono (X := X) (g := g) k0 (show j ≤ k by omega)
    have hle := idx_le hr
    rw [hc, hcnt] at hm
    omega

/-! ### The thread's last state at a matrix event -/

/-- **The template of a state at a matrix event** is undefined behaviour or a matrix event
with the operation of the warp matrix instruction at the state's site. -/
theorem tmpl_matrix {d : D} {t : TState} {ins : Instr} (hat : (code L g).AtD d t)
    (hi : kernel.code[d.site.pc]? = some ins) (hm : siteCls d.site = .matrix) :
    (∃ f, eventTmpl Assumptions.all L g t ins.op = .ub f) ∨
      ∃ i own k, ins.op = .matrix i ∧
        eventTmpl Assumptions.all L g t ins.op = .matrix i.op own k := by
  have hκ := Ref.site_op d.site hi
  have hsub : t.sub = d.site.sub := hat.2.1
  rw [← hsub] at hκ
  obtain ⟨i, hop⟩ := op_of_matrix_kind hκ (by rw [← siteCls_kind]; exact hm)
  rw [hop] at hκ
  rcases matrix_tmpl (L := L) (g := g) hκ (by rw [← siteCls_kind]; exact hm) with
    ⟨f, hf⟩ | ⟨own, k, hk⟩
  · exact .inl ⟨f, by rw [hop]; exact hf⟩
  · exact .inr ⟨i, own, k, hop, by rw [hop]; exact hk⟩

/-- **Field `matrixShape`** at a thread's last state, when it is a state of the phase at a
matrix event: the template of the state is undefined behaviour, or it is the matrix event of
the instruction whose ordinal in the consumer's table `Top.matrixSites` is the number of the
thread's matrix events modulo 182, with that instruction's operation. -/
theorem matrixShape_compute (hpre : Pre P L mem0) (hg : g < L.threads) {j0 : Nat} {d : D}
    {t : TState} {m : Tmpl} (hI : Inv P L X g j0 (X.tr g).length d)
    (hm : siteCls d.site = .matrix) (hat : (code L g).AtD d t)
    (hout : out kernel Assumptions.all L g t = .ev m) :
    (∃ f, m = .ub f) ∨
      ∃ pc op own k, Top.matrixSites[(X.tr g).countP isMatrix % 182]? = some (pc, op) ∧
        t.pc = pc ∧ m = .matrix op own k := by
  obtain ⟨ins, hcode, hnl, hgd⟩ := ((Thread.sound hpre hg).steps d).site trivial
  have hgh : guardHolds t ins.guard = .ok true := by
    cases hgi : ins.guard with
    | none => rfl
    | some pg =>
      rw [hgi] at hgd
      obtain ⟨r, neg⟩ := pg
      have hr : t.regs r = some (.pred (!neg)) := by
        have hmem : ∀ F, Holds t.regs F → (r, Value.pred (!neg)) ∈ F →
            t.regs r = some (.pred (!neg)) := fun F => by
          induction F with
          | nil => intro _ hm; cases hm
          | cons y ys ih =>
            intro hh hm
            rcases List.mem_cons.mp hm with rfl | hm
            · exact hh.1
            · exact ih hh.2 hm
        exact hmem _ hat.2.2.2.2 hgd
      cases neg <;> simp [guardHolds, readReg, hr, bind, Except.bind, pure, Except.pure]
  have ho : out kernel Assumptions.all L g t = .ev (eventTmpl Assumptions.all L g t ins.op) := by
    simp [out, hat.1, hat.2.2.2.1, hcode, hgh, hnl]
  rw [hout] at ho
  have hm' : m = eventTmpl Assumptions.all L g t ins.op := by injection ho
  subst hm'
  rcases tmpl_matrix hat hcode hm with h | ⟨i, own, k, hop, hk⟩
  · exact .inl h
  · refine .inr ⟨d.site.pc, i.op, own, k, ?_, hat.1, hk⟩
    have hi := hcode
    obtain ⟨pos, hr, hl, -⟩ := hI
    cases pos with
    | entry =>
      have hs : d.site = .bar 5 := hr.site
      rw [hs] at hm
      cases hm
    | tile tl n =>
      have hf : Tile P L g tl n d.w d.p d.x := hr.facts
      have hsk : (skOf n).At d.site := hr.site
      obtain ⟨-, hlt, htab, -, -⟩ := mx_tab n hf.pos (by rw [← cls_at hsk]; exact hm)
      have hcnt : (X.tr g).countP isMatrix = 182 * tl + matOf n := by
        have h := (ledAt_read hl).2.2.1
        rwa [List.take_length] at h
      rw [hcnt, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      obtain ⟨op', hop'⟩ := mxPcs_site htab
      obtain ⟨ins', i', hc', hi', rfl⟩ := matrixSites_op hop'
      rw [← pc_at hsk] at hc' hop'
      obtain rfl : ins' = ins := Option.some.inj (hc'.symm.trans hi)
      obtain rfl : i' = i := Op.matrix.inj (hi'.symm.trans hop)
      exact hop'

/-- **Field `matrixPrev`** at a thread's last state, when it is a state of the phase at a matrix
event: the thread's last event never blocks. It was fired at the position of the state (a failed
poll: none is at a matrix event) or at the position before it in the same tile, which is no
`bar.sync`: the row read of the same `ldmatrix`, a matrix event, a row write or a scalar
load. -/
theorem matrixPrev_compute (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hg : g < L.threads) {k0 : Nat}
    {s0 d : D} (h0 : At (code L) X g k0 s0) (hin : In P L X g k0 s0)
    (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hI : Inv P L X g k0 (X.tr g).length d) (hm : siteCls d.site = .matrix) {q : Event}
    (hq : X.get (g, (X.tr g).length - 1) = some q) : Unblocking q.kind := by
  obtain ⟨pos, hr, hl, hk0, hcnt⟩ := hI
  cases pos with
  | entry =>
    have hs : d.site = .bar 5 := hr.site
    rw [hs] at hm
    cases hm
  | tile t n =>
    have hf : Tile P L g t n d.w d.p d.x := hr.facts
    have hsk : (skOf n).At d.site := hr.site
    obtain ⟨hn3, -, -, hb, hb'⟩ := mx_tab n hf.pos (by rw [← cls_at hsk]; exact hm)
    have hlen : k0 < (X.tr g).length := by
      by_contra hc
      obtain rfl : k0 = (X.tr g).length := by omega
      rw [counted_self] at hcnt
      simp only [Pos.idx] at hcnt
      omega
    have hlast : (X.tr g).length - 1 + 1 = (X.tr g).length := by omega
    obtain ⟨d0, hd0⟩ := followed_of_le hσ (Nat.sub_le _ 1)
    obtain ⟨pos0, hr0, -, hk00, hcnt0⟩ := inv_before hpre hX hg h0 hin
      ⟨_, hr, hl, hk0, hcnt⟩ le_rfl (by omega) (Nat.sub_le _ 1) hd0
    have hs := counted_succ (X := X) (g := g) hk00 hq
    rw [hlast, hcnt, hcnt0] at hs
    have hc1 : (if q.counts = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
    generalize (if q.counts = true then 1 else 0) = c at hs hc1
    refine unblocking_of_fired (site_fires (sounds hpre) hX hq hd0) ?_ ?_
    · cases pos0 with
      | entry => simp only [Pos.idx] at hs; omega
      | tile t0 n0 =>
        have hn0 := (show Tile P L g t0 n0 d0.w d0.p d0.x from hr0.facts).pos
        have hpos := hf.pos
        simp only [Pos.idx] at hs
        rw [kind_at hr0.site]
        obtain rfl | rfl : n0 = n ∨ n0 = n - 1 := by omega
        · exact hb
        · exact hb'
    · cases pos0 with
      | entry => simp only [Pos.idx] at hs; omega
      | tile t0 n0 =>
        rw [kind_at hr0.site]
        exact (kind_tab n0 (show Tile P L g t0 n0 d0.w d0.p d0.x from hr0.facts).pos).2.2

/-! ### Classes of events the phase does not touch -/

/-- The kinds of the sites of the phase: a `bar.sync`, a poll, the two events of an `ldmatrix`
and of a `stmatrix`, an `mma`, a `movmatrix`, a scalar load, a proxy fence, an mbarrier
arrival. -/
@[expose]
def phaseKinds : List SiteKind :=
  [.bar, .mbarWait, .matrixLoad, .matrixLoadMx, .warpMma, .matrixMove, .matrixStore,
   .matrixStoreWr, .load, .fenceProxy, .mbarArrive]

/-- The site of every position of a tile is of one of the kinds of the phase. -/
theorem kindOf_mem : ∀ n < 268, kindOf n ∈ phaseKinds := by decide +kernel

/-- The site of a state of the phase is of one of the kinds of the phase. -/
theorem kind_mem {j0 k : Nat} {s : D} (hI : Inv P L X g j0 k s) : s.site.kind ∈ phaseKinds := by
  rcases kind_compute hI with h | ⟨n, hn, h⟩
  · rw [h]
    decide
  · rw [h]
    exact kindOf_mem n hn

/-- **A class of events that no kind of site of the phase fires keeps its count** between two
trace indices `k0 ≤ k` when every followed state from `k0` to before `k` is a state of the
phase. `FiredOnly c K` (`Ref/Kinds/Count.lean`): events of class `c` are fired only at sites
whose kind is in `K`. -/
theorem frame_states (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    {c : Event → Bool} {K : List SiteKind} (hK : FiredOnly c K)
    (hd : ∀ κ ∈ K, κ ∉ phaseKinds) {k0 k : Nat} {s : D} (hk0 : k0 ≤ k)
    (hs : At (code L) X g k s)
    (hall : ∀ i si, k0 ≤ i → i < k → At (code L) X g i si → Inv P L X g k0 i si) :
    ((X.tr g).take k).countP c = ((X.tr g).take k0).countP c :=
  count_transport_of_state (sounds hpre) hX hK hk0 hs (Nat.le_succ k) fun i d h1 h2 hd' =>
    .inl fun hmem => hd _ hmem (kind_mem (hall i d h1 h2 hd'))

/-- **Count transport through the phase, to a state of the phase**: the count of a class of
events that no kind of site of the phase fires (warp collectives, tensor copies, mbarrier
initializations, bulk-group commits and waits, stores, the exit) is at every state of the phase
the count at the entry. -/
theorem frame_compute (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {c : Event → Bool} {K : List SiteKind} (hK : FiredOnly c K)
    (hd : ∀ κ ∈ K, κ ∉ phaseKinds) {k0 k : Nat} {s0 s : D} (h0 : At (code L) X g k0 s0)
    (hin : In P L X g k0 s0) (hk : k ≤ (X.tr g).length) (hs : At (code L) X g k s)
    (hI : Inv P L X g k0 k s) :
    ((X.tr g).take k).countP c = ((X.tr g).take k0).countP c :=
  frame_states hpre hX hK hd (entry_le hI) hs fun _ _ h1 h2 hsi =>
    inv_before hpre hX hg h0 hin hI hk h1 h2.le hsi

/-- **Count transport through the phase, to its first exit**: the same at the exit state, when
every followed state between the entry and it is a state of the phase (the exit condition of
`Phase.first`, `Ref/Chain.lean`). -/
theorem frame_out (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    {c : Event → Bool} {K : List SiteKind} (hK : FiredOnly c K)
    (hd : ∀ κ ∈ K, κ ∉ phaseKinds) {k0 j : Nat} {s1 : D} (hs1 : At (code L) X g j s1)
    (ho : Out P L X g k0 j s1)
    (hfirst : ∀ i si, k0 ≤ i → i < j → At (code L) X g i si → Inv P L X g k0 i si) :
    ((X.tr g).take j).countP c = ((X.tr g).take k0).countP c :=
  frame_states hpre hX hK hd ho.2.2.1 hs1 hfirst

/-- A warp collective (a shuffle, an election, a warp barrier or a ballot) is fired only at a
shuffle or an election site. -/
theorem firedOnly_isWarpColl : FiredOnly isWarpColl [.elect, .shfl] := by
  fired_only [isWarpColl]

/-- Past instruction 312 a warp has made all its collectives. -/
theorem collOf_late {w pc : Nat} (h : 312 < pc) : collOf w pc = (collPcs w).length := by
  have h312 : ∀ p ∈ Progress.collAll, p ≤ 312 := by decide
  unfold collOf
  rw [List.filter_eq_self.mpr]
  intro a ha
  have := h312 a (Progress.collPcs_sub w a ha)
  exact decide_eq_true (by omega)

/-- **Field `coll`** at a state of the phase, from the field at the entry state: the phase has
no shuffle and no election, and the consumer's count `collOf` is the same at every instruction
from the entry on. -/
theorem coll_compute (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {k0 k : Nat} {s0 s : D} (h0 : At (code L) X g k0 s0)
    (hin : In P L X g k0 s0) (hk : k ≤ (X.tr g).length) (hs : At (code L) X g k s)
    (hI : Inv P L X g k0 k s)
    (hc0 : ((X.tr g).take k0).countP isWarpColl = collOf (g % L.block / 32) s0.site.pc) :
    ((X.tr g).take k).countP isWarpColl = collOf (g % L.block / 32) s.site.pc := by
  have hpc := site_compute hI
  rw [frame_compute hpre hX hg firedOnly_isWarpColl (by decide) h0 hin hk hs hI, hc0,
    hin.1.site, entry_pc, collOf_late (by omega), collOf_late (by omega)]

/-- **Field `coll`** at the first exit of the phase, from the field at the entry state. -/
theorem coll_out (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    {k0 j : Nat} {s0 s1 : D} (hin : In P L X g k0 s0) (hs1 : At (code L) X g j s1)
    (ho : Out P L X g k0 j s1)
    (hfirst : ∀ i si, k0 ≤ i → i < j → At (code L) X g i si → Inv P L X g k0 i si)
    (hc0 : ((X.tr g).take k0).countP isWarpColl = collOf (g % L.block / 32) s0.site.pc) :
    ((X.tr g).take j).countP isWarpColl = collOf (g % L.block / 32) s1.site.pc := by
  rw [frame_out hpre hX firedOnly_isWarpColl (by decide) hs1 ho hfirst, hc0, hin.1.site,
    entry_pc, ho.1.site, exit_pc, collOf_late (by omega), collOf_late (by omega)]

/-! ### The events of the phase, and the classes none of them belongs to -/

/-- The kinds of the sites of the 262 positions of a tile between its two polls and its named
barrier: the two events of an `ldmatrix` and of a `stmatrix`, an `mma`, a `movmatrix`, a scalar
load. -/
@[expose]
def bodyKinds : List SiteKind :=
  [.matrixLoad, .matrixLoadMx, .warpMma, .matrixMove, .matrixStore, .matrixStoreWr, .load]

/-- The sites of the positions 2 to 263 of a tile are of the kinds of the body. -/
theorem body_tab : ∀ n < 268, 2 ≤ n → n < 264 → kindOf n ∈ bodyKinds := by decide +kernel

/-- **The events a state at a position fires**: in closed form at the seven control positions
(the `bar.sync 0` of the entry, the two polls, the named barrier, the proxy fence and the two
arrivals of a tile), and by the kind of the site at the 262 other positions of a tile (a memory
read, a matrix event or a memory write, as the table `firedAt` of `Ref/Kinds` says, or
undefined behaviour). -/
@[expose]
def Ev (L : Launch) (g : Nat) : Pos → Event → Prop
  | .entry, e => e = ⟨1402, .bar 0 none .sync⟩
  | .tile t n, e =>
    n < 268 ∧
    (n = 0 → ∃ ok, e = ⟨2144, .wait ((Bar.storeEmpty (stage2 t)).loc L (g / L.block))
      ((t / 2 + 1) % 2) ok true .cta⟩) ∧
    (n = 1 → ∃ ok, e = ⟨2186, .wait ((Bar.loadFull (stage3 t)).loc L (g / L.block))
      (t / 3 % 2) ok true .cta⟩) ∧
    (n = 264 → e = ⟨2913, .bar 8 (some 128) .sync⟩) ∧
    (n = 265 → e = ⟨2914, .fenceProxy (.async (some (.shared .cta))) none⟩) ∧
    (n = 266 → e = ⟨2920, .arrive ((Bar.storeFull (stage2 t)).loc L (g / L.block)) 0 1 true
      .cta⟩) ∧
    (n = 267 → e = ⟨2928, .arrive ((Bar.loadEmpty (stage3 t)).loc L (g / L.block)) 0 1 true
      .cta⟩) ∧
    (2 ≤ n → n < 264 → firedAt e.kind (kindOf n) = true)

/-- **The event at a state of the phase is one its position fires.** -/
theorem ev_at (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {j0 k : Nat} {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P L X g j0 k s) :
    ∃ pos, RefAt P L g pos s ∧ Ev L g pos e := by
  obtain ⟨pos, hR, -⟩ := hI
  obtain ⟨tt, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
  have hkind := site_fires (sounds hpre) hX he hσ
  refine ⟨pos, hR, ?_⟩
  obtain ⟨site, w, p, x⟩ := s
  cases pos with
  | entry =>
    obtain rfl : site = .bar 5 := hR.site
    exact ev_entry hc hf
  | tile t n =>
    have hT : Tile P L g t n w p x := hR.facts
    have hsk : (skOf n).At site := hR.site
    refine ⟨hT.pos, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_, fun _ _ => ?_⟩
    · subst h
      obtain rfl : site = .mbarWait 7 := hsk
      exact ev_pollE hpre hT hat hc hf
    · subst h
      obtain rfl : site = .mbarWait 8 := hsk
      exact ev_pollF hpre hT hat hc hf
    · subst h
      obtain rfl : site = .bar 6 := hsk
      exact ev_bar8 hpre hT hat hc hf
    · subst h
      obtain rfl : site = .fenceProxy 2 := hsk
      exact ev_fence hc hf
    · subst h
      obtain rfl : site = .mbarArrive 4 := hsk
      exact ev_arriveF hpre hT hat hc hf
    · subst h
      obtain rfl : site = .mbarArrive 5 := hsk
      exact ev_arriveE hpre hg hT hat hc hf
    · rw [← kind_at hsk]
      exact hkind

/-- A class of events that no event of the phase belongs to. -/
@[expose]
def Untouched (L : Launch) (g : Nat) (c : Event → Bool) : Prop :=
  ∀ pos e, Ev L g pos e → c e = false

/-- **A class is one that no event of the phase belongs to** when none of the seven control
events is of the class and no site of the body of a tile can fire it (`FiredOnly c K` with no
kind of `K` among `bodyKinds`). -/
theorem untouched_of {c : Event → Bool} {K : List SiteKind} (hK : FiredOnly c K)
    (hd : ∀ κ ∈ K, κ ∉ bodyKinds) (h1 : c ⟨1402, .bar 0 none .sync⟩ = false)
    (h2 : ∀ t ok, c ⟨2144, .wait ((Bar.storeEmpty (stage2 t)).loc L (g / L.block))
      ((t / 2 + 1) % 2) ok true .cta⟩ = false)
    (h3 : ∀ t ok, c ⟨2186, .wait ((Bar.loadFull (stage3 t)).loc L (g / L.block))
      (t / 3 % 2) ok true .cta⟩ = false)
    (h4 : c ⟨2913, .bar 8 (some 128) .sync⟩ = false)
    (h5 : c ⟨2914, .fenceProxy (.async (some (.shared .cta))) none⟩ = false)
    (h6 : ∀ t, c ⟨2920, .arrive ((Bar.storeFull (stage2 t)).loc L (g / L.block)) 0 1 true
      .cta⟩ = false)
    (h7 : ∀ t, c ⟨2928, .arrive ((Bar.loadEmpty (stage3 t)).loc L (g / L.block)) 0 1 true
      .cta⟩ = false) : Untouched L g c := by
  intro pos e h
  cases pos with
  | entry => rw [show e = _ from h]; exact h1
  | tile t n =>
    obtain ⟨hn, e0, e1, e264, e265, e266, e267, ebody⟩ := h
    by_cases hb : 2 ≤ n ∧ n < 264
    · cases hc : c e
      · rfl
      · exact absurd (body_tab n hn hb.1 hb.2) (hd _ (hK e _ hc (ebody hb.1 hb.2)))
    · obtain rfl | rfl | rfl | rfl | rfl | rfl :
          n = 0 ∨ n = 1 ∨ n = 264 ∨ n = 265 ∨ n = 266 ∨ n = 267 := by omega
      · obtain ⟨ok, rfl⟩ := e0 rfl
        exact h2 t ok
      · obtain ⟨ok, rfl⟩ := e1 rfl
        exact h3 t ok
      · rw [e264 rfl]
        exact h4
      · rw [e265 rfl]
        exact h5
      · rw [e266 rfl]
        exact h6 t
      · rw [e267 rfl]
        exact h7 t

/-- **Count transport for a class that no event of the phase belongs to**: its count is the same
at two trace indices `k0 ≤ k` when every followed state from `k0` to before `k` is a state of
the phase. -/
theorem frame_ev (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) {c : Event → Bool} (hc : Untouched L g c) {k0 k : Nat} {s : D}
    (hk0 : k0 ≤ k) (hs : At (code L) X g k s)
    (hall : ∀ i si, k0 ≤ i → i < k → At (code L) X g i si → Inv P L X g k0 i si) :
    ((X.tr g).take k).countP c = ((X.tr g).take k0).countP c := by
  refine countP_take_eq c hk0 fun i e h1 h2 he => ?_
  obtain ⟨si, hsi⟩ := followed_of_le hs (show i ≤ k by omega)
  obtain ⟨pos, -, hev⟩ := ev_at hpre hX hg he hsi (hall i si h1 h2 hsi)
  exact hc pos e hev

/-- **The arrivals on, the tensor loads completing on and the successful polls of the state
mbarrier of the thread's block are classes that no event of the phase belongs to**: the polls of
the phase are on an "empty" mbarrier of the output pipeline and a "full" mbarrier of the input
pipeline, its arrivals on a "full" mbarrier of the output pipeline and an "empty" mbarrier of
the input pipeline, and it issues no tensor load. -/
theorem state_untouched :
    Untouched L g (arrivesOn (Bar.state.loc L (g / L.block))) ∧
      Untouched L g (issuesTo (Bar.state.loc L (g / L.block))) ∧
      Untouched L g (okPoll (Bar.state.loc L (g / L.block))) := by
  refine ⟨untouched_of (firedOnly_arrivesOn _) (by decide) rfl (fun _ _ => rfl)
      (fun _ _ => rfl) rfl rfl
      (fun t => arrivesOn_other rfl fun h => by cases (Bar.loc_inj h).1)
      (fun t => arrivesOn_other rfl fun h => by cases (Bar.loc_inj h).1),
    untouched_of (firedOnly_issuesTo _) (by decide) rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl
      rfl (fun _ => rfl) (fun _ => rfl),
    untouched_of (firedOnly_okPoll _) (by decide) rfl
      (fun t ok => okPoll_other rfl fun h => by cases (Bar.loc_inj h).1)
      (fun t ok => okPoll_other rfl fun h => by cases (Bar.loc_inj h).1) rfl rfl
      (fun _ => rfl) (fun _ => rfl)⟩

/-- **The counts on the state mbarrier through the phase** (the classes of the field
`arrState`; the field itself is about the load leader and vacuous for a compute thread,
`not_leader`): at every state of the phase the thread's arrivals on, its tensor loads
completing on and its successful polls of the state mbarrier of its block are those at the
entry. -/
theorem state_counts_compute (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hg : g < L.threads) {k0 k : Nat}
    {s0 s : D} (h0 : At (code L) X g k0 s0) (hin : In P L X g k0 s0)
    (hk : k ≤ (X.tr g).length) (hs : At (code L) X g k s) (hI : Inv P L X g k0 k s) :
    arrivals (Bar.state.loc L (g / L.block)) ((X.tr g).take k) =
        arrivals (Bar.state.loc L (g / L.block)) ((X.tr g).take k0) ∧
      ((X.tr g).take k).countP (issuesTo (Bar.state.loc L (g / L.block))) =
        ((X.tr g).take k0).countP (issuesTo (Bar.state.loc L (g / L.block))) ∧
      okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take k) =
        okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take k0) := by
  have hall : ∀ i si, k0 ≤ i → i < k → At (code L) X g i si → Inv P L X g k0 i si :=
    fun i si h1 h2 hsi => inv_before hpre hX hg h0 hin hI hk h1 h2.le hsi
  have hk0 : k0 ≤ k := entry_le hI
  obtain ⟨ha, hi, hp⟩ := state_untouched (L := L) (g := g)
  exact ⟨frame_ev hpre hX hg ha hk0 hs hall, frame_ev hpre hX hg hi hk0 hs hall,
    frame_ev hpre hX hg hp hk0 hs hall⟩

/-- **The counts on the state mbarrier at the first exit of the phase** are those at the
entry. -/
theorem state_counts_out (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hg : g < L.threads) {k0 j : Nat}
    {s1 : D} (hs1 : At (code L) X g j s1) (ho : Out P L X g k0 j s1)
    (hfirst : ∀ i si, k0 ≤ i → i < j → At (code L) X g i si → Inv P L X g k0 i si) :
    arrivals (Bar.state.loc L (g / L.block)) ((X.tr g).take j) =
        arrivals (Bar.state.loc L (g / L.block)) ((X.tr g).take k0) ∧
      ((X.tr g).take j).countP (issuesTo (Bar.state.loc L (g / L.block))) =
        ((X.tr g).take k0).countP (issuesTo (Bar.state.loc L (g / L.block))) ∧
      okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take j) =
        okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take k0) := by
  obtain ⟨ha, hi, hp⟩ := state_untouched (L := L) (g := g)
  exact ⟨frame_ev hpre hX hg ha ho.2.2.1 hs1 hfirst, frame_ev hpre hX hg hi ho.2.2.1 hs1 hfirst,
    frame_ev hpre hX hg hp ho.2.2.1 hs1 hfirst⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute

end
end

section

public section

/-! # Tools for the protocol exports of the Compute phase

The Compute phase (instructions 2106 to 2944: the tile loop of a compute thread, a thread with
index below 128 in its block) has an invariant `Inv P L X g j0 k s` of the state `s` of the
thread machine before the thread's event `k`, for a thread that was at the phase's entry before
its event `j0` (`Inv.lean`). The contracts of the protocol layer are statements about events.
This file turns the invariant into statements about events; `ExportsProtocol.lean` then states
them field by field.

* `EvAt P L g pos e`: **the event of a position in closed form.** A *position* (`Pos`) is the
  entry or the pair of a tile `t` and an index `n < 268` in the tile's straight line of 268
  events. The event at the entry is the thread's sixth `bar.sync 0`; at positions 0 and 1 the
  polls of the "empty" mbarrier of output stage `t % 2` and of the "full" mbarrier of input
  stage `t % 3`; at 264 the named barrier `bar.sync 8, 128`; at 265 the proxy fence; at 266 and
  267 the arrivals on the "full" output mbarrier and on the "empty" input mbarrier; at a
  position with a memory access the read or the write of the footprint `accOf P L g t n`; at
  the other positions a warp matrix event or undefined behaviour (the operands of a matrix
  instruction are data, which the reference layer does not follow).
  `ev_at`: the event at a followed state of a position is the position's.
* `InvAt P L X g j0 k pos s`: the invariant with its position named (`Inv` is
  `∃ pos, InvAt … pos s`).
* **Earlier states.** `inv_before`: when the invariant holds at `k`, it holds at every followed
  state between the entry `j0` and `k` (the thread has not left the phase in between: the
  number of counted events only grows). `step_back`: the state before a position `n ≥ 3` of a
  tile is at position `n - 1` of the same tile, one event earlier (only a poll can fail, and
  polls are at positions 0 and 1). `back`: the same `d` events earlier. `entry_at`: a state at
  the entry position is the state at `j0`.
* **Ledger readouts** (`cnt_*`): the counts of the classes of events of the ledger before a
  state at a position, in the form the contracts use (`okPolls`, `arrivals`, `countP`), and the
  arithmetic of `uses` (`Protocol/Layout.lean`: `uses n t s` is the number of the tiles before
  `t` that use stage `s` of an `n`-stage pipeline).

Words: an *mbarrier* is one of the eleven 8-byte synchronization objects of a block
(`Protocol.Bar`); a *poll* is an `mbarrier.try_wait`; a *counted* event is any event but a
failed poll; a *followed state* at `k` is the state of the thread's machine before the thread's
event `k` (`At (code L) X g k s`). Everything is in the namespace `Compute.Proto`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute.Proto
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g t : Nat} {e : Event}

/-! ### The sites of the warp matrix events -/

/-- The kind of site is that of a warp matrix event: the second event of an `ldmatrix`, an
`mma.sync`, a `movmatrix`, or the first event of an `stmatrix`. -/
@[expose]
def isMx : SK → Bool
  | .ldMx _ | .mma _ | .mv _ | .st _ => true
  | _ => false

/-- A position between the polls and the named barrier that has no memory access is at a site
of a warp matrix event. -/
theorem mx_pos : ∀ n < 268, 2 ≤ n → n < 264 → (addrOf n).2.2 = 0 → isMx (skOf n) = true := by
  decide +kernel

/-- An event fired at a site of a warp matrix event is a matrix event or undefined
behaviour. -/
theorem fired_matrix {k : Kind} {sk : SK} {s : Site} (h : firedAt k s.kind = true)
    (hat : sk.At s) (hm : isMx sk = true) :
    (∃ op own recv, k = .matrix op own recv) ∨ ∃ f, k = .ub f := by
  cases sk <;> simp only [isMx, Bool.false_eq_true] at hm <;> simp only [SK.At] at hat <;>
    first
      | subst hat
      | (obtain ⟨row, rfl⟩ := hat)
  all_goals
    cases k <;> first
      | exact .inl ⟨_, _, _, rfl⟩
      | exact .inr ⟨_, rfl⟩
      | cases h

/-! ### The event of a position -/

/-- **The event of a position, in closed form**: the sixth `bar.sync 0` at the entry; in tile
`t` the two polls (positions 0 and 1), the named barrier (264), the proxy fence (265), the two
arrivals (266, 267); at a position with a memory access the read, or (at the row write of an
`stmatrix`) the write, of the position's footprint; elsewhere a warp matrix event or undefined
behaviour. -/
@[expose]
def EvAt (P : Params) (L : Launch) (g : Nat) : Pos → Event → Prop
  | .entry, e => e = ⟨1402, .bar 0 none .sync⟩
  | .tile t n, e =>
    if n = 0 then ∃ ok, e = ⟨2144, .wait ((Bar.storeEmpty (stage2 t)).loc L (g / L.block))
      ((t / 2 + 1) % 2) ok true .cta⟩
    else if n = 1 then ∃ ok, e = ⟨2186, .wait ((Bar.loadFull (stage3 t)).loc L (g / L.block))
      (t / 3 % 2) ok true .cta⟩
    else if n = 264 then e = ⟨2913, .bar 8 (some 128) .sync⟩
    else if n = 265 then e = ⟨2914, .fenceProxy (.async (some (.shared .cta))) none⟩
    else if n = 266 then
      e = ⟨2920, .arrive ((Bar.storeFull (stage2 t)).loc L (g / L.block)) 0 1 true .cta⟩
    else if n = 267 then
      e = ⟨2928, .arrive ((Bar.loadEmpty (stage3 t)).loc L (g / L.block)) 0 1 true .cta⟩
    else if (addrOf n).2.2 = 0 then (∃ op own recv, e.kind = .matrix op own recv) ∨
      ∃ f, e.kind = .ub f
    else (∃ bs, e.kind = .rd (accOf P L g t n) bs ∧ isWr (skOf n) = false) ∨
      ∃ bs, e.kind = .wr (accOf P L g t n) bs ∧ isWr (skOf n) = true

theorem evAt_0 : EvAt P L g (.tile t 0) e ↔ ∃ ok, e = ⟨2144,
    .wait ((Bar.storeEmpty (stage2 t)).loc L (g / L.block)) ((t / 2 + 1) % 2) ok true .cta⟩ :=
  Iff.rfl

theorem evAt_1 : EvAt P L g (.tile t 1) e ↔ ∃ ok, e = ⟨2186,
    .wait ((Bar.loadFull (stage3 t)).loc L (g / L.block)) (t / 3 % 2) ok true .cta⟩ := Iff.rfl

theorem evAt_264 : EvAt P L g (.tile t 264) e ↔ e = ⟨2913, .bar 8 (some 128) .sync⟩ := Iff.rfl

theorem evAt_265 : EvAt P L g (.tile t 265) e ↔
    e = ⟨2914, .fenceProxy (.async (some (.shared .cta))) none⟩ := Iff.rfl

theorem evAt_266 : EvAt P L g (.tile t 266) e ↔ e = ⟨2920,
    .arrive ((Bar.storeFull (stage2 t)).loc L (g / L.block)) 0 1 true .cta⟩ := Iff.rfl

theorem evAt_267 : EvAt P L g (.tile t 267) e ↔ e = ⟨2928,
    .arrive ((Bar.loadEmpty (stage3 t)).loc L (g / L.block)) 0 1 true .cta⟩ := Iff.rfl

/-- The event of a position between the polls and the named barrier: a matrix event or
undefined behaviour, or the access of the position. -/
theorem evAt_body {n : Nat} (h2 : 2 ≤ n) (h264 : n < 264) : EvAt P L g (.tile t n) e ↔
    if (addrOf n).2.2 = 0 then (∃ op own recv, e.kind = .matrix op own recv) ∨
      ∃ f, e.kind = .ub f
    else (∃ bs, e.kind = .rd (accOf P L g t n) bs ∧ isWr (skOf n) = false) ∨
      ∃ bs, e.kind = .wr (accOf P L g t n) bs ∧ isWr (skOf n) = true := by
  have e0 : ¬ n = 0 := by omega
  have e1 : ¬ n = 1 := by omega
  have e2 : ¬ n = 264 := by omega
  have e3 : ¬ n = 265 := by omega
  have e4 : ¬ n = 266 := by omega
  have e5 : ¬ n = 267 := by omega
  simp only [EvAt, ite_eq_right e0, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3,
    ite_eq_right e4, ite_eq_right e5]

/-- The positions of a tile: the six control positions, or a position of the body. -/
theorem pos_cases {n : Nat} (hn : n < 268) :
    n = 0 ∨ n = 1 ∨ n = 264 ∨ n = 265 ∨ n = 266 ∨ n = 267 ∨ (2 ≤ n ∧ n < 264) := by omega

/-- An event that is no poll counts. -/
theorem counts_of_kind (h : ∀ m q ok acq sc, e.kind ≠ .wait m q ok acq sc) :
    e.counts = true := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> first | rfl | exact absurd rfl (h _ _ _ _ _)

/-- **Every event of the phase but the two polls counts.** -/
theorem EvAt.counts {pos : Pos} (h : EvAt P L g pos e) (hp : ∀ t n, pos = .tile t n → 2 ≤ n) :
    e.counts = true := by
  cases pos with
  | entry =>
    rw [show e = _ from h]
    rfl
  | tile t n =>
    have h2 := hp t n rfl
    have e0 : ¬ n = 0 := by omega
    have e1 : ¬ n = 1 := by omega
    simp only [EvAt, ite_eq_right e0, ite_eq_right e1] at h
    split_ifs at h
    · rw [h]; rfl
    · rw [h]; rfl
    · rw [h]; rfl
    · rw [h]; rfl
    · rcases h with ⟨op, own, recv, h⟩ | ⟨f, h⟩ <;>
        exact counts_of_kind fun m q ok acq sc hk => by rw [h] at hk; cases hk
    · rcases h with ⟨bs, h, -⟩ | ⟨bs, h, -⟩ <;>
        exact counts_of_kind fun m q ok acq sc hk => by rw [h] at hk; cases hk

/-- **The event at a followed state of a position is the position's event.** -/
theorem ev_at (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    {pos : Pos} {s : D} {k : Nat} (h : RefAt P L g pos s) (hs : At (code L) X g k s)
    (he : X.get (g, k) = some e) : EvAt P L g pos e := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨tt, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hs
  have hfire := site_fires (sounds hpre) hX he hs
  obtain ⟨site, w, p, x⟩ := s
  cases pos with
  | entry =>
    obtain rfl : site = .bar 5 := h.site
    exact ev_entry hc hf
  | tile t n =>
    have hn : n < 268 := h.facts.pos
    have hsite : (skOf n).At site := h.site
    rcases pos_cases hn with rfl | rfl | rfl | rfl | rfl | rfl | ⟨h2, h264⟩
    · obtain rfl : site = .mbarWait 7 := hsite
      exact evAt_0.mpr (ev_pollE hpre h.facts hat hc hf)
    · obtain rfl : site = .mbarWait 8 := hsite
      exact evAt_1.mpr (ev_pollF hpre h.facts hat hc hf)
    · obtain rfl : site = .bar 6 := hsite
      exact evAt_264.mpr (ev_bar8 hpre h.facts hat hc hf)
    · obtain rfl : site = .fenceProxy 2 := hsite
      exact evAt_265.mpr (ev_fence hc hf)
    · obtain rfl : site = .mbarArrive 4 := hsite
      exact evAt_266.mpr (ev_arriveF hpre h.facts hat hc hf)
    · obtain rfl : site = .mbarArrive 5 := hsite
      exact evAt_267.mpr (ev_arriveE hpre hg h.facts hat hc hf)
    · rw [evAt_body h2 h264]
      by_cases ha : (addrOf n).2.2 = 0
      · rw [ite_eq_left ha]
        exact fired_matrix hfire hsite (mx_pos n hn h2 h264 ha)
      · rw [ite_eq_right ha]
        rcases acc_at hpre h.facts hsite hat hc hf ha with ⟨bs, h1, h3⟩ | ⟨j, row, -, h1, h3⟩
        · exact .inl ⟨bs, h1, h3⟩
        · exact .inr ⟨_, h1, h3⟩

/-! ### The invariant with its position named -/

/-- **The invariant of the Compute phase with its position named**: the state `s` before the
thread's event `k` is at the position `pos` with that position's register facts, the ledger of
the first `k` events is the position's, and the counted events since the entry `j0` are the
position's. `Inv P L X g j0 k s` is `∃ pos, InvAt P L X g j0 k pos s`. -/
@[expose]
def InvAt (P : Params) (L : Launch) (X : Execution) (g j0 k : Nat) (pos : Pos) (s : D) :
    Prop :=
  RefAt P L g pos s ∧ ledOf L (g / L.block) ((X.tr g).take k) = led pos ∧ j0 ≤ k ∧
    counted X g j0 k = pos.idx

theorem InvAt.inv {j0 k : Nat} {pos : Pos} {s : D} (h : InvAt P L X g j0 k pos s) :
    Inv P L X g j0 k s := ⟨pos, h⟩

/-- A state of the invariant is a state of a compute thread. -/
theorem refAt_compute {pos : Pos} {s : D} (h : RefAt P L g pos s) : tid g < 128 := by
  cases pos with
  | entry => exact (show Entry P g s from h.facts).compute
  | tile t n => exact (show Tile P L g t n s.w s.p s.x from h.facts).compute

/-- The counted events of a position are fewer than those of the exit. -/
theorem idx_lt {pos : Pos} {s : D} (h : RefAt P L g pos s) :
    pos.idx < 1 + 268 * tilesOf P g := by
  cases pos with
  | entry =>
    simp only [Pos.idx]
    omega
  | tile t n =>
    have h1 : t < tilesOf P g := h.facts.lt
    have h2 : n < 268 := h.facts.pos
    simp only [Pos.idx]
    omega

/-- The counted events since the entry only grow. -/
theorem counted_mono (X : Execution) (g j0 : Nat) {j k : Nat} (h : j ≤ k) :
    counted X g j0 j ≤ counted X g j0 k :=
  ((List.take_sublist_take_left h).drop j0).countP_le

/-- A position is determined by its number of counted events. -/
theorem pos_of_idx {pos pos' : Pos} {s s' : D} (h : RefAt P L g pos s)
    (h' : RefAt P L g pos' s') (hi : pos.idx = pos'.idx) : pos = pos' := by
  cases pos with
  | entry =>
    cases pos' with
    | entry => rfl
    | tile t' n' =>
      simp only [Pos.idx] at hi
      omega
  | tile t n =>
    cases pos' with
    | entry =>
      simp only [Pos.idx] at hi
      omega
    | tile t' n' =>
      have h1 : n < 268 := h.facts.pos
      have h2 : n' < 268 := h'.facts.pos
      simp only [Pos.idx] at hi
      obtain ⟨rfl, rfl⟩ : t = t' ∧ n = n' := by omega
      rfl

/-! ### Earlier states -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads) {j0 k : Nat} {s0 s : D} (h0 : At (code L) X g j0 s0)
  (hin : In P L X g j0 s0) (hk : k ≤ (X.tr g).length) (hs : At (code L) X g k s)
include hpre hX hg h0 hin hk hs

/-- **The invariant holds between the entry and a state of the invariant**: the thread has not
left the phase before `k`, because at the exit it has made more counted events than at any
position. -/
theorem inv_before (hI : Inv P L X g j0 k s) {i : Nat} (hi0 : j0 ≤ i) (hik : i ≤ k) :
    ∃ si, At (code L) X g i si ∧ Inv P L X g j0 i si := by
  obtain ⟨si, hsi⟩ := followed_of_le hs hik
  refine ⟨si, hsi, ?_⟩
  rcases inv_at hpre hX hg h0 hin hi0 (by omega) hsi with h | ⟨j, s1, -, h2, -, -, -, -, hc⟩
  · exact h
  · obtain ⟨pos, hR, -, -, hcnt⟩ := hI
    have h3 := idx_lt hR
    have h4 := counted_mono X g j0 (show j ≤ k by omega)
    omega

omit hg hs in
/-- **A state at the entry position is the state at the entry index**: the event of the entry
state (the sixth `bar.sync 0`) counts. -/
theorem entry_at (hI : InvAt P L X g j0 k .entry s) : k = j0 := by
  obtain ⟨-, -, hjk, hcnt⟩ := hI
  by_contra hne
  have hlt : j0 < k := by omega
  obtain ⟨e0, he0⟩ : ∃ e0, X.get (g, j0) = some e0 :=
    ⟨_, List.getElem?_eq_getElem (show j0 < (X.tr g).length by omega)⟩
  have hev : EvAt P L g .entry e0 := ev_at hpre hX ⟨hin.1.site, hin.1⟩ h0 he0
  have h1 : counted X g j0 (j0 + 1) = 1 := by
    rw [counted_succ (le_refl j0) he0, counted_self, show e0 = _ from hev]
    rfl
  have h2 := counted_mono X g j0 (show j0 + 1 ≤ k by omega)
  have h3 : counted X g j0 k = 0 := hcnt
  omega

/-- **One event back inside a tile**: the state before a state at position `n ≥ 3` of tile `t`
is at position `n - 1` of the same tile, and the event between them leads from the one to the
other. -/
theorem step_back {t n : Nat} (hI : InvAt P L X g j0 k (.tile t n) s) (hn : 3 ≤ n) :
    0 < k ∧ ∃ s' e', At (code L) X g (k - 1) s' ∧
      InvAt P L X g j0 (k - 1) (.tile t (n - 1)) s' ∧ X.get (g, k - 1) = some e' ∧
      Thread.next L g s' e' = some (some s) := by
  obtain ⟨hR, hled, hjk, hcnt⟩ := hI
  have hk0 : j0 < k := by
    rcases Nat.eq_or_lt_of_le hjk with rfl | h
    · rw [counted_self] at hcnt
      simp only [Pos.idx] at hcnt
      omega
    · exact h
  obtain ⟨s', hs', pos', hR', hled', hjk', hcnt'⟩ :=
    inv_before hpre hX hg h0 hin hk hs ⟨_, hR, hled, hjk, hcnt⟩ (show j0 ≤ k - 1 by omega)
      (Nat.sub_le k 1)
  obtain ⟨e', he'⟩ : ∃ e', X.get (g, k - 1) = some e' :=
    ⟨_, List.getElem?_eq_getElem (show k - 1 < (X.tr g).length by omega)⟩
  have hk1 : k - 1 + 1 = k := by omega
  have hsucc := counted_succ hjk' he'
  rw [hk1, hcnt, hcnt'] at hsucc
  have hev := ev_at hpre hX hR' hs' he'
  have hnext : Thread.next L g s' e' = some (some s) := by
    have h := Frame.stateAt_succ (C := code L) he'
    rw [hk1, hs, hs'] at h
    exact h.symm
  have hn268 : n < 268 := hR.facts.pos
  have hpos : pos' = .tile t (n - 1) := by
    cases pos' with
    | entry =>
      simp only [Pos.idx] at hsucc
      split_ifs at hsucc <;> omega
    | tile t' n' =>
      have hn' : n' < 268 := hR'.facts.pos
      by_cases h2 : 2 ≤ n'
      · have hc := hev.counts fun _ _ h => by cases h; exact h2
        rw [hc] at hsucc
        simp only [Pos.idx, ite_true] at hsucc
        obtain ⟨rfl, rfl⟩ : t' = t ∧ n' = n - 1 := by omega
        rfl
      · simp only [Pos.idx] at hsucc
        split_ifs at hsucc <;> omega
  subst hpos
  exact ⟨by omega, s', e', hs', ⟨hR', hled', hjk', hcnt'⟩, he', hnext⟩

/-- **`d` events back inside a tile**: from position `n` of tile `t`, the state `d` events
earlier is at position `n - d`, as long as that is no poll (`d + 2 ≤ n`). -/
theorem back {t n : Nat} (hI : InvAt P L X g j0 k (.tile t n) s) :
    ∀ d, d + 2 ≤ n → d ≤ k ∧ ∃ s', At (code L) X g (k - d) s' ∧
      InvAt P L X g j0 (k - d) (.tile t (n - d)) s' := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨Nat.zero_le _, s, hs, hI⟩
  | succ d ih =>
    intro hd
    obtain ⟨hdk, s', hs', hI'⟩ := ih (by omega)
    obtain ⟨hpos, s'', e', hs'', hI'', -, -⟩ :=
      step_back hpre hX hg h0 hin (show k - d ≤ (X.tr g).length by omega) hs' hI' (by omega)
    have e1 : k - (d + 1) = k - d - 1 := by omega
    have e2 : n - (d + 1) = n - d - 1 := by omega
    rw [e1, e2]
    exact ⟨by omega, s'', hs'', hI''⟩

end

/-! ### Ledger readouts -/

section
variable {c : Nat} {es : List Event}

/-- The ledger at the entry: five `bar.sync 0`, no named barrier, the poll of the state
mbarrier. -/
theorem cnt_entry (hl : ledOf L c es = led .entry) :
    es.countP (Execution.isBarId 0) = 5 ∧ es.countP (Execution.isBarId 8) = 0 ∧
      okPolls (Bar.state.loc L c) es = 1 :=
  ⟨congrArg Led.bar0 hl, congrArg Led.bar8 hl, congrArg Led.pollS hl⟩

variable {t n : Nat} (hl : ledOf L c es = led (.tile t n))
include hl

/-- Six `bar.sync 0` before a state of a tile. -/
theorem cnt_bar0 : es.countP (Execution.isBarId 0) = 6 := congrArg Led.bar0 hl

/-- One named barrier per earlier tile, and the tile's own from position 265 on. -/
theorem cnt_bar8 : es.countP (Execution.isBarId 8) = t + ind 265 n := congrArg Led.bar8 hl

/-- The poll of the state mbarrier (in the startup phase). -/
theorem cnt_state : okPolls (Bar.state.loc L c) es = 1 := congrArg Led.pollS hl

/-- Successful polls of the "empty" mbarrier of output stage `o`. -/
theorem cnt_pe (o : Fin 2) :
    okPolls ((Bar.storeEmpty o).loc L c) es = uses 2 (t + ind 1 n) o.val := by
  fin_cases o
  · exact congrArg Led.pe0 hl
  · exact congrArg Led.pe1 hl

/-- Successful polls of the "full" mbarrier of input stage `s`. -/
theorem cnt_pf (s : Fin 3) :
    okPolls ((Bar.loadFull s).loc L c) es = uses 3 (t + ind 2 n) s.val := by
  fin_cases s
  · exact congrArg Led.pf0 hl
  · exact congrArg Led.pf1 hl
  · exact congrArg Led.pf2 hl

/-- Arrivals on the "full" mbarrier of output stage `o`. -/
theorem cnt_af (o : Fin 2) :
    arrivals ((Bar.storeFull o).loc L c) es = uses 2 (t + ind 267 n) o.val := by
  fin_cases o
  · exact congrArg Led.af0 hl
  · exact congrArg Led.af1 hl

/-- Arrivals on the "empty" mbarrier of input stage `s`. -/
theorem cnt_ae (s : Fin 3) : arrivals ((Bar.loadEmpty s).loc L c) es = uses 3 t s.val := by
  fin_cases s
  · exact congrArg Led.ae0 hl
  · exact congrArg Led.ae1 hl
  · exact congrArg Led.ae2 hl

end

/-- The uses of the stage of tile `t` among the tiles before `t`, and with tile `t`. -/
theorem uses2_self (t : Nat) : uses 2 t (t % 2) = t / 2 := by
  simp only [uses]
  omega

theorem uses2_succ (t : Nat) : uses 2 (t + 1) (t % 2) = t / 2 + 1 := by
  simp only [uses]
  omega

theorem uses3_self (t : Nat) : uses 3 t (t % 3) = t / 3 := by
  simp only [uses]
  omega

theorem uses3_succ (t : Nat) : uses 3 (t + 1) (t % 3) = t / 3 + 1 := by
  simp only [uses]
  omega

/-- More tiles use a stage no less often. -/
theorem uses_mono {n a b : Nat} (s : Nat) (h : a ≤ b) : uses n a s ≤ uses n b s :=
  Nat.div_le_div_right (by omega)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute.Proto

end
end

section

public section

/-! # Exports of the Compute phase: the value layer's contract and the direct safety facts

What the value layer (`Proof/Values`) and the safety facts (`Proof/Top/Wire.lean`) read off
the reference invariant of the Compute phase (instructions 2106 to 2944: the tile loop of the
128 compute threads of a block). Every theorem is about a compute thread `g` and a *followed
state* `s` of its machine before its event `k` (`hσ : At (code L) X g k s`, that is
`Frame.stateAt (code L) X g k = some (some s)`) that satisfies the phase invariant
(`hI : Inv P L X g j0 k s`: the thread was at the phase's entry before its event `j0`). The
phase theorem (`Trace.lean: inv_at`) gives the invariant at every followed state from the entry
to the exit; the assembly supplies it and does the case split over the phases. Hypotheses
besides these: the precondition `hpre`, consistency `hX`, and for three theorems `g <
L.threads` or the entry facts (`In P L X g j0 s0` at a followed state).

**Words.** A *position* is the phase's entry or a pair of a tile `t` and an index `n < 268` in
the straight line of the tile's events (`Inv.lean`). The *ordinal* `WarpMatrix.ordinal X g k`
is the number of warp matrix events among the first `k` events of the thread; the invariant
makes it `182 * t + matOf n` at position `n` of tile `t`. `T = tilesOf P g` is the number of
tiles of the sequence of the thread's block; the value layer writes it `Values.tileCount P L
g` and the top layer `Top.tilesOf P L g` (`tileCount_eq`, `matrixTotal_eq`: the same number
under the precondition). An *accessing* position is one whose event reads or writes memory
(`ExportsValuesAccess.lean`).

## The contract `Values.ComputeRef` (`Proof/Values/Contract.lean`)

| field | theorem here |
|---|---|
| `site` | `site_compute` |
| `count` | `count_compute`, `count_le` (the bound), `count_out` (the exit), `not_exit_compute` |
| `zero` | `zero_compute` |
| `polled` | `polled_compute` |
| `loadRow` | `loadRow_compute` |
| `storeRow` | `storeRow_compute` |
| `scalarLoad` | `scalarLoad_compute` |

`count`: the bound holds at every state of the invariant (`count_le`), the pending state
included (`count_compute`); the equality holds at the phase's exit state (`count_out`); no
`exit` event is fired at a state of the invariant (`not_exit_compute`), so the clause "if the
lane exits" is the Epilogue's, which makes no matrix event.

and the three hypotheses of `Proof/Values/Induction.lean`: `tileBound_compute` (`TileBound`),
`loopExit_out` and `loopExit_compute` (`LoopExit`: at the exit state of the phase; at a later
state at `bar_7` given that no state in between is at a matrix site, which is the Epilogue's
share), `firstLoad_compute` (`FirstLoad`, with the entry facts of the phase as premises).

What the assembly adds for the fields that quantify over every state of a compute thread: a
followed state of a compute thread outside the phase is at no site of the tile loop (no matrix
site, no `matrixLoad`, no `matrixStoreWr`, no load site 159 to 176), and the count of matrix
events is 0 before the phase's entry and unchanged after its exit (`Ref/Kinds/Count.lean`).

One remark on `storeRow`: at the row write of the LAST `stmatrix` of a tile (store 17,
position 263) the instruction's own matrix event is already counted, so `ordinal / 182` is the
tile plus one there. The field holds because the address of that row does not depend on the
tile (`st_stage`).

## The fields of `Top.DirectFacts`

| field | theorem here |
|---|---|
| `memSpaces` | `memSpaces_compute` (every operation of the phase is on shared memory) |
| `sharedFrame` | `sharedFrame_compute` |
| `globalReadFrame`, `writeFrame`, `globalWriteOnce` | vacuous: `memSpaces_compute` |
| `loadFill`, `loadBounds`, `storeBounds` | vacuous: `no_tensor_compute` |
| `matrixShape` | `matrixShape_compute` |
| `matrixCount` | `matrixCount_compute` (the bound), `matrixCount_out` (the exit) |
| `computeNoUb`, control half | `ub_compute`, `next_control` |

`memTouches_compute` says what an operation issued in the phase touches (`Touch`: the footprint
of an accessing position of a tile of the sequence); the phase issues no asynchronous
operation and touches no global byte.

**The control half of `computeNoUb`.** `ub_compute`: an undefined-behaviour event at a state of
the invariant is at an `mma.sync`, at a `movmatrix` or at the first event of an `stmatrix`: the
138 positions of a tile whose instruction reads data registers to build its matrix event (the
template is undefined behaviour exactly when a source register does not hold a 32-bit value:
the value layer's part). It is excluded outright at the other 130 positions and at the entry:
the two polls, the 44 row reads and the 44 matrix events of the `ldmatrix`, the 18 row writes
of the `stmatrix`, the 18 scalar loads, the named barrier, the proxy fence and the two
arrivals. `next_control`: at the entry, the two polls, the named barrier, the fence and the two
arrivals the state after the event is a followed state again (no dead state on the control
side). At the 262 other positions the successor function is dead only on a data condition: an
unknown byte in a row or in a scalar that was read, received bytes that do not rebuild into
values, or the condition of a floating-point run.

The declarations are in the namespace `Ref.Compute.Vals` (the other export files of the phase
have theorems of the same names for their own contracts). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute.Vals
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses)

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g j0 k : Nat} {s : D}
  {e : Event}

/-! ### The names of the other layers, under the precondition -/

/-- The value layer's tile count is the reference layer's. -/
theorem tileCount_eq (hpre : Pre P L mem0) (g : Nat) : Values.tileCount P L g = tilesOf P g := by
  simp only [Values.tileCount, Values.seqOf, tilesOf, seqOf, hpre.block]

/-- The value layer's position of the first gate logit is the reference layer's. -/
theorem gate_eq (hpre : Pre P L mem0) (g : Nat) : Values.gateOff P L g = gate P g := by
  simp only [Values.gateOff, Values.headOf, Values.seqOf, gate, headOf, seqOf, hpre.block]

/-- The top layer's total of matrix events of a compute thread: 182 per tile. -/
theorem matrixTotal_eq (hpre : Pre P L mem0) (hc : tid g < 128) :
    Top.matrixTotal P L g = 182 * tilesOf P g := by
  have hb : g % 192 < 128 := hc
  simp only [Top.matrixTotal, Top.tilesOf, Top.seqOf, tilesOf, seqOf, hpre.block, hb, ↓reduceIte]

/-! ### Tables -/

/-- The value layer's name (`Values.MSite`) of a matrix site of the phase: the second event of
an `ldmatrix`, an `mma.sync`, a `movmatrix`, the first event of an `stmatrix`. -/
@[expose]
def msOf : SK → Option Values.MSite
  | .ldMx j => some (.load j)
  | .mma j => some (.mma j)
  | .mv j => some (.move j)
  | .st j => some (.store j)
  | _ => none

/-- A site of a matrix kind is at the value layer's matrix site of that kind. -/
theorem msOf_at {q : SK} {m : Values.MSite} {site : Site} (h : msOf q = some m)
    (hat : q.At site) : m.At site := by
  cases q <;> simp only [msOf, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> exact hat

/-- **A matrix position** has made fewer than 182 matrix events of its tile, and its site is
the one the value layer's table `ordSites` gives for that number. -/
theorem mat_table : ∀ n < 268, (msOf (skOf n)).isSome = true →
    matOf n < 182 ∧ Values.Gen.ordSites[matOf n]? = msOf (skOf n) := by
  decide +kernel

/-- A tile has 182 matrix events. -/
theorem mat_le : ∀ n < 268, matOf n ≤ 182 := by decide +kernel

/-- **A row read or a scalar load** comes after the tile's two polls and before the tile's last
matrix event. -/
theorem rd_table : ∀ n < 268, kindOf (skOf n) = .matrixLoad ∨ kindOf (skOf n) = .load →
    2 ≤ n ∧ matOf n < 182 := by
  decide +kernel

/-- At an `mma.sync` the register `%r862` (id 1168) is among the registers assigned. -/
theorem mma_table : ∀ n < 268, kindOf (skOf n) = .warpMma → 1168 ∈ regKeys.take (cntOf n) := by
  decide +kernel

/-- **The row write of an `stmatrix`** comes before the tile's last matrix event, or its
address does not depend on the output stage (the last `stmatrix` writes a row of the state
copy after the 182nd matrix event of the tile). -/
theorem st_stage : ∀ j : Fin 18, matOf (skTab.idxOf (.stWr j)) < 182 ∨
    (Values.Gen.storeForms[j.val]?).map (·.2.1) = some 0 := by
  decide +kernel

/-- **The positions by the kind of their event**: an accessing position, one of the six
control positions (the two polls, the named barrier, the fence, the two arrivals), or a matrix
position. -/
theorem kind_table : ∀ n < 268,
    n ∈ accPos ∨ n ∈ [0, 1, 264, 265, 266, 267] ∨ (msOf (skOf n)).isSome = true := by
  decide +kernel

/-- The kinds of the sites of the control positions. -/
@[expose]
def ctlKinds : List SiteKind := [.bar, .mbarWait, .fenceProxy, .mbarArrive]

/-- A position whose site is a barrier, a poll, a fence or an arrival is a control position. -/
theorem ctl_table : ∀ n < 268, kindOf (skOf n) ∈ ctlKinds → n ≤ 1 ∨ 264 ≤ n := by decide +kernel

/-- The second event of the first `ldmatrix` is position 3; position 2 is its first event. -/
theorem first_load : skTab.idxOf (.ldMx 0) = 3 ∧ skOf 2 = .ld 0 := by decide +kernel

/-! ### Readouts of the invariant -/

/-- The site kind of a position, from its site. -/
theorem skOf_of_at {n : Nat} {site : Site} {q : SK} (h : (skOf n).At site)
    (hq : SK.ofSite site = some q) : skOf n = q :=
  Option.some.inj ((SK.at_iff.mp h).symm.trans hq)

/-- **A state of the invariant that is not at the entry's site is at a position of a tile.** -/
theorem tile_of (hI : Inv P L X g j0 k s) (hne : s.site ≠ .bar 5) :
    ∃ t n, n < 268 ∧ t < tilesOf P g ∧ tid g < 128 ∧ RefAt P L g (.tile t n) s ∧
      ledOf L (g / L.block) ((X.tr g).take k) = led (.tile t n) ∧
      counted X g j0 k = 1 + 268 * t + n := by
  obtain ⟨pos, hR, hled, -, hcnt⟩ := hI
  cases pos with
  | entry => exact absurd hR.site hne
  | tile t n => exact ⟨t, n, hR.facts.pos, hR.facts.lt, hR.facts.compute, hR, hled, hcnt⟩

/-- **The matrix events before a position**: 182 per earlier tile and those of the tile. -/
theorem mats_tile {t n : Nat}
    (hled : ledOf L (g / L.block) ((X.tr g).take k) = led (.tile t n)) :
    WarpMatrix.ordinal X g k = 182 * t + matOf n :=
  congrArg Led.mats hled

/-- **The count of matrix events at a state of the invariant** is at most 182 per tile. -/
theorem count_le (hI : Inv P L X g j0 k s) : WarpMatrix.ordinal X g k ≤ 182 * tilesOf P g := by
  obtain ⟨pos, hR, hled, -, -⟩ := hI
  cases pos with
  | entry =>
    have hm : WarpMatrix.ordinal X g k = 0 := congrArg Led.mats hled
    rw [hm]
    exact Nat.zero_le _
  | tile t n =>
    have hn : n < 268 := hR.facts.pos
    have ht : t < tilesOf P g := hR.facts.lt
    have h1 := mat_le n hn
    have h2 := mats_tile hled
    omega

/-- **The count of matrix events at the exit of the phase**: 182 per tile. -/
theorem count_out {j : Nat} {s1 : D} (hO : Out P L X g j0 j s1) :
    WarpMatrix.ordinal X g j = 182 * tilesOf P g :=
  congrArg Led.mats hO.2.1

/-- **A row read or a scalar load of tile `t`**: the tile is the ordinal divided by 182, and
the thread has polled the "full" mbarrier of the tile's input stage successfully `t / 3 + 1`
times (once for each earlier tile of the stage, and for this tile). -/
theorem read_tile {t n : Nat} (hn : n < 268)
    (hq : kindOf (skOf n) = .matrixLoad ∨ kindOf (skOf n) = .load)
    (hled : ledOf L (g / L.block) ((X.tr g).take k) = led (.tile t n)) :
    WarpMatrix.ordinal X g k / 182 = t ∧
      okPolls (Values.fullBar L g t) ((X.tr g).take k) = t / 3 + 1 := by
  obtain ⟨h2, hm⟩ := rd_table n hn hq
  have hmat := mats_tile hled
  refine ⟨by omega, ?_⟩
  have hi : ind 2 n = 1 := by simp only [ind, h2, ↓reduceIte]
  obtain h0 | h1 | h2' : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  · have hf : (⟨t % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := Fin.ext h0
    have hp : okPolls ((Bar.loadFull 0).loc L (g / L.block)) ((X.tr g).take k) =
        uses 3 (t + ind 2 n) 0 := congrArg Led.pf0 hled
    rw [Values.fullBar, hf, hp, hi]
    unfold uses
    omega
  · have hf : (⟨t % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 := Fin.ext h1
    have hp : okPolls ((Bar.loadFull 1).loc L (g / L.block)) ((X.tr g).take k) =
        uses 3 (t + ind 2 n) 1 := congrArg Led.pf1 hled
    rw [Values.fullBar, hf, hp, hi]
    unfold uses
    omega
  · have hf : (⟨t % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 2 := Fin.ext h2'
    have hp : okPolls ((Bar.loadFull 2).loc L (g / L.block)) ((X.tr g).take k) =
        uses 3 (t + ind 2 n) 2 := congrArg Led.pf2 hled
    rw [Values.fullBar, hf, hp, hi]
    unfold uses
    omega

/-- **A state of the invariant at a read of the tile loop** (the first event of an `ldmatrix`,
a scalar load site, or the instruction of an entry of the value layer's `scalarForms`) is at a
position of a tile whose site is a row read or a scalar load. -/
theorem read_site (hI : Inv P L X g j0 k s)
    (hs : (∃ j : Fin 44, s.site = .matrixLoad j) ∨ (∃ i : Fin 178, s.site = .load i) ∨
      ∃ q ∈ Values.Gen.scalarForms, s.site.pc = q.1) :
    ∃ t n, n < 268 ∧ t < tilesOf P g ∧ tid g < 128 ∧ RefAt P L g (.tile t n) s ∧
      ledOf L (g / L.block) ((X.tr g).take k) = led (.tile t n) ∧
      (kindOf (skOf n) = .matrixLoad ∨ kindOf (skOf n) = .load) := by
  have hne : s.site ≠ .bar 5 := by
    intro h5
    rcases hs with ⟨j, h⟩ | ⟨i, h⟩ | ⟨q, hq, h⟩
    · rw [h5] at h
      cases h
    · rw [h5] at h
      cases h
    · rw [h5] at h
      exact sc_entry q hq h.symm
  obtain ⟨t, n, hn, ht, hc, hR, hled, -⟩ := tile_of hI hne
  have hat : (skOf n).At s.site := hR.site
  refine ⟨t, n, hn, ht, hc, hR, hled, ?_⟩
  rcases hs with ⟨j, h⟩ | ⟨i, h⟩ | ⟨q, hq, h⟩
  · left
    rw [← kind_of_at hat, h]
    rfl
  · right
    rw [← kind_of_at hat, h]
    rfl
  · exact .inr (sc_table q hq n hn ((pc_of_at hat).symm.trans h)).1

/-! ### `ComputeRef.count`, `zero`, `polled`; `TileBound` -/

/-- **`ComputeRef.count`, the bound**: a compute lane whose pending state (the state after its
last event) satisfies the invariant has made at most 182 matrix events per tile. -/
theorem count_compute (hpre : Pre P L mem0) (hI : Inv P L X g j0 (X.tr g).length s) :
    (X.tr g).countP isMatrix ≤ 182 * Values.tileCount P L g := by
  have h := count_le hI
  unfold WarpMatrix.ordinal at h
  rw [List.take_length] at h
  rw [tileCount_eq hpre]
  exact h

/-- **`ComputeRef.zero`**: at an `mma.sync` the register `%r862` (id 1168), cleared once per
tile, holds the zero word. -/
theorem zero_compute (hI : Inv P L X g j0 k s) {j : Fin 104} (hs : s.site = .warpMma j) :
    s.w 1168 = Arith32.i32 0 := by
  have hne : s.site ≠ .bar 5 := by
    rw [hs]
    exact fun h => by cases h
  obtain ⟨t, n, hn, ht, hc, hR, hled, -⟩ := tile_of hI hne
  have hat : (skOf n).At s.site := hR.site
  have hq : kindOf (skOf n) = .warpMma := by
    rw [← kind_of_at hat, hs]
    rfl
  have h := hR.facts.regs 1168 (mma_table n hn hq)
  rw [h, rv_1168]
  rfl

/-- **`ComputeRef.polled`**: at a read of the input stage in the tile loop the lane has polled
the "full" mbarrier of its tile's stage successfully `b / 3 + 1` times, `b` its tile. -/
theorem polled_compute (hI : Inv P L X g j0 k s)
    (hs : (∃ j : Fin 44, s.site = .matrixLoad j) ∨
      ∃ sz c ck ws, (s.site.pc, sz, c, ck, ws) ∈ Values.Gen.scalarForms) :
    okPolls (Values.fullBar L g (WarpMatrix.ordinal X g k / 182)) ((X.tr g).take k) =
      WarpMatrix.ordinal X g k / 182 / 3 + 1 := by
  have hs' : (∃ j : Fin 44, s.site = .matrixLoad j) ∨ (∃ i : Fin 178, s.site = .load i) ∨
      ∃ q ∈ Values.Gen.scalarForms, s.site.pc = q.1 := by
    rcases hs with h | ⟨sz, c, ck, ws, h⟩
    · exact .inl h
    · exact .inr (.inr ⟨_, h, rfl⟩)
  obtain ⟨t, n, hn, ht, hc, hR, hled, hq⟩ := read_site hI hs'
  obtain ⟨h1, h2⟩ := read_tile hn hq hled
  rw [h1]
  exact h2

/-- **`Values.TileBound`**: at the first event of an `ldmatrix` and at a scalar load of the
tile loop the lane's tile is below the tile count. -/
theorem tileBound_compute (hpre : Pre P L mem0) (hI : Inv P L X g j0 k s)
    (hs : (∃ j : Fin 44, s.site = .matrixLoad j) ∨
      ∃ i : Fin 178, 159 ≤ i.val ∧ i.val < 177 ∧ s.site = .load i) :
    WarpMatrix.ordinal X g k / 182 < Values.tileCount P L g := by
  have hs' : (∃ j : Fin 44, s.site = .matrixLoad j) ∨ (∃ i : Fin 178, s.site = .load i) ∨
      ∃ q ∈ Values.Gen.scalarForms, s.site.pc = q.1 := by
    rcases hs with h | ⟨i, -, -, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨i, h⟩)
  obtain ⟨t, n, hn, ht, hc, hR, hled, hq⟩ := read_site hI hs'
  obtain ⟨h1, -⟩ := read_tile hn hq hled
  rw [h1, tileCount_eq hpre]
  exact ht

/-- **`Values.LoopExit` at the exit state**: a compute lane at the exit of the phase (the site
`bar_7`, with the exit condition) has made 182 matrix events per tile. -/
theorem loopExit_out (hpre : Pre P L mem0) {j : Nat} {s1 : D} (hO : Out P L X g j0 j s1) :
    WarpMatrix.ordinal X g j = 182 * Values.tileCount P L g := by
  rw [tileCount_eq hpre]
  exact count_out hO

/-! ### Events at a followed state -/

/-- A matrix event has the kind `.matrix`. -/
theorem isMatrix_kind {e : Event} (h : isMatrix e = true) :
    ∃ op own recv, e.kind = .matrix op own recv := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> first
    | exact ⟨_, _, _, rfl⟩
    | cases h

/-- **A thread access or an issued operation is fired at a read, a write or a tensor copy.** -/
theorem access_kind {a : Acc} {κ : SiteKind} (ha : AccessOf e a ∨ AsyncOf e a)
    (hf : firedAt e.kind κ = true) : κ ∈ accKinds := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> first
    | (rcases ha with ha | ha <;> exact ha.elim)
    | (cases κ <;> first
        | decide
        | cases hf)

/-- An event fired at the second event of an `ldmatrix` or at a matrix instruction counts (it
is no failed poll). -/
theorem counts_of_fired {κ : SiteKind} (hf : firedAt e.kind κ = true)
    (hκ : κ ≠ .mbarWait) : e.counts = true := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> first
    | rfl
    | (cases κ <;> first
        | exact absurd rfl hκ
        | cases hf)

/-- An `ldmatrix` with the rule THREAD-MATRIX. -/
@[expose]
def isLd (ins : Instr) : Bool :=
  match ins.op with
  | .matrix i =>
    match i.op with
    | .move m => !m.store && decide (i.rule = some .threadMatrix)
    | _ => false
  | _ => false

/-- What `isLd` says of an instruction. -/
theorem isLd_spec {ins : Instr} (h : isLd ins = true) :
    ∃ i m, ins.op = .matrix i ∧ i.op = .move m ∧ m.store = false ∧
      i.rule = some .threadMatrix := by
  unfold isLd at h
  split at h
  · rename_i i hop
    split at h
    · rename_i m hm
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact ⟨i, m, hop, hm, h.1, h.2⟩
    · cases h
  · cases h

/-- The instruction at the second event of each `ldmatrix` of a tile is an `ldmatrix` with the
rule THREAD-MATRIX. -/
theorem ldMx_table : ∀ n < 268, kindOf (skOf n) = .matrixLoadMx →
    (kernel.code[(siteOf (skOf n)).pc]?).any isLd = true := by
  decide +kernel

private theorem matrixTmpl_move {tt : TState} {i : MatrixInstr} {m : MatrixMove}
    (hb : L.block % 32 = 0) (hr : i.rule = some .threadMatrix) (hop : i.op = .move m) :
    matrixTmpl L g tt i = matrixMoveTmpl L g tt i m := by
  obtain ⟨op, sp, ad, ds, srcs⟩ := i
  dsimp only at hop
  subst hop
  simp only [matrixTmpl, hb, ↓reduceIte, hr]

private theorem matrixMoveTmpl_load_mx {tt : TState} {i : MatrixInstr} {m : MatrixMove}
    (hst : m.store = false) (hs : ¬ (laneOf L g < m.num * m.rows ∧ tt.sub = 0)) :
    matrixMoveTmpl L g tt i m = .matrix (.move m)
      (if laneOf L g < m.num * m.rows then (tt.acc.filterMap valueByte).map some else [])
      (afterMatrix tt 32 i.dsts) := by
  simp only [matrixMoveTmpl, hst, hs, Bool.false_eq_true, ↓reduceIte]

/-- **The second event of an `ldmatrix`** is the matrix event, whatever the registers hold: the
instruction contributes the bytes of the row it read. -/
theorem ev_ldMx {tt : TState} {o : Option TState} {i : MatrixInstr} {m : MatrixMove} {pc : Nat}
    (hb : L.block % 32 = 0) (hrule : i.rule = some .threadMatrix) (hop : i.op = .move m)
    (hst : m.store = false) (hs : tt.sub ≠ 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g tt (.matrix i)) e o) :
    ∃ own recv, e = ⟨pc, .matrix (.move m) own recv⟩ := by
  have hf' : Fires pc (matrixTmpl L g tt i) e o := hf
  rw [matrixTmpl_move hb hrule hop, matrixMoveTmpl_load_mx hst (fun h => hs h.2)] at hf'
  obtain ⟨recv, rfl, -⟩ := hf'
  exact ⟨_, recv, rfl⟩

/-- The instruction indices of the 182 matrix positions of a tile, in order. -/
@[expose]
def matPcs : List Nat :=
  (List.range 268).filterMap fun n =>
    if (msOf (skOf n)).isSome then some (siteOf (skOf n)).pc else none

/-- The matrix positions of a tile are at the matrix instructions of the code, in code order
(`Top.matrixSites`). -/
theorem matPcs_eq : Top.matrixSites.map Prod.fst = matPcs := by decide +kernel

/-- The matrix position with `m` earlier matrix events of the tile is at the `m`-th matrix
instruction. -/
theorem matPc_table : ∀ n < 268, (msOf (skOf n)).isSome = true →
    matPcs[matOf n]? = some (siteOf (skOf n)).pc := by
  decide +kernel

/-- An entry of `Top.matrixSites` is a matrix instruction of the code with its operation. -/
theorem matrixSites_get {m pc : Nat} {op : MatrixOp} (h : Top.matrixSites[m]? = some (pc, op)) :
    ∃ ins i, kernel.code[pc]? = some ins ∧ ins.op = .matrix i ∧ i.op = op := by
  have hmem := List.mem_of_getElem? h
  unfold Top.matrixSites at hmem
  obtain ⟨⟨ins, idx⟩, hx, hy⟩ := List.mem_filterMap.mp hmem
  have hget : kernel.code[idx]? = some ins := List.mem_zipIdx_iff_getElem?.mp hx
  dsimp only at hy
  split at hy
  · rename_i i hop
    cases hy
    exact ⟨ins, i, hget, hop, rfl⟩
  · cases hy

/-- The counted events of a thread since its entry do not decrease. -/
theorem counted_mono {j k : Nat} (hjk : j ≤ k) : counted X g j0 j ≤ counted X g j0 k :=
  ((List.take_sublist_take_left hjk).drop j0).countP_le

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
include hpre hX

/-- **The event at an accessing position** of a state of the invariant (`access_at`, with the
concrete state and the firing fact taken from the execution). -/
theorem acc_event {t n : Nat} (he : X.get (g, k) = some e) (hσ : At (code L) X g k s)
    (hR : RefAt P L g (.tile t n) s) (hn : n ∈ accPos) : AccEv P L g t n s.site e := by
  obtain ⟨site, w, p, x⟩ := s
  obtain ⟨tt, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
  exact access_at hpre hR.facts hR.site hat hc hf hn

/-- **A matrix event at a state of the invariant**: the state is at a matrix position `n` of a
tile `t`, with fewer than 182 matrix events of the tile before it, at the site the value layer
names for that number; the ordinal of the event is `182 * t + matOf n`. -/
theorem matrix_pos {op : MatrixOp} {own recv : List (Option Byte)}
    (he : X.get (g, k) = some e) (hq : e.kind = .matrix op own recv)
    (hσ : At (code L) X g k s) (hI : Inv P L X g j0 k s) :
    ∃ t n m, n < 268 ∧ t < tilesOf P g ∧ tid g < 128 ∧ RefAt P L g (.tile t n) s ∧
      msOf (skOf n) = some m ∧ matOf n < 182 ∧ Values.Gen.ordSites[matOf n]? = some m ∧
      WarpMatrix.ordinal X g k = 182 * t + matOf n := by
  have hP := matrix_site_ind (sounds hpre) hX he hσ hq
    (P := fun site => site ≠ .bar 5 ∧
      ∀ n, (skOf n).At site → (msOf (skOf n)).isSome = true)
    (fun j row => ⟨nofun, fun n h => by rw [skOf_of_at h rfl]; rfl⟩)
    (fun j => ⟨nofun, fun n h => by rw [skOf_of_at h rfl]; rfl⟩)
    (fun j => ⟨nofun, fun n h => by rw [skOf_of_at h rfl]; rfl⟩)
    (fun j => ⟨nofun, fun n h => by rw [skOf_of_at h rfl]; rfl⟩)
  obtain ⟨t, n, hn, ht, hc, hR, hled, -⟩ := tile_of hI hP.1
  have hsome := hP.2 n hR.site
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
  have htab := mat_table n hn hsome
  exact ⟨t, n, m, hn, ht, hc, hR, hm, htab.1, by rw [htab.2, hm], mats_tile hled⟩

/-! ### `ComputeRef.site`, `loadRow`, `storeRow`, `scalarLoad` -/

/-- **`ComputeRef.site`**: before its `N`-th matrix event the machine of a lane is at the
matrix site of ordinal `N % 182`. -/
theorem site_compute {N : Nat} (hN : X.MatrixK (g, k) N) (hσ : At (code L) X g k s)
    (hI : Inv P L X g j0 k s) : (Values.ordSite (N % 182)).At s.site := by
  obtain ⟨⟨e, he, hm⟩, hcnt⟩ := hN
  obtain ⟨op, own, recv, hq⟩ := isMatrix_kind hm
  obtain ⟨t, n, m, hn, ht, hc, hR, hms, hlt, hord, hmat⟩ := matrix_pos hpre hX he hq hσ hI
  have hN' : N = 182 * t + matOf n := hcnt.symm.trans hmat
  have hmod : N % 182 = matOf n := by omega
  have ho : Values.ordSite (N % 182) = m := by
    rw [hmod, Values.ordSite, List.getD_eq_getElem?_getD, hord]
    rfl
  rw [ho]
  exact msOf_at hms hR.site

/-- **`ComputeRef.loadRow`**: at the first event of the `j`-th `ldmatrix` the lane reads the 16
bytes of its row, at the offset `Values.loadOff` of its block's window, for the tile
`ordinal / 182`. -/
theorem loadRow_compute (he : X.get (g, k) = some e) (hσ : At (code L) X g k s)
    (hI : Inv P L X g j0 k s) {j : Fin 44} (hs : s.site = .matrixLoad j) :
    ∃ a bs, e = ⟨s.site.pc, .rd a bs⟩ ∧ a.size = 16 ∧
      a.loc = ⟨.shared, g / L.block,
        P.sharedBase + Values.loadOff j (WarpMatrix.ordinal X g k / 182) (g % L.block)⟩ := by
  obtain ⟨t, n, hn, ht, hc, hR, hled, hq⟩ := read_site hI (.inl ⟨j, hs⟩)
  obtain ⟨hb, -⟩ := read_tile hn hq hled
  have hat : (skOf n).At s.site := hR.site
  have hsk : skOf n = .ld j := skOf_of_at hat (by rw [hs]; rfl)
  have hidx : skTab.idxOf (.ld j) = n := by
    rw [← hsk]
    exact pos_idx n hn
  have hacc : n ∈ accPos := acc_of_kind n hn (by rw [hsk]; exact ld_acc)
  obtain ⟨r, c, sz, ha, hpc, hev⟩ := acc_event hpre hX he hσ hR hacc
  have hlen : j.val < Values.Gen.loadForms.length := j.isLt
  obtain ⟨⟨c0, s0, ws⟩, hlf⟩ : ∃ q, Values.Gen.loadForms[j.val]? = some q :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  have htab := ld_table j
  rw [hidx, hlf] at htab
  obtain ⟨hsz, hval⟩ := posForm_val (P := P) (t := t) hc ha htab
  rcases hev with ⟨bs, -, hkd⟩ | ⟨j', row, hsite, -⟩
  · obtain ⟨pc, kd⟩ := e
    simp only at hpc hkd
    subst hpc hkd
    have hadr : regVal P g t r + c = P.sharedBase +
        Values.loadOff j (WarpMatrix.ordinal X g k / 182) (g % L.block) := by
      rw [hval, hb, block_mod hpre]
      simp only [Form.val, Values.loadOff, hlf]
      omega
    exact ⟨_, bs, rfl, hsz, by rw [hadr]⟩
  · rw [hs] at hsite
    cases hsite

/-- **`ComputeRef.storeRow`**: at the second event of the `j`-th `stmatrix` the lane writes the
16 bytes it received (the bytes `row` carried by the site) to its row, at the offset
`Values.storeOff`. -/
theorem storeRow_compute (he : X.get (g, k) = some e) (hσ : At (code L) X g k s)
    (hI : Inv P L X g j0 k s) {j : Fin 18} {row : List (Option Byte)}
    (hs : s.site = .matrixStoreWr j row) :
    ∃ a, e = ⟨s.site.pc, .wr a row.reduceOption⟩ ∧ a.size = 16 ∧
      a.loc = ⟨.shared, g / L.block,
        P.sharedBase + Values.storeOff j (WarpMatrix.ordinal X g k / 182) (g % L.block)⟩ := by
  have hne : s.site ≠ .bar 5 := by
    rw [hs]
    exact fun h => by cases h
  obtain ⟨t, n, hn, ht, hc, hR, hled, -⟩ := tile_of hI hne
  have hmat := mats_tile hled
  have hat : (skOf n).At s.site := hR.site
  have hsk : skOf n = .stWr j := skOf_of_at hat (by rw [hs]; rfl)
  have hidx : skTab.idxOf (.stWr j) = n := by
    rw [← hsk]
    exact pos_idx n hn
  have hacc : n ∈ accPos := acc_of_kind n hn (by rw [hsk]; exact stWr_acc)
  obtain ⟨r, c, sz, ha, hpc, hev⟩ := acc_event hpre hX he hσ hR hacc
  have hlen : j.val < Values.Gen.storeForms.length := j.isLt
  obtain ⟨⟨c0, s0, ws⟩, hlf⟩ : ∃ q, Values.Gen.storeForms[j.val]? = some q :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  have htab := st_table j
  rw [hidx, hlf] at htab
  obtain ⟨hsz, hval⟩ := posForm_val (P := P) (t := t) hc ha htab
  have hstage := st_stage j
  rw [hidx, hlf] at hstage
  rcases hev with ⟨bs, hnw, -⟩ | ⟨j', row', hsite, hkd⟩
  · rw [hsk] at hnw
    exact absurd rfl hnw
  · rw [hs] at hsite
    obtain ⟨-, rfl⟩ := Site.matrixStoreWr.inj hsite
    obtain ⟨pc, kd⟩ := e
    simp only at hpc hkd
    subst hpc hkd
    have hadr : regVal P g t r + c = P.sharedBase +
        Values.storeOff j (WarpMatrix.ordinal X g k / 182) (g % L.block) := by
      rw [hval, block_mod hpre]
      simp only [Form.val, Values.storeOff, hlf]
      rcases hstage with hlt | hz
      · have hb : WarpMatrix.ordinal X g k / 182 = t := by omega
        rw [hb]
        omega
      · have h0 : s0 = 0 := by simpa using hz
        subst h0
        omega
    exact ⟨_, rfl, hsz, by rw [hadr]⟩

/-- **`ComputeRef.scalarLoad`**: at the instruction of an entry `(pc, sz, c, ck, ws)` of the
value layer's `scalarForms` (the two gate logits, the sixteen decay factors) the lane reads
`sz` bytes of the input stage of its tile, at the listed offset. -/
theorem scalarLoad_compute (he : X.get (g, k) = some e) (hσ : At (code L) X g k s)
    (hI : Inv P L X g j0 k s) {pc sz c ck : Nat} {ws : List Nat}
    (hq : (pc, sz, c, ck, ws) ∈ Values.Gen.scalarForms) (hpc : s.site.pc = pc) :
    ∃ a bs, e = ⟨pc, .rd a bs⟩ ∧ a.size = sz ∧
      a.loc = ⟨.shared, g / L.block, P.sharedBase +
        (c + 18048 * (WarpMatrix.ordinal X g k / 182 % 3) + ck * Values.gateOff P L g +
          Values.bitsOff ws (g % L.block))⟩ := by
  obtain ⟨t, n, hn, ht, hc, hR, hled, hkind⟩ := read_site hI (.inr (.inr ⟨_, hq, hpc⟩))
  obtain ⟨hb, -⟩ := read_tile hn hkind hled
  have hat : (skOf n).At s.site := hR.site
  obtain ⟨hload, htab⟩ : kindOf (skOf n) = .load ∧
      posForm n = some (⟨c, 18048, 0, ck, ws⟩, sz) :=
    sc_table _ hq n hn ((pc_of_at hat).symm.trans hpc)
  have hacc : n ∈ accPos := acc_of_kind n hn (by rw [hload]; exact load_acc)
  obtain ⟨r, c', sz', ha, hpc', hev⟩ := acc_event hpre hX he hσ hR hacc
  obtain ⟨hsz, hval⟩ := posForm_val (P := P) (t := t) hc ha htab
  rcases hev with ⟨bs, -, hkd⟩ | ⟨j', row, hsite, -⟩
  · obtain ⟨pc0, kd⟩ := e
    simp only at hpc' hkd
    subst hkd
    have hpc0 : pc0 = pc := hpc'.trans hpc
    subst hpc0
    have hadr : regVal P g t r + c' = P.sharedBase +
        (c + 18048 * (WarpMatrix.ordinal X g k / 182 % 3) + ck * Values.gateOff P L g +
          Values.bitsOff ws (g % L.block)) := by
      rw [hval, hb, block_mod hpre, gate_eq hpre]
      simp only [Form.val]
      omega
    exact ⟨_, bs, rfl, hsz, by rw [hadr]⟩
  · have hk := kind_of_at hat
    rw [hsite, hload] at hk
    cases hk

/-! ### `Values.FirstLoad`, `Values.LoopExit` -/

/-- **`Values.FirstLoad`**: when the event `k` of a lane exists and the state after it is at
the second event of the first `ldmatrix`, the state before it is at the first event:
positions 2 and 3 of a tile are consecutive. (The event must exist: past the end of the trace
the states at `k` and `k + 1` are the same pending state.) -/
theorem firstLoad_compute (hg : g < L.threads) {s0 d : D} {row : List (Option Byte)}
    (h0 : At (code L) X g j0 s0) (hin : In P L X g j0 s0) (he : X.get (g, k) = some e)
    (hσ : At (code L) X g (k + 1) d) (hI : Inv P L X g j0 (k + 1) d)
    (hs : d.site = .matrixLoadMx 0 row) :
    ∃ d0, At (code L) X g k d0 ∧ d0.site = .matrixLoad 0 := by
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hne : d.site ≠ .bar 5 := by
    rw [hs]
    exact fun h => by cases h
  have hj0 : j0 ≤ k + 1 := hI.choose_spec.2.2.1
  obtain ⟨t, n, hn, ht, hc, hR, hled, hcnt⟩ := tile_of hI hne
  have hat : (skOf n).At d.site := hR.site
  have hsk : skOf n = .ldMx 0 := skOf_of_at hat (by rw [hs]; rfl)
  have hn3 : n = 3 := by
    rw [← pos_idx n hn, hsk]
    exact first_load.1
  subst hn3
  have hjk : j0 ≤ k := by
    rcases Nat.eq_or_lt_of_le hj0 with h | h
    · rw [h, counted_self] at hcnt
      omega
    · omega
  obtain ⟨d0, hd0⟩ := followed_of_le hσ (Nat.le_succ k)
  refine ⟨d0, hd0, ?_⟩
  have hsucc := counted_succ (j0 := j0) hjk he
  rcases inv_at hpre hX hg h0 hin hjk hk.le hd0 with hI0 | ⟨j, s1, h1, h2, h3, h4⟩
  · obtain ⟨pos, hR0, -, -, hcnt0⟩ := hI0
    have hfk := site_fires (sounds hpre) hX he hd0
    cases pos with
    | entry =>
      have : counted X g j0 k = 0 := hcnt0
      split at hsucc <;> omega
    | tile t' n' =>
      have hn' : n' < 268 := hR0.facts.pos
      have hat0 : (skOf n').At d0.site := hR0.site
      have hc0 : counted X g j0 k = 1 + 268 * t' + n' := hcnt0
      by_cases hcounts : e.counts = true
      · simp only [hcounts, ↓reduceIte] at hsucc
        obtain rfl : n' = 2 := by omega
        rw [first_load.2] at hat0
        exact hat0
      · simp only [hcounts, Bool.false_eq_true, ↓reduceIte] at hsucc
        obtain rfl : n' = 3 := by omega
        exfalso
        apply hcounts
        refine counts_of_fired hfk ?_
        rw [kind_of_at hat0, show skOf 3 = .ldMx 0 from hsk]
        exact fun h => by cases h
  · have h5 : counted X g j0 j = 1 + 268 * tilesOf P g := h4.2.2.2
    have h6 := counted_mono (X := X) (g := g) (j0 := j0) (show j ≤ k + 1 by omega)
    omega

/-- **`Values.LoopExit`**: a compute lane at `bar_7` after the phase's entry has made 182
matrix events per tile, when no state between the phase's exit and it is at a matrix site (the
Epilogue's share: after `bar_7` the thread is at the sites of the epilogue). The exit state
itself is `loopExit_out`. -/
theorem loopExit_compute (hg : g < L.threads) {s0 : D} (h0 : At (code L) X g j0 s0)
    (hin : In P L X g j0 s0) (hjk : j0 ≤ k) (hk : k ≤ (X.tr g).length)
    (hσ : At (code L) X g k s) (h7 : s.site = .bar 7)
    (hepi : ∀ j s1, j0 ≤ j → j ≤ k → At (code L) X g j s1 → Out P L X g j0 j s1 →
      ∀ i d, j ≤ i → i < k → At (code L) X g i d → d.site.kind ∉ matrixKinds) :
    WarpMatrix.ordinal X g k = 182 * Values.tileCount P L g := by
  obtain ⟨j, s1, h1, h2, h3, h4⟩ := out_of_bar7 hpre hX hg h0 hin hjk hk hσ h7
  have ht := count_transport_of_state (sounds hpre) hX firedOnly_isMatrix h2 hσ
    (Nat.le_succ k) fun i d hji hik hd => .inl (hepi j s1 h1 h2 h3 h4 i d hji hik hd)
  rw [← loopExit_out hpre h4]
  exact ht

/-! ### Memory: `memSpaces`, `sharedFrame` -/

/-- **What an operation of the phase touches**: the footprint of an accessing position `n` of
a tile `t` of the sequence: `sz` bytes at `regVal P g t r + c` in the window of the thread's
own block, `(r, c, sz)` the position's entry of `addrTab`. -/
@[expose]
def Touch (P : Params) (L : Launch) (g : Nat) (a : Acc) : Prop :=
  ∃ t n r c sz, t < tilesOf P g ∧ tid g < 128 ∧ n ∈ accPos ∧ addrTab[n]? = some (r, c, sz) ∧
    a = { loc := ⟨.shared, g / L.block, regVal P g t r + c⟩, size := sz }

omit hX in
/-- **A touched footprint is in the data part of the window of the thread's own block**: shared
memory, the block of the thread, the first 95104 bytes. -/
theorem touch_frame {a : Acc} (h : Touch P L g a) :
    a.loc.space = .shared ∧ a.loc.cta = g / L.block ∧ P.sharedBase ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ P.sharedBase + 95104 := by
  obtain ⟨t, n, r, c, sz, ht, hc, hn, ha, rfl⟩ := h
  have hfr := addr_frame hpre hc (t := t) hn ha
  exact ⟨rfl, rfl, hfr.1, hfr.2⟩

/-- **What an event of the phase accesses or issues an access of**: the event of an accessing
position, with its footprint. The phase issues no asynchronous operation. -/
theorem touch_compute {a : Acc} (he : X.get (g, k) = some e) (hσ : At (code L) X g k s)
    (hI : Inv P L X g j0 k s) (ha : AccessOf e a ∨ AsyncOf e a) : Touch P L g a := by
  have hκ := access_kind ha (site_fires (sounds hpre) hX he hσ)
  have hne : s.site ≠ .bar 5 := by
    intro h5
    rw [h5] at hκ
    revert hκ
    decide
  obtain ⟨t, n, hn, ht, hc, hR, hled, -⟩ := tile_of hI hne
  have hat : (skOf n).At s.site := hR.site
  rw [kind_of_at hat] at hκ
  have hacc := acc_of_kind n hn hκ
  obtain ⟨r, c, sz, hadr, -, hev⟩ := acc_event hpre hX he hσ hR hacc
  obtain ⟨pc, kd⟩ := e
  rcases hev with ⟨bs, -, hkd⟩ | ⟨j, row, -, hkd⟩
  · simp only at hkd
    subst hkd
    rcases ha with ha | ha
    · exact ⟨t, n, r, c, sz, ht, hc, hacc, hadr, ha⟩
    · exact ha.elim
  · simp only at hkd
    subst hkd
    rcases ha with ha | ha
    · exact ⟨t, n, r, c, sz, ht, hc, hacc, hadr, ha⟩
    · exact ha.elim

/-- **What a memory operation issued in the phase touches** (`Execution.MemTouches`: thread
accesses, `nc` reads and the stages of asynchronous operations, pending or performed). -/
theorem memTouches_compute {r : AsyncCopy.Ref} {a : Acc} (hr : r.issuer = (g, k))
    (ht : X.MemTouches r a) (hσ : At (code L) X g k s) (hI : Inv P L X g j0 k s) :
    Touch P L g a := by
  rcases ht with ⟨w, hi⟩ | ⟨i, bs, hri, pc, hnc⟩
  · obtain ⟨e, he, ha⟩ := Protocol.intent_issuer hi
    rw [hr] at he
    exact touch_compute hpre hX he hσ hI ha
  · subst hri
    have hi : i = (g, k) := hr
    subst hi
    exact touch_compute hpre hX hnc hσ hI (.inl rfl)

/-- **`DirectFacts.memSpaces` for the Compute phase**: every operation is on shared memory
(none on global memory: the fields `globalReadFrame`, `writeFrame` and `globalWriteOnce` are
vacuous for the phase). -/
theorem memSpaces_compute {r : AsyncCopy.Ref} {a : Acc} (hr : r.issuer = (g, k))
    (ht : X.MemTouches r a) (hσ : At (code L) X g k s) (hI : Inv P L X g j0 k s) :
    a.loc.space = .shared :=
  (touch_frame hpre (memTouches_compute hpre hX hr ht hσ hI)).1

/-- **`DirectFacts.sharedFrame` for the Compute phase**: every access is in the first 98304
bytes (in fact the first 95104: the state copy, the input stages and the output stages) of the
window of the issuing thread's own block. -/
theorem sharedFrame_compute {r : AsyncCopy.Ref} {a : Acc} (hr : r.issuer = (g, k))
    (ht : X.MemTouches r a) (hσ : At (code L) X g k s) (hI : Inv P L X g j0 k s) :
    a.loc.cta = g / L.block ∧ P.sharedBase ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ P.sharedBase + 98304 := by
  obtain ⟨-, h1, h2, h3⟩ := touch_frame hpre (memTouches_compute hpre hX hr ht hσ hI)
  exact ⟨h1, h2, by omega⟩

/-- **No tensor copy is issued at a state of the invariant**: the fields `loadFill`,
`loadBounds` and `storeBounds` of `DirectFacts` are vacuous for the phase. -/
theorem no_tensor_compute (he : X.get (g, k) = some e) (hσ : At (code L) X g k s)
    (hI : Inv P L X g j0 k s) :
    (∀ al sp, e.kind ≠ .tensorIssue al sp) ∧ ∀ al sp, e.kind ≠ .tensorStore al sp := by
  have hfk := site_fires (sounds hpre) hX he hσ
  have hne : s.site.kind ≠ .tensorCopy := by
    obtain ⟨pos, hR, -⟩ := hI
    cases pos with
    | entry =>
      have h5 : s.site = .bar 5 := hR.site
      rw [h5]
      exact fun h => by cases h
    | tile t n =>
      have hat : (skOf n).At s.site := hR.site
      rw [kind_of_at hat]
      cases skOf n <;> exact fun h => by cases h
  constructor
  · intro al sp hk
    rw [hk] at hfk
    cases hκ : s.site.kind <;> rw [hκ] at hfk <;> first
      | exact hne hκ
      | cases hfk
  · intro al sp hk
    rw [hk] at hfk
    cases hκ : s.site.kind <;> rw [hκ] at hfk <;> first
      | exact hne hκ
      | cases hfk

/-! ### The matrix schedule: `matrixShape`, `matrixCount` -/

/-- **`DirectFacts.matrixShape` for the Compute phase**: a matrix event at a state of the
invariant is at the matrix instruction of the code whose number is the event's ordinal modulo
182, and has that instruction's operation. -/
theorem matrixShape_compute {pc : Nat} {op : MatrixOp} {own recv : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .matrix op own recv⟩) (hσ : At (code L) X g k s)
    (hI : Inv P L X g j0 k s) :
    Top.matrixSites[((X.tr g).take k).countP isMatrix % 182]? = some (pc, op) := by
  obtain ⟨t, n, m, hn, ht, hc, hR, hms, hlt, hord, hmat⟩ := matrix_pos hpre hX he rfl hσ hI
  have hmat' : ((X.tr g).take k).countP isMatrix = 182 * t + matOf n := hmat
  have hmod : ((X.tr g).take k).countP isMatrix % 182 = matOf n := by omega
  rw [hmod]
  have hat : (skOf n).At s.site := hR.site
  have hsome : (msOf (skOf n)).isSome = true := by rw [hms]; rfl
  have hpcs := matPc_table n hn hsome
  rw [← matPcs_eq, List.getElem?_map, ← pc_of_at hat] at hpcs
  obtain ⟨⟨pc', op'⟩, hget, hpc'⟩ := Option.map_eq_some_iff.mp hpcs
  dsimp only at hpc'
  subst hpc'
  obtain ⟨ins', i, hcode, hop, hiop⟩ := matrixSites_get hget
  obtain ⟨tt, ins, o, hatD, -, hcd, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
  obtain rfl : ins' = ins := Option.some.inj (hcode.symm.trans hcd)
  rw [hop] at hf
  have hf' : Fires s.site.pc (matrixTmpl L g tt i) ⟨pc, .matrix op own recv⟩ o := hf
  have hopq := matrix_op hf' rfl
  have hpc : pc = s.site.pc := Frame.event_pc (sounds hpre) hX he hσ
  rw [hget, hpc, hopq, hiop]

omit hX in
/-- **`DirectFacts.matrixCount` for the Compute phase, the bound**: a compute thread whose
pending state satisfies the invariant has made at most `Top.matrixTotal` matrix events. -/
theorem matrixCount_compute (hI : Inv P L X g j0 (X.tr g).length s) :
    (X.tr g).countP isMatrix ≤ Top.matrixTotal P L g := by
  have hc : tid g < 128 := by
    obtain ⟨pos, hR, -⟩ := hI
    cases pos with
    | entry => exact hR.facts.compute
    | tile t n => exact hR.facts.compute
  have h := count_compute hpre hI
  rw [tileCount_eq hpre] at h
  rw [matrixTotal_eq hpre hc]
  exact h

omit hX in
/-- **`DirectFacts.matrixCount` for the Compute phase, at the exit**: a compute thread at the
exit of the phase has made exactly `Top.matrixTotal` matrix events. The Epilogue carries the
equality to the thread's `exit` event (it makes no matrix event). -/
theorem matrixCount_out {j : Nat} {s1 : D} (hO : Out P L X g j0 j s1) :
    ((X.tr g).take j).countP isMatrix = Top.matrixTotal P L g := by
  rw [matrixTotal_eq hpre hO.1.compute]
  exact count_out hO

/-- **No `exit` event at a state of the invariant**: the thread exits in the Epilogue (the
clause "if the thread exits" of `matrixCount` and of `ComputeRef.count` is the Epilogue's). -/
theorem not_exit_compute {pc : Nat} (he : X.get (g, k) = some ⟨pc, .exit⟩)
    (hσ : At (code L) X g k s) (hI : Inv P L X g j0 k s) : False := by
  obtain ⟨j, hs⟩ := exit_site (sounds hpre) hX he hσ rfl
  have hne : s.site ≠ .bar 5 := by
    rw [hs]
    exact fun h => by cases h
  obtain ⟨t, n, hn, ht, hc, hR, hled, -⟩ := tile_of hI hne
  have hat : (skOf n).At s.site := hR.site
  have h := SK.at_iff.mp hat
  rw [hs] at h
  cases h

/-! ### Undefined behaviour and dead states: the control half of `computeNoUb` -/

/-- **An undefined-behaviour event at a state of the invariant** is at an `mma.sync`, at a
`movmatrix` or at the first event of an `stmatrix`: the instructions that read data registers
to build their matrix event (the value layer shows that those registers hold 32-bit values).
At the entry, the polls, the row reads, the second events of the `ldmatrix`, the row writes,
the scalar loads, the named barrier, the fence and the arrivals the event is never undefined
behaviour. -/
theorem ub_compute (hg : g < L.threads) {pc : Nat} {f : Fault}
    (he : X.get (g, k) = some ⟨pc, .ub f⟩) (hσ : At (code L) X g k s)
    (hI : Inv P L X g j0 k s) :
    (∃ j, s.site = .warpMma j) ∨ (∃ j, s.site = .matrixMove j) ∨
      ∃ j, s.site = .matrixStore j := by
  obtain ⟨pos, hR, -, -, -⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain ⟨tt, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
  cases pos with
  | entry =>
    obtain rfl : site = .bar 5 := hR.site
    cases ev_entry hc hf
  | tile t n =>
    have hn : n < 268 := hR.facts.pos
    have hs : (skOf n).At site := hR.site
    have hT : Tile P L g t n w p x := hR.facts
    rcases kind_table n hn with hacc | hctl | hmat
    · obtain ⟨r, c, sz, -, -, hev⟩ := access_at hpre hT hs hat hc hf hacc
      rcases hev with ⟨bs, -, hk⟩ | ⟨j, row, -, hk⟩ <;> cases hk
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hctl
      rcases hctl with rfl | rfl | rfl | rfl | rfl | rfl
      · obtain rfl : site = .mbarWait 7 := hs
        obtain ⟨ok, h⟩ := ev_pollE hpre hT hat hc hf
        cases h
      · obtain rfl : site = .mbarWait 8 := hs
        obtain ⟨ok, h⟩ := ev_pollF hpre hT hat hc hf
        cases h
      · obtain rfl : site = .bar 6 := hs
        cases ev_bar8 hpre hT hat hc hf
      · obtain rfl : site = .fenceProxy 2 := hs
        cases ev_fence hc hf
      · obtain rfl : site = .mbarArrive 4 := hs
        cases ev_arriveF hpre hT hat hc hf
      · obtain rfl : site = .mbarArrive 5 := hs
        cases ev_arriveE hpre hg hT hat hc hf
    · cases hsk : skOf n with
      | ldMx j =>
        exfalso
        have hkind : kindOf (skOf n) = .matrixLoadMx := by rw [hsk]; rfl
        have hld := ldMx_table n hn hkind
        rw [← pc_of_at hs, hc] at hld
        obtain ⟨i, m, hop, hmv, hst, hrule⟩ := isLd_spec hld
        rw [hsk] at hs
        obtain ⟨row, rfl⟩ := hs
        have hsub : tt.sub = 1 := hat.2.1
        rw [hop] at hf
        obtain ⟨own, recv, h⟩ := ev_ldMx (by rw [hpre.block]) hrule hmv hst
          (by rw [hsub]; exact Nat.one_ne_zero) hf
        cases h
      | mma j =>
        rw [hsk] at hs
        exact .inl ⟨j, hs⟩
      | mv j =>
        rw [hsk] at hs
        exact .inr (.inl ⟨j, hs⟩)
      | st j =>
        rw [hsk] at hs
        exact .inr (.inr ⟨j, hs⟩)
      | wait j => rw [hsk] at hmat; cases hmat
      | ld j => rw [hsk] at hmat; cases hmat
      | stWr j => rw [hsk] at hmat; cases hmat
      | load j => rw [hsk] at hmat; cases hmat
      | bar j => rw [hsk] at hmat; cases hmat
      | fence j => rw [hsk] at hmat; cases hmat
      | arrive j => rw [hsk] at hmat; cases hmat

/-- **No dead state on the control side**: after the event of a state of the invariant at a
barrier, a poll, the proxy fence or an arrival (the entry and the six control positions of a
tile) the machine follows the thread at a state again. -/
theorem next_control (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : At (code L) X g k s) (hI : Inv P L X g j0 k s) (hs : s.site.kind ∈ ctlKinds) :
    ∃ s', At (code L) X g (k + 1) s' := by
  obtain ⟨pos, hR, -, -, -⟩ := hI
  obtain ⟨tt, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
  have hctl : pos.control := by
    cases pos with
    | entry => trivial
    | tile t n =>
      have hat' : (skOf n).At s.site := hR.site
      rw [kind_of_at hat'] at hs
      exact ctl_table n hR.facts.pos hs
  obtain ⟨s', hs'⟩ := ok_control hpre hg hR hctl hat hc hf
  refine ⟨s', ?_⟩
  show Frame.stateAt (code L) X g (k + 1) = some (some s')
  rw [Frame.stateAt_succ he, hσ]
  exact hs'

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute.Vals

end
end

section

public section

/-! # Compute phase: its share of the contracts of the protocol layer

The protocol layer (`Proof/Protocol/`) asks the thread layer for facts about the events of the
threads, bundled in contract structures. This file proves the part of each contract that is
about the events of a compute thread (thread index below 128 in its block) in the tile loop
(the Compute phase, instructions 2106 to 2944, and the `bar.sync 0` at 1402 that enters it).

**Shape of every theorem.** The event is `X.get (g, k) = some e`, at a followed state `s` of the
thread's machine (`hs : At (code L) X g k s`) that satisfies the phase invariant
(`hI : Inv P L X g j0 k s`; `j0` is the trace position at which the thread was at the phase's
entry). The conclusion is the contract field's. A theorem that needs an earlier event of the
thread (the fence before an arrival, the row writes before an arrival, the bytes of a row, the
barrier schedule) also takes the entry: a followed state `s0` at `j0` with the entry condition
(`h0 : At (code L) X g j0 s0`, `hin : In P L X g j0 s0`). The assembly supplies `Inv` for every
state of the phase (`Trace.lean: inv_at`) and does the case split over the phases. A field
whose event a compute thread never makes in the tile loop (an arrival on a "full" input
mbarrier, a tensor load, …) is stated with the field's conclusion and proved from the absurd
hypothesis, so that it is used in the same way.

Words: an *mbarrier* is one of the eleven 8-byte synchronization objects of a block
(`Protocol.Bar`: `loadFull s`, `loadEmpty s` for the three input stages, `storeFull o`,
`storeEmpty o` for the two output stages, `state`); a *poll* is an `mbarrier.try_wait`; tile `t`
of a block uses input stage `t % 3` and output stage `t % 2`; `T = tilesOf P g` is the number of
tiles of the block's sequence (`ctaTiles P (g / L.block)` in the protocol layer:
`ctaTiles_eq`).

## By contract field

| contract field | theorem here |
|---|---|
| `BarFacts.shape` | `bar_shape` |
| `BarFacts.bar0_pc`, `bar8_pc` | `bar0_pc`, `bar8_pc` |
| `BarFacts.sched` | `bar_sched` (hypothesis `hB`: five barrier events before the entry) |
| `BarFacts.bar0_le`, `bar8_le`, for a thread still in the phase | `bar0_le`, `bar8_le` |
| `BarFacts.bar0_exit`, `bar8_exit` | no exit in the phase (`no_exit`); `exit_counts` |
| `InitFacts.use_ev` | `use_ev`; no initialization in the phase (`no_mbInit`) |
| `LoadFacts.full_poll`, `empty_arrive` | `load_full_poll`, `load_empty_arrive` |
| `LoadFacts.full_arrive`, `empty_poll` | `load_full_arrive`, `load_empty_poll` (no such event) |
| `LoadFacts.full_issue`, `no_tensor_empty`, `StoreFacts.no_tensor` | `no_tensorIssue` |
| `LoadFacts.in_fence` | `in_fence` |
| `StoreFacts.full_arrive`, `empty_poll` | `store_full_arrive`, `store_empty_poll` |
| `StoreFacts.full_poll`, `empty_arrive` | `store_full_poll`, `store_empty_arrive` (no such event) |
| `StoreFacts.out_fence` | `out_fence` |
| `StateFacts.arrive`, `poll`, `issue` | `no_state`: no event names the state mbarrier |
| `StateAccFacts.phase` | `stateAcc_phase` |
| `StateAccFacts.owner` | `stateAcc_owner` (two threads in the phase), from `stateAcc_own` |
| the premise `hrow` of `StateAccFacts.acc_read` | `stateAcc_row` (a whole 16-byte row) |
| `LifeFacts.state_polled` | `state_polled`; from the exit on: `exit_state_polled` |
| `LifeFacts.full_polled`, `UnionFacts.polled` | `union_polled` (in the phase), `exit_polled` |
| `UnionFacts.thread`, classes `input` and `output` | `union_thread` |
| `UnionFacts.load`, `store`, `StoreCover.store_in` | `no_tensorIssue`, `no_tensorStore` |
| `UnionFacts.bar_fence` | `bar_fence` (hypothesis `hF`: the fence before the entry) |
| `StoreCover.out_cover` | `out_cover` |
| `StoreCover.matrix_len` | `matrix_len` |
| `StoreCover.out_lt` | `outOwner_lt` |
| `SafetyFacts.mbarFrame` (an mbarrier of the thread's block) | `mbar_own`, `mbar_compute` |
| the frame of the writes | `wr_shared` (a write of the phase is to shared memory) |

The basis of all of them: `event_at` (the event at a state of the invariant is the closed-form
event `EvAt` of the state's position, `ExportsProtocolLib.lean`), and by kind of event
`kinds_compute`, `bar_compute`, `wait_compute`, `arrive_compute`, `access_compute`.

The last section restates the facts in the exact form of the three structures `ComputeOwes` of
the assembly (`Ref/Assembly/FactsABase.lean`, `FactsB.lean`, `BuffersLib.lean`), one theorem per
field (`owes_*`).

## The owner functions

`outOwner P l`: the compute thread (its index in the block) that writes the byte `l` of an
output buffer: `32 * (x / 1024) + x % 512 / 16` for the byte at offset `x` of the buffer (each
warp owns 1024 bytes of it, in which each lane writes two 16-byte rows 512 bytes apart). It is
the expression of `Assembly.outOwner`, so the two are equal by `rfl`. `accOwner L l`: the
compute thread that reads and rewrites the byte `l` of the bfloat16 state copy in the tile loop.

## What the assembly adds

1. `bar_sched` and `exit_bars` take `hB`: the first `j0` events of the thread have exactly five
   barrier events. The phase's entry condition only says that five of them are `bar.sync 0`.
2. `bar_fence` takes `hF`: the event before the entry is the proxy fence (instruction 1401,
   the last event of the phase before); `bar0_index` says that the `bar.sync 0` of the phase is
   the event at the entry index `j0`.
3. The fields about a thread's whole trace (`bar0_le`, `bar8_le`, the exits) need the Epilogue
   for a thread that has left the phase: `exit_counts`, `exit_bars`, `exit_polled` give the
   counts at the phase's exit, which is the Epilogue's entry, and `exit_first` says that the
   exit state is the first one.

Everything is in the namespace `Compute.Proto`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute.Proto
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses computeThread loadLeader storeLeader bar0Before
  bar0Pcs barSched InShared InStateAcc InInput InOutput InUnion ctaTiles Owners ThreadClass)

noncomputable section
set_option linter.unusedVariables false
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat} {e : Event}

/-! ### The owner functions -/

/-- **The compute thread that writes a byte of an output buffer** (its index in the block): for
the byte at offset `x` of its 4096-byte buffer, `32 * (x / 1024) + x % 512 / 16` (warp
`x / 1024`, lane `x % 512 / 16`). The two output buffers start at offset 86912 of the block's
shared window. This is the function to take as `Owners.out`; it is the same expression as
`Assembly.outOwner`. -/
@[expose]
def outOwner (P : Params) (l : Loc) : Nat :=
  32 * ((l.addr - (P.sharedBase + 86912)) % 4096 / 1024) +
    (l.addr - (P.sharedBase + 86912)) % 4096 % 512 / 16

/-- **The compute thread that accesses a byte of the bfloat16 state copy in the tile loop**
(its index in the block): the bytes 0 to 32767 of the block's shared window are 16-byte rows,
and each lane reads and rewrites sixteen of them. -/
@[expose]
def accOwner (L : Launch) (l : Loc) : Nat :=
  32 * ((l.addr - L.sharedBase) % 2048 / 512) + 16 * ((l.addr - L.sharedBase) % 256 / 128) +
    8 * ((l.addr - L.sharedBase) % 4096 / 2048) + (l.addr - L.sharedBase) % 128 / 16

/-- `StoreCover.out_lt`: the owner of a byte of an output buffer is a compute thread. -/
theorem outOwner_lt (P : Params) (l : Loc) : outOwner P l < 128 := by
  unfold outOwner
  omega

/-! ### The events of a position, by kind -/

/-- **A barrier event** is the `bar.sync 0` of the entry (instruction 1402) or the named barrier
`bar.sync 8, 128` of a tile (instruction 2913, position 264). -/
theorem EvAt.bar {pos : Pos} {pc id : Nat} {cnt : Option Nat} {mode : BarMode}
    (h : EvAt P L g pos ⟨pc, .bar id cnt mode⟩) :
    (pos = .entry ∧ pc = 1402 ∧ id = 0 ∧ cnt = none ∧ mode = .sync) ∨
      ∃ t, pos = .tile t 264 ∧ pc = 2913 ∧ id = 8 ∧ cnt = some 128 ∧ mode = .sync := by
  cases pos with
  | entry =>
    cases h
    exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  | tile t n =>
    simp only [EvAt] at h
    split_ifs at h
    · obtain ⟨ok, h⟩ := h
      cases h
    · obtain ⟨ok, h⟩ := h
      cases h
    · cases h
      subst_vars
      exact .inr ⟨t, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
    · cases h
    · cases h
    · rcases h with ⟨op, own, recv, h⟩ | ⟨f, h⟩ <;> cases h
    · rcases h with ⟨bs, h, -⟩ | ⟨bs, h, -⟩ <;> cases h

/-- **A poll** is the acquiring poll of the "empty" mbarrier of the tile's output stage
(instruction 2144, position 0) or of the "full" mbarrier of the tile's input stage (2186,
position 1), with the parity of the tile's use of the stage. -/
theorem EvAt.wait {pos : Pos} {pc q : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (h : EvAt P L g pos ⟨pc, .wait m q ok acq sc⟩) :
    acq = true ∧ sc = .cta ∧ ∃ t,
      (pos = .tile t 0 ∧ pc = 2144 ∧ m = (Bar.storeEmpty (stage2 t)).loc L (g / L.block) ∧
        q = (t / 2 + 1) % 2) ∨
      (pos = .tile t 1 ∧ pc = 2186 ∧ m = (Bar.loadFull (stage3 t)).loc L (g / L.block) ∧
        q = t / 3 % 2) := by
  cases pos with
  | entry => cases h
  | tile t n =>
    simp only [EvAt] at h
    split_ifs at h
    · obtain ⟨ok', h⟩ := h
      cases h
      subst_vars
      exact ⟨rfl, rfl, t, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨ok', h⟩ := h
      cases h
      subst_vars
      exact ⟨rfl, rfl, t, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · cases h
    · cases h
    · cases h
    · cases h
    · rcases h with ⟨op, own, recv, h⟩ | ⟨f, h⟩ <;> cases h
    · rcases h with ⟨bs, h, -⟩ | ⟨bs, h, -⟩ <;> cases h

/-- **An arrival** is one release arrival without transaction bytes on the "full" mbarrier of
the tile's output stage (instruction 2920, position 266) or on the "empty" mbarrier of the
tile's input stage (2928, position 267). -/
theorem EvAt.arrive {pos : Pos} {pc tx cnt : Nat} {m : Loc} {rel : Bool} {sc : MbarScope}
    (h : EvAt P L g pos ⟨pc, .arrive m tx cnt rel sc⟩) :
    tx = 0 ∧ cnt = 1 ∧ rel = true ∧ sc = .cta ∧ ∃ t,
      (pos = .tile t 266 ∧ pc = 2920 ∧ m = (Bar.storeFull (stage2 t)).loc L (g / L.block)) ∨
      (pos = .tile t 267 ∧ pc = 2928 ∧ m = (Bar.loadEmpty (stage3 t)).loc L (g / L.block)) := by
  cases pos with
  | entry => cases h
  | tile t n =>
    simp only [EvAt] at h
    split_ifs at h
    · obtain ⟨ok', h⟩ := h
      cases h
    · obtain ⟨ok', h⟩ := h
      cases h
    · cases h
    · cases h
    · cases h
      subst_vars
      exact ⟨rfl, rfl, rfl, rfl, t, .inl ⟨rfl, rfl, rfl⟩⟩
    · cases h
      subst_vars
      exact ⟨rfl, rfl, rfl, rfl, t, .inr ⟨rfl, rfl, rfl⟩⟩
    · rcases h with ⟨op, own, recv, h⟩ | ⟨f, h⟩ <;> cases h
    · rcases h with ⟨bs, h, -⟩ | ⟨bs, h, -⟩ <;> cases h

/-- **A read** is the read of the footprint of a position with a memory access that is no row
write. -/
theorem EvAt.rd {pos : Pos} {pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (h : EvAt P L g pos ⟨pc, .rd a bs⟩) :
    ∃ t n, pos = .tile t n ∧ (addrOf n).2.2 ≠ 0 ∧ a = accOf P L g t n ∧
      isWr (skOf n) = false := by
  cases pos with
  | entry => cases h
  | tile t n =>
    simp only [EvAt] at h
    split_ifs at h
    · obtain ⟨ok', h⟩ := h
      cases h
    · obtain ⟨ok', h⟩ := h
      cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · rcases h with ⟨op, own, recv, h⟩ | ⟨f, h⟩ <;> cases h
    · rename_i ha
      rcases h with ⟨bs', h, hw⟩ | ⟨bs', h, -⟩
      · cases h
        exact ⟨t, n, rfl, ha, rfl, hw⟩
      · cases h

/-- **A write** is the write of the footprint of a row-write position (the second event of an
`stmatrix`). -/
theorem EvAt.wr {pos : Pos} {pc : Nat} {a : Acc} {bs : List Byte}
    (h : EvAt P L g pos ⟨pc, .wr a bs⟩) :
    ∃ t n, pos = .tile t n ∧ (addrOf n).2.2 ≠ 0 ∧ a = accOf P L g t n ∧
      isWr (skOf n) = true := by
  cases pos with
  | entry => cases h
  | tile t n =>
    simp only [EvAt] at h
    split_ifs at h
    · obtain ⟨ok', h⟩ := h
      cases h
    · obtain ⟨ok', h⟩ := h
      cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · rcases h with ⟨op, own, recv, h⟩ | ⟨f, h⟩ <;> cases h
    · rename_i ha
      rcases h with ⟨bs', h, -⟩ | ⟨bs', h, hw⟩
      · cases h
      · cases h
        exact ⟨t, n, rfl, ha, rfl, hw⟩

/-- **The kinds of events of the phase**: a barrier, a poll, an arrival, a proxy fence, a read,
a write, a warp matrix event, or undefined behaviour (at a matrix instruction only). -/
theorem EvAt.kinds {pos : Pos} (h : EvAt P L g pos e) :
    (∃ id cnt m, e.kind = .bar id cnt m) ∨ (∃ l q ok acq sc, e.kind = .wait l q ok acq sc) ∨
      (∃ l tx n rel sc, e.kind = .arrive l tx n rel sc) ∨
      (∃ px sc, e.kind = .fenceProxy px sc) ∨ (∃ a bs, e.kind = .rd a bs) ∨
      (∃ a bs, e.kind = .wr a bs) ∨ (∃ op own recv, e.kind = .matrix op own recv) ∨
      ∃ f, e.kind = .ub f := by
  cases pos with
  | entry =>
    rw [show e = _ from h]
    exact .inl ⟨_, _, _, rfl⟩
  | tile t n =>
    simp only [EvAt] at h
    split_ifs at h
    · obtain ⟨ok, rfl⟩ := h
      exact .inr (.inl ⟨_, _, _, _, _, rfl⟩)
    · obtain ⟨ok, rfl⟩ := h
      exact .inr (.inl ⟨_, _, _, _, _, rfl⟩)
    · rw [h]
      exact .inl ⟨_, _, _, rfl⟩
    · rw [h]
      exact .inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))
    · rw [h]
      exact .inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))
    · rw [h]
      exact .inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))
    · rcases h with ⟨op, own, recv, h⟩ | ⟨f, h⟩
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, h⟩))))))
    · rcases h with ⟨bs, h, -⟩ | ⟨bs, h, -⟩
      · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, h⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, h⟩)))))

/-- A barrier event of another barrier than barrier 0 and barrier 8. -/
@[expose]
def otherBar (e : Event) : Bool :=
  Execution.isBar e && !Execution.isBarId 0 e && !Execution.isBarId 8 e

/-- The barrier events of a list are its `bar.sync 0`, its arrivals on barrier 8 and those on
the other barriers. -/
theorem countP_isBar (es : List Event) : es.countP Execution.isBar =
    es.countP (Execution.isBarId 0) + es.countP (Execution.isBarId 8) + es.countP otherBar := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, List.countP_cons, ih]
    have key : (if Execution.isBar e = true then 1 else 0) =
        (if Execution.isBarId 0 e = true then 1 else 0) +
          (if Execution.isBarId 8 e = true then 1 else 0) +
          (if otherBar e = true then 1 else 0) := by
      obtain ⟨pc, k⟩ := e
      cases k with
      | bar id cnt mode =>
        by_cases h0 : id = 0
        · subst h0
          rfl
        · by_cases h8 : id = 8
          · subst h8
            rfl
          · simp [Execution.isBarId, Execution.isBar, otherBar, h0, h8]
      | _ => rfl
    omega

/-- No event of the phase is an arrival on another barrier than barrier 0 and barrier 8. -/
theorem EvAt.otherBar {pos : Pos} (h : EvAt P L g pos e) : otherBar e = false := by
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | bar id cnt mode =>
    rcases h.bar with ⟨-, -, rfl, -⟩ | ⟨t, -, -, rfl, -⟩ <;> rfl
  | _ => rfl

/-! ### Where the access of a position lies -/

set_option synthInstance.maxSize 4096 in
/-- **The accesses of a tile by region** (a closed check of the phase's table `addrTab`): a
position with a memory access is between the polls and the named barrier, a row write has 16
bytes, and the access is

* a 16-byte row at a register of the bfloat16 state copy (`accRegs`), or
* a read of a 16-byte row at a register of the input stage (`inRegs`), or
* the row write of `stmatrix` 0 or 1 (positions 165 and 167) at the registers `%r1366`
  (id 1672) and `%r1371` (id 1677) of the output stage, or
* the read of one of the two 2-byte gate logits (`%r1642`, id 1948, plus 36864 or 36880), or
* the read of one of the sixteen 4-byte decay factors (`%r1708`, id 2014, plus
  `49280 + 32 i`). -/
theorem acc_tab : ∀ n < 268, (addrOf n).2.2 ≠ 0 → 2 ≤ n ∧ n < 264 ∧
    (isWr (skOf n) = true → (addrOf n).2.2 = 16) ∧
    (((addrOf n).1 ∈ accRegs ∧ (addrOf n).2.1 = 0 ∧ (addrOf n).2.2 = 16) ∨
      ((addrOf n).1 ∈ inRegs ∧ (addrOf n).2.1 = 0 ∧ (addrOf n).2.2 = 16 ∧
        isWr (skOf n) = false) ∨
      ((n = 165 ∧ (addrOf n).1 = 1672 ∨ n = 167 ∧ (addrOf n).1 = 1677) ∧
        (addrOf n).2.1 = 0 ∧ (addrOf n).2.2 = 16 ∧ isWr (skOf n) = true) ∨
      ((addrOf n).1 = 1948 ∧ ((addrOf n).2.1 = 36864 ∨ (addrOf n).2.1 = 36880) ∧
        (addrOf n).2.2 = 2 ∧ isWr (skOf n) = false) ∨
      ((addrOf n).1 = 2014 ∧ 49280 ≤ (addrOf n).2.1 ∧ (addrOf n).2.1 ≤ 49760 ∧
        (addrOf n).2.1 % 4 = 0 ∧ (addrOf n).2.2 = 4 ∧ isWr (skOf n) = false)) := by
  decide +kernel

/-- The sixteen rows of the bfloat16 state copy of a lane: a register of `accRegs` holds the
address of the lane's first row plus a multiple of 4096, or that plus 256. -/
theorem acc_row {t r : Nat} (hr : r ∈ accRegs) :
    ∃ K, regVal P g t r = P.sharedBase + accOff g + K ∧ (K % 4096 = 0 ∨ K % 4096 = 256) ∧
      K ≤ 28928 := by
  simp only [accRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact ⟨0, rfl, by decide, by decide⟩
  all_goals exact ⟨_, rfl, by decide, by decide⟩

/-- The owner function of the bfloat16 state copy on the rows of a lane (a closed check over
the 8192 combinations): `w` the warp, `a + 8 * c + 16 * b` the lane, `jj` the second row of a
pair, `r` the byte in the row. -/
theorem accOwner_dec : ∀ w < 4, ∀ a < 8, ∀ b < 2, ∀ c < 2, ∀ jj < 2, ∀ r < 16,
    32 * ((512 * w + 16 * a + 128 * b + 2048 * c + 256 * jj + r) % 2048 / 512) +
      16 * ((512 * w + 16 * a + 128 * b + 2048 * c + 256 * jj + r) % 256 / 128) +
      8 * ((512 * w + 16 * a + 128 * b + 2048 * c + 256 * jj + r) % 4096 / 2048) +
      (512 * w + 16 * a + 128 * b + 2048 * c + 256 * jj + r) % 128 / 16 =
        32 * w + 16 * b + 8 * c + a := by decide +kernel

/-- A thread index below 128 from its warp and the three parts of its lane. -/
theorem tid_split : ∀ n < 128, 32 * (n / 32) + 16 * (n / 16 % 2) + 8 * (n / 8 % 2) + n % 8 = n := by
  decide +kernel

/-- The owner of a byte of a row of the bfloat16 state copy of a lane is the lane. -/
theorem accOwner_row {K r : Nat} (hc : tid g < 128) (hK : K % 4096 = 0 ∨ K % 4096 = 256)
    (hr : r < 16) :
    32 * ((accOff g + K + r) % 2048 / 512) + 16 * ((accOff g + K + r) % 256 / 128) +
      8 * ((accOff g + K + r) % 4096 / 2048) + (accOff g + K + r) % 128 / 16 = tid g := by
  obtain ⟨i, jj, hjj, rfl⟩ : ∃ i jj, jj < 2 ∧ K = 256 * jj + 4096 * i :=
    ⟨K / 4096, K % 4096 / 256, by omega, by omega⟩
  have hx : accOff g + (256 * jj + 4096 * i) + r =
      512 * (tid g / 32) + 16 * (tid g % 8) + 128 * (tid g / 16 % 2) +
        2048 * (tid g / 8 % 2) + 256 * jj + r + 4096 * i := by
    unfold accOff
    omega
  have hd := accOwner_dec (tid g / 32) (by omega) (tid g % 8) (by omega) (tid g / 16 % 2)
    (by omega) (tid g / 8 % 2) (by omega) jj hjj r hr
  have h1 : ∀ y, (y + 4096 * i) % 2048 = y % 2048 := fun y => by omega
  have h2 : ∀ y, (y + 4096 * i) % 256 = y % 256 := fun y => by omega
  have h3 : ∀ y, (y + 4096 * i) % 4096 = y % 4096 := fun y => by omega
  have h4 : ∀ y, (y + 4096 * i) % 128 = y % 128 := fun y => by omega
  rw [hx, h1, h2, h3, h4, hd]
  exact tid_split (tid g) hc

/-- The owner function of an output buffer on the rows of a lane (a closed check over the 4096
combinations): `w` the warp, `v` the lane, `h` the second row, `r` the byte in the row. -/
theorem outOwner_dec : ∀ w < 4, ∀ h < 2, ∀ v < 32, ∀ r < 16,
    32 * ((1024 * w + 512 * h + 16 * v + r) / 1024) +
      (1024 * w + 512 * h + 16 * v + r) % 512 / 16 = 32 * w + v := by decide +kernel

/-- A byte of an output buffer (offset `y`) is in one of the two rows of its owner: the row at
`1024 * warp + 16 * lane`, or the one 512 bytes further. -/
theorem outOwner_inv' : ∀ a < 16, ∀ b < 256,
    256 * a + b = 1024 * ((32 * ((256 * a + b) / 1024) + (256 * a + b) % 512 / 16) / 32) +
      512 * ((256 * a + b) % 1024 / 512) +
      16 * ((32 * ((256 * a + b) / 1024) + (256 * a + b) % 512 / 16) % 32) +
      (256 * a + b) % 16 := by decide +kernel

theorem outOwner_inv {y : Nat} (hy : y < 4096) :
    y = 1024 * ((32 * (y / 1024) + y % 512 / 16) / 32) + 512 * (y % 1024 / 512) +
      16 * ((32 * (y / 1024) + y % 512 / 16) % 32) + y % 16 := by
  have h := outOwner_inv' (y / 256) (by omega) (y % 256) (by omega)
  rwa [show 256 * (y / 256) + y % 256 = y by omega] at h

/-- **Where the bytes of the access of a position lie**: in the shared memory of the thread's
own block, and

* in the bfloat16 state copy (offsets below 32768), at a byte the thread owns (`accOwner`),
  and the access is a whole row: 16 bytes at a multiple of 16 from the base of the window; or
* in the input stage of the tile (the 18048 bytes from `32768 + 18048 * (t % 3)`), and the
  access is a read; or
* in the output stage of the tile (the 4096 bytes from `86912 + 4096 * (t % 2)`), at a byte the
  thread owns (`outOwner`), and the access is a row write. -/
theorem acc_region (hpre : Pre P L mem0) (hc : tid g < 128) {t n : Nat} (hn : n < 268)
    (ha : (addrOf n).2.2 ≠ 0) {l : Loc} (hl : (accOf P L g t n).Covers l) :
    l.space = .shared ∧ l.cta = g / L.block ∧
      ((L.sharedBase ≤ l.addr ∧ l.addr < L.sharedBase + 32768 ∧ accOwner L l = tid g ∧
          (accOf P L g t n).size = 16 ∧
          ∃ r, (accOf P L g t n).loc.addr = L.sharedBase + 16 * r) ∨
        (isWr (skOf n) = false ∧ L.sharedBase + (32768 + 18048 * (t % 3)) ≤ l.addr ∧
          l.addr < L.sharedBase + (32768 + 18048 * (t % 3 + 1))) ∨
        (isWr (skOf n) = true ∧ L.sharedBase + (86912 + 4096 * (t % 2)) ≤ l.addr ∧
          l.addr < L.sharedBase + (86912 + 4096 * (t % 2 + 1)) ∧ outOwner P l = tid g)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hl
  have h3' : regVal P g t (addrOf n).1 + (addrOf n).2.1 ≤ l.addr := h3
  have h4' : l.addr < regVal P g t (addrOf n).1 + (addrOf n).2.1 + (addrOf n).2.2 := h4
  refine ⟨h1, h2, ?_⟩
  have hb := hpre.sharedBase
  have b3 : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have b2 : t % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨-, -, -, hcls⟩ := acc_tab n hn ha
  rcases hcls with ⟨hr, hc0, hsz⟩ | ⟨hr, hc0, hsz, hw⟩ | ⟨hr, hc0, hsz, hw⟩ |
    ⟨hr, hc0, hsz, hw⟩ | ⟨hr, hc1, hc2, hc3, hsz, hw⟩
  · left
    obtain ⟨K, hK, hK4, hK2⟩ := acc_row (P := P) (g := g) (t := t) hr
    obtain ⟨h16, hlo, -⟩ := acc_addr hpre hc (t := t) hr
    have hal := hpre.sharedAlignment
    have ho := accOff_le hc
    have hrow : ∃ r, regVal P g t (addrOf n).1 + (addrOf n).2.1 = L.sharedBase + 16 * r :=
      ⟨(regVal P g t (addrOf n).1 - P.sharedBase) / 16, by omega⟩
    rw [hK, hc0] at h3' h4'
    rw [hsz] at h4'
    obtain ⟨r, hr16, hlr⟩ : ∃ r, r < 16 ∧ l.addr - L.sharedBase = accOff g + K + r :=
      ⟨l.addr - (P.sharedBase + accOff g + K), by omega, by omega⟩
    refine ⟨by omega, by omega, ?_, hsz, hrow⟩
    unfold accOwner
    rw [hlr]
    exact accOwner_row hc hK4 hr16
  · right
    left
    obtain ⟨-, hlo, hhi⟩ := in_addr hpre hc (t := t) hr
    rw [hc0] at h3' h4'
    rw [hsz] at h4'
    exact ⟨hw, by omega, by omega⟩
  · right
    right
    have hwl : warpOff g = 1024 * (tid g / 32) := rfl
    have hll : laneOff g = 16 * (tid g % 32) := rfl
    rw [hc0] at h3' h4'
    rw [hsz] at h4'
    -- the byte is byte `r` of row `h` (0 or 1) of the lane
    have hrow : ∃ h r, h < 2 ∧ r < 16 ∧ l.addr = P.sharedBase + 86912 + 4096 * (t % 2) +
        (1024 * (tid g / 32) + 512 * h + 16 * (tid g % 32) + r) := by
      rcases hr with ⟨-, hr⟩ | ⟨-, hr⟩
      · rw [hr, rv_1672] at h3' h4'
        exact ⟨0, l.addr - (P.sharedBase + 4096 * (t % 2) + (warpOff g + laneOff g) + 86912),
          by decide, by omega, by omega⟩
      · rw [hr, rv_1677] at h3' h4'
        exact ⟨1, l.addr - (P.sharedBase + 4096 * (t % 2) + (warpOff g + laneOff g) + 87424),
          by decide, by omega, by omega⟩
    obtain ⟨h, r, hh, hr16, hla⟩ := hrow
    have hd := outOwner_dec (tid g / 32) (by omega) h hh (tid g % 32) (by omega) r hr16
    have hmod : (l.addr - (P.sharedBase + 86912)) % 4096 =
        1024 * (tid g / 32) + 512 * h + 16 * (tid g % 32) + r := by
      rw [hla]
      omega
    refine ⟨hw, by omega, by omega, ?_⟩
    unfold outOwner
    rw [hmod, hd]
    omega
  · right
    left
    rw [hr] at h3' h4'
    rw [hsz] at h4'
    obtain ⟨-, hlo, hhi⟩ := gate_addr hpre hc (t := t) hc0
    exact ⟨hw, by omega, by omega⟩
  · right
    left
    obtain ⟨-, hlo, hhi⟩ := decay_addr hpre hc (t := t) hc1 hc2 hc3
    rw [hr] at h3' h4'
    rw [hsz] at h4'
    exact ⟨hw, by omega, by omega⟩

/-- The number of tiles of the thread's block, in the protocol layer's notation
(`Protocol.ctaTiles`, the `T` of `BarFacts` and `LifeFacts`). -/
theorem ctaTiles_eq (hpre : Pre P L mem0) : ctaTiles P (g / L.block) = tilesOf P g := by
  rw [hpre.block]
  rfl

/-- A thread is the thread with its index in its block, as a compute thread of the protocol
layer. -/
theorem computeThread_self (hpre : Pre P L mem0) (hc : g % L.block < 128) :
    g = computeThread L (g / L.block) ⟨g % L.block, hc⟩ :=
  (Protocol.thr_eq hpre.block g).symm

/-- The event of a thread access: a read, a write or an atomic of its footprint. -/
theorem access_event {i : Nat} {a : Acc} {w : Bool} (h : X.Access (g, i) a w) :
    ∃ ev, X.get (g, i) = some ev ∧ ((∃ bs, ev.kind = .rd a bs) ∨ (∃ bs, ev.kind = .wr a bs) ∨
      ∃ o n, ev.kind = .rmw a o n) := by
  rcases h with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨o, n, pc, he⟩
  · exact ⟨_, he, .inl ⟨bs, rfl⟩⟩
  · exact ⟨_, he, .inr (.inl ⟨bs, rfl⟩)⟩
  · exact ⟨_, he, .inr (.inr ⟨o, n, rfl⟩)⟩

/-- The known bytes of a row of known bytes: as many as the row has. -/
theorem reduceOption_length {α : Type} {l : List (Option α)} (h : l.all Option.isSome = true) :
    l.reduceOption.length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    cases a with
    | none => cases h.1
    | some v =>
      show (v :: l.reduceOption).length = (some v :: l).length
      rw [List.length_cons, List.length_cons, ih h.2]

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  {j0 k : Nat} {s : D} (hs : At (code L) X g k s) (hI : Inv P L X g j0 k s)
include hpre hX hs hI

/-- **An event at a state of the invariant** is the event of the state's position. -/
theorem event_at (he : X.get (g, k) = some e) :
    ∃ pos, InvAt P L X g j0 k pos s ∧ EvAt P L g pos e := by
  obtain ⟨pos, hR, h⟩ := hI
  exact ⟨pos, ⟨hR, h⟩, ev_at hpre hX hR hs he⟩

omit hX hs in
/-- A state of the invariant is a state of a compute thread. -/
theorem compute_at : g % L.block < 128 := by
  obtain ⟨pos, hR, -⟩ := hI
  rw [block_mod hpre]
  exact refAt_compute hR

/-! ### `Protocol.BarFacts` -/

/-- **A barrier event of the phase**: the sixth `bar.sync 0` at the entry (instruction 1402,
five `bar.sync 0` and no named barrier before it), or the named barrier of a tile `t`
(instruction 2913, six `bar.sync 0` and `t` named barriers before it). -/
theorem bar_compute {pc id : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩) :
    g % L.block < 128 ∧ mode = .sync ∧
      ((InvAt P L X g j0 k .entry s ∧ id = 0 ∧ cnt = none ∧ pc = 1402 ∧
          bar0Before X (g, k) = 5 ∧ ((X.tr g).take k).countP (Execution.isBarId 8) = 0) ∨
        ∃ t, InvAt P L X g j0 k (.tile t 264) s ∧ id = 8 ∧ cnt = some 128 ∧ pc = 2913 ∧
          bar0Before X (g, k) = 6 ∧ ((X.tr g).take k).countP (Execution.isBarId 8) = t ∧
          t < tilesOf P g) := by
  obtain ⟨pos, hA, hev⟩ := event_at hpre hX hs hI he
  have hc := compute_at hpre hI
  rcases hev.bar with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨t, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨h0, h8, -⟩ := cnt_entry hA.2.1
    exact ⟨hc, rfl, .inl ⟨hA, rfl, rfl, rfl, h0, h8⟩⟩
  · exact ⟨hc, rfl, .inr ⟨t, hA, rfl, rfl, rfl, cnt_bar0 hA.2.1, cnt_bar8 hA.2.1,
      hA.1.facts.lt⟩⟩

/-- `BarFacts.shape` for a barrier event of the phase. -/
theorem bar_shape {pc id : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩) :
    mode = .sync ∧ ((id = 0 ∧ cnt = none) ∨ (id = 8 ∧ cnt = some 128 ∧ g % L.block < 128)) := by
  obtain ⟨hc, hm, ⟨-, h1, h2, -⟩ | ⟨t, -, h1, h2, -⟩⟩ := bar_compute hpre hX hs hI he
  · exact ⟨hm, .inl ⟨h1, h2⟩⟩
  · exact ⟨hm, .inr ⟨h1, h2, hc⟩⟩

/-- `BarFacts.bar0_pc` for a `bar.sync 0` of the phase: the sixth, at instruction 1402. -/
theorem bar0_pc {pc : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar 0 cnt mode⟩) :
    bar0Pcs[bar0Before X (g, k)]? = some pc := by
  obtain ⟨-, -, ⟨-, -, -, rfl, h5, -⟩ | ⟨t, -, h8, -⟩⟩ := bar_compute hpre hX hs hI he
  · rw [h5]
    rfl
  · exact absurd h8 (by decide)

/-- `BarFacts.bar8_pc` for a named barrier of the phase. -/
theorem bar8_pc {pc : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar 8 cnt mode⟩) : pc = 2913 := by
  obtain ⟨-, -, ⟨-, h0, -⟩ | ⟨t, -, -, -, hpc, -⟩⟩ := bar_compute hpre hX hs hI he
  · exact absurd h0 (by decide)
  · exact hpc

omit hpre hX hs in
/-- `BarFacts.bar0_le` for a thread whose last state is in the phase (`k` the length of its
trace): at most six `bar.sync 0` before a state of the phase. -/
theorem bar0_le : bar0Before X (g, k) ≤ 6 := by
  obtain ⟨pos, hR, hled, -⟩ := hI
  show ((X.tr g).take k).countP (Execution.isBarId 0) ≤ 6
  cases pos with
  | entry =>
    rw [(cnt_entry hled).1]
    decide
  | tile t n => rw [cnt_bar0 hled]

omit hX hs in
/-- `BarFacts.bar8_le` for a thread whose last state is in the phase: at most one named barrier
per tile before a state of the phase. -/
theorem bar8_le :
    ((X.tr g).take k).countP (Execution.isBarId 8) ≤ ctaTiles P (g / L.block) := by
  obtain ⟨pos, hR, hled, -⟩ := hI
  rw [ctaTiles_eq hpre]
  cases pos with
  | entry =>
    rw [(cnt_entry hled).2.1]
    exact Nat.zero_le _
  | tile t n =>
    have h1 : t < tilesOf P g := hR.facts.lt
    rw [cnt_bar8 hled]
    unfold ind
    split_ifs <;> omega

/-! ### The kinds of event the phase does not have -/

/-- **The kinds of events of the phase**: a barrier, a poll, an arrival, a proxy fence, a read,
a write, a warp matrix event or undefined behaviour. -/
theorem kinds_compute (he : X.get (g, k) = some e) :
    (∃ id cnt m, e.kind = .bar id cnt m) ∨ (∃ l q ok acq sc, e.kind = .wait l q ok acq sc) ∨
      (∃ l tx n rel sc, e.kind = .arrive l tx n rel sc) ∨
      (∃ px sc, e.kind = .fenceProxy px sc) ∨ (∃ a bs, e.kind = .rd a bs) ∨
      (∃ a bs, e.kind = .wr a bs) ∨ (∃ op own recv, e.kind = .matrix op own recv) ∨
      ∃ f, e.kind = .ub f := by
  obtain ⟨pos, -, hev⟩ := event_at hpre hX hs hI he
  exact hev.kinds

/-- `LoadFacts.full_issue`, `no_tensor_empty`, `StoreFacts.no_tensor`, `StateFacts.issue`,
`UnionFacts.load`: no tensor load is issued in the phase. -/
theorem no_tensorIssue {pc al : Nat} {sp : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue al sp⟩) : False := by
  rcases kinds_compute hpre hX hs hI he with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h

/-- `UnionFacts.store`, `StoreCover.store_in`, `StoreFacts.store_wait`: no tensor store is
issued in the phase. -/
theorem no_tensorStore {pc al : Nat} {sp : TensorStore.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩) : False := by
  rcases kinds_compute hpre hX hs hI he with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h

/-- `InitFacts.init_ev`, `init_once`: no mbarrier is initialized in the phase. -/
theorem no_mbInit {pc n : Nat} {m : Loc} (he : X.get (g, k) = some ⟨pc, .mbInit m n⟩) :
    False := by
  rcases kinds_compute hpre hX hs hI he with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h

/-- `BarFacts.bar0_exit`, `bar8_exit`, the `LifeFacts` fields: no thread exits in the phase. -/
theorem no_exit {pc : Nat} (he : X.get (g, k) = some ⟨pc, .exit⟩) : False := by
  rcases kinds_compute hpre hX hs hI he with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h

/-! ### Polls: `LoadFacts.full_poll`, `StoreFacts.empty_poll` -/

/-- **A poll of the phase**: acquiring, with six `bar.sync 0` before it, in a tile `t`: of the
"empty" mbarrier of output stage `t % 2`, polled successfully `t / 2` times before, with parity
`(t / 2 + 1) % 2`; or of the "full" mbarrier of input stage `t % 3`, polled successfully
`t / 3` times before, with parity `t / 3 % 2`. -/
theorem wait_compute {pc q : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .wait m q ok acq sc⟩) :
    acq = true ∧ sc = .cta ∧ bar0Before X (g, k) = 6 ∧ ∃ t, t < tilesOf P g ∧
      ((InvAt P L X g j0 k (.tile t 0) s ∧ pc = 2144 ∧
          m = (Bar.storeEmpty (stage2 t)).loc L (g / L.block) ∧ q = (t / 2 + 1) % 2 ∧
          okPolls m ((X.tr g).take k) = t / 2) ∨
        (InvAt P L X g j0 k (.tile t 1) s ∧ pc = 2186 ∧
          m = (Bar.loadFull (stage3 t)).loc L (g / L.block) ∧ q = t / 3 % 2 ∧
          okPolls m ((X.tr g).take k) = t / 3)) := by
  obtain ⟨pos, hA, hev⟩ := event_at hpre hX hs hI he
  obtain ⟨rfl, rfl, t, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ := hev.wait
  · exact ⟨rfl, rfl, cnt_bar0 hA.2.1, t, hA.1.facts.lt, .inl ⟨hA, rfl, rfl, rfl,
      (cnt_pe hA.2.1 (stage2 t)).trans (uses2_self t)⟩⟩
  · exact ⟨rfl, rfl, cnt_bar0 hA.2.1, t, hA.1.facts.lt, .inr ⟨hA, rfl, rfl, rfl,
      (cnt_pf hA.2.1 (stage3 t)).trans (uses3_self t)⟩⟩

/-- `LoadFacts.full_poll` for a poll of the phase. -/
theorem load_full_poll {pc p c : Nat} {st : Fin 3} {ok acq : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .wait ((Bar.loadFull st).loc L c) p ok acq sc⟩) :
    g % L.block < 128 ∧ c = g / L.block ∧
      p % 2 = okPolls ((Bar.loadFull st).loc L c) ((X.tr g).take k) % 2 ∧
      (ok = true → acq = true) := by
  obtain ⟨hacq, -, -, t, -, ⟨-, -, hm, -⟩ | ⟨-, -, hm, hq, hp⟩⟩ :=
    wait_compute hpre hX hs hI he
  · cases (Bar.loc_inj hm).1
  · refine ⟨compute_at hpre hI, (Bar.loc_inj hm).2, ?_, fun _ => hacq⟩
    rw [hp, hq]
    omega

/-- `LoadFacts.empty_poll`: a compute thread does not poll an "empty" input mbarrier in the
phase. -/
theorem load_empty_poll {pc p c : Nat} {st : Fin 3} {ok acq : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .wait ((Bar.loadEmpty st).loc L c) p ok acq sc⟩) :
    g = loadLeader L c ∧
      p % 2 = (okPolls ((Bar.loadEmpty st).loc L c) ((X.tr g).take k) + 1) % 2 ∧
      (ok = true → acq = true) := by
  obtain ⟨-, -, -, t, -, ⟨-, -, hm, -⟩ | ⟨-, -, hm, -⟩⟩ := wait_compute hpre hX hs hI he <;>
    cases (Bar.loc_inj hm).1

/-- `StoreFacts.empty_poll` for a poll of the phase. -/
theorem store_empty_poll {pc p c : Nat} {o : Fin 2} {ok acq : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .wait ((Bar.storeEmpty o).loc L c) p ok acq sc⟩) :
    g % L.block < 128 ∧ c = g / L.block ∧
      p % 2 = (okPolls ((Bar.storeEmpty o).loc L c) ((X.tr g).take k) + 1) % 2 ∧
      (ok = true → acq = true) := by
  obtain ⟨hacq, -, -, t, -, ⟨-, -, hm, hq, hp⟩ | ⟨-, -, hm, -⟩⟩ :=
    wait_compute hpre hX hs hI he
  · refine ⟨compute_at hpre hI, (Bar.loc_inj hm).2, ?_, fun _ => hacq⟩
    rw [hp, hq]
    omega
  · cases (Bar.loc_inj hm).1

/-- `StoreFacts.full_poll`: a compute thread does not poll a "full" output mbarrier in the
phase. -/
theorem store_full_poll {pc p c : Nat} {o : Fin 2} {ok acq : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .wait ((Bar.storeFull o).loc L c) p ok acq sc⟩) :
    g = storeLeader L c ∧
      p % 2 = okPolls ((Bar.storeFull o).loc L c) ((X.tr g).take k) % 2 ∧
      (ok = true → acq = true) := by
  obtain ⟨-, -, -, t, -, ⟨-, -, hm, -⟩ | ⟨-, -, hm, -⟩⟩ := wait_compute hpre hX hs hI he <;>
    cases (Bar.loc_inj hm).1

/-! ### Arrivals: `LoadFacts.empty_arrive`, `StoreFacts.full_arrive` -/

/-- **An arrival of the phase**: one release arrival without transaction bytes, with six
`bar.sync 0` before it, in a tile `t`: on the "full" mbarrier of output stage `t % 2` after
`t / 2` earlier arrivals on it and `t / 2 + 1` successful polls of the stage's "empty"
mbarrier; or on the "empty" mbarrier of input stage `t % 3` after `t / 3` earlier arrivals on
it and `t / 3 + 1` successful polls of the stage's "full" mbarrier. -/
theorem arrive_compute {pc tx cnt : Nat} {m : Loc} {rel : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .arrive m tx cnt rel sc⟩) :
    tx = 0 ∧ cnt = 1 ∧ rel = true ∧ sc = .cta ∧ bar0Before X (g, k) = 6 ∧
      ∃ t, t < tilesOf P g ∧
      ((InvAt P L X g j0 k (.tile t 266) s ∧ pc = 2920 ∧
          m = (Bar.storeFull (stage2 t)).loc L (g / L.block) ∧
          arrivals m ((X.tr g).take k) = t / 2 ∧
          okPolls ((Bar.storeEmpty (stage2 t)).loc L (g / L.block)) ((X.tr g).take k) =
            t / 2 + 1) ∨
        (InvAt P L X g j0 k (.tile t 267) s ∧ pc = 2928 ∧
          m = (Bar.loadEmpty (stage3 t)).loc L (g / L.block) ∧
          arrivals m ((X.tr g).take k) = t / 3 ∧
          okPolls ((Bar.loadFull (stage3 t)).loc L (g / L.block)) ((X.tr g).take k) =
            t / 3 + 1)) := by
  obtain ⟨pos, hA, hev⟩ := event_at hpre hX hs hI he
  obtain ⟨rfl, rfl, rfl, rfl, t, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := hev.arrive
  · exact ⟨rfl, rfl, rfl, rfl, cnt_bar0 hA.2.1, t, hA.1.facts.lt, .inl ⟨hA, rfl, rfl,
      (cnt_af hA.2.1 (stage2 t)).trans (uses2_self t),
      (cnt_pe hA.2.1 (stage2 t)).trans (uses2_succ t)⟩⟩
  · exact ⟨rfl, rfl, rfl, rfl, cnt_bar0 hA.2.1, t, hA.1.facts.lt, .inr ⟨hA, rfl, rfl,
      (cnt_ae hA.2.1 (stage3 t)).trans (uses3_self t),
      (cnt_pf hA.2.1 (stage3 t)).trans (uses3_succ t)⟩⟩

/-- `LoadFacts.empty_arrive` for an arrival of the phase. -/
theorem load_empty_arrive {pc tx cnt c : Nat} {st : Fin 3} {rel : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .arrive ((Bar.loadEmpty st).loc L c) tx cnt rel sc⟩) :
    g % L.block < 128 ∧ c = g / L.block ∧ tx = 0 ∧ cnt = 1 ∧ rel = true ∧
      arrivals ((Bar.loadEmpty st).loc L c) ((X.tr g).take k) + 1 ≤
        okPolls ((Bar.loadFull st).loc L c) ((X.tr g).take k) := by
  obtain ⟨h1, h2, h3, -, -, t, -, ⟨-, -, hm, -⟩ | ⟨-, -, hm, ha, hp⟩⟩ :=
    arrive_compute hpre hX hs hI he
  · cases (Bar.loc_inj hm).1
  · obtain ⟨hb, rfl⟩ := Bar.loc_inj hm
    obtain rfl : st = stage3 t := Bar.loadEmpty.inj hb
    exact ⟨compute_at hpre hI, rfl, h1, h2, h3, by rw [ha, hp]⟩

/-- `LoadFacts.full_arrive`: a compute thread does not arrive on a "full" input mbarrier in the
phase. -/
theorem load_full_arrive {pc tx cnt c : Nat} {st : Fin 3} {rel : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .arrive ((Bar.loadFull st).loc L c) tx cnt rel sc⟩) :
    g = loadLeader L c ∧ tx = 17984 ∧ cnt = 1 ∧ rel = true ∧
      arrivals ((Bar.loadFull st).loc L c) ((X.tr g).take k) + 1 ≤
        okPolls ((Bar.loadEmpty st).loc L c) ((X.tr g).take k) := by
  obtain ⟨-, -, -, -, -, t, -, ⟨-, -, hm, -⟩ | ⟨-, -, hm, -⟩⟩ :=
    arrive_compute hpre hX hs hI he <;> cases (Bar.loc_inj hm).1

/-- `StoreFacts.full_arrive` for an arrival of the phase. -/
theorem store_full_arrive {pc tx cnt c : Nat} {o : Fin 2} {rel : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .arrive ((Bar.storeFull o).loc L c) tx cnt rel sc⟩) :
    g % L.block < 128 ∧ c = g / L.block ∧ tx = 0 ∧ cnt = 1 ∧ rel = true ∧
      arrivals ((Bar.storeFull o).loc L c) ((X.tr g).take k) + 1 ≤
        okPolls ((Bar.storeEmpty o).loc L c) ((X.tr g).take k) := by
  obtain ⟨h1, h2, h3, -, -, t, -, ⟨-, -, hm, ha, hp⟩ | ⟨-, -, hm, -⟩⟩ :=
    arrive_compute hpre hX hs hI he
  · obtain ⟨hb, rfl⟩ := Bar.loc_inj hm
    obtain rfl : o = stage2 t := Bar.storeFull.inj hb
    exact ⟨compute_at hpre hI, rfl, h1, h2, h3, by rw [ha, hp]⟩
  · cases (Bar.loc_inj hm).1

/-- `StoreFacts.empty_arrive`: a compute thread does not arrive on an "empty" output mbarrier
in the phase. -/
theorem store_empty_arrive {pc tx cnt c : Nat} {o : Fin 2} {rel : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .arrive ((Bar.storeEmpty o).loc L c) tx cnt rel sc⟩) :
    g = storeLeader L c ∧ tx = 0 ∧ cnt = 1 ∧ rel = true ∧
      arrivals ((Bar.storeEmpty o).loc L c) ((X.tr g).take k) + 1 ≤
        okPolls ((Bar.storeFull o).loc L c) ((X.tr g).take k) := by
  obtain ⟨-, -, -, -, -, t, -, ⟨-, -, hm, -⟩ | ⟨-, -, hm, -⟩⟩ :=
    arrive_compute hpre hX hs hI he <;> cases (Bar.loc_inj hm).1

/-! ### `Protocol.InitFacts.use_ev` and the state mbarrier -/

/-- **The mbarrier an event of the phase names** is one of the four pipeline mbarriers of the
stages of a tile, of the thread's own block; six `bar.sync 0` precede the event. -/
theorem mbar_compute {m : Loc} (he : X.get (g, k) = some e) (hm : Protocol.MbarOf e m) :
    bar0Before X (g, k) = 6 ∧ ∃ t,
      m = (Bar.storeEmpty (stage2 t)).loc L (g / L.block) ∨
      m = (Bar.loadFull (stage3 t)).loc L (g / L.block) ∨
      m = (Bar.storeFull (stage2 t)).loc L (g / L.block) ∨
      m = (Bar.loadEmpty (stage3 t)).loc L (g / L.block) := by
  obtain ⟨pc, kd⟩ := e
  rcases kinds_compute hpre hX hs hI he with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;>
    simp only at h <;> subst h
  · exact hm.elim
  · obtain rfl : m = _ := hm
    obtain ⟨-, -, hb, t, -, ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩⟩ := wait_compute hpre hX hs hI he
    · exact ⟨hb, t, .inl h⟩
    · exact ⟨hb, t, .inr (.inl h)⟩
  · obtain rfl : m = _ := hm
    obtain ⟨-, -, -, -, hb, t, -, ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩⟩ :=
      arrive_compute hpre hX hs hI he
    · exact ⟨hb, t, .inr (.inr (.inl h))⟩
    · exact ⟨hb, t, .inr (.inr (.inr h))⟩
  · exact hm.elim
  · exact hm.elim
  · exact hm.elim
  · exact hm.elim
  · exact hm.elim

/-- **An event of the phase that names an mbarrier names one of the eleven of the thread's
block.** -/
theorem mbar_own {m : Loc} (he : X.get (g, k) = some e) (hm : Protocol.MbarOf e m) :
    ∃ b : Bar, m = b.loc L (g / L.block) := by
  obtain ⟨-, t, h | h | h | h⟩ := mbar_compute hpre hX hs hI he hm <;> exact ⟨_, h⟩

/-- `InitFacts.use_ev` for an event of the phase: the mbarrier it names is one of the thread's
own block, and the `bar.sync 0` that publishes it (the first or the second) is among the six
before the event. -/
theorem use_ev {m : Loc} (he : X.get (g, k) = some e) (hm : Protocol.MbarOf e m)
    (hni : ∀ n, e.kind ≠ .mbInit m n) :
    ∃ b : Bar, m = b.loc L (g / L.block) ∧
      (b.gen + 1 ≤ bar0Before X (g, k) ∨
        g = b.owner L (g / L.block) ∧
          ∃ j pcj, j < k ∧ X.get (g, j) = some ⟨pcj, .mbInit m b.count⟩) := by
  obtain ⟨hb, t, h | h | h | h⟩ := mbar_compute hpre hX hs hI he hm
  · exact ⟨_, h, .inl (by rw [hb]; simp [Bar.gen])⟩
  · exact ⟨_, h, .inl (by rw [hb]; simp [Bar.gen])⟩
  · exact ⟨_, h, .inl (by rw [hb]; simp [Bar.gen])⟩
  · exact ⟨_, h, .inl (by rw [hb]; simp [Bar.gen])⟩

/-- `StateFacts.arrive`, `poll`, `issue`: no event of the phase names the state mbarrier of a
block. -/
theorem no_state {c : Nat} (he : X.get (g, k) = some e)
    (hm : Protocol.MbarOf e (Bar.state.loc L c)) : False := by
  obtain ⟨-, t, h | h | h | h⟩ := mbar_compute hpre hX hs hI he hm <;>
    cases (Bar.loc_inj h).1

/-! ### Memory accesses: `StateAccFacts`, `UnionFacts.thread` -/

/-- **A memory access of the phase** (a read, a write or an atomic event): the read or the
write of the footprint of a position `n` of a tile `t`, between the polls and the named
barrier; it writes exactly at the row-write positions. -/
theorem access_compute {a : Acc} {w : Bool} (hacc : X.Access (g, k) a w) :
    ∃ t n, InvAt P L X g j0 k (.tile t n) s ∧ 2 ≤ n ∧ n < 264 ∧ (addrOf n).2.2 ≠ 0 ∧
      a = accOf P L g t n ∧ w = isWr (skOf n) := by
  rcases hacc with ⟨bs, ⟨pc, he⟩, rfl⟩ | ⟨bs, ⟨pc, he⟩, rfl⟩ | ⟨o, n, pc, he⟩
  · obtain ⟨pos, hA, hev⟩ := event_at hpre hX hs hI he
    obtain ⟨t, n, rfl, ha, rfl, hw⟩ := hev.rd
    obtain ⟨h2, h264, -⟩ := acc_tab n hA.1.facts.pos ha
    exact ⟨t, n, hA, h2, h264, ha, rfl, hw.symm⟩
  · obtain ⟨pos, hA, hev⟩ := event_at hpre hX hs hI he
    obtain ⟨t, n, rfl, ha, rfl, hw⟩ := hev.wr
    obtain ⟨h2, h264, -⟩ := acc_tab n hA.1.facts.pos ha
    exact ⟨t, n, hA, h2, h264, ha, rfl, hw.symm⟩
  · rcases kinds_compute hpre hX hs hI he with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;>
      cases h

/-- The frame of the writes: a write event of the phase is in shared memory. -/
theorem wr_shared {pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) : a.loc.space = .shared := by
  obtain ⟨pos, -, hev⟩ := event_at hpre hX hs hI he
  obtain ⟨t, n, -, -, rfl, -⟩ := hev.wr
  rfl

/-- **An access of the bfloat16 state copy in the phase**: of the thread's own block, after six
`bar.sync 0`, at a byte the thread owns. -/
theorem stateAcc_own {a : Acc} {w : Bool} {l : Loc} {c : Nat} (hacc : X.Access (g, k) a w)
    (hcov : a.Covers l) (hl : InStateAcc L c l) :
    c = g / L.block ∧ bar0Before X (g, k) = 6 ∧ accOwner L l = g % L.block := by
  obtain ⟨t, n, hA, -, -, ha, rfl, -⟩ := access_compute hpre hX hs hI hacc
  obtain ⟨-, hcta, hreg⟩ := acc_region hpre (refAt_compute hA.1) hA.1.facts.pos ha hcov
  obtain ⟨-, hlc, hlo, hhi⟩ := hl
  rcases hreg with ⟨-, -, ho, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
  · exact ⟨hlc.symm.trans hcta, cnt_bar0 hA.2.1, by rw [block_mod hpre]; exact ho⟩
  · omega
  · omega

/-- `StateAccFacts.phase` for an access of the phase. -/
theorem stateAcc_phase {a : Acc} {w : Bool} {l : Loc} {c : Nat} (hacc : X.Access (g, k) a w)
    (hcov : a.Covers l) (hl : InStateAcc L c l) :
    g < L.threads ∧ c = g / L.block ∧
      (bar0Before X (g, k) = 3 ∨ bar0Before X (g, k) = 6) := by
  obtain ⟨ev, he, -⟩ := access_event hacc
  obtain ⟨h1, h2, -⟩ := stateAcc_own hpre hX hs hI hacc hcov hl
  exact ⟨Frame.lt_of_get hX he, h1, .inr h2⟩

/-- **An access of the bfloat16 state copy in the phase is an access of a whole row**: 16 bytes
at a multiple of 16 from the base of the block's shared window (the scalar loads and the rows
of the two stages are in the buffer region, from offset 32768 on). -/
theorem stateAcc_row {a : Acc} {w : Bool} {l : Loc} {c : Nat} (hacc : X.Access (g, k) a w)
    (hcov : a.Covers l) (hl : InStateAcc L c l) :
    a.size = 16 ∧ ∃ r, a.loc.addr = L.sharedBase + 16 * r := by
  obtain ⟨t, n, hA, -, -, ha, rfl, -⟩ := access_compute hpre hX hs hI hacc
  obtain ⟨-, hcta, hreg⟩ := acc_region hpre (refAt_compute hA.1) hA.1.facts.pos ha hcov
  obtain ⟨-, hlc, hlo, hhi⟩ := hl
  rcases hreg with ⟨-, -, -, h1, h2⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
  · exact ⟨h1, h2⟩
  · omega
  · omega

/-- **An access of the union region in the phase** (offsets 32768 to 98304 of a block's shared
window): of the thread's own block, after six `bar.sync 0` and the poll of the state mbarrier,
in a tile `t`: a read of the input buffer of stage `t % 3`, between the tile's poll of the
"full" mbarrier and its arrival on the "empty" one; or a write of a byte the thread owns of the
output buffer of stage `t % 2`, between the tile's poll of the "empty" mbarrier and its arrival
on the "full" one. -/
theorem union_compute {a : Acc} {w : Bool} {l : Loc} {c : Nat} (hacc : X.Access (g, k) a w)
    (hcov : a.Covers l) (hl : InUnion L c l) :
    g / L.block = c ∧ okPolls (Bar.state.loc L c) ((X.tr g).take k) = 1 ∧
      bar0Before X (g, k) = 6 ∧ ∃ t,
      (w = false ∧ InInput L c (stage3 t).val l ∧
        arrivals ((Bar.loadEmpty (stage3 t)).loc L c) ((X.tr g).take k) + 1 ≤
          okPolls ((Bar.loadFull (stage3 t)).loc L c) ((X.tr g).take k)) ∨
      (w = true ∧ InOutput L c (stage2 t).val l ∧ outOwner P l = g % L.block ∧
        arrivals ((Bar.storeFull (stage2 t)).loc L c) ((X.tr g).take k) + 1 ≤
          okPolls ((Bar.storeEmpty (stage2 t)).loc L c) ((X.tr g).take k)) := by
  obtain ⟨t, n, hA, h2, h264, ha, rfl, rfl⟩ := access_compute hpre hX hs hI hacc
  obtain ⟨hsp, hcta, hreg⟩ := acc_region hpre (refAt_compute hA.1) hA.1.facts.pos ha hcov
  obtain ⟨-, hlc, hlo, hhi⟩ := hl
  obtain rfl : g / L.block = c := hcta.symm.trans hlc
  have hled := hA.2.1
  have i1 : ind 1 n = 1 := ite_eq_left (show 1 ≤ n by omega)
  have i2 : ind 2 n = 1 := ite_eq_left h2
  have i267 : ind 267 n = 0 := ite_eq_right (show ¬ 267 ≤ n by omega)
  refine ⟨rfl, cnt_state hled, cnt_bar0 hled, t, ?_⟩
  rcases hreg with ⟨h1, h3, -⟩ | ⟨hw, h1, h3⟩ | ⟨hw, h1, h3, ho⟩
  · omega
  · have hinp : InInput L (g / L.block) (stage3 t).val l := by
      unfold InInput InShared
      exact ⟨hsp, hlc, h1, h3⟩
    refine .inl ⟨hw, hinp, ?_⟩
    rw [cnt_ae hled (stage3 t), cnt_pf hled (stage3 t), i2]
    exact (Nat.add_le_add_right (uses3_self t).le 1).trans (uses3_succ t).ge
  · have hout : InOutput L (g / L.block) (stage2 t).val l := by
      unfold InOutput InShared
      exact ⟨hsp, hlc, h1, h3⟩
    refine .inr ⟨hw, hout, by rw [block_mod hpre]; exact ho, ?_⟩
    rw [cnt_af hled (stage2 t), cnt_pe hled (stage2 t), i1, i267]
    exact (Nat.add_le_add_right (uses2_self t).le 1).trans (uses2_succ t).ge

/-- `UnionFacts.thread` for an access of the phase, for owner functions `O` with
`O.out = outOwner P`: the classes `input` and `output`. -/
theorem union_thread {O : Owners} (hO : O.out = outOwner P) {a : Acc} {w : Bool} {l : Loc}
    {c : Nat} (hacc : X.Access (g, k) a w) (hcov : a.Covers l) (hl : InUnion L c l) :
    g / L.block = c ∧ 1 ≤ okPolls (Bar.state.loc L c) ((X.tr g).take k) ∧
      ThreadClass L X O c g k w l := by
  obtain ⟨rfl, hst, hbar, t, ⟨hw, hinp, hgate⟩ | ⟨hw, hout, hown, hgate⟩⟩ :=
    union_compute hpre hX hs hI hacc hcov hl
  · exact ⟨rfl, hst.ge, .input ⟨g % L.block, compute_at hpre hI⟩ (stage3 t)
      (computeThread_self hpre _) hw hbar hinp hgate⟩
  · exact ⟨rfl, hst.ge, .output ⟨g % L.block, compute_at hpre hI⟩ (stage2 t)
      (computeThread_self hpre _) hw hbar hout hgate (by rw [hO]; exact hown)⟩

omit hpre hX hs in
/-- `LifeFacts.state_polled`, for a thread at a state of the phase: it has polled the state
mbarrier of its block successfully (in the startup phase). -/
theorem state_polled : 1 ≤ okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take k) := by
  obtain ⟨pos, hR, hled, -⟩ := hI
  cases pos with
  | entry => exact (cnt_entry hled).2.2.ge
  | tile t n => exact (cnt_state hled).ge

omit hpre hX hs in
/-- `UnionFacts.polled` for an event of the phase: none has seven `bar.sync 0` before it. -/
theorem union_polled {c : Nat} (st : Fin 3) (a : Fin 128) (hga : g = computeThread L c a)
    (h7 : 7 ≤ bar0Before X (g, k)) :
    uses 3 (ctaTiles P c) st ≤ okPolls ((Bar.loadFull st).loc L c) ((X.tr g).take k) := by
  have h6 : bar0Before X (g, k) ≤ 6 := bar0_le hI
  omega

end

/-- `StateAccFacts.owner` for two accesses of the phase: two compute threads that access one
byte of the bfloat16 state copy in the tile loop are the same thread. -/
theorem stateAcc_owner (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    {g h j0 j0' k k' : Nat} {s s' : D} (hs : At (code L) X g k s)
    (hI : Inv P L X g j0 k s) (hs' : At (code L) X h k' s') (hI' : Inv P L X h j0' k' s')
    {a b : Acc} {w w' : Bool} {l : Loc} {c : Nat} (ha : X.Access (g, k) a w)
    (hb : X.Access (h, k') b w') (hca : a.Covers l) (hcb : b.Covers l)
    (hl : InStateAcc L c l) : g = h := by
  obtain ⟨h1, -, h2⟩ := stateAcc_own hpre hX hs hI ha hca hl
  obtain ⟨h3, -, h4⟩ := stateAcc_own hpre hX hs' hI' hb hcb hl
  have e1 := Nat.div_add_mod g L.block
  have e2 := Nat.div_add_mod h L.block
  rw [← h1, ← h2] at e1
  rw [← h3, ← h4] at e2
  exact e1.symm.trans e2

/-! ### Earlier events: the barrier schedule, the fences, the rows -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads) {j0 k : Nat} {s0 s : D} (h0 : At (code L) X g j0 s0)
  (hin : In P L X g j0 s0) (hs : At (code L) X g k s) (hI : Inv P L X g j0 k s)
include hpre hX hg h0 hin hs hI

/-- **The barrier events before a state of the phase** are the thread's `bar.sync 0` and its
named barriers, when there are five barrier events before the entry (`hB`). -/
theorem bars_count (hk : k ≤ (X.tr g).length)
    (hB : ((X.tr g).take j0).countP Execution.isBar = 5) :
    ((X.tr g).take k).countP Execution.isBar =
      ((X.tr g).take k).countP (Execution.isBarId 0) +
        ((X.tr g).take k).countP (Execution.isBarId 8) := by
  have hjk : j0 ≤ k := by
    obtain ⟨pos, -, -, h, -⟩ := hI
    exact h
  have h1 : ((X.tr g).take k).countP otherBar = ((X.tr g).take j0).countP otherBar :=
    countP_take_eq otherBar hjk fun i ev hi0 hik hev => by
      obtain ⟨si, hsi, pos, hR, -⟩ := inv_before hpre hX hg h0 hin hk hs hI hi0 hik.le
      exact (ev_at hpre hX hR hsi hev).otherBar
  have h2 := countP_isBar ((X.tr g).take j0)
  have h3 := countP_isBar ((X.tr g).take k)
  have h4 : ((X.tr g).take j0).countP (Execution.isBarId 0) = 5 := congrArg Led.bar0 hin.2
  omega

/-- `BarFacts.sched` for a barrier event of the phase. `hB`: the first `j0` events of the
thread (the events before the phase's entry) have exactly five barrier events. -/
theorem bar_sched (hB : ((X.tr g).take j0).countP Execution.isBar = 5) {pc id : Nat}
    {cnt : Option Nat} {mode : BarMode} (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩) :
    (id, cnt, mode) = barSched (decide (g % L.block < 128)) (ctaTiles P (g / L.block))
      (((X.tr g).take k).countP Execution.isBar) := by
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hc := bars_count hpre hX hg h0 hin hs hI hk hB
  have hd : decide (g % L.block < 128) = true := decide_eq_true (compute_at hpre hI)
  rw [hc, ctaTiles_eq hpre, hd]
  unfold barSched
  obtain ⟨-, rfl, ⟨-, rfl, rfl, -, h5, h8⟩ | ⟨t, -, rfl, rfl, -, h6, h8, ht⟩⟩ :=
    bar_compute hpre hX hs hI he
  · have h5' : ((X.tr g).take k).countP (Execution.isBarId 0) = 5 := h5
    rw [h5', h8, ite_eq_right (by rintro ⟨-, h, -⟩; omega)]
  · have h6' : ((X.tr g).take k).countP (Execution.isBarId 0) = 6 := h6
    rw [h6', h8, ite_eq_left ⟨rfl, by omega, by omega⟩]

omit hg in
/-- **The `bar.sync 0` of the phase is the event at the entry index.** -/
theorem bar0_index {pc : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar 0 cnt mode⟩) : k = j0 := by
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨-, -, ⟨hA, -⟩ | ⟨t, -, h8, -⟩⟩ := bar_compute hpre hX hs hI he
  · exact entry_at hpre hX h0 hin hk hA
  · exact absurd h8 (by decide)

omit hg in
/-- `UnionFacts.bar_fence` for the `bar.sync 0` of the phase (the thread's sixth, at
instruction 1402). `hF`: the event before the phase's entry is the proxy fence (instruction
1401, the last event of the phase before). -/
theorem bar_fence
    (hF : 0 < j0 ∧ ∃ pcf, X.get (g, j0 - 1) =
      some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩)
    {pc : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar 0 cnt mode⟩)
    (hb : bar0Before X (g, k) = 5 ∨ bar0Before X (g, k) = 7) :
    0 < k ∧ ∃ pcf, X.get (g, k - 1) =
      some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩ := by
  obtain rfl := bar0_index hpre hX h0 hin hs hI he
  exact hF

omit hI in
/-- **The two events before the second arrival of a tile**: the proxy fence and the first
arrival. -/
theorem before_arriveE {t : Nat} (hk : k ≤ (X.tr g).length)
    (hA : InvAt P L X g j0 k (.tile t 267) s) :
    2 ≤ k ∧ X.get (g, k - 2) = some ⟨2914, .fenceProxy (.async (some (.shared .cta))) none⟩ ∧
      X.get (g, k - 1) = some ⟨2920,
        .arrive ((Bar.storeFull (stage2 t)).loc L (g / L.block)) 0 1 true .cta⟩ := by
  obtain ⟨hk2, s2, hs2, hA2⟩ := back hpre hX hg h0 hin hk hs hA 2 (by decide)
  obtain ⟨-, s1, hs1, hA1⟩ := back hpre hX hg h0 hin hk hs hA 1 (by decide)
  obtain ⟨e2, he2⟩ : ∃ e2, X.get (g, k - 2) = some e2 :=
    ⟨_, List.getElem?_eq_getElem (show k - 2 < (X.tr g).length by omega)⟩
  obtain ⟨e1, he1⟩ : ∃ e1, X.get (g, k - 1) = some e1 :=
    ⟨_, List.getElem?_eq_getElem (show k - 1 < (X.tr g).length by omega)⟩
  have hev2 : EvAt P L g (.tile t 265) e2 := ev_at hpre hX hA2.1 hs2 he2
  have hev1 : EvAt P L g (.tile t 266) e1 := ev_at hpre hX hA1.1 hs1 he1
  rw [evAt_265.mp hev2] at he2
  rw [evAt_266.mp hev1] at he1
  exact ⟨hk2, he2, he1⟩

/-- `LoadFacts.in_fence` for an arrival of the phase on the "empty" mbarrier of an input stage:
the proxy fence of the tile (instruction 2914) is two events before the arrival, after every
earlier memory access of the thread. -/
theorem in_fence {i pce tx cnt : Nat} {a : Acc} {w : Bool} {st : Fin 3} {rel : Bool}
    {sc : MbarScope} (hacc : X.Access (g, i) a w) (hik : i < k)
    (he : X.get (g, k) =
      some ⟨pce, .arrive ((Bar.loadEmpty st).loc L (g / L.block)) tx cnt rel sc⟩) :
    ∃ f pcf, i < f ∧ f < k ∧
      X.get (g, f) = some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩ := by
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨-, -, -, -, -, t, -, ⟨-, -, hm, -⟩ | ⟨hA, -⟩⟩ := arrive_compute hpre hX hs hI he
  · cases (Bar.loc_inj hm).1
  · obtain ⟨hk2, hf, ha⟩ := before_arriveE hpre hX hg h0 hin hs hk hA
    obtain ⟨ev, hev, hkind⟩ := access_event hacc
    refine ⟨k - 2, 2914, ?_, by omega, hf⟩
    by_contra hlt
    obtain rfl | rfl : i = k - 1 ∨ i = k - 2 := by omega
    · rw [ha] at hev
      obtain rfl := Option.some.inj hev
      rcases hkind with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    · rw [hf] at hev
      obtain rfl := Option.some.inj hev
      rcases hkind with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- `StoreFacts.out_fence` for an arrival of the phase on the "full" mbarrier of an output
stage: the proxy fence of the tile (instruction 2914) is the event before the arrival, after
every earlier memory access of the thread. -/
theorem out_fence {i pce tx cnt : Nat} {a : Acc} {w : Bool} {o : Fin 2} {rel : Bool}
    {sc : MbarScope} (hacc : X.Access (g, i) a w) (hik : i < k)
    (he : X.get (g, k) =
      some ⟨pce, .arrive ((Bar.storeFull o).loc L (g / L.block)) tx cnt rel sc⟩) :
    ∃ f pcf, i < f ∧ f < k ∧
      X.get (g, f) = some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩ := by
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨-, -, -, -, -, t, -, ⟨hA, -⟩ | ⟨-, -, hm, -⟩⟩ := arrive_compute hpre hX hs hI he
  · obtain ⟨hk1, s1, hs1, hA1⟩ := back hpre hX hg h0 hin hk hs hA 1 (by decide)
    obtain ⟨e1, he1⟩ : ∃ e1, X.get (g, k - 1) = some e1 :=
      ⟨_, List.getElem?_eq_getElem (show k - 1 < (X.tr g).length by omega)⟩
    have hev1 : EvAt P L g (.tile t 265) e1 := ev_at hpre hX hA1.1 hs1 he1
    rw [evAt_265.mp hev1] at he1
    obtain ⟨ev, hev, hkind⟩ := access_event hacc
    refine ⟨k - 1, 2914, ?_, by omega, he1⟩
    by_contra hlt
    obtain rfl : i = k - 1 := by omega
    rw [he1] at hev
    obtain rfl := Option.some.inj hev
    rcases hkind with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  · cases (Bar.loc_inj hm).1

/-- `StoreCover.matrix_len` for a write event of the phase: the write of an `stmatrix` lane
carries the 16 bytes the lane received at the instruction's matrix event, one event earlier.
(The entry is needed: the bytes are part of the state's site, and that there are 16 of them is
a fact about the step that led to the state.) -/
theorem matrix_len {pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) : bs.length = a.size := by
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨pos, hA, hev⟩ := event_at hpre hX hs hI he
  obtain ⟨t, n, rfl, ha, rfl, hw⟩ := hev.wr
  have hn : n < 268 := hA.1.facts.pos
  obtain ⟨h2, -, hsz, -⟩ := acc_tab n hn ha
  have h3 : 3 ≤ n := by
    rcases Nat.lt_or_ge n 3 with h | h
    · obtain rfl : n = 2 := by omega
      cases hw
    · exact h
  obtain ⟨-, s1, e1, hs1, hA1, he1, hnext⟩ := step_back hpre hX hg h0 hin hk hs hA h3
  obtain ⟨site1, w1, p1, x1⟩ := s1
  have hw' : isWr (skOf (n - 1 + 1)) = true := by
    rw [show n - 1 + 1 = n by omega]
    exact hw
  obtain ⟨j, row, hsite, hlen, hall⟩ :=
    st_row (show n - 1 < 268 by omega) hw' hA1.1.site hnext
  obtain ⟨tt, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hs
  obtain ⟨site, w, p, x⟩ := s
  rcases acc_at hpre hA.1.facts hA.1.site hat hc hf ha with ⟨bs', -, hw2⟩ |
    ⟨j', row', hsite', hkind, -⟩
  · rw [hw] at hw2
    cases hw2
  · obtain rfl : site = .matrixStoreWr j row := hsite
    obtain ⟨-, rfl⟩ := Site.matrixStoreWr.inj hsite'
    cases hkind
    show row.reduceOption.length = (addrOf n).2.2
    rw [reduceOption_length hall, hlen, hsz hw]

/-- `StoreCover.out_cover` for an arrival of the phase on the "full" mbarrier of an output
stage: the thread wrote each byte it owns (`outOwner`) of the stage's output buffer at one of
its two row writes of the tile (`stmatrix` 0 and 1, 101 and 99 events before the arrival),
after its previous arrival on that mbarrier. -/
theorem out_cover {pc tx cnt : Nat} {rel : Bool} {sc : MbarScope} (o : Fin 2) {l : Loc}
    (he : X.get (g, k) =
      some ⟨pc, .arrive ((Bar.storeFull o).loc L (g / L.block)) tx cnt rel sc⟩)
    (hl : InOutput L (g / L.block) o.val l) (hown : outOwner P l = g % L.block) :
    ∃ i pcw aw bs, i < k ∧ X.get (g, i) = some ⟨pcw, .wr aw bs⟩ ∧ aw.Covers l ∧
      arrivals ((Bar.storeFull o).loc L (g / L.block)) ((X.tr g).take i) =
        arrivals ((Bar.storeFull o).loc L (g / L.block)) ((X.tr g).take k) := by
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨-, -, -, -, -, t, -, ⟨hA, -, hm, -⟩ | ⟨-, -, hm, -⟩⟩ :=
    arrive_compute hpre hX hs hI he
  swap
  · cases (Bar.loc_inj hm).1
  obtain rfl : o = stage2 t := Bar.storeFull.inj (Bar.loc_inj hm).1
  have hc : tid g < 128 := refAt_compute hA.1
  rw [block_mod hpre] at hown
  obtain ⟨hsp, hlc, hlo, hhi⟩ := hl
  have hlo' : L.sharedBase + (86912 + 4096 * (t % 2)) ≤ l.addr := hlo
  have hhi' : l.addr < L.sharedBase + (86912 + 4096 * (t % 2 + 1)) := hhi
  have hbase := hpre.sharedBase
  have b2 : t % 2 < 2 := Nat.mod_lt _ (by decide)
  have hwl : warpOff g = 1024 * (tid g / 32) := rfl
  have hll : laneOff g = 16 * (tid g % 32) := rfl
  -- the row write at position `n` of the tile, `d` events before the arrival
  have key : ∀ d n, d + n = 266 → (n = 165 ∨ n = 167) → (accOf P L g t n).Covers l →
      ∃ i pcw aw bs, i < k ∧ X.get (g, i) = some ⟨pcw, .wr aw bs⟩ ∧ aw.Covers l ∧
        arrivals ((Bar.storeFull (stage2 t)).loc L (g / L.block)) ((X.tr g).take i) =
          arrivals ((Bar.storeFull (stage2 t)).loc L (g / L.block)) ((X.tr g).take k) := by
    intro d n hdn hn hcov
    obtain ⟨hdk, sd, hsd, hAd⟩ := back hpre hX hg h0 hin hk hs hA d (by omega)
    rw [show 266 - d = n by omega] at hAd
    obtain ⟨ed, hed⟩ : ∃ ed, X.get (g, k - d) = some ed :=
      ⟨_, List.getElem?_eq_getElem (show k - d < (X.tr g).length by omega)⟩
    have hevd : EvAt P L g (.tile t n) ed := ev_at hpre hX hAd.1 hsd hed
    rw [evAt_body (by omega) (by omega)] at hevd
    have hwr : ∃ bs, ed.kind = .wr (accOf P L g t n) bs := by
      rcases hn with rfl | rfl
      · rw [ite_eq_right (by decide)] at hevd
        rcases hevd with ⟨bs, -, hw⟩ | ⟨bs, hkd, -⟩
        · cases hw
        · exact ⟨bs, hkd⟩
      · rw [ite_eq_right (by decide)] at hevd
        rcases hevd with ⟨bs, -, hw⟩ | ⟨bs, hkd, -⟩
        · cases hw
        · exact ⟨bs, hkd⟩
    obtain ⟨bs, hkd⟩ := hwr
    obtain ⟨pcw, kd⟩ := ed
    simp only at hkd
    subst hkd
    refine ⟨k - d, pcw, _, bs, by omega, hed, hcov, ?_⟩
    rw [cnt_af hAd.2.1 (stage2 t), cnt_af hA.2.1 (stage2 t),
      show ind 267 n = 0 from ite_eq_right (show ¬ 267 ≤ n by omega)]
    rfl
  -- the byte's offset `y` in its buffer
  obtain ⟨y, hy, hy4⟩ : ∃ y, l.addr = P.sharedBase + 86912 + 4096 * (t % 2) + y ∧ y < 4096 :=
    ⟨l.addr - (P.sharedBase + 86912 + 4096 * (t % 2)), by omega, by omega⟩
  have hmod : (l.addr - (P.sharedBase + 86912)) % 4096 = y := by
    rw [hy]
    omega
  unfold outOwner at hown
  rw [hmod] at hown
  have hinv := outOwner_inv hy4
  rw [hown] at hinv
  by_cases hh : y % 1024 < 512
  · refine key 101 165 rfl (.inl rfl)
      (show l.space = Space.shared ∧ l.cta = g / L.block ∧ regVal P g t 1672 + 0 ≤ l.addr ∧
        l.addr < regVal P g t 1672 + 0 + 16 from ⟨hsp, hlc, ?_, ?_⟩)
    · have e1 := rv_1672 (P := P) (g := g) (t := t)
      omega
    · have e1 := rv_1672 (P := P) (g := g) (t := t)
      omega
  · refine key 99 167 rfl (.inr rfl)
      (show l.space = Space.shared ∧ l.cta = g / L.block ∧ regVal P g t 1677 + 0 ≤ l.addr ∧
        l.addr < regVal P g t 1677 + 0 + 16 from ⟨hsp, hlc, ?_, ?_⟩)
    · have e1 := rv_1677 (P := P) (g := g) (t := t)
      omega
    · have e1 := rv_1677 (P := P) (g := g) (t := t)
      omega

end

/-! ### At the exit of the phase -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads) {j0 j : Nat} {s0 s1 : D} (h0 : At (code L) X g j0 s0)
  (hin : In P L X g j0 s0) (hs1 : At (code L) X g j s1) (hout : Out P L X g j0 j s1)
include hout

/-- **The counts at the exit of the phase** (the state at instruction 3113, the first
`bar.sync 0` of the epilogue, before its event): six `bar.sync 0`, one named barrier per tile,
the poll of the state mbarrier, and for each stage one successful poll and one arrival per tile
that uses the stage. -/
theorem exit_counts :
    ((X.tr g).take j).countP (Execution.isBarId 0) = 6 ∧
      ((X.tr g).take j).countP (Execution.isBarId 8) = tilesOf P g ∧
      okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take j) = 1 ∧
      (∀ o : Fin 2, okPolls ((Bar.storeEmpty o).loc L (g / L.block)) ((X.tr g).take j) =
          uses 2 (tilesOf P g) o.val ∧
        arrivals ((Bar.storeFull o).loc L (g / L.block)) ((X.tr g).take j) =
          uses 2 (tilesOf P g) o.val) ∧
      ∀ st : Fin 3, okPolls ((Bar.loadFull st).loc L (g / L.block)) ((X.tr g).take j) =
          uses 3 (tilesOf P g) st.val ∧
        arrivals ((Bar.loadEmpty st).loc L (g / L.block)) ((X.tr g).take j) =
          uses 3 (tilesOf P g) st.val := by
  have hl : ledOf L (g / L.block) ((X.tr g).take j) = ledExit P g := hout.2.1
  refine ⟨congrArg Led.bar0 hl, congrArg Led.bar8 hl, congrArg Led.pollS hl, fun o => ?_,
    fun st => ?_⟩
  · fin_cases o
    · exact ⟨congrArg Led.pe0 hl, congrArg Led.af0 hl⟩
    · exact ⟨congrArg Led.pe1 hl, congrArg Led.af1 hl⟩
  · fin_cases st
    · exact ⟨congrArg Led.pf0 hl, congrArg Led.ae0 hl⟩
    · exact ⟨congrArg Led.pf1 hl, congrArg Led.ae1 hl⟩
    · exact ⟨congrArg Led.pf2 hl, congrArg Led.ae2 hl⟩

include hpre in
/-- `LifeFacts.full_polled` and `UnionFacts.polled`, from the exit of the phase on: a compute
thread that has left the tile loop has polled the "full" mbarrier of each input stage
successfully once per tile that uses the stage. -/
theorem exit_polled (st : Fin 3) {i : Nat} (hji : j ≤ i) :
    uses 3 (ctaTiles P (g / L.block)) st ≤
      okPolls ((Bar.loadFull st).loc L (g / L.block)) ((X.tr g).take i) := by
  rw [ctaTiles_eq hpre, ← ((exit_counts hout).2.2.2.2 st).1]
  exact (List.take_sublist_take_left hji).countP_le

/-- `LifeFacts.state_polled`, from the exit of the phase on. -/
theorem exit_state_polled {i : Nat} (hji : j ≤ i) :
    1 ≤ okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take i) := by
  rw [← (exit_counts hout).2.2.1]
  exact (List.take_sublist_take_left hji).countP_le

include hpre hX hg h0 hin hs1

/-- **The exit is the first**: every followed state between the entry and the exit state
satisfies the invariant (the event of an exit state, a `bar.sync 0`, counts, so the thread
cannot have been at an exit state before). -/
theorem exit_first (hj : j ≤ (X.tr g).length) {i : Nat} (hi0 : j0 ≤ i) (hij : i < j) :
    ∃ si, At (code L) X g i si ∧ Inv P L X g j0 i si := by
  obtain ⟨si, hsi⟩ := followed_of_le hs1 hij.le
  refine ⟨si, hsi, ?_⟩
  rcases inv_at hpre hX hg h0 hin hi0 (by omega) hsi with h | ⟨j', s', -, h2, hs', hout'⟩
  · exact h
  · obtain ⟨e', he'⟩ : ∃ e', X.get (g, j') = some e' :=
      ⟨_, List.getElem?_eq_getElem (show j' < (X.tr g).length by omega)⟩
    have hpc : s'.site.pc ∈ bar0Pcs := by
      rw [hout'.1.site]
      decide
    have hev := bar0_event (sounds hpre) hX he' hs' hpc
    have hc : e'.counts = true := by
      rw [hev]
      rfl
    have h1 := counted_succ hout'.2.2.1 he'
    rw [hout'.2.2.2, hc] at h1
    simp only [ite_true] at h1
    have h3 := counted_mono X g j0 (show j' + 1 ≤ j by omega)
    rw [h1, hout.2.2.2] at h3
    omega

/-- **The barrier events at the exit of the phase**: six `bar.sync 0` and one named barrier per
tile, when there are five barrier events before the entry (`hB`). This is the hypothesis `hT`
of the Epilogue's `bar_sched`. -/
theorem exit_bars (hj : j ≤ (X.tr g).length)
    (hB : ((X.tr g).take j0).countP Execution.isBar = 5) :
    ((X.tr g).take j).countP Execution.isBar = 6 + ctaTiles P (g / L.block) := by
  have h1 : ((X.tr g).take j).countP otherBar = ((X.tr g).take j0).countP otherBar :=
    countP_take_eq otherBar hout.2.2.1 fun i ev hi0 hik hev => by
      obtain ⟨si, hsi, pos, hR, -⟩ := exit_first hpre hX hg h0 hin hs1 hout hj hi0 hik
      exact (ev_at hpre hX hR hsi hev).otherBar
  have h2 := countP_isBar ((X.tr g).take j0)
  have h3 := countP_isBar ((X.tr g).take j)
  have h4 : ((X.tr g).take j0).countP (Execution.isBarId 0) = 5 := congrArg Led.bar0 hin.2
  obtain ⟨h5, h6, -⟩ := exit_counts hout
  rw [ctaTiles_eq hpre]
  omega

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute.Proto

end
end
