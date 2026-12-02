-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Cluster.Unit
import Kernels.InklingRelDecode.Proof.Common.RoleView.Mma
public import Kernels.InklingRelDecode.Proof.Common.WarpCollective
public import Kernels.InklingRelDecode.Proof.Lib.TcBlock

/-! ## Mma.Export.BlockCommits -/

section

/-! # The block of a QK or PV issue

A QK issue of block `b` follows `b + 1` ready polls and `b - 1` PV polls and writes the score
buffer `b % 2`; a PV issue of block `b - 1` follows `b` PV polls and writes the accumulator. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private def qkLits_BlockCommits : List Nat := [2483,2486,2488,2490,2492,2494,2496,2498]

private def pvLits_BlockCommits : List Nat := [2530,2533,2535,2537,2539,2541,2543,2545]

private theorem qk_site_BlockCommits (s : Site) (hit : s.pc ∈ qkLits_BlockCommits)
    : ∃ j, s = .qk j := by
  cases s <;> first | exact ⟨_,rfl⟩ | exact absurd hit (by decide +kernel) |
    (rename_i j; fin_cases j <;> exact absurd hit (by decide +kernel))

private theorem pv_site_BlockCommits (s : Site) (hit : s.pc ∈ pvLits_BlockCommits)
    : ∃ j, s = .pv j := by
  cases s <;> first | exact ⟨_,rfl⟩ | exact absurd hit (by decide +kernel) |
    (rename_i j; fin_cases j <;> exact absurd hit (by decide +kernel))

/-- **A QK issue**: of block `b`, writing the score buffer of its parity. -/
public theorem qk_block {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (qk : ∃ j : Fin 8, pc = Lib.qkIssue j) :
    ∃ b, dst = 128*(b%2) ∧ V5.pollRound 2462 ((X.tr g).take k) = b+1 ∧
      V5.pollRound 2510 ((X.tr g).take k) = b-1 ∧ g%L.block/32 = 7 ∧
      ∀ j : Fin 8, pc = Lib.qkIssue j → acc = decide (j.val ≠ 0) ∧
        s.a = ⟨((L.sharedBase + 196608) / 16 + (2 * (j.val % 4) + 512 * (j.val / 4))) * 16, 0,
          1024, 0, false, false, .b128⟩ ∧
        s.b = ⟨((L.sharedBase + 32768 * (b % 3)) / 16 + (2 * (j.val % 4) + 1024 * (j.val / 4))) *
          16, 0, 1024, 0, false, false, .b128⟩ := by
  have lits : pc ∈ qkLits_BlockCommits := by
    obtain ⟨j,rfl⟩ := qk
    fin_cases j <;> decide
  have range : ∀ p ∈ qkLits_BlockCommits, 2422 < p ∧ p < 2557 := by decide +kernel
  obtain ⟨d, hs, pcs, warp, -, -, qr, pr, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (fun _ => nofun) (range _ lits).1 (range _ lits).2
  obtain ⟨-, R, t, ins, o, ht, hz, hc, ff⟩ :=
    Common.RoleView.atMma_fired_zero hp hX base hs he (fun _ => nofun)
  change pc = d.site.pc at pcs
  subst pcs
  obtain ⟨st,i,v⟩ := d
  obtain ⟨jj,rfl⟩ := qk_site_BlockCommits st lits
  obtain ⟨dstEq,-,hacc⟩ := q_dst hz jj ht hc ff
  change V5.pollRound 2462 _ = i+1 at qr
  change V5.pollRound 2510 _ = i-1 at pr
  refine ⟨i,dstEq,qr,pr,warp,fun j hj => ?_⟩
  have same : ∀ j jj : Fin 8, Lib.qkIssue j = qkPc jj → j = jj := by decide
  obtain rfl := same j jj hj.symm
  obtain ⟨-, -, ha, hb, -⟩ := q_operands hp j ht hc ff
  exact ⟨hacc, ha, hb⟩

private theorem pv_block' {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (pv : ∃ j : Fin 8, pc = Lib.pvIssue j) :
    ∃ b, dst = 256 ∧ V5.pollRound 2510 ((X.tr g).take k) = b ∧ 1 ≤ b ∧
      V5.pollRound 2462 ((X.tr g).take k) ≤ b+1 ∧
      (∃ j : Fin 8, s.aTmem = some (128*((b-1)%2)+8*j.val)) ∧ g%L.block/32 = 7 ∧
      (∀ j : Fin 8, pc = Lib.pvIssue j → acc = decide (j.val ≠ 0 ∨ 2 ≤ b)) ∧
      (∀ j : Fin 8, pc = Lib.pvIssue j → s.aTmem = some (128 * ((b - 1) % 2) + 8 * j.val)) ∧
      ∀ j : Fin 8, pc = Lib.pvIssue j →
        s.b = ⟨((L.sharedBase + 98304 + 32768 * ((b - 1) % 3)) / 16 + 128 * j.val) * 16, 16384,
          1024, 0, false, false, .b128⟩ := by
  have lits : pc ∈ pvLits_BlockCommits := by
    obtain ⟨j,rfl⟩ := pv
    fin_cases j <;> decide
  have range : ∀ p ∈ pvLits_BlockCommits, 2422 < p ∧ p < 2557 := by decide +kernel
  obtain ⟨d, hs, pcs, warp, loop, -, qr, pr, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (fun _ => nofun) (range _ lits).1 (range _ lits).2
  obtain ⟨-, R, t, ins, o, ht, hz, hc, ff⟩ :=
    Common.RoleView.atMma_fired_zero hp hX base hs he (fun _ => nofun)
  change pc = d.site.pc at pcs
  subst pcs
  obtain ⟨st,i,v⟩ := d
  obtain ⟨jj,rfl⟩ := pv_site_BlockCommits st lits
  obtain ⟨dstEq,aEq,-,hacc⟩ := v_dst hz jj ht hc ff
  change V5.pollRound 2510 _ = i at pr
  change V5.pollRound 2462 _ = min (i+1) (low v) at qr
  change 0 < i ∧ _ at loop
  obtain ⟨-, -, -, hb, -⟩ := v_operands hp jj ht hc ff
  have same : ∀ j jj : Fin 8, Lib.pvIssue j = pvPc jj → j = jj := by decide
  refine ⟨i,dstEq,pr,loop.1,by omega,⟨jj,aEq⟩,warp,fun j hj => ?_,fun j hj => ?_,
    fun j hj => ?_⟩
  · obtain rfl := same j jj hj.symm
    have := loop.1
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte] at hacc
      rw [hacc]
      simp only [h0, ne_eq, not_true_eq_false, false_or]
      by_cases h1 : i = 1 <;> simp [h1]; omega
    · simp only [h0, ↓reduceIte] at hacc
      simp [hacc, h0]
  · obtain rfl := same j jj hj.symm
    simpa using aEq
  · obtain rfl := same j jj hj.symm
    exact hb


/-- **A PV issue**: of block `b - 1`, writing the accumulator. -/
public theorem pv_block {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (pv : ∃ j : Fin 8, pc = Lib.pvIssue j) :
    ∃ b, dst = 256 ∧ V5.pollRound 2510 ((X.tr g).take k) = b ∧ 1 ≤ b ∧
      V5.pollRound 2462 ((X.tr g).take k) ≤ b+1 ∧
      (∃ j : Fin 8, s.aTmem = some (128*((b-1)%2)+8*j.val)) ∧ g%L.block/32 = 7 ∧
      ∀ j : Fin 8, pc = Lib.pvIssue j → acc = true → 1 ≤ j.val ∨ 2 ≤ b := by
  obtain ⟨b, d, p, o, r, a, w, h, -, -⟩ := pv_block' hp hX hf base he pv
  refine ⟨b, d, p, o, r, a, w, fun j hj ha => ?_⟩
  have := h j hj
  rw [ha] at this
  have h2 := (by simpa using this.symm : ¬ j = 0 ∨ 2 ≤ b)
  rcases h2 with h2 | h2
  · left
    have := Fin.val_ne_of_ne h2
    simp at this
    omega
  · exact .inr h2

/-- **The accumulate flag of a PV issue**: step `0` of ordinal `1` overwrites, every other step
accumulates. -/
public theorem pv_acc {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (pv : ∃ j : Fin 8, pc = Lib.pvIssue j) :
    ∃ b, V5.pollRound 2510 ((X.tr g).take k) = b ∧
      (∀ j : Fin 8, pc = Lib.pvIssue j → acc = decide (j.val ≠ 0 ∨ 2 ≤ b)) ∧
      ∀ j : Fin 8, pc = Lib.pvIssue j → s.aTmem = some (128 * ((b - 1) % 2) + 8 * j.val) := by
  obtain ⟨b, -, p, -, -, -, -, h, hA, -⟩ := pv_block' hp hX hf base he pv
  exact ⟨b, p, h, hA⟩

/-- **The V operand of a PV issue** of block `b - 1`: the descriptor of its step, in the V tile
of the slot `(b - 1) % 3`. -/
public theorem pv_desc {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (pv : ∃ j : Fin 8, pc = Lib.pvIssue j) :
    ∃ b, V5.pollRound 2510 ((X.tr g).take k) = b ∧ ∀ j : Fin 8, pc = Lib.pvIssue j →
      s.b = ⟨((L.sharedBase + 98304 + 32768 * ((b - 1) % 3)) / 16 + 128 * j.val) * 16, 16384,
        1024, 0, false, false, .b128⟩ := by
  obtain ⟨b, -, p, -, -, -, -, -, -, d⟩ := pv_block' hp hX hf base he pv
  exact ⟨b, p, d⟩

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Coll -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX

/-- The shuffle ordinal before either wait, as a function of the poll's own round
and the split length. The first shuffle belongs to Startup. -/
public theorem poll_shuffles {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (_hw : g%L.block/32=7) (he : X.get (g,k)=some e) (hu : ∀ f,e.kind≠.ub f)
    (pc : e.pc=2462 ∨ e.pc=2510) :
    let es := (X.tr g).take k
    let r := V5.pollRound e.pc es
    let c := L.ctaidOf (g/L.block)
    es.countP Execution.isShfl = if e.pc=2462 then 1+r+(r-1)
      else 1+min (r+2) (Q.numIters (c.get .z) (c.get .x))+r := by
  obtain ⟨⟨s, i, v⟩, -, eq, -, loop, ref, hq, hp', bal⟩ :=
    Common.RoleView.mma_state_view hp hX hf he hu (by omega) (by omega)
  have only (s : Site) : (s.pc=2462 → s=.kvWait) ∧ (s.pc=2510 → s=.pWait) := by
    cases s <;> first | decide | (rename_i j; revert j; decide +kernel)
  dsimp only
  rcases pc with pc | pc
  · obtain rfl := (only s).1 (eq ▸ pc)
    simp only [pc, ↓reduceIte]
    change V5.pollRound 2462 _ = i at hq
    change V5.pollRound 2510 _ = i - 1 at hp'
    change ((X.tr g).take k).countP Execution.isShfl + 0 = _ at bal
    omega
  · obtain rfl := (only s).2 (eq ▸ pc)
    simp only [pc, show (2510 = 2462) = False by decide, ↓reduceIte]
    have limit := ref_count ref rfl
    change low v = _ at limit
    have pos : 0 < i := loop.1
    change V5.pollRound 2462 _ = min (i + 1) (low v) at hq
    change V5.pollRound 2510 _ = i - 1 at hp'
    change ((X.tr g).take k).countP Execution.isShfl + 0 = _ at bal
    rw [limit] at hq
    change V5.pollRound 2462 _ = min (i + 1) (Q.numIters _ _) at hq
    omega

/-- A KV-empty commit is past the ready broadcast for each ready poll in its prefix. -/
public theorem empty_shuffles {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (_warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨2546,.tc (.commit sp)⟩) :
    let es := (X.tr g).take k
    let r := V5.pollRound 2462 es
    1+r+(r-1) ≤ es.countP Execution.isShfl := by
  obtain ⟨⟨s, i, v⟩, -, pc, -, -, -, ready, prob, bal⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (by simp)
      (by decide : 2422 < 2546) (by decide : 2546 < 2557)
  have only (s : Site) : 2546 = s.pc → s = .pvCommit1 := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain rfl := only s pc
  change V5.pollRound 2462 _ = min (i + 1) (low v) at ready
  change V5.pollRound 2510 _ = i at prob
  change ((X.tr g).take k).countP Execution.isShfl + 0 = _ at bal
  dsimp only
  omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.CollLast -/

section

public section

/-! # What follows a blocking event of the MMA warp

A blocking event of the MMA warp is followed by a state at no collective. The machine does not
stop after it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem blk_sites : ∀ s : Mma.Site, s ≠ .dispatch → s.pc ∈ Lib.blockPcs →
    s = .setMaxReg ∨ s = .bar0 ∨ s = .bar1 ∨ s = .setMaxRegInc := by
  intro s
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem next_block {L g} (d : Mma.D) (e : Event) (hx : d.site ≠ .dispatch)
    (hb : d.site.pc ∈ Lib.blockPcs) :
    ∃ d', Mma.next L g d e = some (some d') ∧
      (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs) := by
  rcases blk_sites _ hx hb with h | h | h | h <;> simp only [Mma.next, h]
  all_goals first
    | exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩
    | (try simp only [Mma.startSite]
       repeat' split
       all_goals exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩)

public theorem block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2422 ≤ e.pc ∧ e.pc < 2557) (hb : e.pc ∈ Lib.blockPcs) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e :=
  Common.RoleView.mma_block hp hX hf he hu nu hr hb
    (fun d hx hpc => next_block d e hx (hpc ▸ hb))

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end
end

/-! ## Mma.Export.CommitNext -/

section

/-! # The notification after the last PV step

The event after the last PV step of an iteration, if it is observed and not a fault, is the
empty-slot commit of that iteration's ordinal. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem pv_seven (s : Site) (h : s.pc = Lib.pvIssue 7) : s = .pv 7 := by
  cases s <;> first | exact absurd h (by decide) | (rename_i j; fin_cases j <;>
    first | rfl | exact absurd h (by decide))

/-- **The empty commit follows the last PV step**. -/
public theorem pv_commit_next {Q L m X g k pc dst s acc mask ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩) (h7 : pc = Lib.pvIssue 7)
    (hn : X.get (g,k+1) = some ev) (hu : ∀ f, ev.kind ≠ .ub f) :
    ∃ sp, ev = ⟨2546,.tc (.commit sp)⟩ ∧
      V5.pollRound 2510 ((X.tr g).take (k+1)) = V5.pollRound 2510 ((X.tr g).take k) := by
  subst h7
  have hg := V5.Frame.lt_of_get hX he
  have nuk (f : Fault) : (⟨Lib.pvIssue 7,.tc (.mma dst s acc mask)⟩ : Event).kind ≠ .ub f := nofun
  obtain ⟨⟨st, i, v⟩, hs, pcs, -⟩ := Common.RoleView.mma_state_view hp hX hf he nuk
    (by change 2422 < Lib.pvIssue 7; decide) (by change Lib.pvIssue 7 < 2557; decide)
  obtain rfl := pv_seven st pcs.symm
  obtain ⟨d', hd, keep⟩ := Common.RoleView.atMma_succ hp hX hf hs he hn hu
  simp only [Mma.next, Mma.issueNext] at hd
  obtain rfl := Option.some.inj (Option.some.inj hd)
  have hs' := keep (by simp)
  obtain ⟨pc', R, t, ins, o, hat, hc, ff⟩ := Common.RoleView.atMma_fired hp hX hs' hn hu
  have kind := commit_shape (R := R) hp hg .empty hat hc ff
  obtain ⟨epc, ek⟩ := ev
  change epc = 2546 at pc'
  change ek = _ at kind
  subst pc' kind
  refine ⟨_, rfl, ?_⟩
  rw [List.take_add_one, show (X.tr g)[k]? = _ from he]
  simp [V5.pollRound, V5.okPollAt]

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Count -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX

private abbrev pcs := [2499,2546,2548,2553]

private theorem commit_pcs :
    V5.Domain.OpPcsFast kernel.code (Export.OpClass.isClass .tcCommit) pcs = true := by
  decide +kernel

private theorem commits (s : Site) : s.pc ∈ pcs → ∃ a : CommitSite, s = a.site := by
  cases s with
  | qkCommit => exact fun _ => ⟨.qk,rfl⟩
  | pvCommit1 => exact fun _ => ⟨.empty,rfl⟩
  | pvCommit2 => exact fun _ => ⟨.done,rfl⟩
  | finCommit => exact fun _ => ⟨.final,rfl⟩
  | qk j | pv j => fin_cases j <;> exact fun h => absurd h (by decide)
  | _ => exact fun h => absurd h (by decide)

private theorem commit_site {L m X g k pc sp} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k) = some ⟨pc,.tc (.commit sp)⟩) : pc ∈ pcs := by
  obtain ⟨_,bad⟩ | ⟨t,ins,o,_,hc,fire⟩ := V5.Core.get_source hX he
  · contradiction
  exact V5.Domain.OpPcsFast.mem commit_pcs hc (Export.OpClass.tcCommit_of fire rfl)

private theorem region : ∀ r ∈ pcs, 2422 < r ∧ r < 2557 := by decide

/-- Every observed commit is issued by warp seven, even before a CTA exits. -/
public theorem commit_warp {Q L m X g k pc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨pc,.tc (.commit sp)⟩) : g%L.block/32=7 := by
  have ⟨lo,hi⟩ := region _ (commit_site hX he)
  exact Common.RoleView.mma_warp_of_range hp hX hf he (by simp) lo hi

/-- Each commit targets rank zero of the issuing CTA. The ready/empty slot counts use
the successful polls that the warp has already made on that half of the loop. -/
public theorem commit (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hF : Follow Q L X) {g k pc : Nat} {sp : TcCommit.Spec} (hw : g % L.block / 32 = 7)
    (he : X.get (g,k) = some ⟨pc, .tc (.commit sp)⟩) :
    let es := (X.tr g).take k
    let c := g / L.block
    ∃ off, sp = ⟨.one, ⟨.shared,c,L.sharedBase + off⟩, 1, c, 1⟩ ∧
      ((pc = 2499 ∧ off = Iface.sReady ⟨(V5.pollRound 2462 es - 1) % 2, by omega⟩) ∨
       (pc = 2546 ∧ off = Iface.kvEmpty ⟨(V5.pollRound 2510 es - 1) % 3, by omega⟩) ∨
       (pc = 2548 ∧ off = Iface.oDone) ∨ (pc = 2553 ∧ off = Iface.oFinal)) := by
  have hpcs := commit_site hX he
  obtain ⟨R,⟨s,i,v⟩,t,ins,o,hat,_,hpc,hc,fire,hq,hp'⟩ :=
    Common.RoleView.mma_event_view hp hX hF hw he (fun _ => nofun)
      (region _ hpcs).1 (region _ hpcs).2
  change pc = s.pc at hpc
  obtain ⟨a,rfl⟩ := commits s (hpc ▸ hpcs)
  have hs := commit_shape hp (V5.Frame.lt_of_get hX he) a hat hc fire
  have hspec := TcKind.commit.inj (Kind.tc.inj hs)
  refine ⟨a.offset i,hspec,?_⟩
  cases a with
  | qk =>
    change V5.pollRound 2462 _ = i+1 at hq
    exact .inl ⟨hpc, by simp [CommitSite.offset, Iface.sReady, hq]⟩
  | empty =>
    change V5.pollRound 2510 _ = i at hp'
    exact .inr (.inl ⟨hpc, by simp [CommitSite.offset, Iface.kvEmpty, hp']⟩)
  | done => exact .inr (.inr (.inl ⟨hpc,rfl⟩))
  | final => exact .inr (.inr (.inr ⟨hpc,rfl⟩))

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end
