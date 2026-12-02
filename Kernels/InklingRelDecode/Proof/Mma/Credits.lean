-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Cluster.Unit
public import Kernels.InklingRelDecode.Proof.Common.LaneEvent
import Kernels.InklingRelDecode.Proof.Common.RoleView.Mma

/-! ## Mma.Export.DoneCredit -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem done_visit {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (_warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨2548,.tc (.commit sp)⟩) :
    let i := V5.pollRound 2510 ((X.tr g).take k)
    0 < i ∧ ((X.tr g).take k).countP Execution.isShfl =
        1+min (i+1) (Lib.blocksOf Q L (g/L.block))+i ∧
      ∃ d : Mma.D, Common.RoleView.AtMma Q L X g k d ∧
        Mma.measure d = 30*(Lib.blocksOf Q L (g/L.block)+1-i) := by
  obtain ⟨⟨s, i, v⟩, hs, pc, -, loop, ref, hq, hp', bal⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (by simp)
      (by decide : 2422 < 2548) (by decide : 2548 < 2557)
  have only (site : Site) : 2548=site.pc → site=.pvCommit2 := by
    cases site <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain rfl := only s pc
  have limit := ref_count ref rfl
  change low v=Lib.blocksOf Q L (g/L.block) at limit
  change V5.pollRound 2462 _=min (i+1) (low v) at hq
  change V5.pollRound 2510 _=i at hp'
  change 0 < i ∧ i ≤ low v ∧ _ at loop
  change ((X.tr g).take k).countP Execution.isShfl + 0 = _ at bal
  dsimp only
  rw [hp']
  refine ⟨loop.1, by rw [← limit]; omega, _, hs, ?_⟩
  change 30*(low v+1-i)+0=_
  rw [limit, Nat.add_zero]

/-- The broadcast for a P poll precedes the elected lane's done notification. -/
public theorem done_shuffles {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨2548,.tc (.commit sp)⟩) :
    let i := V5.pollRound 2510 ((X.tr g).take k)
    0 < i ∧ ((X.tr g).take k).countP Execution.isShfl =
      1+min (i+1) (Lib.blocksOf Q L (g/L.block))+i :=
  ⟨(done_visit hp hX hf warp he).1,(done_visit hp hX hf warp he).2.1⟩

/-- A thread notifies the output consumer at most once at each successful PV poll ordinal. -/
public theorem done_unique {Q L m X g j k a b} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (first : X.get (g,j)=some ⟨2548,.tc (.commit a)⟩)
    (last : X.get (g,k)=some ⟨2548,.tc (.commit b)⟩)
    (ord : V5.pollRound 2510 ((X.tr g).take j)=V5.pollRound 2510 ((X.tr g).take k)) : j=k := by
  obtain ⟨_,_,d,fst,rank⟩ := done_visit hp hX hf warp first
  obtain ⟨_,_,s,snd,rank'⟩ := done_visit hp hX hf warp last
  have eq : Mma.measure d=Mma.measure s := rank.trans (ord ▸ rank'.symm)
  rcases lt_trichotomy j k with lt|hjk|gt
  · exact (eq.not_gt (Common.RoleView.atMma_later_measure hp hX hf words first rfl fst snd lt
      (List.getElem?_eq_some_iff.mp last).1.le)).elim
  · exact hjk
  · exact (eq.not_lt (Common.RoleView.atMma_later_measure hp hX hf words last rfl snd fst gt
      (List.getElem?_eq_some_iff.mp first).1.le)).elim

private def pvLits_DoneCredit : List Nat := [2530,2533,2535,2537,2539,2541,2543,2545]

private theorem pv_site_DoneCredit (s : Site) (hit : s.pc ∈ pvLits_DoneCredit) : ∃ j, s = .pv j
    := by
  cases s <;> first | exact ⟨_,rfl⟩ | exact absurd hit (by decide +kernel) |
    (rename_i j; fin_cases j <;> exact absurd hit (by decide +kernel))

/-- The rank of a PV issue's state: its block's offset, and the PV poll ordinal it follows. -/
private theorem pv_issue_rank {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (second : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩) (pv : pc ∈ pvLits_DoneCredit) :
    ∃ i jj : Nat, jj < 8 ∧ V5.pollRound 2510 ((X.tr g).take k)=i ∧
      ∃ d : Mma.D, Common.RoleView.AtMma Q L X g k d ∧
        Mma.measure d = 30*(Lib.blocksOf Q L (g/L.block)+1-i)+(28-(19+jj)) := by
  have range : ∀ p ∈ pvLits_DoneCredit, 2422 < p ∧ p < 2557 := by decide +kernel
  obtain ⟨⟨st, i, v⟩, hs, pcs, -, -, ref, -, pvr, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf second (fun _ => nofun) (range _ pv).1 (range _ pv).2
  obtain ⟨jj,rfl⟩ := pv_site_DoneCredit st (by change pc = st.pc at pcs; exact pcs ▸ pv)
  have limit : low v = Lib.blocksOf Q L (g/L.block) := ref_count ref rfl
  exact ⟨i, jj.val, jj.isLt, pvr, _, hs, by change 30*(low v+1-i)+_ = _; rw [limit]; rfl⟩

/-- **A done commit before a PV issue has an earlier PV-poll ordinal.** -/
public theorem done_commit_lt {Q L m X g j k sp pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (first : X.get (g,j)=some ⟨2548,.tc (.commit sp)⟩) (lt : j<k)
    (second : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (pv : pc ∈ [2530,2533,2535,2537,2539,2541,2543,2545]) :
    V5.pollRound 2510 ((X.tr g).take j) < V5.pollRound 2510 ((X.tr g).take k) := by
  obtain ⟨pos,_,d,fst,rank⟩ := done_visit hp hX hf warp first
  obtain ⟨i,jj,jb,pvr,e,hs,rk⟩ := pv_issue_rank hp hX hf second pv
  have lr := Common.RoleView.atMma_later_measure hp hX hf words first rfl fst hs lt
    (List.getElem?_eq_some_iff.mp second).1.le
  rw [rank,rk] at lr
  rw [pvr]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Election -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX

private def sites :=
  [2499,2546,2548,2553] ++ (List.finRange 8).map qkPc ++ (List.finRange 8).map pvPc

private theorem won_site (s : Site) (h : s.pc ∈ sites) : s.won = true := by
  cases s <;> first | rfl | exact absurd h (by decide +kernel)

private theorem core_Election {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (pc : e.pc ∈ sites) :
    Elected ((X.tr g).take k) (laneOf L g) := by
  have range : ∀ pc ∈ sites, 2422 < pc ∧ pc < 2557 := by decide +kernel
  exact Common.RoleView.mma_elected_view hp hX hf he hu (range _ pc).1 (range _ pc).2
    (fun s h => won_site s (h ▸ pc)) predecessor_won

/-- Every ordinary event at a winning Mma instruction has a prior election of its lane. -/
public theorem elected {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (pc : e.pc ∈ [2499,2546,2548,2553]) :
    Elected ((X.tr g).take k) (laneOf L g) :=
  core_Election hp hX hf he hu (by simp only [sites,List.mem_append]; exact .inl (.inl pc))

/-- The QK and PV issues are winner-only too: the issuing lane was elected before. -/
public theorem elected_issue {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (issue : pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498,
      2530,2533,2535,2537,2539,2541,2543,2545]) :
    Elected ((X.tr g).take k) (laneOf L g) :=
  core_Election hp hX hf he (fun _ => nofun)
    (by
      have all : ∀ p ∈ [2483,2486,2488,2490,2492,2494,2496,2498,
          2530,2533,2535,2537,2539,2541,2543,2545], p ∈ sites := by decide +kernel
      exact all _ issue)

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.EmptyCredit -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem empty_visit {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (_warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨2546,.tc (.commit sp)⟩) :
    let i := V5.pollRound 2510 ((X.tr g).take k)
    0 < i ∧ i ≤ V5.pollRound 2462 ((X.tr g).take k) ∧
      ∃ d : Mma.D, Common.RoleView.AtMma Q L X g k d ∧
        Mma.measure d = 30*(Lib.blocksOf Q L (g/L.block)+1-i)+1 := by
  obtain ⟨⟨s, i, v⟩, hs, pc, -, loop, ref, rq, pv, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (by simp)
      (by decide : 2422 < 2546) (by decide : 2546 < 2557)
  have only (site : Site) : 2546=site.pc → site=.pvCommit1 := by
    cases site <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain rfl := only s pc
  have limit := ref_count ref rfl
  change low v=Lib.blocksOf Q L (g/L.block) at limit
  change V5.pollRound 2462 _=min (i+1) (low v) at rq
  change V5.pollRound 2510 _=i at pv
  change 0 < i ∧ i ≤ low v ∧ _ at loop
  dsimp only
  rw [pv, rq]
  refine ⟨loop.1, by omega, _, hs, ?_⟩
  change 30*(low v+1-i)+1=_
  rw [limit]

/-- Every empty notification spends a completed PV poll and a ready poll. -/
public theorem empty_poll_bounds {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨2546,.tc (.commit sp)⟩) :
    0<V5.pollRound 2510 ((X.tr g).take k) ∧
      V5.pollRound 2510 ((X.tr g).take k)≤V5.pollRound 2462 ((X.tr g).take k) := by
  obtain ⟨pos,ready,_⟩ := empty_visit hp hX hf warp he
  exact ⟨pos,ready⟩

/-- A thread returns the KV slot at most once at each successful PV poll ordinal. -/
public theorem empty_unique {Q L m X g j k a b} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (first : X.get (g,j)=some ⟨2546,.tc (.commit a)⟩)
    (last : X.get (g,k)=some ⟨2546,.tc (.commit b)⟩)
    (ord : V5.pollRound 2510 ((X.tr g).take j)=V5.pollRound 2510 ((X.tr g).take k)) : j=k := by
  obtain ⟨_,_,d,fst,rank⟩ := empty_visit hp hX hf warp first
  obtain ⟨_,_,s,snd,rank'⟩ := empty_visit hp hX hf warp last
  have eq : Mma.measure d=Mma.measure s := rank.trans (ord ▸ rank'.symm)
  rcases lt_trichotomy j k with lt|hjk|gt
  · exact (eq.not_gt (Common.RoleView.atMma_later_measure hp hX hf words first rfl fst snd lt
      (List.getElem?_eq_some_iff.mp last).1.le)).elim
  · exact hjk
  · exact (eq.not_lt (Common.RoleView.atMma_later_measure hp hX hf words last rfl snd fst gt
      (List.getElem?_eq_some_iff.mp first).1.le)).elim

private def pvLits_EmptyCredit : List Nat := [2530,2533,2535,2537,2539,2541,2543,2545]

private theorem pv_site_EmptyCredit (s : Site) (hit : s.pc ∈ pvLits_EmptyCredit) :
    ∃ j, s = .pv j := by
  cases s <;> first | exact ⟨_,rfl⟩ | exact absurd hit (by decide +kernel) |
    (rename_i j; fin_cases j <;> exact absurd hit (by decide +kernel))

/-- An empty commit before a PV issue has an earlier PV ordinal: the issue of ordinal `i`
precedes the commit of ordinal `i` in the lane's rank. -/
public theorem commit_ord_lt {Q L m X g j k sp pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (first : X.get (g,j)=some ⟨2546,.tc (.commit sp)⟩) (lt : j<k)
    (second : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (pv : pc ∈ [2530,2533,2535,2537,2539,2541,2543,2545]) :
    V5.pollRound 2510 ((X.tr g).take j) < V5.pollRound 2510 ((X.tr g).take k) := by
  obtain ⟨_,_,d,fst,rank⟩ := empty_visit hp hX hf warp first
  have range : ∀ p ∈ pvLits_EmptyCredit, 2422 < p ∧ p < 2557 := by decide +kernel
  obtain ⟨⟨st, i, v⟩, hs, pcs, -, loop, ref, -, pvr, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf second (by simp) (range _ pv).1 (range _ pv).2
  change pc = st.pc at pcs
  obtain ⟨jj,rfl⟩ := pv_site_EmptyCredit st (pcs ▸ pv)
  have limit := ref_count ref rfl
  change low v = Lib.blocksOf Q L (g/L.block) at limit
  change V5.pollRound 2510 _ = i at pvr
  change 0 < i ∧ i ≤ low v ∧ _ at loop
  have lenk := (List.getElem?_eq_some_iff.mp second).1.le
  have lr := Common.RoleView.atMma_later_measure hp hX hf words first rfl fst hs lt lenk
  rw [rank] at lr
  change 30*(low v+1-i)+(28-(19+jj.val)) < _ at lr
  have jb := jj.isLt
  rw [limit] at lr
  rw [pvr]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.FinalCount -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem final_at {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ⟨2553,.tc (.commit sp)⟩) :
    ∃ d : Mma.D, Common.RoleView.AtMma Q L X g k d ∧ Mma.measure d = 3 := by
  obtain ⟨⟨s, i, v⟩, hs, pc, -⟩ := Common.RoleView.mma_state_view hp hX hf get (by simp)
    (by decide : 2422 < 2553) (by decide : 2553 < 2557)
  have only (s : Site) : 2553 = s.pc → s = .finCommit := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain rfl := only s pc
  exact ⟨_, hs, rfl⟩

/-- The final commit is issued at most once by each lane on any consistent prefix. -/
public theorem final_first {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (get : X.get (g,k)=some ⟨2553,.tc (.commit sp)⟩) :
    ∀ j<k, ∀ a, X.get (g,j)≠some ⟨2553,.tc (.commit a)⟩ := by
  intro j before a first
  obtain ⟨d, hs, rank⟩ := final_at hp hX hf get
  obtain ⟨s, ls, rs⟩ := final_at hp hX hf first
  have strict := Common.RoleView.atMma_later_measure hp hX hf words first rfl ls hs before
    (List.getElem?_eq_some_iff.mp get).1.le
  omega

private theorem issue_site_FinalCount (s : Site)
    (h : s.pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498,
      2530,2533,2535,2537,2539,2541,2543,2545]) :
    (∃ j, s = .qk j) ∨ ∃ j, s = .pv j := by
  cases s <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl⟩ | exact absurd h (by decide +kernel)

/-- **Every MMA issue of a lane is before its final commit**: the final commit's state has the
least rank, below every issue site. -/
public theorem mma_before_final {Q L m X g k sp k' pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (get : X.get (g,k)=some ⟨2553,.tc (.commit sp)⟩)
    (hx : X.get (g,k')=some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (issue : pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498,
      2530,2533,2535,2537,2539,2541,2543,2545]) : k' < k := by
  by_contra! le
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · rw [get] at hx
    cases hx
  obtain ⟨d, hs, rank⟩ := final_at hp hX hf get
  have range : 2422 < pc ∧ pc < 2557 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at issue
    omega
  obtain ⟨⟨st, i, v⟩, hs', pcs, -, inv, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf hx (fun _ => nofun) range.1 range.2
  have lr := Common.RoleView.atMma_later_measure hp hX hf words get rfl hs hs' lt
    (List.getElem?_eq_some_iff.mp hx).1.le
  change pc = st.pc at pcs
  rw [rank] at lr
  rcases issue_site_FinalCount st (pcs ▸ issue) with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [Mma.measure, Mma.Site.position] at lr <;>
    simp only [Mma.Inv] at inv <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end
