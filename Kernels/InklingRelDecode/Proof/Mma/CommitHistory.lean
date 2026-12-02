-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Cluster.Unit
import Kernels.InklingRelDecode.Proof.Common.RoleView.Mma
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Lib.LeafMiscB
public import Kernels.InklingRelDecode.Proof.Mma.Credits

/-! ## Mma.Export.Mbar -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k pc q : Nat}
  {l : Loc} {ok acq : Bool} {sc : MbarScope}

private theorem poll_pc (s : Site) :
    (s.pc = 2462 → s = .kvWait) ∧ (s.pc = 2510 → s = .pWait) := by
  cases s <;> first | decide | (rename_i j; fin_cases j <;> decide)

/-- Both MMA poll objects, including the parity fed to try_wait, are determined by
the successful polls preceding the observation on this lane. -/
public theorem poll (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hw : g % L.block / 32 = 7) (hs : pc = 2462 ∨ pc = 2510)
    (he : Occurs L X g k ⟨pc, .wait l q ok acq sc⟩) :
    let n := V5.pollRound pc ((X.tr g).take k)
    acq = true ∧ sc = .cta ∧
      (pc = 2462 ∧ l = Iface.kvReadyLoc L (g / L.block) ⟨n % 3, by omega⟩ ∧ q = n / 3 % 2 ∨
       pc = 2510 ∧ l = ⟨.shared, g / L.block, L.sharedBase + Iface.pReady ⟨n % 2, by omega⟩⟩ ∧
         q = n / 2 % 2) := by
  obtain ⟨R,⟨s,i,v⟩,t,ins,o,hat,_,hpc,hc,fire,hq,hp'⟩ :=
    Common.RoleView.mma_occ_view hp hX hf hw he (fun _ => nofun) (by change 2422 < pc; omega)
      (by change pc < 2557; omega)
  change pc = s.pc at hpc
  rcases hs with rfl | rfl
  · obtain rfl := (poll_pc s).1 hpc.symm
    obtain ⟨_,hk⟩ := ready_poll hp hat hc fire
    obtain ⟨hl,hpar,_,ha,hsc⟩ := Kind.wait.inj hk
    change V5.pollRound 2462 _ = i at hq
    exact ⟨ha,hsc,.inl ⟨rfl,hq.symm ▸ hl,hq.symm ▸ hpar⟩⟩
  · obtain rfl := (poll_pc s).2 hpc.symm
    obtain ⟨_,hk⟩ := p_poll hp hat hc fire
    obtain ⟨hl,hpar,_,ha,hsc⟩ := Kind.wait.inj hk
    change V5.pollRound 2510 _ = i - 1 at hp'
    dsimp only
    simp only [Iface.kvReadyLoc, Iface.kvReady, Iface.pReady, hp']
    exact ⟨ha,hsc,.inr ⟨trivial,hl,hpar⟩⟩

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.PvOrdinal -/

section

/-! # A PV step has an ordinal of a block

A PV issue of a lane of the MMA warp is made at a PV site of the loop, after as many PV polls as
the loop's counter, which is at most the number of blocks. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem pv_site' (j : Fin 8) : ∀ s : Site, pvPc j = s.pc → s = .pv j := by
  fin_cases j <;> intro s <;> cases s <;>
    repeat' first | decide +kernel | (rename_i j'; revert j')

/-- **The PV polls before a PV issue are at most the number of blocks.** -/
public theorem pv_ordinal_le {Q L m X g k d s acc mask} {j : Fin 8} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (_warp : g % L.block / 32 = 7)
    (he : X.get (g, k) = some ⟨Lib.pvIssue j, .tc (.mma d s acc mask)⟩) :
    V5.pollRound 2510 ((X.tr g).take k) ≤ Lib.blocksOf Q L (g / L.block) := by
  have pcs : Lib.pvIssue j = pvPc j := by fin_cases j <;> rfl
  have range : 2422 < pvPc j ∧ pvPc j < 2557 := by fin_cases j <;> decide
  obtain ⟨⟨st, i, v⟩, -, pc, -, loop, ref, -, pv, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (by simp)
      (by rw [pcs]; exact range.1) (by rw [pcs]; exact range.2)
  obtain rfl := pv_site' j st (by rw [← pcs]; exact pc)
  have limit := ref_count ref rfl
  change low v = Lib.blocksOf Q L (g / L.block) at limit
  change V5.pollRound 2510 _ = i at pv
  change 0 < i ∧ i ≤ low v ∧ _ at loop
  rw [pv]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.ScoreCredit -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem score_visit {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (_warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨2499,.tc (.commit sp)⟩) :
    let i := V5.pollRound 2462 ((X.tr g).take k)
    0 < i ∧ i ≤ Lib.blocksOf Q L (g/L.block) ∧
      V5.pollRound 2510 ((X.tr g).take k)=i-2 ∧
      ∃ d : Mma.D, Common.RoleView.AtMma Q L X g k d ∧
        Mma.measure d = 30*(Lib.blocksOf Q L (g/L.block)+1-(i-1))+15 := by
  obtain ⟨⟨s, i, v⟩, hs, pc, -, loop, ref, rq, pv, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (by simp)
      (by decide : 2422 < 2499) (by decide : 2499 < 2557)
  have only (site : Site) : 2499=site.pc → site=.qkCommit := by
    cases site <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain rfl := only s pc
  have limit := ref_count ref rfl
  change low v=Lib.blocksOf Q L (g/L.block) at limit
  change V5.pollRound 2462 _=i+1 at rq
  change V5.pollRound 2510 _=i-1 at pv
  change i<low v ∧ _ at loop
  dsimp only
  rw [pv, rq]
  refine ⟨by omega, by omega, by omega, _, hs, ?_⟩
  change 30*(low v+1-i)+15=_
  rw [limit]
  omega

/-- A score notification for block `r` is issued after `r+1` ready polls and `r-1` PV polls:
the PV polls trail the ready polls by two. -/
public theorem score_polls {Q L m X g k sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨2499,.tc (.commit sp)⟩) :
    0<V5.pollRound 2462 ((X.tr g).take k) ∧
      V5.pollRound 2462 ((X.tr g).take k)≤Lib.blocksOf Q L (g/L.block) ∧
      V5.pollRound 2510 ((X.tr g).take k)=V5.pollRound 2462 ((X.tr g).take k)-2 := by
  obtain ⟨a,b,c,_⟩ := score_visit hp hX hf warp he
  exact ⟨a,b,c⟩

/-- A thread notifies the score consumer at most once at each ready-poll ordinal. -/
public theorem score_unique {Q L m X g j k a b} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (first : X.get (g,j)=some ⟨2499,.tc (.commit a)⟩)
    (last : X.get (g,k)=some ⟨2499,.tc (.commit b)⟩)
    (ord : V5.pollRound 2462 ((X.tr g).take j)=V5.pollRound 2462 ((X.tr g).take k)) : j=k := by
  obtain ⟨_,_,pj,d,fst,rank⟩ := score_visit hp hX hf warp first
  obtain ⟨_,_,pk,s,snd,rank'⟩ := score_visit hp hX hf warp last
  have eq : Mma.measure d=Mma.measure s := by rw [rank, rank', ord]
  rcases lt_trichotomy j k with lt|eq'|gt
  · exact (eq.not_gt (Common.RoleView.atMma_later_measure hp hX hf words first rfl fst snd lt
      (List.getElem?_eq_some_iff.mp last).1.le)).elim
  · exact eq'
  · exact (eq.not_lt (Common.RoleView.atMma_later_measure hp hX hf words last rfl snd fst gt
      (List.getElem?_eq_some_iff.mp first).1.le)).elim

private def qkLits_ScoreCredit : List Nat := [2483,2486,2488,2490,2492,2494,2496,2498]

private theorem qk_site_ScoreCredit (s : Site) (hit : s.pc ∈ qkLits_ScoreCredit)
    : ∃ j, s = .qk j := by
  cases s <;> first | exact ⟨_,rfl⟩ | exact absurd hit (by decide +kernel) |
    (rename_i j; fin_cases j <;> exact absurd hit (by decide +kernel))

/-- **A score commit before a QK issue has an earlier ready-poll ordinal.** -/
public theorem score_commit_lt {Q L m X g j k sp pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (first : X.get (g,j)=some ⟨2499,.tc (.commit sp)⟩) (lt : j<k)
    (second : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (qk : pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498]) :
    V5.pollRound 2462 ((X.tr g).take j) < V5.pollRound 2462 ((X.tr g).take k) := by
  obtain ⟨pos,_,_,d,fst,rank⟩ := score_visit hp hX hf warp first
  have range : ∀ p ∈ qkLits_ScoreCredit, 2422 < p ∧ p < 2557 := by decide +kernel
  obtain ⟨⟨st, i, v⟩, hs, pcs, -, -, ref, qr, -, -⟩ :=
    Common.RoleView.mma_state_view hp hX hf second (by simp) (range _ qk).1 (range _ qk).2
  change pc = st.pc at pcs
  obtain ⟨jj,rfl⟩ := qk_site_ScoreCredit st (pcs ▸ qk)
  have limit := ref_count ref rfl
  change low v = Lib.blocksOf Q L (g/L.block) at limit
  change V5.pollRound 2462 _ = i+1 at qr
  have lenk := (List.getElem?_eq_some_iff.mp second).1.le
  have lr := Common.RoleView.atMma_later_measure hp hX hf words first rfl fst hs lt lenk
  rw [rank] at lr
  change 30*(low v+1-i)+(28-(5+jj.val)) < _ at lr
  have jb := jj.isLt
  rw [limit] at lr
  rw [qr]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.ShuffleTotal -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Progress PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5
open PTX.V5.Core (countP_take_mono)

private theorem toward_dispatch {L g d e dn} (step : next L g d e=some (some dn))
    (ret : dn.site=.dispatch) : d.site=.setMaxRegInc := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> try rfl
  all_goals simp only [next] at step
  all_goals repeat' split at step
  all_goals try contradiction
  all_goals try (rename_i bs _; cases h : (rebuild 3 bs).toOption <;> simp [h] at step)
  all_goals cases step
  all_goals simp only [afterQk,iterNext,issueNext,startSite] at ret
  all_goals repeat' split at ret
  all_goals contradiction

/-- Even a lane that loses every election executes both broadcasts for each block
before returning to dispatch. The startup broadcast contributes ordinal zero. -/
public theorem exited_shuffles {Q L m X g k pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (words : RoleBytes L X) (hu : NoUbLane X g) (warp : g%L.block/32=7)
    (exit : X.get (g,k)=some ⟨pc,.exit⟩) :
    1+2*Lib.blocksOf Q L (g/L.block)≤((X.tr g).take k).countP Execution.isShfl := by
  by_contra! short
  have hg := lt_of_get hX exit
  let cap := Lib.Slots.finish+285
  have no : threadTime (scheduleV Q L) X g≤cap ∧ ∀ u p, X.get (g,u)≠some ⟨p,.exit⟩ := by
    apply Common.RoleView.mma_deadline_view hp hX hf words hu hg warp
      (by decide : 284 < Lib.Slots.finish + 285) Inv rfl
      (fun d good => Nat.le_trans (time_bounds good).2 (by omega))
    intro d u e get nu good hs inv ref countQ countP bal
    refine ⟨fun eq => by have := (time_bounds good).2; omega,
      fun dn go => ⟨inv_next good go, fun back => ?_⟩⟩
    have lim := ref_count ref (by rw [toward_dispatch go back]; rfl)
    obtain ⟨s, i, v⟩ := d
    obtain rfl : s = .setMaxRegInc := toward_dispatch go back
    change low v = Lib.blocksOf Q L (g / L.block) at lim
    change V5.pollRound 2462 ((X.tr g).take u) = runCount (low v) at countQ
    change V5.pollRound 2510 ((X.tr g).take u) = runCount (low v) at countP
    change ((X.tr g).take u).countP Execution.isShfl + 0 = _ at bal
    have valid : Lib.blocksOf Q L (g / L.block) ≤ 2147483646 := Lib.iter_admitted hp hg
    simp only [lim, runCount, valid, ite_true] at countQ countP
    have moves : u ≤ k := by
      have len := (List.getElem?_eq_some_iff.mp get).1
      have done := Execution.exit_last hX hg exit
      change u < (X.tr g).length at len
      omega
    have mono := countP_take_mono Execution.isShfl (X.tr g) moves
    omega
  exact no.2 k pc exit

/-- **A lane of the MMA warp that exited polled `kv_ready` once per block**: a lane that loses
every election still polls (the poll count is the lane's, not the leader's). -/
public theorem exited_polls {Q L m X g k pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (warp : g%L.block/32=7)
    (exit : X.get (g,k)=some ⟨pc,.exit⟩) :
    Lib.blocksOf Q L (g/L.block)≤V5.pollRound 2462 ((X.tr g).take k) := by
  by_contra! short
  have hg := lt_of_get hX exit
  let cap := Lib.Slots.finish+285
  have no : threadTime (scheduleV Q L) X g≤cap ∧ ∀ u p, X.get (g,u)≠some ⟨p,.exit⟩ := by
    apply Common.RoleView.mma_deadline_view hp hX hf words (hu.worker (by omega)) hg warp
      (by decide : 284 < Lib.Slots.finish + 285) Inv rfl
      (fun d good => Nat.le_trans (time_bounds good).2 (by omega))
    intro d u e get nu good hs inv ref countQ countP bal
    refine ⟨fun eq => by have := (time_bounds good).2; omega,
      fun dn go => ⟨inv_next good go, fun back => ?_⟩⟩
    have lim := ref_count ref (by rw [toward_dispatch go back]; rfl)
    obtain ⟨s, i, v⟩ := d
    obtain rfl : s = .setMaxRegInc := toward_dispatch go back
    change low v = Lib.blocksOf Q L (g / L.block) at lim
    change V5.pollRound 2462 ((X.tr g).take u) = runCount (low v) at countQ
    have valid : Lib.blocksOf Q L (g / L.block) ≤ 2147483646 := Lib.iter_admitted hp hg
    simp only [lim, runCount, valid, ite_true] at countQ
    have moves : u ≤ k := by
      have len := (List.getElem?_eq_some_iff.mp get).1
      have done := Execution.exit_last hX hg exit
      change u < (X.tr g).length at len
      omega
    have mono : V5.pollRound 2462 ((X.tr g).take u) ≤ V5.pollRound 2462 ((X.tr g).take k) :=
      countP_take_mono (V5.okPollAt 2462) (X.tr g) moves
    omega
  exact no.2 k pc exit

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Time -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Progress

/-- Both waits have an outstanding block. The PV consumes block r in iteration r+1. -/
public theorem wait_time {Q L m X g p l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨p,.wait l q ok ac sc⟩)
    (pcs : p=2462 ∨ p=2510) :
    let r := V5.pollRound p (X.tr g)
    r < Lib.blocksOf Q L (g/L.block) ∧ threadTime (scheduleV Q L) X g =
      (if p=2462 then Lib.Slots.readyWait r else Lib.Slots.probWait r) :=
  Common.RoleView.mma_next_wait_time hp hf hn pcs

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.CommitOrder -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem pv_site_CommitOrder (s : Site) (pc : s.pc = 2546 ∨ s.pc = 2548) :
    s = .pvCommit1 ∨ s = .pvCommit2 := by
  cases s <;> first | exact .inl rfl | exact .inr rfl | exact absurd pc (by decide) |
    (rename_i i; fin_cases i <;> exact absurd pc (by decide))

private theorem exit_site {L m X g k pc} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k) = some ⟨pc,.exit⟩) : pc = 2855 := by
  obtain ⟨_,bad⟩ | ⟨_,_,_,_,hc,fire⟩ := V5.Core.get_source hX he
  · cases bad
  simpa [Lib.retPcs] using Lib.ret_pc' hc fire rfl

private theorem late_site (s : Site) (h : s.beforeFinal = true) :
    s.pc ≠ 2855 ∧ Lib.finalSync s.pc = false := by
  cases s <;> first | (exact absurd h (by decide)) | (constructor <;> decide) |
    (rename_i i; fin_cases i <;> (constructor <;> decide))

private theorem issue_site_CommitOrder (s : Site)
    (h : s.pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498,
      2530,2533,2535,2537,2539,2541,2543,2545]) : s.beforeFinal = true := by
  cases s <;> first | rfl | exact absurd h (by decide)

/-- A lane of the MMA warp that wins its election and later reaches a final position (its
return, or its final rendezvous) has issued its final notification after every event of a
beforeFinal site. -/
private theorem later_core {Q L m X g k pc kd z pz kz} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,kd⟩) (nuk : ∀ f, kd ≠ .ub f) (rlo : 2422 < pc) (rhi : pc < 2557)
    (ne : pc ≠ 2553) (live : ∀ s : Site, s.pc = pc → s.beforeFinal = true)
    (won : Elected ((X.tr g).take k) (laneOf L g))
    (lastGet : X.get (g,z) = some ⟨pz,kz⟩) (nuz : ∀ f, kz ≠ .ub f) (hk : k ≤ z)
    (late : pz = 2855 ∨ Lib.finalSync pz = true) :
    ∃ j > k, ∃ sp', X.get (g,j) = some ⟨2553,.tc (.commit sp')⟩ := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, hs, hpc, -⟩ := Common.RoleView.mma_state_view hp hX hf he nuk rlo rhi
  change pc = d.site.pc at hpc
  have hv := live d.site hpc.symm
  have wins := Lib.electLead_of_elected hX (show Elected (X.tr g) (laneOf L g) from
    let ⟨ev,hev,ew⟩ := won
    ⟨ev,(List.take_sublist k _).subset hev,ew⟩)
  have hz : z < (X.tr g).length := (List.getElem?_eq_some_iff.mp lastGet).1
  have ordinary {j ev} (hj : j ≤ z) (get : X.get (g,j) = some ev) : ∀ f, ev.kind ≠ .ub f := by
    rcases hj.lt_or_eq with h | rfl
    · exact Frame5.noUbBefore_of_get hX lastGet _ h _ get
    · obtain rfl := Option.some.inj (get.symm.trans lastGet)
      exact nuz
  by_contra! missing
  have alive (j : Nat) (lo : k ≤ j) (hi : j ≤ z) : ∃ s : Mma.D,
      Common.RoleView.AtMma Q L X g j s ∧ s.site.beforeFinal = true := by
    induction j,lo using Nat.le_induction with
    | base => exact ⟨_, hs, hv⟩
    | succ j lo ih =>
      obtain ⟨s, hst, live⟩ := ih (by omega)
      obtain ⟨ee,get⟩ : ∃ ev, X.get (g,j) = some ev :=
        ⟨_,List.getElem?_eq_getElem (by omega : j < (X.tr g).length)⟩
      have get' : ∃ ev, X.get (g,j+1) = some ev :=
        ⟨_,List.getElem?_eq_getElem (by omega : j+1 < (X.tr g).length)⟩
      obtain ⟨ev',nxt⟩ := get'
      have nf : s.site ≠ .finCommit := by
        rintro final
        obtain ⟨site,i,v⟩ := s
        change site = .finCommit at final
        subst site
        obtain ⟨pc', R, t, ins, o, hat, hc, fire⟩ :=
          Common.RoleView.atMma_fired hp hX hst get (ordinary (by omega) get)
        change ee.pc = 2553 at pc'
        have jl : k < j := by
          rcases lo.lt_or_eq with lt | rfl
          · exact lt
          · obtain rfl := Option.some.inj (get.symm.trans he)
            change pc = 2553 at pc'
            exact absurd pc' ne
        have kind := commit_shape (R := R) (i := i) (v := v)
          hp hg .final hat hc fire
        have eq : ee = ⟨2553,.tc (.commit (CommitSite.final.spec L g i))⟩ := by
          cases ee
          congr 1
        exact missing j jl _ (eq ▸ get)
      obtain ⟨s', hn, keep⟩ := Common.RoleView.atMma_succ hp hX hf hst get nxt (ordinary hi nxt)
      have live' := stays_before hn live nf (wins ee (List.mem_of_getElem? get))
      exact ⟨s', keep (fun h => by rw [h] at live'; cases live'), live'⟩
  obtain ⟨s, hst, hbf⟩ := alive z hk le_rfl
  have pc' := (Common.RoleView.atMma_fired hp hX hst lastGet nuz).1
  change pz = s.site.pc at pc'
  obtain ⟨no2855,nofin⟩ := late_site s.site hbf
  rcases late with h | h
  · exact no2855 (pc'.symm.trans h)
  · rw [pc'] at h
    rw [nofin] at h
    cases h

/-- In a CTA that exited, the winner of either selected PV commit also issues
its final notification. A finite prefix alone need not contain the final election. -/
private theorem later_of_exit {Q L m X g k pc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.tc (.commit sp)⟩) (sel : pc = 2546 ∨ pc = 2548)
    (hex : ∃ pc, (X.tr g).getLast? = some ⟨pc,.exit⟩) :
    ∃ j > k, ∃ sp', X.get (g,j) = some ⟨2553,.tc (.commit sp')⟩ := by
  obtain ⟨pex,last⟩ := hex
  have lastGet : X.get (g,(X.tr g).length-1) = some ⟨pex,.exit⟩ := by
    change (X.tr g)[(X.tr g).length-1]? = _
    rwa [← List.getLast?_eq_getElem?]
  obtain rfl := exit_site hX lastGet
  have hl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨ev,hev,ew⟩ := elected hp hX hf he (fun _ => nofun)
    (by change pc ∈ _; rcases sel with rfl | rfl <;> decide)
  exact later_core hp hX hf he (fun _ => nofun) (by omega) (by omega) (by omega)
    (fun s h => by rcases pv_site_CommitOrder s (h ▸ sel) with rfl | rfl <;> rfl)
        ⟨ev,hev,ew⟩ lastGet
    (fun _ => nofun) (by omega) (.inl rfl)

/-- **A lane that issued an MMA and reaches its final rendezvous issued its final
notification after it.** -/
public theorem later_of_sync {Q L m X g k pc dst s acc mask z pz} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩)
    (issue : pc ∈ [2483,2486,2488,2490,2492,2494,2496,2498,
      2530,2533,2535,2537,2539,2541,2543,2545])
    (hz : X.get (g,z) = some ⟨pz,.bar 0 none .sync⟩) (hk : k ≤ z)
    (fin : Lib.finalSync pz = true) :
    ∃ j > k, ∃ sp', X.get (g,j) = some ⟨2553,.tc (.commit sp')⟩ := by
  have arith := issue
  simp only [List.mem_cons, List.not_mem_nil, or_false] at arith
  exact later_core hp hX hf he (fun _ => nofun) (by omega) (by omega) (by omega)
    (fun st h => issue_site_CommitOrder st (h ▸ issue)) (elected_issue hp hX hf he issue) hz
    (fun _ => nofun) hk (.inr fin)

public theorem later_final {Q L m X g k pc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.tc (.commit sp)⟩) (sel : pc = 2546 ∨ pc = 2548)
    (hex : CtaExited L X (g / L.block)) :
    ∃ j > k, ∃ sp', X.get (g,j) = some ⟨2553,.tc (.commit sp')⟩ :=
  later_of_exit hp hX hf he sel (hex g (V5.Frame.lt_of_get hX he) rfl)

public theorem commitAfterPV {Q L m X} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    Iface.CommitAfterPV L X := by
  intro hc g k pc sp he sel
  rcases hc.1 g (V5.Frame.lt_of_get hX he) with h | hx
  · have hm := List.mem_of_getElem? he
    rw [h.1] at hm
    cases hm
  · exact later_of_exit hp hX hf he sel hx

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end
