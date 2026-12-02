-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
import Lemmas.Hw.Step.Cluster
import Lemmas.V5.Frame
import Lemmas.V5.NotEvent
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.RefNext
import Lemmas.Hw.Tensor.LoadBox
import Lemmas.Hw.Tensor.LoadBoxOnto
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
import Lemmas.Protocol.CountNth
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows
import Lemmas.Protocol.NotifyBlocker
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
import Lemmas.Kernel.ElectSource
import Lemmas.V5.Domain.Ops
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Roles
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Time
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.CollWg1

section
section

public section

/-! # A commit notifies the mbarrier it names

The trace-level commit-target fact `Notify.Obj.blocker` consumes (its `htgt`): every
`tcgen05.commit` of the code is unmasked (a static scan, evaluated once), so it resolves with the
rank bit of its addressed mbarrier. Each cluster has one CTA, so rank zero selects that
mbarrier. The MMA lane's commits (pcs 1982, 2104, 2150) are all the code's commits. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private def unmasked : Op → Bool
  | .tcCommit _ _ _ mask => mask.isNone
  | _ => true

private theorem unmasked_code : kernel.code.all (fun i => unmasked i.op) = true := by
  decide +kernel

/-- A commit of the code resolves with the rank bit of its addressed mbarrier. -/
private theorem commit_resolve (hX : Consistent L kernel Assumptions.all m X) {i : EvId} {pc : Nat}
    {sp : TcCommit.Spec} (he : X.get i = some ⟨pc, .tc (.commit sp)⟩) :
    ∃ g mb, TcCommit.resolve L g (i.1 / L.block) mb
      (BitVec.ofNat 16 (2 ^ L.rankOfCta mb.cta)) = some sp := by
  have hg := V5.Frame.lt_of_get hX he
  rcases V5.Core.get_source hX he with ⟨_, hf⟩ | ⟨t, ins, _, _, hc, hf⟩
  · cases hf
  have hClass : V5.opEventClass ins.op = .tcCommit := by
    have hv := V5.fires_eventClass hf
    cases hOp : V5.opEventClass ins.op <;> simp_all [V5.EventInClass]
  have hu := List.all_eq_true.mp unmasked_code ins (List.mem_of_getElem? hc)
  cases hi : ins.op <;> simp only [hi, V5.opEventClass] at hClass
  all_goals try contradiction
  all_goals try (split at hClass <;> contradiction)
  case tcCommit group base off mask =>
    simp only [hi, unmasked, Option.isNone_iff_eq_none] at hu
    subst hu
    rw [hi] at hf
    cases hm : mbarClusterLoc L i.1 t base off with
    | error f =>
      simp [eventTmpl, tcCommitTmpl, hg, hm, bind, Except.bind, ofExec, Fires] at hf
    | ok mb =>
      cases hr : TcCommit.resolve L group (i.1 / L.block) mb
          (BitVec.ofNat 16 (2 ^ L.rankOfCta mb.cta)) with
      | none =>
        simp only [eventTmpl, tcCommitTmpl, hg, hm, bind, Except.bind, ↓reduceIte,
          pure, Except.pure, hr, throw, throwThe, MonadExceptOf.throw, ofExec, Fires] at hf
        cases hf.1
      | some resolved =>
        simp only [eventTmpl, tcCommitTmpl, hg, hm, bind, Except.bind, ↓reduceIte,
          pure, Except.pure, hr, ofExec, Fires] at hf
        cases hf.1
        exact ⟨group, mb, hr⟩

/-- **A commit naming `l` targets `l`** (the `htgt` input of `Notify.Obj.blocker`). -/
theorem mma_commitHit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {y i pc : Nat} {sp : TcCommit.Spec} {l : Loc}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) (hl : sp.mbar = l) :
    ∃ rank, TcCommit.target sp rank = some l := by
  subst hl
  obtain ⟨_, mb, hr⟩ := commit_resolve hX he
  unfold TcCommit.resolve at hr
  split at hr
  · rename_i hValid
    cases hr
    obtain ⟨hGrid, _, hShared, hCta, hCluster, _⟩ := hValid
    obtain ⟨_, hRank, hPlace⟩ := Step.cta_cluster hGrid hCta
    have hSize (k : Nat) : L.clusterSizeAt k = 1 := by
      simp [Launch.clusterSizeAt, hp.clusterPlaces, gridPlace, Dim3.prod]
    have hZero : L.rankOfCta mb.cta = 0 := by
      rw [hSize] at hRank
      omega
    simp only [hZero, Nat.add_zero] at hPlace
    refine ⟨0, ?_⟩
    simp [TcCommit.target, Launch.clusterSizeOf, hSize, hZero]
    rw [← hCluster, hPlace]
    cases mb
    simp_all
  · contradiction

/-- **A commit's cluster is one CTA.** -/
theorem mma_commitOne (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {y i pc : Nat} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) : sp.clusterSize = 1 := by
  obtain ⟨_, mb, hr⟩ := commit_resolve hX he
  unfold TcCommit.resolve at hr
  split_ifs at hr
  cases hr
  simp [Launch.clusterSizeOf, Launch.clusterSizeAt, hp.clusterPlaces, gridPlace, Dim3.prod]

/-- **A thread's commits target the same ranks** (the `hprev` input of `Sched.commit_stepsQ`):
each commit's cluster is one CTA, so a commit that targets a rank targets rank zero, and every
commit targets rank zero (`mma_commitHit`). -/
theorem mma_commitPrev (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {g j j' pc pc' : Nat} {sp sp' : TcCommit.Spec} {rank : Fin 16} {l : Loc}
    (he : X.get (g, j) = some ⟨pc, .tc (.commit sp)⟩)
    (he' : X.get (g, j') = some ⟨pc', .tc (.commit sp')⟩)
    (hit : TcCommit.target sp' rank = some l) :
    ∃ l', TcCommit.target sp rank = some l' := by
  obtain ⟨r, hr⟩ := mma_commitHit hp hX he rfl
  have h1 := mma_commitOne hp hX he
  have h2 := mma_commitOne hp hX he'
  have hr1 : r.val < 1 := by
    unfold TcCommit.target at hr
    split_ifs at hr with h
    omega
  have hk1 : rank.val < 1 := by
    unfold TcCommit.target at hit
    split_ifs at hit with h
    omega
  obtain rfl : r = rank := Fin.ext (by omega)
  exact ⟨_, hr⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The MMA lane's counts on the query's objects

For a lane `y` of warp 4 (the MMA lane, or a lane that lost the election and fires none of these
events), over its whole trace: at most eight tensor copies to `bar_q_tma` (`mma_issues_le`), at
most one arrival on it (`mma_arrivals_le`) and at most one commit to `bar_q_utccp`
(`mma_commits_le`). At its next event, a wait on `bar_q_tma` at an MMA pc, it has made its arrival
and its eight copies (`mma_tmaPre`); at a wait on `bar_q_utccp` at an MMA pc it has no successful
poll of it and has made its one commit to it (`mma_qUt_wait`). A lane with an event of the MMA
code from the arrival on (pc 1929) that exits has committed to `bar_q_utccp`
(`mma_commitExit`). Its commit of use `u` to `svDone s` follows `u + 1` successful polls of
`dequantReady s` (`mma_svArr`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

private theorem loc_ne {f f' : MbarFam} (h : f ≠ f') : loc L y f ≠ loc L y f' := by
  intro he
  simp only [loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at he
  exact h (MbarFam.off_inj he)

/-- A count over a list is at most `B` when each counted element has fewer than `B` before it. -/
private theorem countP_le_of_each {l : List Event} {p : Event → Bool} {B : Nat}
    (h : ∀ j f, l[j]? = some f → p f = true → (l.take j).countP p + 1 ≤ B) :
    l.countP p ≤ B := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [List.countP_append]
    by_cases hx : p x = true
    · have := h l.length x (by simp) hx
      rw [List.take_left' rfl] at this
      simpa [hx] using this
    · have := ih fun j f hj hp => by
        have hjl : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
        have := h j f (by rw [List.getElem?_append_left hjl]; exact hj) hp
        rwa [List.take_append_of_le_length (by omega)] at this
      simpa [hx] using this

/-- The two names of a commit addressing `l` are one predicate. -/
theorem flow_commitsTo (l : Loc) : V5.Domain.commitsTo l = MbarRow.commitsTo l := by
  funext f
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | tc t => cases t <;> rfl
  | _ => rfl

/-- **A commit is a warp-4 lane's** (the commits are at MMA pcs, `commit_pcs`). -/
theorem mma_commit_warp (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i pc : Nat} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) : warp L y = 4 := by
  have h := commit_pcs hX he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨-, -, -, -, hw⟩ := mma_at hp hX hFw he (fun _ h => by cases h)
    ⟨by simp only; omega, by simp only; omega⟩
  exact hw

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hw : warp L y = 4)
include hp hX hFw hw

private theorem role {j : Nat} {f : Event} (hf : X.get (y, j) = some f) (hk : PollCommitK f.kind) :
    1850 ≤ f.pc ∧ f.pc < 2162 := by
  have := lane4_inRole hp hX hFw hw hf hk
  simp only [Mma.inRole, decide_eq_true_eq] at this
  omega

private theorem issues_eq_at_commit (k : Nat) :
    ((X.tr y).take k).countP (issuesTo (loc L y .qTma)) =
      ((X.tr y).take k).countP (Mma.cls .tma) := by
  refine List.countP_congr fun f hf => ?_
  obtain ⟨j, hj⟩ := get_of_mem_take hf
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | tensorIssue a s =>
    have hr := role hp hX hFw hw hj (.inr (.inr (.inl ⟨a, s, rfl⟩)))
    have hin := lane4_inRole hp hX hFw hw hj (.inr (.inr (.inl ⟨a, s, rfl⟩)))
    obtain ⟨d, -, hev, hl, -⟩ := mma_at hp hX hFw hj (fun _ h => by cases h) hr
    obtain ⟨i, -, hm⟩ := Mma.ev_tensor hl hev
    simp only [Mma.cls, hin, Mma.kindOf, issuesTo, hm, Mma.qTma_loc hp]
    simp
  | tc t => cases t <;> simp [issuesTo, Mma.cls, Mma.kindOf]
  | wait l q ok a sc => cases ok <;> simp [issuesTo, Mma.cls, Mma.kindOf]
  | _ => simp [issuesTo, Mma.cls, Mma.kindOf]

private theorem arrivals_eq (k : Nat) (l : Loc) :
    arrivals l ((X.tr y).take k) = ((X.tr y).take k).countP (Mma.cls (.arrive l)) := by
  refine List.countP_congr fun f hf => ?_
  obtain ⟨j, hj⟩ := get_of_mem_take hf
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | arrive l' tx c r sc =>
    have hin := lane4_inRole hp hX hFw hw hj (.inr (.inr (.inr ⟨l', tx, c, r, sc, rfl⟩)))
    simp only [Mma.cls, hin, Mma.kindOf, arrivesOn, sourceArrive]
    simp
  | tc t => cases t <;> simp [arrivesOn, sourceArrive, Mma.cls, Mma.kindOf]
  | wait l q ok a sc => cases ok <;> simp [arrivesOn, sourceArrive, Mma.cls, Mma.kindOf]
  | _ => simp [arrivesOn, sourceArrive, Mma.cls, Mma.kindOf]

/-- **At most eight tensor copies to `bar_q_tma`.** -/
theorem mma_issues_le : (X.tr y).countP (issuesTo (loc L y .qTma)) ≤ 8 := by
  refine countP_le_of_each fun j f hj hpf => ?_
  rw [issues_eq_at_commit hp hX hFw hw j]
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | tensorIssue a s =>
    have hr := role hp hX hFw hw hj (.inr (.inr (.inl ⟨a, s, rfl⟩)))
    obtain ⟨d, hR, hev, hl, -⟩ := mma_at hp hX hFw hj (fun _ h => by cases h) hr
    obtain ⟨i, hs, -⟩ := Mma.ev_tensor hl hev
    have hc := Mma.pro_cnt (hR (take_noUb hX hj)) (by rw [hs]; exact ⟨rfl, by simp, by simp⟩)
      (c := .tma) (by simp)
    rw [hc, hs]
    have := i.isLt
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.pro]
  | tc t => cases t <;> simp [issuesTo] at hpf
  | wait l q ok a sc => simp [issuesTo] at hpf
  | _ => simp [issuesTo] at hpf

/-- **At most one arrival on any object.** -/
theorem mma_arrivals_le (l : Loc) : arrivals l (X.tr y) ≤ 1 := by
  refine countP_le_of_each fun j f hj hpf => ?_
  have h := arrivals_eq hp hX hFw hw j l
  simp only [arrivals] at h
  rw [h]
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | arrive l' tx c r sc =>
    have hr := role hp hX hFw hw hj (.inr (.inr (.inr ⟨l', tx, c, r, sc, rfl⟩)))
    obtain ⟨d, hR, hev, hl, -⟩ := mma_at hp hX hFw hj (fun _ h => by cases h) hr
    obtain ⟨hs, -⟩ := Mma.ev_arrive hl hev
    have hc := Mma.pro_cnt (hR (take_noUb hX hj)) (by rw [hs]; exact ⟨rfl, by simp, by simp⟩)
      (c := .arrive l) (by simp)
    rw [hc, hs]
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.pro]
  | tc t => cases t <;> simp [arrivesOn, sourceArrive] at hpf
  | wait l q ok a sc => simp [arrivesOn, sourceArrive] at hpf
  | _ => simp [arrivesOn, sourceArrive] at hpf

/-- **At most one commit to `bar_q_utccp`.** -/
theorem mma_commits_le : (X.tr y).countP (V5.Domain.commitsTo (loc L y .qUtccp)) ≤ 1 := by
  rw [flow_commitsTo]
  refine countP_le_of_each fun j f hj hpf => ?_
  rw [lane4_commits hp hX hFw hw j]
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | tc t =>
    cases t with
    | commit s =>
      have hr := role hp hX hFw hw hj (.inr (.inl ⟨s, rfl⟩))
      obtain ⟨d, hR, hev, hl, -⟩ := mma_at hp hX hFw hj (fun _ h => by cases h) hr
      have hc := hR (take_noUb hX hj)
      simp only [MbarRow.commitsTo, decide_eq_true_eq] at hpf
      rcases Mma.ev_commit hl hev with ⟨hs, -⟩ | ⟨hs, hm⟩ | ⟨hs, hm⟩
      · rw [Mma.pro_cnt hc (by rw [hs]; exact ⟨rfl, by simp, by simp⟩) (by simp), hs]
        simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.pro, Mma.useAt, V5.ringUses]
      · obtain ⟨⟨-, -, -, -, -, hpha, -⟩, -⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
        rw [hpha] at hm
        replace hm := hm.trans (Mma.qk_loc hp (slot2 d.cnt.toNat))
        exact absurd (hm.symm.trans hpf) (loc_ne (by simp))
      · obtain ⟨⟨-, -, -, -, -, hpha, -⟩, -⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
        rw [hpha] at hm
        replace hm := hm.trans (Mma.sv_loc hp (slot2 d.cnt.toNat))
        exact absurd (hm.symm.trans hpf) (loc_ne (by simp))
    | _ => simp [MbarRow.commitsTo] at hpf
  | wait l q ok a sc => simp [MbarRow.commitsTo] at hpf
  | _ => simp [MbarRow.commitsTo] at hpf

/-- **The lane's commit of use `u` to `svDone s` follows `u + 1` successful polls of
`dequantReady s`** (`DequantInputs.mmaSvArr`). -/
theorem mma_svArr {i pc c : Nat} {s : Fin 2} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) (hm : sp.mbar = mbarLoc L c (.svDone s)) :
    ((X.tr y).take i).countP (V5.Domain.commitsTo (mbarLoc L c (.svDone s))) <
      okPolls (mbarLoc L c (.dequantReady s)) ((X.tr y).take i) := by
  have hr := role hp hX hFw hw he (.inr (.inl ⟨sp, rfl⟩))
  obtain ⟨d, hR, hev, hl, -⟩ := mma_at hp hX hFw he (fun _ h => by cases h) hr
  have hc := hR (take_noUb hX he)
  rcases Mma.ev_commit hl hev with ⟨hs, hm'⟩ | ⟨hs, hm'⟩ | ⟨hs, hm'⟩
  · cases (Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.qUt_loc hp)))).2
  · obtain ⟨⟨-, -, -, -, -, hpha, -⟩, -⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    rw [hpha] at hm'
    cases (Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.qk_loc hp (slot2 d.cnt.toNat))))).2
  · obtain ⟨⟨-, -, -, -, -, hpha, -⟩, hn⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    rw [hpha] at hm'
    obtain ⟨rfl, hf⟩ :=
      Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.sv_loc hp (slot2 d.cnt.toNat))))
    cases MbarFam.svDone.inj hf
    have hC := lane4_commits hp hX hFw hw i (loc L y (.svDone (slot2 d.cnt.toNat)))
    have hP := lane4_okPolls hp hX hFw hw i (loc L y (.dequantReady (slot2 d.cnt.toNat)))
    rw [hn _ (by simp), Mma.cnt_sv hp] at hC
    rw [hn _ (by simp), Mma.cnt_ready hp] at hP
    simp only [loc] at hC hP
    rw [flow_commitsTo, hC, hP, hs]
    simp [Mma.useAt, Mma.Site.idx, Mma.ind, slot2]

/-- **The lane's commit of use `u` to `qkDone s` follows `u` successful polls of `soReady s`**: at
its block's commit to `qk_done` the lane has polled `so_ready` once per earlier use of the slot. -/
theorem mma_qkArr {i pc c : Nat} {s : Fin 2} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) (hm : sp.mbar = mbarLoc L c (.qkDone s)) :
    ((X.tr y).take i).countP (V5.Domain.commitsTo (mbarLoc L c (.qkDone s))) =
      okPolls (mbarLoc L c (.soReady s)) ((X.tr y).take i) := by
  have hr := role hp hX hFw hw he (.inr (.inl ⟨sp, rfl⟩))
  obtain ⟨d, hR, hev, hl, -⟩ := mma_at hp hX hFw he (fun _ h => by cases h) hr
  have hc := hR (take_noUb hX he)
  rcases Mma.ev_commit hl hev with ⟨hs, hm'⟩ | ⟨hs, hm'⟩ | ⟨hs, hm'⟩
  · cases (Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.qUt_loc hp)))).2
  · obtain ⟨⟨-, -, -, -, -, hpha, -⟩, hn⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    rw [hpha] at hm'
    obtain ⟨rfl, hf⟩ :=
      Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.qk_loc hp (slot2 d.cnt.toNat))))
    cases MbarFam.qkDone.inj hf
    have hC := lane4_commits hp hX hFw hw i (loc L y (.qkDone (slot2 d.cnt.toNat)))
    have hP := lane4_okPolls hp hX hFw hw i (loc L y (.soReady (slot2 d.cnt.toNat)))
    rw [hn _ (by simp), Mma.cnt_qk hp] at hC
    rw [hn _ (by simp), Mma.cnt_so hp] at hP
    simp only [loc] at hC hP
    rw [flow_commitsTo, hC, hP, hs]
    simp [Mma.useAt, Mma.Site.idx, Mma.ind, slot2]
  · obtain ⟨⟨-, -, -, -, -, hpha, -⟩, -⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    rw [hpha] at hm'
    cases (Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.sv_loc hp (slot2 d.cnt.toNat))))).2

/-- **The lane's commit of use `u` to `qkDone s` follows `u + 1` successful polls of
`dequantReady s`**: the block's QK follows the poll of the block's ready wait. -/
theorem mma_qkDq {i pc c : Nat} {s : Fin 2} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) (hm : sp.mbar = mbarLoc L c (.qkDone s)) :
    ((X.tr y).take i).countP (V5.Domain.commitsTo (mbarLoc L c (.qkDone s))) <
      okPolls (mbarLoc L c (.dequantReady s)) ((X.tr y).take i) := by
  have hr := role hp hX hFw hw he (.inr (.inl ⟨sp, rfl⟩))
  obtain ⟨d, hR, hev, hl, -⟩ := mma_at hp hX hFw he (fun _ h => by cases h) hr
  have hc := hR (take_noUb hX he)
  rcases Mma.ev_commit hl hev with ⟨hs, hm'⟩ | ⟨hs, hm'⟩ | ⟨hs, hm'⟩
  · cases (Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.qUt_loc hp)))).2
  · obtain ⟨⟨-, -, -, -, -, hpha, -⟩, hn⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    rw [hpha] at hm'
    obtain ⟨rfl, hf⟩ :=
      Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.qk_loc hp (slot2 d.cnt.toNat))))
    cases MbarFam.qkDone.inj hf
    have hC := lane4_commits hp hX hFw hw i (loc L y (.qkDone (slot2 d.cnt.toNat)))
    have hP := lane4_okPolls hp hX hFw hw i (loc L y (.dequantReady (slot2 d.cnt.toNat)))
    rw [hn _ (by simp), Mma.cnt_qk hp] at hC
    rw [hn _ (by simp), Mma.cnt_ready hp] at hP
    simp only [loc] at hC hP
    rw [flow_commitsTo, hC, hP, hs]
    simp [Mma.useAt, Mma.Site.idx, Mma.ind, slot2]
  · obtain ⟨⟨-, -, -, -, -, hpha, -⟩, -⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    rw [hpha] at hm'
    cases (Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.sv_loc hp (slot2 d.cnt.toNat))))).2

/-- **At its wait on `bar_q_tma` the lane has made its arrival and its eight copies.** -/
theorem mma_tmaPre {pc p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X y ⟨pc, .wait (loc L y .qTma) p ok acq sc⟩)
    (hr : 1850 ≤ pc ∧ pc < 2162) :
    arrivals (loc L y .qTma) (X.tr y) = 1 ∧
      (X.tr y).countP (issuesTo (loc L y .qTma)) = 8 := by
  obtain ⟨d, hR, hev, hl, hu⟩ := next_mma hp hFw hn (fun _ h => by cases h) hr
  have hc := hR hu
  have ha := arrivals_eq hp hX hFw hw (X.tr y).length (loc L y .qTma)
  have hi := issues_eq_at_commit hp hX hFw hw (X.tr y).length
  rw [List.take_length] at ha hi
  rw [ha, hi]
  rcases Mma.ev_wait hl hev with ⟨hs, -⟩ | ⟨-, hm⟩ | ⟨hs, hm⟩ | ⟨hs, hm⟩
  · rw [Mma.pro_cnt hc (by rw [hs]; exact ⟨rfl, by simp, by simp⟩) (by simp),
      Mma.pro_cnt hc (by rw [hs]; exact ⟨rfl, by simp, by simp⟩) (by simp), hs]
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.pro, Mma.qTma_eq, Mma.qTma_loc hp]
  · rw [Mma.qUt_loc hp] at hm
    exact absurd hm (loc_ne (by simp))
  · obtain ⟨⟨-, -, -, -, -, hpha, -⟩, -⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    rw [hpha] at hm
    replace hm := hm.trans (Mma.ready_loc hp (slot2 d.cnt.toNat))
    exact absurd hm (loc_ne (by simp))
  · obtain ⟨⟨-, -, -, -, -, hpha, -⟩, -⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    rw [hpha] at hm
    replace hm := hm.trans (Mma.so_loc hp (slot2 d.cnt.toNat))
    exact absurd hm (loc_ne (by simp))

/-- **At its wait on `bar_q_utccp` the lane has no successful poll of it and has committed to
it once.** -/
theorem mma_qUt_wait {pc p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X y ⟨pc, .wait (loc L y .qUtccp) p ok acq sc⟩)
    (hr : 1850 ≤ pc ∧ pc < 2162) :
    okPolls (loc L y .qUtccp) (X.tr y) = 0 ∧
      (X.tr y).countP (V5.Domain.commitsTo (loc L y .qUtccp)) = 1 := by
  obtain ⟨d, hR, hev, hl, hu⟩ := next_mma hp hFw hn (fun _ h => by cases h) hr
  have hc := hR hu
  have ho := lane4_okPolls hp hX hFw hw (X.tr y).length (loc L y .qUtccp)
  have hm := lane4_commits hp hX hFw hw (X.tr y).length (loc L y .qUtccp)
  rw [List.take_length] at ho hm
  rw [ho, flow_commitsTo, hm]
  rcases Mma.ev_wait hl hev with ⟨-, hm⟩ | ⟨hs, -⟩ | ⟨hs, hm⟩ | ⟨hs, hm⟩
  · rw [Mma.qTma_loc hp] at hm
    exact absurd hm (loc_ne (by simp))
  · rw [Mma.pro_cnt hc (by rw [hs]; exact ⟨rfl, by simp, by simp⟩) (by simp),
      Mma.pro_cnt hc (by rw [hs]; exact ⟨rfl, by simp, by simp⟩) (by simp), hs]
    have hq : loc L y .qUtccp ≠ (Mma.objs L y).qTma := by
      rw [Mma.qTma_eq, Mma.qTma_loc hp]; exact loc_ne (by simp)
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.pro, Mma.qUt_eq, Mma.qUt_loc hp, hq,
      Mma.useAt, V5.ringUses]
  · obtain ⟨⟨-, -, -, -, -, hpha, -⟩, -⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    rw [hpha] at hm
    replace hm := hm.trans (Mma.ready_loc hp (slot2 d.cnt.toNat))
    exact absurd hm (loc_ne (by simp))
  · obtain ⟨⟨-, -, -, -, -, hpha, -⟩, -⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    rw [hpha] at hm
    replace hm := hm.trans (Mma.so_loc hp (slot2 d.cnt.toNat))
    exact absurd hm (loc_ne (by simp))

/-- **A lane with an event of the MMA code from the arrival on that exits has committed to
`bar_q_utccp`.** -/
theorem mma_commitExit {j k pc : Nat} {e0 : Event} (he0 : X.get (y, j) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hr0 : 1929 ≤ e0.pc ∧ e0.pc < 2162) (hjk : j < k)
    (hx : X.get (y, k) = some ⟨pc, .exit⟩) :
    1 ≤ (X.tr y).countP (V5.Domain.commitsTo (loc L y .qUtccp)) := by
  obtain ⟨d0, hR0, hE0, hP0⟩ := post_at hp hX hFw he0 hu0 ⟨by omega, hr0.2⟩ (Nat.le_refl j) he0 hu0
  have h8 := Mma.tma_eight (hR0 (take_noUb hX he0)) hP0.2 (by rw [← hE0.1]; omega)
    (by rw [← hE0.1]; omega)
  obtain ⟨dk, hRk, hEk, hPk⟩ := post_at hp hX hFw he0 hu0 ⟨by omega, hr0.2⟩ hjk.le hx
    (fun _ h => by cases h)
  have hs : dk.site = .exit := by
    obtain ⟨-, hk⟩ := hEk
    obtain ⟨-, hl⟩ := hPk
    obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := dk
    cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hk ⊢
    case leave i => exact hl i rfl
  have hmono : ((X.tr y).take j).countP (Mma.cls .tma) ≤
      ((X.tr y).take k).countP (Mma.cls .tma) :=
    (List.take_sublist_take_left hjk.le).countP_le
  rcases Mma.exit_cnt (hRk (take_noUb hX hx)) hs with hc | hc
  · rw [hc .tma (by simp)] at hmono
    have h0 : Mma.cntAt (Mma.objs L y) 1 0 0 false .tma = 0 := by
      simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt]
    omega
  · have h1 := hc (.commit (loc L y .qUtccp)) (by simp)
    have hq : loc L y .qUtccp = (Mma.objs L y).qUt := by rw [Mma.qUt_eq, Mma.qUt_loc hp]
    have h2 : 1 ≤ Mma.cntAt (Mma.objs L y) 31 (Mma.rounds dk.l0 dk.l1) 0 true
        (.commit (loc L y .qUtccp)) := by
      simp only [Mma.cntAt, Mma.proCnt, hq, Mma.ind]
      simp
    rw [flow_commitsTo]
    have h3 : ((X.tr y).take k).countP (MbarRow.commitsTo (loc L y .qUtccp)) ≤
        (X.tr y).countP (MbarRow.commitsTo (loc L y .qUtccp)) :=
      (List.take_sublist k (X.tr y)).countP_le
    rw [lane4_commits hp hX hFw hw k] at h3
    omega

/-- **A query load of the MMA lane writes its own 8192 bytes of the query tile**: the load with
`a` earlier loads to `bar_q_tma` writes only into `[S + 8192 a, S + 8192 (a + 1))` of its CTA,
`S` the shared base. -/
theorem mma_qLoad_range {i pc al : Nat} {s : TensorCopy.Spec}
    (he : X.get (y, i) = some ⟨pc, .tensorIssue al s⟩) :
    1853 < pc ∧ s.mbar = loc L y .qTma ∧ ∃ a < 8,
      ((X.tr y).take i).countP (issuesTo (loc L y .qTma)) = a ∧
      ∀ {x y' j : Nat} {l : Loc}, TensorCopy.writeLoc s x y' j = some l →
        l.space = .shared ∧ l.cta = y / L.block ∧ L.sharedBase + 8192 * a ≤ l.addr ∧
          l.addr < L.sharedBase + 8192 * a + 8192 := by
  have hr := role hp hX hFw hw he (.inr (.inr (.inl ⟨al, s, rfl⟩)))
  obtain ⟨d, hR, ⟨hpc, hE⟩, hl, -⟩ := mma_at hp hX hFw he (fun _ h => by cases h) hr
  have hc := hR (take_noUb hX he)
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp only [Mma.EvK] at hE
  case qLoad i =>
    have hpc' : 1853 < pc := by
      simp only [Mma.Site.pc] at hpc
      have hi := i.isLt
      rw [hpc]
      fin_cases i <;> simp
    rcases hE with ⟨a', s', hk', hmb, -, hsb, ⟨h0, hr', hf, hsw⟩, bb, hb, hmap⟩ | ⟨f, hf⟩
    · cases hk'
      refine ⟨hpc', hmb.trans (Mma.qTma_loc hp), i.val, i.isLt, ?_, fun {x y' j l} hl => ?_⟩
      · rw [issues_eq_at_commit hp hX hFw hw,
          Mma.pro_cnt hc (by exact ⟨rfl, by simp, by simp⟩) (c := .tma) (by simp)]
        simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.pro]
      · obtain ⟨h1, h2, h3, h4⟩ := TensorCopy.writeLoc_b128_64 h0 hr' hf hsw hl
        rw [hsb] at h1 h2 h3 h4
        exact ⟨h1, h2, h3, by omega⟩
    · cases hf
  case leave i => exact absurd rfl (hl i)
  all_goals simp [Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE

/-- **A query load of the MMA lane writes every byte of its own 8192 bytes of the query tile**:
the load with `a` earlier loads to `bar_q_tma` has, for each byte of
`[S + 8192 a, S + 8192 (a + 1))` of its CTA, a slot whose location it is. -/
theorem mma_qLoad_onto {i pc al : Nat} {s : TensorCopy.Spec}
    (he : X.get (y, i) = some ⟨pc, .tensorIssue al s⟩) :
    ∃ a < 8, ((X.tr y).take i).countP (issuesTo (loc L y .qTma)) = a ∧
      ∀ {l : Loc}, l.space = .shared → l.cta = y / L.block → L.sharedBase + 8192 * a ≤ l.addr →
        l.addr < L.sharedBase + 8192 * a + 8192 →
          ∃ x y' j, TensorCopy.writeLoc s x y' j = some l := by
  have hr := role hp hX hFw hw he (.inr (.inr (.inl ⟨al, s, rfl⟩)))
  obtain ⟨d, hR, ⟨hpc, hE⟩, hl, -⟩ := mma_at hp hX hFw he (fun _ h => by cases h) hr
  have hc := hR (take_noUb hX he)
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp only [Mma.EvK] at hE
  case qLoad i =>
    rcases hE with ⟨a', s', hk', hmb, -, hsb, ⟨h0, hr', hf, hsw⟩, bb, hb, hmap⟩ | ⟨f, hf⟩
    · cases hk'
      refine ⟨i.val, i.isLt, ?_, fun {l} h1 h2 h3 h4 => ?_⟩
      · rw [issues_eq_at_commit hp hX hFw hw,
          Mma.pro_cnt hc (by exact ⟨rfl, by simp, by simp⟩) (c := .tma) (by simp)]
        simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.pro]
      · refine TensorCopy.writeLoc_b128_64_onto h0 hr' hf hsw ?_ ?_ ?_ ?_ <;> rw [hsb] <;>
          assumption
    · cases hf
  case leave i => exact absurd rfl (hl i)
  all_goals simp [Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The MMA lane's copies come once each, before its MMAs

For a lane with copies (`tcgen05.cp`) at MMA pcs, from the role's counts (`Mma/Ref.lean`: before
copy `k` the lane has made `k` copies, in the block loop all sixteen):

* `mma_cp_once`: two copies of the lane to one Tensor Memory address are one event;
* `mma_cp_first`: a copy of the lane precedes every MMA of the lane. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- An event of a list counted by `p` raises the count of every longer prefix. -/
private theorem count_step {l : List Event} {p : Event → Bool} {i j : Nat} {f : Event}
    (hf : l[i]? = some f) (hp : p f = true) (hij : i < j) :
    (l.take i).countP p + 1 ≤ (l.take j).countP p := by
  have hi : i < l.length := (List.getElem?_eq_some_iff.mp hf).1
  have h1 : l.take (i + 1) = l.take i ++ [f] := by
    rw [List.take_add_one, hf]
    rfl
  have h2 := (List.take_sublist_take_left (l := l) (show i + 1 ≤ j by omega)).countP_le (p := p)
  rw [h1, List.countP_append] at h2
  simpa [hp] using h2

/-- The tiles of the shared workspace start at a multiple of 128 bytes. -/
theorem shared_base_128 (hp : Pre P L m) : L.sharedBase % 128 = 0 := by
  simpa only [Nat.add_zero] using Mma.base_128 hp 0 rfl

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- A copy of the lane is copy `k` of the prologue, after `k` copies, to column `256 + 8 k`. -/
private theorem cp_site {i pc : Nat} {c : TcCopy.Spec}
    (hi : X.get (g, i) = some ⟨pc, .tc (.cp c)⟩) (hr : 1850 ≤ pc ∧ pc < 2162) :
    ∃ k : Fin 16, c.address = 256 + 8 * k.val ∧ Mma.cls .cp ⟨pc, .tc (.cp c)⟩ = true ∧
      ((X.tr g).take i).countP (Mma.cls .cp) = k.val := by
  obtain ⟨d, hR, ⟨hpc, hE⟩, hl, -⟩ := mma_at hp hX hFw hi (fun _ h => by cases h) hr
  have hc := hR (take_noUb hX hi)
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE
  case leave s => exact absurd rfl (hl s)
  case qCopy k =>
    obtain ⟨-, -, ha, -⟩ := hE
    have hn := Mma.pro_cnt hc ⟨rfl, by simp, by simp⟩ (c := .cp) (by simp)
    refine ⟨k, by simpa [Mma.cpCol] using ha, ?_, ?_⟩
    · have hin : 1853 ≤ pc ∧ pc ≤ 2160 := by
        simp only [Mma.Site.pc] at hpc
        split at hpc <;> omega
      simp [Mma.cls, Mma.inRole, Mma.kindOf, hin]
    · rw [hn]
      simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.pro]

/-- **Two copies of the lane to one address are one event.** -/
theorem mma_cp_once {i j pc pc' : Nat} {c c' : TcCopy.Spec}
    (hi : X.get (g, i) = some ⟨pc, .tc (.cp c)⟩) (hj : X.get (g, j) = some ⟨pc', .tc (.cp c')⟩)
    (hr : 1850 ≤ pc ∧ pc < 2162) (hr' : 1850 ≤ pc' ∧ pc' < 2162) (ha : c.address = c'.address) :
    i = j := by
  obtain ⟨k, hk, hci, hni⟩ := cp_site hp hX hFw hi hr
  obtain ⟨k', hk', hcj, hnj⟩ := cp_site hp hX hFw hj hr'
  have hkk : k.val = k'.val := by omega
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := count_step (l := X.tr g) hi hci h
    simp only at this
    omega
  · exact h
  · have := count_step (l := X.tr g) hj hcj h
    simp only at this
    omega

/-- **A copy of the lane precedes every MMA of the lane.** -/
theorem mma_cp_first {i j pc pc' : Nat} {c : TcCopy.Spec} {dc : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat}
    (hi : X.get (g, i) = some ⟨pc, .tc (.cp c)⟩)
    (hj : X.get (g, j) = some ⟨pc', .tc (.mma dc s acc mask)⟩)
    (hr : 1850 ≤ pc ∧ pc < 2162) (hr' : 1850 ≤ pc' ∧ pc' < 2162) : i < j := by
  obtain ⟨k, -, hci, hni⟩ := cp_site hp hX hFw hi hr
  obtain ⟨d, hR, ⟨-, hE⟩, hl, -⟩ := mma_at hp hX hFw hj (fun _ h => by cases h) hr'
  have hc := hR (take_noUb hX hj)
  have h16 : ((X.tr g).take j).countP (Mma.cls .cp) = 16 := by
    obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
    cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE
    case leave s => exact absurd rfl (hl s)
    all_goals
      obtain ⟨-, hn⟩ := (Mma.core_loop (by rfl)).mp hc
      rw [hn _ (by simp)]
      simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt]
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · exact h
  · rw [hi] at hj
    cases hj
  · have := (List.take_sublist_take_left (l := X.tr g) h.le).countP_le (p := Mma.cls .cp)
    have := k.isLt
    omega

/-- Copy `k` of the prologue: its source descriptor and its CTA. -/
private theorem cp_src {i pc : Nat} {c : TcCopy.Spec}
    (hi : X.get (g, i) = some ⟨pc, .tc (.cp c)⟩) (hr : 1850 ≤ pc ∧ pc < 2162) :
    ∃ k : Fin 16, ((X.tr g).take i).countP (Mma.cls .cp) = k.val ∧
      c.shape = .s128x256b ∧ c.src = MmaFoot.keyDesc L.sharedBase k.val ∧
      c.ctas = [g / L.block] ∧ warp L g = 4 ∧ 1853 < pc ∧ c.fmt = none := by
  obtain ⟨d, hR, ⟨hpc, hE⟩, hl, hw⟩ := mma_at hp hX hFw hi (fun _ h => by cases h) hr
  have hc := hR (take_noUb hX hi)
  have hg : g < L.threads := V5.Frame.lt_of_get hX hi
  have hb : 0 < L.block := by rw [hp.block]; decide
  have hgs : L.ctaGroup (g / L.block) .one = some [g / L.block] :=
    ctaGroup_self hp ((Nat.div_lt_iff_lt_mul hb).2 hg)
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp only [Mma.EvK] at hE
  case qCopy k =>
    rcases hE with ⟨s', hk, hsh, hfmt, -, hct, hsrc⟩ | ⟨f, hf⟩
    · cases hk
      rw [hgs] at hct
      rw [Mma.cpW_decode hp k.isLt] at hsrc
      have hpc' : 1853 < pc := by
        simp only [Mma.Site.pc] at hpc
        have := k.isLt
        split at hpc <;> omega
      refine ⟨k, ?_, hsh, (Option.some.inj hsrc).symm, (Option.some.inj hct).symm, hw, hpc', hfmt⟩
      rw [Mma.pro_cnt hc ⟨rfl, by simp, by simp⟩ (c := .cp) (by simp)]
      simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.pro]
    · cases hf
  case leave k => exact absurd rfl (hl k)
  all_goals simp [Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE

/-- **The spec of a copy of the lane**: shape `128x256b`, source descriptor of copy `k` of the
query tile, the lane's CTA only. -/
theorem mma_cp_spec {i pc : Nat} {c : TcCopy.Spec}
    (hi : X.get (g, i) = some ⟨pc, .tc (.cp c)⟩) (hr : 1850 ≤ pc ∧ pc < 2162) :
    ∃ k : Fin 16, c.shape = .s128x256b ∧ c.src = MmaFoot.keyDesc L.sharedBase k.val ∧
      c.ctas = [g / L.block] := by
  obtain ⟨k, -, hsh, hsrc, hct, -⟩ := cp_src hp hX hFw hi hr
  exact ⟨k, hsh, hsrc, hct⟩

/-- **A copy of the lane does not decompress**: its words are its source bytes. -/
theorem mma_cp_fmt {i pc : Nat} {c : TcCopy.Spec}
    (hi : X.get (g, i) = some ⟨pc, .tc (.cp c)⟩) (hr : 1850 ≤ pc ∧ pc < 2162) :
    c.fmt = none := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := cp_src hp hX hFw hi hr
  exact h

/-- A commit of the lane follows all sixteen copies. -/
private theorem commit_cps {i pc : Nat} {sp : TcCommit.Spec}
    (hi : X.get (g, i) = some ⟨pc, .tc (.commit sp)⟩) (hr : 1850 ≤ pc ∧ pc < 2162) :
    ((X.tr g).take i).countP (Mma.cls .cp) = 16 := by
  obtain ⟨d, hR, hev, hl, -⟩ := mma_at hp hX hFw hi (fun _ h => by cases h) hr
  have hc := hR (take_noUb hX hi)
  rcases Mma.ev_commit hl hev with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
  · rw [Mma.pro_cnt hc (by rw [hs]; exact ⟨rfl, by simp, by simp⟩) (c := .cp) (by simp), hs]
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.pro]
  all_goals
    obtain ⟨-, hn⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    rw [hn _ (by simp)]
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt]

/-- **The sixteen copies cover the query tile before any commit of the lane**: a byte of the
dequantized tile 0 of the lane's CTA is a source byte of a copy before the commit. -/
theorem mma_cp_cover {i pc : Nat} {sp : TcCommit.Spec}
    (hi : X.get (g, i) = some ⟨pc, .tc (.commit sp)⟩) (hr : 1850 ≤ pc ∧ pc < 2162)
    {l : Loc} (hl : MemRow.LocIn L (g / L.block) (.dequant 0) l) :
    ∃ j < i, ∃ pc' c idx, X.get (g, j) = some ⟨pc', .tc (.cp c)⟩ ∧ MmaAt L g pc' ∧
      X.MmaFootprint (g, j) false idx l := by
  obtain ⟨hsp, hcta, hlo, hhi⟩ := hl
  simp only [Region.lo, Region.size] at hlo hhi
  have hB := Mma.base_128 hp 0 rfl
  simp only [Nat.add_zero] at hB hlo hhi
  obtain ⟨k, idx, hk, hidx, hb⟩ := MmaFoot.copy_cover (cta := l.cta) hB hlo (by omega)
  have h16 := commit_cps hp hX hFw hi hr
  obtain ⟨j, x, hj, hx, hcnt⟩ := MbarRing.Slot.exists_nth_countP (Mma.cls .cp) (c := k)
    (xs := (X.tr g).take i) (by omega)
  have hji : j < i := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hji.le] at hcnt
  have hget : X.get (g, j) = some x := by
    change (X.tr g)[j]? = some x
    rw [← hj, List.getElem?_take, ite_eq_left hji]
  obtain ⟨pc', kd⟩ := x
  have hl' : l = ⟨.shared, l.cta, l.addr⟩ := by
    obtain ⟨sp, c, a⟩ := l
    simp only at hsp ⊢
    rw [hsp]
  have hs4 : idx % 4096 = idx := Nat.mod_eq_of_lt hidx
  have hin : 1850 ≤ pc' ∧ pc' < 2162 := by
    simp only [Mma.cls, Bool.and_eq_true, Mma.inRole, decide_eq_true_eq] at hx
    omega
  cases kd <;> try (simp [Mma.cls, Mma.kindOf] at hx; done)
  case wait q p ok a sc => cases ok <;> simp [Mma.cls, Mma.kindOf] at hx
  case tc t =>
    cases t <;> try (simp [Mma.cls, Mma.kindOf] at hx; done)
    case cp c =>
      obtain ⟨k', hk', hsh, hsrc, hct, hw, -, -⟩ := cp_src hp hX hFw hget hin
      obtain rfl : k'.val = k := by omega
      refine ⟨j, hji, pc', c, idx, hget, ⟨hw, hin⟩, ?_⟩
      refine Or.inr ⟨c, 0, l.cta, ⟨pc', hget⟩, rfl, ?_, ?_, ?_⟩
      · rw [hct]
        simp [hcta]
      · simp [hsh, TcCpShape.sourceBytes, TcCpShape.rows, TcCpShape.rowBytes]
        omega
      · rw [hsh, hsrc]
        simp only [TcCpShape.sourceBytes, TcCpShape.rows, TcCpShape.rowBytes]
        rw [hs4, hl']
        exact hb

/-- **Copy `k` precedes every MMA of the lane**: it exists, in the lane, at a pc of the MMA code,
to column `256 + 8 k`. -/
theorem mma_cp_exists {j pc' dc : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hj : X.get (g, j) = some ⟨pc', .tc (.mma dc s acc mask)⟩) (hr' : 1850 ≤ pc' ∧ pc' < 2162)
    {k : Nat} (hk : k < 16) :
    ∃ i < j, ∃ pc c, X.get (g, i) = some ⟨pc, .tc (.cp c)⟩ ∧ (1850 ≤ pc ∧ pc < 2162) ∧
      c.address = 256 + 8 * k := by
  obtain ⟨d, hR, ⟨-, hE⟩, hl, -⟩ := mma_at hp hX hFw hj (fun _ h => by cases h) hr'
  have hc := hR (take_noUb hX hj)
  have h16 : ((X.tr g).take j).countP (Mma.cls .cp) = 16 := by
    obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
    cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE
    case leave s => exact absurd rfl (hl s)
    all_goals
      obtain ⟨-, hn⟩ := (Mma.core_loop (by rfl)).mp hc
      rw [hn _ (by simp)]
      simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt]
  obtain ⟨i, x, hi, hx, hcnt⟩ := MbarRing.Slot.exists_nth_countP (Mma.cls .cp) (c := k)
    (xs := (X.tr g).take j) (by omega)
  have hij : i < j := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hij.le] at hcnt
  have hget : X.get (g, i) = some x := by
    change (X.tr g)[i]? = some x
    rw [← hi, List.getElem?_take, ite_eq_left hij]
  obtain ⟨pc, kd⟩ := x
  have hin : 1850 ≤ pc ∧ pc < 2162 := by
    simp only [Mma.cls, Bool.and_eq_true, Mma.inRole, decide_eq_true_eq] at hx
    omega
  cases kd <;> try (simp [Mma.cls, Mma.kindOf] at hx; done)
  case wait q p ok a sc => cases ok <;> simp [Mma.cls, Mma.kindOf] at hx
  case tc t =>
    cases t <;> try (simp [Mma.cls, Mma.kindOf] at hx; done)
    case cp c =>
      obtain ⟨k', ha, -, hn'⟩ := cp_site hp hX hFw hget hin
      have hkk : k'.val = k := by omega
      exact ⟨i, hij, pc, c, hget, hin, by rw [ha, hkk]⟩

/-- **A copy of the lane is after the election** (`MmaOn`). -/
theorem mma_cp_on {i pc : Nat} {c : TcCopy.Spec}
    (hi : X.get (g, i) = some ⟨pc, .tc (.cp c)⟩) (hat : MmaAt L g pc) : 1853 < pc := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := cp_src hp hX hFw hi ⟨hat.2.1, hat.2.2⟩
  exact h

/-- **Every copy of the lane precedes every commit of the lane.** -/
theorem mma_cp_before_commit {j ic pc pc' : Nat} {c : TcCopy.Spec} {sp : TcCommit.Spec}
    (hj : X.get (g, j) = some ⟨pc, .tc (.cp c)⟩) (hr : 1850 ≤ pc ∧ pc < 2162)
    (hi : X.get (g, ic) = some ⟨pc', .tc (.commit sp)⟩) (hr' : 1850 ≤ pc' ∧ pc' < 2162) :
    j < ic := by
  obtain ⟨k, -, -, hk⟩ := cp_site hp hX hFw hj hr
  have h16 := commit_cps hp hX hFw hi hr'
  by_contra hh
  have := (List.take_sublist_take_left (l := X.tr g) (Nat.le_of_not_lt hh)).countP_le
    (p := Mma.cls .cp)
  have := k.isLt
  omega

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end
end
end
end

section
section

public section

/-! # The MMA lane's block of a PV MMA

-- domain: consistent

An MMA of the MMA warp with D below column 256 is a PV MMA (`pv k`; the QK MMAs write D at
column 400) of some block `d` of the loop. The block's events before it are, per block `r ≤ d`,
the poll of `so_ready[r % 2]` and the commit to `qk_done[r % 2]`; the later blocks' come after
it. So at the MMA the lane's successful polls of `soReady j` and its commits to `qkDone j` are
both the uses of slot `j` among the first `d + 1` blocks (`mma_pvBlock`): read off the
reference invariant's counts at the `pv` site (`Mma.cnt_so`, `Mma.cnt_qk`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A slot's uses at a place past its block's event are those of the blocks up to the block. -/
private theorem use_succ {j r i k : Nat} (hj : j < 2) (hk : k ≤ i) :
    Mma.useAt j r i k = V5.ringUses 2 j (r + 1) := by
  unfold Mma.useAt Mma.ind V5.ringUses
  split_ifs <;> omega

/-- **The block of a PV MMA**: at an MMA of the MMA warp with D below column 256, of block `d`,
the lane's successful polls of `soReady j` and its commits to `qkDone j` are the uses of slot `j`
among blocks `0 … d`. -/
theorem mma_pvBlock (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {y i pc b : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (he : X.get (y, i) = some ⟨pc, .tc (.mma b s acc mask)⟩)
    (hat : MbarRow.MmaAt L y pc) (hb : b < 256) :
    ∃ d, ∀ j : Fin 2,
      okPolls (mbarLoc L (y / L.block) (.soReady j)) ((X.tr y).take i) = V5.ringUses 2 j (d + 1) ∧
      ((X.tr y).take i).countP (V5.Domain.commitsTo (mbarLoc L (y / L.block) (.qkDone j))) =
        V5.ringUses 2 j (d + 1) := by
  obtain ⟨hw, hlo, hhi⟩ := hat
  have hub : ∀ f, (⟨pc, .tc (.mma b s acc mask)⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  obtain ⟨d, hR, ⟨-, hE⟩, hl, -⟩ := mma_at hp hX hFw he hub ⟨hlo, hhi⟩
  have hc := hR (take_noUb hX he)
  cases hs : d.site with
  | pv k =>
    obtain ⟨-, hn⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    refine ⟨d.cnt.toNat, fun j => ⟨?_, ?_⟩⟩
    · have hP := lane4_okPolls hp hX hFw hw i (loc L y (.soReady j))
      rw [hn _ (by simp), Mma.cnt_so hp, hs] at hP
      simp only [loc] at hP
      rw [hP, use_succ j.isLt (by simp only [Mma.Site.idx]; omega)]
    · have hC := lane4_commits hp hX hFw hw i (loc L y (.qkDone j))
      rw [hn _ (by simp), Mma.cnt_qk hp, hs] at hC
      simp only [loc] at hC
      rw [flow_commitsTo, hC, use_succ j.isLt (by simp only [Mma.Site.idx]; omega)]
  | qk k =>
    exfalso
    simp only [Mma.EvK, hs] at hE
    rcases hE with ⟨s', h1, -⟩ | ⟨f, hf⟩
    · simp only [Kind.tc.injEq, TcKind.mma.injEq] at h1
      have h4 : Mma.qkCol = 400 := rfl
      omega
    · cases hf
  | leave s' => exact absurd hs (hl s')
  | _ =>
    exfalso
    simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, hs] at hE

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The MMA lane's block of a QK MMA

An MMA of the MMA warp with D at column 400 is a QK MMA (`qk k`, `k < 16`) of some block `d` of
the loop. Before it the lane has made, per block before `d`, the poll of `soReady[r % 2]` and the
commit to `qkDone[r % 2]` (they come after the block's QK MMAs): at the MMA the lane's successful
polls of `soReady j` and its commits to `qkDone j` are both the uses of slot `j` among blocks
`0 … d - 1` (`mma_qkMmaBlock`), read off the reference invariant's counts at the `qk` site. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A slot's uses at a place before its block's event are those of the blocks before it. -/
private theorem use_before_qk_block {j r i k : Nat} (hk : i < k) :
    Mma.useAt j r i k = V5.ringUses 2 j r := by
  unfold Mma.useAt Mma.ind V5.ringUses
  split_ifs <;> omega

/-- **The block of a QK MMA**: at an MMA of the MMA warp with D at column 400, of block `d`, the
lane's successful polls of `soReady j` and its commits to `qkDone j` are the uses of slot `j`
among blocks `0 … d - 1`. -/
theorem mma_qkMmaBlock (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {y i pc : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (he : X.get (y, i) = some ⟨pc, .tc (.mma 400 s acc mask)⟩)
    (hat : MbarRow.MmaAt L y pc) :
    ∃ d, ∀ j : Fin 2,
      okPolls (mbarLoc L (y / L.block) (.soReady j)) ((X.tr y).take i) = V5.ringUses 2 j d ∧
      ((X.tr y).take i).countP (V5.Domain.commitsTo (mbarLoc L (y / L.block) (.qkDone j))) =
        V5.ringUses 2 j d := by
  obtain ⟨hw, hlo, hhi⟩ := hat
  have hub : ∀ f, (⟨pc, .tc (.mma 400 s acc mask)⟩ : Event).kind ≠ .ub f :=
    fun _ h => by cases h
  obtain ⟨d, hR, ⟨-, hE⟩, hl, -⟩ := mma_at hp hX hFw he hub ⟨hlo, hhi⟩
  have hc := hR (take_noUb hX he)
  cases hs : d.site with
  | qk k =>
    obtain ⟨-, hn⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    refine ⟨d.cnt.toNat, fun j => ⟨?_, ?_⟩⟩
    · have hP := lane4_okPolls hp hX hFw hw i (loc L y (.soReady j))
      rw [hn _ (by simp), Mma.cnt_so hp, hs] at hP
      simp only [loc] at hP
      rw [hP, use_before_qk_block (by simp only [Mma.Site.idx]; omega)]
    · have hC := lane4_commits hp hX hFw hw i (loc L y (.qkDone j))
      rw [hn _ (by simp), Mma.cnt_qk hp, hs] at hC
      simp only [loc] at hC
      rw [flow_commitsTo, hC, use_before_qk_block (by simp only [Mma.Site.idx]; omega)]
  | pv k =>
    exfalso
    simp only [Mma.EvK, hs] at hE
    rcases hE with ⟨s', h1, -⟩ | ⟨f, hf⟩
    · simp only [Kind.tc.injEq, TcKind.mma.injEq] at h1
      have h4 : 400 = Mma.pvCol k := h1.1
      simp only [Mma.pvCol] at h4
      omega
    · cases hf
  | leave s' => exact absurd hs (hl s')
  | _ =>
    exfalso
    simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, hs] at hE

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The B operand and the tile use of a QK MMA

A QK MMA (D at column 400) of the MMA warp is QK MMA `k` of a block `d` (the `24 d + k`-th MMA
issue): its B descriptor is the key layout of the dequantized tile `d % 2` (`keyDesc`, `qkD`), and
at it the lane has polled `dequantReady (d % 2)` `u + 1` times and committed `svDone (d % 2)`
`u` times, `u = V5.ringUses 2 (d % 2) d` (`mma_qkB`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MmaFoot MbarRow RoleView

private theorem cls_mma_qk_b (e : Event) : Mma.cls .mma e = isMmaIssue e := by
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | wait q p ok a sc => cases ok <;> simp [Mma.cls, Mma.inRole, Mma.kindOf, isMmaIssue]
  | tc t => cases t <;> simp [Mma.cls, Mma.inRole, Mma.kindOf, isMmaIssue]
  | _ => simp [Mma.cls, Mma.inRole, Mma.kindOf, isMmaIssue]

private theorem issues_eq_qk_b (xs : List Event) : xs.countP (Mma.cls .mma) = mmaIssues xs :=
  List.countP_congr fun e _ => by rw [cls_mma_qk_b]

/-- **A QK MMA's B operand and tile use**: block `d`, step `k`, the descriptor `qkD`, B at the key
layout of tile `d % 2`, and the uses of that tile. -/
theorem mma_qkB (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {y i pc : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (he : X.get (y, i) = some ⟨pc, .tc (.mma 400 s acc mask)⟩)
    (hat : MbarRow.MmaAt L y pc) :
    ∃ d k, k < 16 ∧ mmaIssues ((X.tr y).take i) = 24 * d + k ∧ s.descriptor = qkD ∧
      s.b = keyDesc (L.sharedBase + 65536 * (d % 2)) k ∧
      s.lowCta = y / L.block ∧ ∀ j : Fin 2, j.val = d % 2 →
        okPolls (mbarLoc L (y / L.block) (.dequantReady j)) ((X.tr y).take i) =
          V5.ringUses 2 j.val d + 1 ∧
        ((X.tr y).take i).countP (V5.Domain.commitsTo (mbarLoc L (y / L.block) (.svDone j))) =
          V5.ringUses 2 j.val d := by
  obtain ⟨hw, hlo, hhi⟩ := hat
  have hg : y < L.threads := V5.Frame.lt_of_get hX he
  have hb : 0 < L.block := by rw [hp.block]; decide
  have hgs : L.ctaGroup (y / L.block) .one = some [y / L.block] :=
    ctaGroup_self hp ((Nat.div_lt_iff_lt_mul hb).2 hg)
  obtain ⟨d, hR, ⟨hpc, hE⟩, hl, -⟩ := mma_at hp hX hFw he (fun _ h => by cases h) ⟨hlo, hhi⟩
  have hc := hR (take_noUb hX he)
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site
  case leave s' => exact absurd rfl (hl s')
  case qk k =>
    obtain ⟨⟨-, -, -, -, -, hpha, -⟩, hn⟩ := (Mma.core_loop (by rfl)).mp hc
    have hh : cnt.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    dsimp only at hpha
    subst hpha
    rcases hE with ⟨s'', hk, haT, hdi, ⟨ctas, hct, hcl, -⟩, -, hBd⟩ | ⟨f, hf⟩
    · cases hk
      have hD := qkD_eq hdi
      rw [hD, show qkD.group = .one from rfl, hgs] at hct
      cases hct
      simp only [List.head?_cons, Option.some.injEq] at hcl
      rw [Mma.qkBW_decode hp hh k.isLt] at hBd
      have hkk := k.isLt
      refine ⟨cnt.toNat, k.val, hkk, ?_, hD, (Option.some.inj hBd).symm, hcl.symm,
        fun j hj => ⟨?_, ?_⟩⟩
      · rw [← issues_eq_qk_b, hn _ (by simp)]
        simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.idx, Mma.mmaIn,
          show ¬ 2 + k.val ≤ 1 by omega, show 2 + k.val ≤ 18 by omega]
      · have hP := lane4_okPolls hp hX hFw hw i (loc L y (.dequantReady j))
        rw [hn _ (by simp), Mma.cnt_ready hp] at hP
        simp only [loc] at hP
        rw [hP]
        unfold Mma.useAt Mma.ind
        have hk1 : 1 ≤ (Mma.Site.qk k).idx := by simp only [Mma.Site.idx]; omega
        simp only [hj, true_and, hk1, ↓reduceIte]
      · have hC := lane4_commits hp hX hFw hw i (loc L y (.svDone j))
        rw [hn _ (by simp), Mma.cnt_sv hp] at hC
        simp only [loc] at hC
        rw [flow_commitsTo, hC]
    · cases hf
  all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE
  case pv k =>
    obtain ⟨⟨h4, -⟩, -⟩ := hE
    simp only [Mma.pvCol] at h4
    omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The block and slot of a QK MMA together

An MMA of the MMA warp with D at column 400 is QK MMA `k` of a block `d`: it is the `24 d + k`-th
MMA issue of the lane, and at it the lane's successful polls of `soReady j` and commits to
`qkDone j` are the uses of slot `j` among the blocks before `d` (`mma_qkAt`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

omit P L m X in
private theorem block_cls_mma (e : Event) : Mma.cls .mma e = isMmaIssue e := by
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | wait q p ok a sc => cases ok <;> simp [Mma.cls, Mma.inRole, Mma.kindOf, isMmaIssue]
  | tc t => cases t <;> simp [Mma.cls, Mma.inRole, Mma.kindOf, isMmaIssue]
  | _ => simp [Mma.cls, Mma.inRole, Mma.kindOf, isMmaIssue]

omit P L m X in
private theorem block_issues_eq (xs : List Event) : xs.countP (Mma.cls .mma) = mmaIssues xs :=
  List.countP_congr fun e _ => by rw [block_cls_mma]

private theorem use_pre {j r i k : Nat} (hk : i < k) :
    Mma.useAt j r i k = V5.ringUses 2 j r := by
  unfold Mma.useAt Mma.ind V5.ringUses
  split_ifs <;> omega

/-- **A QK MMA is the `24 d + k`-th MMA issue of block `d`**, with the lane's polls and commits
before it the uses before block `d`. -/
theorem mma_qkAt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {y i pc : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (he : X.get (y, i) = some ⟨pc, .tc (.mma 400 s acc mask)⟩)
    (hat : MbarRow.MmaAt L y pc) :
    ∃ d k, k < 16 ∧ mmaIssues ((X.tr y).take i) = 24 * d + k ∧ ∀ j : Fin 2,
      okPolls (mbarLoc L (y / L.block) (.soReady j)) ((X.tr y).take i) = V5.ringUses 2 j d ∧
      ((X.tr y).take i).countP (V5.Domain.commitsTo (mbarLoc L (y / L.block) (.qkDone j))) =
        V5.ringUses 2 j d := by
  obtain ⟨hw, hlo, hhi⟩ := hat
  obtain ⟨d, hR, ⟨-, hE⟩, hl, -⟩ := mma_at hp hX hFw he (fun _ h => by cases h) ⟨hlo, hhi⟩
  have hc := hR (take_noUb hX he)
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE
  case leave s' => exact absurd rfl (hl s')
  case pv k =>
    obtain ⟨⟨h4, -⟩, -⟩ := hE
    simp only [Mma.pvCol] at h4
    omega
  case qk k =>
    obtain ⟨-, hn⟩ := (Mma.core_loop (by rfl)).mp hc
    have hk := k.isLt
    refine ⟨cnt.toNat, k.val, hk, ?_, fun j => ⟨?_, ?_⟩⟩
    · rw [← block_issues_eq, hn _ (by simp)]
      simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.idx, Mma.mmaIn,
        show ¬ 2 + k.val ≤ 1 by omega, show 2 + k.val ≤ 18 by omega]
    · have hP := lane4_okPolls hp hX hFw hw i (loc L y (.soReady j))
      rw [hn _ (by simp), Mma.cnt_so hp] at hP
      simp only [loc] at hP
      rw [hP, use_pre (by simp only [Mma.Site.idx]; omega)]
    · have hC := lane4_commits hp hX hFw hw i (loc L y (.qkDone j))
      rw [hn _ (by simp), Mma.cnt_qk hp] at hC
      simp only [loc] at hC
      rw [flow_commitsTo, hC, use_pre (by simp only [Mma.Site.idx]; omega)]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # What a PV MMA is: its slot, block, accumulate flag and descriptors

A PV MMA (D below column 256) of the MMA lane is PV MMA `k < 8` at `pvPc k`, with D at
`128 (k % 2)`, the `24 d + 16 + k`-th MMA issue of the lane (`d` the block), accumulating iff
`2 ≤ k` or `1 ≤ d`; its descriptor is `pvD`, its A the P tile's `probDesc (sharedBase + 204800) k`,
in shared memory (`mma_pvAt`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private theorem cls_mma' (e : Event) : Mma.cls .mma e = isMmaIssue e := by
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | wait q p ok a sc => cases ok <;> simp [Mma.cls, Mma.inRole, Mma.kindOf, isMmaIssue]
  | tc t => cases t <;> simp [Mma.cls, Mma.inRole, Mma.kindOf, isMmaIssue]
  | _ => simp [Mma.cls, Mma.inRole, Mma.kindOf, isMmaIssue]

private theorem issues_eq' (xs : List Event) : xs.countP (Mma.cls .mma) = mmaIssues xs :=
  List.countP_congr fun e _ => by rw [cls_mma']

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **A PV MMA of the lane**: PV MMA `k` of block `d`. -/
theorem mma_pvAt {i pc bb : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb s acc mask)⟩) (hat : MmaAt L g pc)
    (hb : bb < 256) :
    ∃ d k, k < 8 ∧ pc = TmemRow.pvPc k ∧ bb = 128 * (k % 2) ∧
      mmaIssues ((X.tr g).take i) = 24 * d + 16 + k ∧ (acc = true ↔ (2 ≤ k ∨ 1 ≤ d)) ∧
      s.descriptor = MmaFoot.pvD ∧ s.aTmem = none ∧
      s.a = MmaFoot.probDesc (L.sharedBase + 204800) k ∧
      (∀ j : Fin 2, okPolls (mbarLoc L (g / L.block) (.soReady j)) ((X.tr g).take i) =
        V5.ringUses 2 j (d + 1)) ∧
      s.b = MmaFoot.valueDesc (L.sharedBase + 65536 * (d % 2)) k ∧ s.lowCta = g / L.block ∧
      ∀ j : Fin 2, j.val = d % 2 →
        okPolls (mbarLoc L (g / L.block) (.dequantReady j)) ((X.tr g).take i) =
          V5.ringUses 2 j.val d + 1 ∧
        ((X.tr g).take i).countP (V5.Domain.commitsTo (mbarLoc L (g / L.block) (.svDone j))) =
          V5.ringUses 2 j.val d := by
  obtain ⟨hw, hlo, hhi⟩ := hat
  have hg : g < L.threads := V5.Frame.lt_of_get hX hx
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hgs : L.ctaGroup (g / L.block) .one = some [g / L.block] :=
    ctaGroup_self hp ((Nat.div_lt_iff_lt_mul hbl).2 hg)
  obtain ⟨d, hR, ⟨hpc, hE⟩, hl, -⟩ := mma_at hp hX hFw hx (fun _ h => by cases h) ⟨hlo, hhi⟩
  have hc := hR (take_noUb hX hx)
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site
  case pv k =>
    obtain ⟨⟨-, -, hR26, hrR, hcnt, hpha, -⟩, hn⟩ := (Mma.core_loop (by rfl)).mp hc
    rcases hE with ⟨s', hk, haT, hdi, ⟨ctas, hct, hcl, -⟩, hAd, hBd⟩ | ⟨f, hf⟩
    · simp only [Kind.tc.injEq, TcKind.mma.injEq] at hk
      obtain ⟨hbb, rfl, hacc, -⟩ := hk
      have hk8 := k.isLt
      have hpc' : pc = TmemRow.pvPc k.val := by
        simp only [Mma.Site.pc] at hpc
        simp only [TmemRow.pvPc]
        exact hpc
      have hh : cnt.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
      simp only at hpha
      subst hpha
      rw [MmaFoot.pvD_eq hdi, show MmaFoot.pvD.group = .one from rfl, hgs] at hct
      cases hct
      simp only [List.head?_cons, Option.some.injEq] at hcl
      rw [Mma.pvBW_decode hp hh k.isLt] at hBd
      refine ⟨cnt.toNat, k.val, hk8, hpc', ?_, ?_, ?_, MmaFoot.pvD_eq hdi, haT, ?_, ?_,
        (Option.some.inj hBd).symm, hcl.symm, fun j hj => ⟨?_, ?_⟩⟩
      · rw [hbb]
      · rw [← issues_eq', hn _ (by simp)]
        simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.idx, Mma.mmaIn,
          show ¬ 21 + k.val ≤ 1 by omega, show ¬ 21 + k.val ≤ 18 by omega,
          show ¬ 21 + k.val ≤ 20 by omega]
        omega
      · rw [hacc]
        simp only at hR26 hrR hcnt
        have hr32 : cnt.toNat < 2 ^ 32 := by omega
        obtain ⟨a, ha⟩ : ∃ a, cnt.toNat = a := ⟨_, rfl⟩
        rw [ha] at hcnt hr32 ⊢
        rw [hcnt]
        unfold Mma.pvAcc
        by_cases h2 : k.val < 2
        · simp only [h2, ↓reduceIte]
          rw [scmpi_ne_b_W hr32 (by norm_num) (by norm_num)]
          by_cases ha0 : a = 0
          · have e0 : Word.scmpi .ne .b (Word.i32 0) 0 = false := by decide
            simp [ha0, Word.sel, e0]
            omega
          · have e1 : Word.scmpi .ne .b (Word.i32 1) 0 = true := by decide
            simp [ha0, Word.sel, e1]
            omega
        · simp only [h2, ↓reduceIte]
          simp
          omega
      · rw [Mma.pvAW_decode hp k.isLt] at hAd
        exact (Option.some.inj hAd).symm
      · intro j
        have hP := lane4_okPolls hp hX hFw hw i (loc L g (.soReady j))
        rw [hn _ (by simp), Mma.cnt_so hp] at hP
        simp only [loc] at hP
        rw [hP]
        simp only [Mma.Site.idx]
        unfold Mma.useAt Mma.ind V5.ringUses
        split_ifs <;> omega
      · have hP := lane4_okPolls hp hX hFw hw i (loc L g (.dequantReady j))
        rw [hn _ (by simp), Mma.cnt_ready hp] at hP
        simp only [loc] at hP
        rw [hP]
        unfold Mma.useAt Mma.ind
        have hk1 : 1 ≤ (Mma.Site.pv k).idx := by simp only [Mma.Site.idx]; omega
        simp only [hj, true_and, hk1, ↓reduceIte]
      · have hC := lane4_commits hp hX hFw hw i (loc L g (.svDone j))
        rw [hn _ (by simp), Mma.cnt_sv hp] at hC
        simp only [loc] at hC
        rw [flow_commitsTo, hC]
    · cases hf
  case qk k =>
    rcases hE with ⟨s', hk, -⟩ | ⟨f, hf⟩
    · simp only [Kind.tc.injEq, TcKind.mma.injEq] at hk
      have h4 : Mma.qkCol = 400 := rfl
      omega
    · cases hf
  case leave i => exact absurd rfl (hl i)
  all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv] at hE

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The MMA lane's commits to `qkDone` and `svDone`: at most the CTA's uses of the slot

A commit to `svDone s` of CTA `c` is the PV commit of a block `r` below the CTA's block count
(`blocksOf`, the lane's loaded words) with `r % 2 = s`, after `r / 2` earlier commits to the slot
(`commit_block`). So a lane makes at most `V5.ringUses 2 s (blocksOf P L c)` of them over its whole
trace (`mma_svCommits_le`): the last one would otherwise be a commit with that many before it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **A QK commit and a PV commit are of a block below the CTA's block count**: the commit of
block `r` to `qkDone s` (to `svDone s`) has `s = slot2 r`, and before it the lane made `r / 2`
commits to that slot of `qkDone` (`V5.ringUses 2 b r` to each slot `b` of `svDone`). -/
private theorem commit_block {i pc : Nat} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) :
    (∀ c s, sp.mbar = mbarLoc L c (.qkDone s) → c = y / L.block ∧ ∃ r, r < blocksOf P L c ∧
      s = slot2 r ∧ ((X.tr y).take i).countP
        (V5.Domain.commitsTo (mbarLoc L c (.qkDone s))) = r / 2 ∧
        ((X.tr y).take i).countP (Proof.Mma.cls .mma) = 24 * r + 16) ∧
    (∀ c s, sp.mbar = mbarLoc L c (.svDone s) → c = y / L.block ∧ ∃ r, r < blocksOf P L c ∧
      s = slot2 r ∧ (∀ b : Fin 2, ((X.tr y).take i).countP
        (V5.Domain.commitsTo (mbarLoc L c (.svDone b))) = V5.ringUses 2 b.val r) ∧
        ((X.tr y).take i).countP (Proof.Mma.cls .mma) = 24 * r + 24) := by
  have h := commit_pcs hX he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have hub : ∀ f, (⟨pc, .tc (.commit sp)⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  obtain ⟨d, hR, hE, hl, hw, hrd⟩ :=
    RoleView.mma_at_rounds hp hX hFw he hub ⟨by simp only; omega, by simp only; omega⟩
  have hR := hR (take_noUb hX he)
  rcases Mma.ev_commit hl hE with ⟨hs, hm'⟩ | ⟨hs, hm'⟩ | ⟨hs, hm'⟩
  · refine ⟨fun c s hm => ?_, fun c s hm => ?_⟩ <;>
      cases (Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.qUt_loc hp)))).2
  · obtain ⟨⟨-, -, -, hrR, -, hpha, -⟩, hn⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hR
    rw [hpha] at hm'
    have hrd := hrd (fun h => by rw [h] at hs; cases hs) (fun h => by rw [h] at hs; cases hs)
    refine ⟨fun c s hm => ?_, fun c s hm => ?_⟩
    · obtain ⟨rfl, hf⟩ :=
        Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.qk_loc hp (slot2 d.cnt.toNat))))
      cases MbarFam.qkDone.inj hf
      have hC := lane4_commits hp hX hFw hw i (loc L y (.qkDone (slot2 d.cnt.toNat)))
      rw [hn _ (by simp), Mma.cnt_qk hp] at hC
      simp only [loc] at hC
      refine ⟨rfl, d.cnt.toNat, by omega, rfl, ?_, ?_⟩
      · rw [flow_commitsTo, hC, hs]
        simp [Mma.useAt, Mma.Site.idx, Mma.ind, slot2, V5.ringUses]
        omega
      · rw [hn _ (by simp), hs]
        simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.mmaIn, Mma.Site.idx]
    · cases (Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.qk_loc hp (slot2 d.cnt.toNat))))).2
  · obtain ⟨⟨-, -, -, hrR, -, hpha, -⟩, hn⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hR
    rw [hpha] at hm'
    have hrd := hrd (fun h => by rw [h] at hs; cases hs) (fun h => by rw [h] at hs; cases hs)
    refine ⟨fun c s hm => ?_, fun c s hm => ?_⟩
    · cases (Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.sv_loc hp (slot2 d.cnt.toNat))))).2
    · obtain ⟨rfl, hf⟩ :=
        Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.sv_loc hp (slot2 d.cnt.toNat))))
      cases MbarFam.svDone.inj hf
      refine ⟨rfl, d.cnt.toNat, by omega, rfl, fun b => ?_, ?_⟩
      · have hC := lane4_commits hp hX hFw hw i (loc L y (.svDone b))
        rw [hn _ (by simp), Mma.cnt_sv hp] at hC
        simp only [loc] at hC
        rw [flow_commitsTo, hC]
      · rw [hn _ (by simp), hs]
        simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.mmaIn, Mma.Site.idx]

/-- **A PV commit to `svDone s` of CTA `c` is the commit of a block `r` below the CTA's block
count**: `s` is the block's slot, and before the commit the lane made `V5.ringUses 2 b r` commits to
each slot `b`. -/
theorem mma_svBlock {i pc c : Nat} {s : Fin 2} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) (hm : sp.mbar = mbarLoc L c (.svDone s)) :
    c = y / L.block ∧ ∃ r, r < blocksOf P L c ∧ s = slot2 r ∧ ∀ b : Fin 2,
      ((X.tr y).take i).countP (V5.Domain.commitsTo (mbarLoc L c (.svDone b))) =
        V5.ringUses 2 b.val r := by
  obtain ⟨hc, r, hr, hs, hall, -⟩ := (commit_block hp hX hFw he).2 c s hm
  exact ⟨hc, r, hr, hs, hall⟩

/-- **A QK commit to `qkDone s` of CTA `c` is the commit of a block `r` below the CTA's block
count**: `s` is the block's slot, and before the commit the lane made `r / 2` commits to it. -/
theorem mma_qkBlock {i pc c : Nat} {s : Fin 2} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) (hm : sp.mbar = mbarLoc L c (.qkDone s)) :
    c = y / L.block ∧ ∃ r, r < blocksOf P L c ∧ s = slot2 r ∧
      ((X.tr y).take i).countP (V5.Domain.commitsTo (mbarLoc L c (.qkDone s))) = r / 2 := by
  obtain ⟨hc, r, hr, hs, hall, -⟩ := (commit_block hp hX hFw he).1 c s hm
  exact ⟨hc, r, hr, hs, hall⟩

/-- **The MMA lane's commits to `svDone s` of CTA `c` are at most the CTA's uses of the slot.** -/
theorem mma_svCommits_le (c : Nat) (s : Fin 2) :
    (X.tr y).countP (V5.Domain.commitsTo (mbarLoc L c (.svDone s))) ≤
      V5.ringUses 2 s.val (blocksOf P L c) := by
  by_contra hlt
  obtain ⟨e, he, hpe, hcnt⟩ := nthEv_spec (X := X) (g := y) (Nat.lt_of_not_le hlt)
  obtain ⟨sp, hks, hsm⟩ := MbarRing.Notify.commit_of_commitsTo hpe
  obtain ⟨pce, kd⟩ := e
  simp only at hks
  subst hks
  obtain ⟨-, r, hr, hs, hall⟩ := mma_svBlock hp hX hFw he hsm
  have h1 := hall s
  rw [hcnt] at h1
  subst hs
  simp only [slot2, V5.ringUses] at h1
  omega

/-- **A PV commit of a block before the last has a later commit in its lane**, once the lane
exited: the commits to the other slot, which the block `r + 1` makes, are `V5.ringUses 2 b R` at the
exit and `V5.ringUses 2 b r` before the commit. -/
theorem mma_svNext {i pc c x pcx r : Nat} {s : Fin 2} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) (hc : c = y / L.block)
    (hx : X.get (y, x) = some ⟨pcx, .exit⟩) (hr : r + 1 < blocksOf P L c) (hs : s = slot2 r)
    (hall : ∀ b : Fin 2, ((X.tr y).take i).countP
      (V5.Domain.commitsTo (mbarLoc L c (.svDone b))) = V5.ringUses 2 b.val r)
    (hsm : sp.mbar = mbarLoc L c (.svDone s)) :
    ∃ j pc' sp', i < j ∧ X.get (y, j) = some ⟨pc', .tc (.commit sp')⟩ := by
  have hw := mma_commit_warp hp hX hFw he
  have hpc := commit_pcs hX he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
  have hex := mma_exit_full hp hX hFw he (fun _ h => by cases h)
    ⟨by simp only; omega, by simp only; omega⟩ hx
    (.commit (loc L y (.svDone (slot2 (r + 1))))) (by simp)
  have hn := lane4_commits hp hX hFw hw x (loc L y (.svDone (slot2 (r + 1))))
  rw [hex] at hn
  subst hc
  have hb : ∀ b : Fin 2, Mma.cntAt (Mma.objs L y) 31 (blocksOf P L (y / L.block)) 0 true
      (.commit (loc L y (.svDone b))) = V5.ringUses 2 b.val (blocksOf P L (y / L.block)) := by
    intro b
    fin_cases b <;> simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.obj_qUt hp, Mma.obj_qk hp,
      Mma.obj_sv hp, Mma.mloc_eq_iff, Mma.ind]
  rw [hb] at hn
  have hlt : V5.ringUses 2 (slot2 (r + 1)).val r < (X.tr y).countP
      (V5.Domain.commitsTo (mbarLoc L (y / L.block) (.svDone (slot2 (r + 1))))) := by
    have h1 := (List.take_sublist x (X.tr y)).countP_le
      (p := V5.Domain.commitsTo (mbarLoc L (y / L.block) (.svDone (slot2 (r + 1)))))
    simp only [loc] at hn
    rw [flow_commitsTo] at h1 ⊢
    simp only [slot2, V5.ringUses] at hn h1 ⊢
    omega
  obtain ⟨e, hj, hpe, hcnt⟩ := nthEv_spec hlt
  obtain ⟨sp', hk, hmb⟩ := MbarRing.Notify.commit_of_commitsTo hpe
  obtain ⟨pce, kd⟩ := e
  simp only at hk
  subst hk
  refine ⟨_, pce, sp', ?_, hj⟩
  have h2 := hall (slot2 (r + 1))
  by_contra hle
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with h3 | h3
  · have e1 := V5.Core.countP_take_succ hj hpe
    have e2 := V5.Core.countP_take_mono
      (V5.Domain.commitsTo (mbarLoc L (y / L.block)
      (.svDone (slot2 (r + 1))))) (X.tr y) (show _ + 1 ≤ i from h3)
    omega
  · rw [h3, he] at hj
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.commit.injEq] at hj
    obtain ⟨-, rfl⟩ := hj
    have := (Mma.mloc_fam (hsm.symm.trans hmb)).2
    have h5 : s = slot2 (r + 1) := MbarFam.svDone.inj this
    rw [hs] at h5
    simp only [slot2, Fin.mk.injEq] at h5
    omega

omit hp hX hFw in
private theorem mmaIn_qk {k : Nat} (h : k < 16) : Mma.mmaIn (2 + k) = k := by
  unfold Mma.mmaIn; split_ifs <;> omega

omit hp hX hFw in
private theorem mmaIn_pv {k : Nat} (h : k < 8) : Mma.mmaIn (21 + k) = 16 + k := by
  unfold Mma.mmaIn; split_ifs <;> omega

/-- **An MMA of the lane is the `24 r + k`-th MMA**: a QK MMA (D at 400) with `k < 16`, or a PV MMA
(D at `128 (k % 2)`) which is the `16 + k`-th of its block. -/
private theorem mma_nth_site {x pcx b : Nat} {sx : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (hx : X.get (y, x) = some ⟨pcx, .tc (.mma b sx acc mask)⟩)
    (hat : MbarRow.MmaAt L y pcx) :
    ∃ r k, (k < 16 ∧ b = 400 ∧ ((X.tr y).take x).countP (Proof.Mma.cls .mma) = 24 * r + k) ∨
      (k < 8 ∧ b = 128 * (k % 2) ∧
        ((X.tr y).take x).countP (Proof.Mma.cls .mma) = 24 * r + 16 + k) := by
  obtain ⟨hw, hlo, hhi⟩ := hat
  have hub : ∀ f, (⟨pcx, .tc (.mma b sx acc mask)⟩ : Event).kind ≠ .ub f :=
    fun _ h => by cases h
  obtain ⟨d, hR, ⟨-, hE⟩, hl, -⟩ := mma_at hp hX hFw hx hub ⟨hlo, hhi⟩
  have hc := hR (take_noUb hX hx)
  cases hs : d.site with
  | qk k =>
    obtain ⟨-, hn⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    refine ⟨d.cnt.toNat, k.val, .inl ⟨k.isLt, ?_, ?_⟩⟩
    · simp only [Mma.EvK, hs] at hE
      rcases hE with ⟨s', h1, -⟩ | ⟨f, hf⟩
      · simp only [Kind.tc.injEq, TcKind.mma.injEq] at h1
        exact h1.1
      · cases hf
    · rw [hn _ (by simp), hs]
      simp only [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.idx, mmaIn_qk k.isLt]
      simp
  | pv k =>
    obtain ⟨-, hn⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    refine ⟨d.cnt.toNat, k.val, .inr ⟨k.isLt, ?_, ?_⟩⟩
    · simp only [Mma.EvK, hs] at hE
      rcases hE with ⟨s', h1, -⟩ | ⟨f, hf⟩
      · simp only [Kind.tc.injEq, TcKind.mma.injEq] at h1
        exact h1.1
      · cases hf
    · rw [hn _ (by simp), hs]
      simp only [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.idx, mmaIn_pv k.isLt]
      simp
      omega
  | leave s' => exact absurd hs (hl s')
  | _ =>
    exfalso
    simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, hs] at hE

omit hp hX hFw in
/-- The MMA with `n` earlier ones, when the lane made more than `n` before `i`. -/
private theorem mma_nth {i n : Nat} (hw : warp L y = 4)
    (h : n + 1 ≤ ((X.tr y).take i).countP (Proof.Mma.cls .mma)) :
    ∃ x < i, ∃ pcx b sx acc mask, X.get (y, x) = some ⟨pcx, .tc (.mma b sx acc mask)⟩ ∧
      MbarRow.MmaAt L y pcx ∧ ((X.tr y).take x).countP (Proof.Mma.cls .mma) = n := by
  obtain ⟨x, e, hx, hg, hp, hc⟩ := exists_nthEv h
  obtain ⟨pcx, kd⟩ := e
  have hr : Mma.inRole ⟨pcx, kd⟩ = true ∧ Mma.kindOf ⟨pcx, kd⟩ = some .mma := by
    simpa [Mma.cls] using hp
  obtain ⟨hin, hk⟩ := hr
  simp only [Mma.inRole, decide_eq_true_eq] at hin
  obtain ⟨b, sx, acc, mask, rfl⟩ : ∃ b sx acc mask, kd = .tc (.mma b sx acc mask) := by
    unfold Mma.kindOf at hk
    split at hk <;> first | (simp at hk; done) | exact ⟨_, _, _, _, by assumption⟩
  exact ⟨x, hx, pcx, b, sx, acc, mask, hg, ⟨hw, by omega, by omega⟩, hc⟩

/-- **A QK commit follows a QK MMA, and a PV MMA of each parity if past the first block**: the
commit of block `r` to `qkDone s` is after the block's first QK MMA and, for `r ≥ 1`, after both
first PV MMAs of block `r - 1` (the lane's `24 r + 16` MMAs). -/
theorem mma_qkMmas {i pc c : Nat} {s : Fin 2} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) (hm : sp.mbar = mbarLoc L c (.qkDone s)) :
    ∃ r, s = slot2 r ∧ ((X.tr y).take i).countP
        (V5.Domain.commitsTo (mbarLoc L c (.qkDone s))) = r / 2 ∧
      (∃ x < i, ∃ pcx sx acc mask, X.get (y, x) = some ⟨pcx, .tc (.mma 400 sx acc mask)⟩ ∧
        MbarRow.MmaAt L y pcx) ∧
      (1 ≤ r → ∀ kk < 2, ∃ x < i, ∃ pcx sx acc mask,
        X.get (y, x) = some ⟨pcx, .tc (.mma (128 * kk) sx acc mask)⟩ ∧ MbarRow.MmaAt L y pcx) := by
  have hw := mma_commit_warp hp hX hFw he
  obtain ⟨-, r, -, hs, hall, hn⟩ := (commit_block hp hX hFw he).1 c s hm
  refine ⟨r, hs, hall, ?_, fun hr kk hkk => ?_⟩
  · obtain ⟨x, hxi, pcx, b, sx, acc, mask, hx, hat, hc⟩ := mma_nth (X := X) hw
      (i := i) (n := 24 * r) (by omega)
    obtain ⟨r', k, ⟨hk, hb, hc'⟩ | ⟨hk, hb, hc'⟩⟩ := mma_nth_site hp hX hFw hx hat
    · subst hb
      exact ⟨x, hxi, pcx, sx, acc, mask, hx, hat⟩
    · omega
  · obtain ⟨x, hxi, pcx, b, sx, acc, mask, hx, hat, hc⟩ := mma_nth (X := X) hw
      (i := i) (n := 24 * (r - 1) + 16 + kk) (by omega)
    obtain ⟨r', k, ⟨hk, hb, hc'⟩ | ⟨hk, hb, hc'⟩⟩ := mma_nth_site hp hX hFw hx hat
    · omega
    · have hk' : k = kk := by omega
      subst hk'
      refine ⟨x, hxi, pcx, sx, acc, mask, ?_, hat⟩
      rw [hx, hb, Nat.mod_eq_of_lt hkk]

/-- **A PV commit follows both first PV MMAs of its block** (the lane's `24 r + 24` MMAs). -/
theorem mma_svMmas {i pc c : Nat} {s : Fin 2} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) (hm : sp.mbar = mbarLoc L c (.svDone s)) :
    ∀ kk < 2, ∃ x < i, ∃ pcx sx acc mask,
      X.get (y, x) = some ⟨pcx, .tc (.mma (128 * kk) sx acc mask)⟩ ∧ MbarRow.MmaAt L y pcx := by
  intro kk hkk
  have hw := mma_commit_warp hp hX hFw he
  obtain ⟨-, r, -, -, -, hn⟩ := (commit_block hp hX hFw he).2 c s hm
  obtain ⟨x, hxi, pcx, b, sx, acc, mask, hx, hat, hc⟩ := mma_nth (X := X) hw
    (i := i) (n := 24 * r + 16 + kk) (by omega)
  obtain ⟨r', k, ⟨hk, hb, hc'⟩ | ⟨hk, hb, hc'⟩⟩ := mma_nth_site hp hX hFw hx hat
  · omega
  · have hk' : k = kk := by omega
    subst hk'
    refine ⟨x, hxi, pcx, sx, acc, mask, ?_, hat⟩
    rw [hx, hb, Nat.mod_eq_of_lt hkk]

omit hp hX hFw in
private theorem cls_mma_sv (e : Event) : Mma.cls .mma e = isMmaIssue e := by
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | wait q p ok a sc => cases ok <;> simp [Mma.cls, Mma.inRole, Mma.kindOf, isMmaIssue]
  | tc t => cases t <;> simp [Mma.cls, Mma.inRole, Mma.kindOf, isMmaIssue]
  | _ => simp [Mma.cls, Mma.inRole, Mma.kindOf, isMmaIssue]

omit hp hX hFw in
private theorem issues_eq_sv (xs : List Event) : xs.countP (Mma.cls .mma) = mmaIssues xs :=
  List.countP_congr fun e _ => by rw [cls_mma_sv]

/-- **A QK commit of block `r`**: a commit to `qkDone s` of CTA `c` is the commit of a block `r`
below the CTA's block count with slot `s`, after `r / 2` commits to the slot and `24 r + 16` MMA
issues; the lane's QK MMA `15` of the block, the `24 r + 15`-th issue, is before it. -/
theorem mma_qkCommit {i pc c : Nat} {s : Fin 2} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) (hm : sp.mbar = mbarLoc L c (.qkDone s)) :
    c = y / L.block ∧ ∃ r, r < blocksOf P L c ∧ s = slot2 r ∧
      ((X.tr y).take i).countP (V5.Domain.commitsTo (mbarLoc L c (.qkDone s))) = r / 2 ∧
      mmaIssues ((X.tr y).take i) = 24 * r + 16 ∧
      ∃ x < i, ∃ pcx sx acc mask, X.get (y, x) = some ⟨pcx, .tc (.mma 400 sx acc mask)⟩ ∧
        MbarRow.MmaAt L y pcx ∧ mmaIssues ((X.tr y).take x) = 24 * r + 15 := by
  obtain ⟨hc, r, hr, hs, hall, hn⟩ := (commit_block hp hX hFw he).1 c s hm
  have hw := mma_commit_warp hp hX hFw he
  rw [issues_eq_sv] at hn
  obtain ⟨x, hxi, pcx, b, sx, acc, mask, hx, hat, hcx⟩ := mma_nth (X := X) hw
    (i := i) (n := 24 * r + 15) (by rw [issues_eq_sv]; omega)
  rw [issues_eq_sv] at hcx
  obtain ⟨r', k, ⟨hk, hb, hc'⟩ | ⟨hk, hb, hc'⟩⟩ := mma_nth_site hp hX hFw hx hat
  · rw [issues_eq_sv] at hc'
    subst hb
    exact ⟨hc, r, hr, hs, hall, hn, x, hxi, pcx, sx, acc, mask, hx, hat, hcx⟩
  · rw [issues_eq_sv] at hc'
    omega

/-- **A PV commit of block `r`**: a commit to `svDone s` of CTA `c` is the commit of a block `r`
below the CTA's block count with slot `s`, after `V5.ringUses 2 b r` commits to each slot `b` and
`24 r + 24` MMA issues. -/
theorem mma_svCommit {i pc c : Nat} {s : Fin 2} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) (hm : sp.mbar = mbarLoc L c (.svDone s)) :
    c = y / L.block ∧ ∃ r, r < blocksOf P L c ∧ s = slot2 r ∧ (∀ b : Fin 2,
      ((X.tr y).take i).countP (V5.Domain.commitsTo (mbarLoc L c (.svDone b))) =
        V5.ringUses 2 b.val r) ∧ mmaIssues ((X.tr y).take i) = 24 * r + 24 := by
  obtain ⟨hc, r, hr, hs, hall, hn⟩ := (commit_block hp hX hFw he).2 c s hm
  rw [issues_eq_sv] at hn
  exact ⟨hc, r, hr, hs, hall, hn⟩

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The last `svDone` commit follows every MMA and copy of the MMA lane

-- domain: consistent

A copy of the query (sites `qCopy k`, the prologue) comes before every commit to `svDone`; a QK
or PV MMA of block `r` (sites `qk k`, `pv k`) has the commits of the blocks before `r` to
`svDone`, `V5.ringUses 2 s r` on slot `s` (`Mma.cnt_sv`), and `r` is below the CTA's block count
`R` (`LoopOk`, `mma_rounds`). So on the slot of the last block, `(R - 1) % 2`, an MMA or copy has
at most `(R - 1) / 2` earlier commits (`mma_asyncSv`): the commit of the last block, the
`(R - 1) / 2`-th of its slot, comes after it in the lane's program order. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

/-- The slot of the last block holds at most `(R - 1) / 2` uses among the first `r < R` blocks. -/
private theorem ru_last {r R : Nat} (h : r < R) :
    V5.ringUses 2 (slot2 (R - 1)).val r ≤ (R - 1) / 2 := by
  simp only [slot2, V5.ringUses]
  omega

/-- **An MMA or copy of the MMA warp has at most `(R - 1) / 2` earlier commits to `svDone` of the
last block's slot**, `R` the CTA's block count. -/
theorem mma_asyncSv (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i pc : Nat} {k : TcKind}
    (he : X.get (y, i) = some ⟨pc, .tc k⟩) (hat : MbarRow.MmaAt L y pc) (h1853 : 1853 < pc)
    (hk : (∃ b s acc mask, k = .mma b s acc mask) ∨ ∃ s, k = .cp s) :
    ((X.tr y).take i).countP (V5.Domain.commitsTo (mbarLoc L (y / L.block)
      (.svDone (slot2 (blocksOf P L (y / L.block) - 1))))) ≤
      (blocksOf P L (y / L.block) - 1) / 2 := by
  obtain ⟨-, hlo, hhi⟩ := hat
  have hub : ∀ f, (⟨pc, .tc k⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  obtain ⟨d, hR, ⟨-, hE⟩, hl, hw, hrd⟩ :=
    RoleView.mma_at_rounds hp hX hFw he hub ⟨h1853, hhi⟩
  have hR := hR (take_noUb hX he)
  set s := slot2 (blocksOf P L (y / L.block) - 1) with hsd
  have hC := lane4_commits hp hX hFw hw i (loc L y (.svDone s))
  simp only [loc] at hC
  rw [flow_commitsTo, hC]
  have hloop : ∀ j, d.site.inLoop = true → d.site.idx = j →
      ((X.tr y).take i).countP (Mma.cls (.commit (loc L y (.svDone s)))) ≤
        (blocksOf P L (y / L.block) - 1) / 2 := fun j hs _ => by
    obtain ⟨⟨-, -, -, hrR, -⟩, hn⟩ := (Mma.core_loop hs).mp hR
    have hrd := hrd (fun h => by rw [h] at hs; cases hs) (fun h => by rw [h] at hs; cases hs)
    rw [hn _ (by simp), Mma.cnt_sv hp]
    rw [hrd] at hrR
    exact ru_last hrR
  cases hst : d.site with
  | qk j => exact hloop _ (by rw [hst]; rfl) rfl
  | pv j => exact hloop _ (by rw [hst]; rfl) rfl
  | qCopy j =>
    have hn := (Mma.core_pro (by rw [hst]; exact ⟨rfl, by simp, by simp⟩)).mp hR
    rw [hn _ (by simp)]
    simp [hst, Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.useAt, V5.ringUses, Mma.obj_qUt hp,
      Mma.mloc_eq_iff, Mma.ind]
  | leave j => exact absurd hst (hl j)
  | _ =>
    exfalso
    rcases hk with ⟨b, s', acc, mask, rfl⟩ | ⟨s', rfl⟩ <;>
      simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, hst] at hE

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end
end
end
end
end
end
end
end

section
-- domain: consistent
public section

/-! # The use of a dequantized tile an MMA reads

-- domain: consistent

A QK MMA reads the K tile and a PV MMA the V tile of block `r` in the dequantized tile
`r % 2` (`mmaFoot_pv`). At the MMA the lane has polled `dequantReady (r % 2)` for the uses among
blocks `0 … r` and committed `svDone (r % 2)` for those among blocks `0 … r - 1`
(`Mma.cnt_ready`, `Mma.cnt_sv`): `u + 1` and `u` for `u = V5.ringUses 2 (r % 2) r`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MmaFoot MbarRow RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The issuing CTA's group of one is the CTA alone. -/
private theorem group_self' (hp : Pre P L m) {g : Nat} (hg : g < L.threads) :
    L.ctaGroup (g / L.block) .one = some [g / L.block] := by
  have hb : 0 < L.block := by rw [hp.block]; decide
  exact ctaGroup_self hp ((Nat.div_lt_iff_lt_mul hb).2 hg)

/-- **The use of a dequantized tile an MMA reads**: a QK or PV MMA of the MMA warp whose operand
byte `l` is in the tile `h0` of its CTA follows `u + 1` successful polls of `dequantReady h0` and
`u` commits to `svDone h0`. -/
theorem mma_dqUse (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc b : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (he : X.get (g, k) = some ⟨pc, .tc (.mma b s acc mask)⟩)
    (hat : MbarRow.MmaAt L g pc) {isB : Bool} {idx : Nat} {l : Loc} {h0 : Fin 2}
    (hF : X.MmaFootprint (g, k) isB idx l) (hl0 : MemRow.LocIn L (g / L.block) (.dequant h0) l) :
    1853 < pc ∧ ∃ u, okPolls (mbarLoc L (g / L.block) (.dequantReady h0)) ((X.tr g).take k) =
        u + 1 ∧
      ((X.tr g).take k).countP
        (V5.Domain.commitsTo (mbarLoc L (g / L.block) (.svDone h0))) = u := by
  have hg : g < L.threads := V5.Frame.lt_of_get hX he
  obtain ⟨hw, hlo, hhi⟩ := hat
  have hgs := group_self' hp hg
  have hB128 := Mma.base_128 hp 0 rfl
  simp only [Nat.add_zero] at hB128
  have hub : ∀ f, (⟨pc, .tc (.mma b s acc mask)⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  rcases hF with ⟨dc, s', acc', mask', ⟨pc', hget⟩, hl⟩ | ⟨c', j, cta, ⟨pc', hget⟩, -, hcj, -, hl⟩
  swap
  · rw [hget] at he
    cases he
  rw [hget] at he
  cases he
  obtain ⟨d, hR, ⟨hpc, hE⟩, hlv, -⟩ := mma_at hp hX hFw hget hub ⟨hlo, hhi⟩
  have hc := hR (take_noUb hX hget)
  have hcount : ∀ r k', 1 ≤ k' → 1853 < pc → (∀ c, c ≠ .ub →
      ((X.tr g).take k).countP (Mma.cls c) = Mma.cntAt (Mma.objs L g) 31 r k' false c) →
      h0.val = r % 2 →
      1853 < pc ∧ ∃ u,
        okPolls (mbarLoc L (g / L.block) (.dequantReady h0)) ((X.tr g).take k) = u + 1 ∧
        ((X.tr g).take k).countP (V5.Domain.commitsTo
          (mbarLoc L (g / L.block) (.svDone h0))) = u := by
    intro r k' hk1 hpc' hn hh
    refine ⟨hpc', V5.ringUses 2 h0.val r, ?_, ?_⟩
    · have hP := lane4_okPolls hp hX hFw hw k (loc L g (.dequantReady h0))
      rw [hn _ (by simp), Mma.cnt_ready hp] at hP
      simp only [loc] at hP
      rw [hP]
      unfold Mma.useAt Mma.ind
      simp only [hh, and_self, hk1, ↓reduceIte]
    · have hC := lane4_commits hp hX hFw hw k (loc L g (.svDone h0))
      rw [hn _ (by simp), Mma.cnt_sv hp] at hC
      simp only [loc] at hC
      rw [flow_commitsTo, hC]
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨-, -, hlo0, hhi0⟩ := id hl0
  have h0lt := h0.isLt
  simp only [Region.lo, Region.size] at hlo0 hhi0
  cases site
  case qk i =>
    obtain ⟨⟨-, -, -, -, -, hpha, -⟩, hn⟩ := (Mma.core_loop (by rfl)).mp hc
    have hh : cnt.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    dsimp only at hpha
    subst hpha
    rcases hE with ⟨s'', hk, haT, hdi, ⟨ctas, hct, hcl, -⟩, -, hBd⟩ | ⟨f, hf⟩
    · cases hk
      have hD := qkD_eq hdi
      rw [hD, show qkD.group = .one from rfl, hgs] at hct
      cases hct
      cases isB
      · simp [tmemA_none haT] at hl
      · rw [Mma.qkBW_decode hp hh i.isLt] at hBd
        obtain ⟨h1, h2, h3, h4⟩ := key_foot hD
          (Mma.base_128 hp (65536 * (cnt.toNat % 2)) (by omega)) i.isLt
          (Option.some.inj hBd).symm hl
        exact hcount cnt.toNat _ (by simp only [Mma.Site.idx]; omega)
          (by simp only [Mma.Site.pc] at hpc; split_ifs at hpc <;> omega) hn (by omega)
    · cases hf
  case pv i =>
    obtain ⟨⟨-, -, -, -, -, hpha, -⟩, hn⟩ := (Mma.core_loop (by rfl)).mp hc
    have hh : cnt.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    dsimp only at hpha
    subst hpha
    rcases hE with ⟨s'', hk, haT, hdi, ⟨ctas, hct, hcl, hch⟩, hAd, hBd⟩ | ⟨f, hf⟩
    · cases hk
      have hD := pvD_eq hdi
      rw [hD, show pvD.group = .one from rfl, hgs] at hct
      cases hct
      cases isB
      · rw [Mma.pvAW_decode hp i.isLt] at hAd
        obtain ⟨h1, h2, h3, h4⟩ := prob_foot hD i.isLt (Option.some.inj hAd).symm haT hl
        omega
      · rw [Mma.pvBW_decode hp hh i.isLt] at hBd
        obtain ⟨h1, h2, h3, h4⟩ := value_foot hD
          (Mma.base_128 hp (65536 * (cnt.toNat % 2)) (by omega)) i.isLt
          (Option.some.inj hBd).symm hl
        exact hcount cnt.toNat _ (by simp only [Mma.Site.idx]; omega)
          (by simp only [Mma.Site.pc] at hpc; split_ifs at hpc <;> omega) hn (by omega)
    · cases hf
  case leave i => exact absurd rfl (hlv i)
  all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv] at hE

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # One MMA lane per CTA

`mmaOne`: two lanes of one CTA with events at MMA pcs after the election are lanes of warp 4
that each won the election at pc 1853 with the full mask (`mma_won`, `Common/MmaWon.lean`), so
they have one lane index (`elect_winner`) and are one lane. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **`MmaOne`**: one MMA lane per CTA. -/
theorem mmaOne (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MmaOne L X := by
  intro g g' k k' e e' he he' hu hu' hon hon' hc
  obtain ⟨⟨hw, -, hr⟩, hlo⟩ := hon
  obtain ⟨⟨hw', -, hr'⟩, hlo'⟩ := hon'
  obtain ⟨j, -, inst, hj⟩ := mma_won hp hX hFw he hu ⟨hlo, hr⟩
  obtain ⟨j', -, inst', hj'⟩ := mma_won hp hX hFw he' hu' ⟨hlo', hr'⟩
  have hb := hp.block
  have hx := tidOf_x_eq hp g
  have hx' := tidOf_x_eq hp g'
  simp only [MbarRow.warp] at hw hw'
  have hs : SameWarp L g g' :=
    ⟨⟨V5.Frame.lt_of_get hX he, V5.Frame.lt_of_get hX he', hc⟩, by rw [hb]; omega⟩
  exact sameWarp_eq_of_lane_eq hs (elect_winner hX (e := (g, j)) (f := (g', j')) hj hj' hs)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
section

-- domain: consistent
public section

/-! # The QK MMAs of a block read the block's whole dequantized tile

A block `r` of the MMA lane has 24 MMAs, the sixteen QK MMAs `qk k` (the `24 r + k`-th MMA of the
lane) and the eight PV MMAs; the QK MMA `k` has B descriptor `keyDesc (base + 65536 (r % 2)) k`
(`Mma.qkBW_decode`) and the sixteen read every byte of the tile (`MmaFoot.key_cover`). A PV commit
to `svDone` of block `r_b` follows all 24 MMAs of every block `r ≤ r_b`. So (`mma_qkCover`) a byte
of the dequantized tile `r % 2` of the lane's CTA is read, before the commit, by a QK MMA of use
`V5.ringUses 2 (r % 2) r` of the tile, after `use + 1` successful polls of `dequantReady` and
`use` commits to `svDone`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow MmaFoot RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

/-- The issuing CTA's group of one is the CTA alone. -/
private theorem footprint_group_self (hp : Pre P L m) {g : Nat} (hg : g < L.threads) :
    L.ctaGroup (g / L.block) .one = some [g / L.block] := by
  have hb : 0 < L.block := by rw [hp.block]; decide
  exact ctaGroup_self hp ((Nat.div_lt_iff_lt_mul hb).2 hg)

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- A PV commit to `svDone` follows all MMAs of its block and of the blocks before: it is the
commit of block `rb = 2 · (earlier commits to its slot) + slot`, and `24 (rb + 1)` MMAs of the
lane precede it. -/
private theorem svCommit_mmas {i pc c : Nat} {s : Fin 2} {sp : TcCommit.Spec}
    (hi : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) (hm : sp.mbar = mbarLoc L c (.svDone s)) :
    ((X.tr y).take i).countP (Mma.cls .mma) =
      24 * (2 * ((X.tr y).take i).countP (V5.Domain.commitsTo (mbarLoc L c (.svDone s))) +
        s.val) + 24 := by
  have h := commit_pcs hX hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have hpc : 1850 ≤ pc ∧ pc < 2162 := by omega
  have hub : ∀ f, (⟨pc, .tc (.commit sp)⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  obtain ⟨d, hR, hev, hl, hw⟩ := mma_at hp hX hFw hi hub hpc
  have hc := hR (take_noUb hX hi)
  rcases Mma.ev_commit hl hev with ⟨hs, hm'⟩ | ⟨hs, hm'⟩ | ⟨hs, hm'⟩
  · cases (Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.qUt_loc hp)))).2
  · obtain ⟨⟨-, -, -, -, -, hpha, -⟩, -⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    rw [hpha] at hm'
    cases (Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.qk_loc hp (slot2 d.cnt.toNat))))).2
  · obtain ⟨⟨-, -, -, -, -, hpha, -⟩, hn⟩ := (Mma.core_loop (by rw [hs]; rfl)).mp hc
    rw [hpha] at hm'
    obtain ⟨hcy, hf⟩ :=
      Mma.mloc_fam (hm.symm.trans (hm'.trans (Mma.sv_loc hp (slot2 d.cnt.toNat))))
    have hC := lane4_commits hp hX hFw hw i (loc L y (.svDone (slot2 d.cnt.toNat)))
    rw [hn _ (by simp), Mma.cnt_sv hp] at hC
    simp only [loc] at hC
    obtain rfl := MbarFam.svDone.inj hf
    subst hcy
    rw [flow_commitsTo, hC, hn _ (by simp)]
    simp only [Mma.cntAt, Mma.proCnt, Mma.loopCnt, hs, Mma.Site.idx, Mma.mmaIn, slot2, V5.ringUses]
    simp
    omega

/-- **The `24 r + k`-th MMA of the lane** (`k < 16`) is the QK MMA `k` of block `r`: B descriptor
`keyDesc (base + 65536 (r % 2)) k`, with `V5.ringUses 2 (r % 2) r + 1` polls of `dequantReady` and
`V5.ringUses 2 (r % 2) r` commits to `svDone` of the tile before it. -/
private theorem qk_event {j pc bb r k : Nat} {sp : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {b : Fin 2} (hb : b.val = r % 2)
    (he : X.get (y, j) = some ⟨pc, .tc (.mma bb sp acc mask)⟩) (hat : MbarRow.MmaAt L y pc)
    (hn : ((X.tr y).take j).countP (Mma.cls .mma) = 24 * r + k) (hk : k < 16) :
    1853 < pc ∧ sp.descriptor = qkD ∧ sp.b = keyDesc (L.sharedBase + 65536 * (r % 2)) k ∧
      sp.lowCta = y / L.block ∧
      okPolls (mbarLoc L (y / L.block) (.dequantReady b)) ((X.tr y).take j) =
        V5.ringUses 2 b.val r + 1 ∧
      ((X.tr y).take j).countP (V5.Domain.commitsTo (mbarLoc L (y / L.block) (.svDone b))) =
        V5.ringUses 2 b.val r := by
  obtain ⟨hw, hlo, hhi⟩ := hat
  have hg : y < L.threads := V5.Frame.lt_of_get hX he
  have hgs := footprint_group_self hp hg
  have hub : ∀ f, (⟨pc, .tc (.mma bb sp acc mask)⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  obtain ⟨d, hR, ⟨hpc, hE⟩, hlv, -⟩ := mma_at hp hX hFw he hub ⟨hlo, hhi⟩
  have hc := hR (take_noUb hX he)
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site
  case qk i =>
    obtain ⟨⟨-, -, -, -, -, hpha, -⟩, hn'⟩ := (Mma.core_loop (by rfl)).mp hc
    have hh : cnt.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    dsimp only at hpha
    subst hpha
    have hm := hn' _ (by simp : Mma.Cnt.mma ≠ .ub)
    rw [hn] at hm
    simp only [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.idx, Mma.mmaIn] at hm
    have hi := i.isLt
    have hr : cnt.toNat = r ∧ i.val = k := by
      simp at hm
      split_ifs at hm <;> omega
    obtain ⟨hr, hik⟩ := hr
    rcases hE with ⟨s'', hk', haT, hdi, ⟨ctas, hct, hcl, -⟩, -, hBd⟩ | ⟨f, hf⟩
    · cases hk'
      have hD := qkD_eq hdi
      rw [hD, show qkD.group = .one from rfl, hgs] at hct
      cases hct
      simp only [List.head?_cons, Option.some.injEq] at hcl
      rw [Mma.qkBW_decode hp hh i.isLt, hr, hik] at hBd
      refine ⟨by simp only [Mma.Site.pc] at hpc; split_ifs at hpc <;> omega, hD,
        (Option.some.inj hBd).symm, hcl.symm, ?_, ?_⟩
      · have hP := lane4_okPolls hp hX hFw hw j (loc L y (.dequantReady b))
        rw [hn' _ (by simp), Mma.cnt_ready hp] at hP
        simp only [loc] at hP
        rw [hP, hr]
        unfold Mma.useAt Mma.ind
        simp [hb, Mma.Site.idx]
      · have hC := lane4_commits hp hX hFw hw j (loc L y (.svDone b))
        rw [hn' _ (by simp), Mma.cnt_sv hp] at hC
        simp only [loc] at hC
        rw [flow_commitsTo, hC, hr]
    · cases hf
  case leave i => exact absurd rfl (hlv i)
  case pv i =>
    obtain ⟨⟨-, -, -, -, -, hpha, -⟩, hn'⟩ := (Mma.core_loop (by rfl)).mp hc
    have hm := hn' _ (by simp : Mma.Cnt.mma ≠ .ub)
    rw [hn] at hm
    have hi := i.isLt
    have e1 : Mma.mmaIn (21 + i.val) = i.val + 16 := by unfold Mma.mmaIn; split_ifs <;> omega
    simp only [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.idx, e1] at hm
    exfalso
    simp at hm
    omega
  all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv] at hE

/-- **A byte of the dequantized tile of a block is read by a QK MMA of the block before the PV
commit**: for a commit to `svDone s0` with `n` earlier commits to it (block `2 n + s0`), a block
`r ≤ 2 n + s0` and a byte of tile `r % 2` of the lane's CTA, a QK MMA of the lane before the commit
reads the byte as a B operand, after `V5.ringUses 2 (r % 2) r + 1` successful polls of
`dequantReady` and `V5.ringUses 2 (r % 2) r` commits to `svDone` of the tile. -/
theorem mma_qkCover {i pc c r : Nat} {s0 b : Fin 2} {sp : TcCommit.Spec} {l : Loc}
    (hi : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) (hm : sp.mbar = mbarLoc L c (.svDone s0))
    (hr : r ≤ 2 * ((X.tr y).take i).countP (V5.Domain.commitsTo (mbarLoc L c (.svDone s0))) +
      s0.val) (hb : b.val = r % 2) (hl : MemRow.LocIn L (y / L.block) (.dequant b) l) :
    ∃ j < i, ∃ pc' bb idx sp' acc mask, X.get (y, j) = some ⟨pc', .tc (.mma bb sp' acc mask)⟩ ∧
      MbarRow.MmaAt L y pc' ∧ 1853 < pc' ∧ X.MmaFootprint (y, j) true idx l ∧
      okPolls (mbarLoc L (y / L.block) (.dequantReady b)) ((X.tr y).take j) =
        V5.ringUses 2 b.val r + 1 ∧
      ((X.tr y).take j).countP (V5.Domain.commitsTo (mbarLoc L (y / L.block) (.svDone b))) =
        V5.ringUses 2 b.val r := by
  obtain ⟨hsp, hcta, hlo, hhi⟩ := hl
  simp only [Region.lo, Region.size, hb] at hlo hhi
  have hB := Mma.base_128 hp (65536 * (r % 2)) (by omega)
  obtain ⟨k, hk, hall⟩ := key_cover hB (a := l.addr) hlo (by omega)
  have hmm := svCommit_mmas hp hX hFw hi hm
  obtain ⟨j, x, hj, hx, hcnt⟩ := MbarRing.Slot.exists_nth_countP (Mma.cls .mma) (c := 24 * r + k)
    (xs := (X.tr y).take i) (by omega)
  have hji : j < i := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hji.le] at hcnt
  have hget : X.get (y, j) = some x := by
    change (X.tr y)[j]? = some x
    rw [← hj, List.getElem?_take, ite_eq_left hji]
  obtain ⟨pc', kd⟩ := x
  have hin : 1850 ≤ pc' ∧ pc' < 2162 := by
    simp only [Mma.cls, Bool.and_eq_true, Mma.inRole, decide_eq_true_eq] at hx
    omega
  cases kd <;> try (simp [Mma.cls, Mma.kindOf] at hx; done)
  case wait q p ok a sc => cases ok <;> simp [Mma.cls, Mma.kindOf] at hx
  case tc t =>
    cases t <;> try (simp [Mma.cls, Mma.kindOf] at hx; done)
    case mma bb sp' acc mask =>
      obtain ⟨-, -, -, -, hw4⟩ := mma_at hp hX hFw hget (fun _ h => by cases h) hin
      have hat : MbarRow.MmaAt L y pc' := ⟨hw4, hin⟩
      obtain ⟨h1853, hD, hsb, hlow, hpol, hcm⟩ := qk_event hp hX hFw hb hget hat hcnt hk
      obtain ⟨idx, hidx⟩ := hall hD (by rw [hsb])
      refine ⟨j, hji, pc', bb, idx, sp', acc, mask, hget, hat, h1853, ?_, hpol, hcm⟩
      refine Or.inl ⟨bb, sp', acc, mask, ⟨pc', hget⟩, ?_⟩
      simp only [ite_true]
      rw [hidx, hlow, ← hcta, ← hsp]

end
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The MMA warp's asynchronous shared reads and issue checks

`memRow_mmaFoot` (`MemRow.MmaFoot`): an operand byte of an MMA or a source byte of a copy of the
MMA warp is a byte of its CTA's dequantized tile or P tile. The event is fired from an MMA state
(`mma_at`) whose row (`Mma/Ev.lean`) states the shared descriptor words; their decoding
(`Mma/Desc.lean`) and the descriptors' footprints (`Lib/MmaFoot.lean`) place the byte. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MmaFoot RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The issuing CTA's group of one is the CTA alone. -/
private theorem group_self (hp : Pre P L m) {g : Nat} (hg : g < L.threads) :
    L.ctaGroup (g / L.block) .one = some [g / L.block] := by
  have hb : 0 < L.block := by rw [hp.block]; decide
  exact ctaGroup_self hp ((Nat.div_lt_iff_lt_mul hb).2 hg)

/-- A loop state's phase word is the phase `0` or `1`. -/
private theorem loop_pha {g : Nat} {d : Mma.D} {n : Mma.Cnt → Nat}
    (hR : Mma.RefCore L g d n) (hs : d.site.inLoop = true) : ∃ h < 2, d.pha = W h := by
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [Mma.Site.inLoop] at hs <;>
    simp only [Mma.RefCore, Mma.Site.inLoop, ↓reduceIte] at hR <;>
    obtain ⟨⟨-, -, -, -, -, hpha, -, -⟩, -⟩ := hR <;>
    exact ⟨_, Nat.mod_lt _ (by decide), hpha⟩

/-- The region of a phase's tile. -/
private theorem dequant_in {g h : Nat} (hh : h < 2) {l : Loc} (hsp : l.space = .shared)
    (hc : l.cta = g / L.block) (hlo : L.sharedBase + 65536 * h ≤ l.addr)
    (hhi : l.addr < L.sharedBase + 65536 * h + 65536) :
    MemRow.LocIn L (g / L.block) (.dequant ⟨h, hh⟩) l :=
  ⟨hsp, hc, by simpa [Region.lo] using hlo,
    by simpa [Region.lo, Region.size] using hhi⟩

/-- **A copy's source bytes are in tile 0**: a `tcgen05.cp` of the MMA warp reads the query tile
(`Mma/Ev.lean`, row `qCopy`), the dequantized tile 0 of its CTA. -/
theorem mmaFoot_cp (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {c : TcCopy.Spec} (hg : g < L.threads)
    (hget : X.get (g, k) = some ⟨pc, .tc (.cp c)⟩) (hat : MbarRow.MmaAt L g pc) {isB : Bool}
    {idx : Nat} {l : Loc} (hF : X.MmaFootprint (g, k) isB idx l) :
    MemRow.LocIn L (g / L.block) (.dequant 0) l := by
  obtain ⟨-, hlo, hhi⟩ := hat
  have hgs := group_self hp hg
  have hB128 := Mma.base_128 hp 0 rfl
  simp only [Nat.add_zero] at hB128
  rcases hF with ⟨dc, s, acc, mask, ⟨pc', hm⟩, -⟩ | ⟨c', j, cta, ⟨pc', hget'⟩, -, hcj, -, hl⟩
  · rw [hget] at hm
    cases hm
  rw [hget] at hget'
  cases hget'
  obtain ⟨d, hR, ⟨-, hE⟩, hlv, -⟩ := mma_at hp hX hFw hget (fun _ h => by cases h) ⟨hlo, hhi⟩
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site
  case qCopy i =>
    rcases hE with ⟨s', hk, hsh, -, -, hct, hsrc⟩ | ⟨f, hf⟩
    · cases hk
      rw [hgs] at hct
      have hcta : cta = g / L.block := by
        rw [← (Option.some.inj hct)] at hcj
        obtain ⟨hj, h2⟩ := List.getElem?_eq_some_iff.mp hcj
        obtain rfl : j = 0 := by simp at hj; omega
        exact h2.symm
      subst hcta
      rw [Mma.cpW_decode hp i.isLt] at hsrc
      rw [hsh, ← (Option.some.inj hsrc)] at hl
      obtain ⟨h1, h2, h3, h4⟩ := copy_foot hB128 i.isLt hl
      exact dequant_in (h := 0) (by decide) h1 h2 (by simpa using h3) (by simpa using h4)
    · cases hf
  case leave i => exact absurd rfl (hlv i)
  all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE

/-- **An operand byte in the P tile is a PV MMA's A operand**: a byte an MMA or copy of the MMA
warp reads lies in a dequantized tile, or in the P tile and then the event is an MMA with D below
column 256 (the PV MMA; the QK MMAs write D at column 400) and the byte is of operand A. -/
theorem mmaFoot_pv (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hat : MbarRow.MmaAt L g e.pc) {isB : Bool} {idx : Nat} {l : Loc}
    (hF : X.MmaFootprint (g, k) isB idx l) :
    (∃ b, MemRow.LocIn L (g / L.block) (.dequant b) l) ∨
      MemRow.LocIn L (g / L.block) .pExchange l ∧ l.addr < L.sharedBase + 204800 + 8192 ∧
        ∃ pc b s acc mask,
        e = ⟨pc, .tc (.mma b s acc mask)⟩ ∧ b < 256 ∧ isB = false := by
  obtain ⟨-, hlo, hhi⟩ := id hat
  have hgs := group_self hp hg
  have hB128 := Mma.base_128 hp 0 rfl
  simp only [Nat.add_zero] at hB128
  rcases hF with ⟨dc, s, acc, mask, ⟨pc, hget⟩, hl⟩ | ⟨c, j, cta, ⟨pc, hget⟩, hB, hcj, hI, hl⟩
  · rw [hget] at he
    cases he
    obtain ⟨d, hR, ⟨-, hE⟩, hlv, -⟩ := mma_at hp hX hFw hget (fun _ h => by cases h) ⟨hlo, hhi⟩
    have hc := hR (take_noUb hX hget)
    obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
    cases site
    case qk i =>
      obtain ⟨h, hh, rfl⟩ := loop_pha hc rfl
      rcases hE with ⟨s', hk, haT, hdi, ⟨ctas, hct, hcl, -⟩, -, hBd⟩ | ⟨f, hf⟩
      · cases hk
        have hD := qkD_eq hdi
        rw [hD, show qkD.group = .one from rfl, hgs] at hct
        cases hct
        simp only [List.head?_cons, Option.some.injEq] at hcl
        cases isB
        · simp [tmemA_none haT] at hl
        · rw [Mma.qkBW_decode hp hh i.isLt] at hBd
          obtain ⟨h1, h2, h3, h4⟩ := key_foot hD (Mma.base_128 hp (65536 * h) (by omega))
            i.isLt (Option.some.inj hBd).symm hl
          exact .inl ⟨_, dequant_in hh h1 (h2.trans hcl.symm) h3 h4⟩
      · cases hf
    case pv i =>
      obtain ⟨h, hh, rfl⟩ := loop_pha hc rfl
      rcases hE with ⟨s', hk, haT, hdi, ⟨ctas, hct, hcl, hch⟩, hAd, hBd⟩ | ⟨f, hf⟩
      · cases hk
        have hD := pvD_eq hdi
        rw [hD, show pvD.group = .one from rfl, hgs] at hct
        cases hct
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hcl hch
        cases isB
        · rw [Mma.pvAW_decode hp i.isLt] at hAd
          obtain ⟨h1, h2, h3, h4⟩ := prob_foot hD i.isLt (Option.some.inj hAd).symm haT hl
          refine .inr ⟨⟨h1, ?_, by simpa [Region.lo] using h3, ?_⟩, ?_, _, _, _, _, _, rfl,
            by simp only [Mma.pvCol]; omega, rfl⟩
          · rcases h2 with h2 | h2
            · exact h2.trans hcl.symm
            · exact h2.trans hch.symm
          · simp only [Region.lo, Region.size]
            omega
          · omega
        · rw [Mma.pvBW_decode hp hh i.isLt] at hBd
          obtain ⟨h1, h2, h3, h4⟩ := value_foot hD (Mma.base_128 hp (65536 * h) (by omega))
            i.isLt (Option.some.inj hBd).symm hl
          exact .inl ⟨_, dequant_in hh h1 (h2.trans hcl.symm) h3 h4⟩
      · cases hf
    case leave i => exact absurd rfl (hlv i)
    all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv] at hE
  · rw [hget] at he
    cases he
    exact .inl ⟨0, mmaFoot_cp hp hX hFw hg hget hat (.inr ⟨c, j, cta, ⟨pc, hget⟩, hB, hcj, hI, hl⟩)⟩

/-- **Row `MemRow.MmaLoad`**: query load `k` writes the 8192 bytes at `8192 k` (`Mma.QBox`,
`writeLoc_b128_64`). -/
theorem memRow_mmaLoad (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MemRow.MmaLoad P L X := by
  intro g k e hg he hat a s hk
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, -, ⟨-, hE⟩, hlv, -⟩ :=
    mma_at hp hX hFw he (fun _ h => by rw [hk] at h; cases h) ⟨hlo, hhi⟩
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  cases site
  case qLoad i =>
    rcases hE with ⟨a', s', hk', -, -, hsb, ⟨h0, hr, hf, hsw⟩, ⟨bb, hb, hmap⟩, -⟩ | ⟨f, hf⟩
    · cases hk'
      refine ⟨?_, fun {x y b l} hl => ?_⟩
      · rw [hp.param1Object, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, rfl⟩ := hb
        rw [hp.mapQBind] at hmap
        exact (Option.some.inj hmap).symm
      obtain ⟨h1, h2, h3, h4⟩ := TensorCopy.writeLoc_b128_64 h0 hr hf hsw hl
      rw [hsb] at h1 h2 h3 h4
      have hi := i.isLt
      refine ⟨h1, h2, ?_, ?_⟩ <;> simp only [Region.lo, Region.size] at h3 h4 ⊢ <;> omega
    · cases hf
  case leave i => exact absurd rfl (hlv i)
  all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE

/-- **An MMA of the MMA warp passes the issue checks** (`TcMma.IssueShape`): the row's
descriptor words decode to the tiles' descriptors, whose checks are `Lib/MmaIssue.lean`. -/
theorem mma_issueShape (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (he : X.get (g, k) = some ⟨pc, .tc (.mma d s acc mask)⟩) (hr : 1850 ≤ pc ∧ pc < 2162) :
    TcMma.IssueShape L (g, k) d s mask := by
  have hg : g < L.threads := V5.Frame.lt_of_get hX he
  obtain ⟨d', hR, ⟨-, hE⟩, hl, -⟩ := mma_at hp hX hFw he (fun _ h => by cases h) hr
  have hc := hR (take_noUb hX he)
  obtain ⟨hA, hB⟩ := Mma.base_facts hp
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d'
  cases site
  case qk i =>
    obtain ⟨h, hh, rfl⟩ := loop_pha hc rfl
    rcases hE with ⟨s', hk, haT, hdi, hct, hAd, hBd⟩ | ⟨f, hf⟩
    · obtain ⟨rfl, rfl, -, rfl⟩ := TcKind.mma.inj (Kind.tc.inj hk)
      have hbd'' := (Option.some.inj ((Mma.qkBW_decode hp hh i.isLt).symm.trans hAd)).symm
      have hbd := (Option.some.inj ((Mma.qkBW_decode hp hh i.isLt).symm.trans hBd)).symm
      obtain ⟨ctas, hct, hcl, hch⟩ := hct
      exact qk_issueShape (B := L.sharedBase + 65536 * h) hg i.isLt (by omega) (by omega) rfl
        rfl (qkD_eq hdi) haT ⟨ctas, hct, hcl, hch⟩ hbd'' hbd
    · cases hf
  case pv i =>
    obtain ⟨h, hh, rfl⟩ := loop_pha hc rfl
    rcases hE with ⟨s', hk, haT, hdi, hct, hAd, hBd⟩ | ⟨f, hf⟩
    · obtain ⟨rfl, rfl, -, rfl⟩ := TcKind.mma.inj (Kind.tc.inj hk)
      have hb := (Option.some.inj ((Mma.pvBW_decode hp hh i.isLt).symm.trans hBd)).symm
      have ha := (Option.some.inj ((Mma.pvAW_decode hp i.isLt).symm.trans hAd)).symm
      obtain ⟨ctas, hct, hcl, hch⟩ := hct
      refine pv_issueShape (B := L.sharedBase + 65536 * h) (B' := L.sharedBase + 204800) hg
        i.isLt (by omega) (by omega) (by omega) (by omega) ?_ rfl (pvD_eq hdi) haT
        ⟨ctas, hct, hcl, hch⟩ ha hb
      simp only [Mma.pvCol]
      omega
    · cases hf
  case leave i => exact absurd rfl (hl i)
  all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv] at hE

/-- **A copy of the MMA warp passes `CopySafe`.** -/
theorem mma_cpSafe (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {c : TcCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tc (.cp c)⟩) (hr : 1850 ≤ pc ∧ pc < 2162) :
    TcMma.CopySafe c := by
  obtain ⟨d, hR, ⟨-, hE⟩, hlv, -⟩ := mma_at hp hX hFw he (fun _ h => by cases h) hr
  obtain ⟨hA, hB⟩ := Mma.base_facts hp
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site
  case qCopy i =>
    rcases hE with ⟨s', hk, hsh, -, -, -, hsrc⟩ | ⟨f, hf⟩
    · cases hk
      rw [Mma.cpW_decode hp i.isLt] at hsrc
      exact cp_safe i.isLt (by omega) (by omega) hsh (Option.some.inj hsrc).symm
    · cases hf
  case leave i => exact absurd rfl (hlv i)
  all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # An A byte of a PV MMA is in the P tile

`mmaFoot_pvA`: a byte `s.byteLoc .a idx` of a PV MMA (D below column 256) lies in the P tile, the
first 8192 bytes of `pExchange` of the MMA's CTA. `mmaFoot_pv` (`Mma/Export/Foot.lean`) places an
operand byte in the dequantized tile or the P tile; here the event is the PV MMA, so only the
second place is possible. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MmaFoot RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A PV MMA's A byte is in the P tile of its CTA.** -/
theorem mmaFoot_pvA (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc bb idx : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {l : Loc} (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .tc (.mma bb s acc mask)⟩) (hat : MbarRow.MmaAt L g pc)
    (hbb : bb < 256) (hl : s.byteLoc .a idx = some l) :
    MemRow.LocIn L (g / L.block) .pExchange l ∧ l.addr < L.sharedBase + 204800 + 8192 := by
  obtain ⟨-, hlo, hhi⟩ := id hat
  have hb : 0 < L.block := by rw [hp.block]; decide
  have hcta : L.ctaGroup (g / L.block) .one = some [g / L.block] :=
    ctaGroup_self hp ((Nat.div_lt_iff_lt_mul hb).2 hg)
  have hB128 := Mma.base_128 hp 0 rfl
  simp only [Nat.add_zero] at hB128
  obtain ⟨d, hR, ⟨-, hE⟩, hlv, -⟩ := mma_at hp hX hFw he (fun _ h => by cases h) ⟨hlo, hhi⟩
  have hc := hR (take_noUb hX he)
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site
  case pv i =>
    rcases hE with ⟨s', hk, haT, hdi, ⟨ctas, hct, hcl, hch⟩, hAd, -⟩ | ⟨f, hf⟩
    · cases hk
      obtain ⟨h, hh, rfl⟩ : ∃ h < 2, pha = W h := by
        simp only [Mma.RefCore, Mma.Site.inLoop, ↓reduceIte] at hc
        obtain ⟨⟨-, -, -, -, -, hpha, -, -⟩, -⟩ := hc
        exact ⟨_, Nat.mod_lt _ (by decide), hpha⟩
      rw [pvD_eq hdi, show pvD.group = .one from rfl, hcta] at hct
      cases hct
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hcl hch
      rw [Mma.pvAW_decode hp i.isLt] at hAd
      obtain ⟨h1, h2, h3, h4⟩ := prob_foot (pvD_eq hdi) i.isLt (Option.some.inj hAd).symm haT hl
      refine ⟨⟨h1, ?_, by simpa [Region.lo] using h3, ?_⟩, by omega⟩
      · rcases h2 with h2 | h2
        · exact h2.trans hcl.symm
        · exact h2.trans hch.symm
      · simp only [Region.lo, Region.size]
        omega
    · cases hf
  case qk i =>
    rcases hE with ⟨s', hk, -⟩ | ⟨f, hf⟩
    · cases hk
      exact absurd hbb (by decide)
    · cases hf
  case leave i => exact absurd rfl (hlv i)
  all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv] at hE

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end
end
end
end

section
public section

/-! # The MMA lane's mbarrier row

`mbarRow_mma`: an event of a warp-4 lane at a pc of the MMA code that names an mbarrier is fired
from an MMA state (`mma_at`, `Common/Where.lean`) whose site is one of the role's mbarrier
sites, on the site's object (`Mma/Objs.lean`); the reference invariant's counts are the lane's
prefix counts of successful polls and commits (`lane4_okPolls`, `lane4_commits`,
`Common/MmaLane.lean`), which give the ring slots and parities of `MmaUse`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The block loop's parity word reads as its parity. -/
private theorem parW_W {q : Nat} (hq : q < 2) :
    (truncBits 32 (Mma.parW (W q))).toNat % 2 = q := by
  interval_cases q <;> decide

/-- **Row `MbarRow.Mma`**: every event of a warp-4 lane at a pc of the MMA code that names an
mbarrier is one of `MmaUse`. -/
theorem mbarRow_mma (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MbarRow.Mma P L X := by
  intro g k e l _ he hat hm
  have hub : ∀ f, e.kind ≠ .ub f := by
    intro f hk
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    simp [MbarRow.Names] at hm
  obtain ⟨hw, hr⟩ := hat
  obtain ⟨d, hR, hev, hl, -⟩ := mma_at hp hX hFw he hub hr
  have hc := hR (take_noUb hX he)
  have hP := lane4_okPolls hp hX hFw hw k
  have hC := lane4_commits hp hX hFw hw k
  obtain ⟨hpc, hk⟩ := hev
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk hub ⊢
  subst hpc
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site with
  | qLoad i =>
    rcases hk with ⟨a, s, hk, hmb, hby, -⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      exact .qLoad (by fin_cases i <;> simp [Mma.Site.pc, qLoadPcs])
        (by rw [← hm, hmb, Mma.qTma_loc hp]) ⟨a, s, rfl, hm, hby⟩
    · exact absurd hk (hub f)
  | qArrive =>
    simp only [Mma.EvK] at hk
    subst hk
    simp only [MbarRow.Names] at hm
    exact .qArrive rfl (hm.trans (Mma.qTma_loc hp)) (by rw [hm]; rfl)
  | qWait =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      have hl' := hm.trans (Mma.qTma_loc hp)
      refine .qWait rfl hl' ⟨ok, by rw [hm]; rfl⟩ ?_
      rw [hP, (Mma.core_pro ⟨rfl, by simp, by simp⟩).mp hc _ (by simp), hl']
      exact Mma.cnt_pro0 hp
    · exact absurd hk (hub f)
  | qCopyWait =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      have hl' := hm.trans (Mma.qUt_loc hp)
      refine .qCopyWait rfl hl' ⟨ok, by rw [hm]; rfl⟩ ?_
      rw [hP, (Mma.core_pro ⟨rfl, by simp, by simp⟩).mp hc _ (by simp), hl']
      exact Mma.cnt_pro1 hp
    · exact absurd hk (hub f)
  | qCopyCommit =>
    rcases hk with ⟨s, hk, hmb, hg, hself⟩ | ⟨f, hk⟩
    · subst hk
      obtain ⟨rank, ht⟩ := hm
      have hl' := hself rank l ht
      exact .qCommit rfl (hl'.trans (hmb.trans (Mma.qUt_loc hp))) ⟨s, rfl, hl'.symm, hg⟩
    · exact absurd hk (hub f)
  | kvWait =>
    obtain ⟨⟨-, -, -, -, -, hpha, hpar, -⟩, hn⟩ := (Mma.core_loop rfl).mp hc
    simp only at hpha hpar hn
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      have h2 : polls2 L g .dequantReady ((X.tr g).take k) = cnt.toNat := by
        unfold polls2
        rw [hP, hP, hn _ (by simp), hn _ (by simp), Mma.cnt_ready hp _ _ 0,
          Mma.cnt_ready hp _ _ 1]
        simp [Mma.useAt, Mma.ind, V5.ringUses, Mma.Site.idx]
        omega
      have hl' : l = loc L g (.dequantReady (slot2 cnt.toNat)) :=
        hm.trans (by rw [hpha]; exact Mma.ready_loc hp (slot2 cnt.toNat))
      have h1 : okPolls l ((X.tr g).take k) = cnt.toNat / 2 := by
        rw [hP, hn _ (by simp), hl', Mma.cnt_ready hp _ _ _]
        simp [Mma.useAt, Mma.ind, V5.ringUses, Mma.Site.idx, slot2]
        omega
      refine .kvWait rfl (by rw [h2]; exact hl') ⟨ok, ?_⟩
      rw [h1, ← hm, hpar, parW_W (Nat.mod_lt _ (by decide))]
    · exact absurd hk (hub f)
  | soWait =>
    obtain ⟨⟨-, -, -, -, -, hpha, hpar, -⟩, hn⟩ := (Mma.core_loop rfl).mp hc
    simp only at hpha hpar hn
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      have h2 : polls2 L g .soReady ((X.tr g).take k) = cnt.toNat := by
        unfold polls2
        rw [hP, hP, hn _ (by simp), hn _ (by simp), Mma.cnt_so hp _ _ 0,
          Mma.cnt_so hp _ _ 1]
        simp [Mma.useAt, Mma.ind, V5.ringUses, Mma.Site.idx]
        omega
      have hl' : l = loc L g (.soReady (slot2 cnt.toNat)) :=
        hm.trans (by rw [hpha]; exact Mma.so_loc hp (slot2 cnt.toNat))
      have h1 : okPolls l ((X.tr g).take k) = cnt.toNat / 2 := by
        rw [hP, hn _ (by simp), hl', Mma.cnt_so hp _ _ _]
        simp [Mma.useAt, Mma.ind, V5.ringUses, Mma.Site.idx, slot2]
        omega
      refine .soWait rfl (by rw [h2]; exact hl') ⟨ok, ?_⟩
      rw [h1, ← hm, hpar, parW_W (Nat.mod_lt _ (by decide))]
    · exact absurd hk (hub f)
  | qkCommit =>
    obtain ⟨-, hn⟩ := (Mma.core_loop rfl).mp hc
    obtain ⟨⟨-, -, -, -, -, hpha, -, -⟩, -⟩ := (Mma.core_loop rfl).mp hc
    simp only at hpha hn
    rcases hk with ⟨s, hk, hmb, hg, hself⟩ | ⟨f, hk⟩
    · subst hk
      obtain ⟨rank, ht⟩ := hm
      have hl' := hself rank l ht
      have h2 : cmts2 L g .qkDone ((X.tr g).take k) = cnt.toNat := by
        unfold cmts2
        rw [hC, hC, hn _ (by simp), hn _ (by simp), Mma.cnt_qk hp _ _ 0,
          Mma.cnt_qk hp _ _ 1]
        simp [Mma.useAt, Mma.ind, V5.ringUses, Mma.Site.idx]
        omega
      refine .qkCommit rfl ?_ ⟨s, rfl, hl'.symm, hg⟩
      rw [h2, hl', hmb, hpha]
      exact Mma.qk_loc hp (slot2 cnt.toNat)
    · exact absurd hk (hub f)
  | pvCommit =>
    obtain ⟨-, hn⟩ := (Mma.core_loop rfl).mp hc
    obtain ⟨⟨-, -, -, -, -, hpha, -, -⟩, -⟩ := (Mma.core_loop rfl).mp hc
    simp only at hpha hn
    rcases hk with ⟨s, hk, hmb, hg, hself⟩ | ⟨f, hk⟩
    · subst hk
      obtain ⟨rank, ht⟩ := hm
      have hl' := hself rank l ht
      have h2 : cmts2 L g .svDone ((X.tr g).take k) = cnt.toNat := by
        unfold cmts2
        rw [hC, hC, hn _ (by simp), hn _ (by simp), Mma.cnt_sv hp _ _ 0,
          Mma.cnt_sv hp _ _ 1]
        simp [V5.ringUses]
        omega
      refine .svCommit rfl ?_ ⟨s, rfl, hl'.symm, hg⟩
      rw [h2, hl', hmb, hpha]
      exact Mma.sv_loc hp (slot2 cnt.toNat)
    · exact absurd hk (hub f)
  | leave i => exact absurd rfl (hl i)
  | trap =>
    obtain ⟨f, hk⟩ := hk
    exact absurd hk (hub f)
  | elect =>
    rcases hk with ⟨_, _, hk⟩ | ⟨f, hk⟩
    · subst hk; simp [MbarRow.Names] at hm
    · exact absurd hk (hub f)
  | loadTopk | loadExtra =>
    rcases hk with ⟨_, _, hk⟩ | ⟨f, hk⟩
    · subst hk; simp [MbarRow.Names] at hm
    · exact absurd hk (hub f)
  | qCopy =>
    rcases hk with ⟨_, hk, -⟩ | ⟨f, hk⟩
    · subst hk; simp [MbarRow.Names] at hm
    · exact absurd hk (hub f)
  | qk | pv =>
    rcases hk with ⟨_, hk, -⟩ | ⟨f, hk⟩
    · subst hk; simp [MbarRow.Names] at hm
    · exact absurd hk (hub f)
  | qFence | qCopyFence | kvFence | soFence | outBar | exit =>
    simp only [Mma.EvK] at hk
    subst hk
    simp [MbarRow.Names] at hm

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section
-- Merged from Bar.lean
/-! # The MMA lane's named barrier

The only named-barrier event of the MMA code is the CTA barrier `barrier.sync 12` at pc 2160,
after the block loop, without a thread count (`mma_bar`); `barRow_mma` is the row `BarRow.Mma`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A barrier event at an MMA pc is `barrier.sync 12` at pc 2160.** -/
theorem mma_bar (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc b : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar b cnt mode⟩) (hr : 1850 ≤ pc ∧ pc < 2162) :
    pc = 2160 ∧ b = 12 ∧ cnt = none ∧ mode = .sync := by
  obtain ⟨d, -, ⟨hpc, hk⟩, hl, -⟩ := mma_at hp hX hFw he (fun _ h => by cases h) hr
  obtain ⟨site, l0, l1, neg, cnt', pha, par⟩ := d
  cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hk
  case outBar => exact ⟨hpc, hk⟩
  case leave i => exact absurd rfl (hl i)

/-- **Row `BarRow.Mma`**: a barrier event of the MMA lane is `everyone_sync` at 2160. -/
theorem barRow_mma (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : BarRow.Mma P L X := by
  intro g k e _ he hat hb
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | bar id cnt md =>
    obtain ⟨-, hlo, hhi⟩ := hat
    obtain ⟨hpc, rfl, rfl, rfl⟩ := mma_bar hp hX hFw he ⟨hlo, hhi⟩
    exact ⟨hpc, rfl⟩
  | _ => simp [Execution.isBar] at hb

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Mem.lean
/-! # The MMA warp's memory accesses

`memRow_mma` (`MemRow.Mma`): from the shape table (`Mma/Ev.lean`, through
`mma_at`), case by site. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A memory event is no undefined behaviour. -/
private theorem memEvent_ub {e : Event} (hm : MemRow.MemEvent e) : ∀ f, e.kind ≠ .ub f := by
  rcases hm with ⟨a, bs, h⟩ | ⟨a, bs, h⟩ | ⟨a, bs, h⟩ | ⟨a, o, n, h⟩ <;> intro f hf <;>
    rw [h] at hf <;> cases hf

/-- **Row `MemRow.Mma`**. -/
theorem memRow_mma (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MemRow.Mma P L X := by
  intro g k e _ he hat hm
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, -, ⟨-, hE⟩, hl, -⟩ := mma_at hp hX hFw he (memEvent_ub hm) ⟨hlo, hhi⟩
  obtain ⟨site, l0, l1, neg, cnt', pha, par⟩ := d
  obtain ⟨pc, kd⟩ := e
  rcases hm with ⟨a, bs, rfl⟩ | ⟨a, bs, rfl⟩ | ⟨a, bs, rfl⟩ | ⟨a, o, n, rfl⟩ <;>
    cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE ⊢
  all_goals exact absurd rfl (hl _)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Nc.lean
/-! # The MMA warp's `.nc` reads are allocated

The MMA warp's two `.nc` reads are its length loads (pcs 1876 and 1886), whose pointers are set:
each reads the four bytes of its row of the array (`Mma.read_topk`, `Mma.read_extra`), which
`Pre` allocates (`paramTopkLen`, `paramExtraTopkLen`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The MMA warp's `.nc` read covers allocated bytes only.** -/
theorem mma_ncAlloc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MmaAt L g e.pc) {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .nc a bs)
    (l : Loc) (hc : a.Covers l) : NcRead P m l := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, ⟨-, hK⟩, hl, hso, t, ins, o, hat', hc', hf⟩ :=
    RoleView.mma_fired_at hp hX hFw he hub ⟨hlo, hhi⟩
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv, hk] at hK
  all_goals try exact absurd rfl (hl _)
  · obtain ⟨x, hx⟩ := Mma.ptr_of_ne (hso.1 rfl)
    obtain ⟨bs', hr⟩ := Mma.read_topk hp hx hat' hc' hf
    obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    exact len_alloc_topk hp (ctaid_lt hp g).2 hx hk hr l hc
  · obtain ⟨x, hx⟩ := Mma.ptr_of_ne (hso.2.1 rfl)
    obtain ⟨bs', hr⟩ := Mma.read_extra hp hx hat' hc' hf
    obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    exact len_alloc_extra hp (ctaid_lt hp g).2 hx hk hr l hc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Tmem.lean
/-! # The MMA warp's `tcgen05` events

`tmemRow_mma`: a `tcgen05` event of the MMA warp is the fence, a `128x256b` copy to its column, a
commit of group one or an MMA with its Tensor Memory operands (the shape table `Mma/Ev.lean`,
through `mma_at`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `TmemRow.Mma`**. -/
theorem tmemRow_mma (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : TmemRow.Mma P L X := by
  intro g k e c _ he hat hk
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, -, ⟨hpc, hE⟩, hl, -⟩ :=
    mma_at hp hX hFw he (fun _ h => by rw [hk] at h; cases h) ⟨hlo, hhi⟩
  have hnu : ∀ f, e.kind ≠ .ub f := fun _ h => by rw [hk] at h; cases h
  obtain ⟨site, l0, l1, neg, cnt', pha, par⟩ := d
  unfold TmemRow.MmaTc
  cases site
  case qCopy i =>
    rcases hE with ⟨s, h1, h2, h3, h4, h5, -⟩ | ⟨f, hf⟩
    · exact .inr (.inl ⟨s, i.val, i.isLt, hpc, h1, h2, h3, h4, h5⟩)
    · exact absurd hf (hnu f)
  case qk i =>
    rcases hE with ⟨s, h1, h2, h3, h4, -⟩ | ⟨f, hf⟩
    · exact .inr (.inr (.inr (.inl ⟨s, i.val, i.isLt, hpc, h1, h2, h3, h4⟩)))
    · exact absurd hf (hnu f)
  case pv i =>
    rcases hE with ⟨s, h1, h2, h3, h4, -⟩ | ⟨f, hf⟩
    · refine .inr (.inr (.inr (.inr ⟨s, _, i.val, i.isLt, hpc, h1, fun h => ?_, h2, h3, h4⟩)))
      simp only [Mma.pvAcc, show ¬ i.val < 2 by omega, ↓reduceIte]
    · exact absurd hf (hnu f)
  case leave i => exact absurd rfl (hl i)
  all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, hk] at hE
  case qFence | qCopyFence | kvFence | soFence => subst hE; exact .inl hk
  case qCopyCommit | qkCommit | pvCommit =>
    obtain ⟨s, rfl, -, h2, -⟩ := hE; exact .inr (.inr (.inl ⟨s, hk, h2⟩))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from CpAddr.lean
/-! # The source of the MMA lane's copy to column `256 + 8 k` is `keyDesc S k`

Copy `k` of the prologue copies to column `256 + 8 k` from the descriptor `keyDesc S k`
(`mma_cp_addr`): the copy to a given column has the source of the same index. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **A copy of the lane to column `256 + 8 k` has the source of copy `k`.** -/
theorem mma_cp_addr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i pc : Nat} {c : TcCopy.Spec}
    (hi : X.get (g, i) = some ⟨pc, .tc (.cp c)⟩) (hr : 1850 ≤ pc ∧ pc < 2162) {k : Nat}
    (ha : c.address = 256 + 8 * k) :
    c.src = MmaFoot.keyDesc L.sharedBase k := by
  obtain ⟨d, hR, ⟨hpc, hE⟩, hl, hw⟩ := mma_at hp hX hFw hi (fun _ h => by cases h) hr
  have hg : g < L.threads := V5.Frame.lt_of_get hX hi
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp only [Mma.EvK] at hE
  case qCopy k' =>
    rcases hE with ⟨s', hk', hsh, hfmt, haddr, hct, hsrc⟩ | ⟨f, hf⟩
    · cases hk'
      rw [Mma.cpW_decode hp k'.isLt] at hsrc
      have hkk : k = k'.val := by
        simp only [Mma.cpCol] at haddr
        omega
      rw [← hkk] at hsrc
      exact (Option.some.inj hsrc).symm
    · cases hf
  case leave k => exact absurd rfl (hl k)
  all_goals simp [Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Origin.lean
/-! # The MMA warp's query loads: their box origin

A tensor load of the MMA warp is one of the eight query loads; its box starts at column `64 c`,
head `0` of the query row and batch of the lane's CTA (`%ctaid.x`, `%ctaid.y`), and is a tile
(no gather rows). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The origin of a query load**: a tensor load of the MMA warp has the origin
`(64 c, 0, %ctaid.x, %ctaid.y)` for a `c < 8` and no gather rows. -/
theorem mma_loadOrigin (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.MmaAt L g e.pc) {a : Nat} {s : TensorCopy.Spec}
    (hk : e.kind = .tensorIssue a s) :
    s.rows = none ∧ ∃ c < 8, BoxOrigin s.origin [64 * c, 0, ctaidX L g, ctaidY L g] := by
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, -, ⟨-, hE⟩, hlv, -⟩ :=
    mma_at hp hX hFw he (fun _ h => by rw [hk] at h; cases h) ⟨hlo, hhi⟩
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  cases site
  case qLoad i =>
    rcases hE with ⟨a', s', hk', -, -, -, -, -, hrows, hor⟩ | ⟨f, hf⟩
    · cases hk'
      exact ⟨hrows, i.val, i.isLt, hor⟩
    · cases hf
  case leave i => exact absurd rfl (hlv i)
  all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from QLoadSpec.lean
/-! # The query loads of the MMA warp: map, box and origin

A tensor load of the MMA warp is load `a < 8` of the query (`mma_qLoad_spec`): it reads through
the query map, its box starts at feature `64 a` of head 0 of query `ctaid.x` of batch `ctaid.y`,
it has no row coordinates, and its shared box starts `8192 a` bytes after the shared base, in the
issuing CTA. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The spec of a query load**: its index `a < 8`, the query map, the shared box at
`S + 8192 a` of the issuing CTA, no row coordinates, and the box origin `(64 a, 0, q, e)`. -/
theorem mma_qLoad_spec (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc al : Nat} {s : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue al s⟩) (hat : MbarRow.MmaAt L g pc) :
    ∃ a < 8, (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) =
        ⟨3, mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass⟩ ∧
      s.sharedBase = ⟨.shared, g / L.block, L.sharedBase + 8192 * a⟩ ∧ s.rows = none ∧
      BoxOrigin s.origin [64 * a, 0, ctaidX L g, ctaidY L g] := by
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, -, ⟨-, hE⟩, hlv, -⟩ :=
    mma_at hp hX hFw he (fun _ h => by cases h) ⟨hlo, hhi⟩
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site
  case qLoad i =>
    simp only [Mma.EvK] at hE
    rcases hE with ⟨a', s', hk', -, -, hsb, -, ⟨bb, hb, hmap⟩, hrows, horg⟩ | ⟨f, hf⟩
    · cases hk'
      refine ⟨i.val, i.isLt, ?_, hsb, hrows, horg⟩
      rw [hp.param1Object, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, rfl⟩ := hb
      rw [hp.mapQBind] at hmap
      exact (Option.some.inj hmap).symm
    · cases hf
  case leave i => exact absurd rfl (hlv i)
  all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from QUt.lean
/-! # The `qUtccp` wait comes before every MMA

An MMA of the MMA lane (QK or PV) follows the lane's one successful poll of `qUtccp` (pc 1983):
the lane has made exactly one successful poll of `qUtccp` before it (`mma_mma_qUt`), from the
role's counts at the MMA sites. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **An MMA of the lane follows its poll of `qUtccp`**: one successful poll of `qUtccp` of its
CTA precedes the MMA. -/
theorem mma_mma_qUt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i pc dc : Nat} {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.get (g, i) = some ⟨pc, .tc (.mma dc sp acc mask)⟩) (hat : MmaAt L g pc) :
    okPolls (mbarLoc L (g / L.block) .qUtccp) ((X.tr g).take i) = 1 := by
  obtain ⟨hw, hlo, hhi⟩ := hat
  obtain ⟨d, hR, ⟨hpc, hE⟩, hl, -⟩ := mma_at hp hX hFw hi (fun _ h => by cases h) ⟨hlo, hhi⟩
  have hc := hR (take_noUb hX hi)
  have hP := lane4_okPolls hp hX hFw hw i (loc L g .qUtccp)
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE
  case leave s => exact absurd rfl (hl s)
  all_goals
    obtain ⟨-, hn⟩ := (Mma.core_loop (by rfl)).mp hc
    have hn1 := hn (.acq (loc L g .qUtccp)) (by simp)
    simp only at hn1
    rw [← hP] at hn1
    simp only [loc] at hn1 ⊢
    rw [hn1]
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.obj_qTma hp, Mma.obj_qUt hp,
      Mma.obj_ready hp, Mma.obj_so hp, Mma.useAt, V5.ringUses, Mma.mloc_eq_iff, Mma.ind]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The MMA warp makes no undefined behaviour

`mma_noUb`: an event fired from a state of the MMA warp of a followed lane is no undefined
behaviour, and the machine stops at it only if it is the exit. The state before the event is
strictly good (`strict_event_nontma`), so the event is the template of its site, and each site's
operands pass their checks (`Mma/NoUbSite.lean`, `Mma/NoUbQ.lean`):

* the election's mask is the full warp, the length loads read their row's word through a set
  pointer (`SiteOk`), and the machine continues with it (`next_topk`, `next_extra`);
* the trap is not reached (`mma_no_trap`): a state at the trap records the launch's length
  words (`mma_words_of`, after the election the one counted election gives) whose padded total
  passes the test (`blocksOf_pos`), yet the trap is built only by a failing test
  (`succ_trapC`);
* the polls and commits name aligned words of the CTA's block, the stage word being `0` or `1`
  in the block loop (`LoopOk`); the query loads, the copies and both forms of MMA have operands
  that read and decode. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The padded total of a launch's two length words is at least 64. -/
private theorem total_gt {d : Mma.D} (h0 : d.l0 = lenWA P L (g / L.block))
    (h1 : d.l1 = lenWB P L (g / L.block)) (hp : Pre P L m) :
    Word.scmpi .gt .s (Mma.r27 d.l0 d.l1) 63 = true := by
  have hb := blocksOf_pos hp (g / L.block)
  rw [blocksOf, ← h0, ← h1] at hb
  have hlt : Word.scmpi .lt .s (totL d.l0 d.l1) 64 = false := by
    cases ht : Word.scmpi .lt .s (totL d.l0 d.l1) 64
    · rfl
    · simp [roundsOf, ht] at hb
  have hr : Mma.r27 d.l0 d.l1 = totL d.l0 d.l1 := (totL_eq _ _).symm
  rw [hr]
  unfold Word.scmpi at hlt ⊢
  unfold PTX.compare at hlt ⊢
  simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hlt ⊢
  have h64 : toSigned 32 (Word.i32 64) = 64 := by decide
  have h63 : toSigned 32 (Word.i32 63) = 63 := by decide
  omega

/-- **The trap is not reached**: a state at the trap records the launch's words, whose total
passes the test. -/
private theorem mma_no_trap (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} {d : Mma.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X g k =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n)))
    (hcore : Mma.RefCore L g d fun c => n (.mma c)) (ht : d.site = .trap) : False := by
  have h1 := Mma.elect_one hcore (by rw [ht]; intro h; cases h)
  obtain ⟨j, hjk, inst, hj⟩ := mma_won_of hp hX hFw hσ h1
  obtain ⟨d', n', heq, -, hok⟩ := mma_words_of hp hX hFw hj hjk hσ
  simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at heq
  obtain ⟨rfl, -⟩ := heq
  simp only [mmaWordsOk, ht] at hok
  obtain ⟨h0, h1, hq⟩ := hok
  rw [total_gt h0 h1 hp] at hq
  cases hq

/-- **The MMA warp makes no undefined behaviour.** -/
theorem mma_noUb (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X)
    (g k : Nat) (e : Event) (he : X.get (g, k) = some e) (ha : AliveIn P L X g k .mma) :
    (∀ f, e.kind ≠ .ub f) ∧ (StopsAt P L X g k → e.kind = .exit) := by
  obtain ⟨σ, hσ, hr⟩ := aliveIn_iff.mp ha
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨t, o, ins, hgood, hc, hf⟩ := strict_event_nontma hp hX he hσ (.inr hr)
  obtain ⟨hat, hinv⟩ := hgood
  have hJ := (follow_iff.mp hFw g hg k).2 σ hσ
  have hRole := state_role hJ hinv
  cases hr with
  | mma d n =>
    cases hRole with
    | mma d' n' hR hok hl hw hpc hrg =>
      have hu : n (.mma .ub) = 0 := (state_count hσ (.mma .ub)).trans (take_noUb hX he)
      have hcore := hR (state_ub hX hσ he) hu
      have hph : ∀ {s : Mma.Site}, d.site = s → s.inLoop = true →
          ∃ b : Fin 2, d.pha = W b.val := fun hs' hl' => by
        obtain ⟨⟨-, -, -, -, -, hq, -, -⟩, -⟩ := (Mma.core_loop (hs' ▸ hl')).mp hcore
        exact ⟨⟨_, Nat.mod_lt _ (by decide)⟩, hq⟩
      have hev := Mma.shape hp hat hinv.1 hc hf
      have hkind : Mma.EvK L g d e := hev.2
      have hnt : d.site ≠ .trap := fun ht => mma_no_trap hp hX hFw hσ hcore ht
      have hsimple : (d.site = .qArrive ∨ d.site = .qFence ∨ d.site = .qCopyFence ∨
          d.site = .kvFence ∨ d.site = .soFence ∨ d.site = .outBar ∨ d.site = .exit) →
          ∀ f, e.kind ≠ .ub f := by
        intro h f
        rcases h with h | h | h | h | h | h | h <;>
          (simp only [Mma.EvK, h] at hkind; rw [hkind]; intro h; cases h)
      have hub : ∀ f, e.kind ≠ .ub f := by
        cases hs : d.site with
        | elect => exact Mma.noUb_elect d hs hat hinv.1 hc hf
        | loadTopk => exact Mma.noUb_loadTopk hp d hs (hok.1 hs) hat hinv.1 hc hf
        | loadExtra => exact Mma.noUb_loadExtra hp d hs (hok.2.1 hs) hat hinv.1 hc hf
        | trap => exact absurd hs hnt
        | qLoad i => exact Mma.noUb_qLoad hp hg d ⟨i, hs⟩ hat hinv.1 hc hf
        | qWait => exact Mma.noUb_qWait hp d hs hat hinv.1 hc hf
        | qCopyWait => exact Mma.noUb_qCopyWait hp d hs hat hinv.1 hc hf
        | qCopy i => exact Mma.noUb_qCopy hp hg d ⟨i, hs⟩ hat hinv.1 hc hf
        | qCopyCommit => exact Mma.noUb_qCopyCommit hp hg d hs hat hinv.1 hc hf
        | kvWait => exact Mma.noUb_kvWait hp d hs (hph hs rfl) hat hinv.1 hc hf
        | soWait => exact Mma.noUb_soWait hp d hs (hph hs rfl) hat hinv.1 hc hf
        | qk i => exact Mma.noUb_qk hp hg d ⟨i, hs⟩ (hph hs rfl) hat hinv.1 hc hf
        | qkCommit => exact Mma.noUb_qkCommit hp hg d hs (hph hs rfl) hat hinv.1 hc hf
        | pv i => exact Mma.noUb_pv hp hg d ⟨i, hs⟩ (hph hs rfl) hat hinv.1 hc hf
        | pvCommit => exact Mma.noUb_pvCommit hp hg d hs (hph hs rfl) hat hinv.1 hc hf
        | leave i => exact absurd hs (hl i)
        | qArrive => exact hsimple (.inl hs)
        | qFence => exact hsimple (.inr (.inl hs))
        | qCopyFence => exact hsimple (.inr (.inr (.inl hs)))
        | kvFence => exact hsimple (.inr (.inr (.inr (.inl hs))))
        | soFence => exact hsimple (.inr (.inr (.inr (.inr (.inl hs)))))
        | outBar => exact hsimple (.inr (.inr (.inr (.inr (.inr (.inl hs))))))
        | exit => exact hsimple (.inr (.inr (.inr (.inr (.inr (.inr hs))))))
      refine ⟨hub, fun hs => ?_⟩
      have hn : Mma.succ P L g d e = none := thread_next_none_sub (next_none_of_stops he hσ hs)
      obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
      cases site with
      | exit => simpa only [Mma.EvK] using hkind
      | trap => exact absurd rfl hnt
      | elect =>
        simp only [Mma.EvK] at hkind
        rcases hkind with ⟨inst, ld, hk⟩ | ⟨f, hk⟩
        · simp [Mma.succ, hk] at hn
        · exact absurd hk (hub f)
      | loadTopk =>
        rw [Mma.next_topk hp hX he hok hat hc hf] at hn
        cases hn
      | loadExtra =>
        rw [Mma.next_extra hp hX he hok hat hc hf] at hn
        cases hn
      | qWait | qCopyWait | kvWait | soWait =>
        simp only [Mma.EvK, Mma.PollEv] at hkind
        rcases hkind with ⟨ok, hk⟩ | ⟨f, hk⟩
        · simp [Mma.succ, Mma.poll, hk] at hn
        · exact absurd hk (hub f)
      | leave i => exact absurd rfl (hl i)
      | _ => simp [Mma.succ] at hn

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
section

-- domain: consistent
public section

/-! # The MMA before a QK MMA is the QK MMA before it in its block

QK MMA `k ≥ 1` (at `qkPc k`) is preceded, in the MMA lane's trace, by QK MMA `k - 1` (at
`qkPc (k - 1)`, D at 400) with no MMA between them (`mma_qkPrev`): the lane's MMA count before
an MMA is `24 r + slot`, QK MMA `k` has slot `k`, and the event with count `24 r + k - 1` is the
one with that slot. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

omit hp hX hFw in
private theorem cls_mma (e : Event) : Mma.cls .mma e = isMmaIssue e := by
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | wait q p ok a sc => cases ok <;> simp [Mma.cls, Mma.inRole, Mma.kindOf, isMmaIssue]
  | tc t => cases t <;> simp [Mma.cls, Mma.inRole, Mma.kindOf, isMmaIssue]
  | _ => simp [Mma.cls, Mma.inRole, Mma.kindOf, isMmaIssue]

omit hp hX hFw in
private theorem issues_eq (xs : List Event) : xs.countP (Mma.cls .mma) = mmaIssues xs :=
  List.countP_congr fun e _ => by rw [cls_mma]

/-- The slot of an MMA of the lane: QK slot `k` at `qkPc k`, or a PV slot. -/
theorem mma_slot_pc {i pc dc : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (hx : X.get (g, i) = some ⟨pc, .tc (.mma dc s acc mask)⟩)
    (hr : 1850 ≤ pc ∧ pc < 2162) :
    ∃ r k, k < 24 ∧ mmaIssues ((X.tr g).take i) = 24 * r + k ∧
      ((k < 16 ∧ TmemRow.qkPc k = pc ∧ dc = 400) ∨
        (16 ≤ k ∧ k - 16 < 8 ∧ TmemRow.pvPc (k - 16) = pc ∧ dc = 128 * ((k - 16) % 2))) := by
  obtain ⟨d, hR, ⟨hpc, hE⟩, hl, -⟩ := mma_at hp hX hFw hx (fun _ h => by cases h) hr
  have hc := hR (take_noUb hX hx)
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE
  case leave s => exact absurd rfl (hl s)
  case qk k =>
    obtain ⟨-, hn⟩ := (Mma.core_loop (by rfl)).mp hc
    obtain ⟨⟨hd, -, -⟩, -⟩ := hE
    have hk := k.isLt
    refine ⟨cnt.toNat, k.val, by omega, ?_, .inl ⟨by omega, hpc.symm, hd⟩⟩
    rw [← issues_eq, hn _ (by simp)]
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.idx, Mma.mmaIn,
      show ¬ 2 + k.val ≤ 1 by omega, show 2 + k.val ≤ 18 by omega]
  case pv k =>
    obtain ⟨⟨-, -, -, -, hcnt, -⟩, hn⟩ := (Mma.core_loop (by rfl)).mp hc
    obtain ⟨⟨hd, -, -⟩, -⟩ := hE
    have hk := k.isLt
    refine ⟨cnt.toNat, 16 + k.val, by omega, ?_, .inr ⟨by omega, by omega, ?_, ?_⟩⟩
    · rw [← issues_eq, hn _ (by simp)]
      simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.idx, Mma.mmaIn,
        show ¬ 21 + k.val ≤ 1 by omega, show ¬ 21 + k.val ≤ 18 by omega,
        show ¬ 21 + k.val ≤ 20 by omega]
      omega
    · rw [show 16 + k.val - 16 = k.val by omega]
      simp only [Mma.Site.pc, TmemRow.pvPc] at hpc ⊢
      omega
    · rw [hd, show 16 + k.val - 16 = k.val by omega]

omit hp hX hFw in
/-- The `c`-th MMA issue of a prefix, with `c` earlier ones, if there are more than `c`. -/
theorem mma_with_count {i c : Nat} (h : c + 1 ≤ mmaIssues ((X.tr g).take i)) :
    ∃ j < i, ∃ pc dc s acc mask, X.get (g, j) = some ⟨pc, .tc (.mma dc s acc mask)⟩ ∧
      1853 ≤ pc ∧ pc ≤ 2160 ∧ mmaIssues ((X.tr g).take j) = c := by
  obtain ⟨j, x, hj, hx, hcnt⟩ := MbarRing.Slot.exists_nth_countP isMmaIssue
    (xs := (X.tr g).take i) h
  have hlen := (List.getElem?_eq_some_iff.mp hj).1
  simp only [List.length_take] at hlen
  have hji : j < i := by omega
  have hxj : (X.tr g)[j]? = some x := by
    rw [List.getElem?_take_of_lt hji] at hj
    exact hj
  have hcnt' : mmaIssues ((X.tr g).take j) = c := by
    rw [List.take_take, Nat.min_eq_left hji.le] at hcnt
    exact hcnt
  obtain ⟨pc, kd⟩ := x
  simp only [isMmaIssue, Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨hr, hk⟩ := hx
  cases kd with
  | tc t =>
    cases t with
    | mma dc s acc mask => exact ⟨j, hji, pc, dc, s, acc, mask, hxj, hr.1, hr.2, hcnt'⟩
    | _ => simp at hk
  | _ => simp at hk

/-- **The count of a QK MMA**: QK MMA `k` is the `24 r + k`-th MMA issue of the lane. -/
theorem mma_qkCount {i k : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hx : X.get (g, i) = some ⟨TmemRow.qkPc k, .tc (.mma 400 s acc mask)⟩) (hk : k < 16) :
    ∃ r, mmaIssues ((X.tr g).take i) = 24 * r + k := by
  have hrg : 1853 ≤ TmemRow.qkPc k ∧ TmemRow.qkPc k ≤ 2160 := by
    simp only [TmemRow.qkPc]; split <;> omega
  obtain ⟨r, k', hk', hn, hcase⟩ := mma_slot_pc hp hX hFw hx ⟨by omega, by omega⟩
  have hkk : k' = k := by
    rcases hcase with ⟨-, h2, -⟩ | ⟨-, -, h2⟩
    · simp only [TmemRow.qkPc] at h2
      split_ifs at h2 <;> omega
    · simp only [TmemRow.qkPc, TmemRow.pvPc] at h2
      split_ifs at h2 <;> omega
  subst hkk
  exact ⟨r, hn⟩

/-- **The MMA before QK MMA `k`**: for `1 ≤ k < 16`, the lane's MMA event before the QK MMA `k`
at index `i` is QK MMA `k - 1` (at `qkPc (k - 1)`, D at 400): an event `j < i`, with no MMA of
the role's pcs strictly between `j` and `i`. -/
theorem mma_qkPrev {i k : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hx : X.get (g, i) = some ⟨TmemRow.qkPc k, .tc (.mma 400 s acc mask)⟩)
    (hk1 : 1 ≤ k) (hk : k < 16) :
    ∃ j < i, (∃ s' acc' mask', X.get (g, j) =
        some ⟨TmemRow.qkPc (k - 1), .tc (.mma 400 s' acc' mask')⟩) ∧
      (∃ r, mmaIssues ((X.tr g).take i) = 24 * r + k ∧
        mmaIssues ((X.tr g).take j) = 24 * r + (k - 1)) ∧
      ∀ j', j < j' → j' < i → ∀ e, X.get (g, j') = some e →
        ¬ (1853 ≤ e.pc ∧ e.pc ≤ 2160 ∧
          ∃ dc s' acc' mask', e.kind = .tc (.mma dc s' acc' mask')) := by
  have hrg : ∀ k, k < 16 → 1853 ≤ TmemRow.qkPc k ∧ TmemRow.qkPc k ≤ 2160 := by
    intro k hk; simp only [TmemRow.qkPc]; split <;> omega
  obtain ⟨r, k', hk', hn, hcase⟩ := mma_slot_pc hp hX hFw hx
    ⟨by have := hrg k hk; omega, by have := hrg k hk; omega⟩
  have hkk : k' = k := by
    rcases hcase with ⟨-, h2, -⟩ | ⟨-, -, h2⟩
    · simp only [TmemRow.qkPc] at h2
      split_ifs at h2 <;> omega
    · simp only [TmemRow.qkPc, TmemRow.pvPc] at h2
      split_ifs at h2 <;> omega
  subst hkk
  have hni : mmaIssues ((X.tr g).take i) = 24 * r + k' := hn
  obtain ⟨j, hji, pc', dc', s', acc', mask', hget, hin1, hin2, hcnt⟩ :=
    mma_with_count (g := g) (X := X) (i := i) (c := 24 * r + k' - 1) (by omega)
  have hin : 1850 ≤ pc' ∧ pc' < 2162 := ⟨by omega, by omega⟩
  obtain ⟨r', k'', hk'', hnj, hcase'⟩ := mma_slot_pc hp hX hFw hget hin
  have hnj' : mmaIssues ((X.tr g).take j) = 24 * r' + k'' := hnj
  have e1 : 24 * r' + k'' = 24 * r + k' - 1 := hnj'.symm.trans hcnt
  have hr' : r' = r ∧ k'' = k' - 1 := by clear hcase' hcase; omega
  obtain ⟨rfl, rfl⟩ := hr'
  rcases hcase' with ⟨-, h2, h3⟩ | ⟨h1, -⟩
  · subst h3
    refine ⟨j, hji, ⟨s', acc', mask', ?_⟩, ⟨r', ?_, ?_⟩,
      fun j' hj1 hj2 e he ⟨hl, hh, dc, s2, a2, m2, hke⟩ => ?_⟩
    · rw [hget, h2]
    · exact hni
    · omega
    · obtain ⟨pce, ke⟩ := e
      simp only at hl hh hke
      subst hke
      have hcls : isMmaIssue ⟨pce, .tc (.mma dc s2 a2 m2)⟩ = true := by
        simp [isMmaIssue]
        omega
      have hxc : isMmaIssue ⟨pc', .tc (.mma 400 s' acc' mask')⟩ = true := by
        simp [isMmaIssue]
        omega
      have hstep : ∀ n e', X.get (g, n) = some e' → mmaIssues ((X.tr g).take (n + 1)) =
          mmaIssues ((X.tr g).take n) + (if isMmaIssue e' then 1 else 0) := by
        intro n e' hne
        have h1 : (X.tr g)[n]? = some e' := hne
        simp only [mmaIssues, List.take_add_one, h1, List.countP_append]
        simp
      have hmono : ∀ a b, a ≤ b → mmaIssues ((X.tr g).take a) ≤ mmaIssues ((X.tr g).take b) :=
        fun a b hab => (List.take_sublist_take_left hab).countP_le
      have h1 := hstep j _ hget
      have h2 := hstep j' _ he
      have h3 := hmono (j + 1) j' hj1
      have h4 := hmono (j' + 1) i hj2
      simp only [hcls, hxc, ite_true] at h1 h2
      clear hcase
      omega
  · omega

omit hp hX hFw in
/-- **An MMA issue adds one to the lane's issue count**: the count before an earlier MMA issue
is below the count before a later event. -/
theorem mmaIssues_lt {j i pc dc : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hj : X.get (g, j) = some ⟨pc, .tc (.mma dc s acc mask)⟩) (hr : 1853 ≤ pc ∧ pc ≤ 2160)
    (hji : j < i) :
    mmaIssues ((X.tr g).take j) + 1 ≤ mmaIssues ((X.tr g).take i) := by
  have hcls : isMmaIssue ⟨pc, .tc (.mma dc s acc mask)⟩ = true := by
    simp [isMmaIssue]
    omega
  have h1 : (X.tr g)[j]? = some ⟨pc, .tc (.mma dc s acc mask)⟩ := hj
  have h2 : mmaIssues ((X.tr g).take (j + 1)) = mmaIssues ((X.tr g).take j) + 1 := by
    simp only [mmaIssues, List.take_add_one, h1, List.countP_append]
    simp [hcls]
  have h3 : mmaIssues ((X.tr g).take (j + 1)) ≤ mmaIssues ((X.tr g).take i) :=
    (List.take_sublist_take_left hji).countP_le
  omega

end
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The MMA two before a PV MMA is the PV MMA with its D column

PV MMA `k ≥ 2` of block `d` (the `24 d + 16 + k`-th MMA issue of the lane, D at `128 (k % 2)`) is
preceded by PV MMA `k - 2` (`mma_pvPrev`), the same D column, `24 d + 16 + k - 2`-th issue; the
only MMA between them is PV MMA `k - 1`, which has the other D column. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

private theorem pvPc_inj' {k k' : Nat} (h : TmemRow.pvPc k = TmemRow.pvPc k') : k = k' := by
  simp only [TmemRow.pvPc] at h
  split_ifs at h <;> omega

private theorem pvPc_rng {k : Nat} (hk : k < 8) :
    1853 ≤ TmemRow.pvPc k ∧ TmemRow.pvPc k ≤ 2160 := by
  simp only [TmemRow.pvPc]
  split <;> omega

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **The MMA before PV MMA `k ≥ 2`**: PV MMA `k - 2` of the same block at an event `j < i`, with
the same D column, and every MMA strictly between `j` and `i` has the other D column. -/
theorem mma_pvPrev {i k : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hx : X.get (g, i) = some ⟨TmemRow.pvPc k, .tc (.mma (128 * (k % 2)) s acc mask)⟩)
    (hk2 : 2 ≤ k) (hk : k < 8) :
    ∃ j < i, ∃ s' acc' mask', X.get (g, j) =
        some ⟨TmemRow.pvPc (k - 2), .tc (.mma (128 * (k % 2)) s' acc' mask')⟩ ∧
      (∃ r, mmaIssues ((X.tr g).take i) = 24 * r + 16 + k ∧
        mmaIssues ((X.tr g).take j) = 24 * r + 16 + (k - 2)) ∧
      ∀ j', j < j' → j' < i → ∀ pc dc s2 a2 m2,
        X.get (g, j') = some ⟨pc, .tc (.mma dc s2 a2 m2)⟩ →
        1853 ≤ pc → pc ≤ 2160 → dc ≠ 128 * (k % 2) := by
  have hrg := pvPc_rng hk
  obtain ⟨r, kk, hkk, hn, hcase⟩ := mma_slot_pc hp hX hFw hx ⟨by omega, by omega⟩
  have hkk' : kk = 16 + k := by
    rcases hcase with ⟨hq16, h2, -⟩ | ⟨-, hlt, h2, -⟩
    · simp only [TmemRow.qkPc, TmemRow.pvPc] at h2
      split_ifs at h2 <;> omega
    · have := pvPc_inj' h2
      omega
  subst hkk'
  obtain ⟨j, hji, pc', dc', s', acc', mask', hget, hin1, hin2, hcnt⟩ :=
    mma_with_count (g := g) (X := X) (i := i) (c := 24 * r + 16 + k - 2) (by omega)
  obtain ⟨r', k'', hk'', hnj, hcase'⟩ := mma_slot_pc hp hX hFw hget ⟨by omega, by omega⟩
  have hr' : r' = r ∧ k'' = 16 + k - 2 := by omega
  obtain ⟨rfl, rfl⟩ := hr'
  rcases hcase' with ⟨hlt, -⟩ | ⟨-, hlt, h2, h3⟩
  · omega
  have hpc2 : pc' = TmemRow.pvPc (k - 2) := by
    rw [← h2]
    congr 1
    omega
  have hdc : dc' = 128 * (k % 2) := by omega
  refine ⟨j, hji, s', acc', mask', ?_, ⟨r', by omega, hnj.trans (by omega)⟩, ?_⟩
  · rw [hget, hpc2, hdc]
  · intro j' hj1 hj2 pc dc s2 a2 m2 he hl hh hdc2
    have h1 := mmaIssues_lt hget ⟨hin1, hin2⟩ hj1
    have h2' := mmaIssues_lt he ⟨hl, hh⟩ hj2
    obtain ⟨r2, k3, hk3, hn3, hcase3⟩ := mma_slot_pc hp hX hFw he ⟨by omega, by omega⟩
    have hr3 : r2 = r' ∧ k3 = 16 + k - 1 := by omega
    obtain ⟨rfl, rfl⟩ := hr3
    rcases hcase3 with ⟨hlt3, -⟩ | ⟨-, -, -, h4⟩
    · omega
    · omega

end
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # An accumulating MMA of the lane has an earlier MMA of the lane with its D column

-- domain: consistent

The MMAs of the MMA lane come in blocks of 24: QK MMA `k` (D at 400) at slot `k`, PV MMA `k`
(D at `128 (k % 2)`) at slot `16 + k` (the lane's count of MMA issues before an MMA is
`24 r + slot`, `mma_slot`). An MMA that accumulates is not the first of its accumulator: QK MMA
`k` with `k ≥ 1`, and PV MMA `k` with `k ≥ 2` or in a block `r ≥ 1` (the flag of PV MMA `k < 2`
is the block counter's). Its accumulator's previous MMA is the lane's MMA one slot back (QK) or
two MMA issues back (PV), found by the count (`mma_prev`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **The slot of an MMA of the lane**: block `r`, slot `k` of 24. -/
private theorem mma_slot {i pc dc : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma dc s acc mask)⟩) (hr : 1850 ≤ pc ∧ pc < 2162) :
    ∃ r k, k < 24 ∧ ((X.tr g).take i).countP (Mma.cls .mma) = 24 * r + k ∧
      ((k < 16 ∧ dc = 400 ∧ (acc = true → 1 ≤ k)) ∨
        (16 ≤ k ∧ dc = 128 * ((k - 16) % 2) ∧ (acc = true → 18 ≤ k ∨ 1 ≤ r))) := by
  obtain ⟨d, hR, ⟨-, hE⟩, hl, -⟩ := mma_at hp hX hFw hx (fun _ h => by cases h) hr
  have hc := hR (take_noUb hX hx)
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE
  case leave s => exact absurd rfl (hl s)
  case qk k =>
    obtain ⟨-, hn⟩ := (Mma.core_loop (by rfl)).mp hc
    obtain ⟨⟨hd, hacc, -⟩, -⟩ := hE
    have hk := k.isLt
    refine ⟨cnt.toNat, k.val, by omega, ?_, .inl ⟨by omega, hd, fun h => ?_⟩⟩
    · rw [hn _ (by simp)]
      simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.idx, Mma.mmaIn,
        show ¬ 2 + k.val ≤ 1 by omega, show 2 + k.val ≤ 18 by omega]
    · rw [h] at hacc
      simp at hacc
      omega
  case pv k =>
    obtain ⟨⟨-, -, -, -, hcnt, -⟩, hn⟩ := (Mma.core_loop (by rfl)).mp hc
    obtain ⟨⟨hd, hacc, -⟩, -⟩ := hE
    have hk := k.isLt
    refine ⟨cnt.toNat, 16 + k.val, by omega, ?_, .inr ⟨by omega, ?_, fun h => ?_⟩⟩
    · rw [hn _ (by simp)]
      simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.idx, Mma.mmaIn,
        show ¬ 21 + k.val ≤ 1 by omega, show ¬ 21 + k.val ≤ 18 by omega,
        show ¬ 21 + k.val ≤ 20 by omega]
      omega
    · rw [hd]
      simp only [Mma.pvCol]
      omega
    · by_cases h2 : 2 ≤ k.val
      · exact .inl (by omega)
      · refine .inr ?_
        by_contra h0
        have h00 : cnt.toNat = 0 := by omega
        have hz : cnt = 0 := BitVec.eq_of_toNat_eq (by simpa using h00)
        rw [h, hz] at hacc
        simp [Mma.pvAcc] at hacc
        rcases hacc with h3 | h3
        · omega
        · revert h3
          decide

/-- **The previous MMA of an accumulating MMA**: an MMA of the lane that accumulates has an earlier
MMA of the lane with the same D column. -/
theorem mma_prev {i pc dc : Nat} {s : TcMma.OperandSpec} {mask : List Nat}
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma dc s true mask)⟩) (hr : 1850 ≤ pc ∧ pc < 2162) :
    ∃ j < i, ∃ pc' s' acc' mask', X.get (g, j) = some ⟨pc', .tc (.mma dc s' acc' mask')⟩ ∧
      (1850 ≤ pc' ∧ pc' < 2162) := by
  obtain ⟨r, k, hk, hn, hcase⟩ := mma_slot hp hX hFw hx hr
  obtain ⟨t, ht, htc⟩ : ∃ t, t < 24 * r + k ∧ ((1 ≤ k ∧ k < 16 ∧ t + 1 = 24 * r + k) ∨
      (18 ≤ k ∧ t + 2 = 24 * r + k) ∨ (16 ≤ k ∧ k < 18 ∧ t + 18 = 24 * r + k)) := by
    rcases hcase with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩
    · have := h3 rfl
      exact ⟨24 * r + k - 1, by omega, .inl ⟨by omega, h1, by omega⟩⟩
    · rcases h3 rfl with h | h
      · exact ⟨24 * r + k - 2, by omega, .inr (.inl ⟨h, by omega⟩)⟩
      · by_cases h4 : 18 ≤ k
        · exact ⟨24 * r + k - 2, by omega, .inr (.inl ⟨h4, by omega⟩)⟩
        · exact ⟨24 * r + k - 18, by omega, .inr (.inr ⟨by omega, by omega, by omega⟩)⟩
  obtain ⟨j, x, hj, hxc, hcnt⟩ := MbarRing.Slot.exists_nth_countP (Mma.cls .mma) (c := t)
    (xs := (X.tr g).take i) (by omega)
  have hji : j < i := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hji.le] at hcnt
  have hget : X.get (g, j) = some x := by
    change (X.tr g)[j]? = some x
    rw [← hj, List.getElem?_take, ite_eq_left hji]
  obtain ⟨pc', kd⟩ := x
  have hin : 1850 ≤ pc' ∧ pc' < 2162 := by
    simp only [Mma.cls, Bool.and_eq_true, Mma.inRole, decide_eq_true_eq] at hxc
    omega
  cases kd <;> try (simp [Mma.cls, Mma.kindOf] at hxc; done)
  case wait q p ok a sc => cases ok <;> simp [Mma.cls, Mma.kindOf] at hxc
  case tc t' =>
    cases t' <;> try (simp [Mma.cls, Mma.kindOf] at hxc; done)
    case mma dc' s' acc' mask' =>
      obtain ⟨r', k', hk', hn', hcase'⟩ := mma_slot hp hX hFw hget hin
      have hd : (k < 16 ∧ dc = 400) ∨ (16 ≤ k ∧ dc = 128 * ((k - 16) % 2)) := by
        rcases hcase with ⟨a, b, -⟩ | ⟨a, b, -⟩
        · exact .inl ⟨a, b⟩
        · exact .inr ⟨a, b⟩
      have hd' : (k' < 16 ∧ dc' = 400) ∨ (16 ≤ k' ∧ dc' = 128 * ((k' - 16) % 2)) := by
        rcases hcase' with ⟨a, b, -⟩ | ⟨a, b, -⟩
        · exact .inl ⟨a, b⟩
        · exact .inr ⟨a, b⟩
      obtain rfl : dc' = dc := by omega
      exact ⟨j, hji, pc', s', acc', mask', hget, hin⟩

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end
end
end
end

section
section

-- domain: consistent
public section

/-! # The query loads of the MMA lane are at MMA pcs and fill with zero

A tensor load of a warp-4 lane is at a pc of the MMA code (`mma_qLoad_at`), and its descriptor is
the query map's: it fills with zero and its element is not `f64` (`mma_qLoad_zero`, from
`Pre.mapQBind`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hw : warp L y = 4)
include hp hX hFw hw

/-- **A tensor load of the MMA warp is at a pc of the MMA code.** -/
theorem mma_qLoad_at {i pc al : Nat} {s : TensorCopy.Spec}
    (he : X.get (y, i) = some ⟨pc, .tensorIssue al s⟩) : MmaAt L y pc := by
  have := lane4_inRole hp hX hFw hw he (.inr (.inr (.inl ⟨al, s, rfl⟩)))
  simp only [Mma.inRole, decide_eq_true_eq] at this
  exact ⟨hw, by omega, by omega⟩

/-- **A query load fills with zero** and its element is not `f64`. -/
theorem mma_qLoad_zero {i pc al : Nat} {s : TensorCopy.Spec}
    (he : X.get (y, i) = some ⟨pc, .tensorIssue al s⟩) :
    s.descriptor.fill = .zero ∧ s.descriptor.format ≠ .f64 := by
  obtain ⟨hr1, hr2⟩ := mma_qLoad_at hp hX hFw hw he |>.2
  obtain ⟨d, hR, ⟨hpc, hE⟩, hl, -⟩ := mma_at hp hX hFw he (fun _ h => by cases h) ⟨hr1, hr2⟩
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp only [Mma.EvK] at hE
  case qLoad i =>
    rcases hE with ⟨a', s', hk', -, -, -, ⟨-, -, hf, -⟩, ⟨bb, hb, hmap⟩, -, -⟩ | ⟨f, hf⟩
    · cases hk'
      rw [hp.param1Object] at hb
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      rw [hp.mapQBind] at hmap
      have hq := Option.some.inj hmap
      have h1 := congrArg (fun y : (n : Nat) × TensorDescriptor.Descriptor n => y.2.fill) hq
      refine ⟨h1.symm.trans (by simp [mapQ, encodeTiled]), fun h => ?_⟩
      rw [h] at hf
      simp [TensorDescriptor.Format.bytes] at hf
    · cases hf
  case leave i => exact absurd rfl (hl i)
  all_goals simp [Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The MMA lane that exited has polled `bar_q_tma`

`mma_qPollExit`: from any event of the MMA code after the election, a lane that exited made its
one successful poll of `qTma` (the reference counts at the exit, `mma_exit_full`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

/-- The MMA lane that exited has made the polls of `l` that its ledger counts at the exit. -/
private theorem poll_exit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k x pc : Nat} {e0 : Event} (he0 : X.get (y, k) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hr0 : 1853 < e0.pc ∧ e0.pc < 2162) (hw : warp L y = 4)
    (hx : X.get (y, x) = some ⟨pc, .exit⟩) {l : Loc}
    (hq : Mma.cntAt (Mma.objs L y) 31 (blocksOf P L (y / L.block)) 0 true (.acq l) = 1) :
    1 ≤ okPolls l (X.tr y) := by
  have h3 := mma_exit_full hp hX hFw he0 hu0 hr0 hx (.acq l) (by simp)
  have hc := lane4_okPolls hp hX hFw hw x l
  have hle : okPolls l ((X.tr y).take x) ≤ okPolls l (X.tr y) :=
    (List.take_sublist _ _).countP_le
  rw [h3, hq] at hc
  exact hc ▸ hle

/-- **The MMA lane that exited has polled `qTma`**, from any event of the MMA code after the
election. -/
theorem mma_qPollExit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k x pc : Nat} {e0 : Event} (he0 : X.get (y, k) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hr0 : 1853 < e0.pc ∧ e0.pc < 2162) (hw : warp L y = 4)
    (hx : X.get (y, x) = some ⟨pc, .exit⟩) :
    1 ≤ okPolls (mbarLoc L (y / L.block) .qTma) (X.tr y) :=
  poll_exit hp hX hFw he0 hu0 hr0 hw hx (by
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.obj_qTma hp, Mma.obj_qUt hp, Mma.obj_ready hp,
      Mma.obj_so hp, Mma.mloc_eq_iff, Mma.ind])

/-- **The MMA lane that exited has polled `qUtccp`** (pc 1983), from any event of the MMA code
after the election. -/
theorem mma_qUtPollExit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k x pc : Nat} {e0 : Event} (he0 : X.get (y, k) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hr0 : 1853 < e0.pc ∧ e0.pc < 2162) (hw : warp L y = 4)
    (hx : X.get (y, x) = some ⟨pc, .exit⟩) :
    1 ≤ okPolls (mbarLoc L (y / L.block) .qUtccp) (X.tr y) :=
  poll_exit hp hX hFw he0 hu0 hr0 hw hx (by
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.obj_qTma hp, Mma.obj_qUt hp, Mma.obj_ready hp,
      Mma.obj_so hp, Mma.mloc_eq_iff, Mma.ind])

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The query wait comes before the query copies

A `tcgen05.cp` of the MMA lane (pcs 1936 to 1980) follows the lane's one successful poll of
`qTma` (pc 1931): the lane has made exactly one successful poll of `qTma` before it
(`mma_cp_qWait`, from the role's counts at the copy sites `qCopy k`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **A copy of the MMA lane follows its poll of `qTma`**: one successful poll of `qTma` of its
CTA precedes the copy. -/
theorem mma_cp_qWait (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i pc : Nat} {c : TcCopy.Spec}
    (hi : X.get (g, i) = some ⟨pc, .tc (.cp c)⟩) (hat : MmaAt L g pc) :
    okPolls (mbarLoc L (g / L.block) .qTma) ((X.tr g).take i) = 1 := by
  obtain ⟨hw, hlo, hhi⟩ := hat
  obtain ⟨d, hR, ⟨hpc, hE⟩, hl, -⟩ := mma_at hp hX hFw hi (fun _ h => by cases h) ⟨hlo, hhi⟩
  have hc := hR (take_noUb hX hi)
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE
  case leave s => exact absurd rfl (hl s)
  case qCopy k =>
    have hn := Mma.pro_cnt hc ⟨rfl, by simp, by simp⟩ (c := .acq (loc L g .qTma)) (by simp)
    have hP := lane4_okPolls hp hX hFw hw i (loc L g .qTma)
    simp only at hn
    rw [← hP] at hn
    rw [hn]
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.Site.pro, Mma.obj_qTma hp, Mma.obj_qUt hp,
      Mma.obj_ready hp, Mma.obj_so hp, Mma.useAt, V5.ringUses, Mma.mloc_eq_iff, Mma.ind]
    omega

/-- **An MMA of the lane follows its poll of `qTma`**: one successful poll of `qTma` of its CTA
precedes the MMA. -/
theorem mma_mma_qWait (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i pc dc : Nat} {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.get (g, i) = some ⟨pc, .tc (.mma dc sp acc mask)⟩) (hat : MmaAt L g pc) :
    okPolls (mbarLoc L (g / L.block) .qTma) ((X.tr g).take i) = 1 := by
  obtain ⟨hw, hlo, hhi⟩ := hat
  obtain ⟨d, hR, ⟨hpc, hE⟩, hl, -⟩ := mma_at hp hX hFw hi (fun _ h => by cases h) ⟨hlo, hhi⟩
  have hc := hR (take_noUb hX hi)
  have hP := lane4_okPolls hp hX hFw hw i (loc L g .qTma)
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE
  case leave s => exact absurd rfl (hl s)
  all_goals
    obtain ⟨-, hn⟩ := (Mma.core_loop (by rfl)).mp hc
    have hn1 := hn (.acq (loc L g .qTma)) (by simp)
    simp only at hn1
    rw [← hP] at hn1
    simp only [loc] at hn1 ⊢
    rw [hn1]
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.obj_qTma hp, Mma.obj_qUt hp,
      Mma.obj_ready hp, Mma.obj_so hp, Mma.useAt, V5.ringUses, Mma.mloc_eq_iff, Mma.ind]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end
end
end
end

section
public section

/-! # The MMA lane's time against its commits

For a lane `y` with an event `e0` of the MMA code after the election (`MmaOn L y e0.pc`: the CTA's
MMA lane, `mmaLane`), with the slots of `Lib/Slots.lean` and the CTA's block count
`blocksOf P L c`, `C` its commits to the slot's object:

* `mma_qkEarly`: with `C < V5.ringUses 2 j R` uses of `qkDone j`, the lane is at or before
  `qkCommit (2 C + j)`. `mma_qkExit` gives the full count for an exited lane.
* `mma_svEarly`, `mma_svExit`: the same for `svDone j` and `svCommit`;
* `mma_qUtEarly`: before its commit to `bar_q_utccp` the lane is earlier than `qUtccpSlot`
  (whether or not it has reached the arrival at pc 1929).

The early facts come from one view of the lane's last state (`mma_end`): a prologue state at
`mmaOrg + ord` with its counts, a block-`r` state at `frame r + mmaOff + off` with its counts, or
the barrier or the exit with the full counts (`Common/MmaExit.lean`: the early return of a CTA
beyond the batch is not reached after an MMA event). The exit facts read the full counts behind
the exit (`mma_exit_full`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

/-! ### Site arithmetic -/

/-- A loop site's place plus the step: up to the commit to `qk_done` at most `18`, after it at
most `mmaPvc`. -/
private theorem loop_x {s : Mma.Site} {δ : Nat} (h : s.inLoop = true) (hδ : δ ≤ 1)
    (hm : δ = 1 → s ≠ .qkCommit ∧ s ≠ .pvCommit) :
    (s.idx ≤ 18 ∧ s.off + δ ≤ 18) ∨ (19 ≤ s.idx ∧ s.off + δ ≤ mmaPvc) := by
  cases s <;> simp only [Mma.Site.inLoop, reduceCtorEq] at h
  all_goals simp only [Mma.Site.idx, Mma.Site.off, mmaSo, mmaPvc, ne_eq, reduceCtorEq,
    not_false_eq_true, and_true, not_true_eq_false, and_false, imp_false] at hm ⊢
  all_goals (try have := ‹Fin _›.isLt)
  all_goals omega

/-- A prologue site's place: at most `33`, at most `31` before the commit's count. -/
private theorem pro_x {s : Mma.Site} {δ : Nat} (h : Mma.ProSite s) (hδ : δ ≤ 1)
    (hm : δ = 1 → s ≠ .qCopyCommit) :
    s.ord + δ ≤ 34 ∧ (s.pro ≤ 28 → s.ord + δ ≤ 31) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases s <;> simp only [Mma.Site.inLoop, reduceCtorEq, ne_eq, not_true_eq_false] at h1 h2 h3
  all_goals simp only [Mma.Site.ord, Mma.Site.pro, ne_eq, reduceCtorEq, not_false_eq_true,
    not_true_eq_false, imp_false] at hm ⊢
  all_goals (try have := ‹Fin _›.isLt)
  all_goals omega

/-! ### The view of the lane's last state -/

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hnu : ¬ HasUb X) {k : Nat} {e0 : Event} (he0 : X.get (y, k) = some e0)
  (hu0 : ∀ f, e0.kind ≠ .ub f) (hr0 : 1853 < e0.pc ∧ e0.pc < 2162)
include hp hX hFw hnu he0 hu0 hr0

omit hp hX hFw he0 hu0 hr0 in
private theorem noUbM (i : Nat) : ((X.tr y).take i).countP (Mma.cls .ub) = 0 := by
  refine List.countP_eq_zero.mpr fun f hf hcl => hnu ?_
  obtain ⟨j, -, hj⟩ := get_lt_of_mem_take hf
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | ub fl => exact ⟨(y, j), pc, fl, hj⟩
  | wait l q ok a sc => cases ok <;> simp [Mma.cls, Mma.kindOf] at hcl
  | tc t => cases t <;> simp [Mma.cls, Mma.kindOf] at hcl
  | _ => simp [Mma.cls, Mma.kindOf] at hcl

omit hp hX hFw he0 hu0 hr0 in
private theorem noUbG (i : Nat) : ((X.tr y).take i).countP (cls .ub) = 0 :=
  List.countP_eq_zero.mpr fun f hf hcl => hnu (by
    obtain ⟨j, -, hj⟩ := get_lt_of_mem_take hf
    obtain ⟨pc, kd⟩ := f
    cases kd <;> simp [cls] at hcl
    exact ⟨(y, j), pc, _, hj⟩)

/-- The counts of the lane's prefix `i`. -/
private abbrev Cnts (X : Execution) (y i : Nat) (O : Mma.Objs) (j r b : Nat) : Prop :=
  ∀ c, c ≠ .ub → ((X.tr y).take i).countP (Mma.cls c) = Mma.cntAt O j r b false c

/-- **The time of a state of the lane**, plus `δ` when the machine moves on from it. -/
private theorem winner_measure_step {Q : Nat → Prop}
    (hpro : ∀ i (s : Mma.Site) δ, i ≤ (X.tr y).length → Cnts X y i (Mma.objs L y) s.pro 0 0 →
      s.ord + δ ≤ 34 → (s.pro ≤ 28 → s.ord + δ ≤ 31) → Q (mmaOrg + s.ord + δ))
    (hloop : ∀ i r b x, i ≤ (X.tr y).length → r < blocksOf P L (y / L.block) →
      Cnts X y i (Mma.objs L y) 31 r b → (b ≤ 18 ∧ x ≤ 18) ∨ (19 ≤ b ∧ x ≤ mmaPvc) →
      Q (frame r + mmaOff + x))
    (hend : ∀ i, i ≤ (X.tr y).length → (∀ c, c ≠ .ub → c ≠ .bar 12 →
      ((X.tr y).take i).countP (Mma.cls c) =
        Mma.cntAt (Mma.objs L y) 31 (blocksOf P L (y / L.block)) 0 false c) → False)
    {i δ : Nat} {σ : (thread P L y).D} (hi : i ≤ (X.tr y).length) (hki : k ≤ i) (hδ : δ ≤ 1)
    (hσ : threadStateAt P L X y i = some (some σ))
    (hmv : δ = 1 → ∀ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n) →
      d.site ≠ .qkCommit ∧ d.site ≠ .pvCommit ∧ d.site ≠ .qCopyCommit) :
    Q (time P L y σ + δ) := by
  obtain ⟨d, n, rfl, hR, hP⟩ := post_state hp hX hFw hnu he0 hu0 hr0 hki hσ
  have hR := hR (noUbM hnu i)
  have ht : time P L y (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n) = mmaOrg + Mma.place d := rfl
  rw [ht]
  have hrd : d.site ≠ .loadTopk → d.site ≠ .loadExtra →
      Mma.rounds d.l0 d.l1 = blocksOf P L (y / L.block) :=
    mma_rounds hp hX hFw he0 hu0 hr0 hki hσ
  by_cases hlp : d.site.inLoop = true
  · obtain ⟨hok, hcnt⟩ := (Mma.core_loop hlp).mp hR
    obtain ⟨-, -, -, hrR, -⟩ := id hok
    rw [hrd (fun h => by rw [h] at hlp; cases hlp) (fun h => by rw [h] at hlp; cases hlp)] at hrR
    have hx := loop_x hlp hδ fun h => (hmv h d n rfl).imp_right And.left
    have := hloop i d.cnt.toNat d.site.idx (d.site.off + δ) hi hrR hcnt hx
    rw [Mma.place_loop hlp]
    rw [show mmaOrg + (mmaBlk0 + stride * d.cnt.toNat + d.site.off) + δ =
      frame d.cnt.toNat + mmaOff + (d.site.off + δ) by
        simp only [frame, mmaBlk0, loopBase, mmaOff, mmaOrg, stride]; omega]
    exact this
  by_cases hb : d.site = .outBar
  · have hc : ∀ c, c ≠ .ub → ((X.tr y).take i).countP (Mma.cls c) =
        Mma.cntAt (Mma.objs L y) 31 (Mma.rounds d.l0 d.l1) 0 false c := by
      obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
      simp only at hb
      subst hb
      exact hR
    rw [hrd (by rw [hb]; intro h; cases h) (by rw [hb]; intro h; cases h)] at hc
    exact (hend i hi fun c h1 _ => hc c h1).elim
  by_cases hx : d.site = .exit
  · have hc := mma_exit_counts hp hX hFw he0 hu0 hr0 hki hσ hx
      (noUbG hnu i) (noUbM hnu i)
    rw [hrd (by rw [hx]; intro h; cases h) (by rw [hx]; intro h; cases h)] at hc
    refine (hend i hi fun c h1 h2 => ?_).elim
    rw [hc c h1]
    simp [Mma.cntAt, h2]
  · have hps : Mma.ProSite d.site := ⟨by simpa using hlp, hx, hb⟩
    obtain ⟨-, hpc⟩ := id hps
    have hcnt : Cnts X y i (Mma.objs L y) d.site.pro 0 0 := fun c hc => Mma.pro_cnt hR hps hc
    obtain ⟨h1, h2⟩ := pro_x hps hδ fun h => (hmv h d n rfl).2.2
    rw [Mma.place_pro hps]
    exact hpro i d.site δ hi hcnt h1 h2

/-- **The lane's last state**: the principle behind the early facts. -/
private theorem mma_end {Q : Nat → Prop} (hz : Q 0)
    (hpro : ∀ i (s : Mma.Site) δ, i ≤ (X.tr y).length → Cnts X y i (Mma.objs L y) s.pro 0 0 →
      s.ord + δ ≤ 34 → (s.pro ≤ 28 → s.ord + δ ≤ 31) → Q (mmaOrg + s.ord + δ))
    (hloop : ∀ i r b x, i ≤ (X.tr y).length → r < blocksOf P L (y / L.block) →
      Cnts X y i (Mma.objs L y) 31 r b → (b ≤ 18 ∧ x ≤ 18) ∨ (19 ≤ b ∧ x ≤ mmaPvc) →
      Q (frame r + mmaOff + x))
    (hend : ∀ i, i ≤ (X.tr y).length → (∀ c, c ≠ .ub → c ≠ .bar 12 →
      ((X.tr y).take i).countP (Mma.cls c) =
        Mma.cntAt (Mma.objs L y) 31 (blocksOf P L (y / L.block)) 0 false c) → False) :
    Q (V5.Progress.threadTime (timed P L) X y) := by
  have hk : k < (X.tr y).length := (List.getElem?_eq_some_iff.mp he0).1
  have hg := V5.Frame.lt_of_get hX he0
  have step := @winner_measure_step _ _ _ _ _ hp hX hFw hnu _ _ he0 hu0 hr0 Q hpro hloop hend
  rw [threadTime_eq_stateAt]
  cases hs : threadStateAt P L X y (X.tr y).length with
  | some o =>
    cases o with
    | none => exact absurd hs (follow_iff.mp hFw y hg _).1
    | some σ => simpa using step (Nat.le_refl _) hk.le (Nat.zero_le 1) hs (by omega)
  | none =>
    simp only
    cases hs' : threadStateAt P L X y ((X.tr y).length - 1) with
    | none => exact hz
    | some o =>
      cases o with
      | none => exact absurd hs' (follow_iff.mp hFw y hg _).1
      | some σ =>
        refine step (by omega) (by omega) (Nat.le_refl 1) hs' fun _ d n hd => ?_
        obtain ⟨f, hf⟩ : ∃ f, (X.tr y)[(X.tr y).length - 1]? = some f :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hn := threadState_succ (P := P) (L := L) hf
        rw [Nat.sub_add_cancel (by omega), hs, hs', hd] at hn
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          simp [V5.SiteMachine.toMachine, Mma.succ, h] at hn

end

/-! ### The facts -/

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- The lane's commits on `l` at prefix `i`: at most its commits. -/
private theorem commits_take (hw : warp L y = 4) (i : Nat) (l : Loc) :
    ((X.tr y).take i).countP (Mma.cls (.commit l)) ≤ (X.tr y).countP (V5.Domain.commitsTo l) := by
  rw [← lane4_commits hp hX hFw hw i, flow_commitsTo]
  exact (List.take_sublist i _).countP_le

omit hp hX hFw in
/-- The full counts with and without the barrier agree off the barrier. -/
private theorem cnt_fin {O : Mma.Objs} {R : Nat} {c : Mma.Cnt} (h : c ≠ .bar 12) :
    Mma.cntAt O 31 R 0 true c = Mma.cntAt O 31 R 0 false c := by
  simp [Mma.cntAt, h]

/-- **The MMA lane short of its uses of `qkDone j` is no later than the commit slot of its next
use.** -/
theorem mma_qkEarly (hnu : ¬ HasUb X) {k : Nat} {e0 : Event} (he0 : X.get (y, k) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hon : MmaOn L y e0.pc) {c : Nat} {j : Fin 2}
    (hc : y / L.block = c)
    (hlt : (X.tr y).countP (V5.Domain.commitsTo (mbarLoc L c (.qkDone j))) <
      V5.ringUses 2 j.val (blocksOf P L c)) :
    V5.Progress.threadTime (timed P L) X y ≤
      qkCommit (2 * (X.tr y).countP (V5.Domain.commitsTo (mbarLoc L c (.qkDone j))) + j.val) := by
  obtain ⟨⟨hw, -, h2⟩, h1⟩ := hon
  subst hc
  have hC := commits_take hp hX hFw hw (l := loc L y (.qkDone j))
  simp only [loc] at hC
  have hj := j.isLt
  refine mma_end hp hX hFw hnu he0 hu0 ⟨h1, h2⟩ (Q := fun t => t ≤ qkCommit (2 * (X.tr y).countP
    (V5.Domain.commitsTo (mbarLoc L (y / L.block) (.qkDone j))) + j.val)) (Nat.zero_le _)
    (fun _ _ _ _ _ h34 _ => ?_) (fun i r b x _ _ hcnt hx => ?_) (fun i _ hF => ?_)
  · simp only [qkCommit, frame, loopBase, stride, mmaOff, mmaQkc, mmaOrg]; omega
  · have h3 := (hcnt _ (by simp)).trans (Mma.cnt_qk hp r b j)
    have := hC i
    simp only [loc] at h3
    simp only [Mma.useAt, V5.ringUses, Mma.ind, qkCommit, frame, loopBase, stride, mmaOff, mmaQkc,
      mmaPvc] at h3 hlt hx ⊢
    split_ifs at h3 <;> omega
  · have h3 := (hF _ (by simp) (by simp)).trans (Mma.cnt_qk hp _ 0 j)
    have := hC i
    simp only [loc] at h3
    simp only [Mma.useAt, V5.ringUses, Mma.ind] at h3 hlt
    split_ifs at h3 <;> omega

/-- **The MMA lane short of its uses of `svDone j` is no later than the commit slot of its next
use.** -/
theorem mma_svEarly (hnu : ¬ HasUb X) {k : Nat} {e0 : Event} (he0 : X.get (y, k) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hon : MmaOn L y e0.pc) {c : Nat} {j : Fin 2}
    (hc : y / L.block = c)
    (hlt : (X.tr y).countP (V5.Domain.commitsTo (mbarLoc L c (.svDone j))) <
      V5.ringUses 2 j.val (blocksOf P L c)) :
    V5.Progress.threadTime (timed P L) X y ≤
      svCommit (2 * (X.tr y).countP (V5.Domain.commitsTo (mbarLoc L c (.svDone j))) + j.val) := by
  obtain ⟨⟨hw, -, h2⟩, h1⟩ := hon
  subst hc
  have hC := commits_take hp hX hFw hw (l := loc L y (.svDone j))
  simp only [loc] at hC
  have hj := j.isLt
  refine mma_end hp hX hFw hnu he0 hu0 ⟨h1, h2⟩ (Q := fun t => t ≤ svCommit (2 * (X.tr y).countP
    (V5.Domain.commitsTo (mbarLoc L (y / L.block) (.svDone j))) + j.val)) (Nat.zero_le _)
    (fun _ _ _ _ _ h34 _ => ?_) (fun i r b x _ _ hcnt hx => ?_) (fun i _ hF => ?_)
  · simp only [svCommit, frame, loopBase, stride, mmaOff, mmaPvc, mmaOrg]; omega
  · have h3 := (hcnt _ (by simp)).trans (Mma.cnt_sv hp r b j)
    have := hC i
    simp only [loc] at h3
    simp only [V5.ringUses, svCommit, frame, loopBase, stride, mmaOff, mmaPvc] at h3 hlt hx ⊢
    omega
  · have h3 := (hF _ (by simp) (by simp)).trans (Mma.cnt_sv hp _ 0 j)
    have := hC i
    simp only [loc] at h3
    omega

/-- **The MMA lane before its commit to `bar_q_utccp` is earlier than the slot**, from any event
of the MMA code after the election on (before or after the arrival at pc 1929). -/
theorem mma_qUtEarly (hnu : ¬ HasUb X) {k : Nat} {e0 : Event} (he0 : X.get (y, k) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hon : MmaOn L y e0.pc)
    (h0 : (X.tr y).countP (V5.Domain.commitsTo (loc L y .qUtccp)) = 0) :
    V5.Progress.threadTime (timed P L) X y < qUtccpSlot := by
  obtain ⟨⟨hw, -, h2⟩, h1⟩ := hon
  have hC := commits_take hp hX hFw hw (l := loc L y .qUtccp)
  have hq : ∀ j r b, Mma.cntAt (Mma.objs L y) j r b false (.commit (loc L y .qUtccp)) =
      Mma.ind (29 ≤ j) := fun j r b => by
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.obj_qUt hp, Mma.obj_qk hp, Mma.obj_sv hp,
      Mma.mloc_eq_iff]
  refine mma_end hp hX hFw hnu he0 hu0 ⟨h1, h2⟩ (Q := fun t => t < qUtccpSlot)
    (by simp [qUtccpSlot]) (fun i s _ _ hcnt _ h31 => ?_)
    (fun i r b x _ _ hcnt _ => ?_) (fun i _ hF => ?_)
  · have h3 := (hcnt _ (by simp)).trans (hq _ 0 0)
    have := hC i
    simp only [Mma.ind] at h3
    split_ifs at h3 with h
    · omega
    · have := h31 (by omega)
      have := qUtccp_lt
      omega
  · have h3 := (hcnt _ (by simp)).trans (hq 31 r b)
    have := hC i
    simp only [Mma.ind] at h3
    split_ifs at h3 <;> omega
  · have h3 := (hF _ (by simp) (by simp)).trans (hq 31 _ 0)
    have := hC i
    simp only [Mma.ind] at h3
    split_ifs at h3 <;> omega

/-- **The MMA lane that exited has made all its uses of `qkDone j`.** -/
theorem mma_qkExit {k x pc : Nat} {e0 : Event} (he0 : X.get (y, k) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hon : MmaOn L y e0.pc) {c : Nat} {j : Fin 2}
    (hc : y / L.block = c) (hx : X.get (y, x) = some ⟨pc, .exit⟩) :
    V5.ringUses 2 j.val (blocksOf P L c) ≤
      (X.tr y).countP (V5.Domain.commitsTo (mbarLoc L c (.qkDone j))) := by
  obtain ⟨⟨hw, -, h2⟩, h1⟩ := hon
  subst hc
  have h3 := ((mma_exit_full hp hX hFw he0 hu0 ⟨h1, h2⟩ hx _ (by simp)).trans
    (cnt_fin (by simp))).trans (Mma.cnt_qk hp _ 0 j)
  have := commits_take hp hX hFw hw x (loc L y (.qkDone j))
  simp only [loc, Mma.useAt, Mma.ind] at h3 this
  split_ifs at h3 <;> omega

/-- **The MMA lane that exited has made all its uses of `svDone j`.** -/
theorem mma_svExit {k x pc : Nat} {e0 : Event} (he0 : X.get (y, k) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hon : MmaOn L y e0.pc) {c : Nat} {j : Fin 2}
    (hc : y / L.block = c) (hx : X.get (y, x) = some ⟨pc, .exit⟩) :
    V5.ringUses 2 j.val (blocksOf P L c) ≤
      (X.tr y).countP (V5.Domain.commitsTo (mbarLoc L c (.svDone j))) := by
  obtain ⟨⟨hw, -, h2⟩, h1⟩ := hon
  subst hc
  have h3 := ((mma_exit_full hp hX hFw he0 hu0 ⟨h1, h2⟩ hx _ (by simp)).trans
    (cnt_fin (by simp))).trans (Mma.cnt_sv hp _ 0 j)
  have := commits_take hp hX hFw hw x (loc L y (.svDone j))
  simp only [loc] at h3 this
  omega

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The MMA lane's time facts

**The role's lemma table** (channel: producer early / waiter / producer exit). Common
hypotheses: `hp : Pre P L m`, `hX : Consistent L kernel Assumptions.all m X`, `hFw : Follow P L X`.
A producer lane `y` is given by an event of the MMA code after the election,
`he0 : X.get (y, k) = some e0`, `hu0 : ∀ f, e0.kind ≠ .ub f`, `hon : MmaOn L y e0.pc` (the
CTA's `mmaLane`), and `hc : y / L.block = c`; early facts also take `hnu : ¬ HasUb X`, exit facts
`hx : X.get (y, x) = some ⟨pc, .exit⟩`. A waiter is given by
`hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait (mbarLoc L c F) p ok acq sc⟩`.
`R = blocksOf P L c`; `C` the lane's commits (`V5.Domain.commitsTo`) to the slot's object, `u` the
waiter's successful polls of it, `t` its `V5.Progress.threadTime (timed P L) X`.

* `qUtccp` (commit 1982): early `mma_qUtEarly` (no commit → `t < qUtccpSlot`, from any MMA event
  after the election, before or after pc 1929), the older `mma_slot_early` (an event from pc 1929
  on); exit `mma_commitExit` (`Mma/Export/Count`); waiters `mma_slot_wait` (1983, `t =
  qUtccpSlot`), TMA 2205 (lane Eb), dequant 2644 (`dequant_slot_wait`).
* `dequantReady j` (wait 2012): waiter `mma_drWait` (MMA lane, `u < V5.ringUses 2 j R`,
  `drWait (2u+j) ≤ t`); producers dequant (`deq_drEarly`, `deq_drExit`).
* `soReady j` (wait 2107): waiter `mma_soWait` (MMA lane, `u < V5.ringUses 2 j R`,
  `soWait (2u+j) ≤ t`); producers warpgroup 0.
* `qkDone j` (commit 2105): early `mma_qkEarly` (`C < V5.ringUses 2 j R → t ≤ qkCommit (2C+j)`),
  exit `mma_qkExit` (`V5.ringUses 2 j R ≤ C`); waiter warpgroup 0 (272).
* `svDone j` (commit 2148): early `mma_svEarly` (`C < V5.ringUses 2 j R → t ≤ svCommit (2C+j)`),
  exit `mma_svExit` (`V5.ringUses 2 j R ≤ C`); waiters dequant 2684 (`deq_svWait`), warpgroup 0.

The commit facts are in `Mma/Export/Ring.lean` (imported here); their exit cases rest on
`Common/MmaExit.lean` (after an MMA event the early return is not reached).

## The slot of `bar_q_utccp`

The slot of the commit is `qUtccpSlot` (the time of the MMA lane's wait at pc 1983). A lane of
warp 4 whose next event is that wait is at the slot (`mma_slot_wait`); a lane of warp 4 with an
event of the MMA code from the arrival on (pc 1929) that has not committed to `bar_q_utccp` is
earlier (`mma_slot_early`), in an execution without undefined behaviour.

The ring facts of the MMA lane, with the slots of `Lib/Slots.lean` and the CTA's block count
`blocksOf P L c`: at its wait on `dequantReady j` (pc 2012) it is its CTA's MMA lane (an event at
an MMA pc after barrier 0), waits for a use below the CTA's uses of the slot and is no earlier
than `drWait` of that use's block (`mma_drWait`); the same at `soReady j` (`mma_soWait`). From
one view of the lane at a loop state at its trace's end (`mma_loop_end`: block `r` below
`blocksOf`, the counts `cntAt`, the time). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

private theorem slot_eq : qUtccpSlot = idleBase + 32 := by simp [qUtccpSlot, idleBase, roleBase]

/-- **The MMA lane at its wait on `bar_q_utccp` is at the slot.** -/
theorem mma_slot_wait (hp : Pre P L m) (hFw : Follow P L X) {l : Loc} {p : Nat}
    {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X y ⟨1983, .wait l p ok acq sc⟩) :
    V5.Progress.threadTime (timed P L) X y = qUtccpSlot := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := next_state hp hFw hn (fun _ h => by cases h)
  obtain ⟨d, n, rfl, -, hE, hl, -⟩ := mma_state hJ hi hev hpc ⟨by simp, by simp⟩
  have hs : d.site = .qCopyWait := by
    have h1 := hE.1
    rcases Mma.ev_wait hl hE with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ <;>
      rw [hs] at h1 <;> simp [Mma.Site.pc] at h1
    exact hs
  rw [threadTime_of_state hσ]
  simp [time, fragTime, wg1Time, mmaTime, Mma.time, Mma.place, hs, Mma.Site.ord, Mma.Site.inLoop,
    slot_eq, idleBase, roleBase]

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hnu : ¬ HasUb X) (hw : warp L y = 4)
include hp hX hFw hnu hw

omit hp hX hFw hw in
private theorem noUb (k : Nat) : ((X.tr y).take k).countP (Mma.cls .ub) = 0 := by
  refine List.countP_eq_zero.mpr fun f hf hcl => hnu ?_
  obtain ⟨j, -, hj⟩ := get_lt_of_mem_take hf
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | ub fl => exact ⟨(y, j), pc, fl, hj⟩
  | wait l q ok a sc => cases ok <;> simp [Mma.cls, Mma.kindOf] at hcl
  | tc t => cases t <;> simp [Mma.cls, Mma.kindOf] at hcl
  | _ => simp [Mma.cls, Mma.kindOf] at hcl

/-- The place of a later state before the commit. -/
private theorem place_le {j i : Nat} {e0 : Event} (he0 : X.get (y, j) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hr0 : 1929 ≤ e0.pc ∧ e0.pc < 2162) (hji : j ≤ i)
    (h0 : (X.tr y).countP (V5.Domain.commitsTo (loc L y .qUtccp)) = 0) {d : Mma.D}
    (hR : Mma.Ref L y d (fun c => ((X.tr y).take i).countP (Mma.cls c)))
    (hP : Mma.Post d.site) : Mma.place d ≤ 31 := by
  obtain ⟨d0, hR0, hE0, hP0⟩ := post_at hp hX hFw he0 hu0 ⟨by omega, hr0.2⟩ (Nat.le_refl j) he0 hu0
  have h8 := Mma.tma_eight (hR0 (take_noUb hX he0)) hP0.2 (by rw [← hE0.1]; omega)
    (by rw [← hE0.1]; omega)
  have hmono : ((X.tr y).take j).countP (Mma.cls .tma) ≤
      ((X.tr y).take i).countP (Mma.cls .tma) :=
    (List.take_sublist_take_left hji).countP_le
  have hc0 : ((X.tr y).take i).countP (Mma.cls (.commit (Mma.objs L y).qUt)) = 0 := by
    rw [Mma.qUt_eq, Mma.qUt_loc hp, ← lane4_commits hp hX hFw hw i]
    have h3 : ((X.tr y).take i).countP (MbarRow.commitsTo (loc L y .qUtccp)) ≤
        (X.tr y).countP (MbarRow.commitsTo (loc L y .qUtccp)) :=
      (List.take_sublist i (X.tr y)).countP_le
    rw [flow_commitsTo] at h0
    omega
  exact Mma.place_pre_commit (hR (noUb hnu i)) hP.2 (by omega) hc0

/-- **The MMA lane before its commit to `bar_q_utccp` is earlier than the slot.** -/
theorem mma_slot_early {j : Nat} {e0 : Event} (he0 : X.get (y, j) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hr0 : 1929 ≤ e0.pc ∧ e0.pc < 2162)
    (h0 : (X.tr y).countP (V5.Domain.commitsTo (loc L y .qUtccp)) = 0) :
    V5.Progress.threadTime (timed P L) X y < qUtccpSlot := by
  have hjl : j < (X.tr y).length := (List.getElem?_eq_some_iff.mp he0).1
  have hr1 : 1853 < e0.pc ∧ e0.pc < 2162 := ⟨by omega, hr0.2⟩
  rw [threadTime_eq_stateAt]
  cases hs : threadStateAt P L X y (X.tr y).length with
  | some o =>
    cases o with
    | none => exact absurd hs (follow_iff.mp hFw y (V5.Frame.lt_of_get hX he0) _).1
    | some σ =>
      obtain ⟨d, n, rfl, hR, hP⟩ := post_state hp hX hFw hnu he0 hu0 hr1 hjl.le hs
      have := place_le hp hX hFw hnu hw he0 hu0 hr0 hjl.le h0 hR hP
      simp only [time, fragTime, wg1Time, mmaTime, Mma.time, slot_eq]
      omega
  | none =>
    simp only
    cases hs' : threadStateAt P L X y ((X.tr y).length - 1) with
    | none => simp [slot_eq]
    | some o =>
      cases o with
      | none => simp [slot_eq]
      | some σ =>
        obtain ⟨d, n, rfl, hR, hP⟩ := post_state hp hX hFw hnu he0 hu0 hr1 (by omega) hs'
        have h31 := place_le hp hX hFw hnu hw he0 hu0 hr0 (by omega) h0 hR hP
        have hne : Mma.place d ≠ 31 := by
          intro h
          have hq := Mma.place_31 h
          obtain ⟨f, hf⟩ : ∃ f, (X.tr y)[(X.tr y).length - 1]? = some f :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          have hn := threadState_succ (P := P) (L := L) hf
          rw [Nat.sub_add_cancel (by omega), hs, hs'] at hn
          simp [V5.SiteMachine.toMachine, Mma.succ, hq] at hn
        simp only [time, fragTime, wg1Time, mmaTime, Mma.time, slot_eq]
        omega

end

/-! ### The lane at a loop state -/

section
variable {g : Nat}

/-- An MMA-pc event of the lane after barrier 0: its commit to `bar_q_utccp`. -/
private theorem mma_on (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g = 4)
    (h1 : 1 ≤ (X.tr g).countP (Mma.cls (.commit (loc L g .qUtccp)))) :
    ∃ k e, X.get (g, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ MmaOn L g e.pc ∧
      0 < ((X.tr g).take k).countP isBar0 := by
  obtain ⟨f, hf, hc⟩ := List.countP_pos_iff.mp
    (show 0 < (X.tr g).countP (Mma.cls (.commit (loc L g .qUtccp))) by omega)
  obtain ⟨k, hk, hfk⟩ := List.getElem_of_mem hf
  have he : X.get (g, k) = some f := by
    show (X.tr g)[k]? = some f
    rw [List.getElem?_eq_getElem hk, hfk]
  obtain ⟨pc, kd⟩ := f
  simp only [Mma.cls, Mma.inRole, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hr, hkd⟩ := hc
  cases kd with
  | tc t =>
    cases t with
    | commit sp =>
      obtain ⟨d, -, hev, hl, -⟩ :=
        mma_at hp hX hFw he (fun _ h => by cases h) ⟨by simp only; omega, by simp only; omega⟩
      have hpc := hev.1
      have h1853 : 1853 < pc := by
        rcases Mma.ev_commit hl hev with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ <;>
          rw [hs] at hpc <;> simp only [Mma.Site.pc] at hpc <;> omega
      exact ⟨k, _, he, (fun _ h => by cases h),
        ⟨⟨hw, by simp only; omega, by simp only; omega⟩, h1853⟩,
        bar0_before hp hX hFw he (fun _ h => by cases h) (by simp only; omega)⟩
    | _ => simp [Mma.kindOf] at hkd
  | wait l q ok a sc => cases ok <;> simp [Mma.kindOf] at hkd
  | _ => simp [Mma.kindOf] at hkd

/-- **The MMA lane at a loop state at its trace's end**: it is its CTA's MMA lane, the state is
block `r` below the CTA's block count with the counts `cntAt`, at time
`frame r + mmaOff + off`. -/
private theorem mma_loop_end (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {e : Event} (hn : VProgress.NextEv L kernel Assumptions.all m X g e)
    (hub : ∀ f, e.kind ≠ .ub f) (hr : 1850 ≤ e.pc ∧ e.pc < 2162) :
    ∃ d : Mma.D, Mma.Ev L g d e ∧ (∀ i, d.site ≠ .leave i) ∧ warp L g = 4 ∧
      (d.site.inLoop = true →
        (∃ k e, X.get (g, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ MmaOn L g e.pc ∧
          0 < ((X.tr g).take k).countP isBar0) ∧
        Mma.LoopOk d ∧ d.cnt.toNat < blocksOf P L (g / L.block) ∧
        (∀ c, c ≠ .ub → (X.tr g).countP (Mma.cls c) =
          Mma.cntAt (Mma.objs L g) 31 d.cnt.toNat d.site.idx false c) ∧
        V5.Progress.threadTime (timed P L) X g = frame d.cnt.toNat + mmaOff + d.site.off) := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := next_state hp hFw hn hub
  obtain ⟨d, n, rfl, hR, hE, hl, hw⟩ := mma_state hJ hi hev hpc hr
  obtain ⟨-, -, -, -, hu⟩ := next_mma hp hFw hn hub hr
  have hc : (fun c => n (.mma c)) = fun c => (X.tr g).countP (Mma.cls c) :=
    funext fun c => (state_count hσ (.mma c)).trans (by rw [List.take_length]; rfl)
  have hR := hR (next_ub hn hσ)
  rw [hc] at hR
  refine ⟨d, hE, hl, hw, fun hlp => ?_⟩
  obtain ⟨hok, hcnt⟩ := (Mma.core_loop hlp).mp (hR hu)
  have h1 : 1 ≤ (X.tr g).countP (Mma.cls (.commit (loc L g .qUtccp))) := by
    rw [hcnt _ (by simp)]
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.obj_qUt hp, Mma.obj_qk hp, Mma.obj_sv hp,
      Mma.mloc_eq_iff, Mma.ind]
  have hon := mma_on hp hX hFw hw h1
  obtain ⟨k, e0, he0, hu0, ⟨⟨-, -, h2162⟩, hr0⟩, -⟩ := id hon
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he0).1
  have hrd := mma_rounds hp hX hFw he0 hu0 ⟨hr0, h2162⟩ hk.le hσ
    (fun h => by rw [h] at hlp; cases hlp) (fun h => by rw [h] at hlp; cases hlp)
  obtain ⟨-, -, -, hrR, -⟩ := id hok
  refine ⟨hon, hok, by rw [← hrd]; exact hrR, hcnt, ?_⟩
  rw [threadTime_of_state hσ]
  simp only [time, fragTime, wg1Time, mmaTime, Mma.time, Mma.place_loop hlp, frame, idleBase,
    roleBase, mmaBlk0, loopBase, mmaOff, mmaOrg]
  omega

/-- **The MMA lane at its wait on `dequantReady j`** (pc 2012): it is its CTA's MMA lane, waits
for a use below the CTA's uses of the slot, and is no earlier than `drWait` of that use's
block. -/
theorem mma_drWait (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {c p : Nat} {j : Fin 2} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2012, .wait (mbarLoc L c (.dequantReady j)) p ok acq sc⟩) :
    (∃ k e, X.get (g, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ MmaOn L g e.pc ∧
      0 < ((X.tr g).take k).countP isBar0) ∧
    okPolls (mbarLoc L c (.dequantReady j)) (X.tr g) < V5.ringUses 2 j.val (blocksOf P L c) ∧
    drWait (2 * okPolls (mbarLoc L c (.dequantReady j)) (X.tr g) + j.val) ≤
      V5.Progress.threadTime (timed P L) X g := by
  obtain ⟨d, hE, hl, hw, hL⟩ := mma_loop_end hp hX hFw hn (fun _ h => by cases h)
    ⟨show 1850 ≤ 2012 by omega, show 2012 < 2162 by omega⟩
  have h1 := hE.1
  rcases Mma.ev_wait hl hE with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, hm⟩ | ⟨hs, -⟩ <;>
    rw [hs] at h1 <;> simp only [Mma.Site.pc] at h1 <;> try omega
  obtain ⟨hon, ⟨-, -, -, -, -, hpha, -⟩, hrR, hcnt, ht⟩ := hL (by rw [hs]; rfl)
  rw [hpha] at hm
  obtain ⟨rfl, hj⟩ := Mma.mloc_fam (hm.trans (Mma.ready_loc hp (slot2 d.cnt.toNat)))
  cases MbarFam.dequantReady.inj hj
  have hP := lane4_okPolls hp hX hFw hw (X.tr g).length
    (loc L g (.dequantReady (slot2 d.cnt.toNat)))
  rw [List.take_length, hcnt _ (by simp), Mma.cnt_ready hp] at hP
  simp only [loc] at hP
  rw [hP, ht]
  refine ⟨hon, ?_, ?_⟩ <;>
    simp only [hs, Mma.useAt, V5.ringUses, Mma.ind, slot2, Mma.Site.off, Mma.Site.idx,
      drWait, mmaKv, frame, loopBase, stride, mmaOff] <;>
    split_ifs <;> omega

/-- **The MMA lane at its wait on `soReady j`** (pc 2107): it is its CTA's MMA lane, waits for a
use below the CTA's uses of the slot, and is no earlier than `soWait` of that use's block. -/
theorem mma_soWait (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {c p : Nat} {j : Fin 2} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2107, .wait (mbarLoc L c (.soReady j)) p ok acq sc⟩) :
    (∃ k e, X.get (g, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ MmaOn L g e.pc ∧
      0 < ((X.tr g).take k).countP isBar0) ∧
    okPolls (mbarLoc L c (.soReady j)) (X.tr g) < V5.ringUses 2 j.val (blocksOf P L c) ∧
    soWait (2 * okPolls (mbarLoc L c (.soReady j)) (X.tr g) + j.val) ≤
      V5.Progress.threadTime (timed P L) X g := by
  obtain ⟨d, hE, hl, hw, hL⟩ := mma_loop_end hp hX hFw hn (fun _ h => by cases h)
    ⟨show 1850 ≤ 2107 by omega, show 2107 < 2162 by omega⟩
  have h1 := hE.1
  rcases Mma.ev_wait hl hE with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, hm⟩ <;>
    rw [hs] at h1 <;> simp only [Mma.Site.pc] at h1 <;> try omega
  obtain ⟨hon, ⟨-, -, -, -, -, hpha, -⟩, hrR, hcnt, ht⟩ := hL (by rw [hs]; rfl)
  rw [hpha] at hm
  obtain ⟨rfl, hj⟩ := Mma.mloc_fam (hm.trans (Mma.so_loc hp (slot2 d.cnt.toNat)))
  cases MbarFam.soReady.inj hj
  have hP := lane4_okPolls hp hX hFw hw (X.tr g).length
    (loc L g (.soReady (slot2 d.cnt.toNat)))
  rw [List.take_length, hcnt _ (by simp), Mma.cnt_so hp] at hP
  simp only [loc] at hP
  rw [hP, ht]
  refine ⟨hon, ?_, ?_⟩ <;>
    simp only [hs, Mma.useAt, V5.ringUses, Mma.ind, slot2, Mma.Site.off, Mma.Site.idx,
      soWait, mmaSo, frame, loopBase, stride, mmaOff] <;>
    split_ifs <;> omega

end

/-! ### The winner before its first event of the MMA code -/

/-- The elected lane's first site (every CTA is in the batch): a length load, the trap or the
first query load, at a pc of the MMA code after the election and a place at most `4`. -/
private theorem lead_site (hp : Pre P L m) (d : Mma.D) :
    1853 < (Mma.leadNext P L y d).site.pc ∧ (Mma.leadNext P L y d).site.pc < 2162 ∧
      Mma.place (Mma.leadNext P L y d) ≤ 4 := by
  unfold Mma.leadNext Mma.afterTopk Mma.lensD
  simp only [batch_in hp y, Bool.false_eq_true, ite_false]
  split_ifs <;> simp [Mma.Site.pc, Mma.place, Mma.Site.ord, Mma.Site.inLoop]

/-- **The election's winner** (its event at pc 1853 with its own lane as leader) has an event
of the MMA code after the election (the hypothesis of the lane's producer facts), or its
election is its last event: then it has no `exit` event and its time is at most `electSlot`. -/
theorem mma_wonOn (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {k inst : Nat}
    (hj : X.get (y, k) = some ⟨1853, .elect (2 ^ 32 - 1) inst (PTX.laneOf L y)⟩) :
    (∃ k e, X.get (y, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ MmaOn L y e.pc) ∨
      ((∀ x pc, X.get (y, x) ≠ some ⟨pc, .exit⟩) ∧
        V5.Progress.threadTime (timed P L) X y ≤ electSlot) := by
  have hg := V5.Frame.lt_of_get hX hj
  have hk : k < (X.tr y).length := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨σj, hσj, hJj, hij, hevj, hpcj⟩ := ev_at hp hX hFw hj (fun _ h => by cases h)
  obtain ⟨dj, nj, rfl, -, hEj, hlj, hw⟩ := mma_state hJj hij hevj hpcj
    ⟨show 1850 ≤ 1853 by decide, show 1853 < 2162 by decide⟩
  obtain ⟨hsj, -, -⟩ := Mma.ev_elect hlj hEj
  obtain ⟨h1, h2, h3⟩ := lead_site (y := y) hp dj
  have hn : threadStateAt P L X y (k + 1) = (thread P L y).toMachine.next (some
      (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, dj⟩⟩, nj)) ⟨1853, .elect (2 ^ 32 - 1) inst
        (PTX.laneOf L y)⟩ := by
    rw [threadState_succ (P := P) (L := L) hj, hσj]
    rfl
  -- the election is the last event: no exit
  have hlast : k + 1 = (X.tr y).length → ∀ x pc, X.get (y, x) ≠ some ⟨pc, .exit⟩ :=
    fun hl x pc hx => by
      have := Execution.exit_last hX hg hx
      obtain rfl : x = k := by omega
      rw [hj] at hx
      cases hx
  have hmore : k + 1 < (X.tr y).length → ∃ σ, threadStateAt P L X y (k + 1) =
      some (some σ) ∧ ∃ e, X.get (y, k + 1) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧
        e.pc = (thread P L y).pc σ := fun hl => by
    obtain ⟨e, he⟩ : ∃ e, X.get (y, k + 1) = some e := ⟨_, List.getElem?_eq_getElem hl⟩
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => hnu ⟨(y, k + 1), e.pc, f, by rw [he, ← h]⟩
    obtain ⟨σ, hσ, -, -, -, hpc⟩ := ev_at hp hX hFw he hub
    exact ⟨σ, hσ, e, he, hub, hpc⟩
  cases hn' : (thread P L y).toMachine.next (some (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, dj⟩⟩, nj))
      ⟨1853, .elect (2 ^ 32 - 1) inst (PTX.laneOf L y)⟩ with
  | none =>
    rw [hn'] at hn
    rcases Nat.lt_or_ge (k + 1) (X.tr y).length with hl | hl
    · obtain ⟨σ, hσ, -⟩ := hmore hl
      rw [hn] at hσ
      cases hσ
    have hl : k + 1 = (X.tr y).length := by omega
    refine .inr ⟨hlast hl, ?_⟩
    rw [threadTime_eq_stateAt]
    rw [← hl, hn]
    simp only [Nat.add_sub_cancel, hσj]
    simp [time, fragTime, wg1Time, mmaTime, Mma.time, Mma.place, hsj, Mma.Site.ord,
      Mma.Site.inLoop, electSlot, tmaOrg, idleBase, roleBase]
  | some o =>
    cases o with
    | none => simp [V5.SiteMachine.toMachine, Mma.succ, hsj] at hn'
    | some σ1 =>
      rw [hn'] at hn
      obtain ⟨a, ha, rfl⟩ := sub_step hn' fun a ha => by
        simp only [wg1PartTable, siteTable, SiteFacts.next, wg1Parts, subSites, Mma.sites] at ha
        simp [Mma.succ, hsj] at ha
        subst ha
        simp [subBack, (Mma.lead_post (P := P) (L := L) (g := y) dj).2 _]
      simp only [wg1PartTable, siteTable, SiteFacts.next, wg1Parts, subSites, Mma.sites] at ha
      simp only [Mma.succ, hsj, ↓reduceIte, Option.some.injEq] at ha
      subst ha
      rcases Nat.lt_or_ge (k + 1) (X.tr y).length with hl | hl
      · obtain ⟨σ, hσ, e, he, hub, hpc⟩ := hmore hl
        obtain rfl := Option.some.inj (Option.some.inj (hn.symm.trans hσ))
        have hpc' : e.pc = (Mma.leadNext P L y dj).site.pc := hpc
        exact .inl ⟨k + 1, e, he, hub, ⟨⟨hw, by omega, by omega⟩, by omega⟩⟩
      have hl : k + 1 = (X.tr y).length := by omega
      refine .inr ⟨hlast hl, ?_⟩
      rw [threadTime_of_state (hl ▸ hn)]
      simp only [time, fragTime, wg1Time, mmaTime, Mma.time, electSlot, tmaOrg, idleBase,
        roleBase]
      omega

/-- **The MMA lane that exited has committed to `bar_q_utccp`**, from any event of the MMA code
after the election. -/
theorem mma_qUtExit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k x pc : Nat} {e0 : Event} (he0 : X.get (y, k) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hon : MmaOn L y e0.pc)
    (hx : X.get (y, x) = some ⟨pc, .exit⟩) :
    1 ≤ (X.tr y).countP (V5.Domain.commitsTo (loc L y .qUtccp)) := by
  obtain ⟨⟨hw, -, h2⟩, h1⟩ := hon
  have h3 := mma_exit_full hp hX hFw he0 hu0 ⟨h1, h2⟩ hx (.commit (loc L y .qUtccp)) (by simp)
  have hq : Mma.cntAt (Mma.objs L y) 31 (blocksOf P L (y / L.block)) 0 true
      (.commit (loc L y .qUtccp)) = 1 := by
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.obj_qUt hp, Mma.obj_qk hp, Mma.obj_sv hp,
      Mma.mloc_eq_iff, Mma.ind]
  have hc := lane4_commits hp hX hFw hw x (loc L y .qUtccp)
  have hle : ((X.tr y).take x).countP (MbarRow.commitsTo (loc L y .qUtccp)) ≤
      (X.tr y).countP (MbarRow.commitsTo (loc L y .qUtccp)) := (List.take_sublist _ _).countP_le
  rw [flow_commitsTo]
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end
