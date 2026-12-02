-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Lemmas.V5.Kernel.Bound
import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Protocol.Shared.FinalWitness
public import Kernels.InklingRelDecode.Proof.Common.WorkerRefStep
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Proof.Protocol.Values.KvByte
import Lemmas.Tcgen05.MemFloat
public import Lemmas.V5.Core.Exec
import Lemmas.V5.Core.Values
import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Mma.CoverHist
public import Kernels.InklingRelDecode.Proof.Top.Result.Frame
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Lemmas.Tcgen05.MmaFinishTmemA
public import Lemmas.Tcgen05.TcReadFinishMma
import Lemmas.Step.MmaVisible
import Kernels.InklingRelDecode.Proof.Common.Export.TcLag
import Kernels.InklingRelDecode.Proof.Common.LaunchLane
import Kernels.InklingRelDecode.Proof.Dispatch.Export.Mbar
import Kernels.InklingRelDecode.Proof.Epilogue.Export.BarCap
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
import Kernels.InklingRelDecode.Proof.Loader.Export.BarCap
import Kernels.InklingRelDecode.Proof.Prologue.ValueHist
import Kernels.InklingRelDecode.Proof.Protocol.Bar.Groups
import Kernels.InklingRelDecode.Proof.Protocol.Shared.GlobalInject
import Kernels.InklingRelDecode.Proof.Protocol.Tmem.DataStatic
import Kernels.InklingRelDecode.Proof.Softmax.Export.BarPolls
import Kernels.InklingRelDecode.Proof.Softmax.Export.RescaleData
import Kernels.InklingRelDecode.Proof.Startup.Export.AllocSteps
import Lemmas.V5.NotEvent
import Lemmas.Snoc.SnocAsync
import Lemmas.Tcgen05.TcCollectiveOrdinaryWaiting
import Lemmas.Tcgen05.TcExtend
import Lemmas.Tcgen05.TcMmaSingleLayout
import Lemmas.Tmem.AllocResult
import Lemmas.Tmem.Tmem1Ready
import Lemmas.Tmem.Tmem1ReadyG
import Lemmas.Tmem.TmemPairHistory
public import Kernels.InklingRelDecode.Proof.Common.BarPhasedW
import Kernels.InklingRelDecode.Proof.Common.Time
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
import Lemmas.Protocol.ObjectSource
import Lemmas.Protocol.UnitReachBlocker
import Lemmas.Step.ReadSource
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Protocol.Values.LdSrc
import Kernels.InklingRelDecode.Proof.Softmax.PollStep

/-! ## Top.Bound -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

theorem Bound.terminates {Q L m} (hp : Pre Q L m)
    (hF : ∀ X, Consistent L kernel Assumptions.all m X → Follow Q L X) :
    BoundGoal kernel Assumptions.all L m := by
  obtain ⟨N, bound⟩ := Export.thread_counts hp
  exact terminates_of_count N
    (fun X hX => bound X hX (hF X hX) (fun he => Protocol.Shared.role_bytes hp hX he))
    fun _ hX _ _ ⟨_, he⟩ => (Lib.no_copy hX he).elim

end PTX.Kernels.InklingRelDecode.Proof.Top

end
end

/-! ## Top.Followed -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem followed (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : Follow Q L X :=
  Export.followed hp hX (fun h => Protocol.Shared.role_bytes hp hX h)
    (fun h site => Protocol.Shared.published_counts hp hX h site)

end PTX.Kernels.InklingRelDecode.Proof.Top

end
end

/-! ## Top.Result.Lse -/

section

-- domain: complete
public section

namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

open Protocol.Values

@[expose] noncomputable def Result.lseWord (Q : Params) (r s tok h : Nat) : Value :=
  if rowSum Q r s tok h=0 then (FVal.inf true).toValue .f32 else .float .f32 (lsePart Q r s tok h)

@[expose] def Result.Lse.Words (Q : Params) (L : Launch) (m : Mem0) : Prop :=
  ∀ X, Consistent L kernel Assumptions.all m X → Complete L X → Follow Q L X →
    ∀ r<Q.b, ∀ s<Q.splits, ∀ tok<Q.qLen r, ∀ h<heads,
      StoredWord X (lseLoc Q s (Q.qStart r+tok) h) (Result.lseWord Q r s tok h)

theorem Result.lse {Q L m X mf} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (fin : IsFinal L m X mf) (rest : Result.Lse.Words Q L m) (hc : Complete L X)
    (hf : Follow Q L X) :
    (∀ r<Q.b, ∀ s<Q.splits, ∀ tok<Q.qLen r, ∀ h<heads, rowSum Q r s tok h≠0 →
      memFloat .f32 mf (lseLoc Q s (Q.qStart r+tok) h)=.ok (lsePart Q r s tok h)) ∧
    (∀ r<Q.b, ∀ s<Q.splits, ∀ tok<Q.qLen r, ∀ h<heads, rowSum Q r s tok h=0 →
      ∀ j<4, mf ((lseLoc Q s (Q.qStart r+tok) h).at j)=some (some (negInfByte j))) := by
  constructor
  · intro r hr s hs tok ht h hh nz
    apply memFloat_float
    intro j hj
    have v := final_word hp hX fin rfl (rest X hX hc hf r hr s hs tok ht h hh) j hj
    simp only [Result.lseWord,ite_eq_right nz] at v
    exact v
  · intro r hr s hs tok ht h hh zero j hj
    have v := final_word hp hX fin rfl (rest X hX hc hf r hr s hs tok ht h hh) j hj
    simpa only [Result.lseWord,zero,ite_true,negInfByte] using v

end PTX.Kernels.InklingRelDecode.Proof.Top

end
end

/-! ## Top.Result.Output -/

section

-- domain: complete
public section

namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX.V5.Core (b32)
open PTX

open PTX.Proof Protocol.Values

/-- The zero-block path writes the literal zero word. A nonempty iteration
range stores the f32 result, also when an individual row has no visible key. -/
@[expose] noncomputable def Result.outputWord (Q : Params) (r s tok h d : Nat) : Value :=
  if Q.numIters r s=0 then b32 0 else .float .f32 (oPart Q r s tok h d)

@[expose] def Result.Output.Words (Q : Params) (L : Launch) (m : Mem0) : Prop :=
  ∀ X, Consistent L kernel Assumptions.all m X → Complete L X → Follow Q L X →
    ∀ r<Q.b, ∀ s<Q.splits, ∀ tok<Q.qLen r, ∀ h<heads, ∀ d<headDim,
      StoredWord X (oLoc Q s (Q.qStart r+tok) h d) (Result.outputWord Q r s tok h d)

theorem Result.output {Q L m X mf} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (fin : IsFinal L m X mf) (rest : Result.Output.Words Q L m) (hc : Complete L X)
    (hf : Follow Q L X) :
    ∀ r<Q.b, ∀ s<Q.splits, ∀ tok<Q.qLen r, ∀ h<heads, ∀ d<headDim,
      memFloat .f32 mf (oLoc Q s (Q.qStart r+tok) h d)=.ok (oPart Q r s tok h d) := by
  classical
  intro r hr s hs tok ht h hh d hd
  have bytes := final_word hp hX fin rfl (rest X hX hc hf r hr s hs tok ht h hh d hd)
  by_cases empty : Q.numIters r s=0
  · have none : keys Q r s tok=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k member
      obtain ⟨_,i,hi,_⟩ := (Lib.numIters_spec hp.splitsPos).mp (Finset.mem_filter.mp member).2.1
      omega
    have zero : oPart Q r s tok h d=0 := by simp [oPart,rowSum,none]
    simp only [Result.outputWord,empty,ite_true] at bytes
    rw [zero,memFloat_of_bytes (fmt := .f32) (v := b32 0) (fun _ => rfl) rfl bytes]
    exact V5.Core.valFloat_z0
  · apply memFloat_float
    intro j hj
    have v := bytes j hj
    simp only [Result.outputWord,ite_eq_right empty] at v
    exact v

end PTX.Kernels.InklingRelDecode.Proof.Top

end
end

/-! ## Top.Prog.Steps -/

section

public section

/-! # Consolidated Inkling `Top/Prog/Steps` -/

-- === BarSteps ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX PTX.V5.Progress Protocol

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A lane blocked at a rendezvous of a named barrier steps.** -/
public theorem Prog.bar_steps (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    {g : Nat} (hpd : V5.Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (hw : V5.Progress.BarWait L X g) : V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hmax.1
  have hsafe := hs.2 X hX
  have safe : ¬Race L X := fun h => hsafe (by simp [Unsafe, h])
  have hu := V5.Progress.safe_noUb hsafe
  have nu : ∀ y, NoUbLane X y := fun y => .of_noUb hu y
  have hb : L.block = 256 := hp.block
  obtain ⟨id, cnt, pc, hlen, hlast, -⟩ := hw
  have hget : X.get (g, (X.tr g).length - 1) = some ⟨pc, .bar id cnt .sync⟩ := hlast
  have modlt : g % L.block / 32 < 8 := by
    have := Nat.mod_lt g (show L.block > 0 by omega)
    omega
  obtain ⟨-, r⟩ := Lib.recorded_bar hX hb hget
  rcases r with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, hc, -⟩
  · exact Export.bar1_steps hp hs hmax hf words nu (Bar.one_shape hp) (Bar.one_sources hp hX)
      hpd hrel hlen hlast
  · have hS := Export.barZeroSources hp hX
    by_cases hlt : ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId 0) < 2
    · refine Export.bar0_early_steps hp hs hmax hf nu (Bar.group_sub hp) (Finset.card_range 4)
        (Bar.group_ne hp) Bar.group_target hS (Bar.all_shape hp) hpd hrel hlen hlast
        (Finset.mem_range.mpr (by simp [CtaBarrier.warps, hb]; omega)) ?_ hlt
      intro y j pc' cnt' md hy hc hw hy' ord
      rcases hS (y, j) pc' cnt' ⟨md, hy'⟩ hy with h | ⟨-, -, h⟩
      · exact h
      · exact absurd (ord ▸ h) (by omega)
    · refine Export.bar0_final_steps hp hs hmax hf words nu (Bar.group_sub hp)
        (Finset.card_range 4) (Bar.group_ne hp) Bar.group_target hS (Bar.all_shape hp)
        hpd hrel hlen hlast (by omega) ?_
      intro y y' j j' hy hy' cy cy' hw ⟨pj, mj, gj, oj⟩ ⟨pj', mj', gj', oj'⟩
      obtain rfl := (Lib.recorded_bar hX hb gj).1
      obtain rfl := (Lib.recorded_bar hX hb gj').1
      by_cases low : y % L.block < 128
      · exact Bar.final_ordinal_agree hp hX hf safe (cy.trans cy'.symm) low
          (by omega) gj gj' oj oj'
      · have a := Export.worker_final_c0 hp hX hf words gj oj (by omega)
        have b := Export.worker_final_c0 hp hX hf words gj' oj' (by omega)
        exact a.trans b.symm
  · have hc' : cnt = some 128 := by simpa [BarRow.recCnt, hb] using hc
    subst hc'
    rcases Export.barZeroSources hp hX (g, (X.tr g).length - 1) pc (some 128) ⟨.sync, hget⟩
      hpd.1 with h | ⟨-, hgp, hord⟩
    · cases h
    · have lg : g % L.block < 128 := by
        have h4 : g % L.block / 32 < 4 := Finset.mem_range.mp hgp
        omega
      refine Export.bar0_loop_steps hp hs hmax hf (Bar.group_sub hp) (Finset.card_range 4)
        (Bar.group_ne hp) Bar.group_target (Export.barZeroSources hp hX) (Bar.loop_shape hp)
        hpd hrel hlen hlast hgp ?_ ?_
      · intro y j pc' cnt' md hy hc hw hy' ord
        have ly : y % L.block < 128 := by
          have := Finset.mem_range.mp hw
          omega
        exact (Bar.alpha_agree hp hX hf safe (by rw [hc]) lg ly hget hy' ord.symm).symm
      · intro y hy hc hw hle
        have ly : y % L.block < 128 := by
          have := Finset.mem_range.mp hw
          omega
        exact Bar.loop_lag hp hX hf safe nu hy hc lg ly hget hle

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === BlockAny ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

public theorem Prog.block_any {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hb : e.pc ∈ Lib.blockPcs) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e := by
  by_cases h1 : e.pc < 27
  · exact Startup.Export.block hp hX hf he hu nu h1 hb
  by_cases h2 : e.pc < 574
  · exact Prologue.Export.block hp hX hf he hu nu ⟨by omega, h2⟩ hb
  by_cases h3 : e.pc < 2331
  · exact Softmax.Export.block hp hX hf he hu nu ⟨by omega, h3⟩ hb
  by_cases h4 : 2333 ≤ e.pc ∧ e.pc ≤ 2338 ∨ e.pc = 2557 ∨ e.pc = 2558 ∨ 2853 ≤ e.pc ∧ e.pc ≤ 2854
  · exact Dispatch.Export.block hp hX hf he hu nu h4 hb
  by_cases h5 : 2344 ≤ e.pc ∧ e.pc < 2422
  · exact Loader.Export.block hp hX hf he hu nu h5 hb
  by_cases h6 : 2422 ≤ e.pc ∧ e.pc < 2557
  · exact Mma.Export.block hp hX hf he hu nu h6 hb
  by_cases h7 : 2565 ≤ e.pc ∧ e.pc < 2853
  · exact Epilogue.Export.block hp hX hf he hu nu h7 hb
  exfalso
  simp only [Lib.blockPcs, List.mem_cons, List.not_mem_nil, or_false] at hb
  omega

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === CollSteps ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX PTX.V5.Progress PTX.Tmem.Pair Protocol Protocol.Shared Protocol.Tc

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g h : Nat}

/-- The lanes' earlier collective events are at the same pcs. -/
private theorem same_pcs (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) (sw : SameWarp L g h) (c : Nat) :
    ∀ n < c, ∀ {ix iy ex ey}, X.get (h, ix) = some ex → X.get (g, iy) = some ey →
      isTcColl ex = true → isTcColl ey = true → ((X.tr h).take ix).countP isTcColl = n →
      ((X.tr g).take iy).countP isTcColl = n → ex.pc = ey.pc := by
  intro n _ ix iy ex ey a b ta tb oa ob
  obtain ⟨pa, ka⟩ := ex
  obtain ⟨pb, kb⟩ := ey
  exact tc_same_pc hp hX hf safe (sameWarp_symm sw) a b ta tb (oa.trans ob.symm)

/-- Two lanes of a warp with as many earlier collective events have the same event counts. -/
private theorem same_counts (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) (sw : SameWarp L g h) {t j c : Nat}
    (nuh : Frame5.NoUbBefore X h t) (nug : Frame5.NoUbBefore X g j)
    (oh : ((X.tr h).take t).countP isTcColl = c) (og : ((X.tr g).take j).countP isTcColl = c) :
    (∀ P ∈ Lib.dataPcs, ((X.tr h).take t).countP (fun e => e.pc == P) =
      ((X.tr g).take j).countP (fun e => e.pc == P)) ∧
    tmemOps ((X.tr h).take t) = tmemOps ((X.tr g).take j) := by
  have same := same_pcs hp hX hf safe sw c
  refine ⟨fun P hP => ?_, ?_⟩
  · rw [pc_count_tc hX nuh hP, pc_count_tc hX nug hP]
    refine tc_count_agree (fun e h => by simpa using (Bool.and_eq_true_iff.mp h).2) oh og ?_
    exact ord_same oh.ge og.ge same (fun _ _ tx ty h => by simp [h, tx, ty])
  · refine tc_count_agree (q := isTmemOp) (fun _ h => tmem_tc h) oh og ?_
    exact ord_same oh.ge og.ge same (fun {ix iy ex ey} a b tx ty h => by
      rw [tmem_pc hX a tx, tmem_pc hX b ty, h])

private theorem count_flat {u e} {p : Event → Bool} (get : X.get (g, u) = some e)
    (hp : p e = false) : ((X.tr g).take (u + 1)).countP p = ((X.tr g).take u).countP p := by
  rw [List.take_add_one, show (X.tr g)[u]? = some e from get, Option.toList_some,
    List.countP_append]
  simp [hp]

/-- **The lane at the O load of a rescale and a lane that decided the other way** cannot have the
same earlier collective events. -/
private theorem no_dissent (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) (sw : SameWarp L g h) (nuh : NoUbLane X h)
    {j t c : Nat} {k : Kind} (gx : X.get (g, j) = some ⟨2260, k⟩) (tcx : isTcColl ⟨2260, k⟩ = true)
    (og : ((X.tr g).take j).countP isTcColl = c) (oh : ((X.tr h).take t).countP isTcColl = c)
    (dis : Lib.Dissent L X g j h t) : False := by
  have uni : ∀ {x kx ax bx cx rx okx}, X.get (x, kx) = some ⟨2255, .shfl .bfly ax bx cx rx okx⟩ →
      x % L.block < 128 → Uniform L X (x / L.block) (barOrdinal X x kx) := fun gs lane =>
    rescale_agree hp hX hf safe gs (fun _ => nofun) (by show Lib.afterFinal 2255 = 0; decide)
      (by show Lib.finalSync 2255 = false; decide) lane
  have lx := Export.tc_data_lane hp hX hf gx tcx
  have ly : h % L.block < 128 := by have := sw.2; omega
  rcases dis with ⟨v, a, b, c', r, ok, gv, skip, bars⟩ | ⟨u, kd, gu, ord⟩
  · obtain ⟨ux, ax, bx, cx, rx, okx, hux, gsx, skipF, cntx⟩ :=
      Softmax.Export.ldO_source hp hX gx (tc_false tcx)
    have uniX := uni gsx lx
    have uniY := uni gv ly
    have agree := decision_agree hp hX hf safe gsx gv lx ly sw.1.2.2.symm
      (by simp only [barOrdinal]; omega)
      (fun h' ch lh n' lt => uniX h' g ch lh rfl lx n' (by simp only [barOrdinal] at lt ⊢; omega))
      (fun h' ch lh n' lt => uniY h' h ch lh rfl ly n' (by simp only [barOrdinal] at lt ⊢; omega))
    rw [skipF, skip] at agree
    exact Bool.noConfusion agree
  · have tcu : isTcColl ⟨2329, kd⟩ = true := by
      rw [Lib.tcColl_event hX gu (nuh.kind gu)]
      simp [Lib.dataPcs]
    obtain ⟨jc, ec, hjc, gc, tcc, occ⟩ := exists_nthEv (X := X) (p := isTcColl) (g := g) (k := j)
      (n := c - 1) (by omega)
    obtain ⟨pe, ke⟩ := ec
    have pc : pe = 2329 := (same_pcs hp hX hf safe sw c (c - 1) (by omega) gu gc tcu tcc
      (by omega) occ).symm
    subst pc
    have nub := Frame5.noUbBefore_of_get hX gx
    have len : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp gx).1
    rcases Nat.lt_or_ge (jc + 1) j with lt1 | ge1
    · obtain ⟨e1, g1⟩ : ∃ e, X.get (g, jc + 1) = some e :=
        ⟨_, List.getElem?_eq_getElem (show jc + 1 < (X.tr g).length by omega)⟩
      obtain ⟨p1, nxt⟩ := Export.after_waitStO hp hX hf gc (tc_false tcc) g1 (nub _ lt1 _ g1)
      have tc1 : isTcColl e1 = false := by
        rw [Lib.tcColl_event hX g1 (nub _ lt1 _ g1)]
        cases hm : isTmemOp e1
        · simp [p1, Lib.dataPcs]
        · have := Export.tmem_event_pc hX g1 hm
          simp [Lib.resPcs, p1] at this
      obtain ⟨e2, g2⟩ : ∃ e, X.get (g, jc + 2) = some e :=
        ⟨_, List.getElem?_eq_getElem (show jc + 2 < (X.tr g).length by omega)⟩
      rcases Nat.lt_or_ge (jc + 2) j with lt2 | ge2
      · have p2 := nxt e2 g2 (nub _ lt2 _ g2)
        have tc2 : isTcColl e2 = true := by
          rw [Lib.tcColl_event hX g2 (nub _ lt2 _ g2), p2]
          simp [Lib.dataPcs]
        have a1 := V5.Core.countP_take_succ (p := isTcColl) gc tcc
        have a2 := count_flat (p := isTcColl) g1 tc1
        have := nthEv_unique (p := isTcColl) gx tcx g2 tc2 (by
          rw [show jc + 2 = jc + 1 + 1 from rfl, a2, a1]
          omega)
        omega
      · obtain rfl : j = jc + 2 := by omega
        have p2 := nxt _ gx (tc_false tcx)
        change 2260 = 1009 at p2
        omega
    · obtain rfl : j = jc + 1 := by omega
      have := (Export.after_waitStO hp hX hf gc (tc_false tcc) gx (tc_false tcx)).1
      change 2260 = 999 at this
      omega

/-- **A lane with at most the collective events of the waiting lane is no later than it**, and
strictly earlier when its event is not collective or it has made fewer. -/
private theorem lag_gen (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) (hg : g < L.threads) (hh : h < L.threads)
    (sw : SameWarp L g h) (nug : NoUbLane X g) (nuh : NoUbLane X h) {j k t : Nat}
    (hk : X.TcK (g, j) k) (ht : t ≤ (X.tr h).length) (hal : Export.TcAlive Q L X h t)
    (hc : ((X.tr h).take t).countP isTcColl ≤ k) :
    timeAt (scheduleV Q L) X h t ≤ timeAt (scheduleV Q L) X g j ∧
    (∀ e, X.get (h, t) = some e → isTcColl e = false →
      timeAt (scheduleV Q L) X h t < timeAt (scheduleV Q L) X g j) ∧
    (((X.tr h).take t).countP isTcColl < k →
      timeAt (scheduleV Q L) X h t < timeAt (scheduleV Q L) X g j) := by
  obtain ⟨⟨⟨pc, kd⟩, he, tc⟩, hjk⟩ := hk
  have hjk : ((X.tr g).take j).countP isTcColl = k := hjk
  obtain ⟨jE, eE, hjE, gE, tcE, oE, strict⟩ : ∃ jE eE, jE ≤ j ∧ X.get (g, jE) = some eE ∧
      isTcColl eE = true ∧ ((X.tr g).take jE).countP isTcColl =
        ((X.tr h).take t).countP isTcColl ∧
      (((X.tr h).take t).countP isTcColl < k → jE < j) := by
    by_cases hck : ((X.tr h).take t).countP isTcColl = k
    · exact ⟨j, ⟨pc, kd⟩, le_rfl, he, tc, hjk.trans hck.symm, by omega⟩
    · obtain ⟨jE, eE, hlt, gE, tcE, oE⟩ := exists_nthEv (X := X) (p := isTcColl) (g := g)
        (k := j) (n := ((X.tr h).take t).countP isTcColl) (by omega)
      exact ⟨jE, eE, hlt.le, gE, tcE, oE, fun _ => hlt⟩
  obtain ⟨vp, vt⟩ := same_counts hp hX hf safe sw (nuh.before t) (nug.before jE) rfl oE
  have mono : timeAt (scheduleV Q L) X g jE ≤ timeAt (scheduleV Q L) X g j ∧
      (jE < j → timeAt (scheduleV Q L) X g jE < timeAt (scheduleV Q L) X g j) := by
    rcases Nat.lt_or_ge jE j with lt | ge
    · obtain ⟨pE, kE⟩ := eE
      have := Export.tc_time_lt hp hX hf nug hg gE he tcE tc lt
      exact ⟨this.le, fun _ => this⟩
    · obtain rfl : jE = j := le_antisymm hjE ge
      exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
  obtain ⟨pE, kE⟩ := eE
  rcases Export.tc_lag_at hp hX hf nuh hg hh sw gE tcE ht hal vp vt with ⟨l1, l2⟩ | ⟨p2260, dis⟩
  · exact ⟨l1.trans mono.1, fun e he' nc => (l2 e he' nc).trans_le mono.1,
      fun lt => l1.trans_lt (mono.2 (strict lt))⟩
  · subst p2260
    exact (no_dissent hp hX hf safe sw nuh gE tcE oE rfl dis).elim

/-- **A lane of the warp with at most the collective events of a waiting lane is no later than
its event.** -/
public theorem Prog.tc_lag (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) (hu : ¬ HasUb X) {g h j k : Nat} (hg : g < L.threads)
    (hh : h < L.threads) (sw : SameWarp L g h) (hk : X.TcK (g, j) k)
    (hle : (X.tr h).countP isTcColl ≤ k) :
    threadTime (scheduleV Q L) X h ≤ timeAt (scheduleV Q L) X g j := by
  have lag := fun {t : Nat} => lag_gen hp hX hf safe hg hh sw (.of_noUb hu g) (.of_noUb hu h) hk
    (t := t)
  rw [threadTime_eq_timeAt]
  rcases Export.tc_time_cases hf hh (X.tr h).length with hal | h0 | ⟨hpos, hal, hteq⟩
  · exact (lag le_rfl hal (by rwa [List.take_length])).1
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨-, l2, l3⟩ := lag (by omega) hal (
      (le_trans (List.take_sublist _ _).countP_le hle))
    obtain ⟨ev, gev⟩ : ∃ ev, X.get (h, (X.tr h).length - 1) = some ev :=
      ⟨_, List.getElem?_eq_getElem (show (X.tr h).length - 1 < (X.tr h).length by omega)⟩
    rw [hteq]
    by_cases tcl : isTcColl ev = true
    · have step := V5.Core.countP_take_succ (p := isTcColl) gev tcl
      rw [Nat.sub_add_cancel hpos, List.take_length] at step
      have := l3 (by omega)
      omega
    · have := l2 ev gev (by simpa using tcl)
      omega


/-- **A lane waiting at a collective `tcgen05` event steps**: the lanes of its warp that have not
made it are no later, and its clock rises after it. -/
public theorem Prog.tc_steps (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X) {g : Nat}
    (hpd : V5.Frame.Pending L X g) (hrel : ¬ Step.Released L X g) (hw : V5.Progress.TcWait L X g) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hmax.1
  have hsafe := hs.2 X hX
  have safe : ¬Race L X := fun h => hsafe (by simp [Unsafe, h])
  have hu : ¬ HasUb X := V5.Progress.safe_noUb hsafe
  refine Export.tc_steps hp hs hmax hf (fun {g h j k} hg hh sw hk hle => ?_)
    (fun {g j k} hg hk => ?_) hpd hrel hw
  · exact Prog.tc_lag hp hX hf safe hu hg hh sw hk hle
  · obtain ⟨⟨⟨pc, kd⟩, he, tc⟩, -⟩ := hk
    exact Export.tc_after hp hX hf hg he tc
end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === TmemBlocked ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem kind_ne {e : Event} {i : EvId} (hnu : ¬ HasUb X) (he : X.get i = some e) :
    ∀ u, e.kind ≠ .ub u := by
  intro u hk
  apply hnu
  obtain ⟨pc, k⟩ := e
  simp only at hk
  subst hk
  exact ⟨i, pc, u, he⟩

/-- **A lane whose allocation is performed but not published steps**: lane 0 of its warp is
at the store, earlier. -/
public theorem Prog.publish_steps (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hFw : Follow Q L X) {g pc n : Nat}
    {grp : CtaGroup} {dst : Option Loc} (hg : V5.Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (he : X.get (g, (X.tr g).length - 1) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩)
    (hperf : Tmem.Pair.Performed L X (g, (X.tr g).length - 1)) (hl : PTX.laneOf L g ≠ 0)
    (hmiss : ¬ ∃ store out, Tmem.Pair.AllocResult L X store (g, (X.tr g).length - 1) out) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hmax.1
  have hnu := V5.Progress.safe_noUb (hs.2 X hX)
  obtain ⟨cta, r, hr, lane, hlane⟩ := hperf
  have hv := ((hX.tmemPair.1 cta).1 r hr).2.2
  have hlen : 0 < (X.tr g).length := by
    have := (List.getElem?_eq_some_iff.mp
      (show (X.tr g)[(X.tr g).length - 1]? = some _ from he)).1
    omega
  have hget := hv.2.2.1 lane
  rw [hlane, he] at hget
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hget
  obtain ⟨rfl, rfl, rfl, hact⟩ := hget
  have hl0 := hv.2.2.1 0
  rw [← hact] at hl0
  have hprop := Tmem.Pair.WarpRequest.event_props hv 0
  have hlt := hprop.2.2
  have hzero : PTX.laneOf L (r.own.event L 0).1 = 0 := by
    have hwl : r.own.warp * 32 < L.block := by have := hv.2.1; omega
    simp only [PTX.laneOf, Tmem.Pair.WarpRequest.event, Fin.val_zero, Nat.add_zero]
    rw [Nat.mul_comm r.own.cta, Nat.mul_add_mod, Nat.mod_eq_of_lt hwl]
    simp
  have hcta : (r.own.event L 0).1 / L.block = r.own.cta := hprop.1
  have hll := (List.getElem?_eq_some_iff.mp hl0).1
  by_cases hlater : (r.own.event L 0).2 + 1 < (X.tr (r.own.event L 0).1).length
  · exfalso
    have hst : X.get ((r.own.event L 0).1, (r.own.event L 0).2 + 1) = some _ :=
      List.getElem?_eq_getElem hlater
    obtain ⟨bytes, hs'⟩ := Startup.Export.alloc_next_wr hp hX hFw hl0 hzero hst
      (kind_ne hnu hst)
    obtain ⟨-, -, hdst, -⟩ := Startup.Export.alloc_event hp hX hFw hl0
    rw [hs'] at hst
    have hres := Tmem.Pair.AllocResult.of_warpRequest hv hact.symm hdst rfl hcta hst lane
    rw [hlane] at hres
    exact hmiss ⟨_, _, hres⟩
  · have hsw : SameWarp L (r.own.event L 0).1 g := by
      have := Tmem.Pair.WarpRequest.event_sameWarp hv 0 lane
      rwa [hlane] at this
    have hlast : (r.own.event L 0).2 + 1 = (X.tr (r.own.event L 0).1).length := by omega
    have hph : V5.Frame.Pending L X (r.own.event L 0).1 := by
      refine ⟨hlt, V5.Progress.not_canceled_of_peer hX hg.1 (List.ne_nil_of_length_pos hlen)
        (V5.Progress.cluster_of_sameWarp (sameWarp_symm hsw)), fun _ hExit => ?_⟩
      have h1 := V5.Progress.exit_get hExit
      rw [show (X.tr (r.own.event L 0).1).length - 1 = (r.own.event L 0).2 by omega] at h1
      rw [show X.get ((r.own.event L 0).1, (r.own.event L 0).2) = _ from hl0] at h1
      cases h1
    exact V5.Progress.earlier_steps hmax hrel hph (Startup.Export.alloc_earlier hp hX hFw hl0
      hlast.symm hzero he (by omega) hl)

/-- **A Tensor Memory operation not performed, whose warp's lanes have all made it, is recorded**:
a counted extension. -/
public theorem Prog.tmem_ext (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow Q L X) {g pc : Nat}
    {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request} (hg : g < L.threads)
    (he : X.get (g, (X.tr g).length - 1) = some ⟨pc, .tc (.resource grp dst act)⟩)
    (hperf : ¬ Tmem.Pair.Performed L X (g, (X.tr g).length - 1))
    (hall : ∀ h, h < L.threads → SameWarp L g h →
      ∃ j, X.TcK (h, j) (((X.tr g).take ((X.tr g).length - 1)).countP isTcColl)) :
    ∃ Y, Consistent L kernel Assumptions.all m Y ∧ X.le Y ∧ X.size L < Y.size L := by
  have hto := Export.tmem_ops hp hX hFw
  have hk : X.TcK (g, (X.tr g).length - 1)
      (((X.tr g).take ((X.tr g).length - 1)).countP isTcColl) := ⟨⟨_, he, rfl⟩, rfl⟩
  have hsafe := hs.2 X hX
  obtain ⟨c, r, hR⟩ := Tmem.One.entry_readyG hX hto hp.launchValid.1
    (fun h => hsafe (by simp [Unsafe, h])) hg he hperf hk hall
  obtain ⟨Y, hY, hle, hsize, -⟩ := Step.entry_counted hX hR
    (Lib.assumptions_step.wfQuiet.quiet hX Tmem.Pair.le_recordEntry rfl
      (Execution.quietExt_of_tr rfl))
  exact ⟨Y, hY, hle, hsize⟩

/-- **A Tensor Memory operation other than an allocation, whose warp's lanes have all made it,
is released or recorded.** -/
public theorem Prog.tmem_rel_or_ext (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow Q L X) {g pc : Nat}
    {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request} (hg : g < L.threads)
    (he : X.get (g, (X.tr g).length - 1) = some ⟨pc, .tc (.resource grp dst act)⟩)
    (hna : ∀ n, act ≠ .alloc n)
    (hall : ∀ h, h < L.threads → SameWarp L g h →
      ∃ j, X.TcK (h, j) (((X.tr g).take ((X.tr g).length - 1)).countP isTcColl)) :
    Step.Released L X g ∨ ∃ Y, Consistent L kernel Assumptions.all m Y ∧ X.le Y ∧
      X.size L < Y.size L := by
  by_cases hperf : Tmem.Pair.Performed L X (g, (X.tr g).length - 1)
  · left
    have hto := Export.tmem_ops hp hX hFw
    exact ⟨fun _ _ hget _ => by
      rw [he] at hget
      cases hget
      exact Tmem.Pair.ReturnReady.ready hX.tmemPair he
        ⟨hperf, fun _ => Tmem.One.covered_of_performed hX hto hperf⟩
        fun n hn _ => absurd hn (hna n)⟩
  · exact .inr (Prog.tmem_ext hp hs hX hFw hg he hperf hall)

/-- **A lane blocked at a Tensor Memory resource operation steps**, by the collective class. -/
public theorem Prog.tmem_steps (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hFw : Follow Q L X)
    {g : Nat} (hpd : V5.Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (h : V5.Progress.TmemWait L X g) : V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hmax.1
  have hto := Export.tmem_ops hp hX hFw
  obtain ⟨pc, grp, dst, act, he, hnr⟩ := h
  have hlen : 0 < (X.tr g).length := by
    have := (List.getElem?_eq_some_iff.mp
      (show (X.tr g)[(X.tr g).length - 1]? = some _ from he)).1
    omega
  by_cases hperf : Tmem.Pair.Performed L X (g, (X.tr g).length - 1)
  · have hm : ∃ n, act = .alloc n ∧ PTX.laneOf L g ≠ 0 ∧
        ¬ ∃ store out, Tmem.Pair.AllocResult L X store (g, (X.tr g).length - 1) out := by
      by_contra hn
      refine hnr (Tmem.Pair.ReturnReady.ready hX.tmemPair he
        ⟨hperf, fun _ => Tmem.One.covered_of_performed hX hto hperf⟩ fun n hna hl => ?_)
      by_contra hmiss
      exact hn ⟨n, hna, hl, hmiss⟩
    obtain ⟨n, rfl, hl, hmiss⟩ := hm
    exact Prog.publish_steps hp hs hmax hFw hpd hrel he hperf hl hmiss
  · have hk : X.TcK (g, (X.tr g).length - 1)
        (((X.tr g).take ((X.tr g).length - 1)).countP isTcColl) := ⟨⟨_, he, rfl⟩, rfl⟩
    by_cases hall : ∀ h, h < L.threads → SameWarp L g h →
        ∃ j, X.TcK (h, j) (((X.tr g).take ((X.tr g).length - 1)).countP isTcColl)
    · obtain ⟨Y, hY, hle, hsize⟩ := Prog.tmem_ext hp hs hX hFw hpd.1 he hperf hall
      exact .inl ⟨Y, hY, hle, hsize⟩
    · exact Prog.tc_steps hp hs hmax hFw hpd hrel ⟨_, hlen, hk, hall⟩

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === Blocked ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX PTX.V5.Progress

private theorem async_free : V5.checkSliceExcludes kernel.code (· == .asyncWait) = true := by
  decide +kernel

private theorem bulk_free : V5.checkSliceExcludes kernel.code (· == .bulkWait) = true := by
  decide +kernel

/-- Only four kinds of recorded last event can block a pending Inkling thread. -/
public theorem Prog.blocked_kind {Q L m X g} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (pending : V5.Frame.Pending L X g)
    (blocked : ¬ Step.Released L X g) :
    RegWait L X g ∨ TmemWait L X g ∨ BarWait L X g ∨ TcWait L X g := by
  have hw : ∀ pc n, X.get (g,(X.tr g).length-1) ≠ some ⟨pc,.asyncWait n⟩ := fun _ n he =>
    V5.not_event_of_code hX (pred := fun k => ∃ n, k = .asyncWait n) async_free
      (fun _ ⟨_,h⟩ => by cases h)
      (fun c _ hin ⟨_,hk⟩ => by subst hk; cases c <;> first | rfl | exact hin.elim)
      he ⟨n,rfl⟩
  rcases thread_cases hX pending.1 hw blocked with h | h | h | h | h | h | h
  · obtain ⟨_,_,he,_⟩ := h
    exact (Lib.noClusterEvent hX he).elim
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · obtain ⟨_,_,_,he,_⟩ := h
    cases (Lib.recorded_bar hX hp.block he).1
  · obtain ⟨_,mode,n,he,_⟩ := h
    exact (V5.not_event_of_code hX (pred := fun k => ∃ mode n, k = .bulkWait mode n) bulk_free
      (fun _ ⟨_,_,h⟩ => by cases h)
      (fun c _ hin ⟨_,_,hk⟩ => by subst hk; cases c <;> first | rfl | exact hin.elim)
      he ⟨mode,n,rfl⟩).elim

/-- **A lane blocked at a register request, a Tensor Memory resource operation, a named barrier
or a collective `tcgen05` event steps.** -/
public theorem Prog.named {Q L m} (hp : Pre Q L m) : Prog.Named Q L m := by
  intro hs X hm hf g hpd hrel hw
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hm.1 h
  rcases hw with hw | hw | hw | hw
  · exact reg_steps hp hs hm hf words hpd hrel hw
  · exact Prog.tmem_steps hp hs hm hf hpd hrel hw
  · exact Prog.bar_steps hp hs hm hf words hpd hrel hw
  · exact Prog.tc_steps hp hs hm hf hpd hrel hw

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === Mate ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

variable {L : Launch} {m : Mem0} {X : Execution} {x y : Nat}

/-- A blocking event of a lane is ready when the lane has a later event or is released. -/
public theorem Prog.ready_of_count (hX : Consistent L kernel Assumptions.all m X) {j : Nat}
    {e : Event} (hj : X.get (x, j) = some e) (hb : e.kind.resume = .blocking false)
    (hrel : Step.Released L X x) : Ready L X (x, j) := by
  have hl : j < (X.tr x).length := (List.getElem?_eq_some_iff.mp hj).1
  rcases Nat.lt_or_ge (j + 1) (X.tr x).length with h1 | h1
  · refine hX.dependency.ready _ ?_
    simp only [Returned, hj]
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp_all [Kind.resume]
  · obtain rfl : j = (X.tr x).length - 1 := by omega
    exact hrel.ready _ _ hj hb

/-- **A lane with a barrier event that has made no fewer events on the barrier than a released
lane of its warp is released.** -/
public theorem Prog.mate_bar (hX : Consistent L kernel Assumptions.all m X) (hb : L.block = 256)
    (hsw : SameWarp L x y) {id pc : Nat} {c : Option Nat}
    (hy : X.get (y, (X.tr y).length - 1) = some ⟨pc, .bar id c .sync⟩)
    (hn : ((X.tr y).take ((X.tr y).length - 1)).countP (Execution.isBarId id) <
      (X.tr x).countP (Execution.isBarId id))
    (hrel : Step.Released L X x) : Step.Released L X y := by
  obtain ⟨j, ex, hj, hq, ho⟩ := NamedBar.exists_ordinal (Execution.isBarId id) (X.tr x) hn
  obtain ⟨px, kx⟩ := ex
  have hex : X.get (x, j) = some ⟨px, kx⟩ := hj
  have hkx : ∃ cx mx, kx = .bar id cx mx := by
    simp only [Execution.isBarId] at hq
    cases kx <;> simp at hq
    case bar id' cx mx => exact ⟨cx, mx, by rw [hq]⟩
  obtain ⟨cx, mx, rfl⟩ := hkx
  obtain ⟨rfl, -⟩ := Lib.recorded_bar hX hb hex
  have rdy := Prog.ready_of_count hX hex rfl hrel
  have hnx : ∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩ := by
    intro k pc' hk
    have := Execution.exit_last hX hsw.1.2.1 hk
    have hl : k = (X.tr y).length - 1 := by omega
    rw [hl, hy] at hk
    cases hk
  have := bar_ready_lane hX hsw.1.1 hsw hex rdy hy (by simpa using ho.symm) hnx
  exact ⟨fun _ _ hget _ => by rw [hy] at hget; cases hget; exact this⟩

/-- **A released event's lanes**: every lane of its warp has made the event of its ordinal. -/
public theorem Prog.tc_all {j k pc : Nat} {t : TcKind} (hsw : SameWarp L x y)
    (he : X.get (x, j) = some ⟨pc, .tc t⟩) (hc : isTcColl ⟨pc, .tc t⟩ = true)
    (hk : X.TcK (x, j) k) (hr : Ready L X (x, j)) :
    ∀ h, h < L.threads → SameWarp L y h → ∃ j', X.TcK (h, j') k := by
  intro h' _ hw'
  have hw : SameWarp L h' x := sameWarp_symm (Step.sameWarp_trans hsw hw')
  obtain ⟨z, -, i, rfl, hi⟩ := hr (.node _) (tcNeed_mem he hc
    (mem_warpLanes_of_sameWarp hw))
  exact ⟨i, hk.2 ▸ hi⟩
end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === WarpRel ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A pending lane whose machine stopped is released.** -/
public theorem Prog.warp_dead (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hm : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X) {P : Nat → Prop} :
    WarpDead Q L X P := by
  intro y _ hpd hgone
  by_contra hr
  have hX := hm.1
  have nu : NoUbLane X y := .of_noUb (V5.Progress.safe_noUb (hs.2 X hX)) y
  have hlen : 0 < (X.tr y).length := by
    by_contra h0
    exact hr (V5.Progress.released_nil (List.length_eq_zero_iff.mp (by omega)))
  obtain ⟨e, he⟩ : ∃ e, X.get (y, (X.tr y).length - 1) = some e :=
    ⟨_, List.getElem?_eq_getElem (show (X.tr y).length - 1 < (X.tr y).length by omega)⟩
  have hblk : ¬ V5.Progress.Unblocking e.kind := fun hu =>
    hr (V5.Progress.released_of_unblocking he hu)
  have hbpc := Lib.blocked_pc hX he (nu.kind he) hblk
  refine (Prog.block_any hp hX hf he (nu.kind he) (nu.before _) hbpc).2.1 ?_
  unfold Lib.StateGone
  rw [Nat.sub_add_cancel hlen]
  exact hgone


/-- **A mate of a released lane is released, or an extension is counted.** -/
public theorem Prog.warp_rel (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hm : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X) {P : Nat → Prop} :
    WarpRel Q L m X P := by
  intro x y σ σ' hx hy hsw hσ hcx hσ' hcy hn hpre hrel
  by_contra hno
  have hr : ¬ Step.Released L X y := fun h => hno (.inl h)
  have hX := hm.1
  have hsafe := hs.2 X hX
  have hu0 : ¬ HasUb X := V5.Progress.safe_noUb hsafe
  have safe : ¬ Race L X := fun h => hsafe (by simp [Unsafe, h])
  have nu : ∀ z, NoUbLane X z := fun z => .of_noUb hu0 z
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have hyt : y < L.threads := hsw.1.2.1
  have hxt : x < L.threads := hsw.1.1
  have hlen : 0 < (X.tr y).length := by
    by_contra h0
    exact hr (V5.Progress.released_nil (List.length_eq_zero_iff.mp (by omega)))
  have hk1 : (X.tr y).length - 1 + 1 = (X.tr y).length := Nat.sub_add_cancel hlen
  obtain ⟨e, he⟩ : ∃ e, X.get (y, (X.tr y).length - 1) = some e :=
    ⟨_, List.getElem?_eq_getElem (show (X.tr y).length - 1 < (X.tr y).length by omega)⟩
  have hblk : ¬ V5.Progress.Unblocking e.kind := fun hu =>
    hr (V5.Progress.released_of_unblocking he hu)
  have hue := (nu y).kind he
  have hbpc := Lib.blocked_pc hX he hue hblk
  obtain ⟨⟨σ0, hσ0, hnc⟩, -, hpair⟩ := Prog.block_any hp hX hf he hue ((nu y).before _) hbpc
  have hpp := hpair _ ⟨σ', by rw [hk1]; exact hσ', hcy, rfl⟩
  have hσ0F : V5.Frame.stateAt (scheduleV Q L).code X y ((X.tr y).length - 1) =
      some (some σ0) := hσ0
  have hlt := hpre _ hk1 hσ0F hnc
  have clash : V5.Progress.threadTime (scheduleV Q L) X x ≤
      timeAt (scheduleV Q L) X y ((X.tr y).length - 1) → False := fun h => by
    rw [V5.Progress.threadTime_of hσ] at h
    simp only [timeAt, hσ0F] at h
    omega
  have rel_of_ready : Ready L X (y, (X.tr y).length - 1) → False := fun rdy =>
    hr ⟨fun _ _ hget _ => by rw [he] at hget; cases hget; exact rdy⟩
  have tcInfo : (∃ id cnt md, e.kind = .bar id cnt md) ∨
      ∃ pc tk, e = ⟨pc, .tc tk⟩ ∧ isTcColl e = true := by
    rcases Lib.pairs_kind hX he hue hblk hpp with b | ⟨grp, dst, act, hk⟩ | hd
    · exact .inl b
    · obtain ⟨pc, kd⟩ := e
      simp only at hk
      subst hk
      exact .inr ⟨pc, _, rfl, by simp [isTcColl]⟩
    · obtain ⟨pc, kd⟩ := e
      cases kd <;> simp [V5.Domain.isTcData] at hd
      case tc tk => exact .inr ⟨pc, tk, rfl, by cases tk <;> simp_all [isTcColl]⟩
  rcases tcInfo with ⟨id, cnt, md, hkind⟩ | ⟨pc, tk, rfl, htc⟩
  · -- a barrier
    obtain ⟨pc, kd⟩ := e
    simp only at hkind
    subst hkind
    obtain ⟨rfl, hcls⟩ := Lib.recorded_bar hX hp.block he
    by_cases hle : (X.tr x).countP (Execution.isBarId id) ≤
        ((X.tr y).take ((X.tr y).length - 1)).countP (Execution.isBarId id)
    · refine absurd ?_ clash
      rcases hcls with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, hfull⟩ | ⟨rfl, hcnt, hhalf⟩
      · exact (Export.bar1_lag hp hX hf words hxt (nu x) he hle).2
      · have full : ∀ q ∈ Lib.pairs, q.1 ∈ BarRow.fullZeroSites → q.1 = 14 ∧ q.2 = 17 := by
          decide +kernel
        obtain ⟨rfl, h17⟩ := full _ hpp hfull
        have two :=
          Startup.Export.bars_shfl hp hX (nu y) ⟨σ', hσ', h17⟩
        have step := V5.Core.countP_take_succ (p := Execution.isBarId 0) he
          (by simp [Execution.isBarId])
        rw [hk1, List.take_length] at step
        exact (Export.bar0_early_lag hp hX hf he
          (show ((X.tr y).take ((X.tr y).length - 1)).countP (Execution.isBarId 0) < 2 by omega)
          hxt (nu x) hle).2
      · have hc' : cnt = some 128 := by simpa [BarRow.recCnt, hp.block] using hcnt
        subst hc'
        rcases Export.barZeroSources hp hX (y, (X.tr y).length - 1) pc (some 128) ⟨.sync, he⟩
          hyt with h | ⟨-, hgp, -⟩
        · cases h
        · have h4 : y % L.block / 32 < 4 := Finset.mem_range.mp hgp
          have lg : y % L.block < 128 := by omega
          have hw := hsw.2
          have lx : x % L.block < 128 := by omega
          exact (Protocol.Bar.loop_lag hp hX hf safe nu hxt hsw.1.2.2 lg lx he hle).2
    · exact hr (Prog.mate_bar hX hp.block hsw he (by omega) hrel)
  · -- a warp-collective `tcgen05` event
    have hk : X.TcK (y, (X.tr y).length - 1)
        (((X.tr y).take ((X.tr y).length - 1)).countP isTcColl) := ⟨⟨_, he, htc⟩, rfl⟩
    by_cases hle : (X.tr x).countP isTcColl ≤ ((X.tr y).take ((X.tr y).length - 1)).countP isTcColl
    · exact absurd (Prog.tc_lag hp hX hf safe hu0 hyt hxt (sameWarp_symm hsw) hk hle) clash
    obtain ⟨j, ex, hj, hq, ho⟩ := NamedBar.exists_ordinal isTcColl (X.tr x)
      (show ((X.tr y).take ((X.tr y).length - 1)).countP isTcColl < (X.tr x).countP isTcColl
        by omega)
    obtain ⟨px, tkx, rfl⟩ := isTcColl_tc hq
    have hxj : X.get (x, j) = some ⟨px, .tc tkx⟩ := hj
    have hkx : X.TcK (x, j) _ := ⟨⟨_, hxj, hq⟩, ho⟩
    have rdy := Prog.ready_of_count hX hxj
      (by cases tkx <;> simp_all [isTcColl, Kind.resume, TcKind.resume]) hrel
    have hall := Prog.tc_all hsw hxj hq hkx rdy
    have data : (∀ grp dst act, tk ≠ .resource grp dst act) → False := fun ht =>
      rel_of_ready (V5.Progress.tc_ready_of_done (e := (y, (X.tr y).length - 1)) hyt he ht hk hall)
    cases tk with
    | resource grp dst act =>
      have hto := Export.tmem_ops hp hX hf
      have shape := (hto.event hyt he).2.2
      have hres : pc ∈ Lib.resPcs := Export.tmem_event_pc hX he (by simp [Tmem.Pair.isTmemOp])
      have p15 : pc = 15 := by
        have : ∀ q ∈ Lib.pairs, q.1 ∈ Lib.resPcs → q.1 = 15 := by decide
        exact this _ hpp hres
      have ops := (Export.tc_tmem hp hX hf he htc).2.2.1 p15
      have hna : ∀ n, act ≠ .alloc n := fun n h => by
        rw [ops] at shape
        subst h
        simp [Tmem.Pair.TmemShape] at shape
      rcases Prog.tmem_rel_or_ext hp hs hX hf hyt he hna hall with h | h
      · exact hr h
      · exact hno (.inr h)
    | _ => exact data (by simp)

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === Tc ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Every MMA layout is injective**: the issues are one-CTA (`qkDesc`, `pvDesc`). -/
public theorem Prog.layoutInjective (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) : TcMma.LayoutInjective X := by
  intro i d s acc mask ⟨pc, he⟩ row col row' col' cell h h'
  obtain ⟨g, k⟩ := i
  obtain ⟨-, -, -, _, qk | pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨j, -, -, -, desc⟩ := qk
    exact TcMma.writeCell_one_injective (by rw [desc]; rfl) h h'
  · obtain ⟨j, -, -, -, desc⟩ := pv
    exact TcMma.writeCell_one_injective (by rw [desc]; rfl) h h'

/-- **The A cells of a PV MMA are apart from the cells of its accumulator's writers**: the A
cells are below column 144, the accumulator's columns start at 256. -/
theorem Prog.aApart (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) : TcMma.ATmemApart X := by
  intro j d s acc mask hi index cell pos ha w d' s' acc' mask' row col hw same hwc
  have mc : X.MmaCell w cell := ⟨d', s', acc', mask', row, col, hw, hwc⟩
  obtain ⟨pc, he⟩ := hi
  obtain ⟨g, k⟩ := j
  obtain ⟨-, -, -, b, qk | pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨j, -, -, none, -⟩ := qk
    simp [TcMma.aCell, none] at ha
  · obtain ⟨j, -, hd, hat, -⟩ := pv
    have range := Tmem.mma_a_range hp hX hf base he hat ⟨d, s, acc, mask, index, pos, ⟨pc, he⟩, ha⟩
    obtain ⟨pc', d'', s'', acc'', mask'', get, -, hlo, -, -, -, -⟩ :=
      Tmem.mma_write_cell hp hX hf base mc
    obtain ⟨_, ev⟩ := hw
    rw [get] at ev
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at ev
    obtain ⟨-, rfl, -, -, -⟩ := ev
    have := Fin.isLt j
    have h256 : d'' = 256 := same.1.trans hd
    omega

/-- **One lane of a warp issues its MMAs.** -/
theorem Prog.issuerUnique (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) : TcMma.WarpIssuerUnique L X := by
  intro i j ⟨d, s, acc, mask, pc, hi⟩ ⟨d', s', acc', mask', pc', hj⟩ ⟨⟨hg, hg', cta⟩, warp⟩
  obtain ⟨g, k⟩ := i
  obtain ⟨g', k'⟩ := j
  obtain ⟨w, el, -⟩ := Mma.Export.read_slot hp hX hf words hi
  obtain ⟨w', el', -⟩ := Mma.Export.read_slot hp hX hf words hj
  obtain ⟨e, h, r⟩ := el
  obtain ⟨e', h', r'⟩ := el'
  have e1 := Protocol.KV.leader_eq hX (V5.Frame.lt_of_get hX hi) ⟨e, List.mem_of_mem_take h, r⟩
  have e2 := Protocol.KV.leader_eq hX (V5.Frame.lt_of_get hX hj) ⟨e', List.mem_of_mem_take h', r'⟩
  simp only at cta warp
  rw [← e1, ← e2, cta, warp]

/-- **The shared operand bytes of the issued MMAs have visible writes**: what is left to prove
for the MMA class. A write of each byte is causally before the operand read, and every such write
has a defined byte. The K and V bytes are the copies' and the query bytes the prologue's stores. -/
def Prog.Visible (L : Launch) (X : Execution) : Prop :=
  ∀ i d sp acc mask, X.MmaIssue i d sp acc mask → X.async.mmaOperands i = none →
    ∀ isB k loc, X.MmaFootprint i isB k loc →
      (∃ w a bs, X.MemWrites w a bs ∧ a.Covers loc ∧
        ByteCausality L X loc w (.async i (.mmaRead isB k))) ∧
      ∀ w a bs, X.MemWrites w a bs → a.Covers loc →
        ByteCausality L X loc w (.async i (.mmaRead isB k)) → ∃ v, wbyte a bs loc = some v

/-- **The operand bytes have visible writes** given the query tile's stores: a K or V byte has the
copy of its use before the read (`Prog.kvVisible`), a query byte its covering store
(`QueryTile.covered`, ordered by `query_write_read`). -/
theorem Prog.visible (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X) (T : Iface.QueryTile L X) : Prog.Visible L X := by
  intro i d sp acc mask hi _ isB k loc hfoot
  refine ⟨?_, fun w a bs hw hc _ => Prog.wbyte_of_write hX hw hc⟩
  obtain ⟨pc, he⟩ := hi
  obtain ⟨g, j⟩ := i
  rcases hfoot with ⟨d', s', acc', mask', ⟨pc', he'⟩, byte⟩ | ⟨c, _, _, cp, _⟩
  swap
  · exact (Lib.no_cp hX _ c cp).elim
  rw [he] at he'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he'
  cases isB
  · obtain ⟨-, -, tile⟩ := Mma.Export.operands_all hp hX hf he
    obtain ⟨space, cta, lo, hi⟩ := tile .a k loc byte
    obtain ⟨gs, ks, a, bs, i', get, cov⟩ := T.covered he ⟨space, lo, hi⟩ cta
    have memw : X.MemWrites (.thread (gs, ks)) a bs := Or.inl ⟨_, get⟩
    have rintent : X.Intent (.async (g, j) (.mmaRead false k)) { loc := loc, size := 1 } false :=
      ⟨rfl, rfl, .inl ⟨d, sp, acc, mask, ⟨pc, he⟩, byte⟩⟩
    have cov' : ({ loc := loc, size := 1 } : Acc).Covers loc := by simp [Acc.Covers, Loc.InRange]
    exact ⟨_, a, bs, memw, cov, Protocol.Shared.query_write_read hp hX hf memw.intent rintent cov
      cov' ⟨space, lo, hi⟩⟩
  · exact Prog.kvVisible hp hX hf rows init words hu nub form he byte

/-- **An open MMA obligation steps** when the operand bytes' writes are visible. -/
theorem Prog.mma_of_visible (hp : Pre Q L m) (hm : Maximal L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (vis : Prog.Visible L X)
    (ho : Descent.Obl L X .mma) : V5.Progress.Steps (scheduleV Q L) m X .mma := by
  have hX := hm.1
  have hos : OperandVisible L X := by
    refine ⟨Prog.issuerUnique hp hX hf words, fun i d sp acc mask hi hn =>
      ⟨?_, vis i d sp acc mask hi hn⟩⟩
    obtain ⟨pc, he⟩ := hi
    obtain ⟨g, k⟩ := i
    obtain ⟨desc, -⟩ := Mma.Export.operands hp hX hf he
    rcases desc with h | h <;> rw [h]
    exacts [Lib.qkDesc_valid, Lib.pvDesc_valid]
  have base : Iface.BaseRead L X := Protocol.Shared.base_read hp hX hf
  have rows := mbarRows_of hp hX hf
  have init := initRows_of hp hX hf
  refine (ho fun i hi => ?_).elim
  rcases hi with ⟨_, _, _, _, hmm⟩ | ⟨c, hc⟩ | ⟨s, hs⟩
  · exact Maximal.mma_all_done_visible Lib.assumptions_step hm
      (Safe.guarded hp hX hf rows init) hos (Prog.aApart hp hX hf base)
      (Prog.layoutInjective hp hX hf base) hmm
  · exact (Lib.no_cp hX i c hc).elim
  · exact (Tmem.no_shift hX i s hs).elim

/-- **A pending MMA obligation steps.** -/
public theorem Prog.mma {Q L m} (hp : Pre Q L m) : Prog.Async Q L m [.mma] := by
  intro hs X hm hf o mem ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  subst o
  have hX := hm.1
  have nub : ¬ Assumptions.inputReadOnly.ub L m X := fun h =>
    Safe.noAssumptionUb hp hX (Result.output_placed hp hX hf) ⟨_, by simp [Assumptions.all], h⟩
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  exact Prog.mma_of_visible hp hm hf words (Prog.visible hp hX hf (mbarRows_of hp hX hf)
    (initRows_of hp hX hf) words (.of_noUb (V5.Progress.safe_noUb (hs.2 X hX))) nub
    (Protocol.Shared.kv_copy_form hp hX hf) (Protocol.Values.query_tile hp hX hf words)) ho

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === Tmem ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

/-- A pending warp-zero resource request steps under a quiet extension. -/
public theorem Prog.tmem {Q L m} (hp : Pre Q L m) : Prog.Async Q L m [.tmem] := by
  intro hs X hm hf o mem hob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst o
  exact tmem_one_stepsV Lib.assumptions_step.wfQuiet hm (Export.tmem_ops hp hm.1 hf)
    hp.launchValid.1 (fun h => hs.2 X hm.1 (by simp [Unsafe,h])) hob

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === Commit ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

/-- All commits issued by the same thread target the same set of CTA ranks. -/
private theorem targets {Q L m X g j k p q sp sq rank l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (first : X.get (g,j)=some ⟨p,.tc (.commit sp)⟩)
    (second : X.get (g,k)=some ⟨q,.tc (.commit sq)⟩) (hit : TcCommit.target sq rank=some l) :
    ∃ l', TcCommit.target sp rank=some l' := by
  have warp := Mma.Export.commit_warp hp hX hf first
  obtain ⟨_,rfl,_⟩ := Mma.Export.commit hp hX hf warp first
  obtain ⟨_,rfl,_⟩ := Mma.Export.commit hp hX hf warp second
  unfold TcCommit.target at hit ⊢
  split at hit <;> simp_all

/-- A pending commit either has its tracked MMA starts, or descends to an open MMA. -/
public theorem Prog.commit {Q L m X} (hp : Pre Q L m) (hm : Maximal L kernel Assumptions.all m X)
    (hf : Follow Q L X) (openCommit : Descent.Obl L X .commit) :
    V5.Progress.Steps (scheduleV Q L) m X .commit := by
  by_cases starts : ∀ x i, AsyncCopy.TracksMma X x i → X.async.mmaStarted x=true
  · exact commit_stepsV Lib.assumptions_step.wfQuiet hm starts
      (fun _ _ _ _ _ _ _ _ _ he _ he' _ hit => targets hp hm.1 hf he he' hit) openCommit
  · push Not at starts
    obtain ⟨x,_,tracked,missing⟩ := starts
    obtain ⟨_,_,issue,_⟩ := tracked
    refine .inr ⟨X,.mma,hm,fun drained => ?_,by simp [V5.Progress.rank]⟩
    exact missing (hm.1.tma.2.1.2 x (drained x issue))

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === Tensor ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

/-- Every issued copy can drain once its coordinate row places global sources
in the launch inputs. The read-only safety clause protects those bytes from
every writer, including a pending asynchronous writer. -/
public theorem Prog.tensor {Q L m X} (hp : Pre Q L m) (hm : Maximal L kernel Assumptions.all m X)
    (hs : ¬ Unsafe L kernel Assumptions.all m X) (inputs : Protocol.Shared.TensorInputBytes Q X)
    (o : Descent.Obl L X .tensor) : V5.Progress.Steps (scheduleV Q L) m X .tensor :=
  tensor_stepsV Lib.assumptions_step hm
    (Protocol.Shared.tensor_sources hp hm.1 hs inputs) o

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === Other ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

/-- The decoded kernel cannot issue these four asynchronous operations. -/
theorem Prog.other {Q L m} : Prog.Async Q L m [.bulk,.arriveOn,.clc,.store] := by
  intro _ X hm _ o member obligation
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (obligation fun _ _ ⟨_,event⟩ => (Lib.no_copy hm.1 event).elim).elim
  · exact (obligation fun _ _ _ ⟨_,event⟩ => (Lib.no_asyncArrive hm.1 event).elim).elim
  · exact (obligation fun _ _ _ ⟨_,event⟩ => (Lib.no_clc hm.1 event).elim).elim
  · exact (obligation fun _ _ _ ⟨_,event⟩ => (Lib.no_tensorStore hm.1 event).elim).elim

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === DataPoll ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX Protocol Scalar

private theorem data_step {Q L m X g} (hp : Pre Q L m)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y)
    (base : Object) (kind : (∃ s,base=.score s) ∨ base=.done)
    (credit : (∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y) →
      Mbar.InitRows L X → RoleBytes L X → ¬Race L X →
      (∀ l, ∀ r ∈ X.objects l, r.fault=none) → ∀ n, Credit L m X (base.atRound n))
    (hs : SafeGoal kernel Assumptions.all L m) (hm : Maximal L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hg : V5.Frame.Pending L X g)
    (hr : Step.Released L X g) (failed : FailsAt L m X g base.pc) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  obtain ⟨l,q,sc,hn⟩ := failed
  have hu := V5.Progress.safe_noUb (hs.2 X hm.1)
  have rows := fun Y (hY : Consistent L kernel Assumptions.all m Y) =>
    mbarRows_of hp hY (followed Y hY)
  obtain ⟨Y,hY,pre,get⟩ := id hn
  have loc := wait_pc (rows Y hY) hg.1 base get
  simp only [MbarRow.roundAt,pre] at loc
  subst l
  let r := V5.pollRound base.pc (X.tr g)
  let o := base.atRound r
  have pc : o.pc=base.pc := by cases base <;> rfl
  have cm : (∃ s,o=.score s) ∨ o=.done := by
    rcases kind with ⟨s,rfl⟩|rfl
    · exact .inl ⟨_,rfl⟩
    · exact .inr rfl
  have site : base.pc=1257 ∨ base.pc=2239 := by rcases kind with ⟨s,rfl⟩|rfl <;> simp [Object.pc]
  apply Export.softmax_wait_step hp hm hu hf hg hr site hn
  have free : ∀ l, ∀ r ∈ X.objects l, r.fault=none := by
    intro l rec mem
    cases eq : rec.fault with
    | none => rfl
    | some f =>
      have bad : TmaUnsafe L m X := .inl ⟨_,rec,mem,by simp [eq]⟩
      exact (hs.2 X hm.1 (by simp [Unsafe,bad])).elim
  have safe : ¬Race L X := fun race => hs.2 X hm.1 (by simp [Unsafe,race])
  have init := initRows_of hp hm.1 hf
  have words : RoleBytes L X := fun he => Shared.role_bytes hp hm.1 he
  exact notify_blocker (sc := sc) hp hm.1 hf hu rows init words o cm
    (credit rows init words safe free r) (fun rec mem => free _ rec mem) (by rw [pc]; exact hn)

theorem Prog.score {Q L m X g} (hp : Pre Q L m)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y)
    (hs : SafeGoal kernel Assumptions.all L m)
    (hm : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : V5.Frame.Pending L X g)
    (hr : Step.Released L X g) (failed : FailsAt L m X g 1257) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) :=
  data_step hp followed (.score 0) (.inl ⟨_,rfl⟩)
    (fun rows init words safe free n =>
      S.score_credit hp hm.1 followed rows init words safe free (MbarRow.slot2 n))
    hs hm hf hg hr failed

theorem Prog.done {Q L m X g} (hp : Pre Q L m)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y)
    (hs : SafeGoal kernel Assumptions.all L m)
    (hm : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : V5.Frame.Pending L X g)
    (hr : Step.Released L X g) (failed : FailsAt L m X g 2239) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) :=
  data_step hp followed .done (.inr rfl)
    (fun rows init words safe free _ =>
      ODone.done_credit hp hm.1 followed rows init words safe free)
    hs hm hf hg hr failed

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === KvEmpty ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX Protocol

theorem Prog.kvEmpty {Q L m} (hp : Pre Q L m)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y) :
    Prog.Poll Q L m 2374 := by
  rintro hs X hmax hf g hg hr ⟨l,q,sc,hn⟩
  have hX := hmax.1
  have hu := V5.Progress.safe_noUb (hs.2 X hX)
  apply Export.loader_wait_step hp hmax hu hf hg hr hn
  exact KV.empty_blk hp hX hu hf (fun Y hY => mbarRows_of hp hY (followed Y hY))
    (initRows_of hp hX hf)
    (KV.wonCommit hp hX hf) (fun get => Shared.role_bytes hp hX get) hn

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === KvReady ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX Protocol

theorem Prog.kvReady {Q L m} (hp : Pre Q L m)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y) :
    Prog.Poll Q L m 2462 := by
  rintro hs X hmax hf g hg hr ⟨l,q,sc,hn⟩
  have hX := hmax.1
  have hu := V5.Progress.safe_noUb (hs.2 X hX)
  apply Export.mma_wait_step hp hmax hu hf hg hr (.inl rfl) hn
  exact KV.ready_blk hp hX hu followed (fun Y hY => mbarRows_of hp hY (followed Y hY))
    (initRows_of hp hX hf)
    (KV.wonCommit hp hX hf) (fun he => Protocol.Shared.role_bytes hp hX he)
    hn

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === OFinal ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX Protocol

theorem Prog.oFinal {Q L m} (hp : Pre Q L m)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y) :
    Prog.Poll Q L m 2565 := by
  rintro hs X hm hf g hg hr ⟨l,q,sc,hn⟩
  have hu := V5.Progress.safe_noUb (hs.2 X hm.1)
  apply Export.epilogue_wait_step hp hm hu hf hg hr hn
  exact OFinal.wait_blk hp hm.1 hu followed (fun Y hY => mbarRows_of hp hY (followed Y hY))
    (initRows_of hp hm.1 hf) hn

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === PReady ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX Protocol

theorem Prog.pReady {Q L m} (hp : Pre Q L m)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y) :
    Prog.Poll Q L m 2510 := by
  rintro hs X hm hf g hg hr ⟨l,q,sc,hn⟩
  have hu := V5.Progress.safe_noUb (hs.2 X hm.1)
  apply Export.mma_wait_step hp hm hu hf hg hr (Or.inr rfl) hn
  apply P.wait_blk hp hm.1 hu followed (fun Y hY => mbarRows_of hp hY (followed Y hY))
    (initRows_of hp hm.1 hf) (fun he => Shared.role_bytes hp hm.1 he) _ hn
  intro r hr
  cases fault : r.fault with
  | none => rfl
  | some f =>
    exact (hs.2 X hm.1
      (.inr (.inr (.inr (.inr (.inr (.inl (.inl ⟨l,r,hr,by simp [fault]⟩)))))))).elim

end PTX.Kernels.InklingRelDecode.Proof.Top
end

end
end

/-! ## Top.Prog.Next -/

section

public section

/-! # Consolidated Inkling `Top/Prog/Next` -/

-- === NextEnv ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **Every MMA is `kind::f16` with bf16 inputs and an f32 accumulator.** -/
theorem Prog.mmaKind (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ∀ i d s acc mask, X.MmaIssue i d s acc mask → s.descriptor.kind = .f16 .bf16 .f32 := by
  rintro ⟨g, k⟩ d s acc mask ⟨pc, he⟩
  rcases (Mma.Export.operands hp hX hf he).1 with h | h <;> rw [h] <;> rfl

/-- **The execution facts of a released lane's step**, from safety. -/
theorem Prog.nextEnv (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ReleasedEvents.Env L kernel Assumptions.all m X where
  max := hmax
  noUb := V5.Progress.safe_noUb (hs.2 X hmax.1)
  wf := Lib.assumptions_step.wfQuiet
  reads :=
    have hu := hs.2 X hmax.1
    ReadsOrdered.of_safe (fun h => hu (.inr (.inr (.inr (.inl h)))))
      (fun h => hu (.inr (.inr (.inl h)))) (Lib.strongOrdered hmax.1)
  guard := Safe.guarded hp hmax.1 hf (mbarRows_of hp hmax.1 hf) (initRows_of hp hmax.1 hf)
  no_release _ _ _ _ h := Lib.noReleasingStore hmax.1 h
  no_release_rmw _ _ _ _ _ h := (Lib.noAtomicEvent hmax.1 h).elim
  no_fence _ _ _ := Lib.noThreadFence hmax.1
  layout := Prog.layoutInjective hp hmax.1 hf (Protocol.Shared.base_read hp hmax.1 hf)
  words := Lib.tmem_words hmax.1 (Prog.mmaKind hp hmax.1 hf)

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === PollAt ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX MBarrier ReleasedEvents

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- An acquiring `mbarrier.try_wait`. -/
private def acqWaitOp : Op → Bool
  | .mbarWait _ _ _ _ acq _ => acq
  | _ => false

private def waitOk (pc : Nat) (ins : Instr) : Bool :=
  opKind ins.op != .wait ||
    (acqWaitOp ins.op && [1257, 2239, 2374, 2462, 2510, 2565].contains pc)

private theorem waitOk_all : kernel.code.zipIdx.all (fun x => waitOk x.2 x.1) = true := by
  decide +kernel

private theorem wait_at {pc : Nat} {ins : Instr} (h : kernel.code[pc]? = some ins)
    (hk : opKind ins.op = .wait) :
    acqWaitOp ins.op = true ∧ Export.pollSite pc := by
  have := List.all_eq_true.mp waitOk_all (ins, pc) (List.mem_zipIdx_iff_getElem?.mpr h)
  simp only [waitOk, hk, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
    List.contains_eq_any_beq, List.any_eq_true, beq_iff_eq] at this
  refine ⟨this.1, ?_⟩
  obtain ⟨x, hx, rfl⟩ := this.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  exact hx

/-- **The final state of an initialized object's history.** -/
theorem final_exists (hX : Consistent L kernel Assumptions.all m X) (rows : MbarRows Q L X)
    (init : Protocol.Mbar.InitRows L X) {l : Loc} (hne : X.objects l ≠ []) :
    ∃ st, stateBefore (X.objects l) (X.objects l).length = some st :=
  MbarRing.Unit.final_of_init hX (Protocol.Mbar.initFirst hX rows init l)
    (AsyncCopy.objects_noInval hX.tma.2.2.1 (fun _ _ ⟨_, he⟩ => Lib.no_inval hX he) l) hne

/-- **A released pending lane at a poll steps, or its next event is the failed poll.** -/
theorem Prog.poll_pend (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hm : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X) (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {t1 : TState} {ins : Instr} (h : PendAt L X g t1 ins)
    (hk : opKind ins.op = .wait) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) ∨ ∃ pc, FailsAt L m X g pc := by
  have hX := hm.1
  have hc := Prog.nextEnv hp hs hm hf
  obtain ⟨t, hrun, hl⟩ := h.run
  obtain ⟨hw, site⟩ := wait_at h.code hk
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [acqWaitOp, Bool.false_eq_true] at hw
  rename_i pr b off par acq sc0
  subst hw
  have hlaunch : Step.Launched L X g := fun ⟨_, _, _, ⟨_, hi⟩⟩ => (Lib.no_clc hX hi).elim
  have hout := h.out
  have hub := hc.noUb
  have nu : Frame5.NoUbBefore X g (X.tr g).length := fun j _ e he f hf' =>
    hub ⟨(g, j), e.pc, f, by obtain ⟨pc, kd⟩ := e; simp only at hf'; subst hf'; exact he⟩
  rcases Export.V5Ops.eventTmpl_mbarWait_cases (A := Assumptions.all) (L := L) (g := g) (t := t1)
    (p := pr) (b := b) (off := off) (par := par) (acq := true) (sc := sc0) with
    ⟨f, hf'⟩ | ⟨l, q, k, sc, hq2, htm⟩
  · rw [hf'] at hout
    exact .inl (.inl (Step.plain_counted_extension hX hpd.1 (.inr hlaunch) hrel hrun hl (o := none)
      ⟨_, hout, rfl, rfl⟩ trivial rfl nofun nofun nofun rfl
      (hX.tmemPairResult.snoc_not_wr nofun) (hc.snoc_wf rfl)))
  have hfire : ∀ ok, Fires t1.pc
      (eventTmpl Assumptions.all L g t1 (.mbarWait pr b off par true sc0))
      ⟨t1.pc, .wait l q ok true sc⟩ (some (k ok)) := fun ok => by
    rw [htm]; exact ⟨ok, rfl, rfl⟩
  have occ : Occurs L X g (X.tr g).length ⟨t1.pc, .wait l q true true sc⟩ :=
    .inr ⟨hpd.1, rfl, nu, t, t1, _, _, hrun, hl, hout, hfire true⟩
  obtain ⟨⟨j, hj⟩, after⟩ := Export.poll_site hp hX hf occ (by simpa using (wait_at h.code hk).2)
  have live := Protocol.Mbar.occ_published hp hX hf occ (fun _ => nofun) after j
  have rows := mbarRows_of hp hX hf
  obtain ⟨before, hstate⟩ := final_exists hX rows (initRows_of hp hX hf) (l := l)
    (by rw [hj]; exact live)
  have hne : X.tr g ≠ [] := by
    intro hnil
    have := Export.after_initialization_occ hp hX hf occ (fun _ => nofun) after
    rw [hnil] at this
    simp at this
  have hasm : ∀ (ok : Bool) {sc' : MbarScope}, ∀ a ∈ Assumptions.all,
      ∀ {rec : MBarrier.Record AsyncCopy.Ref},
      rec.id = .thread (g, (X.tr g).length) →
      a.wf L m (X.snocObject g ⟨t1.pc, .wait l q ok true sc'⟩ (fun _ => none) l rec) :=
    fun _ _ a ha _ _ => hc.wf.quiet hX (Execution.le_trans le_snoc
      (Execution.le_appendObject ..)) rfl ((Execution.quietExt_snoc (r := fun _ => none) rfl).trans
        (Execution.quietExt_of_tr rfl)) a ha
  have he : ∀ ok, EStep kernel Assumptions.all L g t1 ⟨t1.pc, .wait l q ok true sc⟩ (some (k ok)) :=
    fun ok => ⟨_, hout, hfire ok⟩
  by_cases hready : before.phase % 2 ≠ q % 2
  · exact .inl (.inl (Step.poll_counted_extension hX hpd.1 hne hrel (hasm true) hrun hl (he true)
      hstate hready))
  · push Not at hready
    have hYmax := Step.failed_poll_maximal hm hpd.1 hne hrel (hasm false) hrun hl (he false) hstate
    refine .inr ⟨t1.pc, l, q, sc, ⟨_, hYmax.1, ?_, ?_⟩⟩
    · simp [Step.failedPoll, Execution.snocObject, Execution.appendObject, Execution.snoc]
    · simp [Step.failedPoll, Execution.snocObject, Execution.appendObject, Execution.snoc,
        Execution.get]

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === ReadStep ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **A released pending lane whose template is a plain read steps.** -/
theorem Prog.read_step (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hm : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X) {g : Nat}
    (hpd : V5.Frame.Pending L X g) (hne : X.tr g ≠ []) (hrel : Step.Released L X g)
    {t t1 : TState} (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t))
    (hl : TauTo L g t t1) {a : Acc}
    {k : List (Option Byte) → TState}
    (hout : out kernel Assumptions.all L g t1 = .ev (.read a k)) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hm.1
  have hub := V5.Progress.safe_noUb (hs.2 X hX)
  have nub : ¬ Assumptions.inputReadOnly.ub L m X := fun h =>
    hs.2 X hX (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨_, by simp [Assumptions.all], h⟩))))))))
  have nu : Frame5.NoUbBefore X g (X.tr g).length := fun j _ e he f hf' =>
    hub ⟨(g, j), e.pc, f, by obtain ⟨pc, kd⟩ := e; simp only at hf'; subst hf'; exact he⟩
  refine .inl (Step.read_source_counted_extension hX hpd.1 hne hrel hrun hl hout
    (fun bs r hr => Lib.wf_snoc_read hp hX nub (fun site => ?_) (hr _))
    (Prog.nextEnv hp hs hm hf).guard)
  exact Protocol.Shared.occurs_input hp hX hf
    (.inr ⟨hpd.1, rfl, nu, t, t1, _, _, hrun, hl, hout, bs, (hr ⟨t1.pc, .rd a bs⟩).len, rfl, rfl⟩)
    (by simpa using site)

end PTX.Kernels.InklingRelDecode.Proof.Top
end

-- === StepAt ===
section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

theorem Prog.step_pend_gen (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hm : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X) (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g)
    (hpairs : ∀ {g h : Nat}, SameWarp L g h →
      WarpPair m (scheduleV Q L) X (CollAt Q L) (collS Q L) g h) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) ∨ ∃ pc, FailsAt L m X g pc :=
  pend_step (Prog.nextEnv hp hs hm hf) hpd hrel hp hf
    (fun hne hrun hl hout => Prog.read_step hp hs hm hf hpd hne hrel hrun hl hout)
    (fun h hk => Prog.poll_pend hp hs hm hf hpd hrel h hk)
    (fun hσ hat => warp_steps hp (Prog.nextEnv hp hs hm hf) hf hpairs hpd hrel hσ hat)

end PTX.Kernels.InklingRelDecode.Proof.Top
end

end
end

/-! ## Top.Assembly -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

private theorem poll_steps (hp : Pre Q L m)
    (hs : SafeGoal kernel Assumptions.all L m) {X} (hm : Maximal L kernel Assumptions.all m X)
    (hf : Follow Q L X) {g pc} (hg : V5.Frame.Pending L X g) (hr : Step.Released L X g)
    (failed : FailsAt L m X g pc) : V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  obtain ⟨_,_,_,Y,hY,_,he⟩ := id failed
  have sites := (Lib.poll_site hY he).1
  simp only [Lib.pollSites,List.mem_cons,List.not_mem_nil,or_false] at sites
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Prog.score hp (fun _ hY => followed hp hY) hs hm hf hg hr failed
  · exact Prog.done hp (fun _ hY => followed hp hY) hs hm hf hg hr failed
  · exact Prog.kvEmpty hp (fun _ hY => followed hp hY) hs X hm hf hg hr failed
  · exact Prog.kvReady hp (fun _ hY => followed hp hY) hs X hm hf hg hr failed
  · exact Prog.pReady hp (fun _ hY => followed hp hY) hs X hm hf hg hr failed
  · exact Prog.oFinal hp (fun _ hY => followed hp hY) hs X hm hf hg hr failed

theorem progress (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m) :
    ProgressGoal kernel Assumptions.all L m := by
  apply V5.Progress.progress_of_timed (scheduleV Q L)
  intro X o hm hob
  have hX := hm.1
  have hf := followed hp hX
  have hu := V5.Progress.safe_noUb (hs.2 X hX)
  have hpairs : ∀ {g h : Nat}, SameWarp L g h →
      WarpPair m (scheduleV Q L) X (CollAt Q L) (collS Q L) g h := fun hsw =>
    Export.warp_pairs hp hX hf (fun h => Protocol.Shared.role_bytes hp hX h)
      (fun y => .of_noUb hu y) (fun _ => Prog.warp_rel hp hs hm hf)
      (fun _ => Prog.warp_dead hp hs hm hf) hsw
  cases o with
  | thread g =>
    by_cases hr : Step.Released L X g
    · obtain step | ⟨pc,fail⟩ := Prog.step_pend_gen hp hs hm hf hob hr hpairs
      · exact step
      · exact poll_steps hp hs hm hf hob hr fail
    · exact Prog.named hp hs X hm hf hob hr (Prog.blocked_kind hp hm.1 hob hr)
  | tensor =>
    exact Prog.tensor hp hm (hs.2 X hm.1) (Protocol.Shared.tensor_input_bytes hp hm.1 hf) hob
  | commit => exact Prog.commit hp hm hf hob
  | mma => exact Prog.mma hp hs X hm hf _ (by simp) hob
  | tmem => exact Prog.tmem hp hs X hm hf _ (by simp) hob
  | bulk | arriveOn | clc | store => exact Prog.other hs X hm hf _ (by simp) hob

end PTX.Kernels.InklingRelDecode.Proof.Top

end
end

/-! ## Top.Safety -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem safe (hp : Pre Q L m) : SafeGoal kernel Assumptions.all L m := by
  refine ⟨Lib.tcGroupUniform, fun X hX => ?_⟩
  have hf := followed hp hX
  have init := initRows_of hp hX hf
  have rows := mbarRows_of hp hX hf
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have hu := Safe.noUb hp hX hf
  have gr := Protocol.Shared.global_reads hp hX hf (Protocol.Shared.tensor_input_bytes hp hX hf)
  have nub : ¬ Assumptions.inputReadOnly.ub L m X := fun h =>
    Safe.noAssumptionUb hp hX (Result.output_placed hp hX hf) ⟨_,by simp [Assumptions.all],h⟩
  have race := Safe.noRace hp hX hf rows init words (.of_noUb hu) gr nub
  have aligned := Safe.noAligned hp (Protocol.Shared.base_read hp hX hf) hX hf race
  simp only [Unsafe,
    Safe.noUb hp hX hf,
    Safe.noUnalloc hp hX hf rows init gr (Result.output_placed hp hX hf),
    race,
    Safe.noMixed hp hX hf rows init words hu gr nub,
    Safe.noBarMismatch hp hX aligned,
    Safe.noTma hp hX hf rows init,
    Safe.noTmemSource hp (Protocol.Shared.base_read hp hX hf) hX hf hu race rows init
      (Safe.completed hp hX hf hu race rows init nub),
    Safe.noAssumptionUb hp hX (Result.output_placed hp hX hf),
    aligned,
    Safe.noSharedLifetime hp (Protocol.Shared.base_read hp hX hf) hX hf hu rows init,
    Safe.noClc hX,
    Safe.noTensor hp hX,
    Safe.noTensorStore hX,
    Safe.noTensorAllocation hp hX hf,
    Safe.noTmemResource hp (Protocol.Shared.base_read hp hX hf) hX hf,
    Safe.noTmemRelease hp (Protocol.Shared.base_read hp hX hf) hX hf,
    Safe.noPollShape hX,
    Safe.noTmemAccess hp (Protocol.Shared.base_read hp hX hf) hX hf hu race rows init,
    Safe.noTcCommit hp hX,
    Safe.noTmemWrites hp (Protocol.Shared.base_read hp hX hf) hX hf hu race rows init,
    Safe.noTmemInstruction hp (Protocol.Shared.base_read hp hX hf)
      (Safe.completed hp hX hf hu race rows init nub) hX hf,
    Safe.noTmemReads hp (Protocol.Shared.base_read hp hX hf) hX hf hu race rows init,
    Safe.noRegister hp hX hf,
    Safe.noCtaBar hp hX hf words race,
    Safe.noCluster hX,
    Safe.noWarpDivergence hp hX hf rows,
    Safe.noMatrix hX,
    Safe.noUninit init, or_self, not_false_eq_true]

end PTX.Kernels.InklingRelDecode.Proof.Top

end
end

/-! ## Top.Result.OutFinal -/

section

-- domain: complete
public section

/-! # The epilogue's load returns the accumulator of the fold, in a complete execution

The environment of the value inductions as `Top/Safety.lean` builds it, and the accumulator load's
word by `final_out`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX Protocol.Values Lib.SoftRow

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **No thread of a launch without a cluster cancellation is canceled.** -/
theorem Result.notCanceled {X : Execution} (hX : Consistent L kernel Assumptions.all m X) :
    ∀ g, ¬ ClcCanceled L X g := by
  rintro h ⟨-, r, hr⟩
  obtain ⟨i, s, ts, -, ⟨pc, hi⟩, -⟩ := hX.clc.canceled_has_issue hr
  exact Lib.no_clc hX hi

/-- **Every score load of the lane is exact**: the score events of every lane. -/
theorem Result.scoreEv (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ∀ g, Lib.ScoreEv Q L g X := by
  have init := initRows_of hp hX hf
  have rows := mbarRows_of hp hX hf
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have hu := Safe.noUb hp hX hf
  have hou : NoUbOutside L X := .of_noUb hu
  have gr := Protocol.Shared.global_reads hp hX hf (Protocol.Shared.tensor_input_bytes hp hX hf)
  have nub : ¬ Assumptions.inputReadOnly.ub L m X := fun h =>
    Safe.noAssumptionUb hp hX (Result.output_placed hp hX hf) ⟨_, by simp [Assumptions.all], h⟩
  have race := Safe.noRace hp hX hf rows init words hou gr nub
  obtain ⟨base, -, hG, hws, ht, hmd, form⟩ := Safe.valEnv hp hX hf race rows init
  exact fun g => score_ev hp hX hf hou race base rows init hG hws ht hmd words nub form

/-- **The word of the epilogue's load of a valid row is the `o` of the row's fold.** -/
theorem Result.finalWord (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hc : Complete L X) (hf : Follow Q L X)
    {t k0 a vals sh j} (he : X.get (t, k0) = some ⟨2607, .tc (.ld a vals sh)⟩)
    (hj : j < vals.length)
    (valid : Lib.QRowValid Q L (t / L.block) (laneRow (tcDataCell L t sh a j).lane)) :
    vals[j]? = some (.float .f32 (rowState Q (ctaZ L (t / L.block)) (ctaXc L (t / L.block))
      (laneRow (tcDataCell L t sh a j).lane / 6)
      (ctaY L (t / L.block) * 6 + laneRow (tcDataCell L t sh a j).lane % 6)
      ((tcDataCell L t sh a j).column - 256)).o) := by
  have init := initRows_of hp hX hf
  have rows := mbarRows_of hp hX hf
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have hu := Safe.noUb hp hX hf
  have hou : NoUbOutside L X := .of_noUb hu
  have gr := Protocol.Shared.global_reads hp hX hf (Protocol.Shared.tensor_input_bytes hp hX hf)
  have nub : ¬ Assumptions.inputReadOnly.ub L m X := fun h =>
    Safe.noAssumptionUb hp hX (Result.output_placed hp hX hf) ⟨_, by simp [Assumptions.all], h⟩
  have race := Safe.noRace hp hX hf rows init words hou gr nub
  obtain ⟨base, -, hG, hws, ht, hmd, form⟩ := Safe.valEnv hp hX hf race rows init
  have hov := fun {t j a' ov sh'} (he : X.get (t, j) = some ⟨2260, .tc (.ld a' ov sh')⟩) =>
    Safe.ldOFloat hp hX hf hou race rows init nub he (.inl rfl)
  exact final_out hp hX hf hou race hG base rows init hws ht hmd words nub form
    (Safe.pWords hp hX hf hou race rows init nub)
    (pwords_soft hp hX hf hou race base rows init hG hws ht hmd words nub form)
    (fun get => Safe.rescaleFloat hp hX hf hou race rows init nub get)
    (Softmax.Export.rescale_ld hp hX) (Softmax.Export.ld_before_st hp hX)
    (rescale_al hp hX hf hou race base rows init hG hws ht hmd words nub form
      fun t j a' ov sh' he => hov he)
    (no_rescale_al hp hX hf hou race base rows init hG hws ht hmd words nub form
      (fun g hg => (hc.1 g hg).resolve_left (Result.notCanceled hX g))
      fun c => NoUbLane.of_noUb hu _)
    (rescale_bound hp hX hf) (fold_words Q L) hp.scalePos he hj valid

end PTX.Kernels.InklingRelDecode.Proof.Top

end
end

/-! ## Top.Result.OutRest -/

section

-- domain: complete
public section

/-! # The output and LSE words are stored

The coverage and agreement of the stores (`out_rest`, `lse_rest`) with the load's word of
`Result.finalWord`, given the entry of the epilogue. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX Protocol.Values

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The entry of the epilogue** of every complete followed execution. -/
@[expose] def Result.Entry (Q : Params) (L : Launch) (m : Mem0) : Prop :=
  ∀ X, Consistent L kernel Assumptions.all m X → Complete L X → Follow Q L X →
    EpiEntryFacts Q L X

/-- **Every word of `OPart` is stored.** -/
theorem Result.outputRest (hp : Pre Q L m) (entry : Result.Entry Q L m) :
    Result.Output.Words Q L m := by
  intro X hX hc hf r hr s hs tok ht h hh d hd
  exact out_rest hp hX hf hc (Result.notCanceled hX) (Protocol.Shared.base_read hp hX hf)
    (fun he hj v => Result.finalWord hp hX hc hf he hj v) hp.scalePos (entry X hX hc hf)
    r hr s hs tok ht h hh d hd

/-- **Every word of `LsePart` is stored.** -/
theorem Result.lseRest (hp : Pre Q L m) (entry : Result.Entry Q L m) :
    Result.Lse.Words Q L m := by
  intro X hX hc hf r hr s hs tok ht h hh
  exact lse_rest hp hX hf hc (Result.notCanceled hX) hp.scalePos (entry X hX hc hf)
    r hr s hs tok ht h hh

end PTX.Kernels.InklingRelDecode.Proof.Top

end
end

/-! ## Top.Result.Entry -/

section

-- domain: complete
public section

/-! # The entry of the epilogue, from the softmax's export

The state at pc 2562 of a lane with a block is followed by the epilogue's wait (pc 2565); the
softmax's `epi_sum_entry` gives its registers. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX Protocol.Values

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Result.rowK_eq (g d : Nat) : rowK Q L g d = Lib.SoftRow.kState Q
    ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)
    (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g) d := by
  have : Lib.softRow (g % L.block) = Lib.rowM (g % L.block) := by
    unfold Lib.softRow Lib.rowM; omega
  unfold rowK Lib.laneHead Lib.tokM
  rw [this]

/-- **The sum, maximum and scale registers at pc 2562** of a lane with a block. -/
theorem Result.sumEntry (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hc : Complete L X) (hf : Follow Q L X)
    {g : Nat} (hg : g < L.threads) (lane : g % L.block < 128)
    (hv : Lib.QRowValid Q L (g / L.block) (Lib.rowM (g % L.block))) (hn : 0 < cellIters Q L g)
    {t : TState} (hl : Iface.LaneState L X g t) (hpc : t.pc = 2562) :
    ∃ l, t.regs 1915 = some (.float .f32 l) ∧ 0 ≤ l ∧
      (∀ d, l = (rowK Q L g d).l) ∧ (0 < l → ∃ mr, t.regs 1914 = some (.float .f32 mr) ∧
        (∀ d, mr = (rowK Q L g d).m.toReal) ∧
        t.regs 498 = some (.float .f32 (Q.scale * log2eF32))) := by
  obtain ⟨k, t0, hr, hrt⟩ := hl
  obtain ⟨ev, nxt, h5⟩ := Lib.next_2562 hX hc hg (Result.notCanceled hX g) hr hrt hpc
  have hu := Safe.noUb hp hX hf
  have nu : ∀ f, ev.kind ≠ .ub f := fun f h => hu ⟨(g, k), ev.pc, f, by
    obtain ⟨p, kd⟩ := ev; subst h; exact nxt⟩
  have hev : ev.pc = 2565 := h5.resolve_right fun ⟨f, h⟩ => nu f h
  have sr : Lib.softRow (g % L.block) = Lib.rowM (g % L.block) := by
    unfold Lib.softRow Lib.rowM; omega
  have hB : ∀ g, Lib.BiasEv Q L g X := fun g => Softmax.Export.bias_ev hp hX hf
  obtain ⟨l, r1, nn, col, rest⟩ := Softmax.Export.epi_sum_entry hp hX hf hB
    (Result.scoreEv hp hX hf) lane (by rwa [sr]) hn hr hrt hpc nxt hev nu
  simp only [Result.rowK_eq]
  exact ⟨l, r1, nn, col, fun h => by obtain ⟨mr, a, b, c⟩ := rest h; exact ⟨mr, a, b, c⟩⟩

/-- **The sum register at pc 2562 of a lane without a block** holds the zero bits. -/
theorem Result.emptyEntry (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hc : Complete L X) (hf : Follow Q L X)
    {g : Nat} (hg : g < L.threads) (hn : cellIters Q L g = 0) {t : TState}
    (hl : Iface.LaneState L X g t) (hpc : t.pc = 2562) :
    t.regs 1915 = some (.bits 32 (BitVec.ofNat 64 0)) := by
  obtain ⟨k, t0, hr, hrt⟩ := hl
  obtain ⟨ev, nxt, h5⟩ := Lib.next_2562 hX hc hg (Result.notCanceled hX g) hr hrt hpc
  have hu := Safe.noUb hp hX hf
  have nu : ∀ f, ev.kind ≠ .ub f := fun f h => hu ⟨(g, k), ev.pc, f, by
    obtain ⟨p, kd⟩ := ev; subst h; exact nxt⟩
  exact Softmax.Export.epi_empty_entry hp hX hf hn hr hrt hpc nxt
    (h5.resolve_right fun ⟨f, h⟩ => nu f h) nu

/-- **The entry of the epilogue** of every complete followed execution. -/
theorem Result.entry (hp : Pre Q L m) : Result.Entry Q L m := fun X hX hc hf =>
  { sum := fun g hg lane hv hn t hl hpc => by
      obtain ⟨l, r, -, col, -⟩ := Result.sumEntry hp hX hc hf hg lane hv hn hl hpc
      rwa [← col 0]
    scale := fun g hg lane hv hn t hl hpc pos => by
      obtain ⟨l, r, -, col, rest⟩ := Result.sumEntry hp hX hc hf hg lane hv hn hl hpc
      obtain ⟨mr, a, b, c⟩ := rest (by rwa [← col 0] at pos)
      exact ⟨by rwa [b 0] at a, c⟩
    column := fun g hg lane hv hn d => by
      unfold rowK
      rw [Lib.SoftRow.kState_eq, Lib.SoftRow.kState_eq]
      exact (Lib.SoftRow.kSt_ml_d Q _ _ _ _ d 0 _).2
    empty := fun g hg lane hv hn t hl hpc => Result.emptyEntry hp hX hc hf hg hn hl hpc }

end PTX.Kernels.InklingRelDecode.Proof.Top

end
end

/-! ## Top.Correct -/

section

-- domain: complete
public section

namespace PTX.Kernels.InklingRelDecode.Proof.Top
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem correct (hp : Pre Q L m) :
    Correct kernel Assumptions.all L m (Post Q m) := by
  apply correct_of (safe hp) (progress hp) (Bound.terminates hp fun _ => followed hp)
  intro X mf hX hc hm
  have hf := followed hp hX
  obtain ⟨hn, hz⟩ := Result.lse hp hX hm (Result.lseRest hp (Result.entry hp)) hc hf
  exact ⟨Result.output hp hX hm (Result.outputRest hp (Result.entry hp)) hc hf, hn, hz,
    Result.frame hp hX hm (Result.output_placed hp hX hf)⟩

end PTX.Kernels.InklingRelDecode.Proof.Top

end
end
