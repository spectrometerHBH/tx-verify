-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Lemmas.V5.Machine
import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Lemmas.V5.Core.Exec
import Kernels.InklingRelDecode.Proof.Common.BarPhasedW
public import Kernels.InklingRelDecode.Proof.Softmax.Sites
public import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
import Kernels.InklingRelDecode.Proof.Common.Time
public import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
import Kernels.InklingRelDecode.Proof.Softmax.Soft.WinIn
import Kernels.InklingRelDecode.Proof.Softmax.RescaleChoice
import Mathlib.Tactic.IntervalCases
import Kernels.InklingRelDecode.Proof.Softmax.Data.W1Inp
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Lemmas.Execution.TraceProjection

/-! ## Softmax.Export.BarPolls -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX

private theorem site_polls (s : Site) (h : s.pc=999 ∨ s.pc=1012 ∨ s.pc=2326) :
    s.afterS=true ∧ s.afterO=true := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- At the mandatory rendezvous after the score and output polls of a round, one more score
poll than output polls has succeeded. -/
public theorem bar_polls {Q L m X g k pc c} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ⟨pc,.bar 0 c .sync⟩) (site : pc=999 ∨ pc=1012 ∨ pc=2326) :
    V5.pollRound 2239 ((X.tr g).take k)+1=V5.pollRound 1257 ((X.tr g).take k) := by
  have lo : 574<pc := by omega
  have hi : pc<2331 := by omega
  obtain ⟨_, ⟨s, i, v⟩, _, eq, ref⟩ := softmax_event_ref hp hX hf get (fun _ => nofun) lo hi
  have a := congrArg Cnt.s ref.ledger
  have b := congrArg Cnt.o ref.ledger
  obtain ⟨as,ao⟩ := site_polls s (eq ▸ site)
  change V5.pollRound 1257 _=i+s.afterS.toNat at a
  change V5.pollRound 2239 _=(if s.afterO then i else i-1) at b
  rw [as] at a
  rw [ao] at b
  simp only [Bool.toNat_true,ite_true] at a b
  omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.ExitShuffles -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem startup_far (st : Startup.Site) : st.pc≠2855 := by
  cases st <;> first | decide | (rename_i r; cases r <;> decide)

set_option maxRecDepth 10000 in
/-- A data lane exits only after every shuffle of the Softmax rounds: one for the startup, one
for each preloaded block and the loop's own. -/
theorem exit_shuffles {Q L m X h v pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (exit : X.get (h,v)=some ⟨pc,.exit⟩) (lane : h%L.block<128) :
    1+Iface.preloadCount Q L (h/L.block)+Lib.shflBase (Lib.blocksOf Q L (h/L.block))≤
      ((X.tr h).take v).countP Execution.isShfl ∧
    (Lib.blocksOf Q L (h/L.block)≠0 → 2+Iface.preloadCount Q L (h/L.block)+
      Lib.shflBase (Lib.blocksOf Q L (h/L.block))≤((X.tr h).take v).countP Execution.isShfl) := by
  have hg := lt_of_get hX exit
  obtain ⟨s,hs,_⟩ := good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX exit (by simp) ⟨control_tracked hp hX h v hg,fun _ _ => trivial⟩
  have at_pc := event_pcU (fun g hg => thread_sound hp hg) hX exit hs (by simp)
  have len := (List.getElem?_eq_some_iff.mp exit).1.le
  have nu := noUbBefore_of_get hX exit
  obtain ⟨_,bad⟩|⟨_,_,_,_,hc,fire⟩ := V5.Core.get_source hX exit
  · cases bad
  have ret := Lib.ret_pc' hc fire rfl
  obtain rfl : pc=2855 := by simpa [Lib.retPcs] using ret
  obtain ⟨s,n⟩ := s
  rcases s with s|⟨r,d⟩
  · exfalso
    exact startup_far s.site at_pc.symm
  rcases r with r|r
  swap
  · exfalso
    change 2855=Startup.Entry.pc r at at_pc
    cases r <;> contradiction
  cases r with
  | dispatch =>
    obtain ⟨wide,_⟩ := worker_warp hp hX len hs
    change 128≤h%L.block at wide
    omega
  | prologue w =>
    rcases d with d|⟨ent,d|⟨⟨⟩,d⟩⟩
    · have := d.site.pc_range
      change 2855=d.site.pc at at_pc
      omega
    · have range := d.site.pc_range
      change 2855=d.site.pc at at_pc
      rcases range with range|range
      · omega
      · rw [range] at at_pc
        exact absurd at_pc (by decide)
    · have bound : 1+Iface.preloadCount Q L (h/L.block)+Lib.shflBase ent.limit≤n .shfl :=
        shfl_epilogue hp hX len hs nu
      have limit := reached_limit hp hX hg len hs
      have count : n .shfl=((X.tr h).take v).countP Execution.isShfl := fcount hs _
      rw [limit] at bound
      refine ⟨by omega,fun nz => ?_⟩
      obtain ⟨_,_,past⟩ := shfl_epi hp hX len hs nu
      have site : d.site=.exit := by
        have eq := d.site.pc_range
        revert at_pc
        change 2855=d.site.pc → _
        generalize d.site=st
        intro h
        cases st <;> first | rfl | (exfalso; revert h; decide) |
          (exfalso; rename_i j; revert h j; decide +kernel)
      have lim := reached_loop hp hX hg len hs
      have skip : (epiEntry ent (h%L.block)).skip=false := by
        have : (epiEntry ent (h%L.block)).skip=decide (ent.limit=0) := lim.2
        rw [this,lim.1]
        simp [nz]
      have after := past (by rw [site]; rfl) skip
      rw [limit] at after
      dsimp only at after
      omega
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.ShuffleRound -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX

private theorem score_site (s : Site) (h : s.pc=1257) : s=.waitS := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- At a score poll the shuffles made so far are one for the startup, one for each
preloaded block, and the rounds before the poll's round. -/
public theorem score_shuffles {Q L m X g k l q ok ac sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,k)=some ⟨1257,.wait l q ok ac sc⟩) :
    ((X.tr g).take k).countP Execution.isShfl=
      1+Iface.preloadCount Q L (g/L.block)+Lib.shflBase (V5.pollRound 1257 ((X.tr g).take k)) := by
  have clean : ∀ f, (Event.mk 1257 (.wait l q ok ac sc)).kind≠.ub f := fun _ => nofun
  have hg := V5.Frame.lt_of_get hX get
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True)
    (fun g hg => thread_sound hp hg) hX get
    (fun _ f h => clean f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get hs clean
  have pc' : (thread Q L g).pc s=1257 := pc.symm
  obtain ⟨w,ent,d,c,rfl⟩ := (state_role s).softmax (by omega) (by omega)
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nu := Frame5.noUbBefore_of_get hX get
  have ref := (reached_table hf hg nu hs).2
  change Ref _ d (softCounts c) at ref
  have total := shfl_ordinal hp hX len hs nu
  have score := congrArg Cnt.s ref.ledger
  change c (.poll 1257)=d.i+d.site.afterS.toNat at score
  have count (key : Cls) : c key=((X.tr g).take k).countP (cls key) := fcount hs key
  change 1257=d.site.pc at pc
  have site : d.site=.waitS := score_site _ pc.symm
  rw [count] at score total
  have waitS : d.site.afterS.toNat=0 := by rw [site]; rfl
  rw [waitS] at score
  change V5.pollRound 1257 ((X.tr g).take k)=d.i+0 at score
  have inRound : shflInRound d.site d.i=0 := by rw [site]; rfl
  simp only [shflCount,inRound,Nat.add_zero] at total
  rw [score]
  exact total

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
end
end

/-! ## Softmax.Export.CollLast -/

section

public section

/-! # What follows a blocking event of the Softmax

A blocking event of the Softmax is followed by a state at no collective, except the wait for the
S tile's load (pc 1298) and the barrier at pc 2241, which precede shuffles. The machine does not
stop after them. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem blk_sites : ∀ s : Softmax.Site, s ≠ .epilogue → s.pc ∈ Lib.blockPcs →
    s = .setMaxReg ∨ s = .bar0 ∨ s = .ldS ∨ s = .waitLd ∨ s = .bar22 ∨ s = .bar23 ∨ s = .ldO ∨
    s = .waitLdO ∨ s = .bar24 ∨ s = .stO ∨ s = .waitStO ∨ s = .bar20 ∨ s = .tmemSt ∨
    s = .tmemWait ∨ s = .bar21 := by
  intro s
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem next_block {ent L g} (d : Softmax.Control.D) (ev : Event) (hx : d.site ≠ .epilogue)
    (hb : d.site.pc ∈ Lib.blockPcs) :
    ∃ d', Softmax.Control.next ent L g d ev = some (some d') ∧
      (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs) := by
  rcases blk_sites _ hx hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [Softmax.Control.next, h]
  all_goals first
    | exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩
    | (simp only [Softmax.Control.loopSite, Softmax.Control.advance]
       repeat' split
       all_goals exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩)

/-- The state before a blocking event of the Softmax is a Softmax state. -/
private theorem role_at {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {σ : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) (hk : k < (X.tr g).length)
    (inv : (thread Q L g).inv σ) (hr : 574 ≤ (thread Q L g).pc σ ∧ (thread Q L g).pc σ < 2331) :
    ∃ w e s n, σ = softState w e s n := by
  by_cases h574 : (thread Q L g).pc σ = 574
  · obtain ⟨s0, n⟩ := σ
    rcases s0 with st | ⟨r, s⟩
    · exfalso
      change st.site.pc = 574 at h574
      obtain ⟨site, tm, x, w⟩ := st
      dsimp only at h574
      cases site
      case enter r => cases r <;> exact absurd h574 (by decide)
      all_goals exact absurd h574 (by decide)
    · rcases r with r | r
      · cases r with
        | prologue w =>
          rcases s with d | ⟨e, d | ⟨u, d⟩⟩
          · exfalso
            have hx : d.site ≠ .exit := fun h => by
              simp [dataExit5, h] at inv
            change d.site.pc = 574 at h574
            generalize d.site = z at h574 hx
            revert h574 hx
            cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
          · exact ⟨w, e, d, n, rfl⟩
          · exfalso
            have := d.site.pc_range
            change d.site.pc = 574 at h574
            omega
        | dispatch w x =>
          exfalso
          rcases s with ⟨d, i⟩ | ⟨r, d⟩
          · change d.pc = 574 at h574
            revert h574; cases d <;> decide
          · cases r <;> change d.site.pc = 574 at h574 <;> generalize d.site = z at h574 <;>
              revert h574 <;> cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
      · exact (no_stub hp hX hk.le hs).elim
  · exact (state_role σ).softmax (by omega) hr.2

public theorem block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 574 ≤ e.pc ∧ e.pc < 2331) (hb : e.pc ∈ Lib.blockPcs) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e := by
  obtain ⟨σ, hs, -⟩ := event_table hf hX hp he hu
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have inv := (reached_table hf (V5.Frame.lt_of_get hX he) nu hs).1
  obtain ⟨w, ent, d, n, rfl⟩ := role_at hp hX hs hk inv (by rw [← pc]; exact hr)
  have hx : d.site ≠ .epilogue := fun h => by
    simp [epiExit5, h] at inv
  have step := V5.Frame.stateAt_succ (C := thread Q L) (X := X) he
  rw [hs] at step
  change e.pc = d.site.pc at pc
  obtain ⟨d', hd', hw⟩ := next_block (ent := ent) (L := L) (g := g) d e hx (pc ▸ hb)
  change _ = ((Control.next ent L g d e).map _ |>.map _ |>.map _ |>.map _) at step
  rw [hd'] at step
  simp only [Option.map_some] at step
  by_cases hxd : d'.site = .epilogue
  · have en := V5.SiteMachine.enter_some (P := softEx ent L g)
      (R := fun _ : Unit => Ref.Epilogue.machine (epiEntry5 ent (g % L.block)) L g)
      (exit := epiExit5) (d := d') (i := ()) (by simp [epiExit5, hxd])
    rw [en] at step
    exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
      (fun h2 => absurd (collAt_iff_warp.mp h2)
          (by
            show ¬ isWarpAt (Epilogue.Site.pc (({} : Epilogue.Control.D).site)) = true
            decide +kernel))
  · have en : (softEx ent L g).enter
        (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 ent (g % L.block)) L g) epiExit5 d' =
        .inl d' := V5.SiteMachine.enter_none (by simp [epiExit5, hxd])
    rw [en] at step
    exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
      (fun h2 => pc ▸ hw (collAt_iff_warp.mp h2))

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.RescaleDecl -/

section

/-! # The rescale multiplications are not declined

The 64 `mul.f32` of pcs 2262 to 2325 multiply the rescale factor (register 507) by the words the
accumulator load of pc 2260 returned (registers 1547 and on). Both are numbers: the factor is
`alphaVal` of a number or `-inf`, the words come from the load (`OTyp`). The state before the wait
of pc 2261 has them, the window keeps them, and the product of two numbers is defined. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX.V5.Step (readERealOpnd_reg)
open PhaseFacts (evAtB no_tau_evAt)
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Assumption Data Lib

variable {Q : Params} {L : Launch} {g : Nat}

set_option maxRecDepth 100000

private def rsWin : List (Nat × Nat) := [(2262, 2326)]
private def rsR : List Nat := 507 :: ovRegs

private theorem rs_fwd : fwdOk rsWin rsR = true := by decide +kernel
private theorem rs_enter : enterOk rsWin 0 = true := by decide +kernel
private theorem rs_zero : inS rsWin 0 = false := by decide +kernel
private theorem rs_events : ∀ q ∈ entryEvents rsWin, q = 2261 ∨ q = 2326 := by decide +kernel
private theorem rs_keep : (match kernel.code[2261]? with
    | some ins => rsR.all (fun r => !(EventFrame.eventWrites ins.op).contains r)
    | none => true) = true := by decide +kernel
private theorem rs_ev : evAtB kernel 2326 = true := by decide +kernel

private theorem rs_site (s : Site) (h : s.pc = 2261) : s = .waitLdO := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem rs_scan : scanCode (fun pc ins =>
    !(decide (2262 ≤ pc) && decide (pc ≤ 2325)) || match ins.op with
      | .float f => arith2 .mul 1 f (.reg 507) (.reg (1547 + (pc - 2262)))
      | _ => false) kernel.code 0 = true := by
  decide +kernel

/-- **The rescale multiplication of the pcs 2262 to 2325 is not declined.** -/
public theorem rescale_decl {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (hO : ∀ k a vals sh, X.get (g, k) = some ⟨2260, .tc (.ld a vals sh)⟩ → ∀ x ∈ vals,
      SK.fl.Has x)
    (lane : g % L.block < 128) (hl : Iface.LaneState L X g t) (h1 : 2262 ≤ t.pc)
    (h2 : t.pc ≤ 2325) {i : Instr} (hc : kernel.code[t.pc]? = some i) :
    execIdealFloat L g t i.op ≠ none := by
  have hin : inS rsWin t.pc = true := by simp only [inS, rsWin]; simp; omega
  obtain ⟨k, e, t0, hk, hr1, ⟨s, hes⟩, hev, hin0, hrt, hkeep⟩ :=
    lane_set rs_fwd rs_enter rs_zero hl hin
  have hpost := post_pc hes
  have h61 : e.pc = 2261 := by
    rcases rs_events e.pc (by simpa [entryEvents] using hev) with h | h
    · exact h
    · exfalso
      have h0 : t0.pc = 2326 := by
        have := EventFrame.estep_source_pc hes
        simp only [inS, rsWin] at hin0; simp at hin0; omega
      rcases Relation.ReflTransGen.cases_head hrt with rfl | ⟨c1, hc1, -⟩
      · omega
      · exact no_tau_evAt (by rw [h0]; exact rs_ev) hc1
  have get : X.get (g, k) = some e := hk
  obtain ⟨ent, y, sp, hsite, hat, hes', ni, ot⟩ := lane_stop_o hp hX hf hS h5 hO lane get hr1
    (by omega) (by omega)
  have hy := rs_site _ (hsite.trans h61)
  have hDA := softVal_dataAt hat
  have hsp : ∀ r ∈ rsR, sp.regs r = some (rsV L y.v r) := fun r hr => by
    refine hDA (r, rsV L y.v r) ?_
    simp only [Ref.SoftmaxVals.dF, Ref.SoftmaxVals.dFS, hy, Ref.SoftmaxVals.rsFacts0]
    refine List.mem_map.mpr ⟨r, ?_, rfl⟩
    simp only [rsR, List.mem_cons, ovRegs, List.mem_map, List.mem_range] at hr
    rcases hr with rfl | ⟨j, hj, rfl⟩ <;> simp
    omega
  have ht0 : ∀ r ∈ rsR, t0.regs r = sp.regs r := fun r hr => by
    obtain ⟨ins, hci, -, -⟩ := EventFrame.estep_event_source hes'
    have spc := EventFrame.estep_source_pc hes'
    have hkp : (match kernel.code[e.pc]? with
        | some ins => rsR.all (fun r => !(EventFrame.eventWrites ins.op).contains r)
        | none => true) = true := by rw [h61]; exact rs_keep
    rw [spc, hci] at hkp
    exact estep_keeps hes' ins hci r (by simpa using List.all_eq_true.mp hkp r hr)
  have hv : ∀ r ∈ rsR, ∃ x : ℝ, readERealOpnd t .f32 (.reg r) = some (.ok (x : EReal)) := by
    intro r hr
    have hr' := hr
    simp only [rsR, List.mem_cons, ovRegs, List.mem_map, List.mem_range] at hr'
    have ht : t.regs r = some (rsV L y.v r) := by rw [hkeep r hr, ht0 r hr]; exact hsp r hr
    have hfl : SK.fl.Has (rsV L y.v r) := by
      rcases hr' with rfl | ⟨j, hj, rfl⟩
      · rw [show rsV L y.v 507 = Lib.alphaVal (scaleW L) y.v.m y.v.mx 507 by simp [rsV]]
        exact alpha_real (scaleW_has hp) ni.m ni.mx
      · have e : rsV L y.v (1547 + j) = y.v.ov.getD j (b32 0) := by
          simp [rsV, show 1547 ≤ 1547 + j ∧ 1547 + j < 1611 by omega, PTX.V5.Core.b32,
            V5.Core.b32]
        rw [e]
        by_cases hj' : j < y.v.ov.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
          exact ot _ (List.getElem_mem hj')
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact zero_has
    obtain ⟨x, hx⟩ := SK.reads_fl (k := .fl) rfl hfl
    exact ⟨x, by rw [readERealOpnd_reg ht, hx]⟩
  have hs := scanCode_get rs_scan hc
  rw [Nat.zero_add] at hs
  rcases Bool.or_eq_true_iff.1 hs with hs | hs
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hs
    omega
  cases hop : i.op with
  | float f =>
    rw [hop] at hs
    obtain ⟨x, hx⟩ := hv 507 (by simp [rsR])
    obtain ⟨y', hy'⟩ := hv (1547 + (t.pc - 2262)) (by
      simp only [rsR, List.mem_cons, ovRegs, List.mem_map, List.mem_range]
      exact Or.inr ⟨t.pc - 2262, by omega, rfl⟩)
    exact ideal_mul1 hs hx hy' (mulEReal_real _ _)
  | _ => rw [hop] at hs; simp at hs

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.PWordsAt -/

section

/-! # The words of the probability store are pairs of `bf16` numbers

At the store of pc 1009 the thread's value state holds the exponent window's facts, whose pack
words are the 32 registers the store reads (`tm_typed`): typed when the window's inputs are, which
the value state's typing gives (`soft_ni`, `xV_expIn`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open RegisterFacts (holds_mem mem_factsFrom)
open PTX PTX.Proof Control Data Soft

variable {Q : Params} {L : Launch} {g : Nat}

private theorem site_1009 (s : Site) (h : s.pc = 1009) : s = .tmemSt := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem tm_reg : ∀ p < 32, 1677 + p ∈ kTm := by decide +kernel

/-- **Every word of the probability store is a pair of `bf16` numbers**, when the score loads
return numbers and the shuffles of pc 1838 send and bring numbers or `-inf`. -/
public theorem pword_event {m : Mem0} {X : Execution} {k a : Nat} {vals : List Value}
    {sh : TcShape} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (get : X.get (g, k) = some ⟨1009, .tc (.st a vals sh)⟩) :
    ∀ v ∈ vals, ∃ x y : ℝ, v = .pair (.float .bf16 x) (.float .bf16 y) := by
  have clean : ∀ f, (Event.mk 1009 (.tc (.st a vals sh))).kind ≠ .ub f := fun _ => nofun
  obtain ⟨w, ent, y, n, t, ins, o, hsc, -, hs, atpc, ht, hc, fire, hst⟩ :=
    soft_fired5 hp hX get clean (by show 574 < 1009; omega) (by show 1009 < 2331; omega)
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nub := Frame5.noUbBefore_of_get hX get
  have lane : g % L.block < 128 := data_warp hp hX len hsc
  obtain ⟨typ, ni⟩ := soft_ni hp hX hf hS (h5 lane) k len _ hs nub w ent y n rfl
  have site : y.c.site = .tmemSt := site_1009 _ atpc
  change kernel.code[1009]? = some ins at hc
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1009))
  have hm0 : m0 y = y.v.mp := by simp [m0, site]
  have hE : ExpIn (xV ent L g y) := xV_expIn hp typ (by rw [hm0]; exact ni.mp) ni.mx
  have hF := x_facts ht hst
  rw [xF_tmemSt site hE] at hF
  obtain ⟨hl0, hvals⟩ := TcOperands.fires_tcSt_valsAny (sh := .s16x32bx2 32)
    (fun s h => nomatch h) fire rfl
  have hl : vals.length = 32 := hl0
  intro v hv
  obtain ⟨p, hpv, rfl⟩ := List.getElem_of_mem hv
  have hp32 : p < 32 := by
    have := hpv
    rw [hl] at this
    simpa using this
  have hk := tm_reg p hp32
  have hreg := holds_mem hF (mem_factsFrom (val := vP2 (vP1 (xE ent L g y))) hk)
  have hv' := hvals p hpv (1677 + p) (by interval_cases p <;> rfl)
  rw [hreg] at hv'
  rw [← Option.some.inj hv']
  exact tm_typed hE _ hk

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.SumWord -/

section

/-! # The word a lane sends at pc 2234 is a number

The row sum (register 1529) is one of the registers the exponent window leaves; it is a number when
the window's inputs are typed (`exp_typed`, `xV_expIn`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open RegisterFacts (holds_mem mem_factsFrom)
open PTX PTX.Proof Control Data Soft

variable {Q : Params} {L : Launch} {g : Nat}

private theorem site_2234 (s : Site) (h : s.pc = 2234) : s = .shfl6 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **The shuffle at pc 2234 is the `bfly` by 16 and its word is a number**, when the score loads
return numbers and the shuffles of pc 1838 send and bring numbers or `-inf`. -/
public theorem sent_sum {m : Mem0} {X : Execution} {k : Nat} {mode : ShflMode} {b c : Nat}
    {recv : Value} {ok : Bool} {sent : Value} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (get : X.get (g, k) = some ⟨2234, .shfl mode sent b c recv ok⟩) :
    mode = .bfly ∧ b = 16 ∧ c = 31 ∧ SK.fl.Has sent := by
  have clean : ∀ f, (Event.mk 2234 (.shfl mode sent b c recv ok)).kind ≠ .ub f := fun _ => nofun
  obtain ⟨w, ent, y, n, t, ins, o, hsc, -, hs, atpc, ht, hc, fire, hst⟩ :=
    soft_fired5 hp hX get clean (by show 574 < 2234; omega) (by show 2234 < 2331; omega)
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nub := Frame5.noUbBefore_of_get hX get
  have lane : g % L.block < 128 := data_warp hp hX len hsc
  obtain ⟨typ, ni⟩ := soft_ni hp hX hf hS (h5 lane) k len _ hs nub w ent y n rfl
  have site : y.c.site = .shfl6 := site_2234 _ atpc
  change kernel.code[2234]? = some ins at hc
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2234))
  obtain ⟨same, hm, hb, hc⟩ :=
    Lib.shfl_operand (n := 16) (m := (16 : Nat)) (bv := 16) rfl rfl fire rfl
  have hE : ExpIn (xV ent L g y) := xV_expIn hp typ (by simp [m0, site]; exact ni.m) ni.mx
  have hF := x_facts ht hst
  rw [xF_round (by rw [site]; rfl) hE] at hF
  have k1 : 1529 ∈ xKeys := by decide +kernel
  have hreg := holds_mem hF (mem_factsFrom (val := xE ent L g y) k1)
  refine ⟨hm, hb, hc, ?_⟩
  rw [Option.some.inj (same.symm.trans hreg)]
  have := exp_typed hE (show 1529 ∈ runE2.outs by decide +kernel)
  simp only [ExpTy] at this
  exact this

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.Exp2Late -/

section

/-! # The inputs of the software `exp2` instances are numbers or `-inf`

A state of the lane that the local steps reach from the state after the shuffle of pc 1838, at
the start of instance `i` of the software `exp2`, has the shifted score of the instance in the
register it reads, a number or `-inf` when the window's inputs are typed (`exp_path`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open RegisterFacts (mem_factsFrom)
open PTX PTX.Proof PTX.Assumption Control Data Soft

variable {Q : Params} {L : Launch} {g : Nat}

set_option maxRecDepth 100000

private theorem exp2_core {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (hl : Iface.LaneState L X g t) {i : Nat} (hi : i < 16) (hpc : t.pc = swPc i) :
    ∃ x : EReal, readERealOpnd t .f32 (.reg (swX (swPc i))) = some (.ok x) ∧ x ≠ ⊤ := by
  have hp1 : 1839 ≤ t.pc := by simp only [hpc, swPc]; omega
  have hp2 : t.pc < 2234 := by simp only [hpc, swPc]; omega
  obtain ⟨m, sent, recv, vH, V, t0, -, -, -, hE, hV, hAt, ht⟩ := exp_front hp hX hf hS h5 hl hp1 hp2
  obtain ⟨t1, a1, q1⟩ := exp_path (L := L) (g := g) m sent recv vH hE hV
    (n := i) hi.le hAt ht (by rw [hpc]) hp2.le
  obtain ⟨a11, -, -, -, a15⟩ := a1
  have e1 : t.pc = t1.pc := by rw [hpc, a11]
  obtain rfl := Lib.rtg_fwd_unique (L := L) (g := g) (lo := 1839) (hi := 2234)
    (Lib.entryOk_fwd exp_entry_ok) q1
    (by omega) (by omega) e1
  obtain ⟨-, k1, -, k3, -, -⟩ := kE_ok
  have hx : swX (swPc i) ∈ kE1 := by simpa using List.all_eq_true.mp k1 i (by simpa using hi)
  have hxr : swX (swPc i) ∈ xRegs := by
    simpa [xRegs] using List.all_eq_true.mp k3 i (by simpa using hi)
  have hmem := swKs_mem (K := kE1) (fun j hj => swDis_xw hi hj) hx
  have hval := RegisterFacts.holds_mem a15 (mem_factsFrom (val := swVs (vE1 V) i) hmem)
  rw [swVs_other fun j hj => swDis_xy hi hj] at hval
  obtain ⟨xv, hxv, hxt⟩ := ni_read (vE1_has hE hxr)
  exact ⟨xv, by simp only [readERealOpnd, readReg, hval, pure, Except.pure, hxv], hxt⟩


/-- **The input of a software `exp2` instance** at a state the lane reaches. -/
public theorem exp2_state {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (hl : Iface.LaneState L X g t) (hs : Assumptions.emuSites.contains t.pc = true)
    (asg : List (Assumptions.EmuSlot × Nat))
    (hasg : Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop t.pc) [] = some asg) :
    ∃ x : EReal, readERealOpnd t .f32 (.reg (Assumptions.emuReg asg .x)) = some (.ok x) ∧
      x ≠ ⊤ := by
  obtain ⟨i, hi, hpc⟩ : ∃ i, i < 16 ∧ t.pc = swPc i := by
    simp only [Assumptions.emuSites, List.contains_iff_mem, List.mem_map, List.mem_range] at hs
    obtain ⟨i, hi, e⟩ := hs
    exact ⟨i, hi, by simp only [swPc]; omega⟩
  have e : asg = Lib.emuAsg t.pc := by simp [Lib.emuAsg, hasg]
  have := exp2_core hp hX hf hS h5 hl hi hpc
  subst e
  rw [hpc] at *
  exact this

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.SumDecl -/

section

/-! # The sums of the exponentials and the row sum are not declined

Pcs 2201 to 2233 add pairs of exponentials and their halves: the state is the one after a prefix
of the run of the exponentials (pcs 2089 to 2233), whose registers have the kinds the run
accepts. Pc 2235 adds the lane's row sum to the one it received at pc 2234: both are numbers. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX.V5.Step (addEReal_coe)
open RegisterFacts (factsFrom mem_factsFrom)
open PTX PTX.Proof PTX.Assumption Data

variable {Q : Params} {L : Launch} {g : Nat}

set_option maxRecDepth 100000

/-- **The unrounded sums of pcs 2201 to 2233 are not declined.** -/
public theorem sum_decl {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (hl : Iface.LaneState L X g t) (h1 : 2201 ≤ t.pc) (h2 : t.pc ≤ 2233) {i : Instr}
    (hc : kernel.code[t.pc]? = some i) (hd : Iface.declineOp i.op = true) :
    execIdealFloat L g t i.op ≠ none := by
  obtain ⟨m, sent, recv, vH, V, t0, -, -, -, hE, hV, hAt, ht⟩ :=
    exp_front hp hX hf hS h5 hl (by omega) (by omega)
  obtain ⟨t1, a1, q1⟩ := exp_path (L := L) (g := g) m sent recv vH hE hV
    (n := 16) le_rfl hAt ht (by simp only [swPc]; omega) (by omega)
  obtain ⟨h0, hsub, hacc, hft, hF⟩ := a1
  have e0 : t1.pc = 2089 := by rw [h0]; simp [swPc]
  obtain ⟨-, -, k3, -, -, -⟩ := kE_ok
  have hs : ∀ r ∈ runE2.live, t1.regs r = some (vE2 V r) := fun r hr =>
    RegisterFacts.holds_mem hF
      (mem_factsFrom (List.contains_iff_mem.mp (List.all_eq_true.mp k3 r hr)))
  have hW : ∀ r, (kE20 r).Has (vE2 V r) := fun r => by
    by_cases h1 : r ∈ xRegs
    · simpa [kE20, h1] using vE2_x hE h1
    · by_cases h2 : r ∈ swOuts
      · simpa [kE20, h1, h2] using vE2_y hE h2
      · simp [kE20, h1, h2, Kd.Has]
  have allFacts (dom : List Nat) (h : ∀ r ∈ dom, t1.regs r = some (vE2 V r)) :
      V5.Cert.Holds t1.regs (factsFrom dom (vE2 V)) := by
    induction dom with
    | nil => trivial
    | cons r rest ih =>
      exact ⟨h r (by simp), ih fun s hs => h s (List.mem_cons_of_mem _ hs)⟩
  have hstart : V5.Cert.At t1 2089 (Gen.ex2_facts0 (vE2 V)) :=
    ⟨e0, hsub, hacc, hft, allFacts runE2.live hs⟩
  obtain ⟨j, hj, hat⟩ := Gen.exponentPrefix_at hstart q1 (fun w hw hr => by
    have hd := (Lib.rtg_fwd (L := L) (g := g) (lo := 1839) (hi := 2234)
      (Lib.entryOk_fwd exp_entry_ok) hr (by omega) (by omega)).1
    omega) (by omega)
  exact e2_decl_core hW hj hat hc hd

private theorem no_into_2235 : Lib.scanCode (fun pc ins =>
    (!ins.guard.isSome || pc + 1 != 2235) &&
      (!ins.op.isLocal || !(Lib.succs pc ins.op).contains 2235)) kernel.code 0 = true := by
  decide +kernel

private theorem win_fwd0 : Lib.fwdOk packWin [] = true := by decide +kernel

private theorem tau_not_2235 {u v : TState} (h : Tau kernel Assumptions.all L g u v)
    (hv : v.pc = 2235) : False := by
  obtain ⟨ins, hc, -, hk⟩ := Lib.win_cases h
  have := Lib.scanCode_get no_into_2235 hc
  rw [Nat.zero_add] at this
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at this
  rcases hk with ⟨hs, hp, -⟩ | ⟨hl, hp, -⟩
  · have hs' : ins.guard ≠ none := by simpa [Option.isSome_iff_ne_none] using hs
    exact this.1.resolve_left (by simpa using hs') (by omega)
  · rcases this.2 with h2 | h2
    · rw [hl] at h2
      cases h2
    · exact absurd (List.contains_iff_mem.mpr (hv ▸ hp)) (by rw [h2]; simp)

/-- **The row sum added to the received one at pc 2235 is not declined**, when the sums the
shuffle of pc 2234 sends and brings in are numbers. -/
public theorem sum_add_decl {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (hR : ∀ k mode sent b c recv ok, X.get (g, k) = some ⟨2234, .shfl mode sent b c recv ok⟩ →
      SK.fl.Has recv)
    (hl : Iface.LaneState L X g t) (hpc : t.pc = 2235) {i : Instr}
    (hc : kernel.code[t.pc]? = some i) : execIdealFloat L g t i.op ≠ none := by
  have hin : Lib.inS packWin t.pc = true := by simp only [Lib.inS, packWin, hpc]; simp
  obtain ⟨k, e, t0, hk, -, ⟨s, hes⟩, -, -, hrt, -⟩ :=
    Lib.lane_set win_fwd0 packWin_enter packWin_zero hl hin
  have t0t : t0 = t := by
    rcases Relation.ReflTransGen.cases_tail hrt with h | ⟨u, -, hu⟩
    · exact h.symm
    · exact (tau_not_2235 hu hpc).elim
  obtain ⟨ins, hcs, hnl, hfi⟩ := EventFrame.estep_event_source hes
  have hpost := Lib.post_pc hes
  have h0 : t0.pc = 2235 := by rw [t0t]; exact hpc
  have hs2234 : s.pc = 2234 := by
    have : s.pc = 2234 ∨ s.pc = 2235 := by omega
    rcases this with h | h
    · exact h
    · rw [h, (show kernel.code[2235]? = _ from (code_at% 2235))] at hcs
      obtain rfl := (Option.some.inj hcs).symm
      simp [Op.isLocal] at hnl
  rw [hs2234, (show kernel.code[2234]? = _ from (code_at% 2234))] at hcs
  obtain rfl := Option.some.inj hcs
  rw [hs2234] at hfi
  obtain ⟨v, bv, cv, recv, ok, hv, he, ht0⟩ := fires_shfl_register hfi
  subst he
  have r1529 : t.regs 1529 = some v := by
    rw [← t0t, ht0]
    simpa [PTX.next, setReg] using hv
  have r1530 : t.regs 1530 = some recv := by
    rw [← t0t, ht0]
    simp [PTX.next, setReg]
  have get : X.get (g, k) = some ⟨2234, .shfl .bfly v bv cv recv ok⟩ := hk
  obtain ⟨-, -, -, hsum⟩ := sent_sum hp hX hf hS h5 get
  have hr := hR k _ _ _ _ _ _ get
  rw [hpc, (show kernel.code[2235]? = _ from (code_at% 2235))] at hc
  obtain rfl := (Option.some.inj hc).symm
  obtain ⟨x, hx, ⟨a, rfl⟩⟩ := Data.rd_sk (k := .fl) (r := 1529) rfl r1529 hsum
  obtain ⟨y, hy, ⟨b, rfl⟩⟩ := Data.rd_sk (k := .fl) (r := 1530) rfl r1530 hr
  exact Data.ideal_add1 (by simp [Data.arith2]) hx hy (by rw [addEReal_coe]; simp)

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
