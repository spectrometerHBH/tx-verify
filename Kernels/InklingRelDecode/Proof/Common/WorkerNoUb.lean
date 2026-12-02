-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Step.RegIssueAny
import Lemmas.Hw.Step.BarArrival
public import Kernels.InklingRelDecode.Proof.Common.StartupWords
public import Kernels.InklingRelDecode.Proof.Common.WorkerReads
import Kernels.InklingRelDecode.Proof.Mma.Operands
import Kernels.InklingRelDecode.Proof.Startup.Export.AllocSteps

/-! ## Common.WorkerNoUb -/

section

public section

/-! # No undefined behaviour in a worker lane

A worker lane's states are the startup's and the dispatch warp's (`worker_lane`); on the native
thread machine (`lane_noUb`) the dispatch warp's steps are strict, its templates are not undefined
behaviour and it dies only on the exit (`worker_stepFor5`, `worker_safe`, `worker_live`), given
the table's reference at the state, the zero base word, the page words of the loader, and the
broadcast word `7`. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- A block-table read of the native loader returns bytes that rebuild to a value. -/
private theorem page_rebuild5 {R0 : Nat → Option Value} {a bs}
    {lo hi : Nat} {d : Loader.D} {t : TState} {ins : Instr} {o : Option TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨d.site.pc, .rd a bs⟩) (hat : Ref.Loader.AtD Q L g R0 d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (fire : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ⟨d.site.pc, .rd a bs⟩ o)
    (hh : hi = Lib.blocksOf Q L (g / L.block)) (hr : Loader.Ref lo hi d)
    (site : d.site.pc = 2382 ∨ d.site.pc = 2399) : ∃ v, rebuild 3 bs = .ok v := by
  obtain ⟨j, s, hj, hj31, hse, hs, rfl⟩ := Loader.page_acc5 hp hg hat hc fire hh hr site
  have hz := (Lib.coordinate_bounds hp hg).2.2
  have ro := LaunchReads.of_forall (hX.asm _ (show Assumptions.inputReadOnly ∈
    Assumptions.all by simp [Assumptions.all]))
  exact ⟨_, LaunchReads.value (v := b32 (Q.page ((L.ctaidOf (g / L.block)).get .z) s)) hX
    ro he (by rcases site with h | h <;> rw [h] <;> decide) rfl (fun _ _ => trivial)
    (fun j hj => by
      change m ⟨.global, 0, _ + j⟩ = _
      rw [Nat.mul_comm Q.strideBt]
      exact hp.btInput _ hz s hs j hj) (by decide : 0 < 4) rfl⟩

private theorem wordBits_eq (v : Value) : Ref.Mma.wordBits v = (Ref.Mma.wordBits v) := by
  cases v <;> rfl

/-- What a worker state at an event's index has: the table's reference, the zero base word, the
warp's range. -/
private theorem context (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) (hg : g < L.threads) {j w x d n}
    (hj : j ≤ (X.tr g).length) (nu : Frame5.NoUbBefore X g j)
    (hd : V5.Frame.stateAt (thread Q L) X g j = some (some (.inr ⟨.inl (.dispatch w x), d⟩, n))) :
    workerInv Q L g w x d n ∧ w = b32 0 ∧ 128 ≤ g % L.block ∧ x.toNat < 8 := by
  obtain ⟨low, eq⟩ := worker_warp hp hX hj hd
  refine ⟨(reached_table hf hg nu hd).2, recorded_zero hp hX base hj nu hd, low, ?_⟩
  have blk : g % L.block < 256 := by rw [hp.block]; exact Nat.mod_lt _ (by decide)
  rw [eq, BitVec.toNat_ofNat]
  omega

/-- **A worker lane has no undefined behaviour.** -/
theorem worker_noUb (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) (words : RoleBytes L X)
    (pair : CountBytes Q L X) (hg : g < L.threads) (hw : 128 ≤ g % L.block)
    (he : X.get (g, k) = some e) (f : Fault) : e.kind ≠ .ub f := by
  have hC : ∀ g < L.threads, (thread Q L g).Sound := fun g hg => thread_sound hp hg
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  refine lane_noUb hp hX hf base hg he
    (Rest := fun d => ∃ w x d' n, d = (.inr ⟨.inl (.dispatch w x), d'⟩, n)) ?_ ?_ ?_ ?_ ?_ f
  case refine_1 =>
    intro j d hj hd
    rcases worker_lane hp hX hw (by omega) hd with ⟨s, n, rfl⟩ | h
    exacts [.inl ⟨s, n, rfl⟩, .inr h]
  case refine_2 =>
    intro σ hσ _
    rcases worker_lane hp hX hw hk hσ with ⟨s, n, rfl⟩ | h
    exacts [.inl ⟨s, n, rfl⟩, .inr h]
  case refine_3 =>
    rintro j dj ej ⟨w, x, d', n, rfl⟩ hej hd nuj
    have hj : j ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp hej).1.le
    have nu : Frame5.NoUbBefore X g j := fun u hu => nuj u (by omega)
    obtain ⟨inv, hw0, -, -⟩ := context hp hX hf base hg hj nu hd
    have hu : ∀ f, ej.kind ≠ .ub f := fun f => nuj j (by omega) ej hej f
    have pc := Frame5.event_pcU hC hX hej hd hu
    have sf : (workerCode5 Q L g w x).StepFor d' ej := by
      refine worker_stepFor5 hp ⟨0, by rw [workerRegs5_463, hw0]⟩ d' ej ?_ ?_
      · rintro r s rfl
        refine ⟨fun hs => ?_, fun ⟨u, hu'⟩ => ?_⟩
        · have href := inv.2.1
          simp only [Loader.Ref, hs] at href
          rw [href.1, href.2]
          exact ⟨rfl, rfl⟩
        · intro a bs v hk hv
          have resp := loader_page_response hp hX hej hd inv.2.1
          unfold Loader.PageResponse at resp
          rw [hu', hk] at resp
          obtain ⟨_, _, _, _, rfl⟩ := resp v hv
          exact ⟨_, rfl⟩
      · rintro r s rfl
        refine ⟨fun hs => ?_, fun hs => ?_⟩
        · have hc := (inv.2.1 (by rw [hs]; rfl)).1
          rwa [wordBits_eq]
        · intro a b c y ok hk
          have site : ej.pc = 2464 ∨ ej.pc = 2512 := by
            rw [pc]
            rcases hs with h | h <;> simp [h, Mma.Site.pc]
          have he' : X.get (g, j) = some ⟨ej.pc, .shfl .idx a b c y ok⟩ := by
            rw [hej]
            obtain ⟨epc, ek⟩ := ej
            change ek = _ at hk
            rw [hk]
          rw [Mma.Export.broadcast_seven hp hX hf words inv.1 he' site]
          rfl
    have hfrag : (fragV Q L g (.inl (.dispatch w x))).StepFor d' ej :=
      fun ins hat hinv hc hfire => sf ins hat hinv hc hfire
    intro t u ins hat hinv hc hfire
    exact V5.SiteMachine.counted_stepFor
      (C := V5.SiteMachine.branch (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
        (T5.gatedExit Startup.enterOf (sel L g)))
      (cls := cls) (V5.SiteMachine.branch_inr_stepFor hfrag) n ins hat hinv hc hfire
  case refine_4 =>
    intro σ t ins ⟨w, x, d', n, hσ'⟩ hσ hJ hpc hgood hc f'
    subst hσ'
    obtain ⟨inv, hw0, -, hx⟩ := context hp hX hf base hg hk (Frame5.noUbBefore_of_get hX he) hσ
    exact worker_safe hp hg hw0 hx d' inv hgood.1 hc f'
  case refine_5 =>
    rintro i d v ⟨w, x, d', n, rfl⟩ hv hd hJ nui hn
    have hik : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hv).1
    have nu : Frame5.NoUbBefore X g i := fun u hu => nui u (by omega)
    obtain ⟨inv, hw0, hw', hx⟩ := context hp hX hf base hg hik.le nu hd
    have hu : ∀ f, v.kind ≠ .ub f := fun f => nui i (by omega) v hv f
    obtain ⟨t, ins, o, hat, hi, hc, hfi⟩ := Frame5.fired_siteU hC hX hv hd hu
    have pc := Frame5.event_pcU hC hX hv hd hu
    have hn' : (workerCode5 Q L g w x).next d' v = none := by
      change (((workerCode5 Q L g w x).next d' v).map _).map _ = none at hn
      exact Option.map_eq_none_iff.mp (Option.map_eq_none_iff.mp hn)
    have blk : g % L.block < 256 := by rw [hp.block]; exact Nat.mod_lt _ (by decide)
    refine worker_live hp hg ⟨by omega, by omega⟩
      (decide (((X.tr g).take i).countP (Execution.isBarId 1) = 1)) d' inv hat hc hfi hu
      ?_ ?_ ?_ hn'
    · rintro r rfl hr ac bs hkd
      obtain ⟨pv, kv⟩ := v
      change kv = _ at hkd
      subst hkd
      change pv = r.site.pc at pc
      rw [hr] at pc
      have hv' : X.get (g, i) = some ⟨2340, .rd ac bs⟩ := by rw [← show pv = 2340 from pc]; exact hv
      simpa only [decide_eq_true_eq, b32, V5.Core.b32] using words hv'
    · rintro r s rfl hs ac bs hkd
      obtain ⟨pv, kv⟩ := v
      change kv = _ at hkd
      subst hkd
      have resp := loader_response hp hX pair hv hd
      rcases hs with hs | hs | ⟨u, hs⟩
      · simp only [Loader.PairResponse, hs] at resp
        rw [resp]
        exact ⟨_, V5.Core.rebuild_b32 _⟩
      · simp only [Loader.PairResponse, hs] at resp
        rw [resp]
        exact ⟨_, V5.Core.rebuild_b32 _⟩
      · change pv = s.site.pc at pc
        subst pc
        have site : s.site.pc = 2382 ∨ s.site.pc = 2399 := by
          rw [hs]; cases u <;> simp [Loader.Site.pc]
        obtain ⟨R, -, hat'⟩ := hat
        exact page_rebuild5 hp hX hg hv hat' hc hfi rfl inv.2.1 site
    · rintro r s rfl hs ac bs hkd
      obtain ⟨pv, kv⟩ := v
      change kv = _ at hkd
      subst hkd
      change pv = s.site.pc at pc
      rw [hs] at pc
      have hv' : X.get (g, i) = some ⟨2423, .rd ac bs⟩ := by rw [← show pv = 2423 from pc]; exact hv
      obtain ⟨j, -, -, val⟩ := pair hv' (.inr rfl)
      rw [val]
      exact ⟨_, V5.Core.rebuild_b32 _⟩

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.NoUb -/

section

public section

/-! # An undefined-behaviour event is in a data lane past the startup

Every worker lane is free of undefined behaviour (`worker_noUb`), and so is a lane all of whose
events up to the one at hand are at pcs of the startup (`Startup.Export.noUb_early`). So an
undefined-behaviour event of a consistent execution is in a data lane (index below 128 in its
block) that has executed an instruction at pc 27 or above. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem ub_past_startup (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) (words : RoleBytes L X)
    (pair : CountBytes Q L X) {g k pc : Nat} {f : Fault}
    (he : X.get (g, k) = some ⟨pc, .ub f⟩) :
    g % L.block < 128 ∧ ∃ j ≤ k, ∃ e, X.get (g, j) = some e ∧ 27 ≤ e.pc := by
  have hg := V5.Frame.lt_of_get hX he
  refine ⟨?_, ?_⟩
  · by_contra hw
    exact worker_noUb hp hX hf base words pair hg (by omega) he f rfl
  · by_contra left
    refine Startup.Export.noUb_early hp hX hf base hg he (fun j hj e' hj' => ?_) f rfl
    by_contra big
    exact left ⟨j, hj, e', hj', by omega⟩

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end
