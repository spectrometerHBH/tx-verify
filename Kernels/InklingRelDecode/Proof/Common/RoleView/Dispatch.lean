-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Common.WorkerBalance

/-! ## Common.RoleView.Dispatch -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Common.RoleView
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem at_dispatch {Q L m X g k p} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {σ : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) (hk : k < (X.tr g).length)
    (inv : (thread Q L g).inv σ) (hpc : (thread Q L g).pc σ = p)
    (h : 2333 ≤ p ∧ p ≤ 2338 ∨ p = 2557 ∨ p = 2558 ∨ 2853 ≤ p ∧ p ≤ 2854) :
    ∃ (w : Value) (x : BitVec 64) (d : Dispatch.D) (n : Cls → Nat),
      σ = (.inr ⟨.inl (.dispatch w x), .inl d⟩, n) ∧ d.site ≠ .loaderEntry ∧
        d.site ≠ .mmaEntry := by
  obtain ⟨s0, n⟩ := σ
  rcases s0 with st | ⟨r, s⟩
  · exfalso
    simp [T5.gatedExit_none] at inv
    change st.site.pc = p at hpc
    subst hpc
    obtain ⟨site, tm, x, w⟩ := st
    cases site <;> simp [Startup.enterOf, Startup.Site.pc] at inv h
  · rcases r with r | r
    · cases r with
      | prologue w =>
        exfalso
        rcases s with d | ⟨e, d | ⟨u, d⟩⟩
        · have := d.site.pc_range
          change d.site.pc = p at hpc
          omega
        · have := d.site.pc_range
          change d.site.pc = p at hpc
          rcases this with h' | h'
          · omega
          · rw [h'] at hpc; change 2565 = p at hpc; omega
        · change d.site.pc = p at hpc
          subst hpc
          generalize d.site = z at h
          revert h; cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
      | dispatch w x =>
        rcases s with d | ⟨r, d⟩
        · refine ⟨w, x, d, n, rfl, fun hd => ?_, fun hd => ?_⟩
          all_goals simp [workerEntry, hd] at inv
        · exfalso
          cases r with
          | loader r =>
            have hd : d.site ≠ .dispatch := fun hd => by simp [workerBack5, hd] at inv
            change d.site.pc = p at hpc
            subst hpc
            generalize d.site = z at h hd
            revert h hd; cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
          | mma r =>
            have hd : d.site ≠ .dispatch := fun hd => by simp [workerBack5, hd] at inv
            change d.site.pc = p at hpc
            subst hpc
            generalize d.site = z at h hd
            revert h hd; cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
    · exact (no_stub hp hX hk.le hs).elim

public section

theorem dispatch_block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2333 ≤ e.pc ∧ e.pc ≤ 2338 ∨ e.pc = 2557 ∨ e.pc = 2558 ∨ 2853 ≤ e.pc ∧ e.pc ≤ 2854)
    (hb : e.pc ∈ Lib.blockPcs)
    (hstep : ∀ d : Dispatch.D, d.site ≠ .loaderEntry → d.site ≠ .mmaEntry →
      d.site.pc = e.pc →
      ∃ d', Dispatch.next L g d e = some (some d') ∧
        d'.site ≠ .loaderEntry ∧ d'.site ≠ .mmaEntry ∧
        (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs)) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e := by
  obtain ⟨σ, hs, -⟩ := event_table hf hX hp he hu
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have inv := (reached_table hf (V5.Frame.lt_of_get hX he) nu hs).1
  obtain ⟨w, x, d, n, rfl, h1, h2⟩ := at_dispatch hp hX hs hk inv pc.symm hr
  have step := V5.Frame.stateAt_succ (C := thread Q L) (X := X) he
  rw [hs] at step
  change e.pc = d.site.pc at pc
  obtain ⟨d', hd', hne1, hne2, hw'⟩ := hstep d h1 h2 pc.symm
  have hen : workerEntry d' = none := by
    unfold workerEntry
    cases hsite : d'.site <;> simp [hsite] at hne1 hne2 ⊢
  change _ = ((Dispatch.next L g d e).map _ |>.map _ |>.map _) at step
  rw [hd'] at step
  simp only [Option.map_some] at step
  have en : (dispatchHead5 Q L g w x).enter (workerFrag5 Q L g w x) workerEntry
      d' = .inl d' := V5.SiteMachine.enter_none hen
  rw [en] at step
  exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
    (fun h2 => pc ▸ hw' (collAt_iff_warp.mp h2))

theorem dispatch_read_fired {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some ⟨2340, .rd a bs⟩) :
    128 ≤ g % L.block ∧
    ∃ (t : TState) (ins : Instr) (o : Option TState),
      kernel.code[2340]? = some ins ∧
      Fires 2340 (eventTmpl Assumptions.all L g t ins.op) ⟨2340, .rd a bs⟩ o ∧
      t.sub = 0 ∧ t.regs 536 = some (V5.Core.b32 (L.sharedBase + g % L.block / 32)) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨s, hs, _⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (by simp) ⟨control_tracked hp hX g k hg, fun _ _ => trivial⟩
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs (by simp)
  obtain ⟨w, x, r, n, rfl⟩ := (state_role s).dispatchRead pc.symm
  obtain ⟨low, rfl⟩ := worker_warp hp hX (List.getElem?_eq_some_iff.mp he).1.le hs
  obtain ⟨t, ins, o, ht, _, hc, fire⟩ := thread_fired hp hX he hs (by simp)
  obtain ⟨_, sub, _, _, _, _, _, _, reg⟩ : Ref.Dispatch.AtD (workerKeep5 Q L g w _) L g
    (BitVec.ofNat 64 (g % L.block / 32)).toNat ⟨.read, r⟩ t := ht
  rw [show Ref.Dispatch.regRoleAddr = 536 by kernel_rfl] at reg
  have room := hp.sharedRange
  unfold sharedBytes at room
  have high : g % L.block < 256 := by rw [hp.block]; omega
  have hx : (BitVec.ofNat 64 (g % L.block / 32)).toNat = g % L.block / 32 := by
    simp only [BitVec.toNat_ofNat]; omega
  rw [hx, Nat.mod_eq_of_lt (by omega)] at reg
  exact ⟨low, t, ins, o, hc, fire, sub, reg⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Common.RoleView

end
