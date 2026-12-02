-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Machine
import Kernels.TmlFa4Fwd.Proof.Ref.StartupV5
import Kernels.TmlFa4Fwd.Proof.Ref.MmaV5
import Kernels.TmlFa4Fwd.Proof.Ref.EpilogueV5
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxDataV5
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionDataV5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
import Kernels.TmlFa4Fwd.Proof.Cert.Shard1
import Kernels.TmlFa4Fwd.Proof.Cert.Shard2
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Tactics.KernelRfl
import Mathlib.Tactic.IntervalCases

public section

/-! # Soundness of the pure-PCC v5.3 thread machine of `TmlFa4Fwd` (`Ref/Sound.lean`)

Proves that every launched thread is simulated by the thread machine `Thread.code` (`sound`) and
by the thread control machine `Thread.ctl` (`ctl_sound`), that `code` erases to `ctl` (`erases`),
the per-thread role invariant along any trace (`roleOk_after`, `ctlRoleOk_after`), and that with
the startup words of the thread's warp the dispatch enters the thread's warp role
(`enterOf_site`, `enterRole_of_gate`).

The proofs glue the role step theorems (`Ref/<Role>V5.lean`) with `SiteMachine.branch_sound`;
the hand-off (`handoff`) turns the startup's registers at `enter r` and the gate into the first
concrete state of the role. Upper layers instantiate `V5.Frame` with `C := Thread.code p L` and
`hC := fun _ hg => Thread.sound hp hg`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

/-! ## 1. Roles of warps -/

private theorem ofWarp_softmax {w : Nat} (h : Role.ofWarp w = .softmax) : w < 8 := by
  unfold Role.ofWarp at h; split_ifs at h; omega

private theorem ofWarp_correction {w : Nat} (h : Role.ofWarp w = .correction) :
    8 ≤ w ∧ w < 12 := by
  unfold Role.ofWarp at h; split_ifs at h; exact ⟨by omega, by omega⟩

private theorem ofWarp_mma {w : Nat} (h : Role.ofWarp w = .mma) : w = 12 := by
  unfold Role.ofWarp at h; split_ifs at h; omega

private theorem ofWarp_epilogue {w : Nat} (h : Role.ofWarp w = .epilogue) : w = 13 := by
  unfold Role.ofWarp at h; split_ifs at h; omega

private theorem ofWarp_loader {w : Nat} {b : Bool} (h : Role.ofWarp w = .loader b) :
    w = Loader.wOf b := by
  unfold Role.ofWarp at h
  split_ifs at h <;> cases h <;> simp only [Loader.wOf, Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ## 2. Register anchors -/

private theorem sAnchors :
    Startup.dstRegAt 0 = 1 ∧ Startup.dstRegAt 1 = 7495 ∧ Startup.dstRegAt 2 = 7494 ∧
    Startup.dstRegAt 3 = 7493 ∧ Startup.dstRegAt 4 = 1663 ∧ Startup.dst1RegAt 4 = 1664 ∧
    Startup.dstRegAt 5 = 7492 ∧ Startup.dstRegAt 6 = 7499 ∧ Startup.dstRegAt 7 = 7498 ∧
    Startup.dstRegAt 8 = 7497 ∧ Startup.dstRegAt 9 = 7496 ∧ Startup.dstRegAt 10 = 7501 ∧
    Startup.dstRegAt 11 = 7500 ∧ Startup.dstRegAt 12 = 7502 ∧ Startup.dstRegAt 13 = 7503 ∧
    Startup.dstRegAt 14 = 7505 ∧ Startup.dstRegAt 15 = 7504 ∧ Startup.dstRegAt 16 = 7291 ∧
    Startup.dstRegAt 17 = 7290 ∧ Startup.dstRegAt 18 = 7289 ∧ Startup.dstRegAt 19 = 7506 ∧
    Startup.dstRegAt 20 = 7292 ∧ Startup.dstRegAt 21 = 7293 ∧ Startup.dstRegAt 22 = 7294 ∧
    Startup.dstRegAt 23 = 7295 ∧ Startup.dstRegAt 24 = 1665 ∧ Startup.dstRegAt 25 = 2535 ∧
    Startup.dstRegAt 26 = 1061 ∧ Startup.dstRegAt 35 = 1062 ∧ Startup.dstRegAt 52 = 1063 ∧
    Startup.dstRegAt 54 = 1064 ∧ Startup.dstRegAt 69 = 1065 ∧ Startup.dstRegAt 71 = 1066 ∧
    Startup.dstRegAt 86 = 1067 ∧ Startup.dstRegAt 88 = 1068 ∧ Startup.dstRegAt 102 = 6495 ∧
    Startup.dstRegAt 131 = 2390 ∧ Startup.dstRegAt 133 = 1069 ∧
    Startup.dstRegAt 147 = 1070 ∧ Startup.dstRegAt 149 = 6497 ∧
    Startup.dstRegAt 164 = 1071 ∧ Startup.dstRegAt 174 = 1072 ∧
    Startup.dstRegAt 178 = 7170 ∧ Startup.dstRegAt 1901 = 1178 ∧
    Startup.dstRegAt 1906 = 7203 ∧ Startup.dstRegAt 2768 = 7228 ∧
    Startup.dstRegAt 3101 = 7247 ∧ Startup.dstRegAt 7745 = 7277 := by
  (repeat' apply And.intro) <;> kernel_rfl

private theorem mAnchors :
    Mma.dstRegAt 35 = 1062 ∧ Mma.dstRegAt 174 = 1072 ∧ Mma.dstRegAt 1901 = 1178 ∧
    Mma.dstRegAt 25 = 2535 ∧ Mma.dstRegAt 102 = 6495 ∧ Mma.dstRegAt 12 = 7502 ∧
    Mma.dstRegAt 19 = 7506 ∧ Mma.dstRegAt 13 = 7503 ∧ Mma.dstRegAt 1906 = 7203 := by
  (repeat' apply And.intro) <;> kernel_rfl

private theorem eAnchors :
    Epilogue.dstRegAt 35 = 1062 ∧ Epilogue.dstRegAt 174 = 1072 ∧
    Epilogue.dstRegAt 1901 = 1178 ∧ Epilogue.dstRegAt 131 = 2390 ∧
    Epilogue.dstRegAt 25 = 2535 ∧ Epilogue.dstRegAt 149 = 6497 ∧ Epilogue.dstRegAt 17 = 7290 ∧
    Epilogue.dstRegAt 12 = 7502 ∧ Epilogue.dstRegAt 19 = 7506 ∧
    Epilogue.dstRegAt 2768 = 7228 := by
  (repeat' apply And.intro) <;> kernel_rfl

private theorem smAnchors :
    Softmax.dstAt 35 = 1062 ∧ Softmax.dstAt 133 = 1069 ∧ Softmax.dstAt 174 = 1072 ∧
    Softmax.dstAt 131 = 2390 ∧ Softmax.dstAt 25 = 2535 ∧ Softmax.dstAt 102 = 6495 ∧
    Softmax.dstAt 149 = 6497 ∧ Softmax.dstAt 11 = 7500 ∧ Softmax.dstAt 10 = 7501 ∧
    Softmax.dstAt 12 = 7502 ∧ Softmax.dstAt 13 = 7503 ∧ Softmax.dstAt 19 = 7506 ∧
    Softmax.dstAt 3101 = 7247 := by
  (repeat' apply And.intro) <;> kernel_rfl

private theorem cAnchors :
    Correction.dstRegAt 35 = 1062 ∧ Correction.dstRegAt 133 = 1069 ∧
    Correction.dstRegAt 131 = 2390 ∧ Correction.dstRegAt 25 = 2535 ∧
    Correction.dstRegAt 102 = 6495 ∧ Correction.dstRegAt 149 = 6497 ∧
    Correction.dstRegAt 11 = 7500 ∧ Correction.dstRegAt 10 = 7501 ∧
    Correction.dstRegAt 12 = 7502 ∧ Correction.dstRegAt 13 = 7503 ∧
    Correction.dstRegAt 19 = 7506 ∧ Correction.dstRegAt 7745 = 7277 := by
  (repeat' apply And.intro) <;> kernel_rfl

private theorem lAnchors :
    Loader.dstRegAt 26 = 1061 ∧ Loader.dstRegAt 35 = 1062 ∧ Loader.dstRegAt 174 = 1072 ∧
    Loader.dstRegAt 4 = 1663 ∧ Loader.dstRegAt 25 = 2535 ∧ Loader.dstRegAt 18 = 7289 ∧
    Loader.dstRegAt 17 = 7290 ∧ Loader.dstRegAt 16 = 7291 ∧ Loader.dstRegAt 20 = 7292 ∧
    Loader.dstRegAt 21 = 7293 ∧ Loader.dstRegAt 22 = 7294 ∧ Loader.dstRegAt 23 = 7295 ∧
    Loader.dstRegAt 5 = 7492 ∧ Loader.dstRegAt 3 = 7493 ∧ Loader.dstRegAt 2 = 7494 ∧
    Loader.dstRegAt 1 = 7495 ∧ Loader.dstRegAt 9 = 7496 ∧ Loader.dstRegAt 8 = 7497 ∧
    Loader.dstRegAt 7 = 7498 ∧ Loader.dstRegAt 6 = 7499 ∧ Loader.dstRegAt 12 = 7502 ∧
    Loader.dstRegAt 13 = 7503 ∧ Loader.dstRegAt 15 = 7504 ∧ Loader.dstRegAt 14 = 7505 ∧
    Loader.dstRegAt 19 = 7506 ∧ Loader.dstRegAt 178 = 7170 := by
  (repeat' apply And.intro) <;> kernel_rfl

/-! ## 3. Startup words -/

private theorem sreg_eq {n : Nat} (h : n < 2 ^ 32) : Startup.sreg n = BitVec.ofNat 64 n :=
  r32_W h

private theorem w32_addi {sb : Nat} {n : Int} {k : Nat} (hn : n = k) (hk : k < 2 ^ 31)
    (h : sb + k < 2 ^ 32) : Startup.w32 (addi (BitVec.ofNat 64 sb) n) = b32 (sb + k) := by
  subst hn; exact congrArg _ (addi_W hk h)

private theorem cta_lt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) : g / L.block < 2 ^ 31 := by
  have hb := hp.block
  have hgr := hp.grid
  have h : g / L.block < L.grid :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by unfold Launch.threads at hg; exact hg)
  omega

private theorem cta_eq {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) : Startup.sreg (Startup.ctaX L g) = BitVec.ofNat 64 (g / L.block) := by
  unfold Startup.ctaX
  rw [Launch.oneDim_ctaidOf hp.cluster.2.2]
  simp only [Dim3.get]
  exact sreg_eq (by have := cta_lt hp hg; omega)

private theorem tid_eq {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    Startup.sreg ((L.tidOf g).get .x) = BitVec.ofNat 64 (g % L.block) := by
  rw [Launch.oneDim_tidOf hp.cluster.2.2]
  simp only [Dim3.get]
  have hb := hp.block
  exact sreg_eq (by have := Nat.mod_lt g (show 0 < L.block by omega); omega)

/-! ## 4. Hand-off from the startup's `enter r` to each role's first state -/

private theorem handoff_mma {p : Params} {L : Launch} {m : Mem0} {g : Nat} {d : Startup.D}
    {t : TState} (hp : Pre p L m) (hg : g < L.threads) (hat : Startup.AtD p L g d t)
    (hs : d.site = .enter .mma) (hx1 : d.x1 = BitVec.ofNat 64 L.sharedBase)
    (hx3 : d.x3 = BitVec.ofNat 64 12) : Mma.Start.AtD p L g .set t := by
  obtain ⟨hpc, hflt, hsub, hacc, habi, hsr⟩ := hat
  rw [hs] at hpc
  simp only [Startup.SiteRegs, hs] at hsr
  simp only [Startup.AbiRegs, Startup.SharedOffs, sAnchors] at habi hsr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h12, h13, -, -, -, -, -, h19, -⟩ := habi
  obtain ⟨h25, -, h35, h174, ⟨-, -, -, -, -, -, h102, -⟩, h1901, h1906⟩ := hsr
  have hsh := hp.shared.2.1
  have hb := hp.shape.2.1
  simp only [Mma.Start.AtD, Mma.StartRegs, mAnchors]
  refine ⟨by rw [hpc]; rfl, hflt, by rw [hsub]; rfl, hacc, ⟨?_, ?_, ?_, ?_, ?_, h12, h19, h13⟩,
    ?_, fun h => by rcases h with h | h <;> cases h⟩
  · rw [h35, hx3]; rfl
  · rw [h174, cta_eq hp hg]
  · rw [h1901, hx1]; exact congrArg some (w32_addi rfl (by decide) (by omega))
  · rw [h25, hx1]; rfl
  · rw [h102, hx1]; exact congrArg some (w32_addi rfl (by decide) (by omega))
  · rw [h1906, sreg_eq (by omega)]; rfl

private theorem handoff_epilogue {p : Params} {L : Launch} {m : Mem0} {g : Nat} {d : Startup.D}
    {t : TState} (hp : Pre p L m) (hg : g < L.threads) (hat : Startup.AtD p L g d t)
    (hs : d.site = .enter .epilogue) (hx1 : d.x1 = BitVec.ofNat 64 L.sharedBase)
    (hx3 : d.x3 = BitVec.ofNat 64 13) :
    Epilogue.AtD p L g ⟨.start, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ t := by
  obtain ⟨hpc, hflt, hsub, hacc, habi, hsr⟩ := hat
  rw [hs] at hpc
  simp only [Startup.SiteRegs, hs] at hsr
  simp only [Startup.AbiRegs, Startup.SharedOffs, sAnchors] at habi hsr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h12, -, -, -, -, h17, -, h19, -⟩ := habi
  obtain ⟨h25, -, h35, h174, ⟨-, -, -, -, -, -, -, h131, -, -, h149, -⟩, h1901, h2768⟩ := hsr
  have hsh := hp.shared.2.1
  have hb := hp.shape.2.1
  simp only [Epilogue.AtD, Epilogue.SiteRegs, Epilogue.BaseRegs, eAnchors]
  refine ⟨by rw [hpc]; rfl, hflt, hsub, hacc, ⟨?_, ?_, ?_, ?_, ?_, ?_, h17, h12, h19⟩, ?_⟩
  · rw [h35, hx3]; rfl
  · rw [h174, cta_eq hp hg]
  · rw [h1901, hx1]; exact congrArg some (w32_addi rfl (by decide) (by omega))
  · rw [h131, hx1]; exact congrArg some (w32_addi rfl (by decide) (by omega))
  · rw [h25, hx1]; rfl
  · rw [h149, hx1]; exact congrArg some (w32_addi rfl (by decide) (by omega))
  · rw [h2768, sreg_eq (by omega)]; rfl

private theorem handoff_softmax {p : Params} {L : Launch} {m : Mem0} {g : Nat} {d : Startup.D}
    {t : TState} (hp : Pre p L m) (hg : g < L.threads) (hat : Startup.AtD p L g d t)
    (hs : d.site = .enter .softmax) (hx1 : d.x1 = BitVec.ofNat 64 L.sharedBase)
    (hx3 : d.x3 = BitVec.ofNat 64 (warp L g)) :
    Softmax.Control.AtD p L g (Softmax.Control.D.mk' .setmax {}) t := by
  obtain ⟨hpc, hflt, hsub, hacc, habi, hsr⟩ := hat
  rw [hs] at hpc
  simp only [Startup.SiteRegs, hs] at hsr
  simp only [Startup.AbiRegs, Startup.SharedOffs, sAnchors] at habi hsr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h10, h11, h12, h13, -, -, -, -, -, h19, -⟩ := habi
  obtain ⟨h25, -, h35, h174, ⟨-, -, -, -, -, -, h102, h131, h133, -, h149, -⟩, -, h3101⟩ := hsr
  have hsh := hp.shared.2.1
  have hb := hp.shape.2.1
  simp only [Softmax.Control.AtD, Softmax.Control.SiteRegs, Softmax.Control.StartRegs,
    smAnchors]
  refine ⟨by rw [hpc]; rfl, hflt, hsub, hacc,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h11, h10, h12, h13, h19⟩, ?_⟩
  · rw [h35, hx3]; rfl
  · rw [h133, hx1]; exact congrArg some (w32_addi rfl (by decide) (by omega))
  · rw [h174, cta_eq hp hg]
  · rw [h131, hx1]; exact congrArg some (w32_addi rfl (by decide) (by omega))
  · rw [h25, hx1]; rfl
  · rw [h102, hx1]; exact congrArg some (w32_addi rfl (by decide) (by omega))
  · rw [h149, hx1]; exact congrArg some (w32_addi rfl (by decide) (by omega))
  · rw [h3101, sreg_eq (by omega)]; rfl

private theorem handoff_correction {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    {d : Startup.D} {t : TState} (hp : Pre p L m) (hat : Startup.AtD p L g d t)
    (hs : d.site = .enter .correction) (hx1 : d.x1 = BitVec.ofNat 64 L.sharedBase)
    (hx3 : d.x3 = BitVec.ofNat 64 (warp L g)) :
    Correction.Control.AtD p L g ⟨.setmax, {}, 0⟩ t := by
  obtain ⟨hpc, hflt, hsub, hacc, habi, hsr⟩ := hat
  rw [hs] at hpc
  simp only [Startup.SiteRegs, hs] at hsr
  simp only [Startup.AbiRegs, Startup.SharedOffs, sAnchors] at habi hsr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h10, h11, h12, h13, -, -, -, -, -, h19, -⟩ := habi
  obtain ⟨h25, -, h35, -, ⟨-, -, -, -, -, -, h102, h131, h133, -, h149, -⟩, -, h7745⟩ := hsr
  have hsh := hp.shared.2.1
  have hb := hp.shape.2.1
  simp only [Correction.Control.AtD, Correction.Control.SiteRegs, Correction.StartRegs,
    cAnchors]
  refine ⟨by rw [hpc]; rfl, hsub, hacc, hflt,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, h11, h10, h12, h13, h19⟩, ?_⟩
  · rw [h35, hx3]; rfl
  · rw [h133, hx1]; exact congrArg some (w32_addi rfl (by decide) (by omega))
  · rw [h131, hx1]; exact congrArg some (w32_addi rfl (by decide) (by omega))
  · rw [h25, hx1]; rfl
  · rw [h102, hx1]; exact congrArg some (w32_addi rfl (by decide) (by omega))
  · rw [h149, hx1]; exact congrArg some (w32_addi rfl (by decide) (by omega))
  · rw [h7745, sreg_eq (by omega)]; rfl

private theorem handoff_loader {p : Params} {L : Launch} {m : Mem0} {g w : Nat}
    {d : Startup.D} {t : TState} (hp : Pre p L m) (hat : Startup.AtD p L g d t)
    (hs : d.site = .enter .loader) (hx1 : d.x1 = BitVec.ofNat 64 L.sharedBase)
    (hx3 : d.x3 = BitVec.ofNat 64 w) : Loader.AtD p L g w (Loader.D.mk' .setmax {}) t := by
  obtain ⟨hpc, hflt, hsub, hacc, habi, hsr⟩ := hat
  rw [hs] at hpc
  simp only [Startup.SiteRegs, hs] at hsr
  simp only [Startup.AbiRegs, Startup.SharedOffs, sAnchors] at habi hsr
  obtain ⟨-, h1, h2, h3, h4, -, h5, h6, h7, h8, h9, -, -, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, -⟩ := habi
  obtain ⟨h25, h26, h35, h174, -, h178⟩ := hsr
  have hb := hp.shape.2.1
  simp only [Loader.AtD, Loader.SiteRegs, Loader.StartRegs, lAnchors]
  refine ⟨by rw [hpc]; rfl, hflt, hsub, hacc, ⟨?_, ?_, h174, h4, ?_, h18, h17, h16, h20, h21,
    h22, h23, h5, h3, h2, h1, h9, h8, h7, h6, h12, h13, h15, h14, h19⟩, ?_⟩
  · rw [h26, tid_eq hp]; rfl
  · rw [h35, hx3]; rfl
  · rw [h25, hx1]; rfl
  · rw [h178, sreg_eq (by omega)]; rfl

/-! ## 5. The stub and the role steps -/

private theorem entry_code (r : Startup.Entry) :
    ∃ ins, kernel.code[r.pc]? = some ins ∧ ins.op.isLocal = false ∧ ins.guard = none := by
  cases r
  · exact ⟨_, Cert.Shard0.code_setMaxReg_0, rfl, rfl⟩
  · exact ⟨_, Cert.Shard1.code_setMaxReg_1, rfl, rfl⟩
  · exact ⟨_, Cert.Shard2.code_setMaxReg_2, rfl, rfl⟩
  · exact ⟨_, Cert.Shard3.code_setMaxReg_3, rfl, rfl⟩
  · exact ⟨_, Cert.Shard6.code_setMaxReg_4, rfl, rfl⟩
  · exact ⟨_, Cert.Shard6.code_exit_0, rfl, rfl⟩

/-- The stub of an entry obeys its step obligation: its site is the entry's first instruction,
and it stops following the thread at its event. -/
theorem stop_stepAt {L : Launch} {g : Nat} (r : Startup.Entry) (d : Unit) :
    (stop L g r.pc).StepAt d :=
  ⟨fun _ => entry_code r, fun _ _ _ _ _ => .inl (.inl rfl)⟩

private theorem startup_steps {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (d : Startup.D) (hx : exit L g d = none) : (Startup.code p L g).StepAt d :=
  Startup.stepAt hp fun r hr => by simp [exit, hr] at hx

/-- Every role's value machine obeys its step obligations. -/
theorem role_stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (i : Role) (d : (role p L g i).D) : (role p L g i).StepAt d := by
  cases i with
  | epilogue => exact Epilogue.stepAt hp hg d
  | mma => exact Mma.stepAt_M hp hg d
  | correction => exact Correction.Data.stepAt hp hg d
  | loader b => exact Loader.stepAt hp hg d
  | stub r => exact stop_stepAt r d
  | softmax => exact Softmax.Data.warpCode_stepAt hp hg d

/-- Every role's control machine obeys its step obligations. -/
theorem roleCtl_stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (i : Role) (d : (roleCtl p L g i).D) : (roleCtl p L g i).StepAt d := by
  cases i with
  | epilogue => exact Epilogue.stepAt hp hg d
  | mma => exact Mma.stepAt_M hp hg d
  | correction => exact Correction.Control.stepAt hp hg d
  | loader b => exact Loader.stepAt hp hg d
  | stub r => exact stop_stepAt r d
  | softmax => exact Softmax.Control.warpCode_stepAt hp hg d

/-! ## 6. The hand-off -/

private theorem stub_atD {p : Params} {L : Launch} {g : Nat} {d : Startup.D} {t : TState}
    {r : Startup.Entry} (hat : Startup.AtD p L g d t) (hs : d.site = .enter r) :
    (stop L g r.pc).AtD () t ∧ (stop L g r.pc).inv () :=
  ⟨⟨by rw [hat.1, hs]; rfl, hat.2.1⟩, trivial⟩

/-- **Hand-off of the value machine**: at a startup exit `enter r` the thread is at the first
concrete state of the role it enters. -/
theorem handoff {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) : SiteMachine.Handoff (Startup.code p L g) (role p L g) (exit L g) := by
  intro d i t hx hat _
  cases hs : d.site with
  | enter r =>
    simp only [exit, hs, Option.some.injEq] at hx
    subst hx
    unfold enterRole
    by_cases hc : (gate L g d && (Role.ofWarp (warp L g)).entry == r) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      simp only [gate, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hx1, hx3⟩, he⟩ := hc
      generalize hi : Role.ofWarp (warp L g) = i at he ⊢
      cases i with
      | epilogue =>
        cases he; rw [ofWarp_epilogue hi] at hx3
        exact ⟨handoff_epilogue hp hg hat hs hx1 hx3, trivial⟩
      | mma =>
        cases he; rw [ofWarp_mma hi] at hx3
        exact ⟨handoff_mma hp hg hat hs hx1 hx3, trivial, rfl⟩
      | correction =>
        cases he
        exact ⟨⟨handoff_correction hp hat hs hx1 hx3, trivial⟩, .inl rfl⟩
      | loader b =>
        cases he; rw [ofWarp_loader hi] at hx3
        exact ⟨handoff_loader hp hat hs hx1 hx3, .inl rfl⟩
      | stub r' => cases he; exact stub_atD hat hs
      | softmax =>
        cases he
        exact ⟨⟨handoff_softmax hp hg hat hs hx1 hx3, trivial, fun _ h => nomatch h⟩,
          .inl ⟨rfl, rfl, rfl⟩,
          ofWarp_softmax hi⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact stub_atD hat hs
  | _ => simp [exit, hs] at hx

/-- **Hand-off of the control machine.** -/
theorem ctl_handoff {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) :
    SiteMachine.Handoff (Startup.code p L g) (roleCtl p L g) (exit L g) := by
  intro d i t hx hat _
  cases hs : d.site with
  | enter r =>
    simp only [exit, hs, Option.some.injEq] at hx
    subst hx
    unfold enterRole
    by_cases hc : (gate L g d && (Role.ofWarp (warp L g)).entry == r) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      simp only [gate, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hx1, hx3⟩, he⟩ := hc
      generalize hi : Role.ofWarp (warp L g) = i at he ⊢
      cases i with
      | epilogue =>
        cases he; rw [ofWarp_epilogue hi] at hx3
        exact ⟨handoff_epilogue hp hg hat hs hx1 hx3, trivial⟩
      | mma =>
        cases he; rw [ofWarp_mma hi] at hx3
        exact ⟨handoff_mma hp hg hat hs hx1 hx3, trivial, rfl⟩
      | correction =>
        cases he
        exact ⟨handoff_correction hp hat hs hx1 hx3, .inl rfl⟩
      | loader b =>
        cases he; rw [ofWarp_loader hi] at hx3
        exact ⟨handoff_loader hp hat hs hx1 hx3, .inl rfl⟩
      | stub r' => cases he; exact stub_atD hat hs
      | softmax =>
        cases he
        exact ⟨handoff_softmax hp hg hat hs hx1 hx3, .inl ⟨rfl, rfl, rfl⟩, ofWarp_softmax hi⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact stub_atD hat hs
  | _ => simp [exit, hs] at hx

/-! ## 7. Soundness of the thread machines -/

private theorem start {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    ∃ t, Relation.ReflTransGen (Tau kernel Assumptions.all L g) {} t ∧
      (Startup.code p L g).Good (some (Startup.code p L g).init) t := by
  obtain ⟨t, hl, ha, -⟩ := Startup.start_atD (g := g) hp
  exact ⟨t, hl, SiteMachine.good_of_atD ha trivial⟩

/-- **Every state of the thread machine obeys its step obligation.** -/
theorem stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : (code p L g).D) : (code p L g).StepAt d :=
  SiteMachine.branch_steps (startup_steps hp) (role_stepAt hp hg) (handoff hp hg) d

/-- **Every launched thread is simulated by the thread machine.** -/
theorem sound {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) : (code p L g).Sound :=
  SiteMachine.branch_sound (start hp) (startup_steps hp) (role_stepAt hp hg) (handoff hp hg)

/-- Every state of the thread control machine obeys its step obligation. -/
theorem ctl_stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (d : (ctl p L g).D) : (ctl p L g).StepAt d :=
  SiteMachine.branch_steps (startup_steps hp) (roleCtl_stepAt hp hg) (ctl_handoff hp hg) d

/-- **Every launched thread is simulated by the thread control machine.** -/
theorem ctl_sound {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) : (ctl p L g).Sound :=
  SiteMachine.branch_sound (start hp) (startup_steps hp) (roleCtl_stepAt hp hg)
    (ctl_handoff hp hg)

/-! ## 8. Erasure of the value machine to the control machine -/

private theorem role_erases (p : Params) (L : Launch) (g : Nat) (i : Role) :
    SiteMachine.Erases (role p L g i) (roleCtl p L g i) (roleErase p L g i) := by
  cases i with
  | correction => exact Correction.Data.erases p L g
  | softmax => exact ⟨(Softmax.Data.erases p L g).init, (Softmax.Data.erases p L g).next⟩
  | epilogue | mma | loader _ | stub _ => exact SiteMachine.Erases.rfl' _

/-- **The value machine erases to the control machine.** -/
theorem erases (p : Params) (L : Launch) (g : Nat) :
    SiteMachine.Erases (code p L g) (ctl p L g) (erase p L g) :=
  SiteMachine.Erases.branch (role_erases p L g)

/-! ## 9. The per-thread role invariant -/

private theorem exit_idx {L : Launch} {g : Nat} {d : Startup.D} {i : Role}
    (h : exit L g d = some i) : RoleIdx L g i := by
  unfold exit at h
  split at h
  · cases h
    unfold enterRole
    split
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  · cases h

section Idx

variable {p : Params} {L : Launch} {g : Nat}
  {R : Role → SiteMachine .deferred kernel Assumptions.all L g}

private def IdxOk : (SiteMachine.branch (Startup.code p L g) R (exit L g)).D → Prop
  | .inl _ => True
  | .inr s => RoleIdx L g s.1

private theorem idx_enter (d : Startup.D) :
    IdxOk (p := p) (SiteMachine.enter (Startup.code p L g) R (exit L g) d) := by
  unfold SiteMachine.enter
  split
  · next i h => exact exit_idx h
  · trivial

private theorem idx_next {a b : (SiteMachine.branch (Startup.code p L g) R (exit L g)).D}
    {e : Event} (ha : IdxOk a)
    (h : (SiteMachine.branch (Startup.code p L g) R (exit L g)).next a e = some (some b)) :
    IdxOk b := by
  cases a with
  | inl d =>
    change ((Startup.code p L g).next d e).map
      (Option.map (SiteMachine.enter (Startup.code p L g) R (exit L g))) = _ at h
    rcases hn : (Startup.code p L g).next d e with _ | _ | d'
    · rw [hn] at h; cases h
    · rw [hn] at h; cases h
    · rw [hn] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact idx_enter d'
  | inr s =>
    obtain ⟨i, d⟩ := s
    change ((R i).next d e).map
      (Option.map fun d' => (Sum.inr ⟨i, d'⟩ : Startup.D ⊕ (Σ i, (R i).D))) = _ at h
    rcases hn : (R i).next d e with _ | _ | d'
    · rw [hn] at h; cases h
    · rw [hn] at h; cases h
    · rw [hn] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact ha

private theorem idx_after :
    ∀ (es : List Event) (a : (SiteMachine.branch (Startup.code p L g) R (exit L g)).D) {s},
      IdxOk a →
      (SiteMachine.branch (Startup.code p L g) R (exit L g)).toMachine.after (some a) es =
        some (some s) → IdxOk s := by
  intro es
  induction es with
  | nil => intro a s ha hs; cases hs; exact ha
  | cons e es ih =>
    intro a s ha hs
    change ((SiteMachine.branch (Startup.code p L g) R (exit L g)).next a e).bind _ = _ at hs
    rcases hn : (SiteMachine.branch (Startup.code p L g) R (exit L g)).next a e with
      _ | _ | b
    · rw [hn] at hs; cases hs
    · rw [hn] at hs
      change (SiteMachine.branch (Startup.code p L g) R (exit L g)).toMachine.after none es =
        _ at hs
      rw [SiteMachine.after_none] at hs
      cases hs
    · rw [hn] at hs
      exact ih b (idx_next ha hn) hs

end Idx

/-- **The per-thread role invariant**: every state the value machine follows a thread into is
the startup, the role of the thread's warp, or a stub. -/
theorem roleOk_after {p : Params} {L : Launch} {g : Nat} {es : List Event} {s : (code p L g).D}
    (h : (code p L g).toMachine.after (some (code p L g).init) es = some (some s)) :
    RoleOk p L g s := by
  have h' := idx_after (p := p) (R := role p L g) es _ (idx_enter (Startup.code p L g).init) h
  cases s with
  | inl _ => trivial
  | inr _ => exact h'

/-- The per-thread role invariant of the control machine. -/
theorem ctlRoleOk_after {p : Params} {L : Launch} {g : Nat} {es : List Event}
    {s : (ctl p L g).D}
    (h : (ctl p L g).toMachine.after (some (ctl p L g).init) es = some (some s)) :
    CtlRoleOk p L g s := by
  have h' := idx_after (p := p) (R := roleCtl p L g) es _ (idx_enter (Startup.code p L g).init) h
  cases s with
  | inl _ => trivial
  | inr _ => exact h'

/-! ## 10. Dispatch with the startup words of the thread's warp -/

/-- The role of a warp of a 512-thread CTA is never a stub. -/
theorem ofWarp_ne_stub {w : Nat} (hw : w < 16) (r : Startup.Entry) : Role.ofWarp w ≠ .stub r := by
  unfold Role.ofWarp; split_ifs <;> first | omega | exact fun h => by cases h

/-- **The dispatch reads the warp index**: with the word `w < 16` in `x3`, the startup's dispatch
`enterOf` enters the entry of warp `w`'s role. -/
theorem enterOf_site {d : Startup.D} {w : Nat} (hw : w < 16)
    (h3 : d.x3 = BitVec.ofNat 64 w) : (Startup.enterOf d).site = .enter (Role.ofWarp w).entry := by
  have hd : (Startup.enterOf d).site = (Startup.enterOf ⟨.fence, 0, 0, d.x3⟩).site := by
    unfold Startup.enterOf; split_ifs <;> rfl
  rw [hd, h3]
  interval_cases w <;> decide +kernel

/-- The startup's dispatch keeps the startup words. -/
theorem enterOf_words (d : Startup.D) :
    (Startup.enterOf d).x1 = d.x1 ∧ (Startup.enterOf d).x3 = d.x3 := by
  unfold Startup.enterOf; split_ifs <;> exact ⟨rfl, rfl⟩

/-- **With the startup words of its warp a thread enters its warp's role**, never a stub. -/
theorem exit_enterOf {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : Startup.D} (hx1 : d.x1 = BitVec.ofNat 64 L.sharedBase)
    (hx3 : d.x3 = BitVec.ofNat 64 (warp L g)) :
    exit L g (Startup.enterOf d) = some (Role.ofWarp (warp L g)) := by
  have hw : warp L g < 16 := by
    have hb := hp.block
    have := Nat.mod_lt g (show 0 < L.block by omega)
    unfold warp; omega
  obtain ⟨h1, h3⟩ := enterOf_words d
  unfold exit
  rw [enterOf_site (d := d) hw hx3]
  simp [enterRole, gate, h1, h3, hx1, hx3]

end
end PTX.Kernels.TmlFa4Fwd.Proof.Thread
