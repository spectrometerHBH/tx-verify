-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionDef
public import Lemmas.V5.Cert.SymExec
public import Lemmas.Exec.Assumption.Facts
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.Arith

public section

/-! # The correction warps' local arithmetic under the kernel's assumptions

The local steps of the correction code away from the segment sites (`segPcs`): a plain step is
Core's (`local_core`); a comparison, a packed product and a conversion the ideal-real assumption
names write the outcome of `Correction.setpE`, `Correction.mulE`, `cvtPairE` (the ideal reading,
the Core rule's where it declines); the reciprocal writes `rcpE`; the moves write their packs and
halves or fault. `wchain` runs a straight-line block of such writes, each reading registers the
block does not write: it ends with every written value when every outcome is a value, and at the
first fault otherwise. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith

noncomputable section

variable {L : Launch} {g : Nat}

/-- The segment sites of the kernel's assumptions. -/
abbrev segPcs : List Nat := Assumptions.swExp2Sites ++ (Assumptions.peerBitSites ++ [])

instance asms_plain : PlainNonFloatOffSeg asms segPcs := by
  unfold asms Assumptions.all Assumptions.idealArith Assumptions.clusterMbar Assumptions.approx
    Assumptions.swExp2 Assumptions.peerBit Assumptions.tcLd Assumptions.commitOrder
    Assumptions.pollAgree
  infer_instance

/-- The correction code is away from the segment sites. -/
theorem notSeg {pc : Nat} (h : 3700 ≤ pc) : pc ∉ segPcs := by
  simp only [segPcs, Assumptions.swExp2Sites, Assumptions.peerBitSites, List.append_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
  omega

/-- Away from the segment sites, a plain local step is Core's. -/
theorem local_core {t : TState} {op : Op} (hpc : t.pc ∉ segPcs)
    (hnf : Assumption.FloatForm.ofOp op = none) (hna : Assumption.ApproxForm.ofOp op = none) :
    execLocalA asms L g t op = execLocal L g t op :=
  execLocalA_eq_execLocal_of_not_mem hnf hna hpc

theorem segFreeAt {t : TState} (hpc : t.pc ∉ segPcs) : SegFreeAt asms L g t :=
  fun a ha => asms_plain.noSeg a ha L g t hpc

/-- A form the ideal-real assumption names: its ideal reading, the Core rule where it
declines. -/
theorem local_ideal {t : TState} {op : Op} {f : Assumption.FloatForm} (hpc : t.pc ∉ segPcs)
    (hf : Assumption.FloatForm.ofOp op = some f)
    (hs : f ∈ [.add .f32, .mul .f32, .subRn .f32, .addRnF32x2, .subRnF32x2, .fmaRnF32x2,
        .mulF32x2, .max .f32, .setp .f32, .setpInf .f32, .cvtRnF16x2F32])
    (hna : Assumption.ApproxForm.ofOp op = none) :
    execLocalA asms L g t op =
      (Assumption.execIdealFloat L g t op).getD (execLocal L g t op) := by
  rw [(segFreeAt hpc).exec]
  unfold execLocalRule
  have h1 : Assumptions.idealArith.localRule L g t op = Assumption.execIdealFloat L g t op :=
    Assumption.idealReal_localRule_of hf hs
  have h3 : Assumptions.approx.localRule L g t op = none :=
    Assumption.approxExact_localRule_none fun f' h => by rw [hna] at h; cases h
  simp only [asms, Assumptions.all, List.findSome?_cons, h1, h3]
  cases Assumption.execIdealFloat L g t op <;> rfl

/-- An approximate form the approximate-as-exact assumption names: its exact function, the
Core rule where it declines. -/
theorem local_approx {t : TState} {op : Op} (hpc : t.pc ∉ segPcs)
    (hnf : Assumption.FloatForm.ofOp op = none)
    (hna : Assumption.ApproxForm.ofOp op = some (.rcp .f32)) :
    execLocalA asms L g t op =
      (Assumption.execApproxExact t op).getD (execLocal L g t op) := by
  rw [(segFreeAt hpc).exec]
  unfold execLocalRule
  have h1 : Assumptions.idealArith.localRule L g t op = none :=
    Assumption.idealReal_localRule_none fun f h => by rw [hnf] at h; cases h
  have h3 : Assumptions.approx.localRule L g t op = Assumption.execApproxExact t op :=
    Assumption.approxExact_localRule_of hna (by simp)
  simp only [asms, Assumptions.all, List.findSome?_cons, h1, h3]
  cases Assumption.execApproxExact t op <;> rfl

/-! ### Shared addresses -/

/-- `add.s32 d, sb, k` on the shared base: the address `sb + k`. -/
theorem sb_addk (hsb : L.sharedBase < 2 ^ 18) (k : Int) (h0 : 0 ≤ k) (hk : k < 2 ^ 18) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 L.sharedBase) + truncBits 32 (BitVec.ofInt 64 k))
      = BitVec.ofNat 64 (L.sharedBase + k.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hk' : k = (k.toNat : Int) := (Int.toNat_of_nonneg h0).symm
  rw [hk', BitVec.ofInt_natCast]
  have : k.toNat < 2 ^ 18 := by omega
  simp only [truncBits_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, Int.toNat_natCast]
  omega

/-- `mapa` of a shared address `sb + off` to rank 0: the leader CTA's byte. -/
theorem exec_mapa_lead {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0) (hg : g < L.threads)
    {t : TState} {d ra rb off : Nat} (hpc : t.pc ∉ segPcs)
    (hr : t.regs ra = some (.bits 32 (BitVec.ofNat 64 (sb L + off)))) (hoff : off < 1024)
    (hrb : t.regs rb = some (b32 0)) :
    execLocalA asms L g t (.addr (.mapa false 32 d (.reg ra) (.reg rb))) =
      .ok (PTX.next (setReg t d (leadPtr L g off))) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hcta : g / L.block < L.grid := cta_lt hg
  have hv := hpre.oneDimLaunch.1
  have hcl := hpre.cluster
  rw [local_core hpc rfl rfl]
  rw [execLocal_mapa_cluster (peer := 2 * (g / L.block / 2)) hr (by simp only [sb]; omega) hg hcta
    (rb := 0) (by simp [readBits, readReg, hrb, b32, truncBits, bind, Except.bind, pure,
      Except.pure])]
  · rfl
  · have hgr := hpre.grid
    have hX : 2 * (g / L.block / 2) < L.grid := by omega
    simp only [Launch.peerCta, Launch.oneDim_clusterOfCta hv, Launch.oneDim_clusterStart hv,
      Launch.oneDim_clusterSizeOf hv, hcl]
    simp [hcta, hX, Nat.mul_comm]

/-! ### Continuations of the arrivals and the polls -/

variable {A : List Assumption} {t u : TState} {e : Event} {pc : Nat}

/-- A continuing arrival continues after its instruction, its state register cleared. -/
theorem fires_arrive_cont {b : Nat} {off : Int} {tx c : Opnd} {cl rel : Bool} {sc : MbarScope}
    {st : Option Nat}
    (hf : Fires pc (eventTmpl A L g t (.mbarArrive b off tx c cl rel sc st)) e (some u)) :
    u = PTX.next (mbarStateDest t st) := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure] at hf
  cases rel <;> cases sc
  all_goals repeat' split at hf
  all_goals simp only [ofExec, widenMbarScope] at hf
  all_goals (try split_ifs at hf)
  all_goals simp only [Fires, Option.some.injEq, reduceCtorEq, and_false] at hf
  all_goals exact hf.2

/-- A continuing poll writes its outcome to its predicate and continues. -/
theorem fires_wait_cont {p b : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope}
    (hf : Fires pc (eventTmpl A L g t (.mbarWait p b off par acq sc)) e (some u)) :
    ∃ m q ok acq' sc', e = ⟨pc, .wait m q ok acq' sc'⟩ ∧
      u = PTX.next (setReg t p (.pred ok)) := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure] at hf
  cases acq <;> cases sc
  all_goals repeat' split at hf
  all_goals simp only [ofExec, widenMbarScope] at hf
  all_goals (try split_ifs at hf)
  all_goals simp only [Fires, Option.some.injEq, reduceCtorEq, and_false] at hf
  all_goals obtain ⟨ok, h1, h2⟩ := hf
  all_goals exact ⟨_, _, ok, _, _, h1, h2⟩

/-- A state of `d` is the overlay of its registers on its register file. -/
theorem atD_over {d : D} (h : AtD L g d t) :
    t = ⟨d.site.pc, toRegsOver (regsOf L g d) t.regs, t.cf, d.site.sub, [], none⟩ := by
  obtain ⟨hpc, hs, ha, hf, hr⟩ := h
  rw [toRegsOver_eq_of_holds hr]
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hs ha hf
  subst hpc hs ha hf
  rfl

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction
