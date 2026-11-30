-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.Consumer
public import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Entry
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Kernels.Fp16Gemm8192.Proof.Support.AssumptionFacts
public import Kernels.Fp16Gemm8192.Proof.Support.Cluster
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Paths4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs
import Lemmas.V5.Arith
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.Cert.UnrollCheck
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Tma
import Tactics.PccClose

public section

/-! # Pure-PCC v5.3 consumer Tensor Memory loads, conversions, and accArrive -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Consumer
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert PTX.V5.Arith

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
  {e : Event} {ins : Instr}

private def sAt (pc : Nat) : Option Instr := shardInstr Cert.Shard4.shardCode Cert.Shard4.basePc pc
private theorem regAt_sAt {pc : Nat} {f : Instr → Nat} (h : (sAt pc).isSome = true) :
    regAt pc f = ((sAt pc).map f).getD 0 := by
  unfold regAt; cases hi : sAt pc with
  | none => simp [hi] at h | some ins => rw [shard_code Cert.Shard4.shardCode_ok hi]
private theorem regAt_eq {pc : Nat} {f : Instr → Nat} {r : Nat} (h : (sAt pc).map f = some r) :
    regAt pc f = r := by
  unfold regAt; cases hi : sAt pc with
  | none => simp [hi] at h
  | some ins => rw [shard_code Cert.Shard4.shardCode_ok hi]; simpa [hi] using h

private def ldDstsShard (j : Fin 16) : List Nat :=
  (List.finRange 16).map fun p => ((sAt (Ref.refPcs.consPc (.load j))).map (tcDstReg p.val)).getD 0
private def packRegShard (j : Fin 16) (p : Fin 8) : Nat :=
  ((sAt (Ref.refPcs.consPc (.store ⟨j.val / 2, by omega⟩
    ⟨2 * (j.val % 2) + p.val / 4, by omega⟩ 0))).map (memSrcReg (p.val % 4))).getD 0
private def tcAddrShard (j : Fin 16) : Nat :=
  ((sAt (Ref.refPcs.consPc (.load j))).map tcAddrReg).getD 0
private def cvtTriplesShard (j : Fin 16) : List (Nat × Nat × Nat) :=
  (List.finRange 8).map fun p =>
    (packRegShard j p, (ldDstsShard j).getD (2 * p.val + 1) 0, (ldDstsShard j).getD (2 * p.val) 0)

private theorem rTcAddr_shard (j : Fin 16) : rTcAddr j = tcAddrShard j :=
  regAt_sAt (by revert j; decide +kernel)
private theorem rTcDst_shard (j : Fin 16) (p : Fin 16) :
    rTcDst j p = (ldDstsShard j).getD p.val 0 := by
  rw [rTcDst, regAt_sAt (by revert j; decide +kernel), ldDstsShard]
  simp [List.getD_eq_getElem?_getD, p.isLt]
private theorem rPackReg_shard (j : Fin 16) (p : Fin 8) : rPackReg j p = packRegShard j p :=
  regAt_sAt (by revert j p; decide +kernel)
private def coreKeep (r : Nat) : Bool :=
  r != 47 && r != 48 && r != 894 && notSetupReg r &&
  r != 887 && r != 888 && r != 889 && r != 890 && r != 892 && r != 891 && r != 143 && r != 11

private theorem code_load_j (j : Fin 16) :
    kernel.code[Ref.refPcs.consPc (.load j)]? =
      some ⟨none, .tcLd (ldDstsShard j) (tcAddrShard j) .s32x32b none⟩ :=
  shard_code_fin (N := 16) (pc := fun i : Fin 16 => Ref.refPcs.consPc (.load i))
    (ins := fun i : Fin 16 => ⟨none, .tcLd (ldDstsShard i) (tcAddrShard i) .s32x32b none⟩)
    Cert.Shard4.shardCode_ok (by kernel_rfl) j
theorem code_load_spec (j : Fin 16) :
    ∃ ds ta, ds.length = 16 ∧
      kernel.code[Ref.refPcs.consPc (.load j)]? = some ⟨none, .tcLd ds ta .s32x32b none⟩ :=
  ⟨ldDstsShard j, tcAddrShard j, by simp [ldDstsShard], code_load_j j⟩
theorem code_wait (j : Fin 16) :
    kernel.code[Ref.refPcs.consPc (.loadWait j)]? = some ⟨none, .tcWaitLd⟩ :=
  shard_code_fin (N := 16) (pc := fun i : Fin 16 => Ref.refPcs.consPc (.loadWait i))
    (ins := fun _ => ⟨none, .tcWaitLd⟩) Cert.Shard4.shardCode_ok (by kernel_rfl) j

private theorem cvtCode_j (j : Fin 16) :
    CvtCode kernel (Ref.refPcs.consPc (.loadWait j) + 1) (cvtTriplesShard j) := by
  suffices ∀ k (hk : k ≤ 8), CvtCode kernel (Ref.refPcs.consPc (.loadWait j) + 1 + (8 - k))
      ((cvtTriplesShard j).drop (8 - k)) by simpa using this 8 (le_refl 8)
  intro k; induction k with
  | zero => intro _; rw [List.drop_eq_nil_iff.mpr (by simp [cvtTriplesShard])]; trivial
  | succ k ih =>
    intro hk; have hi : 8 - (k + 1) < (cvtTriplesShard j).length := by simp [cvtTriplesShard]; omega
    rw [List.drop_eq_getElem_cons hi]
    refine ⟨?_, by have := ih (by omega); rwa [show Ref.refPcs.consPc (.loadWait j) + 1 +
      (8 - (k + 1)) + 1 = Ref.refPcs.consPc (.loadWait j) + 1 + (8 - k) by omega,
      show 8 - (k + 1) + 1 = 8 - k by omega]⟩
    let idx : Fin 128 := ⟨8 * j.val + (8 - (k + 1)), by omega⟩
    have h := shard_code_fin (N := 128)
      (pc := fun i : Fin 128 =>
        Ref.refPcs.consPc (.loadWait ⟨i.val / 8, by omega⟩) + 1 + i.val % 8)
      (ins := fun i : Fin 128 =>
        let c := (cvtTriplesShard ⟨i.val / 8, by omega⟩).getD (i.val % 8) (0, 0, 0)
        ⟨none, .cvt (cvtPairInstr c.1 c.2.1 c.2.2)⟩)
      Cert.Shard4.shardCode_ok (by kernel_rfl) idx
    rw [show (⟨idx.val / 8, by omega⟩ : Fin 16) = j from Fin.ext (by dsimp [idx]; omega),
      show idx.val % 8 = 8 - (k + 1) by dsimp [idx]; omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD] at h; exact h

private theorem loadMeta_ok (j : Fin 16) :
    Ref.refPcs.consPc (.loadWait j) = Ref.refPcs.consPc (.load j) + 1 ∧
    (ldDstsShard j).Nodup ∧ CvtFresh (cvtTriplesShard j) ∧
    (ldDstsShard j).all (fun r => coreKeep r &&
      (List.finRange 16).all fun j' => (List.finRange 8).all fun p' => r != packRegShard j' p') =
      true ∧
    ((cvtTriplesShard j).map Prod.fst).all (fun r => coreKeep r &&
      (List.finRange 16).all fun j' => if j'.val < j.val then
        (List.finRange 8).all fun p' => r != packRegShard j' p' else true) = true := by
  revert j; decide +kernel
private theorem pc_load_succ (j : Fin 16) (hj : j.val + 1 < 16) :
    Ref.refPcs.consPc (.loadWait j) + 1 + 8 = Ref.refPcs.consPc (.load ⟨j.val + 1, hj⟩) := by
  revert j hj; decide +kernel
private theorem rEpiLeadPred_0_eq_l : rEpiLeadPred 0 = 11 := regAt_eq (by decide +kernel)

private theorem setRegs_get_not_mem (t : TState) (ds : List Nat) (vs : List Value) (r : Nat)
    (h : r ∉ ds) : (setRegs t ds vs).regs r = t.regs r := by
  induction ds generalizing t vs with
  | nil => rfl | cons d ds ih => cases vs with | nil => rfl | cons v vs =>
    simp only [List.mem_cons, not_or] at h; exact (ih _ _ h.2).trans (setReg_ne h.1)
private theorem setRegs_get_mem (t : TState) (ds : List Nat) (vs : List Value)
    (hnd : ds.Nodup) (hlen : vs.length = ds.length) (i : Nat) (hi : i < ds.length) :
    (setRegs t ds vs).regs ds[i] = some vs[i] := by
  induction ds generalizing t vs i with
  | nil => simp at hi | cons d ds ih => cases vs with | nil => simp at hlen | cons v vs =>
    simp only [List.nodup_cons] at hnd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    cases i with
    | zero => exact (setRegs_get_not_mem _ _ _ _ hnd.1).trans setReg_eq
    | succ i => exact ih _ _ hnd.2 hlen i (by simpa using hi)
private theorem setRegs_fields (t : TState) (ds : List Nat) (vs : List Value) :
    (setRegs t ds vs).pc = t.pc ∧ (setRegs t ds vs).sub = t.sub ∧
    (setRegs t ds vs).acc = t.acc ∧ (setRegs t ds vs).fault = t.fault := by
  induction ds generalizing t vs with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩ | cons _ _ ih => cases vs with
    | nil => exact ⟨rfl, rfl, rfl, rfl⟩ | cons _ _ => exact ih _ _

private theorem tmpl_load_exact (j : Fin 16) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .load j) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op = .tcLd (256 * (tidOf L g / 32 / 4) + 16 * j.val) 16 .s32x32b
      (fun vals => setRegs (PTX.next t) (ldDstsShard j) vals) := by
  cases d; simp only at hs hat hc ⊢; subst hs
  have hlen : (ldDstsShard j).length = 16 := by simp [ldDstsShard]
  simpa [hlen] using tmpl_tc_ld (A := Prod) (g := g) hc (code_load_j j)
    (by simp [Assumptions.idealArith, Assumptions.clusterMbar, Assumption.clusterScopeMbarAt,
      Assumptions.pollAgree, Assumption.pollAgreeAt])
    (fun _ h => by cases h) (by rw [hpre.block])
    (rTcAddr_shard j ▸ hat.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 j) (by omega) (by rw [hlen]; decide)
    (by simp [tcDataAddressOk, TcShape.splitOk, tmemLaneFieldOk, TcShape.lanes]; left; omega)

theorem tmpl_load (j : Fin 16) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .load j) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    ∃ k, eventTmpl Prod L g t ins.op =
      .tcLd (256 * (tidOf L g / 32 / 4) + 16 * j.val) 16 .s32x32b k :=
  ⟨_, tmpl_load_exact j hpre htid hs hat hc⟩

theorem tmpl_loadWait (j : Fin 16) (hpre : Pre P L mem0) (hs : d.site = .loadWait j)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op = .tc .waitLd (PTX.next t) := by
  cases d; simp only at hs hc ⊢; subst hs
  exact tmpl_tc_wait_ld hc (code_wait j) (by rw [hpre.block])

theorem tmpl_accArrive (hpre : Pre P L mem0) (hg : g < L.threads) (htid : tidOf L g < 256)
    (hs : d.site = .accArrive) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    ∃ sc, eventTmpl Prod L g t ins.op =
      .arrive (Bar.loc L (2 * ((g / L.block) / 2)) ⟨.acc, tidOf L g / 32 / 4, false⟩) 0
        (PTX.next t) 1 true sc := by
  cases d; simp only at hs hat hc ⊢; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  have hcta := cta_lt hpre hg
  have hpeer : 2 * (g / L.block / 2) < L.grid := by rw [hpre.grid] at hcta ⊢; omega
  have hsame : L.clusterOfCta (g / L.block) = L.clusterOfCta (2 * (g / L.block / 2)) := by
    rw [clusterOfCta_eq hpre, clusterOfCta_eq hpre]; omega
  have ha := (show rAccArrAddr = Cert.Regs.reg_mbarArrive_13_addr from regAt_eq (by decide +kernel))
    ▸ hat.2.2.2.2.2.2.2.2.2.1
  have hboff : L.sharedBase + (88 + 8 * (tidOf L g / 32 / 4)) =
      L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88 := by omega
  have hm : mbarClusterLoc L g t Cert.Regs.reg_mbarArrive_13_addr 0 =
      .ok (Bar.loc L (2 * ((g / L.block) / 2)) ⟨.acc, tidOf L g / 32 / 4, false⟩) := by
    simp [mbarClusterLoc, sharedEffAddr, readSharedAddress, readValue, readReg, ha, Bar.loc,
      Bar.off, hboff, trunc32_ofNat_lt (n := L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88)
        (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88 < 18446744073709551616
        by omega), show L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88 < 4294967296 by omega,
      show (L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88) % 8 = 0 by omega,
      hg, hpeer, hsame, bind, Except.bind, pure, Except.pure]
  obtain ⟨sc, htmpl⟩ := tmpl_mbar_arrive_at (A := Prod) hc Cert.Shard4.code_mbarArrive_13
    (by simpa using hm) (readBits_imm (n := 0) (by decide)) (readBits_imm (n := 1) (by decide))
  simpa [mbarStateDest] using ⟨sc, htmpl⟩

private theorem coreKeep_frame {d' : D} {t' : TState} {ws : List Nat}
    (hb : BaseRegs L g t) (hs : SetupRegs L g t) (hl : LoopRegs d t)
    (hp11 : t.regs (rEpiLeadPred 0) =
      some (.pred (decide ((tidOf L g / 32 % 4 ||| tidOf L g % 32) ≠ 0))))
    (hnot : ∀ r, r ∉ ws → t'.regs r = t.regs r) (hall : ∀ r ∈ ws, coreKeep r = true)
    (hm : d'.m = d.m := by rfl) (hn : d'.n = d.n := by rfl) (hcp : d'.cp = d.cp := by rfl)
    (hap : d'.ap = d.ap := by rfl) (hm' : d'.m' = d.m' := by rfl) (hn' : d'.n' = d.n' := by rfl)
    (hx : d'.x = d.x := by rfl)
    (hab : d'.afterBar = true → d.afterBar = true := by intro _; rfl) :
    BaseRegs L g t' ∧ SetupRegs L g t' ∧ LoopRegs d' t' ∧
      t'.regs (rEpiLeadPred 0) =
        some (.pred (decide ((tidOf L g / 32 % 4 ||| tidOf L g % 32) ≠ 0))) := by
  have hk : ∀ r, coreKeep r = false → t'.regs r = t.regs r := fun r hr =>
    hnot r fun hm => absurd (hall r hm) (by rw [hr]; decide)
  exact ⟨baseRegs_of_eq hb fun r hr => hk r (by unfold coreKeep; simp_all),
    setupRegs_of_eq hs fun r hr => hk r (by unfold coreKeep; simp_all),
    loopRegs_of_eq hl (fun r hr => hk r (by unfold coreKeep; simp_all))
      hm hn hcp hap hm' hn' hx hab,
    by rw [rEpiLeadPred_0_eq_l] at hp11 ⊢; exact (hk 11 (by decide)).trans hp11⟩

theorem step_load [CodeParams] (j : Fin 16) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .load j) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  rcases d with ⟨_, m, n, m', n', cp, ap, resp, x, acc, base⟩; simp only at *; subst hs
  rw [tmpl_load_exact j hpre htid rfl hat hc] at hf
  obtain ⟨vals, hlen, rfl, hu⟩ := hf; cases hu
  have hmeta := loadMeta_ok j; have hall := List.all_eq_true.mp hmeta.2.2.2.1
  let d' : D := ⟨.loadWait j, m, n, m', n', cp, ap, resp, x, loadAcc acc j.val vals, base⟩
  have hfr := coreKeep_frame (d' := d') hat.2.2.2.2.1 hat.2.2.2.2.2.1 hat.2.2.2.2.2.2.1
    hat.2.2.2.2.2.2.2.1 (fun r hr => setRegs_get_not_mem (PTX.next t) (ldDstsShard j) vals r hr)
    (fun r hr => (Bool.and_eq_true _ _ |>.mp (hall r hr)).1)
  have hflds := setRegs_fields (PTX.next t) (ldDstsShard j) vals
  refine .inl (.inr ⟨d', setRegs (PTX.next t) (ldDstsShard j) vals, by simp [next, d'], .refl,
    ⟨by rw [hflds.1, PTX.next, hat.1, hmeta.1], by rw [hflds.2.1, PTX.next, hat.2.1]; rfl,
     by rw [hflds.2.2.1, PTX.next, hat.2.2.1], by rw [hflds.2.2.2, PTX.next, hat.2.2.2.1],
     hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2, ?_, ?_⟩, inv_same hi⟩)
  · intro j' hj' p'
    have hne : rPackReg j' p' ∉ ldDstsShard j := fun hm =>
      absurd (rPackReg_shard j' p') (bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp
        (Bool.and_eq_true _ _ |>.mp (hall _ hm)).2 j' (List.mem_finRange j')) p'
        (List.mem_finRange p')))
    rw [setRegs_get_not_mem (PTX.next t) _ _ _ hne]
    simpa [d', loadAcc, PTX.next, show ¬(16 * j.val ≤ 16 * j'.val + 2 * p'.val + 1) by omega,
      show ¬(16 * j.val ≤ 16 * j'.val + 2 * p'.val) by omega] using hat.2.2.2.2.2.2.2.2 j' hj' p'
  · intro p; have hldlen : (ldDstsShard j).length = 16 := by simp [ldDstsShard]
    rw [rTcDst_shard j p, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some, setRegs_get_mem (PTX.next t) (ldDstsShard j) vals hmeta.2.1 (by omega)
        p.val (by omega)]
    simp [d', loadAcc, p.isLt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show p.val < vals.length by omega)]

theorem step_loadWait [cp : CodeParams] (hchunk : cp.chunkOk = Consumer.chunkOk)
    (j : Fin 16) (hpre : Pre P L mem0) (hg : g < L.threads) (htid : tidOf L g < 256)
    (hs : d.site = .loadWait j) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  rcases d with ⟨_, m, n, m', n', cp_, ap, resp, x, acc, base⟩; simp only at *; subst hs
  let d0 : D := ⟨.loadWait j, m, n, m', n', cp_, ap, resp, x, acc, base⟩
  rw [tmpl_loadWait (d := d0) j hpre rfl hc] at hf; obtain ⟨rfl, hu⟩ := hf; cases hu
  have hmeta := loadMeta_ok j; have hall := List.all_eq_true.mp hmeta.2.2.2.2
  have hpc1 : (PTX.next t).pc = Ref.refPcs.consPc (.loadWait j) + 1 := by simp [PTX.next, hat.1]
  have hsrc : ∀ c ∈ cvtTriplesShard j, ∃ p : Fin 8,
      c = (packRegShard j p, (ldDstsShard j).getD (2 * p.val + 1) 0,
        (ldDstsShard j).getD (2 * p.val) 0) ∧
      (PTX.next t).regs c.2.1 = some (acc (16 * j.val + 2 * p.val + 1)) ∧
      (PTX.next t).regs c.2.2 = some (acc (16 * j.val + 2 * p.val)) := fun c hc' => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hc'
    exact ⟨p, rfl, rTcDst_shard j ⟨2 * p.val + 1, by omega⟩ ▸
      hat.2.2.2.2.2.2.2.2.2 ⟨2 * p.val + 1, by omega⟩,
      rTcDst_shard j ⟨2 * p.val, by omega⟩ ▸
        hat.2.2.2.2.2.2.2.2.2 ⟨2 * p.val, by omega⟩⟩
  cases hok : chunkOk acc j with
  | false =>
    have hbad : ∃ c ∈ cvtTriplesShard j, ∀ va vb,
        (PTX.next t).regs c.2.1 = some va → (PTX.next t).regs c.2.2 = some vb →
        ∃ f, cvtPairE va vb = .error f := by
      simp only [chunkOk, List.all_eq_false] at hok; obtain ⟨p, hp, hfail⟩ := hok
      have ha := rTcDst_shard j ⟨2 * p.val + 1, by omega⟩ ▸
        hat.2.2.2.2.2.2.2.2.2 ⟨2 * p.val + 1, by omega⟩
      have hb := rTcDst_shard j ⟨2 * p.val, by omega⟩ ▸
        hat.2.2.2.2.2.2.2.2.2 ⟨2 * p.val, by omega⟩
      cases hce : cvtPairE (acc (16 * j.val + 2 * p.val + 1)) (acc (16 * j.val + 2 * p.val)) with
      | ok _ => simp [hce, Except.toBool] at hfail
      | error f =>
        refine ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, fun va vb hva hvb => ?_⟩
        rw [PTX.next] at hva hvb
        rw [Option.some.inj (hva.symm.trans ha), Option.some.inj (hvb.symm.trans hb)]
        exact ⟨f, hce⟩
    exact .inr ⟨by simp [next, hchunk, hok],
      cvt_chain_dead (K := kernel) (A := Prod) (L := L) (g := g) prod_ideal_cvt prod_decline_cvt
        (cvtTriplesShard j) (PTX.next t) (hpc1 ▸ cvtCode_j j) hmeta.2.2.1 hat.2.2.2.1
        (fun c hc' => by obtain ⟨_, -, ha, hb⟩ := hsrc c hc'; exact ⟨⟨_, ha⟩, ⟨_, hb⟩⟩)
        hbad⟩
  | true =>
    have hgood : ∀ c ∈ cvtTriplesShard j, ∃ va vb, (PTX.next t).regs c.2.1 = some va ∧
        (PTX.next t).regs c.2.2 = some vb ∧ ∃ v, cvtPairE va vb = .ok v := by
      intro c hc'; obtain ⟨p, -, ha, hb⟩ := hsrc c hc'
      have h1 := List.all_eq_true.mp hok p (List.mem_finRange p)
      cases hce : cvtPairE (acc (16 * j.val + 2 * p.val + 1)) (acc (16 * j.val + 2 * p.val)) with
      | error _ => simp [hce, Except.toBool] at h1 | ok v => exact ⟨_, _, ha, hb, v, hce⟩
    obtain ⟨t1, hrun, hpc', hsub', hacc', hflt', hdst, hnot⟩ :=
      cvt_chain (K := kernel) (A := Prod) (L := L) (g := g) prod_ideal_cvt prod_decline_cvt
        (cvtTriplesShard j) (PTX.next t) (hpc1 ▸ cvtCode_j j) hmeta.2.2.1
        hat.2.2.2.1 (by simp [PTX.next, hat.2.1, Site.sub]) hat.2.2.1 hgood
    have hfr := coreKeep_frame (d := d0) (d' := { d0 with site := .accArrive })
      hat.2.2.2.2.1 hat.2.2.2.2.2.1 hat.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.1 hnot
      (fun r hr => (Bool.and_eq_true _ _ |>.mp (hall r hr)).1)
    have hpack : PackedPrefix acc (j.val + 1) t1 := fun j' hj' p' => by
      by_cases hlt : j'.val < j.val
      · have hne : rPackReg j' p' ∉ (cvtTriplesShard j).map Prod.fst := fun hm => by
          have h2 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp (hall _ hm)).2 j'
            (List.mem_finRange j')
          simp only [hlt, ↓reduceIte, List.all_eq_true, bne_iff_ne] at h2
          exact h2 p' (List.mem_finRange p') (rPackReg_shard j' p')
        rw [hnot _ hne]; exact hat.2.2.2.2.2.2.2.2.1 j' hlt p'
      · obtain rfl : j' = j := Fin.ext (by omega)
        rw [rPackReg_shard]
        exact hdst _ (List.mem_map.mpr ⟨p', List.mem_finRange p', rfl⟩) _ _
          (rTcDst_shard j' ⟨2 * p'.val + 1, by omega⟩ ▸
            hat.2.2.2.2.2.2.2.2.2 ⟨2 * p'.val + 1, by omega⟩)
          (rTcDst_shard j' ⟨2 * p'.val, by omega⟩ ▸
            hat.2.2.2.2.2.2.2.2.2 ⟨2 * p'.val, by omega⟩)
    by_cases hj : j.val + 1 < 16
    · exact .inl (.inr ⟨{ d0 with site := .load ⟨j.val + 1, hj⟩ }, t1,
        by simp [next, hchunk, hok, hj, d0], Core.run_rtg hrun,
        ⟨by rw [hpc', hpc1, show (cvtTriplesShard j).length = 8 by simp [cvtTriplesShard],
          pc_load_succ j hj], hsub', hacc', hflt', hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2, hpack⟩,
        inv_same hi⟩)
    · obtain rfl : j = ⟨15, by decide⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
      have hbase := hpre.sharedRange; unfold sharedBytes at hbase
      have hpc909 : t1.pc = 909 := by
        rw [hpc', hpc1,
          show (cvtTriplesShard ⟨15, by decide⟩).length = 8 by simp [cvtTriplesShard]]
        decide
      have h431 : t1.regs 431 = some (b32 (L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88)) :=
        (show rAccArrBase = 431 from regAt_eq (by decide +kernel)) ▸ hfr.2.1.2.2.2.2.1
      have hsb88 : L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88 < 2 ^ 32 := by omega
      suffices ∃ t2, execPath Prod L g (Cert.Paths4.path_entry_221.drop 8) t1 = some t2 ∧
          AtD L g { d0 with site := .accArrive } t2 from this.elim fun t2 h =>
        .inl (.inr ⟨{ d0 with site := .accArrive }, t2, by simpa [next, hchunk, d0] using hok,
          (Core.run_rtg hrun).trans (run_rtg (runPath_generic
            (checkCodeTable_drop Cert.Paths4.path_entry_221_ok 8) h.1)), h.2, inv_same hi⟩)
      apply Exists.intro; refine ⟨?_, ?_⟩
      · rw [state_toRegsOver hpc909 hsub' hacc' hflt']
        dsimp only [Cert.Paths4.path_entry_221, List.drop_succ_cons, List.drop_zero]
        pcc_run [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr, h431, readSharedAddress, hg, cta_lt hpre hg, hsb88,
          and_self, or_self, true_or, ↓reduceIte, trunc32_ofNat_lt hsb88,
          show (truncBits 32 (BitVec.ofInt 64 0)).toNat = 0 by decide, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88 < 2 ^ 64 by omega),
          map_zero hpre hg (L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88)]
      · refine ⟨rfl, rfl, rfl, rfl,
          baseRegs_frame hfr.1 (by simp only [List.map_cons, List.map_nil]; decide),
          setupRegs_frame hfr.2.1 (by simp only [List.map_cons, List.map_nil]; decide),
          loopRegs_frame hfr.2.2.1 (by simp only [List.map_cons, List.map_nil]; decide)
            rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl),
          by dsimp only; rw [rEpiLeadPred_0_eq_l,
               regs_frame_keys (by simp only [List.map_cons, List.map_nil]; decide),
               ← rEpiLeadPred_0_eq_l]; exact hfr.2.2.2,
          fun j' hj' p' => by
            dsimp only; rw [rPackReg_shard j' p',
              regs_frame_keys (by simp only [List.map_cons, List.map_nil]
                                  revert j' p'; decide +kernel),
              ← rPackReg_shard j' p']; exact hpack j' hj' p',
          by rw [show rAccArrAddr = Cert.Regs.reg_mbarArrive_13_addr from
               regAt_eq (by decide +kernel)]; simp only [PTX.V5.Tactics.reduceToRegsOver],
          by rw [show rAccArrGuard = Cert.Regs.reg_mbarArrive_13_guard from
               regAt_eq (by decide +kernel)]; simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl⟩

theorem step_accArrive [CodeParams] (hpre : Pre P L mem0) (hg : g < L.threads)
    (htid : tidOf L g < 256) (hs : d.site = .accArrive) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  rcases d with ⟨_, m, n, m', n', cp, ap, resp, x, acc, base⟩; simp only at *; subst hs
  obtain ⟨_, htmpl⟩ := tmpl_accArrive hpre hg htid rfl hat hc
  rw [htmpl] at hf; obtain ⟨rfl, hu⟩ := hf; cases hu
  exact .inl (.inr ⟨⟨.drain 0, m, n, m', n', cp, ap, resp, x, acc, base⟩, PTX.next t,
    by simp [next], .refl,
    ⟨by simp [PTX.next, hat.1, Ref.refPcs], by simp [PTX.next, hat.2.1, Site.sub], hat.2.2.1,
     hat.2.2.2.1, hat.2.2.2.2.1, hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1,
     hat.2.2.2.2.2.2.2.2.1⟩, inv_same hi⟩)

end
end PTX.Kernels.Fp16Gemm8192.Proof.Consumer
