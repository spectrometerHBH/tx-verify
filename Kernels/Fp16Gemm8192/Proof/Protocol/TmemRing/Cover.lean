-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Tasks
import Kernels.Fp16Gemm8192.Proof.Protocol.Core
import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Cover
import Kernels.Fp16Gemm8192.Proof.Protocol.TmemRing.Blocker
import Kernels.Fp16Gemm8192.Proof.Protocol.TmemRing.Order
import Kernels.Fp16Gemm8192.Proof.Support
import Lemmas.Protocol.ClusterTrace

public section

/-! # The commits notified an exited CTA -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace TmemRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **An accumulator commit notified an exited CTA of the pair.** -/
theorem acc_commit_notified (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hag : AllResponsesAgree L X) {M kc pcc : Nat}
    {csp : TcCommit.Spec} {k : Fin 2}
    (hec : X.get (M, kc) = some ⟨pcc, .tc (.commit csp)⟩)
    (hmb : csp.mbar = Bar.loc L (M / L.block) ⟨.acc, M % L.block / 32 % 2, true⟩)
    (hex : CtaExited L X (M / L.block + k.val)) :
    SharedFinished L kernel Prod X (.async (M, kc) (.tcNotify ⟨k.val, by omega⟩))
      (M / L.block + k.val) := by
  classical
  have hb := hpre.block
  have hgr := hpre.grid
  have hM := V5.Frame.lt_of_get hX hec
  obtain ⟨dc, hσc⟩ := V5.Frame.event_state ht.sound hX ht.tracked hec (by simp)
  obtain ⟨mc, rfl, heven, -⟩ := ht.commit_spec hM hec hσc rfl
  have hwM := ht.role_warp hM (len_of_get hec).le hσc
  simp only [roleWarp] at hwM
  set c := M / L.block / 2 with hc
  have hMc : M / L.block = 2 * c := by omega
  set j : Fin 2 := ⟨M % L.block / 32 % 2, by omega⟩ with hj
  have hMg : M / L.block < L.grid := (Nat.div_lt_iff_lt_mul (by omega)).mpr hM
  have hTg : M / L.block + k.val < L.grid := by
    have := k.isLt
    rw [hgr] at hMg ⊢
    omega
  -- the consumer of buffer `j` at the first thread of warp `4 j` of the exited CTA
  set h := (M / L.block + k.val) * L.block + 128 * j.val with hh
  have hht : h < L.threads := by
    change _ < L.grid * L.block
    have := j.isLt
    rw [hh, hb]
    rw [hb] at hTg
    omega
  have hhc : h / L.block = M / L.block + k.val := by
    have := j.isLt
    rw [hh, hb]
    omega
  have hhm : h % L.block = 128 * j.val := by
    have := j.isLt
    rw [hh, hb]
    omega
  have hhw : h % L.block / 32 < 8 := by have := j.isLt; omega
  obtain ⟨px, hlasth⟩ := hex h hht hhc
  obtain ⟨hpollh, jhr, pchr, phr, acqhr, schr, pcrh, srch, bsh, rrh, hwhr, hrhr, hsfh, hresph,
    hnch, hcnth⟩ := ht.cons_exit_tiles hht hhw hlasth
  set b : Fin 256 := ⟨k.val * 128, by have := k.isLt; omega⟩ with hbdef
  have hcb : consumerOf L c j b = h := by
    have := k.isLt
    have := j.isLt
    rw [hh, hMc]
    simp only [consumerOf, hbdef]
    rw [hb]
    omega
  have hown : (slot L c j).owner b = k := by
    apply Fin.ext
    simp only [slot, hbdef]
    omega
  set F := (slot L c j).full k with hF
  have hgrp : h % L.block / 32 / 4 = j.val := by
    have := j.isLt
    rw [hhm]
    omega
  have hFh : (Bar.loc L (h / L.block) ⟨.acc, h % L.block / 32 / 4, true⟩ : Loc) = F := by
    rw [hhc, hMc, hgrp]
    rfl
  rw [hFh] at hpollh
  -- the MMA thread's exit arrival
  have h2 := clusterExitAll hpre hX ht h px hht hlasth M hM
    (by simp only [clusterOfCta_eq hpre]; omega)
  obtain ⟨ka, m', hkal, hσa, hsa, hka1, ea, hea, harr⟩ := InputRing.exit_arrival hX ht hM hwM.2 h2
  obtain ⟨hacc, hcbm⟩ := ht.mma_exit_reads hM hkal.le hσa hsa
  set Rh := okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h) with hRh
  set RM := okPolls (Bar.loc L (M / L.block) ⟨.clc, 0, true⟩) ((X.tr M).take ka) with hRM
  -- the consumer polled the response at least as often
  have hle : RM ≤ Rh := by
    by_contra hlt
    push Not at hlt
    obtain ⟨jm, pcm, pm, acqm, scm, hjm, hwm, hcm'⟩ := MbarRing.Poll.exists_nth (X := X) (g := M)
      (k := ka) (m := Bar.loc L (M / L.block) ⟨.clc, 0, true⟩) (n := Rh - 1)
      (by omega)
    obtain ⟨pcr, a', bs', rr', hrd, hsf, hresp, hcl⟩ := hcbm jm pcm pm acqm scm hwm (by omega)
    have hbs := hag c h M jhr jm pchr pcm phr pm pcrh pcr acqhr acqm schr scm srch a' bsh bs'
      (by omega) rfl hwhr hwm (by omega) hrhr hsfh hrd hsf
    rw [hbs, hresp] at hresph
    obtain rfl := Option.some.inj hresph
    exact hnch hcl
  -- the consumer's last full poll
  have hRh1 : 1 ≤ Rh := by omega
  obtain ⟨jw, pcw, pw, acqw, scw, hjw, hww, hcw⟩ := MbarRing.Poll.exists_nth (X := X) (g := h)
    (k := (X.tr h).length) (m := F) (n := Rh - 1) 
    (by rw [List.take_length, hpollh]; omega)
  have hww' : X.get (consumerOf L c j b, jw) =
      some ⟨pcw, .wait ((slot L c j).full ((slot L c j).owner b)) pw true acqw scw⟩ := by
    rw [hcb, hown]
    exact hww
  obtain ⟨jr, w, hjr, hwid, -, -, -, hfl⟩ := cons_poll hpre hX ht hww'
  rw [hcb, hown, ← hF] at hfl
  rw [hown, ← hF] at hjr
  rw [hcb] at hwid
  rw [hcw] at hfl
  -- the MMA thread is the buffer's producer
  have hF0 : Bar.loc L (M / L.block) ⟨.acc, M % L.block / 32 % 2, true⟩ = (slot L c j).full 0 := by
    rw [hMc]
    rfl
  rw [hF0] at hacc hmb
  have hprod : producerThread L c j M = true := by
    simp only [producerThread, decide_eq_true_eq, hj]
    omega
  have hkc : kc < ka := InputRing.commit_before_arrival hX ht hM hea harr hka1 hec
  have hcmb : commitsTo ((slot L c j).full 0) ⟨pcc, .tc (.commit csp)⟩ = true := by
    simp [commitsTo, hmb]
  have hpoll : ∃ jf pcf pf acqf scf, X.get (M, jf) =
      some ⟨pcf, .wait ((slot L c j).empty 0) pf true acqf scf⟩ := by
    have htg := ht.acc_commit_ranks (j := j) (⟨0, by decide⟩ : Fin 16) hM hec hσc rfl
      (by rw [hmb, ← hF0]) (by decide)
    have hcbud := ht.commit_budget (b := ⟨.acc, j.val, true⟩) hM hec hσc rfl htg j.isLt
    have hpe : (Bar.partner ⟨.acc, j.val, true⟩).loc L (M / L.block) = (slot L c j).empty 0 := by
      simp only [slot, Bar.partner, Bool.not_true, hMc]
    rw [hpe] at hcbud
    obtain ⟨jf, pcf, pf, acqf, scf, -, hf⟩ := exists_okPoll (X := X) (g := M) (k := kc)
      (m := (slot L c j).empty 0) (by omega)
    exact ⟨jf, pcf, pf, acqf, scf, hf⟩
  obtain ⟨jf, pcf, pf, acqf, scf, hf⟩ := hpoll
  have hMeq := producer_eq hX ht hprod hf
  -- the notifications before the consumer's poll name every commit; one names this commit
  let f : Record Ref → Nat := fun x => match x.id with
    | .async i _ => i.2
    | _ => 0
  set xs := ((X.objects F).take jr).filter isArrival with hxs
  have hnd : (X.objects F).Nodup := List.Nodup.of_map _ (hX.tma.2.2.1 F).1.1
  have hxsnd : xs.Nodup := (hnd.sublist (List.take_sublist _ _)).filter _
  have hcommit_of : ∀ x ∈ xs, ∃ jc pcx sp, x.id = .async (M, jc) (.tcNotify ⟨k.val, by omega⟩) ∧
      X.get (M, jc) = some ⟨pcx, .tc (.commit sp)⟩ ∧ sp.mbar = (slot L c j).full 0 ∧
      x ∈ X.objects F := by
    intro x hx
    obtain ⟨hxt, hxn⟩ := List.mem_filter.mp hx
    obtain ⟨jc, pcx, sp, hid, hcx, hmbx, -⟩ :=
      notify_commit hpre hX ht (List.mem_of_mem_take hxt) hxn
    rw [← hMeq] at hid hcx
    exact ⟨jc, pcx, sp, hid, hcx, hmbx, List.mem_of_mem_take hxt⟩
  obtain ⟨x, hx, hfx⟩ := InputRing.exists_hit xs hxsnd (X.tr M) (commitsTo ((slot L c j).full 0))
    ka f
    (fun x hx => by
      obtain ⟨jc, pcx, sp, hid, hcx, hmbx, -⟩ := hcommit_of x hx
      have hfx : f x = jc := by simp only [f, hid]
      rw [hfx]
      refine ⟨InputRing.commit_before_arrival hX ht hM hea harr hka1 hcx, ?_⟩
      change (X.get (M, jc)).any _ = true
      rw [hcx]
      simp [commitsTo, hmbx])
    (fun x hx y hy hxy => by
      obtain ⟨jc, -, -, hid, -, -, hxm⟩ := hcommit_of x hx
      obtain ⟨jc', -, -, hid', -, -, hym⟩ := hcommit_of y hy
      have h1 : f x = jc := by simp only [f, hid]
      have h2 : f y = jc' := by simp only [f, hid']
      rw [h1, h2] at hxy
      subst hxy
      exact hX.record_eq hxm hym (hid.trans hid'.symm))
    (by
      rw [hacc, hxs, ← List.countP_eq_length_filter]
      omega)
    hkc (by change (X.get (M, kc)).any _ = true; rw [hec]; exact hcmb)
  obtain ⟨jc, pcx, sp, hid, -, -, hxm⟩ := hcommit_of x hx
  have hfx' : f x = jc := by simp only [f, hid]
  rw [hfx'] at hfx
  subst hfx
  -- the notification is present, and before the poll in the barrier's history
  have hobj : objectAction X X.async F (.async (M, jc) (.tcNotify ⟨k.val, by omega⟩)) =
      some x.action := by
    have h := ((hX.tma.2.2.1 _).2.1 x hxm).1
    rw [hid] at h
    exact h
  obtain ⟨-, -, -, -, hnotif⟩ := notify_facts hobj
  obtain ⟨hxt, -⟩ := List.mem_filter.mp hx
  obtain ⟨ix, hix⟩ := List.getElem?_of_mem hxt
  have hixl : ix < jr := by
    have := (List.getElem?_eq_some_iff.mp hix).1
    simp only [List.length_take] at this
    omega
  rw [List.getElem?_take_of_lt hixl] at hix
  have hbefore : MBarrier.Before (X.objects F) (.async (M, jc) (.tcNotify ⟨k.val, by omega⟩))
      (.thread (h, jw)) := ⟨ix, jr, x, w, hix, hid, hjr, hwid, hixl⟩
  refine ⟨hnotif, (h, (X.tr h).length - 1), px, hht, hhc, InputRing.exit_get hlasth, ?_⟩
  exact CompletedBefore.of_before hbefore (InputRing.before_exit hX ht hlasth hww)
end TmemRing

/-- **Every commit notified an exited CTA it targets.** -/
theorem commitNotified (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hag : AllResponsesAgree L X) : CommitNotified L X := by
  intro i s rank m hc htg hexit
  obtain ⟨M, kc⟩ := i
  obtain ⟨pcc, hec⟩ := hc
  have hM := V5.Frame.lt_of_get hX hec
  obtain ⟨dc, hσc⟩ := V5.Frame.event_state ht.sound hX ht.tracked hec (by simp)
  obtain ⟨mc, -, heven, hsite⟩ := ht.commit_spec hM hec hσc rfl
  have hr : rank.val < s.clusterSize ∧ s.mask.toNat / 2 ^ rank.val % 2 = 1 := by
    by_contra hn
    simp [TcCommit.target, hn] at htg
  simp only [TcCommit.target, hr, and_self, ↓reduceIte] at htg
  obtain rfl := Option.some.inj htg
  have hr2 : rank.val < 2 := by rcases hsite with ⟨_, -, rfl⟩ | ⟨-, rfl⟩ <;> exact hr.1
  set a : Fin 2 := ⟨rank.val, hr2⟩ with ha
  have hrank : rank = ⟨a.val, by omega⟩ := Fin.ext rfl
  have hcta : s.clusterBase + rank.val = M / L.block + a.val := by
    rcases hsite with ⟨_, -, rfl⟩ | ⟨-, rfl⟩ <;> simp only [ha] <;> omega
  simp only [hcta] at hexit ⊢
  rw [hrank]
  rcases hsite with ⟨s', -, rfl⟩ | ⟨-, rfl⟩
  · exact InputRing.slot_commit_notified hpre hX ht hag hec
      (InputRing.emptyLoc_bar L _ s') hexit
  · exact TmemRing.acc_commit_notified hpre hX ht hag (k := a) hec
      (by simp only [Bar.loc, Bar.off]; congr 1; omega) hexit
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The accumulator ring's completion before the release -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace TmemRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- An event past its thread's exit wait: every thread of its cluster has made both its cluster
arrivals. -/
theorem waited_arrivals (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {f : EvId} {ev : Event} (hf : X.get f = some ev)
    (hEW : ExitWaited ((X.tr f.1).take f.2)) {g : Nat} (hg : g < L.threads)
    (hsame : L.clusterOfCta (g / L.block) = L.clusterOfCta (f.1 / L.block)) :
    clArrives (X.tr g) = 2 := by
  have hfx : f.2 < (X.tr f.1).length := len_of_get hf
  obtain ⟨j, pcj, alj, hjf, hwj, hcountj⟩ := exit_wait_of hEW
  have h2 := two_arrivals_of_wait hpre hX ht (h := f.1) (j := j) hwj (by omega) hcountj hsame
  have h3 := clArrives_take_le hX ht hg (X.tr g).length
  rw [List.take_length] at h3
  omega

/-- **The exit arrival of a consumer.** A consumer thread with both its cluster arrivals makes the
second in its exit stage, with one arrival before it. -/
theorem cons_exit_arrival (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {h : Nat}
    (hh : h < L.threads)
    (hw : h % L.block / 32 < 8) (h2 : clArrives (X.tr h) = 2) :
    ∃ ka c, ka < (X.tr h).length ∧ V5.Frame.stateAt (code L) X h ka = some (some (.inr (.cons c))) ∧
      Consumer.exitOff c ≠ none ∧ clArrives ((X.tr h).take ka) = 1 := by
  obtain ⟨ka, ea, hea, harr, hcnt⟩ := MbarRing.Slot.exists_nth_countP isClArrive
    (xs := X.tr h) (c := 1) (by unfold clArrives at h2; omega)
  have hlt := (List.getElem?_eq_some_iff.mp hea).1
  obtain ⟨rel, al, hk⟩ := ClusterTrace.isArr_kind harr
  have he : X.get (h, ka) = some ea := hea
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by rintro pc f rfl; cases hk)
  have hph := (ht.cluster hh he hσ).1
  have hc1 : clArrives ((X.tr h).take ka) = 1 := hcnt
  rw [hc1] at hph
  obtain ⟨hev, hat⟩ := ((ht.cl_ops hh hσ).2 ea he).1 (by simp [isCluster, hk])
  rcases d with p | (l | m | sd | cs)
  · exfalso
    simp only [ThreadD.AtCluster] at hat
    rcases hat with h | h
    · simp [ThreadD.clPhase, h] at hph
    · simp only [ThreadD.clOps, h, clEvent] at hev
      rw [hev] at hk
      cases hk
  all_goals have hr := ht.role_warp hh hlt.le hσ
  all_goals simp only [roleWarp] at hr
  · omega
  · omega
  · omega
  · simp only [ThreadD.AtCluster] at hat
    rcases hat with hs | hs
    · exact ⟨ka, cs, hlt, hσ, by simp [Consumer.exitOff, hs], hc1⟩
    · simp [ThreadD.clPhase, hs] at hph

/-- **A Tensor Memory load is finished before an event of its cluster past an exit wait.** -/
theorem load_done (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {i f : EvId} {a : Nat} {vals : List Value} {sh : TcShape}
    {ev : Event} (hld : X.TLd i a vals sh) (hf : X.get f = some ev)
    (hEW : ExitWaited ((X.tr f.1).take f.2))
    (hc : f.1 / L.block / 2 = i.1 / L.block / 2) : TcMma.WaitBefore L X .waitLd i f := by
  obtain ⟨h, k⟩ := i
  obtain ⟨pc, hget⟩ := hld
  have hh := V5.Frame.lt_of_get hX hget
  obtain rfl := ht.ld_shape hh hget
  have hfh := V5.Frame.lt_of_get hX hf
  have hsame : L.clusterOfCta (h / L.block) = L.clusterOfCta (f.1 / L.block) := by
    simp only [clusterOfCta_eq hpre]
    simp only at hc
    omega
  obtain ⟨c, hσ, hoff, -⟩ := ht.data_loop hh hget rfl
  have hph : clArrives ((X.tr h).take k) ≤ 1 := by
    rw [(ht.cluster hh hget hσ).1]
    exact InputRing.clPhase_le_of_exitOff hoff
  have h2 := waited_arrivals hpre hX ht hf hEW hh hsame
  have hnot : ∀ {j : Nat} {e : Event}, (X.tr h)[j]? = some e → isClArrive e = false →
      clArrives ((X.tr h).take (j + 1)) = clArrives ((X.tr h).take j) := fun hj hn =>
    ClusterTrace.countP_take_succ_not hj hn
  have hk1 : clArrives ((X.tr h).take (k + 1)) ≤ 1 := by
    rw [hnot (show (X.tr h)[k]? = _ from hget) rfl]
    exact hph
  have hklen : k + 1 < (X.tr h).length := by
    by_contra hn
    rw [List.take_of_length_le (by omega)] at hk1
    omega
  have hw := (ht.cons_load hh hget hσ).2.2 hklen
  obtain ⟨pcw, hwget⟩ := hw
  have hk2 : ((X.tr h).take ((k + 1) + 1)).countP ClusterTrace.isArr ≤ 1 := by
    have := hnot (show (X.tr h)[k + 1]? = _ from hwget) rfl
    change clArrives _ ≤ 1
    omega
  exact ⟨(h, k + 1), ⟨pcw, hwget⟩, rfl, by simp,
    .inl (exitWaited_order hpre hX ht (e := (h, k + 1)) hk2 hf hEW ⟨hh, hfh, hsame⟩)⟩

/-- **An MMA is observed complete before an event of its cluster past an exit wait.** -/
theorem mma_done (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hag : AllResponsesAgree L X) {i f : EvId} {d : Nat}
    {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat} {ev : Event}
    (hmma : X.MmaIssue i d s acc mask) (hf : X.get f = some ev)
    (hEW : ExitWaited ((X.tr f.1).take f.2)) (hcf : f.1 / L.block / 2 = i.1 / L.block / 2) :
    TcMma.DoneBefore L X i f := by
  have hblock := hpre.block
  obtain ⟨M, k⟩ := i
  obtain ⟨pcm, hem⟩ := hmma
  have hM := V5.Frame.lt_of_get hX hem
  have hfh := V5.Frame.lt_of_get hX hf
  obtain ⟨dm, hσm⟩ := V5.Frame.event_state ht.sound hX ht.tracked hem (by simp)
  obtain ⟨hw89, hlead, hbatch⟩ := ht.mma_acc_batch hM hem hσm rfl
  obtain ⟨hlt, hclaims⟩ := ht.mma_tile hM hem hσm rfl
  set c := M / L.block / 2 with hc
  set j : Fin 2 := ⟨M % L.block / 32 % 2, Nat.mod_lt _ (by decide)⟩ with hj
  have hMc : M / L.block = 2 * c := by omega
  -- the MMA thread is the buffer's producer
  have hempty : Bar.loc L (M / L.block) ⟨.acc, M % L.block / 32 % 2, false⟩ =
    (slot L c j).empty 0 := by
    simp only [slot, hMc, hj]
  have hfull0 : Bar.loc L (M / L.block) ⟨.acc, M % L.block / 32 % 2, true⟩ = (slot L c j).full 0 :=
    by
    simp only [slot, hMc, hj, Fin.val_zero, Nat.add_zero]
  rw [hempty, hfull0] at hbatch
  rw [hfull0] at hlt
  have hprod : producerThread L c j M = true := by
    simp only [producerThread, decide_eq_true_eq, hj]
    omega
  obtain ⟨jp, pcp, pp, acqp, scp, -, hep⟩ := exists_okPoll (X := X) (g := M) (k := k)
    (m := (slot L c j).empty 0) (by omega)
  have hMp : M = producer L X c j := producer_eq hX ht hprod hep
  -- the buffer's consumer at the first thread of warp `4 j` of the leader CTA
  set h := consumerOf L c j 0 with hhdef
  have hhv : h = 2 * c * L.block + 128 * j.val := by
    simp only [hhdef, consumerOf, Fin.val_zero, Nat.zero_div, Nat.add_zero, Nat.zero_mod]
  have hgr : M / L.block < L.grid := (Nat.div_lt_iff_lt_mul (by omega)).mpr hM
  have hh : h < L.threads := by
    change _ < L.grid * L.block
    have := j.isLt
    rw [hhv, hblock]
    rw [hblock] at hgr hMc
    omega
  have hhc : h / L.block = 2 * c := by
    have := j.isLt
    rw [hhv, hblock]
    omega
  have hhw : h % L.block / 32 / 4 = j.val := by
    have := j.isLt
    rw [hhv, hblock]
    omega
  have hsame : L.clusterOfCta (h / L.block) = L.clusterOfCta (f.1 / L.block) := by
    simp only [clusterOfCta_eq hpre]
    omega
  have h2 := waited_arrivals hpre hX ht hf hEW hh hsame
  obtain ⟨ka, cs, hka, hσa, hoff, hka1⟩ := cons_exit_arrival hX ht hh (by omega) h2
  obtain ⟨hpollh, jhr, pchr, phr, acqhr, schr, pcrh, srch, bsh, rrh, hwhr, hrhr, hsfh, hresph,
    hnch, hcnth⟩ := ht.cons_exit_stage hh hka.le hσa hoff
  set Rh := okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) ((X.tr h).take ka) with hRh
  set RM := okPolls (Bar.loc L (M / L.block) ⟨.clc, 0, true⟩) ((X.tr M).take k) with hRM
  -- the consumer polled the response at least as often
  have hle : RM ≤ Rh := by
    by_contra hgt
    push Not at hgt
    obtain ⟨jm, pcm', pm, acqm, scm, hjm, hwm, hcm'⟩ := MbarRing.Poll.exists_nth (X := X) (g := M)
      (k := k) (m := Bar.loc L (M / L.block) ⟨.clc, 0, true⟩) (n := Rh - 1)
      (by omega)
    obtain ⟨pcr, a', bs', rr', hrd, hsf, hresp, hcl⟩ := hclaims jm pcm' pm acqm scm hwm (by omega)
    have hbs := hag c h M jhr jm pchr pcm' phr pm pcrh pcr acqhr acqm schr scm srch a' bsh bs'
      (by omega) rfl hwhr hwm (by omega) hrhr hsfh hrd hsf
    rw [hbs, hresp] at hresph
    obtain rfl := Option.some.inj hresph
    exact hnch hcl
  -- a full poll of the consumer before its arrival observes the MMA
  have hF : Bar.loc L (h / L.block) ⟨.acc, h % L.block / 32 / 4, true⟩ =
      (slot L c j).full ((slot L c j).owner 0) := by
    rw [hhc, hhw]
    rfl
  rw [hF] at hpollh
  obtain ⟨jw, pcw, pw, acqw, scw, hjw, hww, hcw⟩ := MbarRing.Poll.exists_nth (X := X) (g := h)
    (k := ka) (m := (slot L c j).full ((slot L c j).owner 0))
    (n := ((X.tr M).take k).countP (commitsTo ((slot L c j).full 0)))
    (by omega)
  have hsucc : ((X.tr M).take (k + 1)).countP (commitsTo ((slot L c j).full 0)) =
      ((X.tr M).take k).countP (commitsTo ((slot L c j).full 0)) := by
    rw [List.take_add_one, show (X.tr M)[k]? = _ from hem]
    simp [commitsTo]
  have hR : X.TcAsync (producer L X c j, k) := by
    rw [← hMp]
    exact .inl ⟨d, s, acc, mask, pcm, hem⟩
  rw [hMp] at hsucc
  obtain ⟨jw', hjw', ws, hobs, hsc⟩ := mma_observed hpre hX ht hR hww hcw (by rw [hsucc, ← hMp])
  have hcnt : ((X.tr h).take (jw' + 1)).countP ClusterTrace.isArr ≤ 1 := by
    have := ClusterTrace.countP_take_mono (xs := X.tr h) (p := ClusterTrace.isArr)
      (show jw' + 1 ≤ ka by omega)
    change _ ≤ clArrives _ at this
    omega
  rw [hMp]
  exact .inl ⟨_, ws, hobs, hsc,
    exitWaited_order hpre hX ht (e := (h, jw')) hcnt hf hEW ⟨hh, hfh, hsame⟩⟩

/-- **The accumulator ring's completion before the release** (`TmemExitDone`). -/
theorem tmemExitDone (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hag : AllResponsesAgree L X) : TmemExitDone L X :=
  ⟨fun _ _ _ _ _ _ _ hm hf hEW hc => mma_done hpre hX ht hag hm hf hEW hc,
    fun _ _ _ _ _ _ hl hf hEW hc => load_done hpre hX ht hl hf hEW hc⟩
end TmemRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # Who blocks a consumer at its accumulator-full wait (the export `ConsAccBlockedX`) -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
set_option maxRecDepth 100000
namespace TmemRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- The last of `n + 1` successes of a predicate is at an index whose prefix has `n` of them. -/
theorem exists_last_success {α : Type} (p : α → Bool) :
    ∀ (es : List α) (n : Nat), es.countP p = n + 1 →
      ∃ j, ∃ hj : j < es.length, p (es[j]'hj) = true ∧ (es.take j).countP p = n
  | [], _, h => by simp at h
  | e :: es, n, h => by
    by_cases hp : p e = true
    · cases n with
      | zero => exact ⟨0, by simp, by simpa using hp, by simp⟩
      | succ m =>
        have hes : es.countP p = m + 1 := by
          rw [List.countP_cons] at h
          simp only [hp, ite_true] at h
          omega
        obtain ⟨j, hj, hpj, hc⟩ := exists_last_success p es m hes
        refine ⟨j + 1, by simp only [List.length_cons]; omega, by simpa using hpj, ?_⟩
        rw [List.take_succ_cons, List.countP_cons, hp, hc]
        simp only [ite_true]
    · have hes : es.countP p = n + 1 := by
        rw [List.countP_cons] at h
        have hf : p e = false := by simpa using hp
        simp only [hf, Bool.false_eq_true, ite_false, add_zero] at h
        exact h
      obtain ⟨j, hj, hpj, hc⟩ := exists_last_success p es n hes
      refine ⟨j + 1, by simp only [List.length_cons]; omega, by simpa using hpj, ?_⟩
      have hf : p e = false := by simpa using hp
      rw [List.take_succ_cons, List.countP_cons, hf, hc]
      simp only [Bool.false_eq_true, ite_false, add_zero]

/-- **The counting bound on a consumer's successful response polls.** A consumer `g` of CTA
`g / L.block` in the cluster of thread `h` polls the response barrier successfully at `j`, and the
leader thread `h` polls it at `jh` and then reads a response claiming no CTA: the consumer's polls
before `j` are at most `h`'s polls before `jh`. -/
theorem clc_count_le (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hv : ReaderValues L X) {g h : Nat}
    (hcl : g / L.block / 2 = h / L.block / 2) {j jh : Nat}
    (hgj : ∃ pc p acq sc, X.get (g, j) =
      some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩)
    (hhj : ∃ pc p acq sc, X.get (h, jh) =
      some ⟨pc, .wait (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩)
    (hhr : ∃ pcr src bs rr, X.get (h, jh + 1) = some ⟨pcr, .rd src bs⟩ ∧
      src.SameFootprint ⟨⟨.shared, h / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
          false⟩ ∧
      responseOf bs = some rr ∧ ¬ Loader.claims rr) :
    okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j) ≤
      okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) ((X.tr h).take jh) := by
  obtain ⟨pc, p, acq, sc, hgj⟩ := hgj
  obtain ⟨pch, ph, acqh, sch, hhj⟩ := hhj
  obtain ⟨pcr, srch, bsh, rr, hhr, hsf, hrr, hnc⟩ := hhr
  obtain ⟨i, s, tg, r, hi, hi1, hi2, hcount, hobs, hres, -⟩ :=
    hv (g / L.block / 2) g j pc p acq sc rfl hgj
  obtain ⟨f, sf, tgf, rf, hf, hf1, hf2, hfcount, hfobs, hfres, hfread⟩ :=
    hv (g / L.block / 2) h jh pch ph acqh sch hcl.symm hhj
  -- the failed read decodes to the failed response `rf`
  have hbs := hfread pcr srch bsh hhr hsf
  have hrf : rr = rf := by
    have h1 := hrr
    rw [hbs, responseOf_clc] at h1
    exact (Option.some.inj h1).symm
  have hnc' : ¬ Loader.claims rf := hrf ▸ hnc
  -- the consumer's request and the failed request, with their CTAs in the cluster
  obtain ⟨s1, tg1, hiss1, hct1, -⟩ := hobs.2.2.choose_spec.clc
  obtain ⟨s2, tg2, hiss2, hct2, -⟩ := hfobs.2.2.choose_spec.clc
  obtain ⟨pci, hei⟩ := hiss1
  have hprod := (ClcRing.issue_facts hpre hX ht hei hct1 rfl).1
  have hei' : X.get (ClcRing.producer L X (g / L.block / 2), i.2) =
      some ⟨pci, .clcIssue s1 tg1⟩ := by
    rw [← hprod]
    exact hei
  have hcta' : ∃ c' ∈ tg2, c' / 2 = g / L.block / 2 := ⟨h / L.block, hct2, hcl.symm⟩
  have hA := ClcRing.issues_le_failed hpre hX ht hv (c := g / L.block / 2) hei' hct1 rfl
    (i := f) (s := s2) (tg' := tg2) (r := rf) hiss2 hcta' hfres hnc'
  unfold ClcRing.issuesBefore at hA
  rw [← hprod, hcount, hfcount] at hA
  exact hA

/-- The commit targets of every thread's accumulator commits, from the thread facts. -/
theorem acc_targets (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {j : Fin 2} :
    ∀ (h k pc : Nat) (sp : TcCommit.Spec) (r : Fin 16), h < L.threads →
      X.get (h, k) = some ⟨pc, .tc (.commit sp)⟩ →
      sp.mbar = Bar.loc L (h / L.block) ⟨.acc, j.val, true⟩ → r.val < 2 →
      TcCommit.target sp r = some (Bar.loc L (h / L.block + r.val) ⟨.acc, j.val, true⟩) := by
  intro h k pc sp r hh hget hmb hr
  obtain ⟨d, hd⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
  exact ht.acc_commit_ranks r hh hget hd rfl hmb hr

/-- With every input commit of a finished producer, its task count is its successful response polls.
-/
theorem mmaCount_div_eq (L : Launch) (h : Nat) (es : List Event)
    (hfin : ∀ s : Fin 4, es.countP (commitsTo (inputEmpty L (h / L.block) s)) =
      32 * okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) es) :
    mmaCount L h es / 128 = okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) es := by
  unfold mmaCount
  simp only [hfin]
  simp
  omega

/-- **A finished producer contradicts a blocked consumer.** A finished leader lane `h` made `P`
successful response polls, the last one reading a response that claims no CTA, and committed `P`
tasks to the buffer (`hN`, `hfin`). A consumer `g` of the cluster at tile `T` has `T + 1` successful
response polls (`hTg`), at most the lane's `P - 1` before its last one (`clc_count_le`), and its
accumulator commits are at most `T` (`hNT`): `P ≤ T < P`. -/
theorem finished_false {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (hv : ReaderValues L X) {g h T : Nat} (hcl : g / L.block / 2 = h / L.block / 2) {j : Fin 2}
    (hTg : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) = T + 1)
    (hfinh : ∃ j' pc' p' acq' sc' pcr, ∃ src : Acc, ∃ bs rr,
      okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) ((X.tr h).take j') + 1 =
        okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h) ∧
      X.get (h, j') = some ⟨pc', .wait (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) p' true acq' sc'⟩ ∧
      X.get (h, j' + 1) = some ⟨pcr, .rd src bs⟩ ∧
      src.SameFootprint ⟨⟨.shared, h / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
          false⟩ ∧
      responseOf bs = some rr ∧ ¬ Loader.claims rr)
    (hfin : ∀ s : Fin 4, (X.tr h).countP (commitsTo (inputEmpty L (h / L.block) s)) =
      32 * okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h))
    (hN : (X.tr h).countP (commitsTo (Bar.loc L (h / L.block) ⟨.acc, j.val, true⟩)) =
      mmaCount L h (X.tr h) / 128)
    (hNT : (X.tr h).countP (commitsTo (Bar.loc L (h / L.block) ⟨.acc, j.val, true⟩)) ≤ T) :
    False := by
  obtain ⟨j', pc', p', acq', sc', pcr, src, bs, rr, hcnt, hhj, hhr, hsf, hrr, hnc⟩ := hfinh
  obtain ⟨jg, hjg, hokg, hcntg⟩ :=
    exists_last_success (okPoll (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩))
    (X.tr g) T hTg
  obtain ⟨pcg, pg, acqg, scg, hgj⟩ := okPoll_wait_form hokg
  have hgj' : X.get (g, jg) =
    some ⟨pcg, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) pg true acqg scg⟩ := by
    show (X.tr g)[jg]? = _
    rw [List.getElem?_eq_getElem hjg, hgj]
  have hle := clc_count_le hpre hX ht hv hcl ⟨pcg, pg, acqg, scg, hgj'⟩
    ⟨pc', p', acq', sc', hhj⟩ ⟨pcr, src, bs, rr, hhr, hsf, hrr, hnc⟩
  have hTg' : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take jg) = T := hcntg
  have hmm : mmaCount L h (X.tr h) =
      128 * okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h) := by
    unfold mmaCount
    simp only [hfin]
    simp
    omega
  have hNP : mmaCount L h (X.tr h) / 128 =
      okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h) := by
    rw [hmm]
    omega
  rw [hNP] at hN
  omega

/-- **The consumer's accumulator-full wait blocker** (the export `ConsAccBlockedX`). -/
theorem cons_acc_blocked_x (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hv : ReaderValues L X)
    (hub : ∀ g k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩) : ConsAccBlockedX L X := by
  intro g c pc sc before hg hσ hs hlast hstate hpar
  have hb : L.block = 384 := hpre.block
  have hwarp := ht.role_warp hg (le_refl _) hσ
  simp only [roleWarp] at hwarp
  have hw2 : g % L.block / 32 / 4 < 2 := by omega
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  have hlen : (X.tr g).length - 1 = ys.length := by
    rw [hys]
    simp
  have hget : X.get (g, (X.tr g).length - 1) = some
      ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 / 4, true⟩) c.ap false true sc⟩ :=
        by
    change (X.tr g)[(X.tr g).length - 1]? = _
    rw [← List.getLast?_eq_getElem?, hlast]
  -- the state before the failed poll
  obtain ⟨d, hd⟩ : ∃ d, V5.Frame.stateAt (code L) X g ((X.tr g).length - 1) = some (some d) := by
    obtain ⟨d, hσ'⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget nofun
    exact ⟨d, hσ'⟩
  obtain ⟨c', hc'⟩ : ∃ c', V5.Frame.stateAt (code L) X g ((X.tr g).length - 1) =
      some (some (.inr (.cons c'))) :=
    ht.cons_acc_state hg (by omega) hget rfl
  -- the consumer's phase and tiles
  have hT := cons_phase hpre hX ht hg (c := g / L.block / 2) (j := ⟨g % L.block / 32 / 4, hw2⟩)
    (k := ⟨g / L.block % 2, Nat.mod_lt _ (by norm_num)⟩) rfl rfl (by simp only; omega) hd hlast
    hstate hpar
  have hT' : before.phase = consCount L g (X.tr g) := by
    rw [consCount_eq_own hX ht hg hw2]
    exact hT
  have hPT := ht.cons_tiles hg (fun k pc' f => hub g k pc' f) hσ
  simp only [Consumer.tileOpen, Consumer.holds, hs] at hPT
  have hTg : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) =
      consCount L g (X.tr g) + 1 := by
    omega
  -- every commit notified, or one open
  by_cases hall : ∀ i s r m, X.Commit i s → TcCommit.target s r = some m → r ∈ X.tcNotified i
  swap
  · left
    push Not at hall
    exact hall
  -- the consumer's cluster: its leader CTA, and the producer warp of its buffer
  have hgrid : g / L.block < L.grid := by
    have hg' : g < L.grid * L.block := hg
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact hg'
  have hcl_of : ∀ h : Nat, h / L.block / 2 = g / L.block / 2 →
      L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block) := by
    intro h hh
    rw [clusterOfCta_eq hpre, clusterOfCta_eq hpre]
    omega
  by_cases hun : ∃ h, h < L.threads ∧ h / L.block = g / L.block / 2 * 2 ∧
      h % L.block / 32 = 8 + g % L.block / 32 / 4 ∧
      ∀ j' pc' mask inst leader, ¬ X.Elect (h, j') pc' mask inst leader
  · -- an unelected lane of the producer warp
    obtain ⟨h, hh, hhc, hhw, hne⟩ := hun
    have hl' : h / L.block % 2 = 0 := by omega
    have hw' : h % L.block / 32 = 8 ∨ h % L.block / 32 = 9 := by omega
    obtain ⟨d', hd', hx', hv'⟩ := ht.mma_unelected hh hl' hw' hne
    have htr : X.tr h ≠ [] :=
      ht.cluster_started hg hget hc' hh (hcl_of h (by omega))
    have hne' : ∀ pc', (X.tr h).getLast? ≠ some ⟨pc', .exit⟩ := by
      intro pc' hlast'
      rw [ht.exited_state hh hlast'] at hd'
      cases hd'
    refine Or.inr (Or.inl ⟨h, hh, hhc, hhw, htr, hne', d', hd', hx', ?_⟩)
    exact le_trans hv' (le_trans (by norm_num) (Nat.le_add_left 4160 _))
  · -- every lane of the producer warp is elected: take the elected lane
    push Not at hun
    have hbpos : 0 < L.block := by omega
    obtain ⟨r0, hr0⟩ : ∃ r0, r0 = (8 + g % L.block / 32 / 4) * 32 := ⟨_, rfl⟩
    have hr0lt : r0 < L.block := by
      rw [hr0]
      omega
    obtain ⟨h0, hh0⟩ : ∃ h0, h0 = r0 + g / L.block / 2 * 2 * L.block := ⟨_, rfl⟩
    have hh0c : h0 / L.block = g / L.block / 2 * 2 := by
      rw [hh0, Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt hr0lt, zero_add]
    have hh0w : h0 % L.block / 32 = 8 + g % L.block / 32 / 4 := by
      rw [hh0, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr0lt, hr0]
      omega
    have hh0lt : h0 < L.threads := by
      have hdiv : h0 / L.block < L.grid := by
        rw [hh0c]
        omega
      have hlt := (Nat.div_lt_iff_lt_mul hbpos).1 hdiv
      unfold Launch.threads
      exact hlt
    obtain ⟨j0, pc0, mask0, inst0, leader0, hel0⟩ := hun h0 hh0lt hh0c hh0w
    obtain ⟨h1, j1, hh1, hsame, hel1'⟩ := elected_of_elect hpre hX hel0
    have hc1 : h1 / L.block = g / L.block / 2 * 2 := by
      have e : h0 / L.block = h1 / L.block := hsame.1.2.2
      rw [← e, hh0c]
    have hw1' : h1 % L.block / 32 = 8 + g % L.block / 32 / 4 := by
      have e : h0 % L.block / 32 = h1 % L.block / 32 := hsame.2
      rw [← e, hh0w]
    have hl1 : h1 / L.block % 2 = 0 := by omega
    have hw1 : h1 % L.block / 32 = 8 ∨ h1 % L.block / 32 = 9 := by omega
    have hh1c : h1 / L.block = g / L.block / 2 * 2 := hc1
    have hh1w : h1 % L.block / 32 = 8 + g % L.block / 32 / 4 := hw1'
    have hcl' : g / L.block / 2 = h1 / L.block / 2 := by omega
    have htr1 : X.tr h1 ≠ [] :=
      ht.cluster_started hg hget hc' hh1 (hcl_of h1 hcl'.symm)
    have hstate' : stateBefore (X.objects (Bar.loc L (h1 / L.block +
        (⟨g / L.block % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2).val)
          ⟨.acc, (⟨g % L.block / 32 / 4, hw2⟩ : Fin 2).val, true⟩))
        (X.objects (Bar.loc L (h1 / L.block +
          (⟨g / L.block % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2).val)
            ⟨.acc, (⟨g % L.block / 32 / 4, hw2⟩ : Fin 2).val, true⟩)).length = some before := by
      have e : h1 / L.block + g / L.block % 2 = g / L.block := by omega
      simp only [e]
      exact hstate
    have hNT := commits_le_phase hpre hX ht hX.tma.2.2.1 (j := ⟨g % L.block / 32 / 4, hw2⟩)
      (acc_targets hX ht) hall hh1 hl1 hstate'
    rw [hT'] at hNT
    have hst := ht.mma_elect_state hh1 hl1 hw1 hel1'
    rcases hst with hnone | ⟨m, hm⟩
    · -- the lane stopped: finished (with its exit) or pending without one
      by_cases hex : ∃ pc', (X.tr h1).getLast? = some ⟨pc', .exit⟩
      · obtain ⟨pc', hlast'⟩ := hex
        have hN := ht.mma_exit_acc hh1 hw1 hlast'
        rcases ht.mma_leader hh1 hl1 hw1 hel1' with ⟨m', hm', -⟩ |
          ⟨hfin, j', pcj, pj, acqj, scj, pcr, src, bs, rr, hcnt, hgj, hread, hsf, hrr, hnc⟩ |
          ⟨-, hnex⟩
        · rw [hnone] at hm'
          cases hm'
        · exfalso
          have hidx : h1 % L.block / 32 % 2 = g % L.block / 32 / 4 := by omega
          rw [hidx] at hN
          exact finished_false hpre hX ht hv hcl' hTg
            ⟨j', pcj, pj, acqj, scj, pcr, src, bs, rr, hcnt, hgj, hread, hsf, hrr, hnc⟩ hfin hN hNT
        · exact absurd hlast' (hnex pc')
      · push Not at hex
        exact Or.inr (Or.inr ⟨h1, hh1, hh1c, hh1w, htr1, hnone, hex⟩)
    · by_cases hx : Mma.exitOff m = none
      · -- a working lane: its accumulator commits are at most its phase, so its rank is bounded
        have hne1 : ∀ pc', (X.tr h1).getLast? ≠ some ⟨pc', .exit⟩ := by
          intro pc' hlast'
          rw [ht.exited_state hh1 hlast'] at hm
          cases hm
        refine Or.inr (Or.inl ⟨h1, hh1, hh1c, hh1w, htr1, hne1, .inr (.mma m), hm, hx, ?_⟩)
        have hacc := (ht.mma_acc_count hh1 (fun k pc' f => hub h1 k pc' f) hm).1
        have hmw : m.w = h1 % L.block / 32 := by
          have hrw := ht.role_warp hh1 (le_refl _) hm
          simp only [roleWarp] at hrw
          exact hrw.1
        have hidx : m.w % 2 = g % L.block / 32 / 4 := by omega
        rw [hidx] at hacc
        have hvt := mma_vtime_le hacc hx
        have hNT' : (X.tr h1).countP
            (commitsTo (Bar.loc L (h1 / L.block) ⟨.acc, g % L.block / 32 / 4, true⟩)) ≤
            consCount L g (X.tr g) := hNT
        have hmono : blockAt ((X.tr h1).countP
            (commitsTo (Bar.loc L (h1 / L.block) ⟨.acc, g % L.block / 32 / 4, true⟩))) ≤
            blockAt (consCount L g (X.tr g)) := by
          unfold blockAt blockSpan
          omega
        show Mma.vtime _ m ≤ _
        omega
      · -- an exit-stage lane: it finished, and contradicts the consumer's blocked tile
        rcases ht.mma_leader hh1 hl1 hw1 hel1' with ⟨m', hm', hx', -⟩ |
          ⟨hfin, j', pcj, pj, acqj, scj, pcr, src, bs, rr, hcnt, hgj, hread, hsf, hrr, hnc⟩ |
          ⟨hnone', -⟩
        · rw [hm] at hm'
          cases hm'
          exact absurd hx' hx
        · exfalso
          have hN0 := finished_acc_count ht hh1 (fun k pc' f => hub h1 k pc' f) hm hx hfin
          have hidx : m.w % 2 = g % L.block / 32 / 4 := by
            have hrw := ht.role_warp hh1 (le_refl _) hm
            simp only [roleWarp] at hrw
            omega
          rw [hidx] at hN0
          have hN := hN0.trans (mmaCount_div_eq L h1 (X.tr h1) hfin).symm
          exact finished_false hpre hX ht hv hcl' hTg
            ⟨j', pcj, pj, acqj, scj, pcr, src, bs, rr, hcnt, hgj, hread, hsf, hrr, hnc⟩ hfin hN hNT
        · rw [hm] at hnone'
          cases hnone'
end TmemRing
end
end PTX.Kernels.Fp16Gemm8192.Proof
